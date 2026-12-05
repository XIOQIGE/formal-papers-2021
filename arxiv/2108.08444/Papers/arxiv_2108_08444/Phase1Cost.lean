module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Imahori, "A 1+O(1/N) approximation
   algorithm for TTP(2)", arXiv:2108.08444, https://arxiv.org/abs/2108.08444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08444.Defs
public import Papers.arxiv_2108_08444.Numbering
public import Papers.arxiv_2108_08444.Schedule
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Phase 1 Cost): Single-Trip Identity, Block Surpluses, and Shift Averaging

This module establishes the Phase 1 traveling-distance accounting (`main.tex:551-626`) for
`imahoriSchedule m hm r`:

* **Universal DRR single-trip identity**: outbound single trips across all `2(n - 1)` slots sum to
  `Δ = totalStarWeight d`, isolating block and Phase 2 surpluses
  (`totalDist_sub_totalStarWeight_le`).
* **Pointwise `edge1`–`edge4` surplus bounds (`main.tex:565-597`)**: matching edges contribute at
  most `2 * d(M)` per block (`(n - 8) * d(M)` total, `eq. (3)`), plus gray-vertex surpluses and
  the last-block surplus `lastBlockSurplus`.
* **Shift averaging (`eq. (4)`, `main.tex:609-626`)**: `2 * ∑ r, lastBlockSurplus hm d r ≤ Δ`.

## Main definitions

* `Papers.arxiv_2108_08444.singleSlotCost`: outbound single-trip cost of a slot.
* `Papers.arxiv_2108_08444.blockSurplus`: 4-slot block return cost minus outbound single trips.
* `Papers.arxiv_2108_08444.lastBlockSurplus`: last-block surplus as a function of shift `r`.

## Main results

* `Papers.arxiv_2108_08444.totalDist_sub_totalStarWeight_le`: total surplus decomposition.
* `Papers.arxiv_2108_08444.sum_lastBlockSurplus_le_half_totalStarWeight`: averaging bound
  (`eq. (4)`).
* `Papers.arxiv_2108_08444.phase1_block_surplus_le`: per-block Phase 1 surplus upper bound.
-/

public section

namespace Papers.arxiv_2108_08444

/-! ### Universal DRR single-trip identity and slot-surplus decomposition -/

/-- Outbound single-trip cost of team `i` in slot `slot`: `0` at home, `d i (S.opp i slot)` away. -/
@[expose]
def singleSlotCost {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n)
    (i : Fin n) (slot : Fin (2 * (n - 1))) : ℝ :=
  if S.isHome i slot then 0 else d i (S.opp i slot)

theorem singleSlotCost_eq {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n)
    (i : Fin n) (slot : Fin (2 * (n - 1))) :
    singleSlotCost d S i slot = if S.isHome i slot then 0 else d i (S.opp i slot) := by rfl

private theorem sum_singleSlotCost_eq_starWeight {n : ℕ} (d : Fin n → Fin n → ℝ)
    (S : DRRSchedule n) (i : Fin n) :
    ∑ slot : Fin (2 * (n - 1)), singleSlotCost d S i slot = starWeight d i := by
  rw [starWeight_eq_sum]
  have hfilt : ∑ slot : Fin (2 * (n - 1)), singleSlotCost d S i slot =
      ∑ slot ∈ Finset.univ.filter (fun s : Fin (2 * (n - 1)) => S.isHome i s = false),
        d i (S.opp i slot) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin (2 * (n - 1)) => S.isHome i s = false)]
    have hzero : ∑ slot ∈ Finset.univ.filter
        (fun s : Fin (2 * (n - 1)) => ¬(S.isHome i s = false)),
        singleSlotCost d S i slot = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hs
      simp [singleSlotCost, hs]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp [singleSlotCost, hs]
  rw [hfilt]
  refine Finset.sum_bij (fun s _ => S.opp i s) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_erase.mpr ⟨S.no_self i s, Finset.mem_univ _⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    have hne : i ≠ S.opp i s₁ := (S.no_self i s₁).symm
    obtain ⟨r, -, huniq⟩ := (S.double_round_robin i (S.opp i s₁) hne).2
    exact (huniq s₁ ⟨rfl, hs₁⟩).trans (huniq s₂ ⟨heq.symm, hs₂⟩).symm
  · intro j hj
    rw [Finset.mem_erase] at hj
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := (S.double_round_robin i j hj.1.symm).2
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr2⟩, hr1⟩
  · intro _ _; rfl

private theorem slotRoundTripDist_eq_two_singleSlotCost {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, d u v = d v u) (S : DRRSchedule n)
    (i : Fin n) (slot : Fin (2 * (n - 1))) :
    slotRoundTripDist d S i slot = 2 * singleSlotCost d S i slot := by
  rw [slotRoundTripDist_eq hsymm]
  unfold singleSlotCost
  split_ifs <;> ring

/-- Surplus of a 4-slot Phase 1 block over its outbound single trips. -/
def blockSurplus {n : ℕ} (d : Fin n → Fin n → ℝ) (S : DRRSchedule n)
    (i : Fin n) (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1)) : ℝ :=
  blockReturnDist d S i b hb -
    ∑ s : Fin 4, singleSlotCost d S i ⟨4 * b + s.val, by omega⟩

private theorem sum_fin_split_phase12 {B : ℕ} (f : Fin (4 * B + 14) → ℝ) :
    (∑ t : Fin (4 * B + 14), f t) =
      (∑ b : Fin B, ∑ s : Fin 4, f ⟨4 * b.val + s.val, by omega⟩) +
      (∑ s : Fin 14, f ⟨4 * B + s.val, by omega⟩) := by
  have h1 : (∑ t : Fin (4 * B + 14), f t) =
      (∑ t : Fin (4 * B), f ⟨t.val, by omega⟩) +
      (∑ s : Fin 14, f ⟨4 * B + s.val, by omega⟩) := by
    rw [Fin.sum_univ_add]; congr 1
  rw [h1]
  congr 1
  rw [show (∑ b : Fin B, ∑ s : Fin 4, f ⟨4 * b.val + s.val, by omega⟩) =
      ∑ p : Fin B × Fin 4, f ⟨4 * p.1.val + p.2.val, by omega⟩ from
    (Fintype.sum_prod_type (fun p : Fin B × Fin 4 => f ⟨4 * p.1.val + p.2.val, by omega⟩)).symm]
  let e : Fin B × Fin 4 ≃ Fin (4 * B) :=
    (finProdFinEquiv (m := B) (n := 4)).trans (finCongr (Nat.mul_comm B 4))
  refine (Fintype.sum_equiv e (fun p => f ⟨4 * p.1.val + p.2.val, by omega⟩)
    (fun t => f ⟨t.val, by omega⟩) fun p => ?_).symm
  congr 1; apply Fin.ext
  simp [e, finProdFinEquiv]; omega

theorem totalDist_sub_totalStarWeight_le {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (r : Fin (2 * m - 3)) :
    let S := (imahoriSchedule m hm r).toDRRSchedule
    totalDist d S - totalStarWeight d ≤
      (∑ b : Fin (2 * m - 3), ∑ i : Fin (4 * m + 2), blockSurplus d S i b.val (by omega)) +
      (∑ i : Fin (4 * m + 2), ∑ s : Fin 14,
        singleSlotCost d S i ⟨4 * (2 * m - 3) + s.val, by omega⟩) := by
  intro S
  rw [totalDist_eq_sum, totalStarWeight_eq_sum]
  have hteam : ∀ i : Fin (4 * m + 2),
      teamDist d S i - starWeight d i ≤
        (∑ b : Fin (2 * m - 3), blockSurplus d S i b.val (by omega)) +
        (∑ s : Fin 14, singleSlotCost d S i ⟨4 * (2 * m - 3) + s.val, by omega⟩) := by
    intro i
    have hbd := teamDist_le_blocks_add_singles hnonneg htri S i (2 * m - 3) 14 (by omega)
    have hstar : starWeight d i =
        (∑ b : Fin (2 * m - 3), ∑ s : Fin 4,
          singleSlotCost d S i ⟨4 * b.val + s.val, by omega⟩) +
        (∑ s : Fin 14, singleSlotCost d S i ⟨4 * (2 * m - 3) + s.val, by omega⟩) := by
      rw [← sum_singleSlotCost_eq_starWeight d S i]
      have heq : 2 * (4 * m + 2 - 1) = 4 * (2 * m - 3) + 14 := by omega
      let e : Fin (2 * (4 * m + 2 - 1)) ≃ Fin (4 * (2 * m - 3) + 14) := finCongr heq
      rw [← Equiv.sum_comp e.symm]
      simpa [e] using sum_fin_split_phase12 (B := 2 * m - 3)
        (fun t => singleSlotCost d S i (e.symm t))
    have hrt : ∑ s : Fin 14, slotRoundTripDist d S i ⟨4 * (2 * m - 3) + s.val, by omega⟩ =
        2 * ∑ s : Fin 14, singleSlotCost d S i ⟨4 * (2 * m - 3) + s.val, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => slotRoundTripDist_eq_two_singleSlotCost hsymm S i _
    have hbs : ∑ b : Fin (2 * m - 3), blockSurplus d S i b.val (by omega) =
        (∑ b : Fin (2 * m - 3), blockReturnDist d S i b.val (by omega)) -
        (∑ b : Fin (2 * m - 3), ∑ s : Fin 4,
          singleSlotCost d S i ⟨4 * b.val + s.val, by omega⟩) := by
      simp only [blockSurplus, Finset.sum_sub_distrib]
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hteam i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact hsum

/-! ### Pointwise block-surplus bounds for `edge1`–`edge4` (`main.tex:565-597`) -/

private theorem stepDist_le_d {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (u v : Fin n) : stepDist d u v ≤ d u v := by
  by_cases h : u = v
  · subst h; rw [stepDist_self]; exact hnonneg u u
  · rw [stepDist_of_ne d h]

theorem blockSurplus_eval {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (S : DRRSchedule n) (i : Fin n)
    (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1))
    (g : Fin 4 → Fin n × Bool)
    (hg : ∀ s : Fin 4, (S.opp i ⟨4 * b + s.val, by omega⟩,
      S.isHome i ⟨4 * b + s.val, by omega⟩) = g s) :
    blockSurplus d S i b hb =
      let v (s : Fin 4) : Fin n := if (g s).2 then i else (g s).1
      (stepDist d i (v 0) + stepDist d (v 0) (v 1) + stepDist d (v 1) (v 2) +
        stepDist d (v 2) (v 3) + stepDist d (v 3) i) -
      ((if (g 0).2 then 0 else d i (g 0).1) + (if (g 1).2 then 0 else d i (g 1).1) +
        (if (g 2).2 then 0 else d i (g 2).1) + (if (g 3).2 then 0 else d i (g 3).1)) := by
  have _ := hnonneg
  have hven : ∀ s : Fin 4,
      S.venue i ⟨4 * b + s.val, by omega⟩ = if (g s).2 then i else (g s).1 := fun s => by
    have h1 : S.opp i ⟨4 * b + s.val, by omega⟩ = (g s).1 := congrArg Prod.fst (hg s)
    have h2 : S.isHome i ⟨4 * b + s.val, by omega⟩ = (g s).2 := congrArg Prod.snd (hg s)
    cases hh : S.isHome i ⟨4 * b + s.val, by omega⟩
    · rw [DRRSchedule.venue_of_isAway _ _ _ hh, ← h2, hh, h1]; rfl
    · rw [DRRSchedule.venue_of_isHome _ _ _ hh, ← h2, hh]; rfl
  have hssc : ∀ s : Fin 4,
      singleSlotCost d S i ⟨4 * b + s.val, by omega⟩ = if (g s).2 then 0 else d i (g s).1 :=
    fun s => by
      unfold singleSlotCost
      have h1 : S.opp i ⟨4 * b + s.val, by omega⟩ = (g s).1 := congrArg Prod.fst (hg s)
      have h2 : S.isHome i ⟨4 * b + s.val, by omega⟩ = (g s).2 := congrArg Prod.snd (hg s)
      rw [h1, h2]
  unfold blockSurplus
  rw [blockReturnDist_eq, Fin.sum_univ_four]
  have hv0 := hven 0; have hv1 := hven 1; have hv2 := hven 2; have hv3 := hven 3
  have hs0 := hssc 0; have hs1 := hssc 1; have hs2 := hssc 2; have hs3 := hssc 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.add_zero] at hv0 hv1 hv2 hv3 hs0 hs1 hs2 hs3 ⊢
  rw [hv0, hv1, hv2, hv3, hs0, hs1, hs2, hs3]

theorem blockSurplus_le_of_HHAA {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (S : DRRSchedule n) (i : Fin n) (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1))
    (u v : Fin n)
    (h0 : (S.opp i ⟨4 * b + 0, by omega⟩, S.isHome i ⟨4 * b + 0, by omega⟩).2 = true)
    (h1 : (S.opp i ⟨4 * b + 1, by omega⟩, S.isHome i ⟨4 * b + 1, by omega⟩).2 = true)
    (h2 : (S.opp i ⟨4 * b + 2, by omega⟩, S.isHome i ⟨4 * b + 2, by omega⟩) = (u, false))
    (h3 : (S.opp i ⟨4 * b + 3, by omega⟩, S.isHome i ⟨4 * b + 3, by omega⟩) = (v, false)) :
    blockSurplus d S i b hb ≤ d u v := by
  have h0h : S.isHome i ⟨4 * b + 0, by omega⟩ = true := h0
  have h1h : S.isHome i ⟨4 * b + 1, by omega⟩ = true := h1
  have h2o : S.opp i ⟨4 * b + 2, by omega⟩ = u := congrArg Prod.fst h2
  have h2h : S.isHome i ⟨4 * b + 2, by omega⟩ = false := congrArg Prod.snd h2
  have h3o : S.opp i ⟨4 * b + 3, by omega⟩ = v := congrArg Prod.fst h3
  have h3h : S.isHome i ⟨4 * b + 3, by omega⟩ = false := congrArg Prod.snd h3
  rw [blockSurplus_eval hnonneg S i b hb
    (fun s => (S.opp i ⟨4 * b + s.val, by omega⟩, S.isHome i ⟨4 * b + s.val, by omega⟩))
    (fun _ => rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    h0h, h1h, h2o, h2h, h3o, h3h, ↓reduceIte, Bool.false_eq_true, stepDist_self]
  linarith [stepDist_le_d hnonneg i u, stepDist_le_d hnonneg u v,
    stepDist_le_d hnonneg v i, hsymm v i]

theorem blockSurplus_le_of_AAHH {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (S : DRRSchedule n) (i : Fin n) (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1))
    (u v : Fin n)
    (h0 : (S.opp i ⟨4 * b + 0, by omega⟩, S.isHome i ⟨4 * b + 0, by omega⟩) = (u, false))
    (h1 : (S.opp i ⟨4 * b + 1, by omega⟩, S.isHome i ⟨4 * b + 1, by omega⟩) = (v, false))
    (h2 : (S.opp i ⟨4 * b + 2, by omega⟩, S.isHome i ⟨4 * b + 2, by omega⟩).2 = true)
    (h3 : (S.opp i ⟨4 * b + 3, by omega⟩, S.isHome i ⟨4 * b + 3, by omega⟩).2 = true) :
    blockSurplus d S i b hb ≤ d u v := by
  have h0o : S.opp i ⟨4 * b + 0, by omega⟩ = u := congrArg Prod.fst h0
  have h0h : S.isHome i ⟨4 * b + 0, by omega⟩ = false := congrArg Prod.snd h0
  have h1o : S.opp i ⟨4 * b + 1, by omega⟩ = v := congrArg Prod.fst h1
  have h1h : S.isHome i ⟨4 * b + 1, by omega⟩ = false := congrArg Prod.snd h1
  have h2h : S.isHome i ⟨4 * b + 2, by omega⟩ = true := h2
  have h3h : S.isHome i ⟨4 * b + 3, by omega⟩ = true := h3
  rw [blockSurplus_eval hnonneg S i b hb
    (fun s => (S.opp i ⟨4 * b + s.val, by omega⟩, S.isHome i ⟨4 * b + s.val, by omega⟩))
    (fun _ => rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    h0o, h0h, h1o, h1h, h2h, h3h, ↓reduceIte, Bool.false_eq_true, stepDist_self]
  linarith [stepDist_le_d hnonneg i u, stepDist_le_d hnonneg u v,
    stepDist_le_d hnonneg v i, hsymm v i]

theorem blockSurplus_le_of_HAAH {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (S : DRRSchedule n) (i : Fin n) (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1))
    (u v : Fin n)
    (h0 : (S.opp i ⟨4 * b + 0, by omega⟩, S.isHome i ⟨4 * b + 0, by omega⟩).2 = true)
    (h1 : (S.opp i ⟨4 * b + 1, by omega⟩, S.isHome i ⟨4 * b + 1, by omega⟩) = (u, false))
    (h2 : (S.opp i ⟨4 * b + 2, by omega⟩, S.isHome i ⟨4 * b + 2, by omega⟩) = (v, false))
    (h3 : (S.opp i ⟨4 * b + 3, by omega⟩, S.isHome i ⟨4 * b + 3, by omega⟩).2 = true) :
    blockSurplus d S i b hb ≤ d u v := by
  have h0h : S.isHome i ⟨4 * b + 0, by omega⟩ = true := h0
  have h1o : S.opp i ⟨4 * b + 1, by omega⟩ = u := congrArg Prod.fst h1
  have h1h : S.isHome i ⟨4 * b + 1, by omega⟩ = false := congrArg Prod.snd h1
  have h2o : S.opp i ⟨4 * b + 2, by omega⟩ = v := congrArg Prod.fst h2
  have h2h : S.isHome i ⟨4 * b + 2, by omega⟩ = false := congrArg Prod.snd h2
  have h3h : S.isHome i ⟨4 * b + 3, by omega⟩ = true := h3
  rw [blockSurplus_eval hnonneg S i b hb
    (fun s => (S.opp i ⟨4 * b + s.val, by omega⟩, S.isHome i ⟨4 * b + s.val, by omega⟩))
    (fun _ => rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    h0h, h1o, h1h, h2o, h2h, h3h, ↓reduceIte, Bool.false_eq_true, stepDist_self]
  linarith [stepDist_le_d hnonneg i u, stepDist_le_d hnonneg u v,
    stepDist_le_d hnonneg v i, hsymm v i]

theorem blockSurplus_le_of_AHHA {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (S : DRRSchedule n) (i : Fin n) (b : ℕ) (hb : 4 * b + 3 < 2 * (n - 1))
    (u v : Fin n)
    (h0 : (S.opp i ⟨4 * b + 0, by omega⟩, S.isHome i ⟨4 * b + 0, by omega⟩) = (u, false))
    (h1 : (S.opp i ⟨4 * b + 1, by omega⟩, S.isHome i ⟨4 * b + 1, by omega⟩).2 = true)
    (h2 : (S.opp i ⟨4 * b + 2, by omega⟩, S.isHome i ⟨4 * b + 2, by omega⟩).2 = true)
    (h3 : (S.opp i ⟨4 * b + 3, by omega⟩, S.isHome i ⟨4 * b + 3, by omega⟩) = (v, false)) :
    blockSurplus d S i b hb ≤ d i u + d i v := by
  have h0o : S.opp i ⟨4 * b + 0, by omega⟩ = u := congrArg Prod.fst h0
  have h0h : S.isHome i ⟨4 * b + 0, by omega⟩ = false := congrArg Prod.snd h0
  have h1h : S.isHome i ⟨4 * b + 1, by omega⟩ = true := h1
  have h2h : S.isHome i ⟨4 * b + 2, by omega⟩ = true := h2
  have h3o : S.opp i ⟨4 * b + 3, by omega⟩ = v := congrArg Prod.fst h3
  have h3h : S.isHome i ⟨4 * b + 3, by omega⟩ = false := congrArg Prod.snd h3
  rw [blockSurplus_eval hnonneg S i b hb
    (fun s => (S.opp i ⟨4 * b + s.val, by omega⟩, S.isHome i ⟨4 * b + s.val, by omega⟩))
    (fun _ => rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    h0o, h0h, h1h, h2h, h3o, h3h, ↓reduceIte, Bool.false_eq_true, stepDist_self]
  linarith [stepDist_le_d hnonneg i u, stepDist_le_d hnonneg u i,
    stepDist_le_d hnonneg i v, stepDist_le_d hnonneg v i, hsymm u i, hsymm v i]

/-! ### Phase 1 sum decomposition and last-block shift averaging (`eq. (3)` and `eq. (4)`) -/

/-- Sum over `Fin (4 * m + 2)` splits into `blackTeam` (`Fin (2m-3) × Bool`) plus `grayTeam`
(`Fin 8`). -/
theorem sum_teams_split {m : ℕ} (hm : 4 ≤ m) (f : Fin (4 * m + 2) → ℝ) :
    (∑ i : Fin (4 * m + 2), f i) =
      (∑ p : Fin (2 * m - 3), (f (blackTeam m p false) + f (blackTeam m p true))) +
      (∑ j : Fin 8, f (grayTeam m j)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (4 * m + 2) => i.val < 4 * m - 6)]
  congr 1
  · have hsum_prod : (∑ p : Fin (2 * m - 3), (f (blackTeam m p false) + f (blackTeam m p true))) =
        ∑ pc : Fin (2 * m - 3) × Bool, f (blackTeam m pc.1 pc.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => by simp [add_comm]
    rw [hsum_prod]
    symm
    refine Finset.sum_bij (fun pc _ => blackTeam m pc.1 pc.2) ?_ ?_ ?_ ?_
    · intro pc _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, blackTeam_lt pc.1 pc.2⟩
    · intro pc₁ _ pc₂ _ h
      obtain ⟨hp, hc⟩ := blackTeam_inj h
      exact Prod.ext hp hc
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨(⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1)), Finset.mem_univ _, ?_⟩
      apply Fin.ext; simp only [blackTeam_val]
      by_cases hmod : i.val % 2 = 1 <;> simp [hmod] <;> omega
    · intro _ _; rfl
  · symm
    refine Finset.sum_bij (fun j _ => grayTeam m j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [grayTeam_val hm]; omega⟩
    · intro j₁ _ j₂ _ h; exact grayTeam_inj hm h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact ⟨⟨i.val - (4 * m - 6), by omega⟩, Finset.mem_univ _,
        Fin.ext (by rw [grayTeam_val hm]; dsimp; omega)⟩
    · intro _ _; rfl

/-- Bijection property of `pos ↦ pairAt r b pos` for fixed `r, b`. -/
private theorem sum_pairAt_pos {m : ℕ} (r b : Fin (2 * m - 3))
    (f : Fin (2 * m - 3) → ℝ) :
    ∑ pos : Fin (2 * m - 3), f (pairAt r b pos) = ∑ p : Fin (2 * m - 3), f p := by
  let e : Fin (2 * m - 3) ≃ Fin (2 * m - 3) :=
    ⟨pairAt r b, posOf r b, posOf_pairAt r b, pairAt_posOf r b⟩
  exact Equiv.sum_comp e f

/-- Bijection property of `b ↦ pairAt r b pos` for fixed `r, pos`. -/
theorem sum_pairAt_block {m : ℕ} (r pos : Fin (2 * m - 3))
    (f : Fin (2 * m - 3) → ℝ) :
    ∑ b : Fin (2 * m - 3), f (pairAt r b pos) = ∑ p : Fin (2 * m - 3), f p := by
  have hcomm : ∀ b : Fin (2 * m - 3), pairAt r b pos = pairAt r pos b := fun b => by
    apply Fin.ext; simp only [pairAt_val]; congr 1; omega
  simp_rw [hcomm]
  exact sum_pairAt_pos r pos f

/-- Bijection property of `r ↦ pairAt r b pos` for fixed `b, pos`. -/
private theorem sum_pairAt_shift {m : ℕ} (b pos : Fin (2 * m - 3))
    (f : Fin (2 * m - 3) → ℝ) :
    ∑ r : Fin (2 * m - 3), f (pairAt r b pos) = ∑ p : Fin (2 * m - 3), f p := by
  have hcomm : ∀ r : Fin (2 * m - 3), pairAt r b pos = pairAt pos b r := fun r => by
    apply Fin.ext; simp only [pairAt_val]; congr 1; omega
  simp_rw [hcomm]
  exact sum_pairAt_pos pos b f

/-- Last-block surplus (`main.tex:609-614`) as a function of shift `r : Fin (2m - 3)`. -/
def lastBlockSurplus {m : ℕ} (hm : 4 ≤ m) (d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ)
    (r : Fin (2 * m - 3)) : ℝ :=
  let B := 2 * m - 3
  let bL : Fin B := ⟨2 * m - 4, by omega⟩
  let bt (pos : Fin B) (c : Bool) := blackTeam m (pairAt r bL pos) c
  (∑ c : Bool, (d (bt ⟨m - 1, by omega⟩ c) (grayTeam m 0) +
      d (bt ⟨m - 1, by omega⟩ c) (grayTeam m 1))) +
  (∑ c : Bool, (d (bt ⟨2 * m - 4, by omega⟩ c) (grayTeam m 7) +
      d (bt ⟨2 * m - 4, by omega⟩ c) (bt ⟨1, by omega⟩ c))) +
  (d (grayTeam m 6) (bt ⟨1, by omega⟩ false) + d (grayTeam m 6) (bt ⟨1, by omega⟩ true)) +
  ∑ pos ∈ Finset.univ.filter (fun pos : Fin B => m ≤ pos.val ∧ pos.val ≤ 2 * m - 5),
    ∑ c : Bool,
      (d (bt pos c) (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ false) +
        d (bt pos c) (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ true))

private theorem lastBlockSurplus_nonneg {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ} (hnonneg : ∀ u v, 0 ≤ d u v)
    (r : Fin (2 * m - 3)) : 0 ≤ lastBlockSurplus hm d r := by
  unfold lastBlockSurplus
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact Finset.sum_nonneg fun _ _ => add_nonneg (hnonneg _ _) (hnonneg _ _)
  · exact Finset.sum_nonneg fun _ _ => add_nonneg (hnonneg _ _) (hnonneg _ _)
  · exact add_nonneg (hnonneg _ _) (hnonneg _ _)
  · exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (hnonneg _ _) (hnonneg _ _)

/-- Helper: cyclic difference between `pairAt r bL pos` and `pairAt r bL pos'`. -/
private theorem pairAt_add_const {m : ℕ} (r b pos : Fin (2 * m - 3)) (δ : ℕ) :
    pairAt r b ⟨(pos.val + δ) % (2 * m - 3), Nat.mod_lt _ (Fin.pos r)⟩ =
      ⟨((pairAt r b pos).val + δ) % (2 * m - 3), Nat.mod_lt _ (Fin.pos r)⟩ := by
  apply Fin.ext
  simp only [pairAt_val]
  rw [Nat.add_assoc, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

/-- Averaging bound (`main.tex:615-625`): every unordered pair `{u, v}` appears at most once across
all `B = 2m - 3` initial shifts `r`, so `2 * ∑ r, lastBlockSurplus hm d r ≤ Δ`. -/
theorem sum_lastBlockSurplus_le_half_totalStarWeight {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u) :
    2 * (∑ r : Fin (2 * m - 3), lastBlockSurplus hm d r) ≤ totalStarWeight d := by
  set B := 2 * m - 3
  have hB : 5 ≤ B := by omega
  set bL : Fin B := ⟨2 * m - 4, by omega⟩
  -- Rewrite each of the 4 summands summed over `r : Fin B` into sums over `p : Fin B`!
  have hS1 : ∑ r : Fin B, ∑ c : Bool,
      (d (blackTeam m (pairAt r bL ⟨m - 1, by omega⟩) c) (grayTeam m 0) +
       d (blackTeam m (pairAt r bL ⟨m - 1, by omega⟩) c) (grayTeam m 1)) =
      ∑ p : Fin B, ∑ c : Bool,
        (d (blackTeam m p c) (grayTeam m 0) + d (blackTeam m p c) (grayTeam m 1)) :=
    sum_pairAt_shift bL ⟨m - 1, by omega⟩ fun p =>
      ∑ c : Bool, (d (blackTeam m p c) (grayTeam m 0) + d (blackTeam m p c) (grayTeam m 1))
  have hS2 : ∑ r : Fin B, ∑ c : Bool,
      (d (blackTeam m (pairAt r bL ⟨2 * m - 4, by omega⟩) c) (grayTeam m 7) +
       d (blackTeam m (pairAt r bL ⟨2 * m - 4, by omega⟩) c)
         (blackTeam m (pairAt r bL ⟨1, by omega⟩) c)) =
      ∑ p : Fin B, ∑ c : Bool,
        (d (blackTeam m p c) (grayTeam m 7) +
         d (blackTeam m p c) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ c)) := by
    have hshift2 : ∀ r : Fin B,
        pairAt r bL ⟨1, by omega⟩ =
          ⟨((pairAt r bL ⟨2 * m - 4, by omega⟩).val + 2) % B, Nat.mod_lt _ (by omega)⟩ := by
      intro r
      have h1 : (⟨1, by omega⟩ : Fin B) = ⟨(2 * m - 4 + 2) % B, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [B]
        have hlt1 : 1 < 2 * m - 3 := by omega
        rw [show 2 * m - 4 + 2 = 1 + (2 * m - 3) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt1]
      rw [h1, pairAt_add_const r bL ⟨2 * m - 4, by omega⟩ 2]
    simp_rw [hshift2]
    exact sum_pairAt_shift bL ⟨2 * m - 4, by omega⟩ fun p =>
      ∑ c : Bool, (d (blackTeam m p c) (grayTeam m 7) +
        d (blackTeam m p c) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ c))
  have hS3 : ∑ r : Fin B,
      (d (grayTeam m 6) (blackTeam m (pairAt r bL ⟨1, by omega⟩) false) +
       d (grayTeam m 6) (blackTeam m (pairAt r bL ⟨1, by omega⟩) true)) =
      ∑ p : Fin B, (d (grayTeam m 6) (blackTeam m p false) +
        d (grayTeam m 6) (blackTeam m p true)) :=
    sum_pairAt_shift bL ⟨1, by omega⟩ fun p =>
      d (grayTeam m 6) (blackTeam m p false) + d (grayTeam m 6) (blackTeam m p true)
  let Sbot : Finset (Fin B) :=
    Finset.univ.filter (fun pos : Fin B => m ≤ pos.val ∧ pos.val ≤ 2 * m - 5)
  have hS4 : ∑ r : Fin B, ∑ pos ∈ Sbot, ∑ c : Bool,
      (d (blackTeam m (pairAt r bL pos) c)
         (blackTeam m (pairAt r bL ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩) false) +
       d (blackTeam m (pairAt r bL pos) c)
         (blackTeam m (pairAt r bL ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩) true)) =
      ∑ pos ∈ Sbot, ∑ p : Fin B, ∑ c : Bool,
        (d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
         d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pos hpos => ?_
    simp only [Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
    have hshift : ∀ r : Fin B,
        pairAt r bL ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ =
          ⟨((pairAt r bL pos).val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ := by
      intro r
      have h1 : (⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) =
          ⟨(pos.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        rw [show pos.val + (2 * B - 2 * pos.val) = (B - pos.val) + B by omega,
          Nat.add_mod_right]
      rw [h1, pairAt_add_const r bL pos (2 * B - 2 * pos.val)]
    simp_rw [hshift]
    exact sum_pairAt_shift bL pos fun p => ∑ c : Bool,
      (d (blackTeam m p c)
         (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
       d (blackTeam m p c)
         (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true))
  -- Expand `2 * ∑ r, lastBlockSurplus` using symmetry `d u v + d v u` and attribute each `d u v`
  -- to `starWeight d u`!
  have hLHS : ∑ r : Fin B, lastBlockSurplus hm d r =
      (∑ p : Fin B, ∑ c : Bool,
        (d (blackTeam m p c) (grayTeam m 0) + d (blackTeam m p c) (grayTeam m 1))) +
      (∑ p : Fin B, ∑ c : Bool,
        (d (blackTeam m p c) (grayTeam m 7) +
         d (blackTeam m p c) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ c))) +
      (∑ p : Fin B, (d (grayTeam m 6) (blackTeam m p false) +
        d (grayTeam m 6) (blackTeam m p true))) +
      (∑ pos ∈ Sbot, ∑ p : Fin B, ∑ c : Bool,
        (d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
         d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true))) := by
    unfold lastBlockSurplus
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hS1 hS2) hS3) hS4
  -- Helper: cyclic shift bijection on `Fin B`: `∑ p, f (p + δ) = ∑ p, f p`.
  have hrot : ∀ (δ : ℕ) (f : Fin B → ℝ),
      ∑ p : Fin B, f ⟨(p.val + δ) % B, Nat.mod_lt _ (by omega)⟩ = ∑ p : Fin B, f p := by
    intro δ f
    let fwd : Fin B → Fin B := fun p => ⟨(p.val + δ) % B, Nat.mod_lt _ (by omega)⟩
    let bwd : Fin B → Fin B := fun p => ⟨(p.val + B - δ % B) % B, Nat.mod_lt _ (by omega)⟩
    let e : Fin B ≃ Fin B :=
      ⟨fwd, bwd, fun p => by
          apply Fin.ext; dsimp [fwd, bwd]
          have hδ : δ % B < B := Nat.mod_lt _ (by omega)
          have h1 : (p.val + δ) % B + B - δ % B = (p.val + δ) % B + (B - δ % B) := by omega
          rw [h1, Nat.mod_add_mod,
            show p.val + δ + (B - δ % B) = p.val + (B + B * (δ / B)) by
              have := Nat.div_add_mod δ B; omega,
            show p.val + (B + B * (δ / B)) = p.val + (1 + δ / B) * B by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt],
        fun p => by
          apply Fin.ext; dsimp [fwd, bwd]
          have hδ : δ % B < B := Nat.mod_lt _ (by omega)
          have hsub : p.val + B - δ % B + δ = p.val + (B - δ % B) + δ := by omega
          rw [Nat.mod_add_mod, hsub,
            show p.val + (B - δ % B) + δ = p.val + (B + B * (δ / B)) by
              have := Nat.div_add_mod δ B; omega,
            show p.val + (B + B * (δ / B)) = p.val + (1 + δ / B) * B by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]⟩
    exact Equiv.sum_comp e f
  -- For any cyclic offset `δ`, `∑ p, d (black p c₁) (black (p+δ) c₂)` equals its reverse
  -- `∑ p, d (black p c₂) (black (p + B - δ % B) c₁)`!
  have hrev_pair : ∀ (δ : ℕ) (hδ : δ < B) (c₁ c₂ : Bool),
      ∑ p : Fin B, d (blackTeam m p c₁)
          (blackTeam m ⟨(p.val + δ) % B, Nat.mod_lt _ (by omega)⟩ c₂) =
      ∑ p : Fin B, d (blackTeam m p c₂)
          (blackTeam m ⟨(p.val + (B - δ)) % B, Nat.mod_lt _ (by omega)⟩ c₁) := by
    intro δ hδ c₁ c₂
    rw [← hrot δ (fun q => d (blackTeam m q c₂)
      (blackTeam m ⟨(q.val + (B - δ)) % B, Nat.mod_lt _ (by omega)⟩ c₁))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsymm]
    congr 2
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, show p.val + δ + (B - δ) = p.val + B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  -- Bound each gray team `j ∈ {0, 1, 6, 7}`'s contribution by `starWeight d (grayTeam m j)`.
  have hgray_le : ∀ j : Fin 8,
      (∑ p : Fin B, (d (grayTeam m j) (blackTeam m p false) +
        d (grayTeam m j) (blackTeam m p true))) ≤ starWeight d (grayTeam m j) := by
    intro j
    rw [starWeight_eq_sum]
    have hsplit := sum_teams_split hm (fun v => if v = grayTeam m j then 0 else d (grayTeam m j) v)
    have hstar : ∑ v ∈ Finset.univ.erase (grayTeam m j), d (grayTeam m j) v =
        ∑ v : Fin (4 * m + 2), if v = grayTeam m j then 0 else d (grayTeam m j) v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (grayTeam m j))]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
    rw [hstar, hsplit]
    have hbt_simp : ∑ p : Fin B,
        ((if blackTeam m p false = grayTeam m j then 0
          else d (grayTeam m j) (blackTeam m p false)) +
         (if blackTeam m p true = grayTeam m j then 0 else d (grayTeam m j) (blackTeam m p true))) =
        ∑ p : Fin B, (d (grayTeam m j) (blackTeam m p false) +
          d (grayTeam m j) (blackTeam m p true)) := by
      refine Finset.sum_congr rfl fun p _ => by
        simp [blackTeam_ne_grayTeam hm]
    rw [hbt_simp]
    have hge0 : 0 ≤ ∑ j' : Fin 8,
        if grayTeam m j' = grayTeam m j then 0 else d (grayTeam m j) (grayTeam m j') :=
      Finset.sum_nonneg fun j' _ => by split_ifs <;> [exact le_rfl; exact hnonneg _ _]
    linarith
  -- Bound each black team `(p, c)`'s contribution by `starWeight d (blackTeam m p c)`.
  have hblack_le : ∀ (p : Fin B) (c : Bool),
      d (blackTeam m p c) (grayTeam m 0) + d (blackTeam m p c) (grayTeam m 1) +
      d (blackTeam m p c) (grayTeam m 6) + d (blackTeam m p c) (grayTeam m 7) +
      d (blackTeam m p c) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ c) +
      d (blackTeam m p c) (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ c) +
      (∑ pos ∈ Sbot,
        (d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
         d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true) +
         d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
         d (blackTeam m p c)
           (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true))) ≤
      starWeight d (blackTeam m p c) := by
    intro p c
    rw [starWeight_eq_sum]
    have hsplit := sum_teams_split hm
      (fun v => if v = blackTeam m p c then 0 else d (blackTeam m p c) v)
    have hstar : ∑ v ∈ Finset.univ.erase (blackTeam m p c), d (blackTeam m p c) v =
        ∑ v : Fin (4 * m + 2), if v = blackTeam m p c then 0 else d (blackTeam m p c) v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (blackTeam m p c))]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
    rw [hstar, hsplit]
    -- Gray part covers `{0, 1, 6, 7}` inside `Fin 8`!
    have hgray_part :
        d (blackTeam m p c) (grayTeam m 0) + d (blackTeam m p c) (grayTeam m 1) +
        d (blackTeam m p c) (grayTeam m 6) + d (blackTeam m p c) (grayTeam m 7) ≤
        ∑ j : Fin 8,
          if grayTeam m j = blackTeam m p c then 0 else d (blackTeam m p c) (grayTeam m j) := by
      simp only [grayTeam_ne_blackTeam hm, ↓reduceIte]
      rw [Fin.sum_univ_eight]
      have h2 := hnonneg (blackTeam m p c) (grayTeam m 2)
      have h3 := hnonneg (blackTeam m p c) (grayTeam m 3)
      have h4 := hnonneg (blackTeam m p c) (grayTeam m 4)
      have h5 := hnonneg (blackTeam m p c) (grayTeam m 5)
      linarith
    -- Black part: reindex `q : Fin B` by offset `δ : Fin B` via `q = (p + δ) % B`!
    have hblack_part :
        d (blackTeam m p c) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ c) +
        d (blackTeam m p c) (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ c) +
        (∑ pos ∈ Sbot,
          (d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true))) ≤
        ∑ q : Fin B,
          ((if blackTeam m q false = blackTeam m p c then 0
            else d (blackTeam m p c) (blackTeam m q false)) +
           (if blackTeam m q true = blackTeam m p c then 0
            else d (blackTeam m p c) (blackTeam m q true))) := by
      -- Reindex RHS by `δ : Fin B` with `q = (p + δ) % B`!
      let g (δ : Fin B) : ℝ :=
        (if blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ false = blackTeam m p c
          then 0 else d (blackTeam m p c)
            (blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ false)) +
        (if blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ true = blackTeam m p c
          then 0 else d (blackTeam m p c)
            (blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ true))
      have hreidx : ∑ q : Fin B,
          ((if blackTeam m q false = blackTeam m p c then 0
            else d (blackTeam m p c) (blackTeam m q false)) +
           (if blackTeam m q true = blackTeam m p c then 0
            else d (blackTeam m p c) (blackTeam m q true))) = ∑ δ : Fin B, g δ := by
        symm
        have := hrot p.val (fun q =>
          (if blackTeam m q false = blackTeam m p c then 0
            else d (blackTeam m p c) (blackTeam m q false)) +
          (if blackTeam m q true = blackTeam m p c then 0
            else d (blackTeam m p c) (blackTeam m q true)))
        rw [← this]
        refine Finset.sum_congr rfl fun δ _ => ?_
        simp only [g, Nat.add_comm δ.val p.val]
      rw [hreidx]
      have hg_nonneg : ∀ δ : Fin B, 0 ≤ g δ := fun δ =>
        add_nonneg (by split_ifs <;> [exact le_rfl; exact hnonneg _ _])
          (by split_ifs <;> [exact le_rfl; exact hnonneg _ _])
      have hg_of_ne0 : ∀ (δ : Fin B), δ.val ≠ 0 →
          g δ = d (blackTeam m p c)
              (blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ false) +
            d (blackTeam m p c)
              (blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ true) := by
        intro δ hδ0
        have hne : (⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) ≠ p := by
          intro heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have hp := p.isLt; have hδ := δ.isLt
          by_cases hlt : p.val + δ.val < B
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hlt' : p.val + δ.val - B < B := by omega
            rw [show p.val + δ.val = (p.val + δ.val - B) + B by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt'] at hv; omega
        have h1 : blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ false ≠
            blackTeam m p c := fun h => hne (blackTeam_inj h).1
        have h2 : blackTeam m ⟨(p.val + δ.val) % B, Nat.mod_lt _ (by omega)⟩ true ≠
            blackTeam m p c := fun h => hne (blackTeam_inj h).1
        simp [g, h1, h2]
      -- Disjoint subsets of `Fin B`: `{2, B - 2}`, `A_even = {2B - 2pos | pos ∈ Sbot}`,
      -- `A_odd = {2pos - B | pos ∈ Sbot}`!
      let S2 : Finset (Fin B) := {⟨2, by omega⟩, ⟨B - 2, by omega⟩}
      let Seven : Finset (Fin B) :=
        Sbot.image fun pos => ⟨(2 * B - 2 * pos.val) % B, Nat.mod_lt _ (by omega)⟩
      let Sodd : Finset (Fin B) := Sbot.image fun pos => ⟨2 * pos.val - B, by omega⟩
      have hdisj1 : Disjoint S2 Seven := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx1
        simp only [Seven, Sbot, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx2
        obtain ⟨pos, hpos, rfl⟩ := hx2
        have hlt : 2 * B - 2 * pos.val < B := by omega
        rcases hx1 with h | h <;>
          (have hv := congrArg Fin.val h; dsimp at hv; rw [Nat.mod_eq_of_lt hlt] at hv; omega)
      have hdisj2 : Disjoint S2 Sodd := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx1
        simp only [Sodd, Sbot, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx2
        obtain ⟨pos, hpos, rfl⟩ := hx2
        rcases hx1 with h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
      have hdisj3 : Disjoint Seven Sodd := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Seven, Sodd, Sbot, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx1 hx2
        obtain ⟨p1, hp1, rfl⟩ := hx1
        obtain ⟨p2, hp2, h2⟩ := hx2
        have hlt : 2 * B - 2 * p1.val < B := by omega
        have hv := congrArg Fin.val h2; dsimp at hv; rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      have hsub : (∑ δ ∈ S2, g δ) + (∑ δ ∈ Seven, g δ) + (∑ δ ∈ Sodd, g δ) ≤
          ∑ δ : Fin B, g δ := by
        rw [← Finset.sum_union hdisj1,
          ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj2, hdisj3⟩)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun δ _ _ => hg_nonneg δ
      have hS2_le :
          d (blackTeam m p c) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ c) +
          d (blackTeam m p c) (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ c) ≤
          ∑ δ ∈ S2, g δ := by
        have hne2 : (⟨2, by omega⟩ : Fin B) ≠ ⟨B - 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [show S2 = {⟨2, by omega⟩, ⟨B - 2, by omega⟩} from rfl,
          Finset.sum_pair hne2, hg_of_ne0 _ (by dsimp; omega), hg_of_ne0 _ (by dsimp; omega)]
        cases c <;>
          linarith [hnonneg (blackTeam m p false)
            (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ true),
            hnonneg (blackTeam m p false)
            (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ true),
            hnonneg (blackTeam m p true)
            (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ false),
            hnonneg (blackTeam m p true)
            (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ false)]
      have hSeven_eq : ∑ δ ∈ Seven, g δ = ∑ pos ∈ Sbot,
          (d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B,
               Nat.mod_lt _ (by omega)⟩ true)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun pos hpos => ?_
          simp only [Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
          have hlt : 2 * B - 2 * pos.val < B := by omega
          rw [hg_of_ne0 _ (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)]
          simp only [Nat.mod_eq_of_lt hlt]
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have h1 : 2 * B - 2 * x.val < B := by omega
          have h2 : 2 * B - 2 * y.val < B := by omega
          have hv := congrArg Fin.val hxy; dsimp at hv
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
          exact Fin.ext (by omega)
      have hSodd_eq : ∑ δ ∈ Sodd, g δ = ∑ pos ∈ Sbot,
          (d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun pos hpos => ?_
          simp only [Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
          exact hg_of_ne0 _ (by dsimp; omega)
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hv := congrArg Fin.val hxy; dsimp at hv
          exact Fin.ext (by omega)
      have hsum_add : ∑ pos ∈ Sbot,
          (d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true)) =
          (∑ δ ∈ Seven, g δ) + (∑ δ ∈ Sodd, g δ) := by
        rw [hSeven_eq, hSodd_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    linarith
  -- Assemble the full sum over all `n` teams!
  rw [totalStarWeight_eq_sum, sum_teams_split hm (starWeight d)]
  have hblack_tot := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
    add_le_add (hblack_le p false) (hblack_le p true)
  have hgray_tot :
      (∑ p : Fin B, (d (grayTeam m 0) (blackTeam m p false) +
        d (grayTeam m 0) (blackTeam m p true))) +
      (∑ p : Fin B, (d (grayTeam m 1) (blackTeam m p false) +
        d (grayTeam m 1) (blackTeam m p true))) +
      (∑ p : Fin B, (d (grayTeam m 6) (blackTeam m p false) +
        d (grayTeam m 6) (blackTeam m p true))) +
      (∑ p : Fin B, (d (grayTeam m 7) (blackTeam m p false) +
        d (grayTeam m 7) (blackTeam m p true))) ≤
      ∑ j : Fin 8, starWeight d (grayTeam m j) := by
    rw [Fin.sum_univ_eight]
    linarith [hgray_le 0, hgray_le 1, hgray_le 6, hgray_le 7,
      starWeight_nonneg hnonneg (grayTeam m 2), starWeight_nonneg hnonneg (grayTeam m 3),
      starWeight_nonneg hnonneg (grayTeam m 4), starWeight_nonneg hnonneg (grayTeam m 5)]
  -- Show `2 * ∑ r, lastBlockSurplus hm d r` equals the LHS of `hblack_tot + hgray_tot`!
  have heq_two : 2 * (∑ r : Fin B, lastBlockSurplus hm d r) =
      (∑ p : Fin B,
        ((d (blackTeam m p false) (grayTeam m 0) + d (blackTeam m p false) (grayTeam m 1) +
          d (blackTeam m p false) (grayTeam m 6) + d (blackTeam m p false) (grayTeam m 7) +
          d (blackTeam m p false) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ false) +
          d (blackTeam m p false)
            (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ false) +
          ∑ pos ∈ Sbot,
            (d (blackTeam m p false)
               (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
             d (blackTeam m p false)
               (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true) +
             d (blackTeam m p false)
               (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
             d (blackTeam m p false)
               (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true))) +
         (d (blackTeam m p true) (grayTeam m 0) + d (blackTeam m p true) (grayTeam m 1) +
          d (blackTeam m p true) (grayTeam m 6) + d (blackTeam m p true) (grayTeam m 7) +
          d (blackTeam m p true) (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ true) +
          d (blackTeam m p true)
            (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ true) +
          ∑ pos ∈ Sbot,
            (d (blackTeam m p true)
               (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
             d (blackTeam m p true)
               (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true) +
             d (blackTeam m p true)
               (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
             d (blackTeam m p true)
               (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true))))) +
      ((∑ p : Fin B, (d (grayTeam m 0) (blackTeam m p false) +
          d (grayTeam m 0) (blackTeam m p true))) +
       (∑ p : Fin B, (d (grayTeam m 1) (blackTeam m p false) +
        d (grayTeam m 1) (blackTeam m p true))) +
       (∑ p : Fin B, (d (grayTeam m 6) (blackTeam m p false) +
        d (grayTeam m 6) (blackTeam m p true))) +
       (∑ p : Fin B, (d (grayTeam m 7) (blackTeam m p false) +
          d (grayTeam m 7) (blackTeam m p true)))) := by
    rw [hLHS]
    have h2_0 : ∑ p : Fin B, d (blackTeam m p false)
        (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ false) =
        ∑ p : Fin B, d (blackTeam m p false)
        (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ false) :=
      hrev_pair 2 (by omega) false false
    have h2_1 : ∑ p : Fin B, d (blackTeam m p true)
        (blackTeam m ⟨(p.val + 2) % B, Nat.mod_lt _ (by omega)⟩ true) =
        ∑ p : Fin B, d (blackTeam m p true)
        (blackTeam m ⟨(p.val + (B - 2)) % B, Nat.mod_lt _ (by omega)⟩ true) :=
      hrev_pair 2 (by omega) true true
    have hbot_rev : ∀ pos ∈ Sbot, ∀ c₁ c₂ : Bool,
        ∑ p : Fin B, d (blackTeam m p c₁)
          (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ c₂) =
        ∑ p : Fin B, d (blackTeam m p c₂)
          (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ c₁) := by
      intro pos hpos c₁ c₂
      simp only [Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
      have h := hrev_pair (2 * B - 2 * pos.val) (by omega) c₁ c₂
      rw [show B - (2 * B - 2 * pos.val) = 2 * pos.val - B by omega] at h
      exact h
    -- Symmetry identities for gray-black pairs
    have hgb : ∀ (j : Fin 8) (c : Bool),
        ∑ p : Fin B, d (blackTeam m p c) (grayTeam m j) =
        ∑ p : Fin B, d (grayTeam m j) (blackTeam m p c) := fun j c =>
      Finset.sum_congr rfl fun p _ => hsymm _ _
    have hS4_pair :
        ∑ pos ∈ Sbot, ∑ p : Fin B, ∑ c : Bool,
          (d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true)) =
        ∑ p : Fin B, ∑ pos ∈ Sbot,
          (d (blackTeam m p false)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p false)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true) +
           d (blackTeam m p true)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p true)
             (blackTeam m ⟨(p.val + (2 * pos.val - B)) % B, Nat.mod_lt _ (by omega)⟩ true)) := by
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pos hpos => ?_
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      rw [hbot_rev pos hpos false false, hbot_rev pos hpos false true,
        hbot_rev pos hpos true false, hbot_rev pos hpos true true]
      ring
    have hS4_fwd :
        ∑ pos ∈ Sbot, ∑ p : Fin B, ∑ c : Bool,
          (d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p c)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true)) =
        ∑ p : Fin B, ∑ pos ∈ Sbot,
          (d (blackTeam m p false)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p false)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ true) +
           d (blackTeam m p true)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (blackTeam m p true)
             (blackTeam m ⟨(p.val + (2 * B - 2 * pos.val)) % B,
               Nat.mod_lt _ (by omega)⟩ true)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun pos _ => by
        simp only [Fintype.sum_bool]; ring
    -- Combine by expanding `Fintype.sum_bool` and `Finset.sum_add_distrib`!
    simp only [Fintype.sum_bool, Finset.sum_add_distrib] at hS4_fwd hS4_pair ⊢
    linarith [h2_0, h2_1, hgb 0 false, hgb 0 true, hgb 1 false, hgb 1 true,
      hgb 6 false, hgb 6 true, hgb 7 false, hgb 7 true, hS4_fwd, hS4_pair]
  linarith

/-! ### Phase 1 total block-surplus bound (`eq. (3)` + gray surplus + `lastBlockSurplus`) -/

private theorem phase1_gray_surplus_le {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (r b : Fin (2 * m - 3)) :
    let B := 2 * m - 3
    let bt (pos : Fin B) (c : Bool) := blackTeam m (pairAt r b pos) c
    ∑ j : Fin 8, blockSurplus d (imahoriSchedule m hm r).toDRRSchedule
        (grayTeam m j) b.val (by omega) ≤
      2 * d (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) +
      2 * d (bt ⟨m - 2, by omega⟩ false) (bt ⟨m - 2, by omega⟩ true) +
      (d (grayTeam m 4) (bt ⟨0, by omega⟩ false) + d (grayTeam m 4) (bt ⟨0, by omega⟩ true) +
       d (grayTeam m 5) (bt ⟨0, by omega⟩ false) + d (grayTeam m 5) (bt ⟨0, by omega⟩ true)) +
      (if b.val = 2 * m - 4 then
        d (grayTeam m 6) (bt ⟨1, by omega⟩ false) + d (grayTeam m 6) (bt ⟨1, by omega⟩ true)
      else d (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true)) +
      d (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨2 * m - 4, by omega⟩ true) := by
  intro B bt
  set S := (imahoriSchedule m hm r).toDRRSchedule
  have hS0 : ∀ i, (S.opp i ⟨4 * b.val + 0, by omega⟩, S.isHome i ⟨4 * b.val + 0, by omega⟩) =
      phase1Game m hm r b 0 i := fun i => imahoriSchedule_phase1 hm r b 0 i
  have hS1 : ∀ i, (S.opp i ⟨4 * b.val + 1, by omega⟩, S.isHome i ⟨4 * b.val + 1, by omega⟩) =
      phase1Game m hm r b 1 i := fun i => imahoriSchedule_phase1 hm r b 1 i
  have hS2 : ∀ i, (S.opp i ⟨4 * b.val + 2, by omega⟩, S.isHome i ⟨4 * b.val + 2, by omega⟩) =
      phase1Game m hm r b 2 i := fun i => imahoriSchedule_phase1 hm r b 2 i
  have hS3 : ∀ i, (S.opp i ⟨4 * b.val + 3, by omega⟩, S.isHome i ⟨4 * b.val + 3, by omega⟩) =
      phase1Game m hm r b 3 i := fun i => imahoriSchedule_phase1 hm r b 3 i
  have hg01 : blockSurplus d S (grayTeam m 0) b.val (by omega) +
      blockSurplus d S (grayTeam m 1) b.val (by omega) ≤
      2 * d (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) := by
    by_cases hlast : b.val = 2 * m - 4
    · have h0 : blockSurplus d S (grayTeam m 0) b.val (by omega) ≤
          d (bt ⟨m - 1, by omega⟩ true) (bt ⟨m - 1, by omega⟩ false) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_gray0]; simp only [hlast, ↓reduceIte]; rfl
      have h1 : blockSurplus d S (grayTeam m 1) b.val (by omega) ≤
          d (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_gray1]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (bt _ true) (bt _ false)] at h0; linarith
    · have h0 : blockSurplus d S (grayTeam m 0) b.val (by omega) ≤
          d (bt ⟨m - 1, by omega⟩ false) (bt ⟨m - 1, by omega⟩ true) := by
        refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_gray0]; simp only [hlast, ↓reduceIte]; rfl
      have h1 : blockSurplus d S (grayTeam m 1) b.val (by omega) ≤
          d (bt ⟨m - 1, by omega⟩ true) (bt ⟨m - 1, by omega⟩ false) := by
        refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_gray1]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (bt _ true) (bt _ false)] at h1; linarith
  have hg23 : blockSurplus d S (grayTeam m 2) b.val (by omega) +
      blockSurplus d S (grayTeam m 3) b.val (by omega) ≤
      2 * d (bt ⟨m - 2, by omega⟩ false) (bt ⟨m - 2, by omega⟩ true) := by
    have h2 : blockSurplus d S (grayTeam m 2) b.val (by omega) ≤
        d (bt ⟨m - 2, by omega⟩ true) (bt ⟨m - 2, by omega⟩ false) := by
      refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3]); rw [phase1Game_gray2]; rfl
    have h3 : blockSurplus d S (grayTeam m 3) b.val (by omega) ≤
        d (bt ⟨m - 2, by omega⟩ false) (bt ⟨m - 2, by omega⟩ true) := by
      refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3]); rw [phase1Game_gray3]; rfl
    rw [hsymm (bt _ true) (bt _ false)] at h2; linarith
  have hg45 : blockSurplus d S (grayTeam m 4) b.val (by omega) +
      blockSurplus d S (grayTeam m 5) b.val (by omega) ≤
      d (grayTeam m 4) (bt ⟨0, by omega⟩ false) + d (grayTeam m 4) (bt ⟨0, by omega⟩ true) +
      d (grayTeam m 5) (bt ⟨0, by omega⟩ false) + d (grayTeam m 5) (bt ⟨0, by omega⟩ true) := by
    have h4 : blockSurplus d S (grayTeam m 4) b.val (by omega) ≤
        d (grayTeam m 4) (bt ⟨0, by omega⟩ false) + d (grayTeam m 4) (bt ⟨0, by omega⟩ true) := by
      refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3]); rw [phase1Game_gray4]; rfl
    have h5 : blockSurplus d S (grayTeam m 5) b.val (by omega) ≤
        d (grayTeam m 5) (bt ⟨0, by omega⟩ true) + d (grayTeam m 5) (bt ⟨0, by omega⟩ false) := by
      refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3]); rw [phase1Game_gray5]; rfl
    linarith
  have hg6 : blockSurplus d S (grayTeam m 6) b.val (by omega) ≤
      if b.val = 2 * m - 4 then
        d (grayTeam m 6) (bt ⟨1, by omega⟩ false) + d (grayTeam m 6) (bt ⟨1, by omega⟩ true)
      else d (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true) := by
    split_ifs with hlast
    · refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals
        (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
        rw [phase1Game_gray6]; simp only [hlast, ↓reduceIte]; rfl
    · refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals
        (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
        rw [phase1Game_gray6]; simp only [hlast, ↓reduceIte]; rfl
  have hg7 : blockSurplus d S (grayTeam m 7) b.val (by omega) ≤
      d (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨2 * m - 4, by omega⟩ true) := by
    by_cases hlast : b.val = 2 * m - 4
    · have h7 : blockSurplus d S (grayTeam m 7) b.val (by omega) ≤
          d (bt ⟨2 * m - 4, by omega⟩ true) (bt ⟨2 * m - 4, by omega⟩ false) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_gray7]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (bt _ true) (bt _ false)] at h7; exact h7
    · refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals
        (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
        rw [phase1Game_gray7]; simp only [hlast, ↓reduceIte]; rfl
  rw [Fin.sum_univ_eight]
  linarith

theorem phase1_block_surplus_le {m : ℕ} (hm : 4 ≤ m)
    {d : Fin (4 * m + 2) → Fin (4 * m + 2) → ℝ}
    (hnonneg : ∀ u v, 0 ≤ d u v) (hsymm : ∀ u v, d u v = d v u)
    (r b : Fin (2 * m - 3)) :
    let B := 2 * m - 3
    let bt (pos : Fin B) (c : Bool) := blackTeam m (pairAt r b pos) c
    ∑ i : Fin (4 * m + 2),
      blockSurplus d (imahoriSchedule m hm r).toDRRSchedule i b.val (by omega) ≤
      2 * matchingWeight d (stdMatching (⟨2 * m + 1, by omega⟩ : Even (4 * m + 2))) +
      (∑ c : Bool,
        (d (grayTeam m 2) (bt ⟨m - 2, by omega⟩ c) + d (grayTeam m 3) (bt ⟨m - 2, by omega⟩ c) +
         d (grayTeam m 4) (bt ⟨0, by omega⟩ c) + d (grayTeam m 5) (bt ⟨0, by omega⟩ c) +
         d (grayTeam m 6) (bt ⟨2 * m - 4, by omega⟩ c) +
         d (grayTeam m 7) (bt ⟨1, by omega⟩ c))) +
      (if b.val = 2 * m - 4 then lastBlockSurplus hm d r else 0) := by
  intro B bt
  set S := (imahoriSchedule m hm r).toDRRSchedule
  have hS0 : ∀ i, (S.opp i ⟨4 * b.val + 0, by omega⟩, S.isHome i ⟨4 * b.val + 0, by omega⟩) =
      phase1Game m hm r b 0 i := fun i => imahoriSchedule_phase1 hm r b 0 i
  have hS1 : ∀ i, (S.opp i ⟨4 * b.val + 1, by omega⟩, S.isHome i ⟨4 * b.val + 1, by omega⟩) =
      phase1Game m hm r b 1 i := fun i => imahoriSchedule_phase1 hm r b 1 i
  have hS2 : ∀ i, (S.opp i ⟨4 * b.val + 2, by omega⟩, S.isHome i ⟨4 * b.val + 2, by omega⟩) =
      phase1Game m hm r b 2 i := fun i => imahoriSchedule_phase1 hm r b 2 i
  have hS3 : ∀ i, (S.opp i ⟨4 * b.val + 3, by omega⟩, S.isHome i ⟨4 * b.val + 3, by omega⟩) =
      phase1Game m hm r b 3 i := fun i => imahoriSchedule_phase1 hm r b 3 i
  have heven : Even (4 * m + 2) := ⟨2 * m + 1, by omega⟩
  have hM_eq : matchingWeight d (stdMatching heven) =
      (∑ p : Fin B, d (blackTeam m p false) (blackTeam m p true)) +
      (d (grayTeam m 0) (grayTeam m 1) + d (grayTeam m 2) (grayTeam m 3) +
       d (grayTeam m 4) (grayTeam m 5) + d (grayTeam m 6) (grayTeam m 7)) := by
    rw [matchingWeight_stdMatching heven hsymm]
    have hhalf : (4 * m + 2) / 2 = B + 4 := by dsimp [B]; omega
    let e : Fin ((4 * m + 2) / 2) ≃ Fin (B + 4) := finCongr hhalf
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => by
        congr 1 <;> exact Fin.ext (by simp [e, blackTeam_val])
    · rw [Fin.sum_univ_four]
      simp only [Fin.natAdd]
      congr 1 <;> [congr 1 <;> [congr 1; skip]; skip] <;>
        congr 1 <;> exact Fin.ext (by simp [e, grayTeam_val hm, B]; omega)
  have hM_rot : ∑ pos : Fin B, d (bt pos false) (bt pos true) =
      ∑ p : Fin B, d (blackTeam m p false) (blackTeam m p true) :=
    sum_pairAt_pos r b fun p => d (blackTeam m p false) (blackTeam m p true)
  -- Pointwise bounds on `blockSurplus` for every black team at `pos` and every gray team `j`!
  have hb_pos0 : blockSurplus d S (bt ⟨0, by omega⟩ false) b.val (by omega) +
      blockSurplus d S (bt ⟨0, by omega⟩ true) b.val (by omega) ≤
      2 * d (grayTeam m 4) (grayTeam m 5) := by
    have hF : blockSurplus d S (bt ⟨0, by omega⟩ false) b.val (by omega) ≤
        d (grayTeam m 5) (grayTeam m 4) := by
      refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3]); rw [phase1Game_black_pos0]; rfl
    have hT : blockSurplus d S (bt ⟨0, by omega⟩ true) b.val (by omega) ≤
        d (grayTeam m 4) (grayTeam m 5) := by
      refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3]); rw [phase1Game_black_pos0]; rfl
    rw [hsymm (grayTeam m 5) (grayTeam m 4)] at hF
    linarith
  have hb_pos1 : blockSurplus d S (bt ⟨1, by omega⟩ false) b.val (by omega) +
      blockSurplus d S (bt ⟨1, by omega⟩ true) b.val (by omega) ≤
      d (grayTeam m 6) (bt ⟨2 * m - 4, by omega⟩ false) +
      d (grayTeam m 6) (bt ⟨2 * m - 4, by omega⟩ true) := by
    by_cases hlast : b.val = 2 * m - 4
    · have hF : blockSurplus d S (bt ⟨1, by omega⟩ false) b.val (by omega) ≤
          d (bt ⟨2 * m - 4, by omega⟩ false) (grayTeam m 6) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_pos1]; simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt ⟨1, by omega⟩ true) b.val (by omega) ≤
          d (grayTeam m 6) (bt ⟨2 * m - 4, by omega⟩ true) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_pos1]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm _ (grayTeam m 6)] at hF; linarith
    · have hF : blockSurplus d S (bt ⟨1, by omega⟩ false) b.val (by omega) ≤
          d (grayTeam m 6) (bt ⟨2 * m - 4, by omega⟩ false) := by
        refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_pos1]; simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt ⟨1, by omega⟩ true) b.val (by omega) ≤
          d (bt ⟨2 * m - 4, by omega⟩ true) (grayTeam m 6) := by
        refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_pos1]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm _ (grayTeam m 6)] at hT; linarith
  have hb_posLast : blockSurplus d S (bt ⟨2 * m - 4, by omega⟩ false) b.val (by omega) +
      blockSurplus d S (bt ⟨2 * m - 4, by omega⟩ true) b.val (by omega) ≤
      if b.val = 2 * m - 4 then
        (d (bt ⟨2 * m - 4, by omega⟩ false) (grayTeam m 7) +
         d (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨1, by omega⟩ false)) +
        (d (bt ⟨2 * m - 4, by omega⟩ true) (grayTeam m 7) +
         d (bt ⟨2 * m - 4, by omega⟩ true) (bt ⟨1, by omega⟩ true))
      else
        d (grayTeam m 7) (bt ⟨1, by omega⟩ false) +
        d (grayTeam m 7) (bt ⟨1, by omega⟩ true) := by
    split_ifs with hlast
    · have hF : blockSurplus d S (bt ⟨2 * m - 4, by omega⟩ false) b.val (by omega) ≤
          d (bt ⟨2 * m - 4, by omega⟩ false) (grayTeam m 7) +
          d (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨1, by omega⟩ false) := by
        refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posLast]; simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt ⟨2 * m - 4, by omega⟩ true) b.val (by omega) ≤
          d (bt ⟨2 * m - 4, by omega⟩ true) (bt ⟨1, by omega⟩ true) +
          d (bt ⟨2 * m - 4, by omega⟩ true) (grayTeam m 7) := by
        refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posLast]; simp only [hlast, ↓reduceIte]; rfl
      linarith
    · have hF : blockSurplus d S (bt ⟨2 * m - 4, by omega⟩ false) b.val (by omega) ≤
          d (grayTeam m 7) (bt ⟨1, by omega⟩ false) := by
        refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posLast]; simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt ⟨2 * m - 4, by omega⟩ true) b.val (by omega) ≤
          d (bt ⟨1, by omega⟩ true) (grayTeam m 7) := by
        refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posLast]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm _ (grayTeam m 7)] at hT; linarith
  have hb_posTR : blockSurplus d S (bt ⟨m - 2, by omega⟩ false) b.val (by omega) +
      blockSurplus d S (bt ⟨m - 2, by omega⟩ true) b.val (by omega) ≤
      d (grayTeam m 2) (bt ⟨m - 2, by omega⟩ false) +
      d (grayTeam m 3) (bt ⟨m - 2, by omega⟩ false) +
      d (grayTeam m 2) (bt ⟨m - 2, by omega⟩ true) +
      d (grayTeam m 3) (bt ⟨m - 2, by omega⟩ true) := by
    have hF : blockSurplus d S (bt ⟨m - 2, by omega⟩ false) b.val (by omega) ≤
        d (bt ⟨m - 2, by omega⟩ false) (grayTeam m 2) +
        d (bt ⟨m - 2, by omega⟩ false) (grayTeam m 3) := by
      refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals
        (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
        rw [phase1Game_black_posTR]; rfl
    have hT : blockSurplus d S (bt ⟨m - 2, by omega⟩ true) b.val (by omega) ≤
        d (bt ⟨m - 2, by omega⟩ true) (grayTeam m 3) +
        d (bt ⟨m - 2, by omega⟩ true) (grayTeam m 2) := by
      refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
      all_goals
        (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
        rw [phase1Game_black_posTR]; rfl
    rw [hsymm _ (grayTeam m 2), hsymm _ (grayTeam m 3)] at hF hT; linarith
  have hb_posBR : blockSurplus d S (bt ⟨m - 1, by omega⟩ false) b.val (by omega) +
      blockSurplus d S (bt ⟨m - 1, by omega⟩ true) b.val (by omega) ≤
      if b.val = 2 * m - 4 then
        (d (bt ⟨m - 1, by omega⟩ false) (grayTeam m 0) +
         d (bt ⟨m - 1, by omega⟩ false) (grayTeam m 1)) +
        (d (bt ⟨m - 1, by omega⟩ true) (grayTeam m 0) +
         d (bt ⟨m - 1, by omega⟩ true) (grayTeam m 1))
      else 2 * d (grayTeam m 0) (grayTeam m 1) := by
    split_ifs with hlast
    · have hF : blockSurplus d S (bt ⟨m - 1, by omega⟩ false) b.val (by omega) ≤
          d (bt ⟨m - 1, by omega⟩ false) (grayTeam m 0) +
          d (bt ⟨m - 1, by omega⟩ false) (grayTeam m 1) := by
        refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posBR]; simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt ⟨m - 1, by omega⟩ true) b.val (by omega) ≤
          d (bt ⟨m - 1, by omega⟩ true) (grayTeam m 1) +
          d (bt ⟨m - 1, by omega⟩ true) (grayTeam m 0) := by
        refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posBR]; simp only [hlast, ↓reduceIte]; rfl
      linarith
    · have hF : blockSurplus d S (bt ⟨m - 1, by omega⟩ false) b.val (by omega) ≤
          d (grayTeam m 0) (grayTeam m 1) := by
        refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posBR]; simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt ⟨m - 1, by omega⟩ true) b.val (by omega) ≤
          d (grayTeam m 1) (grayTeam m 0) := by
        refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [phase1Game_black_posBR]; simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (grayTeam m 1) (grayTeam m 0)] at hT; linarith
  have hb_top : ∀ (pos : Fin B) (_ : 2 ≤ pos.val) (_ : pos.val ≤ m - 3),
      blockSurplus d S (bt pos false) b.val (by omega) +
      blockSurplus d S (bt pos true) b.val (by omega) ≤
      2 * d (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) := by
    intro pos hk1 hk2
    by_cases hlast : b.val = 2 * m - 4
    · have hF : blockSurplus d S (bt pos false) b.val (by omega) ≤
          d (bt ⟨B - pos.val, by omega⟩ true) (bt ⟨B - pos.val, by omega⟩ false) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos false = blackTeam m (pairAt r b ⟨pos.val, pos.isLt⟩) false from rfl,
            phase1Game_black_top hm r b _ pos.val hk1 hk2 false]
          simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt pos true) b.val (by omega) ≤
          d (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) := by
        refine blockSurplus_le_of_HAAH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos true = blackTeam m (pairAt r b ⟨pos.val, pos.isLt⟩) true from rfl,
            phase1Game_black_top hm r b _ pos.val hk1 hk2 true]
          simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (bt _ true) (bt _ false)] at hF; linarith
    · have hF : blockSurplus d S (bt pos false) b.val (by omega) ≤
          d (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) := by
        refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos false = blackTeam m (pairAt r b ⟨pos.val, pos.isLt⟩) false from rfl,
            phase1Game_black_top hm r b _ pos.val hk1 hk2 false]
          simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt pos true) b.val (by omega) ≤
          d (bt ⟨B - pos.val, by omega⟩ true) (bt ⟨B - pos.val, by omega⟩ false) := by
        refine blockSurplus_le_of_HHAA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos true = blackTeam m (pairAt r b ⟨pos.val, pos.isLt⟩) true from rfl,
            phase1Game_black_top hm r b _ pos.val hk1 hk2 true]
          simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (bt _ true) (bt _ false)] at hT; linarith
  have hb_bot : ∀ (pos : Fin B) (_ : m ≤ pos.val) (_ : pos.val ≤ 2 * m - 5),
      blockSurplus d S (bt pos false) b.val (by omega) +
      blockSurplus d S (bt pos true) b.val (by omega) ≤
      if b.val = 2 * m - 4 then
        (d (bt pos false) (bt ⟨B - pos.val, by omega⟩ false) +
         d (bt pos false) (bt ⟨B - pos.val, by omega⟩ true)) +
        (d (bt pos true) (bt ⟨B - pos.val, by omega⟩ false) +
         d (bt pos true) (bt ⟨B - pos.val, by omega⟩ true))
      else 2 * d (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) := by
    intro pos hm1 hm2
    let k := B - pos.val
    have hk1 : 2 ≤ k := by omega
    have hk2 : k ≤ m - 3 := by omega
    have hpos : pos = ⟨2 * m - 3 - k, by omega⟩ := Fin.ext (by dsimp [k, B]; omega)
    split_ifs with hlast
    · have hF : blockSurplus d S (bt pos false) b.val (by omega) ≤
          d (bt pos false) (bt ⟨B - pos.val, by omega⟩ false) +
          d (bt pos false) (bt ⟨B - pos.val, by omega⟩ true) := by
        refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos false =
            blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false from by rw [← hpos],
            phase1Game_black_bot hm r b _ k hk1 hk2 false]
          simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt pos true) b.val (by omega) ≤
          d (bt pos true) (bt ⟨B - pos.val, by omega⟩ true) +
          d (bt pos true) (bt ⟨B - pos.val, by omega⟩ false) := by
        refine blockSurplus_le_of_AHHA hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos true =
            blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true from by rw [← hpos],
            phase1Game_black_bot hm r b _ k hk1 hk2 true]
          simp only [hlast, ↓reduceIte]; rfl
      linarith
    · have hF : blockSurplus d S (bt pos false) b.val (by omega) ≤
          d (bt ⟨B - pos.val, by omega⟩ false) (bt ⟨B - pos.val, by omega⟩ true) := by
        refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos false =
            blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) false from by rw [← hpos],
            phase1Game_black_bot hm r b _ k hk1 hk2 false]
          simp only [hlast, ↓reduceIte]; rfl
      have hT : blockSurplus d S (bt pos true) b.val (by omega) ≤
          d (bt ⟨B - pos.val, by omega⟩ true) (bt ⟨B - pos.val, by omega⟩ false) := by
        refine blockSurplus_le_of_AAHH hnonneg hsymm S _ b.val (by omega) _ _ ?_ ?_ ?_ ?_
        all_goals
          (first | rw [hS0] | rw [hS1] | rw [hS2] | rw [hS3])
          rw [show bt pos true =
            blackTeam m (pairAt r b ⟨2 * m - 3 - k, by omega⟩) true from by rw [← hpos],
            phase1Game_black_bot hm r b _ k hk1 hk2 true]
          simp only [hlast, ↓reduceIte]; rfl
      rw [hsymm (bt _ true) (bt _ false)] at hT; linarith
  have hgray := phase1_gray_surplus_le hm hnonneg hsymm r b
  dsimp only at hgray
  -- Sum black teams by reindexing via `pos ↦ pairAt r b pos`!
  rw [sum_teams_split hm, ← sum_pairAt_pos r b
    (fun p => blockSurplus d S (blackTeam m p false) b.val (by omega) +
      blockSurplus d S (blackTeam m p true) b.val (by omega))]
  -- Partition `Fin B` into the 5 special positions `{0, 1, B-1, m-2, m-1}`, `Stop`, and `Sbot`!
  let Stop : Finset (Fin B) :=
    Finset.univ.filter (fun pos : Fin B => 2 ≤ pos.val ∧ pos.val ≤ m - 3)
  let Sbot : Finset (Fin B) :=
    Finset.univ.filter (fun pos : Fin B => m ≤ pos.val ∧ pos.val ≤ 2 * m - 5)
  let Sspec : Finset (Fin B) :=
    {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * m - 4, by omega⟩, ⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩}
  have hpart : ∀ f : Fin B → ℝ,
      (∑ pos : Fin B, f pos) =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2 * m - 4, by omega⟩ +
        f ⟨m - 2, by omega⟩ + f ⟨m - 1, by omega⟩ +
        (∑ pos ∈ Stop, f pos) + (∑ pos ∈ Sbot, f pos) := by
    intro f
    have hunion : Sspec ∪ Stop ∪ Sbot = Finset.univ := by
      ext pos
      simp only [Sspec, Stop, Sbot, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hp := pos.isLt
      by_cases h0 : pos.val = 0
      · left; left; left; exact Fin.ext h0
      · by_cases h1 : pos.val = 1
        · left; left; right; left; exact Fin.ext h1
        · by_cases hL : pos.val = 2 * m - 4
          · left; left; right; right; left; exact Fin.ext hL
          · by_cases hTR : pos.val = m - 2
            · left; left; right; right; right; left; exact Fin.ext hTR
            · by_cases hBR : pos.val = m - 1
              · left; left; right; right; right; right; exact Fin.ext hBR
              · by_cases htop : pos.val ≤ m - 3
                · left; right; omega
                · right; omega
    have hd1 : Disjoint Sspec Stop := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Sspec, Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Stop, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> dsimp at hx2 <;> omega
    have hd2 : Disjoint (Sspec ∪ Stop) Sbot := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Sspec, Stop, Sbot, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with hspec | htop
      · rcases hspec with rfl | rfl | rfl | rfl | rfl <;> dsimp at hx2 <;> omega
      · omega
    rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hsp : ∑ pos ∈ Sspec, f pos =
        f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2 * m - 4, by omega⟩ +
        f ⟨m - 2, by omega⟩ + f ⟨m - 1, by omega⟩ := by
      simp only [Sspec]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_singleton]
      · ring
      · simp only [Finset.mem_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    linarith
  -- Bijection `pos ↦ (B - pos) % B` swaps `Stop` and `Sbot`!
  have hswap : ∀ {A C : Finset (Fin B)},
      (∀ pos ∈ A, 1 ≤ pos.val ∧ ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ ∈ C) →
      (∀ pos ∈ C, 1 ≤ pos.val ∧ ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ ∈ A) →
      ∑ pos ∈ A, d (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ false)
          (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ true) =
        ∑ pos ∈ C, d (bt pos false) (bt pos true) := by
    intro A C hAC hCA
    refine Finset.sum_bij (fun pos _ => ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_
    · exact fun pos hpos => (hAC pos hpos).2
    · intro x hx y hy h
      have hv := congrArg Fin.val h; dsimp at hv
      have hx1 := (hAC x hx).1; have hy1 := (hAC y hy).1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact Fin.ext (by omega)
    · intro pos hpos
      have hc := hCA pos hpos
      have hc1 := hc.1
      refine ⟨⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩, hc.2, Fin.ext ?_⟩
      have hlt : B - pos.val < B := by omega
      dsimp
      rw [Nat.mod_eq_of_lt hlt, show B - (B - pos.val) = pos.val by omega,
        Nat.mod_eq_of_lt pos.isLt]
    · exact fun _ _ => rfl
  have hswap_top : ∑ pos ∈ Stop,
      d (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ false)
        (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ true) =
      ∑ pos ∈ Sbot, d (bt pos false) (bt pos true) :=
    hswap
      (fun pos hpos => by
        simp only [Stop, Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (fun pos hpos => by
        simp only [Stop, Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hswap_bot : ∑ pos ∈ Sbot,
      d (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ false)
        (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ true) =
      ∑ pos ∈ Stop, d (bt pos false) (bt pos true) :=
    hswap
      (fun pos hpos => by
        simp only [Stop, Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (fun pos hpos => by
        simp only [Stop, Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos ⊢
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
  -- Combine all black + gray bounds!
  rw [hpart (fun pos => blockSurplus d S (bt pos false) b.val (by omega) +
    blockSurplus d S (bt pos true) b.val (by omega)), hM_eq, ← hM_rot,
    hpart (fun pos => d (bt pos false) (bt pos true))]
  have htop_sum : ∑ pos ∈ Stop, (blockSurplus d S (bt pos false) b.val (by omega) +
      blockSurplus d S (bt pos true) b.val (by omega)) ≤
      2 * ∑ pos ∈ Sbot, d (bt pos false) (bt pos true) := by
    rw [← hswap_top, Finset.mul_sum]
    refine Finset.sum_le_sum fun pos hpos => ?_
    simp only [Stop, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
    have heq_pos : (⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) =
        ⟨B - pos.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [heq_pos]
    exact hb_top pos hpos.1 hpos.2
  by_cases hlast : b.val = 2 * m - 4
  · have hb_eq : b = ⟨2 * m - 4, by omega⟩ := Fin.ext hlast
    have hif : (b.val = 2 * m - 4) = True := propext (iff_true_intro hlast)
    have hbot_sum : ∑ pos ∈ Sbot, (blockSurplus d S (bt pos false) b.val (by omega) +
        blockSurplus d S (bt pos true) b.val (by omega)) ≤
        ∑ pos ∈ Sbot, ∑ c : Bool,
          (d (bt pos c) (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (bt pos c) (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ true)) := by
      refine Finset.sum_le_sum fun pos hpos => ?_
      simp only [Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
      have heq_pos : (⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) =
          ⟨B - pos.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [heq_pos]
      have h := hb_bot pos hpos.1 hpos.2
      simp only [hif, ↓reduceIte] at h
      rw [Fintype.sum_bool]
      linarith
    have hlbs_eq : lastBlockSurplus hm d r =
        ((d (bt ⟨m - 1, by omega⟩ false) (grayTeam m 0) +
          d (bt ⟨m - 1, by omega⟩ false) (grayTeam m 1)) +
         (d (bt ⟨m - 1, by omega⟩ true) (grayTeam m 0) +
          d (bt ⟨m - 1, by omega⟩ true) (grayTeam m 1))) +
        ((d (bt ⟨2 * m - 4, by omega⟩ false) (grayTeam m 7) +
          d (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨1, by omega⟩ false)) +
         (d (bt ⟨2 * m - 4, by omega⟩ true) (grayTeam m 7) +
          d (bt ⟨2 * m - 4, by omega⟩ true) (bt ⟨1, by omega⟩ true))) +
        (d (grayTeam m 6) (bt ⟨1, by omega⟩ false) + d (grayTeam m 6) (bt ⟨1, by omega⟩ true)) +
        ∑ pos ∈ Sbot, ∑ c : Bool,
          (d (bt pos c) (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ false) +
           d (bt pos c) (bt ⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ true)) := by
      unfold lastBlockSurplus
      simp only [bt, Sbot, hb_eq]
      rw [Fintype.sum_bool, Fintype.sum_bool]
      ring
    simp only [hif, ↓reduceIte] at hb_posLast hb_posBR hgray
    simp only [hif, ↓reduceIte, Fintype.sum_bool]
    have hnn_top : 0 ≤ ∑ pos ∈ Stop, d (bt pos false) (bt pos true) :=
      Finset.sum_nonneg fun _ _ => hnonneg _ _
    linarith [hb_pos0, hb_pos1, hb_posLast, hb_posTR, hb_posBR, htop_sum, hbot_sum,
      hgray, hlbs_eq,
      hnonneg (bt ⟨0, by omega⟩ false) (bt ⟨0, by omega⟩ true),
      hnonneg (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true),
      hnonneg (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨2 * m - 4, by omega⟩ true),
      hnonneg (grayTeam m 0) (grayTeam m 1), hnonneg (grayTeam m 2) (grayTeam m 3),
      hnonneg (grayTeam m 6) (grayTeam m 7),
      hnonneg (grayTeam m 7) (bt ⟨1, by omega⟩ false),
      hnonneg (grayTeam m 7) (bt ⟨1, by omega⟩ true), hnn_top]
  · have hbot_sum : ∑ pos ∈ Sbot, (blockSurplus d S (bt pos false) b.val (by omega) +
        blockSurplus d S (bt pos true) b.val (by omega)) ≤
        2 * ∑ pos ∈ Stop, d (bt pos false) (bt pos true) := by
      rw [← hswap_bot, Finset.mul_sum]
      refine Finset.sum_le_sum fun pos hpos => ?_
      simp only [Sbot, Finset.mem_filter, Finset.mem_univ, true_and] at hpos
      have heq_pos : (⟨(B - pos.val) % B, Nat.mod_lt _ (by omega)⟩ : Fin B) =
          ⟨B - pos.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [heq_pos]
      have h := hb_bot pos hpos.1 hpos.2
      simp only [hlast, ↓reduceIte] at h
      exact h
    simp only [hlast, ↓reduceIte] at hb_posLast hb_posBR hgray
    simp only [hlast, ↓reduceIte, Fintype.sum_bool]
    linarith [hb_pos0, hb_pos1, hb_posLast, hb_posTR, hb_posBR, htop_sum, hbot_sum, hgray,
      hnonneg (bt ⟨0, by omega⟩ false) (bt ⟨0, by omega⟩ true),
      hnonneg (bt ⟨1, by omega⟩ false) (bt ⟨1, by omega⟩ true),
      hnonneg (bt ⟨2 * m - 4, by omega⟩ false) (bt ⟨2 * m - 4, by omega⟩ true),
      hnonneg (grayTeam m 2) (grayTeam m 3), hnonneg (grayTeam m 6) (grayTeam m 7)]


end Papers.arxiv_2108_08444

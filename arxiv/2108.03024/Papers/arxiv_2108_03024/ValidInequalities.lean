module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Sinnl,
   "An iterative exact algorithm for the weighted fair sequences problem",
   arXiv:2108.03024 (v1), https://arxiv.org/abs/2108.03024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2108_03024.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Weighted Fair Sequences: Valid Inequalities, Variable Fixings, and Demand Lifting

This module formalizes Section 2.2 (``) of Markus Sinnl, *"An iterative exact
algorithm for the weighted fair sequences problem"*, `arXiv:2108.03024v1`
(`wfs-techreport.tex`, lines 211–270):

1. Adjacent-duplicate deletion (`HasAdjacentDup`, `exists_adjacent_delete`) and reduction to
   sequences without cyclically adjacent duplicates (`exists_noAdjacentDup_le_wfsObj`).
2. Observation 1 (``) upper bounds on occurrence counts
   (`occCount_le_half_of_not_hasAdjacentDup`, `occCount_le_sub_sum_erase`,
   `occCount_le_sub_card_add_one`), Observation 2 (``) fixing of adjacent
   predecessor/successor variables (`canonicalP_eq_zero_of_adjacent`,
   `canonicalS_eq_zero_of_adjacent`), global exactness of Algorithm 1 under unit-bounded demands
   (`iterAlgNoAdjVal_eq_wfsOptVal`), and compiling counterexamples on genuine carriers for the
   two source discrepancies in Section 2.2 (`counterexample_obs1_T_minus_n_minus_1` and
   `counterexample_obs1_obs2_high_demand`).
3. Observation 3 (``) objective-based variable fixing
   (`p_eq_zero_of_objfixing`, `s_eq_zero_of_objfixing`).
4. The objective cutoff `cutoffTheta` ($\theta(z^*)$, `wfs-techreport.tex`, line 240) and its
   validity for improving sequences and MIP solutions (`wfsObj_le_cutoffTheta`,
   `sum_objpred_le_cutoffTheta`, `sum_objsucc_le_cutoffTheta`, `exists_mip_le_cutoffTheta`).
5. Observation 4 (``) lifted minimum occurrences (`liftedDemand`,
   `liftedDemand_le_occCount`, `liftedDemand_le_sum_x`), Observation 5 (``)
   sequence-length skipping (`totalLiftedDemand`, `no_improving_of_lt_totalLiftedDemand`,
   `no_improving_mip_of_lt_totalLiftedDemand`), and Observation 6 (``,
   ``) lifted occurrence upper bounds (`liftedUpperBound`,
   `occCount_le_liftedUpperBound`, `sum_x_le_liftedUpperBound`).

## Source correspondence

Anchored to `wfs-techreport.tex`:

- Valid upper bound inequalities (``):
  `occCount_le_half_of_not_hasAdjacentDup`, `occCount_le_sub_sum_erase`,
  `occCount_le_sub_card_add_one`.
- Adjacent-position variable fixing (``):
  `HasAdjacentDup`, `canonicalP_eq_zero_of_adjacent`, `canonicalS_eq_zero_of_adjacent`.
- Objective-based variable fixing (``):
  `p_eq_zero_of_objfixing`, `s_eq_zero_of_objfixing`.
- Objective cutoff $\theta(z^*)$ (`wfs-techreport.tex`, line 240):
  `cutoffTheta`, `wfsObj_le_cutoffTheta`, `exists_mip_le_cutoffTheta`.
- Lifted lower bounds (``):
  `liftedDemand`, `liftedDemand_le_occCount`, `liftedDemand_le_sum_x`.
- Length-skipping criterion (``):
  `totalLiftedDemand`, `no_improving_of_lt_totalLiftedDemand`,
  `no_improving_mip_of_lt_totalLiftedDemand`.
- Lifted upper bounds (``, ``):
  `liftedUpperBound`, `occCount_le_liftedUpperBound`, `sum_x_le_liftedUpperBound`.

## Formalization Notes

Two claims in Section 2.2 (`wfs-techreport.tex`, lines 223–230) are refuted by formal
counterexamples in this module:

1. `counterexample_obs1_T_minus_n_minus_1`: on `Fin 3` with `T = 4`, `f = fun _ ↦ 1`, and
   `w = ![10, 1, 1]`, every optimal sequence has length `4` and places symbol `0` twice,
   refuting `M_i = min(\fT/2, \fT - n - 1) = 0` (`wfs-techreport.tex`, line 223; the sharp
   bound is `min(\fT / 2, \fT - n + 1)`).
2. `counterexample_obs1_obs2_high_demand`: on `Fin 2` with `T = 3`, `f = ![2, 1]`, and
   `w = ![1, 1]`, every feasible sequence has length `3`, places symbol `0` twice (`2 > 3 / 2`),
   and has cyclically adjacent duplicates (`HasAdjacentDup`), refuting the unconditional
   application of Observation 1 (`\fT / 2`) and Observation 2 (``) when
   `f_i > 1`.
-/

@[expose] public section

namespace Papers.arxiv_2108_03024

/-! ### 1. Adjacent-Duplicate Deletion and No-Adjacent-Duplicate Reduction -/

section AdjacentDuplicateReduction

/-- A circular sequence `S : Fin T' → α` has a cyclically adjacent duplicate if some position `t`
carries the same symbol as its forward cyclic neighbor `(t + 1) mod T'`. -/
def HasAdjacentDup {T' : ℕ} {α : Type*} (S : Fin T' → α) : Prop :=
  ∃ t : Fin T', S t = S (cyclicShiftEquiv T' 1 t)

lemma hasAdjacentDup_def {T' : ℕ} {α : Type*} (S : Fin T' → α) :
    HasAdjacentDup S = ∃ t : Fin T', S t = S (cyclicShiftEquiv T' 1 t) := rfl

@[simp, grind =]
lemma hasAdjacentDup_iff {T' : ℕ} {α : Type*} {S : Fin T' → α} :
    HasAdjacentDup S ↔ ∃ t : Fin T', S t = S (cyclicShiftEquiv T' 1 t) := Iff.rfl

private lemma occCount_comp_castSucc {m : ℕ} {α : Type*} (S : Fin (m + 1) → α) (b : α) :
    occCount S b =
      occCount (S ∘ Fin.castSucc) b +
        @ite _ (S (Fin.last m) = b) (Classical.propDecidable _) 1 0 := by
  classical
  have hsum : ∀ {k : ℕ} (g : Fin k → α),
      occCount g b = ∑ t : Fin k, if g t = b then 1 else 0 := by
    intro k g
    rw [occCount_def, occFinset_def]
    exact Finset.card_filter (p := fun t : Fin k ↦ g t = b) Finset.univ
  rw [hsum S, hsum (S ∘ Fin.castSucc), Fin.sum_univ_castSucc]
  simp

private lemma maxSymbolDist_comp_castSucc_le {m : ℕ} {α : Type*} (hm : 1 ≤ m)
    (S : Fin (m + 1) → α) (hwrap : S (Fin.last m) = S ⟨0, Nat.zero_lt_succ m⟩) (b : α) :
    maxSymbolDist (S ∘ Fin.castSucc) b ≤ maxSymbolDist S b := by
  let S' : Fin m → α := S ∘ Fin.castSucc
  change maxSymbolDist S' b ≤ maxSymbolDist S b
  by_cases hocc' : occCount S' b = 0
  · rw [maxSymbolDist_eq_zero_iff.mpr hocc']; exact Nat.zero_le _
  · rw [maxSymbolDist_eq_sup_circPred]
    refine Finset.sup_le fun u hu ↦ ?_
    have hSu : S' u = b := mem_occFinset_iff.mp hu
    let u₁ : Fin (m + 1) := u.castSucc
    have hSu₁ : S u₁ = b := hSu
    by_cases hlt_u : ((occFinset S' b).filter (· < u)).Nonempty
    · have hp_mem := Finset.mem_filter.mp (Finset.max'_mem _ hlt_u)
      generalize hp_def : ((occFinset S' b).filter (· < u)).max' hlt_u = p at hp_mem ⊢
      have hSp : S' p = b := mem_occFinset_iff.mp hp_mem.1
      have hp_lt_u : p.val < u.val := hp_mem.2
      have hpu_dist : circDist u p = circDist u₁ p.castSucc := by
        rw [circDist_of_lt hp_lt_u, circDist_of_lt (show p.castSucc.val < u₁.val from hp_lt_u)]
        rfl
      have hle_pred' : circDist u (circPred S' u) ≤ circDist u p :=
        circDist_circPred_le_of_eq (hSp.trans hSu.symm)
      have hp₁_in : p.castSucc ∈ (occFinset S (S u₁)).filter (· < u₁) := by
        simp only [Finset.mem_filter, mem_occFinset_iff]
        exact ⟨hSp.trans hSu₁.symm, hp_lt_u⟩
      have hne₁ : ((occFinset S (S u₁)).filter (· < u₁)).Nonempty := ⟨p.castSucc, hp₁_in⟩
      have hpred₁_eq : circPred S u₁ = p.castSucc := by
        simp only [circPred_def, hne₁, ↓reduceDIte]
        apply le_antisymm _ (Finset.le_max' _ p.castSucc hp₁_in)
        have hw_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne₁)
        set w := ((occFinset S (S u₁)).filter (· < u₁)).max' hne₁
        have hw_lt_m : w.val < m := Nat.lt_trans hw_mem.2 u.isLt
        let r : Fin m := ⟨w.val, hw_lt_m⟩
        have hr_mem : r ∈ (occFinset S' b).filter (· < u) := by
          simp only [Finset.mem_filter, mem_occFinset_iff, S', Function.comp_apply]
          exact ⟨(mem_occFinset_iff.mp hw_mem.1).trans hSu₁, hw_mem.2⟩
        have hr_le_p : r.val ≤ p.val := by
          have hle := Finset.le_max' _ r hr_mem
          rw [hp_def] at hle
          exact hle
        exact Fin.le_def.mpr hr_le_p
      have hpred_le_max : circDist u₁ (circPred S u₁) ≤ maxSymbolDist S b := by
        rw [maxSymbolDist_eq_sup_circPred]
        exact Finset.le_sup (f := fun t ↦ circDist t (circPred S t)) (mem_occFinset_iff.mpr hSu₁)
      calc
        circDist u (circPred S' u) ≤ circDist u p := hle_pred'
        _ = circDist u₁ p.castSucc := hpu_dist
        _ = circDist u₁ (circPred S u₁) := by rw [hpred₁_eq]
        _ ≤ maxSymbolDist S b := hpred_le_max
    · generalize hq_def : (occFinset S' b).max' ⟨u, hu⟩ = q
      have hmax'_mem : q ∈ occFinset S' b := hq_def ▸ Finset.max'_mem (occFinset S' b) ⟨u, hu⟩
      have hSq : S' q = b := mem_occFinset_iff.mp hmax'_mem
      have hu_le_q : u.val ≤ q.val := hq_def ▸ Finset.le_max' _ u hu
      have hle_pred' : circDist u (circPred S' u) ≤ circDist u q :=
        circDist_circPred_le_of_eq (hSq.trans hSu.symm)
      rw [circDist_of_le hu_le_q] at hle_pred'
      have hq_lt : q.val < m := q.isLt
      by_cases hba : b = S (Fin.last m)
      · have hS0 : S ⟨0, Nat.zero_lt_succ m⟩ = b := hwrap.symm.trans hba.symm
        have hu0 : u.val = 0 := by
          by_contra hu_ne
          have h0_in : (⟨0, hm⟩ : Fin m) ∈ (occFinset S' b).filter (· < u) := by
            simp only [Finset.mem_filter, mem_occFinset_iff, S', Function.comp_apply]
            exact ⟨hS0, by change 0 < u.val; omega⟩
          exact hlt_u ⟨⟨0, hm⟩, h0_in⟩
        rw [hu0, Nat.add_zero] at hle_pred'
        have hSlast : S (Fin.last m) = b := hba.symm
        have hq_in : q.castSucc ∈ (occFinset S (S (Fin.last m))).filter (· < Fin.last m) := by
          simp only [Finset.mem_filter, mem_occFinset_iff]
          exact ⟨hSq.trans hSlast.symm, hq_lt⟩
        have hne_last : ((occFinset S (S (Fin.last m))).filter (· < Fin.last m)).Nonempty :=
          ⟨q.castSucc, hq_in⟩
        have hpred_last_eq : circPred S (Fin.last m) = q.castSucc := by
          simp only [circPred_def, hne_last, ↓reduceDIte]
          apply le_antisymm _ (Finset.le_max' _ q.castSucc hq_in)
          have hw_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne_last)
          set w := ((occFinset S (S (Fin.last m))).filter (· < Fin.last m)).max' hne_last
          have hw_lt_m : w.val < m := hw_mem.2
          let r : Fin m := ⟨w.val, hw_lt_m⟩
          have hr_mem : r ∈ occFinset S' b := by
            simp only [mem_occFinset_iff, S', Function.comp_apply]
            exact (mem_occFinset_iff.mp hw_mem.1).trans hSlast
          have hr_le_q : r.val ≤ q.val := by
            have hle := Finset.le_max' _ r hr_mem
            rw [hq_def] at hle
            exact hle
          exact Fin.le_def.mpr hr_le_q
        have hdist_last : circDist (Fin.last m) (circPred S (Fin.last m)) = m - q.val := by
          rw [hpred_last_eq, circDist_of_lt (show q.castSucc.val < (Fin.last m).val from hq_lt)]
          rfl
        have hlast_le_max :
            circDist (Fin.last m) (circPred S (Fin.last m)) ≤ maxSymbolDist S b := by
          rw [maxSymbolDist_eq_sup_circPred]
          exact Finset.le_sup (f := fun t ↦ circDist t (circPred S t))
            (mem_occFinset_iff.mpr hSlast)
        omega
      · have hno_lt₁ : ¬ ((occFinset S (S u₁)).filter (· < u₁)).Nonempty := by
          rintro ⟨w, hw⟩
          have hw_mem := Finset.mem_filter.mp hw
          have hw_lt_m : w.val < m := Nat.lt_trans hw_mem.2 u.isLt
          let r : Fin m := ⟨w.val, hw_lt_m⟩
          have hr_mem : r ∈ (occFinset S' b).filter (· < u) := by
            simp only [Finset.mem_filter, mem_occFinset_iff, S', Function.comp_apply]
            exact ⟨(mem_occFinset_iff.mp hw_mem.1).trans hSu₁, hw_mem.2⟩
          exact hlt_u ⟨r, hr_mem⟩
        have hpred₁_eq : circPred S u₁ = q.castSucc := by
          simp only [circPred_def, hno_lt₁, ↓reduceDIte]
          apply le_antisymm _
            (Finset.le_max' _ q.castSucc (mem_occFinset_iff.mpr (hSq.trans hSu₁.symm)))
          have hw_mem := Finset.max'_mem (occFinset S (S u₁)) ⟨u₁, by simp⟩
          set w := (occFinset S (S u₁)).max' ⟨u₁, by simp⟩
          have hSw : S w = b := (mem_occFinset_iff.mp hw_mem).trans hSu₁
          have hw_ne_last : w ≠ Fin.last m := fun hlast ↦ hba (hSw.symm.trans (congrArg S hlast))
          have hw_lt_m : w.val < m := by
            have hle := Nat.le_of_lt_succ w.isLt
            have hne_val : w.val ≠ m := fun hv ↦ hw_ne_last (Fin.ext hv)
            omega
          let r : Fin m := ⟨w.val, hw_lt_m⟩
          have hr_mem : r ∈ occFinset S' b := by
            simp only [mem_occFinset_iff, S', Function.comp_apply]
            exact hSw
          have hr_le_q : r.val ≤ q.val := by
            have hle := Finset.le_max' _ r hr_mem
            rw [hq_def] at hle
            exact hle
          exact Fin.le_def.mpr hr_le_q
        have hdist_q₁ : circDist u₁ (circPred S u₁) = m + 1 + u.val - q.val := by
          rw [hpred₁_eq, circDist_of_le (show u₁.val ≤ q.castSucc.val from hu_le_q)]
          rfl
        have hq₁_le_max : circDist u₁ (circPred S u₁) ≤ maxSymbolDist S b := by
          rw [maxSymbolDist_eq_sup_circPred]
          exact Finset.le_sup (f := fun t ↦ circDist t (circPred S t)) (mem_occFinset_iff.mpr hSu₁)
        omega

/-- Deleting one element of a cyclically adjacent duplicate pair in `S : Fin (T' + 1) → α`
produces a shorter sequence `S' : Fin T' → α` with one fewer copy of that symbol (`2 ≤ occCount S a`
when `1 ≤ T'`), identical counts for all other symbols, and non-increasing maximum circular gaps
and WFS objective. -/
theorem exists_adjacent_delete {T' : ℕ} {α : Type*} [Fintype α] (w : α → ℕ)
    {S : Fin (T' + 1) → α} (hadj : HasAdjacentDup S) :
    ∃ (a : α) (S' : Fin T' → α),
      (1 ≤ T' → 2 ≤ occCount S a) ∧
      occCount S' a + 1 = occCount S a ∧
      (∀ b ≠ a, occCount S' b = occCount S b) ∧
      (∀ b, maxSymbolDist S' b ≤ maxSymbolDist S b) ∧
      wfsObj w S' ≤ wfsObj w S := by
  obtain ⟨t₀, ht₀⟩ := hadj
  rcases T' with _ | m
  · let z : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
    refine ⟨S z, Fin.elim0, fun h ↦ by omega, ?_, ?_, ?_, ?_⟩
    · have h0 : occCount (Fin.elim0 : Fin 0 → α) (S z) = 0 := by
        rw [occCount_eq_zero_iff]; intro t; exact Fin.elim0 t
      have h1 : occCount S (S z) = 1 := by
        rw [occCount_def, occFinset_def]
        have huniv : @Finset.filter (Fin 1) (fun t ↦ S t = S z) (Classical.decPred _) Finset.univ =
            Finset.univ := by
          ext t; fin_cases t; simp [z]
        rw [huniv, Finset.card_univ, Fintype.card_fin]
      omega
    · intro b hb
      have h0 : occCount (Fin.elim0 : Fin 0 → α) b = 0 := by
        rw [occCount_eq_zero_iff]; intro t; exact Fin.elim0 t
      have h1 : occCount S b = 0 := by
        rw [occCount_eq_zero_iff]; intro t; fin_cases t; exact hb.symm
      omega
    · intro b
      have h0 : occCount (Fin.elim0 : Fin 0 → α) b = 0 := by
        rw [occCount_eq_zero_iff]; intro t; exact Fin.elim0 t
      rw [maxSymbolDist_eq_zero_iff.mpr h0]; exact Nat.zero_le _
    · rw [wfsObj_def]; refine Finset.sup_le fun b _ ↦ ?_
      have h0 : occCount (Fin.elim0 : Fin 0 → α) b = 0 := by
        rw [occCount_eq_zero_iff]; intro t; exact Fin.elim0 t
      rw [maxSymbolDist_eq_zero_iff.mpr h0, Nat.mul_zero]; exact Nat.zero_le _
  · have hm : 1 ≤ m + 1 := Nat.succ_pos m
    let n := m + 1
    change S t₀ = S (cyclicShiftEquiv (n + 1) 1 t₀) at ht₀
    let k := t₀.val + 1
    let S₁ : Fin (n + 1) → α := S ∘ cyclicShiftEquiv (n + 1) k
    have hlast_eq : (cyclicShiftEquiv (n + 1) k (Fin.last n)).val = t₀.val := by
      rw [val_cyclicShiftEquiv, Fin.val_last]
      have hsum : n + (t₀.val + 1) = t₀.val + 1 * (n + 1) := by omega
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t₀.isLt]
    have hzero_eq :
        (cyclicShiftEquiv (n + 1) k ⟨0, Nat.zero_lt_succ n⟩).val =
          (cyclicShiftEquiv (n + 1) 1 t₀).val := by
      rw [val_cyclicShiftEquiv, val_cyclicShiftEquiv]; simp [k]
    have hwrap : S₁ (Fin.last n) = S₁ ⟨0, Nat.zero_lt_succ n⟩ := by
      have h1 : cyclicShiftEquiv (n + 1) k (Fin.last n) = t₀ := Fin.ext hlast_eq
      have h2 : cyclicShiftEquiv (n + 1) k ⟨0, Nat.zero_lt_succ n⟩ =
          cyclicShiftEquiv (n + 1) 1 t₀ := Fin.ext hzero_eq
      simp only [S₁, Function.comp_apply, h1, h2, ht₀]
    let a := S₁ (Fin.last n)
    let S' : Fin n → α := S₁ ∘ Fin.castSucc
    have ha_ge2 : 2 ≤ occCount S a := by
      rw [← occCount_comp_cyclicShiftEquiv k S a]
      change 2 ≤ occCount S₁ a
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro heq; have hval := congrArg Fin.val heq; simp [n] at hval
      have hsub : ({⟨0, Nat.zero_lt_succ n⟩, Fin.last n} : Finset (Fin (n + 1))) ⊆
          occFinset S₁ a := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_occFinset_iff]
        rcases hq with rfl | rfl
        · exact hwrap.symm
        · rfl
      calc
        2 = ({⟨0, Nat.zero_lt_succ n⟩, Fin.last n} : Finset (Fin (n + 1))).card :=
          (Finset.card_pair hne).symm
        _ ≤ (occFinset S₁ a).card := Finset.card_le_card hsub
        _ = occCount S₁ a := rfl
    refine ⟨a, S', fun _ ↦ ha_ge2, ?_, ?_, ?_, ?_⟩
    · have hc := occCount_comp_castSucc S₁ a
      rw [occCount_comp_cyclicShiftEquiv] at hc
      dsimp only [S', a] at hc ⊢
      simp only [↓reduceIte] at hc
      omega
    · intro b hb
      have hc := occCount_comp_castSucc S₁ b
      rw [occCount_comp_cyclicShiftEquiv] at hc
      have hne : S₁ (Fin.last n) ≠ b := hb.symm
      simp only [hne, ↓reduceIte, Nat.add_zero] at hc
      exact hc.symm
    · intro b
      calc
        maxSymbolDist S' b ≤ maxSymbolDist S₁ b := maxSymbolDist_comp_castSucc_le hm S₁ hwrap b
        _ = maxSymbolDist S b := maxSymbolDist_comp_cyclicShiftEquiv k S b
    · rw [wfsObj_le_iff]; intro b
      calc
        w b * maxSymbolDist S' b ≤ w b * maxSymbolDist S b := by
          refine Nat.mul_le_mul_left (w b) ?_
          calc
            maxSymbolDist S' b ≤ maxSymbolDist S₁ b :=
              maxSymbolDist_comp_castSucc_le hm S₁ hwrap b
            _ = maxSymbolDist S b := maxSymbolDist_comp_cyclicShiftEquiv k S b
        _ ≤ wfsObj w S := mul_maxSymbolDist_le_wfsObj w S b

/-- When `∀ a, f a ≤ 1` and `∑ a, f a ≠ 1`, every fixed-length feasible sequence `S : Fin T' → α`
can be reduced to a feasible sequence `S' : Fin T'' → α` with `T'' ≤ T'`,
`wfsObj w S' ≤ wfsObj w S`, and no cyclically adjacent duplicate symbols (`¬ HasAdjacentDup S'`). -/
theorem exists_noAdjacentDup_le_wfsObj {α : Type*} [Fintype α] (w f : α → ℕ)
    (hf : ∀ a, f a ≤ 1) (hsum : ∑ a, f a ≠ 1) {T' : ℕ} {S : Fin T' → α}
    (hS : IsFixedLenFeasible f S) :
    ∃ (T'' : ℕ) (S' : Fin T'' → α),
      T'' ≤ T' ∧ IsFixedLenFeasible f S' ∧ wfsObj w S' ≤ wfsObj w S ∧ ¬ HasAdjacentDup S' := by
  by_cases hsum0 : ∑ a, f a = 0
  · refine ⟨0, Fin.elim0, Nat.zero_le T', fun a ↦ ?_, ?_, ?_⟩
    · have hfa : f a = 0 :=
        Nat.eq_zero_of_le_zero (hsum0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ a))
      rw [hfa]; exact Nat.zero_le _
    · rw [wfsObj_def]; refine Finset.sup_le fun a _ ↦ ?_
      have h0 : occCount (Fin.elim0 : Fin 0 → α) a = 0 := by
        rw [occCount_eq_zero_iff]; intro t; exact Fin.elim0 t
      rw [maxSymbolDist_eq_zero_iff.mpr h0, Nat.mul_zero]; exact Nat.zero_le _
    · rintro ⟨t, _⟩; exact Fin.elim0 t
  · have hsum2 : 2 ≤ ∑ a, f a := by omega
    induction T' using Nat.strong_induction_on with
    | ind T' ih =>
      by_cases hadj : HasAdjacentDup S
      · have hT2 : 2 ≤ T' := le_trans hsum2 (sum_le_of_isFixedLenFeasible hS)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T' ≠ 0)
        obtain ⟨a, S₁, ha_ge2, hca, hcb, _, hw₁⟩ := exists_adjacent_delete w hadj
        have hS₁ : IsFixedLenFeasible f S₁ := by
          intro b
          by_cases hba : b = a
          · subst hba
            have hfa : f b ≤ 1 := hf b
            have ha2 := ha_ge2 (by omega)
            omega
          · rw [hcb b hba]; exact hS b
        obtain ⟨T'', S', hT''_le, hS', hw', hnoadj⟩ := ih m (Nat.lt_succ_self m) hS₁
        exact ⟨T'', S', Nat.le_trans hT''_le (Nat.le_succ m), hS', le_trans hw' hw₁, hnoadj⟩
      · exact ⟨T', S, le_refl T', hS, le_refl _, hadj⟩

end AdjacentDuplicateReduction

/-! ### 2. Observation 1, Observation 2, Unit-Demand Global Exactness, and Errata Counterexamples -/

section Observation1And2

/-- Observation 1 (``, first bound): if a sequence `S : Fin T' → α` has no
cyclically adjacent duplicates, then every symbol occurs at most `⌊T' / 2⌋` times. -/
theorem occCount_le_half_of_not_hasAdjacentDup {T' : ℕ} {α : Type*} {S : Fin T' → α}
    (hnoadj : ¬ HasAdjacentDup S) (a : α) :
    occCount S a ≤ T' / 2 := by
  let σ := cyclicShiftEquiv T' 1
  have hdisj : Disjoint (occFinset S a) ((occFinset S a).image σ) := by
    rw [Finset.disjoint_left]
    intro u hu himg
    rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
    rw [mem_occFinset_iff] at hu ht
    exact hnoadj ⟨t, ht.trans hu.symm⟩
  have hunion_card : (occFinset S a ∪ (occFinset S a).image σ).card ≤ T' := by
    calc
      (occFinset S a ∪ (occFinset S a).image σ).card ≤ (Finset.univ : Finset (Fin T')).card :=
        Finset.card_le_univ _
      _ = T' := Fintype.card_fin T'
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.injective,
    ← occCount_def] at hunion_card
  omega

/-- Observation 1 (``, demand-sum upper bound): in any fixed-length feasible sequence
`S : Fin T' → α`, symbol `a` occurs at most `T' - ∑ b ∈ Finset.univ.erase a, f b` times. -/
theorem occCount_le_sub_sum_erase {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℕ} {T' : ℕ}
    {S : Fin T' → α} (hS : IsFixedLenFeasible f S) (a : α) :
    occCount S a ≤ T' - ∑ b ∈ Finset.univ.erase a, f b := by
  have hsum : occCount S a + ∑ b ∈ Finset.univ.erase a, occCount S b = T' := by
    rw [Finset.add_sum_erase Finset.univ (fun b ↦ occCount S b) (Finset.mem_univ a), sum_occCount]
  have herase : ∑ b ∈ Finset.univ.erase a, f b ≤ ∑ b ∈ Finset.univ.erase a, occCount S b :=
    Finset.sum_le_sum fun b _ ↦ hS b
  omega

/-- Sharp Observation 1 (``, corrected from `T' - n - 1` to `T' - n + 1`): when
every symbol in `α` has demand `1 ≤ f b`, any fixed-length feasible sequence satisfies
`occCount S a ≤ T' - Fintype.card α + 1`. -/
theorem occCount_le_sub_card_add_one {α : Type*} [Fintype α] {f : α → ℕ} {T' : ℕ}
    {S : Fin T' → α} (hf : ∀ b, 1 ≤ f b) (hS : IsFixedLenFeasible f S) (a : α) :
    occCount S a ≤ T' - Fintype.card α + 1 := by
  classical
  have hbound := occCount_le_sub_sum_erase hS a
  have hcard_erase : Fintype.card α - 1 ≤ ∑ b ∈ Finset.univ.erase a, f b := by
    calc
      Fintype.card α - 1 = (Finset.univ.erase a).card :=
        (Finset.card_erase_of_mem (Finset.mem_univ a)).symm
      _ = ∑ _b ∈ Finset.univ.erase a, 1 := by simp
      _ ≤ ∑ b ∈ Finset.univ.erase a, f b := Finset.sum_le_sum fun b _ ↦ hf b
  have hcard_le : Fintype.card α ≤ T' := by
    calc
      Fintype.card α = ∑ _b : α, 1 := by simp
      _ ≤ ∑ b : α, f b := Finset.sum_le_sum fun b _ ↦ hf b
      _ ≤ T' := sum_le_of_isFixedLenFeasible hS
  omega

private lemma ne_of_adjacent_of_not_hasAdjacentDup {T' : ℕ} {α : Type*} {S : Fin T' → α}
    (hnoadj : ¬ HasAdjacentDup S) {t t' : Fin T'}
    (hadj : t'.val + 1 = t.val ∨ t.val + 1 = t'.val ∨
      (t.val = 0 ∧ t'.val + 1 = T') ∨ (t.val + 1 = T' ∧ t'.val = 0)) :
    S t ≠ S t' := by
  intro heq
  rcases hadj with h1 | h2 | ⟨h0, hlast⟩ | ⟨hlast, h0⟩
  · have hshift : cyclicShiftEquiv T' 1 t' = t := by
      ext; rw [val_cyclicShiftEquiv, h1, Nat.mod_eq_of_lt t.isLt]
    exact hnoadj ⟨t', by rw [hshift]; exact heq.symm⟩
  · have hshift : cyclicShiftEquiv T' 1 t = t' := by
      ext; rw [val_cyclicShiftEquiv, h2, Nat.mod_eq_of_lt t'.isLt]
    exact hnoadj ⟨t, by rw [hshift]; exact heq⟩
  · have hshift : cyclicShiftEquiv T' 1 t' = t := by
      ext; rw [val_cyclicShiftEquiv, hlast, Nat.mod_self, h0]
    exact hnoadj ⟨t', by rw [hshift]; exact heq.symm⟩
  · have hshift : cyclicShiftEquiv T' 1 t = t' := by
      ext; rw [val_cyclicShiftEquiv, hlast, Nat.mod_self, h0]
    exact hnoadj ⟨t, by rw [hshift]; exact heq⟩

/-- Observation 2 (``, predecessor fixing): in any sequence `S` without
cyclically adjacent duplicates, `canonicalP S i t t' = 0` whenever `t` and `t'` are cyclically
adjacent positions (`|t - t'| = 1` or `{t, t'} = {0, T' - 1}`). -/
theorem canonicalP_eq_zero_of_adjacent {T' : ℕ} {α : Type*} {S : Fin T' → α}
    (hnoadj : ¬ HasAdjacentDup S) (i : α) {t t' : Fin T'}
    (hadj : t'.val + 1 = t.val ∨ t.val + 1 = t'.val ∨
      (t.val = 0 ∧ t'.val + 1 = T') ∨ (t.val + 1 = T' ∧ t'.val = 0)) :
    canonicalP S i t t' = 0 := by
  apply canonicalP_of_not
  rintro ⟨_, rfl⟩
  exact ne_of_adjacent_of_not_hasAdjacentDup hnoadj hadj (apply_circPred S t).symm

/-- Observation 2 (``, successor fixing): in any sequence `S` without
cyclically adjacent duplicates, `canonicalS S i t t' = 0` whenever `t` and `t'` are cyclically
adjacent positions (`|t - t'| = 1` or `{t, t'} = {0, T' - 1}`). -/
theorem canonicalS_eq_zero_of_adjacent {T' : ℕ} {α : Type*} {S : Fin T' → α}
    (hnoadj : ¬ HasAdjacentDup S) (i : α) {t t' : Fin T'}
    (hadj : t'.val + 1 = t.val ∨ t.val + 1 = t'.val ∨
      (t.val = 0 ∧ t'.val + 1 = T') ∨ (t.val + 1 = T' ∧ t'.val = 0)) :
    canonicalS S i t t' = 0 := by
  apply canonicalS_of_not
  rintro ⟨_, rfl⟩
  exact ne_of_adjacent_of_not_hasAdjacentDup hnoadj hadj (apply_circSucc S t).symm

/-- Fixed-length optimal WFS objective restricted to sequences without cyclically adjacent
duplicates. -/
noncomputable def fixedLenNoAdjOptVal {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) : ℕ∞ :=
  sInf ((fun S : Fin T' → α ↦ (wfsObj w S : ℕ∞)) ''
    {S | IsFixedLenFeasible f S ∧ ¬ HasAdjacentDup S})

lemma fixedLenNoAdjOptVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) :
    fixedLenNoAdjOptVal w f T' =
      sInf ((fun S : Fin T' → α ↦ (wfsObj w S : ℕ∞)) ''
        {S | IsFixedLenFeasible f S ∧ ¬ HasAdjacentDup S}) := rfl

/-- Iterative Algorithm 1 output value when restricting each fixed-length subproblem to sequences
satisfying Observation 1 and Observation 2 (`¬ HasAdjacentDup S`). -/
noncomputable def iterAlgNoAdjVal {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) : ℕ∞ :=
  (Finset.Icc (∑ a, f a) T).inf (fixedLenNoAdjOptVal w f)

lemma iterAlgNoAdjVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) :
    iterAlgNoAdjVal w f T = (Finset.Icc (∑ a, f a) T).inf (fixedLenNoAdjOptVal w f) := rfl

/-- Global exactness of Algorithm 1 under Observation 1 and Observation 2 when `∀ a, f a ≤ 1`
(with `∑ a, f a ≠ 1`): restricting every fixed-length subproblem to sequences without cyclically
adjacent duplicates preserves the exact global optimum `wfsOptVal w f T`. -/
theorem iterAlgNoAdjVal_eq_wfsOptVal {α : Type*} [Fintype α] (w f : α → ℕ)
    (hf : ∀ a, f a ≤ 1) (hsum : ∑ a, f a ≠ 1) (T : ℕ) :
    iterAlgNoAdjVal w f T = wfsOptVal w f T := by
  rw [← iterAlgVal_eq_wfsOptVal]
  apply le_antisymm
  · refine Finset.le_inf fun T' hT' ↦ ?_
    refine le_sInf ?_
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨T'', S', hT''_le, hS', hw', hnoadj⟩ :=
      exists_noAdjacentDup_le_wfsObj w f hf hsum hS
    have hmem'' : T'' ∈ Finset.Icc (∑ a, f a) T :=
      Finset.mem_Icc.mpr ⟨sum_le_of_isFixedLenFeasible hS',
        le_trans hT''_le (Finset.mem_Icc.mp hT').2⟩
    exact le_trans (Finset.inf_le hmem'')
      (le_trans (sInf_le ⟨S', ⟨hS', hnoadj⟩, rfl⟩) (ENat.natCast_le_natCast.mpr hw'))
  · refine Finset.le_inf fun T' hT' ↦ ?_
    refine le_sInf ?_
    rintro _ ⟨S, ⟨hS, _⟩, rfl⟩
    exact le_trans (Finset.inf_le hT') (sInf_le ⟨S, hS, rfl⟩)

private lemma occCount_eq_count_ofFn {T' : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin T' → α) (a : α) :
    occCount S a = (List.ofFn S).count a := by
  have h := occCount_get_eq_count (List.ofFn S) a
  have hcast : occCount (List.ofFn S).get a = occCount S a := by
    have heq : (List.ofFn S).get = S ∘ Fin.cast (List.length_ofFn (f := S)) := by
      ext i
      simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
      congr 1
    rw [heq, occCount_comp_cast]
  rwa [hcast] at h

/-- Erratum counterexample 1 (`wfs-techreport.tex`, line 223): on `Fin 3`, `T = 4`,
`f = fun _ ↦ 1`, `w = ![10, 1, 1]`, the sequence `S₀ = ![0, 1, 0, 2]` is feasible with
`wfsObj w S₀ = 20` and `occCount S₀ 0 = 2`, every globally feasible list `L` has
`20 ≤ wfsListObj w L`, and every optimal sequence has `occCount S 0 = 2 > 4 - 3 - 1 = 0`. -/
theorem counterexample_obs1_T_minus_n_minus_1 :
    let w : Fin 3 → ℕ := ![10, 1, 1]
    let f : Fin 3 → ℕ := fun _ ↦ 1
    let S₀ : Fin 4 → Fin 3 := ![0, 1, 0, 2]
    IsFixedLenFeasible f S₀ ∧
      wfsObj w S₀ = 20 ∧
      occCount S₀ 0 = 2 ∧
      (∀ L : List (Fin 3), IsWFSFeasibleList f 4 L → 20 ≤ wfsListObj w L) ∧
      (∀ {T' : ℕ} (S : Fin T' → Fin 3),
        T' ≤ 4 → IsFixedLenFeasible f S → wfsObj w S ≤ 20 →
        occCount S 0 = 2 ∧ 4 - 3 - 1 < occCount S 0) := by
  intro w f S₀
  have hcount0 : occCount S₀ 0 = 2 := by rw [occCount_eq_count_ofFn]; decide
  have hcount1 : occCount S₀ 1 = 1 := by rw [occCount_eq_count_ofFn]; decide
  have hcount2 : occCount S₀ 2 = 1 := by rw [occCount_eq_count_ofFn]; decide
  have hfeas₀ : IsFixedLenFeasible f S₀ := by
    intro a; fin_cases a <;> simp [f, hcount0, hcount1, hcount2]
  have hobj₀ : wfsObj w S₀ = 20 := by
    apply le_antisymm
    · rw [wfsObj_le_iff]; intro a
      fin_cases a
      · have hd0 : maxSymbolDist S₀ 0 ≤ 2 := by
          rw [maxSymbolDist_eq_sup_circPred]
          refine Finset.sup_le fun t ht ↦ ?_
          rw [mem_occFinset_iff] at ht
          fin_cases t <;> simp [S₀] at ht
          · refine le_trans (circDist_circPred_le_of_eq (q := 2) rfl) ?_
            rw [circDist_of_le (by decide)]; decide
          · refine le_trans (circDist_circPred_le_of_eq (q := 0) rfl) ?_
            rw [circDist_of_lt (by decide)]; decide
        calc
          w 0 * maxSymbolDist S₀ 0 ≤ 10 * 2 := Nat.mul_le_mul_left 10 hd0
          _ = 20 := rfl
      · have hd1 := maxSymbolDist_le_len S₀ 1
        calc
          w 1 * maxSymbolDist S₀ 1 ≤ 1 * 4 := Nat.mul_le_mul_left 1 hd1
          _ ≤ 20 := by decide
      · have hd2 := maxSymbolDist_le_len S₀ 2
        calc
          w 2 * maxSymbolDist S₀ 2 ≤ 1 * 4 := Nat.mul_le_mul_left 1 hd2
          _ ≤ 20 := by decide
    · have hceil := ceil_div_le_maxSymbolDist S₀ 0 (by omega)
      rw [hcount0] at hceil
      calc
        20 = w 0 * ((4 + 2 - 1) / 2) := rfl
        _ ≤ w 0 * maxSymbolDist S₀ 0 := Nat.mul_le_mul_left (w 0) hceil
        _ ≤ wfsObj w S₀ := mul_maxSymbolDist_le_wfsObj w S₀ 0
  have hopt_seq : ∀ {T' : ℕ} (S : Fin T' → Fin 3),
      T' ≤ 4 → IsFixedLenFeasible f S →
      (20 ≤ wfsObj w S ∧ (wfsObj w S ≤ 20 → occCount S 0 = 2)) := by
    intro T' S hT' hS
    have hsum_f : ∑ i : Fin 3, f i = 3 := by decide
    have hlen_ge3 : 3 ≤ T' := hsum_f ▸ sum_le_of_isFixedLenFeasible hS
    have hsum_c : occCount S 0 + occCount S 1 + occCount S 2 = T' := by
      have hs := sum_occCount S
      rw [Fin.sum_univ_three] at hs; omega
    have hc0 : 1 ≤ occCount S 0 := hS 0
    have hc1 : 1 ≤ occCount S 1 := hS 1
    have hc2 : 1 ≤ occCount S 2 := hS 2
    have hceil := ceil_div_le_maxSymbolDist S 0 (by omega)
    have hw0 : 10 * ((T' + occCount S 0 - 1) / occCount S 0) ≤ wfsObj w S :=
      le_trans (Nat.mul_le_mul_left 10 hceil) (mul_maxSymbolDist_le_wfsObj w S 0)
    constructor
    · by_cases hlen3 : T' = 3
      · have h0_eq1 : occCount S 0 = 1 := by omega
        rw [h0_eq1] at hw0; omega
      · have hlen4 : T' = 4 := by omega
        by_cases h0_eq1 : occCount S 0 = 1
        · rw [h0_eq1] at hw0; omega
        · have h0_eq2 : occCount S 0 = 2 := by omega
          rw [h0_eq2] at hw0; omega
    · intro hle20
      by_cases hlen3 : T' = 3
      · have h0_eq1 : occCount S 0 = 1 := by omega
        rw [h0_eq1] at hw0; omega
      · have hlen4 : T' = 4 := by omega
        by_cases h0_eq1 : occCount S 0 = 1
        · rw [h0_eq1] at hw0; omega
        · omega
  refine ⟨hfeas₀, hobj₀, hcount0, ?_, ?_⟩
  · intro L hL
    exact (hopt_seq L.get hL.1 hL.2).1
  · intro T' S hT' hS hle20
    have h2 := (hopt_seq S hT' hS).2 hle20
    exact ⟨h2, by omega⟩

/-- Erratum counterexample 2 (`wfs-techreport.tex`, lines 223–230): on `Fin 2` with `T = 3`,
`f = ![2, 1]`, and `w = ![1, 1]`, every globally feasible sequence `L` has length `3`, places
symbol `0` twice (`2 > 3 / 2 = 1`), contains cyclically adjacent duplicates
(`HasAdjacentDup L.get`), and achieves objective value `3`. -/
theorem counterexample_obs1_obs2_high_demand :
    let w : Fin 2 → ℕ := ![1, 1]
    let f : Fin 2 → ℕ := ![2, 1]
    (∃ L₀ : List (Fin 2), IsWFSFeasibleList f 3 L₀) ∧
      (∀ L : List (Fin 2), IsWFSFeasibleList f 3 L →
        L.length = 3 ∧
        3 / 2 < occCount L.get 0 ∧
        HasAdjacentDup L.get ∧
        wfsListObj w L = 3) := by
  intro w f
  refine ⟨⟨trivialHeuristicList f, isWFSFeasibleList_trivialHeuristicList f (by decide)⟩, ?_⟩
  intro L hL
  have hsum_f : ∑ i : Fin 2, f i = 3 := by decide
  have hlen3 : L.length = 3 := by
    have hge := sum_le_length_of_isWFSFeasibleList hL
    have hle := hL.1
    omega
  have hsum_c : occCount L.get 0 + occCount L.get 1 = 3 := by
    have hs := sum_occCount L.get
    rw [Fin.sum_univ_two] at hs
    exact hs.trans hlen3
  have hc0_ge : 2 ≤ occCount L.get 0 := by simpa [f] using hL.2 0
  have hc1_ge : 1 ≤ occCount L.get 1 := by simpa [f] using hL.2 1
  have hc0 : occCount L.get 0 = 2 := by omega
  have hc1 : occCount L.get 1 = 1 := by omega
  have hadj : HasAdjacentDup L.get := by
    by_contra hnoadj
    have hle := occCount_le_half_of_not_hasAdjacentDup hnoadj 0
    have hdiv : L.length / 2 = 1 := by omega
    omega
  have hobj : wfsListObj w L = 3 := by
    apply le_antisymm
    · rw [wfsListObj_def, wfsObj_le_iff]; intro a
      fin_cases a
      · have hd0 := maxSymbolDist_le_len L.get 0
        simp [w]; omega
      · have hd1 := maxSymbolDist_le_len L.get 1
        simp [w]; omega
    · have hceil := ceil_div_le_maxSymbolDist L.get 1 (by omega)
      have hdiv1 : (L.length + occCount L.get 1 - 1) / occCount L.get 1 = 3 := by
        rw [hc1, Nat.div_one]; omega
      rw [hdiv1] at hceil
      have hmul : w 1 * 3 ≤ wfsListObj w L :=
        le_trans (Nat.mul_le_mul_left (w 1) hceil) (mul_maxSymbolDist_le_wfsObj w L.get 1)
      change 1 * 3 ≤ wfsListObj w L at hmul
      omega
  exact ⟨hlen3, by omega, hadj, hobj⟩

end Observation1And2

/-! ### 3. Observation 3: Objective-Based Variable Fixing -/

section Observation3

/-- Observation 3 (``, predecessor fixing): in any fixed-length MIP
solution with objective `θ < zStar`, any predecessor variable `p i t t'` whose weight-distance
product satisfies `zStar ≤ w i * circDist t t'` must vanish. -/
theorem p_eq_zero_of_objfixing {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ))
    {i : α} {t t' : Fin T'} (hz : zStar ≤ w i * circDist t t') :
    p i t t' = 0 := by
  rcases hfeas.binary_p i t t' with hp0 | hp1
  · exact hp0
  · exfalso
    have hnonneg_inner : ∀ j ∈ (Finset.univ : Finset α),
        0 ≤ ∑ q : Fin T', (w j : ℤ) * (circDist t q : ℤ) * p j t q := by
      intro j _
      refine Finset.sum_nonneg fun q _ ↦ ?_
      exact Int.mul_nonneg
        (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        ((hfeas.binary_p j t q).nonneg)
    have hterm_le_inner : (w i : ℤ) * (circDist t t' : ℤ) * p i t t' ≤
        ∑ q : Fin T', (w i : ℤ) * (circDist t q : ℤ) * p i t q := by
      refine Finset.single_le_sum
        (f := fun q ↦ (w i : ℤ) * (circDist t q : ℤ) * p i t q)
        (fun q _ ↦ ?_) (Finset.mem_univ t')
      exact Int.mul_nonneg
        (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        ((hfeas.binary_p i t q).nonneg)
    have hinner_le_outer :
        (∑ q : Fin T', (w i : ℤ) * (circDist t q : ℤ) * p i t q) ≤
          ∑ j : α, ∑ q : Fin T', (w j : ℤ) * (circDist t q : ℤ) * p j t q :=
      Finset.single_le_sum
        (f := fun j : α ↦ ∑ q : Fin T', (w j : ℤ) * (circDist t q : ℤ) * p j t q)
        hnonneg_inner (Finset.mem_univ i)
    have hobj := hfeas.sum_objpred_le t
    rw [hp1, mul_one] at hterm_le_inner
    have hz_int : (zStar : ℤ) ≤ (w i : ℤ) * (circDist t t' : ℤ) := by exact_mod_cast hz
    omega

/-- Observation 3 (``, successor fixing): in any fixed-length MIP
solution with objective `θ < zStar`, any successor variable `s i t t'` whose weight-distance
product satisfies `zStar ≤ w i * circDist t' t` must vanish. -/
theorem s_eq_zero_of_objfixing {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ))
    {i : α} {t t' : Fin T'} (hz : zStar ≤ w i * circDist t' t) :
    s i t t' = 0 := by
  rw [hfeas.s_eq_p i t t']
  exact p_eq_zero_of_objfixing hfeas hθ hz

end Observation3

/-! ### 4. Objective Cutoff $\theta(z^*)$ -/

section ObjectiveCutoff

/-- Objective cutoff `\theta(z^*)` (`wfs-techreport.tex`, line 240): the largest achievable
weight-distance product `w i * d` (`i : α`, `1 ≤ d ≤ T'`) strictly below `zStar` (`0` if none
exists). -/
def cutoffTheta {α : Type*} [Fintype α] (w : α → ℕ) (T' zStar : ℕ) : ℕ :=
  Finset.univ.sup fun i : α ↦
    ((Finset.Icc 1 T').filter (fun d ↦ w i * d < zStar)).sup (fun d ↦ w i * d)

lemma cutoffTheta_def {α : Type*} [Fintype α] (w : α → ℕ) (T' zStar : ℕ) :
    cutoffTheta w T' zStar =
      Finset.univ.sup fun i : α ↦
        ((Finset.Icc 1 T').filter (fun d ↦ w i * d < zStar)).sup (fun d ↦ w i * d) := rfl

/-- Any weight-distance product `w i * d` with `1 ≤ d ≤ T'` and `w i * d < zStar` is at most
`cutoffTheta w T' zStar`. -/
theorem mul_le_cutoffTheta {α : Type*} [Fintype α] (w : α → ℕ) {T' zStar : ℕ}
    (i : α) {d : ℕ} (hd1 : 1 ≤ d) (hdT : d ≤ T') (hlt : w i * d < zStar) :
    w i * d ≤ cutoffTheta w T' zStar := by
  have hd_mem : d ∈ (Finset.Icc 1 T').filter (fun q ↦ w i * q < zStar) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdT⟩, hlt⟩
  have hinner : w i * d ≤
      ((Finset.Icc 1 T').filter (fun q ↦ w i * q < zStar)).sup (fun q ↦ w i * q) :=
    Finset.le_sup (f := fun q ↦ w i * q) hd_mem
  have houter :
      ((Finset.Icc 1 T').filter (fun q ↦ w i * q < zStar)).sup (fun q ↦ w i * q) ≤
        cutoffTheta w T' zStar :=
    Finset.le_sup
      (f := fun j : α ↦
        ((Finset.Icc 1 T').filter (fun q ↦ w j * q < zStar)).sup (fun q ↦ w j * q))
      (Finset.mem_univ i)
  exact le_trans hinner houter

/-- Any sequence `S : Fin T' → α` with `wfsObj w S < zStar` satisfies
`wfsObj w S ≤ cutoffTheta w T' zStar`. -/
theorem wfsObj_le_cutoffTheta {α : Type*} [Fintype α] {w : α → ℕ} {T' zStar : ℕ}
    {S : Fin T' → α} (hlt : wfsObj w S < zStar) :
    wfsObj w S ≤ cutoffTheta w T' zStar := by
  rw [wfsObj_le_iff]; intro i
  by_cases h0 : occCount S i = 0
  · rw [maxSymbolDist_eq_zero_iff.mpr h0, Nat.mul_zero]; exact Nat.zero_le _
  · have hpos : 0 < occCount S i := Nat.pos_of_ne_zero h0
    have hprod_lt : w i * maxSymbolDist S i < zStar :=
      lt_of_le_of_lt (mul_maxSymbolDist_le_wfsObj w S i) hlt
    exact mul_le_cutoffTheta w i (one_le_maxSymbolDist_of_pos hpos)
      (maxSymbolDist_le_len S i) hprod_lt

private lemma exists_unique_one_of_sum_eq_one {ι : Type*} [Fintype ι] {g : ι → ℤ}
    (hbin : ∀ q, IsBinaryInt (g q)) (hsum : ∑ q : ι, g q = 1) :
    ∃ q₀ : ι, g q₀ = 1 ∧ ∀ q ≠ q₀, g q = 0 := by
  classical
  have hex : ∃ q₀ : ι, g q₀ = 1 := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ q : ι, g q = 0 := fun q ↦ (hbin q).eq_zero_of_ne_one (hno q)
    simp [hall0] at hsum
  obtain ⟨q₀, hq₀⟩ := hex
  refine ⟨q₀, hq₀, fun q hne ↦ ?_⟩
  rcases hbin q with h0 | h1
  · exact h0
  · exfalso
    have htwo : g q₀ + g q ≤ ∑ u : ι, g u := by
      have hsub : ({q₀, q} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ (hbin u).nonneg
      rw [Finset.sum_pair hne.symm] at hle
      exact hle
    omega

/-- In any fixed-length MIP solution with `θ < zStar`, every position's predecessor objective
sum is bounded above by `cutoffTheta w T' zStar`. -/
theorem sum_objpred_le_cutoffTheta {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ)) (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t' ≤
      (cutoffTheta w T' zStar : ℤ) := by
  obtain ⟨i₀, hi₀, hi₀_other⟩ :=
    exists_unique_one_of_sum_eq_one (fun i ↦ hfeas.binary_x i t) (hfeas.position t)
  have hsum_p₀ : ∑ t' : Fin T', p i₀ t t' = 1 := by rw [hfeas.sum_p i₀ t, hi₀]
  obtain ⟨t'₀, ht'₀, ht'₀_other⟩ :=
    exists_unique_one_of_sum_eq_one (fun t' ↦ hfeas.binary_p i₀ t t') hsum_p₀
  have hsum_eq : ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t' =
      (w i₀ : ℤ) * (circDist t t'₀ : ℤ) := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single t'₀]
      · rw [ht'₀, mul_one]
      · intro q _ hq; rw [ht'₀_other q hq, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro j _ hj
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hp0 : p j t q = 0 := by
        have hsum_pj : ∑ u : Fin T', p j t u = 0 := by
          rw [hfeas.sum_p j t, hi₀_other j hj]
        rcases hfeas.binary_p j t q with h0 | h1
        · exact h0
        · exfalso
          have hle : p j t q ≤ ∑ u : Fin T', p j t u :=
            Finset.single_le_sum (fun u _ ↦ (hfeas.binary_p j t u).nonneg) (Finset.mem_univ q)
          omega
      rw [hp0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum_eq]
  have hobj := hfeas.sum_objpred_le t
  rw [hsum_eq] at hobj
  have hlt_nat : w i₀ * circDist t t'₀ < zStar := by exact_mod_cast lt_of_le_of_lt hobj hθ
  have hcut := mul_le_cutoffTheta w i₀ (one_le_circDist t t'₀) (circDist_le t t'₀) hlt_nat
  exact_mod_cast hcut

/-- In any fixed-length MIP solution with `θ < zStar`, every position's successor objective
sum is bounded above by `cutoffTheta w T' zStar`. -/
theorem sum_objsucc_le_cutoffTheta {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ)) (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t' ≤
      (cutoffTheta w T' zStar : ℤ) := by
  obtain ⟨i₀, hi₀, hi₀_other⟩ :=
    exists_unique_one_of_sum_eq_one (fun i ↦ hfeas.binary_x i t) (hfeas.position t)
  have hsum_s₀ : ∑ t' : Fin T', s i₀ t t' = 1 := by rw [hfeas.sum_s i₀ t, hi₀]
  obtain ⟨t'₀, ht'₀, ht'₀_other⟩ :=
    exists_unique_one_of_sum_eq_one (fun t' ↦ hfeas.binary_s i₀ t t') hsum_s₀
  have hsum_eq : ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t' =
      (w i₀ : ℤ) * (circDist t'₀ t : ℤ) := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single t'₀]
      · rw [ht'₀, mul_one]
      · intro q _ hq; rw [ht'₀_other q hq, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro j _ hj
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hs0 : s j t q = 0 := by
        have hsum_sj : ∑ u : Fin T', s j t u = 0 := by
          rw [hfeas.sum_s j t, hi₀_other j hj]
        rcases hfeas.binary_s j t q with h0 | h1
        · exact h0
        · exfalso
          have hle : s j t q ≤ ∑ u : Fin T', s j t u :=
            Finset.single_le_sum (fun u _ ↦ (hfeas.binary_s j t u).nonneg) (Finset.mem_univ q)
          omega
      rw [hs0, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum_eq]
  have hobj := hfeas.sum_objsucc_le t
  rw [hsum_eq] at hobj
  have hlt_nat : w i₀ * circDist t'₀ t < zStar := by exact_mod_cast lt_of_le_of_lt hobj hθ
  have hcut := mul_le_cutoffTheta w i₀ (one_le_circDist t'₀ t) (circDist_le t'₀ t) hlt_nat
  exact_mod_cast hcut

/-- Any improving fixed-length MIP solution (`θ < zStar`) admits an objective value
`θ' ≤ min θ (cutoffTheta w T' zStar)` with the same binary assignment `(x, p, s)`. -/
theorem exists_mip_le_cutoffTheta {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ)) :
    ∃ θ' : ℤ, θ' ≤ θ ∧ θ' ≤ (cutoffTheta w T' zStar : ℤ) ∧
      IsFixedLenMIPFeasible w f T' x p s θ' := by
  refine ⟨min θ (cutoffTheta w T' zStar : ℤ), min_le_left _ _, min_le_right _ _, ?_⟩
  refine IsFixedLenMIPFeasible.mk' hfeas.chosenmin hfeas.position hfeas.pred_eq hfeas.succ_eq
    hfeas.predsuc_eq (fun t ↦ ?_) (fun t ↦ ?_) hfeas.binary_x hfeas.binary_p hfeas.binary_s
  · have h1 := hfeas.sum_objpred_le t
    have h2 := sum_objpred_le_cutoffTheta hfeas hθ t
    omega
  · have h1 := hfeas.sum_objsucc_le t
    have h2 := sum_objsucc_le_cutoffTheta hfeas hθ t
    omega

end ObjectiveCutoff

/-! ### 5. Observations 4, 5, and 6: Demand Lifting, Skipping, and Lifted Upper Bounds -/

section DemandLifting

/-- Observation 4 (``): lifted minimum occurrence requirement `k*_i` for
symbol `i` in a sequence of length `T'` improving upon `zStar`, defined as the least
`k ∈ [max (f i) 1, T']` with `w i * ⌈T' / k⌉ < zStar`, or `T' + 1` if none exists. -/
def liftedDemand {α : Type*} (w f : α → ℕ) (T' zStar : ℕ) (i : α) : ℕ :=
  let cand := (Finset.Icc (max (f i) 1) T').filter (fun k ↦ w i * ((T' + k - 1) / k) < zStar)
  if h : cand.Nonempty then cand.min' h else T' + 1

lemma liftedDemand_def {α : Type*} (w f : α → ℕ) (T' zStar : ℕ) (i : α) :
    liftedDemand w f T' zStar i =
      let cand := (Finset.Icc (max (f i) 1) T').filter (fun k ↦ w i * ((T' + k - 1) / k) < zStar)
      if h : cand.Nonempty then cand.min' h else T' + 1 := rfl

/-- `liftedDemand w f T' zStar i` is always at least `1`. -/
theorem one_le_liftedDemand {α : Type*} (w f : α → ℕ) (T' zStar : ℕ) (i : α) :
    1 ≤ liftedDemand w f T' zStar i := by
  rw [liftedDemand_def]; dsimp only
  split_ifs with h
  · have hmem := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
    omega
  · omega

/-- `liftedDemand w f T' zStar i` is always at most `T' + 1`. -/
theorem liftedDemand_le_succ {α : Type*} (w f : α → ℕ) (T' zStar : ℕ) (i : α) :
    liftedDemand w f T' zStar i ≤ T' + 1 := by
  rw [liftedDemand_def]; dsimp only
  split_ifs with h
  · have hmem := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
    omega
  · exact le_refl _

/-- Any count `k ∈ [max (f i) 1, T']` whose ceiling-gap product satisfies
`w i * ((T' + k - 1) / k) < zStar` bounds `liftedDemand w f T' zStar i` from above. -/
theorem liftedDemand_le_of_lt {α : Type*} (w f : α → ℕ) {T' zStar : ℕ} (i : α) {k : ℕ}
    (hk_lo : max (f i) 1 ≤ k) (hk_hi : k ≤ T') (hlt : w i * ((T' + k - 1) / k) < zStar) :
    liftedDemand w f T' zStar i ≤ k := by
  rw [liftedDemand_def]; dsimp only
  have hmem : k ∈ (Finset.Icc (max (f i) 1) T').filter (fun q ↦ w i * ((T' + q - 1) / q) < zStar) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, hlt⟩
  have hne : ((Finset.Icc (max (f i) 1) T').filter
      (fun q ↦ w i * ((T' + q - 1) / q) < zStar)).Nonempty := ⟨k, hmem⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ k hmem

/-- Observation 4 (``, sequence form): in any feasible sequence
`S : Fin T' → α` with `wfsObj w S < zStar`, every symbol `i` with `1 ≤ f i` occurs at least
`liftedDemand w f T' zStar i` times. -/
theorem liftedDemand_le_occCount {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {S : Fin T' → α} (hS : IsFixedLenFeasible f S) (hw : wfsObj w S < zStar)
    {i : α} (hfi : 1 ≤ f i) :
    liftedDemand w f T' zStar i ≤ occCount S i := by
  have hk_lo : max (f i) 1 ≤ occCount S i := Nat.max_le.mpr ⟨hS i, le_trans hfi (hS i)⟩
  have hk_hi : occCount S i ≤ T' := by
    calc
      occCount S i ≤ (Finset.univ : Finset (Fin T')).card := Finset.card_le_univ _
      _ = T' := Fintype.card_fin T'
  have hpos : 0 < occCount S i := by omega
  have hceil := ceil_div_le_maxSymbolDist S i hpos
  have hlt : w i * ((T' + occCount S i - 1) / occCount S i) < zStar :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w i) hceil)
      (lt_of_le_of_lt (mul_maxSymbolDist_le_wfsObj w S i) hw)
  exact liftedDemand_le_of_lt w f i hk_lo hk_hi hlt

/-- Observation 4 (``, MIP form): in any fixed-length MIP solution with
`θ < zStar`, every symbol `i` with `1 ≤ f i` satisfies
`liftedDemand w f T' zStar i ≤ ∑ t, x i t`. -/
theorem liftedDemand_le_sum_x {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ))
    {i : α} (hfi : 1 ≤ f i) :
    (liftedDemand w f T' zStar i : ℤ) ≤ ∑ t : Fin T', x i t := by
  let A : Finset (Fin T') :=
    @Finset.filter (Fin T') (fun t ↦ x i t = 1) (Classical.decPred _) Finset.univ
  have hsum_x : ∑ t : Fin T', x i t = (A.card : ℤ) := by
    have h1 : ∑ t : Fin T', x i t = ∑ t : Fin T', (if t ∈ A then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hfeas.binary_x i t with hx0 | hx1
      · simp [hx0]
      · simp [hx1]
    rw [h1, Finset.sum_boole]
    congr 2; ext t; simp
  rw [hsum_x, Int.ofNat_le]
  have hfi_le : f i ≤ A.card := by
    have hch := hfeas.chosenmin i
    rw [hsum_x] at hch
    exact_mod_cast hch
  have hk_lo : max (f i) 1 ≤ A.card := Nat.max_le.mpr ⟨hfi_le, le_trans hfi hfi_le⟩
  have hk_hi : A.card ≤ T' := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin T')).card := Finset.card_le_univ _
      _ = T' := Fintype.card_fin T'
  let S_i : Fin T' → Bool := fun t ↦ @decide (t ∈ A) (Classical.propDecidable _)
  have hocc_eq : occFinset S_i true = A := by
    ext t; simp [occFinset_def, S_i]
  have hcount_eq : occCount S_i true = A.card := by
    rw [occCount_def, hocc_eq]
  have hpos : 0 < occCount S_i true := by omega
  have hmax_lt : w i * maxSymbolDist S_i true < zStar := by
    by_cases hwi0 : w i = 0
    · rw [hwi0, Nat.zero_mul]
      have hne_A : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t₀, _⟩ := hne_A
      have hnonneg : (0 : ℤ) ≤ ∑ j : α, ∑ q : Fin T',
          (w j : ℤ) * (circDist t₀ q : ℤ) * p j t₀ q := by
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
        exact Int.mul_nonneg
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          ((hfeas.binary_p j t₀ q).nonneg)
      have hobj := hfeas.sum_objpred_le t₀
      exact_mod_cast lt_of_le_of_lt (le_trans hnonneg hobj) hθ
    · rw [maxSymbolDist_eq_sup_circPred, hocc_eq]
      have hsup_lt : (A.sup fun t ↦ circDist t (circPred S_i t)) * w i < zStar := by
        have hne_A : A.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨t₀, ht₀_mem, hsup_eq⟩ := Finset.exists_mem_eq_sup A hne_A
          (fun t ↦ circDist t (circPred S_i t))
        rw [hsup_eq]
        have hxt₀ : x i t₀ = 1 := by
          simpa [A] using ht₀_mem
        have hsum_p₀ : ∑ t' : Fin T', p i t₀ t' = 1 := by rw [hfeas.sum_p i t₀, hxt₀]
        obtain ⟨t'₀, ht'₀, _⟩ :=
          exists_unique_one_of_sum_eq_one (fun t' ↦ hfeas.binary_p i t₀ t') hsum_p₀
        have hs_eq1 : s i t'₀ t₀ = 1 := by rw [hfeas.s_eq_p i t'₀ t₀, ht'₀]
        have hxt'₀ : x i t'₀ = 1 := by
          have hle : s i t'₀ t₀ ≤ ∑ q : Fin T', s i t'₀ q :=
            Finset.single_le_sum
              (fun q _ ↦ (hfeas.binary_s i t'₀ q).nonneg) (Finset.mem_univ t₀)
          rw [hfeas.sum_s i t'₀, hs_eq1] at hle
          rcases hfeas.binary_x i t'₀ with hx0 | hx1 <;> omega
        have ht'₀_mem : t'₀ ∈ A := by simp [A, hxt'₀]
        have hSt'₀ : S_i t'₀ = S_i t₀ := by simp [S_i, ht'₀_mem, ht₀_mem]
        have hdist_le := circDist_circPred_le_of_eq hSt'₀
        have hterm_le_inner : (w i : ℤ) * (circDist t₀ t'₀ : ℤ) * p i t₀ t'₀ ≤
            ∑ q : Fin T', (w i : ℤ) * (circDist t₀ q : ℤ) * p i t₀ q := by
          refine Finset.single_le_sum
            (f := fun q ↦ (w i : ℤ) * (circDist t₀ q : ℤ) * p i t₀ q)
            (fun q _ ↦ ?_) (Finset.mem_univ t'₀)
          exact Int.mul_nonneg
            (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            ((hfeas.binary_p i t₀ q).nonneg)
        have hinner_le_outer :
            (∑ q : Fin T', (w i : ℤ) * (circDist t₀ q : ℤ) * p i t₀ q) ≤
              ∑ j : α, ∑ q : Fin T', (w j : ℤ) * (circDist t₀ q : ℤ) * p j t₀ q := by
          refine Finset.single_le_sum
            (f := fun j : α ↦ ∑ q : Fin T', (w j : ℤ) * (circDist t₀ q : ℤ) * p j t₀ q)
            (fun j _ ↦ ?_) (Finset.mem_univ i)
          refine Finset.sum_nonneg fun q _ ↦ ?_
          exact Int.mul_nonneg
            (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            ((hfeas.binary_p j t₀ q).nonneg)
        have hobj := hfeas.sum_objpred_le t₀
        rw [ht'₀, mul_one] at hterm_le_inner
        have hprod_lt : w i * circDist t₀ t'₀ < zStar := by exact_mod_cast by omega
        calc
          circDist t₀ (circPred S_i t₀) * w i ≤ circDist t₀ t'₀ * w i :=
            Nat.mul_le_mul_right (w i) hdist_le
          _ = w i * circDist t₀ t'₀ := Nat.mul_comm _ _
          _ < zStar := hprod_lt
      rwa [Nat.mul_comm]
  have hceil := ceil_div_le_maxSymbolDist S_i true hpos
  rw [hcount_eq] at hceil
  have hlt : w i * ((T' + A.card - 1) / A.card) < zStar :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (w i) hceil) hmax_lt
  exact liftedDemand_le_of_lt w f i hk_lo hk_hi hlt

/-- Total lifted demand `K* = ∑_i k*_i` (``). -/
def totalLiftedDemand {α : Type*} [Fintype α] (w f : α → ℕ) (T' zStar : ℕ) : ℕ :=
  ∑ i : α, liftedDemand w f T' zStar i

lemma totalLiftedDemand_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' zStar : ℕ) :
    totalLiftedDemand w f T' zStar = ∑ i : α, liftedDemand w f T' zStar i := rfl

/-- Observation 5 (``, sequence form): if `T' < totalLiftedDemand w f T' zStar`,
then no fixed-length feasible sequence of length `T'` can achieve objective `< zStar`. -/
theorem no_improving_of_lt_totalLiftedDemand {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    (hf : ∀ i, 1 ≤ f i) (hlt : T' < totalLiftedDemand w f T' zStar)
    {S : Fin T' → α} (hS : IsFixedLenFeasible f S) :
    ¬ (wfsObj w S < zStar) := by
  intro hw
  have hsum : totalLiftedDemand w f T' zStar ≤ T' := by
    rw [totalLiftedDemand_def]
    calc
      ∑ i : α, liftedDemand w f T' zStar i ≤ ∑ i : α, occCount S i :=
        Finset.sum_le_sum fun i _ ↦ liftedDemand_le_occCount hS hw (hf i)
      _ = T' := sum_occCount S
  omega

/-- Observation 5 (``, MIP form): if `T' < totalLiftedDemand w f T' zStar`,
then no fixed-length MIP solution of length `T'` can achieve objective `θ < zStar`. -/
theorem no_improving_mip_of_lt_totalLiftedDemand {α : Type*} [Fintype α] {w f : α → ℕ}
    {T' zStar : ℕ} (hf : ∀ i, 1 ≤ f i) (hlt : T' < totalLiftedDemand w f T' zStar)
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) :
    ¬ (θ < (zStar : ℤ)) := by
  intro hθ
  have hsum : (totalLiftedDemand w f T' zStar : ℤ) ≤ (T' : ℤ) := by
    rw [totalLiftedDemand_def, Nat.cast_sum]
    calc
      ∑ i : α, (liftedDemand w f T' zStar i : ℤ) ≤ ∑ i : α, ∑ t : Fin T', x i t :=
        Finset.sum_le_sum fun i _ ↦ liftedDemand_le_sum_x hfeas hθ (hf i)
      _ = ∑ t : Fin T', ∑ i : α, x i t := Finset.sum_comm
      _ = ∑ _t : Fin T', (1 : ℤ) := Finset.sum_congr rfl fun t _ ↦ hfeas.position t
      _ = (T' : ℤ) := by simp
  omega

/-- Observation 6 (``, ``): lifted upper bound
`M*_i = T' - K* + k*_i` on the number of occurrences of symbol `i` in an improving sequence
of length `T'`. -/
def liftedUpperBound {α : Type*} [Fintype α] (w f : α → ℕ) (T' zStar : ℕ) (i : α) : ℕ :=
  T' - totalLiftedDemand w f T' zStar + liftedDemand w f T' zStar i

lemma liftedUpperBound_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' zStar : ℕ) (i : α) :
    liftedUpperBound w f T' zStar i =
      T' - totalLiftedDemand w f T' zStar + liftedDemand w f T' zStar i := rfl

/-- Observation 6 (``, ``, sequence form): in any feasible sequence
`S : Fin T' → α` with `wfsObj w S < zStar`, every symbol `i` occurs at most
`liftedUpperBound w f T' zStar i` times. -/
theorem occCount_le_liftedUpperBound {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    (hf : ∀ j, 1 ≤ f j) {S : Fin T' → α} (hS : IsFixedLenFeasible f S)
    (hw : wfsObj w S < zStar) (i : α) :
    occCount S i ≤ liftedUpperBound w f T' zStar i := by
  classical
  have hsum_le : totalLiftedDemand w f T' zStar ≤ T' := by
    rw [totalLiftedDemand_def]
    calc
      ∑ j : α, liftedDemand w f T' zStar j ≤ ∑ j : α, occCount S j :=
        Finset.sum_le_sum fun j _ ↦ liftedDemand_le_occCount hS hw (hf j)
      _ = T' := sum_occCount S
  have hsum_k : liftedDemand w f T' zStar i +
      ∑ j ∈ Finset.univ.erase i, liftedDemand w f T' zStar j =
        totalLiftedDemand w f T' zStar :=
    Finset.add_sum_erase Finset.univ (liftedDemand w f T' zStar) (Finset.mem_univ i)
  have hsum_c : occCount S i + ∑ j ∈ Finset.univ.erase i, occCount S j = T' := by
    rw [Finset.add_sum_erase Finset.univ (occCount S) (Finset.mem_univ i), sum_occCount]
  have herase_le : ∑ j ∈ Finset.univ.erase i, liftedDemand w f T' zStar j ≤
      ∑ j ∈ Finset.univ.erase i, occCount S j :=
    Finset.sum_le_sum fun j _ ↦ liftedDemand_le_occCount hS hw (hf j)
  rw [liftedUpperBound_def]; omega

/-- Observation 6 (``, ``, MIP form): in any fixed-length MIP
solution with `θ < zStar`, every symbol `i` satisfies
`∑ t, x i t ≤ liftedUpperBound w f T' zStar i`. -/
theorem sum_x_le_liftedUpperBound {α : Type*} [Fintype α] {w f : α → ℕ} {T' zStar : ℕ}
    (hf : ∀ j, 1 ≤ f j) {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (hfeas : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : θ < (zStar : ℤ)) (i : α) :
    ∑ t : Fin T', x i t ≤ (liftedUpperBound w f T' zStar i : ℤ) := by
  classical
  have htot_x : ∑ j : α, ∑ t : Fin T', x j t = (T' : ℤ) := by
    calc
      ∑ j : α, ∑ t : Fin T', x j t = ∑ t : Fin T', ∑ j : α, x j t := Finset.sum_comm
      _ = ∑ _t : Fin T', (1 : ℤ) := Finset.sum_congr rfl fun t _ ↦ hfeas.position t
      _ = (T' : ℤ) := by simp
  have hsum_le : totalLiftedDemand w f T' zStar ≤ T' := by
    have hle_int : (totalLiftedDemand w f T' zStar : ℤ) ≤ (T' : ℤ) := by
      rw [totalLiftedDemand_def, Nat.cast_sum, ← htot_x]
      exact Finset.sum_le_sum fun j _ ↦ liftedDemand_le_sum_x hfeas hθ (hf j)
    exact_mod_cast hle_int
  have hsum_k : liftedDemand w f T' zStar i +
      ∑ j ∈ Finset.univ.erase i, liftedDemand w f T' zStar j =
        totalLiftedDemand w f T' zStar :=
    Finset.add_sum_erase Finset.univ (liftedDemand w f T' zStar) (Finset.mem_univ i)
  have hsum_x : (∑ t : Fin T', x i t) +
      ∑ j ∈ Finset.univ.erase i, ∑ t : Fin T', x j t = (T' : ℤ) := by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ ∑ t : Fin T', x j t) (Finset.mem_univ i), htot_x]
  have herase_le : ((∑ j ∈ Finset.univ.erase i, liftedDemand w f T' zStar j : ℕ) : ℤ) ≤
      ∑ j ∈ Finset.univ.erase i, ∑ t : Fin T', x j t := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ ↦ liftedDemand_le_sum_x hfeas hθ (hf j)
  rw [liftedUpperBound_def]; omega

end DemandLifting

end Papers.arxiv_2108_03024

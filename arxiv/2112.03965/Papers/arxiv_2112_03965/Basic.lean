module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Prachi Shah, "Lower bound
   on size of branch-and-bound trees for solving lot-sizing problem", arXiv:2112.03965,
   https://arxiv.org/abs/2112.03965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.LotSizing.MilpFormulation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dey–Shah Lot-Sizing Instance Family and MILP Optimal Value

This module formalizes the hard family of uncapacitated lot-sizing instances introduced by
Dey and Shah (`arXiv:2112.03965`, Equation `(2)` and Claim 1) and proves that for every horizon
`n : ℕ`, the exact mixed-integer linear programming optimal objective value is
`n * (n + 1) / 2 + n`.

## Main declarations

- `Papers.arxiv_2112_03965.unitCost`, `Papers.arxiv_2112_03965.fixedCost`,
  `Papers.arxiv_2112_03965.demand`, `Papers.arxiv_2112_03965.optVal`: instance parameters
  `p_j = n - j + 1`, `f_j = 1`, `d_j = 1` (in 0-based `Fin n` indexing, `p i = n - i`) and
  optimal MILP value `n * (n + 1) / 2 + n`.
- `Papers.arxiv_2112_03965.allOnesPlan`,
  `Papers.arxiv_2112_03965.allOnesPlan_mem_milpFeasibleSet`,
  `Papers.arxiv_2112_03965.milpObj_allOnesPlan`: lot-for-lot integer feasible plan `(1, 1)` and
  its objective value.
- `Papers.arxiv_2112_03965.optVal_le_milpObj_of_mem_milpFeasibleSet`,
  `Papers.arxiv_2112_03965.claim_mip_opt_val`,
  `Papers.arxiv_2112_03965.sInf_milpObj_eq_optVal`: Claim 1,
  establishing that `optVal n` is the minimum objective value over `milpFeasibleSet (demand n)`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2112.03965`):
- Equation  (lines 88–92): `unitCost`, `fixedCost`, `demand`.
- Claim  (lines 103–134): `optVal`,
  `optVal_le_milpObj_of_mem_milpFeasibleSet`, `claim_mip_opt_val`, `sInf_milpObj_eq_optVal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_03965

open Optimization PaperLib.Optimization.LotSizing

/-! ### 1. Instance Family Parameters and Cumulative Demands -/

/-- Unit production cost `p_i = n - i` (corresponding to `n - j + 1` in 1-based indexing) for the
`n`-period Dey–Shah lot-sizing instance. -/
def unitCost (n : ℕ) (i : Fin n) : ℝ :=
  ((n - (i : ℕ) : ℕ) : ℝ)

lemma unitCost_def (n : ℕ) (i : Fin n) :
    unitCost n i = ((n - (i : ℕ) : ℕ) : ℝ) :=
  rfl

@[simp]
lemma unitCost_apply (n : ℕ) (i : Fin n) :
    unitCost n i = ((n - (i : ℕ) : ℕ) : ℝ) :=
  rfl

/-- Fixed setup cost `f_i = 1` for the `n`-period Dey–Shah lot-sizing instance. -/
def fixedCost (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1

lemma fixedCost_def (n : ℕ) : fixedCost n = fun _ ↦ 1 := rfl

@[simp]
lemma fixedCost_apply (n : ℕ) (i : Fin n) : fixedCost n i = 1 := rfl

/-- Period demand `d_i = 1` for the `n`-period Dey–Shah lot-sizing instance. -/
def demand (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1

lemma demand_def (n : ℕ) : demand n = fun _ ↦ 1 := rfl

@[simp]
lemma demand_apply (n : ℕ) (i : Fin n) : demand n i = 1 := rfl

/-- Closed-form MILP optimal value `n * (n + 1) / 2 + n` for the `n`-period instance. -/
noncomputable def optVal (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) / 2 + (n : ℝ)

lemma optVal_def (n : ℕ) :
    optVal n = (n : ℝ) * ((n : ℝ) + 1) / 2 + (n : ℝ) :=
  rfl

/-- Cumulative demand from period `0` to `i` equals `i + 1`. -/
lemma cumDemand_demand_zero (n : ℕ) (i : Fin n) :
    cumDemand (demand n) ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩ i = ((i : ℕ) : ℝ) + 1 := by
  rw [cumDemand_zero_eq_sum_Iic]
  simp [Fin.card_Iic]

/-- Cumulative demand from period `i` to `n - 1` equals `n - i`. -/
lemma cumDemand_demand_last (n : ℕ) (i : Fin n) :
    cumDemand (demand n) i
      ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) Nat.one_pos⟩ =
      ((n - (i : ℕ) : ℕ) : ℝ) := by
  rw [cumDemand_def]
  simp only [demand_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  have hcard :
      (Finset.Icc i
        ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) Nat.one_pos⟩).card =
        (Finset.Icc (i : ℕ) (n - 1)).card := by
    refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hmn : m < n := by omega
      refine ⟨⟨m, hmn⟩, ?_, rfl⟩
      simp only [Finset.mem_Icc, Fin.le_iff_val_le_val]
      exact hm
  rw [hcard, Nat.card_Icc]
  omega

/-- The lot-for-lot integer feasible solution `(x, y) = (1, 1)`. -/
def allOnesPlan (n : ℕ) : (Fin n ⊕ Fin n) → ℝ :=
  joinVars 1 1

lemma allOnesPlan_def (n : ℕ) : allOnesPlan n = joinVars 1 1 := rfl

/-- `allOnesPlan n` belongs to `milpFeasibleSet (demand n)`. -/
theorem allOnesPlan_mem_milpFeasibleSet (n : ℕ) :
    allOnesPlan n ∈ milpFeasibleSet (demand n) :=
  lotForLot_mem_milpFeasibleSet fun _ ↦ zero_le_one

private lemma sum_range_add_two (m : ℕ) :
    ∑ r ∈ Finset.range m, ((r : ℝ) + 2) = (m : ℝ) * ((m : ℝ) + 1) / 2 + (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- Objective value of `allOnesPlan n` equals `optVal n`. -/
theorem milpObj_allOnesPlan (n : ℕ) :
    milpObj (unitCost n) (fixedCost n) (allOnesPlan n) = optVal n := by
  simp only [allOnesPlan, milpObj_joinVars, unitCost_apply, fixedCost_apply, Pi.one_apply, mul_one]
  have h1 : ∑ i : Fin n, ((n - (i : ℕ) : ℕ) : ℝ) = ∑ r ∈ Finset.range n, ((r : ℝ) + 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun i _ ↦ i.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun r _ ↦ ⟨r.rev, Finset.mem_univ _, Fin.rev_rev r⟩) ?_
    intro i _
    simp only [Fin.val_rev]
    have hi : (i : ℕ) < n := i.2
    have hsub : n - (i : ℕ) = n - ((i : ℕ) + 1) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  have h2 : ∑ _ : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    optVal_def]
  have hsum : ∑ r ∈ Finset.range n, (r : ℝ) + (n : ℝ) + (n : ℝ) =
      ∑ r ∈ Finset.range n, ((r : ℝ) + 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum, sum_range_add_two n]

/-! ### 2. Abel Summation Identity and MILP Optimality (Claim 1) -/

private lemma prodCost_eq_sum_prefix {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, unitCost n i * x i =
      ∑ i : Fin n, ∑ k ∈ Finset.Iic i, x k := by
  classical
  have h1 :
      ∑ i : Fin n, ∑ k ∈ Finset.Iic i, x k =
        ∑ i : Fin n, ∑ k : Fin n, if k ≤ i then x k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, unitCost_apply]
  congr 1
  norm_cast
  have hcard : (Finset.univ.filter fun i : Fin n ↦ k ≤ i).card = (Finset.Ico (k : ℕ) n).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hi
      simp only [Finset.mem_Ico]
      exact ⟨hi, i.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      exact hm.1
  rw [hcard, Nat.card_Ico]

/-- Every MILP-feasible solution of the `n`-period Dey–Shah lot-sizing instance has objective
value at least `optVal n` (`n * (n + 1) / 2 + n`). -/
theorem optVal_le_milpObj_of_mem_milpFeasibleSet {n : ℕ} {w : (Fin n ⊕ Fin n) → ℝ}
    (hw : w ∈ milpFeasibleSet (demand n)) :
    optVal n ≤ milpObj (unitCost n) (fixedCost n) w := by
  classical
  obtain ⟨⟨hpre, htot, hcap, hx_nn, _⟩, hbin⟩ := mem_milpFeasibleSet_iff.mp hw
  have hobj :
      milpObj (unitCost n) (fixedCost n) w =
        ∑ r ∈ (Finset.range n).attach,
          ((∑ k ∈ Finset.Iic (⟨r.1, Finset.mem_range.mp r.2⟩ : Fin n), prodVar w k) +
            setupVar w ⟨r.1, Finset.mem_range.mp r.2⟩) := by
    rw [milpObj_def, prodCost_eq_sum_prefix (prodVar w), ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Fin.ext (Subtype.ext_iff.mp h))
      (fun r _ ↦ ⟨⟨r.1, Finset.mem_range.mp r.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩) ?_
    intro i _
    simp [fixedCost_apply]
  have hy0 : ∀ hn : 0 < n, setupVar w ⟨0, hn⟩ = 1 := by
    intro hn
    rcases hbin ⟨0, hn⟩ with h0 | h1
    · have hcap0 := hcap ⟨0, hn⟩
      rw [cumDemand_demand_last, h0, mul_zero] at hcap0
      have hx0_le : prodVar w ⟨0, hn⟩ ≤ 0 := hcap0
      have hx0_ge : 1 ≤ prodVar w ⟨0, hn⟩ := by
        by_cases h1n : 1 < n
        · have hp0 := hpre ⟨0, hn⟩ h1n
          rw [cumDemand_demand_zero] at hp0
          have hIic0 : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
            ext k
            simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]
            omega
          rw [hIic0, Finset.sum_singleton] at hp0
          simpa using hp0
        · have hn1 : n = 1 := by omega
          subst hn1
          have hsum1 : prodVar w ⟨0, hn⟩ = 1 := by
            simpa [Fin.sum_univ_one] using htot
          linarith
      linarith
    · exact h1
  have hprefix_ge : ∀ m : ℕ, ∀ hm : m ≤ n,
      (m = n ∨ ∃ hm' : m < n, setupVar w ⟨m, hm'⟩ = 1) →
      ∑ r ∈ Finset.range m, ((r : ℝ) + 2) ≤
        ∑ r ∈ (Finset.range m).attach,
          ((∑ k ∈ Finset.Iic
              (⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) hm⟩ : Fin n), prodVar w k) +
            setupVar w ⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm hbound
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · let A := (Finset.range m).filter (fun a ↦ ∃ ha : a < n, setupVar w ⟨a, ha⟩ = 1)
          have hA_ne : A.Nonempty := by
            refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, ?_⟩⟩
            have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hm
            exact ⟨hn_pos, hy0 hn_pos⟩
          let a := A.max' hA_ne
          have ha_mem : a ∈ A := Finset.max'_mem A hA_ne
          have ha_lt_m : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
          obtain ⟨ha_lt_n, hya⟩ := (Finset.mem_filter.mp ha_mem).2
          have h_ih := ih a ha_lt_m (le_of_lt ha_lt_n) (Or.inr ⟨ha_lt_n, hya⟩)
          have hzero_after : ∀ k : ℕ, a < k → k < m →
              ∀ hk : k < n, prodVar w ⟨k, hk⟩ = 0 := by
            intro k hak hkm hk
            have hyk_ne : setupVar w ⟨k, hk⟩ ≠ 1 := by
              intro hyk1
              have hkA : k ∈ A :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, ⟨hk, hyk1⟩⟩
              exact not_lt_of_ge (Finset.le_max' A k hkA) hak
            have hyk0 : setupVar w ⟨k, hk⟩ = 0 :=
              (hbin ⟨k, hk⟩).resolve_right hyk_ne
            have hcapk := hcap ⟨k, hk⟩
            rw [hyk0, mul_zero] at hcapk
            exact le_antisymm hcapk (hx_nn ⟨k, hk⟩)
          have hpref_m :
              (m : ℝ) ≤
                ∑ k ∈ Finset.Iic (⟨m - 1, by omega⟩ : Fin n), prodVar w k := by
            by_cases hmn : m < n
            · have hp := hpre ⟨m - 1, by omega⟩ (by dsimp only; omega)
              rw [cumDemand_demand_zero] at hp
              have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                have : m - 1 + 1 = m := by omega
                exact_mod_cast this
              linarith
            · have hmn_eq : m = n := by omega
              subst hmn_eq
              have hIic_univ : Finset.Iic (⟨m - 1, by omega⟩ : Fin m) = Finset.univ := by
                ext k
                simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]
                omega
              rw [hIic_univ, htot]
              simp
          have hpref_const : ∀ r : ℕ, a ≤ r → r < m →
              ∀ hr : r < n,
                ∑ k ∈ Finset.Iic (⟨m - 1, by omega⟩ : Fin n), prodVar w k =
                  ∑ k ∈ Finset.Iic (⟨r, hr⟩ : Fin n), prodVar w k := by
            intro r har hrm hr
            have hsub : Finset.Iic (⟨r, hr⟩ : Fin n) ⊆ Finset.Iic (⟨m - 1, by omega⟩ : Fin n) := by
              intro k hk
              simp only [Finset.mem_Iic, Fin.le_iff_val_le_val] at hk ⊢
              omega
            rw [← Finset.sum_sdiff hsub]
            have hdiff_zero :
                ∑ k ∈ Finset.Iic (⟨m - 1, by omega⟩ : Fin n) \ Finset.Iic (⟨r, hr⟩ : Fin n),
                  prodVar w k = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              simp only [Finset.mem_sdiff, Finset.mem_Iic, Fin.le_iff_val_le_val, not_le] at hk
              exact hzero_after k (by omega) (by omega) k.2
            rw [hdiff_zero, zero_add]
          let g : ℕ → ℝ := fun r ↦
            if hr : r < n then
              (∑ k ∈ Finset.Iic (⟨r, hr⟩ : Fin n), prodVar w k) + setupVar w ⟨r, hr⟩
            else 0
          have hg_attach : ∀ k : ℕ, ∀ hk : k ≤ n,
              (∑ r ∈ (Finset.range k).attach,
                ((∑ j ∈ Finset.Iic (⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) hk⟩ : Fin n),
                    prodVar w j) +
                  setupVar w ⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) hk⟩)) =
                ∑ r ∈ Finset.range k, g r := by
            intro k hk
            rw [← Finset.sum_attach (Finset.range k) g]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hrn : r.1 < n := lt_of_lt_of_le (Finset.mem_range.mp r.2) hk
            simp only [g]
            split_ifs
            rfl
          rw [hg_attach m hm]
          rw [hg_attach a (le_of_lt ha_lt_n)] at h_ih
          rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt ha_lt_m),
            ← Finset.sum_range_add_sum_Ico g (le_of_lt ha_lt_m)]
          have hblock_rhs :
              ((m - a : ℕ) : ℝ) * (m : ℝ) + 1 ≤ ∑ r ∈ Finset.Ico a m, g r := by
            have hsum1 :
                ((m - a : ℕ) : ℝ) * (m : ℝ) ≤
                  ∑ r ∈ Finset.Ico a m,
                    if hr : r < n then
                      ∑ k ∈ Finset.Iic (⟨r, hr⟩ : Fin n), prodVar w k
                    else 0 := by
              calc ((m - a : ℕ) : ℝ) * (m : ℝ)
                    = ∑ _ ∈ Finset.Ico a m, (m : ℝ) := by simp [Nat.card_Ico]
                  _ ≤ ∑ r ∈ Finset.Ico a m,
                        if hr : r < n then
                          ∑ k ∈ Finset.Iic (⟨r, hr⟩ : Fin n), prodVar w k
                        else 0 := by
                        refine Finset.sum_le_sum fun r hr ↦ ?_
                        have hr_bounds := Finset.mem_Ico.mp hr
                        have hrn : r < n := lt_of_lt_of_le hr_bounds.2 hm
                        split_ifs
                        rw [← hpref_const r hr_bounds.1 hr_bounds.2 hrn]
                        exact hpref_m
            have hsum2 :
                (1 : ℝ) ≤
                  ∑ r ∈ Finset.Ico a m,
                    if hr : r < n then setupVar w ⟨r, hr⟩ else 0 := by
              have ha_ico : a ∈ Finset.Ico a m := Finset.mem_Ico.mpr ⟨le_rfl, ha_lt_m⟩
              have hnonneg : ∀ r ∈ Finset.Ico a m,
                  0 ≤ if hr : r < n then setupVar w ⟨r, hr⟩ else 0 := by
                intro r hr
                have hrn : r < n := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hm
                split_ifs
                exact (hbin ⟨r, hrn⟩).nonneg
              calc (1 : ℝ) = if hr : a < n then setupVar w ⟨a, hr⟩ else 0 := by
                      split_ifs
                      exact hya.symm
                _ ≤ ∑ r ∈ Finset.Ico a m,
                      if hr : r < n then setupVar w ⟨r, hr⟩ else 0 :=
                    Finset.single_le_sum hnonneg ha_ico
            have hsplit_g :
                ∑ r ∈ Finset.Ico a m, g r =
                  (∑ r ∈ Finset.Ico a m,
                    if hr : r < n then
                      ∑ k ∈ Finset.Iic (⟨r, hr⟩ : Fin n), prodVar w k
                    else 0) +
                  ∑ r ∈ Finset.Ico a m,
                    if hr : r < n then setupVar w ⟨r, hr⟩ else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrn : r < n := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hm
              simp only [g]
              split_ifs
              rfl
            linarith
          have hblock_lhs :
              ∑ r ∈ Finset.Ico a m, ((r : ℝ) + 2) ≤ ((m - a : ℕ) : ℝ) * (m : ℝ) + 1 := by
            have hsum_ico :
                ∑ r ∈ Finset.Ico a m, ((r : ℝ) + 2) =
                  ∑ r ∈ Finset.range m, ((r : ℝ) + 2) - ∑ r ∈ Finset.range a, ((r : ℝ) + 2) :=
              Finset.sum_Ico_eq_sub _ (le_of_lt ha_lt_m)
            rw [hsum_ico, sum_range_add_two m, sum_range_add_two a]
            have hsub_cast : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) :=
              Nat.cast_sub (le_of_lt ha_lt_m)
            rw [hsub_cast]
            have hsq : (0 : ℝ) ≤ ((m : ℝ) - (a : ℝ) - 1) * ((m : ℝ) - (a : ℝ) - 2) := by
              have hint : (0 : ℤ) ≤ ((m : ℤ) - (a : ℤ) - 1) * ((m : ℤ) - (a : ℤ) - 2) := by
                have hdiff : (1 : ℤ) ≤ (m : ℤ) - (a : ℤ) := by omega
                rcases eq_or_lt_of_le hdiff with h1 | h2
                · rw [← h1]
                  norm_num
                · exact mul_nonneg (by omega) (by omega)
              exact_mod_cast hint
            linarith
          linarith
  rw [hobj, optVal_def, ← sum_range_add_two n]
  exact hprefix_ge n le_rfl (Or.inl rfl)

/-- **Claim 1**: For the `n`-period Dey–Shah lot-sizing instance,
`optVal n` (`n * (n + 1) / 2 + n`) is the minimum objective value over all MILP-feasible
solutions. -/
theorem claim_mip_opt_val (n : ℕ) :
    IsLeast ((milpObj (unitCost n) (fixedCost n)) '' milpFeasibleSet (demand n)) (optVal n) :=
  ⟨⟨allOnesPlan n, allOnesPlan_mem_milpFeasibleSet n, milpObj_allOnesPlan n⟩,
    fun _ ⟨_, hw, hval⟩ ↦ hval ▸ optVal_le_milpObj_of_mem_milpFeasibleSet hw⟩

/-- Infimum formulation of Claim 1: `sInf` of the MILP objective values over
`milpFeasibleSet (demand n)` equals `optVal n`. -/
theorem sInf_milpObj_eq_optVal (n : ℕ) :
    sInf ((milpObj (unitCost n) (fixedCost n)) '' milpFeasibleSet (demand n)) = optVal n :=
  (claim_mip_opt_val n).csInf_eq

end Papers.arxiv_2112_03965

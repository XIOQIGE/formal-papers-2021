module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Eßmann, Tobias Nipkow, Simon
   Robillard, Ujkan Sulejmani, "Verified Approximation Algorithms", arXiv:2104.13851,
   https://arxiv.org/abs/2104.13851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13851.Hoare
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Section 5: Load Balancing (`3/2`-Approximation Sorted and `2`-Approximation Unsorted)

This module formalizes Section 5 (*Load Balancing*) of *Verified Approximation Algorithms*
(`arXiv:2104.13851`, `main.tex:721-884`), verifying Graham's greedy list-scheduling algorithm
for distributing `n` jobs of loads `t 1, …, t n` across `m > 0` identical machines: a
`3/2`-approximation when job loads are sorted in non-increasing order (`inv₂`), and a
`2`-approximation for arbitrary unsorted job loads (`inv₁`).

## Main definitions

* `Papers.arxiv_2104_13851.LoadBalancing.IsPartialLoadBalancing` : partial schedule `lb T A j`.
* `Papers.arxiv_2104_13851.LoadBalancing.makespan` : maximum machine load `Max (T '' {1..m})`.
* `Papers.arxiv_2104_13851.LoadBalancing.minArg` : linear-scan machine of minimum load.
* `Papers.arxiv_2104_13851.LoadBalancing.IsSortedDesc` : non-increasing job loads `sorted j`.
* `Papers.arxiv_2104_13851.LoadBalancing.InvSorted`, `InvUnsorted` : loop invariants `inv₂`
  and `inv₁`.
* `Papers.arxiv_2104_13851.LoadBalancing.lbProg` : greedy load-balancing `WHILE` program.

## Main results

* `Papers.arxiv_2104_13851.LoadBalancing.add_job` (`lem:add_job`, `main.tex:781-784`).
* `Papers.arxiv_2104_13851.LoadBalancing.job_dist_lower_bound_makespan`
  (`lem:job_dist_lower_bound_makespan`, `main.tex:789-791`).
* `Papers.arxiv_2104_13851.LoadBalancing.max_job_lower_bound_makespan`
  (`lem:max_job_lower_bound_makespan`, `main.tex:797-799`).
* `Papers.arxiv_2104_13851.LoadBalancing.sorted_job_lower_bound_makespan`
  (`lem:sorted_job_lower_bound_makespan`, `main.tex:804-806`).
* `Papers.arxiv_2104_13851.LoadBalancing.minArg_eq_zero_of_eq_zero`, `minArg_le_of_eq_zero`
  (`lem:min_zero`, `main.tex:809-818`).
* `Papers.arxiv_2104_13851.LoadBalancing.remove_small_job`
  (`lem:remove_small_job`, `main.tex:835-841`).
* `Papers.arxiv_2104_13851.LoadBalancing.smaller_optimum`
  (`lem:smaller_optimum`, `main.tex:843-846`).
* `Papers.arxiv_2104_13851.LoadBalancing.lb_sorted_hoare`, `lb_unsorted_hoare`,
  `lb_terminates`, `lb_sorted_total`, `lb_unsorted_total` : full verification of both sorted
  (`main.tex:757-767`) and unsorted (`main.tex:876-883`) load balancing.
-/

public section

namespace Papers.arxiv_2104_13851.LoadBalancing

open Papers.arxiv_2104_13851.Hoare

/-- Partial load-balancing solution for the first `j` jobs across machines `1..m`
(`lb T A j` in `main.tex:730-733`). -/
def IsPartialLoadBalancing (m : ℕ) (t : ℕ → ℕ) (T : ℕ → ℕ) (A : ℕ → Set ℕ) (j : ℕ) : Prop :=
  (∀ x ∈ Set.Icc 1 m, ∀ y ∈ Set.Icc 1 m, x ≠ y → A x ∩ A y = ∅) ∧
  (⋃ x ∈ Set.Icc 1 m, A x) = Set.Icc 1 j ∧
  (∀ x ∈ Set.Icc 1 m, (∑ᶠ y ∈ A x, t y) = T x)

/-- Makespan of a machine-load vector `T` over machines `1..m` (`makespan T` in
`main.tex:737-738`). -/
noncomputable def makespan (m : ℕ) (T : ℕ → ℕ) : ℕ :=
  sSup (T '' Set.Icc 1 m)

/-- Linear scan returning a machine in `{1..m}` with minimum load `T` (`min_arg` in
`main.tex:743-746`). -/
def minArg (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | x + 1 =>
      let k := minArg T x
      if T (x + 1) < T k then x + 1 else k

/-- Predicate stating that job loads `t 1, …, t j` are sorted in non-increasing order
(`sorted j` in `main.tex:752-753`). -/
def IsSortedDesc (t : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ x ∈ Set.Icc 1 j, ∀ y ∈ Set.Icc 1 x, t x ≤ t y

private lemma subset_Icc_of_lb {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j x : ℕ}
    (hlb : IsPartialLoadBalancing m t T A j) (hx : x ∈ Set.Icc 1 m) :
    A x ⊆ Set.Icc 1 j := by
  intro y hy
  rw [← hlb.2.1]
  exact Set.mem_biUnion hx hy

private lemma finite_assign_of_lb {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j x : ℕ}
    (hlb : IsPartialLoadBalancing m t T A j) (hx : x ∈ Set.Icc 1 m) :
    (A x).Finite :=
  (Set.finite_Icc 1 j).subset (subset_Icc_of_lb hlb hx)

private lemma load_le_makespan {m : ℕ} {T : ℕ → ℕ} {x : ℕ} (hx : x ∈ Set.Icc 1 m) :
    T x ≤ makespan m T :=
  le_csSup ((Set.finite_Icc 1 m).image T).bddAbove ⟨x, hx, rfl⟩

private lemma makespan_le_iff {m : ℕ} {T : ℕ → ℕ} {b : ℕ} (hm : 0 < m) :
    makespan m T ≤ b ↔ ∀ x ∈ Set.Icc 1 m, T x ≤ b := by
  constructor
  · intro h x hx
    exact (load_le_makespan hx).trans h
  · intro h
    have hne : (T '' Set.Icc 1 m).Nonempty := ⟨T 1, 1, ⟨le_rfl, hm⟩, rfl⟩
    exact csSup_le hne fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx

private lemma exists_machine_eq_makespan {m : ℕ} (T : ℕ → ℕ) (hm : 0 < m) :
    ∃ x ∈ Set.Icc 1 m, T x = makespan m T := by
  have hfin : (T '' Set.Icc 1 m).Finite := (Set.finite_Icc 1 m).image T
  have hne : (T '' Set.Icc 1 m).Nonempty := ⟨T 1, 1, ⟨le_rfl, hm⟩, rfl⟩
  have hmem : sSup (T '' Set.Icc 1 m) ∈ T '' Set.Icc 1 m := Nat.sSup_mem hne hfin.bddAbove
  obtain ⟨x, hx, hTx⟩ := hmem
  exact ⟨x, hx, hTx⟩

private lemma minArg_mem_Icc (T : ℕ → ℕ) : ∀ {m : ℕ}, 0 < m → minArg T m ∈ Set.Icc 1 m
  | 0, hm => (Nat.lt_irrefl 0 hm).elim
  | 1, _ => by simp [minArg]
  | m + 2, _ => by
      have ih := minArg_mem_Icc T (Nat.succ_pos m)
      rw [minArg]
      split
      · exact ⟨Nat.succ_pos _, le_rfl⟩
      · exact ⟨ih.1, ih.2.trans (Nat.le_succ _)⟩

private lemma minArg_le (T : ℕ → ℕ) :
    ∀ {m k : ℕ}, k ∈ Set.Icc 1 m → T (minArg T m) ≤ T k
  | 0, k, hk => by simp at hk
  | 1, k, hk => by
      have hk1 : k = 1 := by simp only [Set.mem_Icc] at hk; omega
      simp [minArg, hk1]
  | m + 2, k, hk => by
      rw [minArg]
      split
      · rename_i hlt
        rcases eq_or_lt_of_le hk.2 with rfl | hlt'
        · exact le_rfl
        · have hk' : k ∈ Set.Icc 1 (m + 1) := ⟨hk.1, Nat.lt_succ_iff.mp hlt'⟩
          exact (le_of_lt hlt).trans (minArg_le T hk')
      · rename_i hnotlt
        rcases eq_or_lt_of_le hk.2 with rfl | hlt'
        · exact Nat.le_of_not_lt hnotlt
        · exact minArg_le T ⟨hk.1, Nat.lt_succ_iff.mp hlt'⟩

/-- Assigning job `j + 1` to any valid machine `x ∈ {1..m}` extends a partial load-balancing
solution for `j` jobs to one for `j + 1` jobs (`lem:add_job`, `main.tex:781-784`). -/
theorem add_job {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j x : ℕ}
    (hlb : IsPartialLoadBalancing m t T A j) (hx : x ∈ Set.Icc 1 m) :
    IsPartialLoadBalancing m t
      (Function.update T x (T x + t (j + 1)))
      (Function.update A x (A x ∪ {j + 1})) (j + 1) := by
  classical
  obtain ⟨hdisj, hunion, hsum⟩ := hlb
  have hnotmem : ∀ z ∈ Set.Icc 1 m, j + 1 ∉ A z := by
    intro z hz hmem
    have hsub : j + 1 ∈ Set.Icc 1 j := hunion ▸ Set.mem_biUnion hz hmem
    simp only [Set.mem_Icc] at hsub
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := hab.symm
      rw [Function.update_self, Function.update_of_ne hbx]
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (hy | rfl) hyb
      · have : y ∈ A a ∩ A b := ⟨hy, hyb⟩
        rw [hdisj a ha b hb hab] at this
        exact this
      · exact hnotmem b hb hyb
    · by_cases hbx : b = x
      · subst hbx
        rw [Function.update_self, Function.update_of_ne hax]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hya (hyb | rfl)
        · have : y ∈ A a ∩ A b := ⟨hya, hyb⟩
          rw [hdisj a ha b hb hab] at this
          exact this
        · exact hnotmem a ha hya
      · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
        exact hdisj a ha b hb hab
  · ext y
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨z, hz, hyz⟩
      by_cases hzx : z = x
      · subst hzx
        rw [Function.update_self] at hyz
        rcases hyz with hyA | rfl
        · have hsub : y ∈ Set.Icc 1 j := hunion ▸ Set.mem_biUnion hz hyA
          exact ⟨hsub.1, hsub.2.trans (Nat.le_succ j)⟩
        · exact ⟨Nat.succ_pos j, le_rfl⟩
      · rw [Function.update_of_ne hzx] at hyz
        have hsub : y ∈ Set.Icc 1 j := hunion ▸ Set.mem_biUnion hz hyz
        exact ⟨hsub.1, hsub.2.trans (Nat.le_succ j)⟩
    · rintro ⟨hy1, hy2⟩
      rcases eq_or_lt_of_le hy2 with rfl | hlt
      · exact ⟨x, hx, by rw [Function.update_self]; exact Or.inr rfl⟩
      · have hyI : y ∈ Set.Icc 1 j := ⟨hy1, Nat.lt_succ_iff.mp hlt⟩
        rw [← hunion] at hyI
        obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hyI
        by_cases hzx : z = x
        · subst hzx
          exact ⟨z, hz, by rw [Function.update_self]; exact Or.inl hyz⟩
        · exact ⟨z, hz, by rw [Function.update_of_ne hzx]; exact hyz⟩
  · intro z hz
    by_cases hzx : z = x
    · subst hzx
      rw [Function.update_self, Function.update_self]
      have hfin : (A z).Finite := finite_assign_of_lb ⟨hdisj, hunion, hsum⟩ hz
      have hnot : j + 1 ∉ A z := hnotmem z hz
      rw [Set.union_singleton, finsum_mem_insert t hnot hfin, hsum z hz, add_comm]
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
      exact hsum z hz

private lemma sum_loads_eq_sum_jobs {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j : ℕ}
    (hlb : IsPartialLoadBalancing m t T A j) :
    ∑ x ∈ Finset.Icc 1 m, T x = ∑ y ∈ Finset.Icc 1 j, t y := by
  classical
  have hdisj : (Set.Icc 1 m).PairwiseDisjoint A := fun x hx y hy hxy ↦
    Set.disjoint_iff_inter_eq_empty.mpr (hlb.1 x hx y hy hxy)
  have hfin : ∀ x ∈ Set.Icc 1 m, (A x).Finite := fun x hx ↦ finite_assign_of_lb hlb hx
  calc ∑ x ∈ Finset.Icc 1 m, T x
      = ∑ᶠ x ∈ Set.Icc 1 m, T x := by
          rw [← Finset.coe_Icc, finsum_mem_coe_finset]
    _ = ∑ᶠ x ∈ Set.Icc 1 m, ∑ᶠ y ∈ A x, t y := by
          refine finsum_mem_congr rfl fun x hx ↦ (hlb.2.2 x hx).symm
    _ = ∑ᶠ y ∈ (⋃ x ∈ Set.Icc 1 m, A x), t y := by
          symm
          exact finsum_mem_biUnion hdisj (Set.finite_Icc 1 m) hfin
    _ = ∑ᶠ y ∈ Set.Icc 1 j, t y := by rw [hlb.2.1]
    _ = ∑ y ∈ Finset.Icc 1 j, t y := by
          rw [← Finset.coe_Icc, finsum_mem_coe_finset]

/-- Average-load lower bound on makespan (`lem:job_dist_lower_bound_makespan`,
`main.tex:789-791`). -/
theorem job_dist_lower_bound_makespan {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j : ℕ}
    (hm : 0 < m) (hlb : IsPartialLoadBalancing m t T A j) :
    ((∑ x ∈ Finset.Icc 1 j, t x : ℕ) : ℝ) / (m : ℝ) ≤ (makespan m T : ℝ) := by
  have hnat : ∑ x ∈ Finset.Icc 1 j, t x ≤ m * makespan m T := by
    calc ∑ x ∈ Finset.Icc 1 j, t x
        = ∑ x ∈ Finset.Icc 1 m, T x := (sum_loads_eq_sum_jobs hlb).symm
      _ ≤ ∑ _x ∈ Finset.Icc 1 m, makespan m T :=
          Finset.sum_le_sum fun x hx ↦ load_le_makespan (by simpa using hx)
      _ = m * makespan m T := by simp [Finset.sum_const, Nat.card_Icc]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm_pos]
  have hreal : ((∑ x ∈ Finset.Icc 1 j, t x : ℕ) : ℝ) ≤ ((m * makespan m T : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  simpa [Nat.cast_mul, mul_comm] using hreal

/-- Maximum single-job lower bound on makespan (`lem:max_job_lower_bound_makespan`,
`main.tex:797-799`). -/
theorem max_job_lower_bound_makespan {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j : ℕ}
    (hlb : IsPartialLoadBalancing m t T A j) :
    sSup (t '' Set.Icc 1 j) ≤ makespan m T := by
  classical
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hne : (t '' Set.Icc 1 j).Nonempty := ⟨t 1, 1, ⟨le_rfl, Nat.pos_of_ne_zero hj⟩, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← hlb.2.1] at hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hfin : (A x).Finite := finite_assign_of_lb hlb hx
    have hty_le_Tx : t y ≤ T x := by
      rw [← hlb.2.2 x hx, finsum_mem_eq_finite_toFinset_sum t hfin]
      exact Finset.single_le_sum (f := t) (fun _ _ ↦ Nat.zero_le _) (hfin.mem_toFinset.mpr hyx)
    exact hty_le_Tx.trans (load_le_makespan hx)

/-- Pigeonhole lower bound for sorted jobs when `m < j` (`lem:sorted_job_lower_bound_makespan`,
`main.tex:804-806`). -/
theorem sorted_job_lower_bound_makespan {m : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} {j : ℕ}
    (hlb : IsPartialLoadBalancing m t T A j) (hmj : m < j) (hsort : IsSortedDesc t j) :
    2 * t j ≤ makespan m T := by
  classical
  have hsum_card : ∑ x ∈ Finset.Icc 1 m, (A x).ncard = j := by
    have hdisj : (Set.Icc 1 m).PairwiseDisjoint A := fun x hx y hy hxy ↦
      Set.disjoint_iff_inter_eq_empty.mpr (hlb.1 x hx y hy hxy)
    have hfin : ∀ x ∈ Set.Icc 1 m, (A x).Finite := fun x hx ↦ finite_assign_of_lb hlb hx
    have h1 := sum_loads_eq_sum_jobs (m := m) (t := fun _ ↦ 1) (T := fun x ↦ (A x).ncard)
      (A := A) (j := j)
      ⟨hlb.1, hlb.2.1, fun x hx ↦ by
        rw [finsum_mem_eq_finite_toFinset_sum _ (hfin x hx), Finset.sum_const, smul_eq_mul,
          mul_one]
        exact (Set.ncard_eq_toFinset_card _ (hfin x hx)).symm⟩
    simpa [Finset.sum_const, Nat.card_Icc] using h1
  have hex : ∃ x ∈ Finset.Icc 1 m, 2 ≤ (A x).ncard := by
    by_contra hall
    push Not at hall
    have hle : ∑ x ∈ Finset.Icc 1 m, (A x).ncard ≤ ∑ _x ∈ Finset.Icc 1 m, 1 :=
      Finset.sum_le_sum fun x hx ↦ Nat.lt_succ_iff.mp (hall x hx)
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel] at hle
    omega
  obtain ⟨x, hxF, hx2⟩ := hex
  have hx : x ∈ Set.Icc 1 m := by simpa using hxF
  have hfin : (A x).Finite := finite_assign_of_lb hlb hx
  have hcard : 1 < hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have haA : a ∈ A x := hfin.mem_toFinset.mp ha
  have hbA : b ∈ A x := hfin.mem_toFinset.mp hb
  have haI : a ∈ Set.Icc 1 j := subset_Icc_of_lb hlb hx haA
  have hbI : b ∈ Set.Icc 1 j := subset_Icc_of_lb hlb hx hbA
  have hjI : j ∈ Set.Icc 1 j := ⟨by omega, le_rfl⟩
  have hta : t j ≤ t a := hsort j hjI a haI
  have htb : t j ≤ t b := hsort j hjI b hbI
  have hpair_sub : ({a, b} : Finset ℕ) ⊆ hfin.toFinset := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyb
    · exact ha
    · exact (Finset.mem_singleton.mp hyb) ▸ hb
  have hsum_le : t a + t b ≤ T x := by
    rw [← hlb.2.2 x hx, finsum_mem_eq_finite_toFinset_sum t hfin]
    have hsub := Finset.sum_le_sum_of_subset (f := t) hpair_sub
    rwa [Finset.sum_pair hab] at hsub
  have hTx : T x ≤ makespan m T := load_le_makespan hx
  omega

/-- First part of `lem:min_zero` (`main.tex:815`): if some machine in `{1..m}` has load `0`,
then `minArg T m` has load `0`. -/
theorem minArg_eq_zero_of_eq_zero {m x : ℕ} {T : ℕ → ℕ}
    (hx : x ∈ Set.Icc 1 m) (hTx : T x = 0) : T (minArg T m) = 0 :=
  Nat.eq_zero_of_le_zero (hTx ▸ minArg_le T hx)

/-- Second part of `lem:min_zero` (`main.tex:816`): if machine `x ∈ {1..m}` has load `0`, then
`minArg T m ≤ x`. -/
theorem minArg_le_of_eq_zero {T : ℕ → ℕ} :
    ∀ {m x : ℕ}, x ∈ Set.Icc 1 m → T x = 0 → minArg T m ≤ x
  | 0, x, hx, _ => by simp at hx
  | m + 1, x, hx, hTx => by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact (minArg_mem_Icc T (Nat.succ_pos m)).2
      · have hx' : x ∈ Set.Icc 1 m := ⟨hx.1, Nat.lt_succ_iff.mp hlt⟩
        have hzero : T (minArg T m) = 0 := minArg_eq_zero_of_eq_zero hx' hTx
        have hnotlt : ¬ T (m + 1) < T (minArg T m) := by omega
        simp only [minArg, hnotlt, ↓reduceIte]
        exact minArg_le_of_eq_zero hx' hTx

/-- Loop invariant for sorted load balancing (`inv₂` in `main.tex:824-828`). -/
def InvSorted (m n : ℕ) (t T : ℕ → ℕ) (A : ℕ → Set ℕ) (j : ℕ) : Prop :=
  IsPartialLoadBalancing m t T A j ∧ j ≤ n ∧
  (∀ T' A', IsPartialLoadBalancing m t T' A' j →
    (makespan m T : ℝ) ≤ (3 / 2 : ℝ) * (makespan m T' : ℝ)) ∧
  (∀ x, j < x → T x = 0) ∧
  (j ≤ m → makespan m T = sSup (t '' Set.Icc 1 j))

/-- Loop invariant for unsorted load balancing (`inv₁` in `main.tex:878-879`). -/
def InvUnsorted (m n : ℕ) (t T : ℕ → ℕ) (A : ℕ → Set ℕ) (j : ℕ) : Prop :=
  IsPartialLoadBalancing m t T A j ∧ j ≤ n ∧
  (∀ T' A', IsPartialLoadBalancing m t T' A' j → makespan m T ≤ 2 * makespan m T')

/-- If adding `y` to machine `x` does not set the new makespan to `T x + y`, then the makespan
is unchanged (`lem:remove_small_job`, `main.tex:835-841`). -/
theorem remove_small_job {m x y : ℕ} {T : ℕ → ℕ} (hm : 0 < m)
    (hne : makespan m (Function.update T x (T x + y)) ≠ T x + y) :
    makespan m (Function.update T x (T x + y)) = makespan m T := by
  set T' := Function.update T x (T x + y)
  apply le_antisymm
  · obtain ⟨z, hz, hTz⟩ := exists_machine_eq_makespan T' hm
    have hzx : z ≠ x := by
      intro h
      subst h
      simp only [T', Function.update_self] at hTz
      exact hne hTz.symm
    rw [← hTz]
    simp only [T', Function.update_of_ne hzx]
    exact load_le_makespan hz
  · rw [makespan_le_iff hm]
    intro z hz
    by_cases hzx : z = x
    · subst hzx
      have hle : T z ≤ T' z := by simp only [T', Function.update_self]; omega
      exact hle.trans (load_le_makespan hz)
    · have heq : T z = T' z := by simp only [T', Function.update_of_ne hzx]
      exact heq ▸ load_le_makespan hz

/-- Removing job `j + 1` from a valid `(j + 1)`-job schedule yields a valid `j`-job schedule
with no larger makespan (`lem:smaller_optimum`, `main.tex:843-846`). -/
theorem smaller_optimum {m j : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ} (hm : 0 < m)
    (hlb : IsPartialLoadBalancing m t T A (j + 1)) :
    ∃ T' A', IsPartialLoadBalancing m t T' A' j ∧ makespan m T' ≤ makespan m T := by
  classical
  have hj1_mem : j + 1 ∈ ⋃ x ∈ Set.Icc 1 m, A x := by
    rw [hlb.2.1]
    exact ⟨Nat.succ_pos j, le_rfl⟩
  obtain ⟨x, hx, hj1x⟩ := Set.mem_iUnion₂.mp hj1_mem
  let A' := Function.update A x (A x \ {j + 1})
  let T' := Function.update T x (T x - t (j + 1))
  have hj1_not_other : ∀ z ∈ Set.Icc 1 m, z ≠ x → j + 1 ∉ A z := by
    intro z hz hzx hmem
    have : j + 1 ∈ A z ∩ A x := ⟨hmem, hj1x⟩
    rw [hlb.1 z hz x hx hzx] at this
    exact this
  refine ⟨T', A', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hya hyb
    have hya' : y ∈ A a := by
      by_cases hax : a = x
      · subst hax; simp only [A', Function.update_self] at hya; exact hya.1
      · simp only [A', Function.update_of_ne hax] at hya; exact hya
    have hyb' : y ∈ A b := by
      by_cases hbx : b = x
      · subst hbx; simp only [A', Function.update_self] at hyb; exact hyb.1
      · simp only [A', Function.update_of_ne hbx] at hyb; exact hyb
    have : y ∈ A a ∩ A b := ⟨hya', hyb'⟩
    rw [hlb.1 a ha b hb hab] at this
    exact this
  · ext y
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨z, hz, hyz⟩
      by_cases hzx : z = x
      · subst hzx
        simp only [A', Function.update_self] at hyz
        have hyI : y ∈ Set.Icc 1 (j + 1) := subset_Icc_of_lb hlb hz hyz.1
        have hyne : y ≠ j + 1 := Set.mem_singleton_iff.not.mp hyz.2
        exact ⟨hyI.1, by have := hyI.2; omega⟩
      · simp only [A', Function.update_of_ne hzx] at hyz
        have hyI : y ∈ Set.Icc 1 (j + 1) := subset_Icc_of_lb hlb hz hyz
        have hyne : y ≠ j + 1 := fun h ↦ hj1_not_other z hz hzx (h ▸ hyz)
        exact ⟨hyI.1, by have := hyI.2; omega⟩
    · rintro ⟨hy1, hy2⟩
      have hyI : y ∈ Set.Icc 1 (j + 1) := ⟨hy1, hy2.trans (Nat.le_succ j)⟩
      rw [← hlb.2.1] at hyI
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hyI
      by_cases hzx : z = x
      · subst hzx
        exact ⟨z, hz, by
          simp only [A', Function.update_self]
          exact ⟨hyz, fun h ↦ by simp only [Set.mem_singleton_iff] at h; omega⟩⟩
      · exact ⟨z, hz, by simp only [A', Function.update_of_ne hzx]; exact hyz⟩
  · intro z hz
    by_cases hzx : z = x
    · subst hzx
      simp only [A', T', Function.update_self]
      have hfin : (A z).Finite := finite_assign_of_lb hlb hz
      have hins : insert (j + 1) (A z \ {j + 1}) = A z :=
        Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hj1x)
      have hsum_ins : (∑ᶠ y ∈ A z, t y) = t (j + 1) + ∑ᶠ y ∈ A z \ {j + 1}, t y := by
        conv_lhs => rw [← hins]
        exact finsum_mem_insert t (by simp) hfin.sdiff
      rw [hlb.2.2 z hz] at hsum_ins
      omega
    · simp only [A', T', Function.update_of_ne hzx]
      exact hlb.2.2 z hz
  · rw [makespan_le_iff hm]
    intro z hz
    by_cases hzx : z = x
    · subst hzx
      simp only [T', Function.update_self]
      exact (Nat.sub_le _ _).trans (load_le_makespan hz)
    · simp only [T', Function.update_of_ne hzx]
      exact load_le_makespan hz

/-- Preservation of `InvSorted` (`inv₂`) across one greedy iteration when jobs are sorted in
non-increasing order (`main.tex:848-874`). -/
theorem invSorted_step {m n j : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ}
    (hm : 0 < m) (hsort : IsSortedDesc t n) (hinv : InvSorted m n t T A j) (hjn : j < n) :
    let i := minArg T m
    InvSorted m n t
      (Function.update T i (T i + t (j + 1)))
      (Function.update A i (A i ∪ {j + 1})) (j + 1) := by
  intro i
  obtain ⟨hlb, _, happrox, hzero, hsmall⟩ := hinv
  have hi_mem : i ∈ Set.Icc 1 m := minArg_mem_Icc T hm
  set Tg := Function.update T i (T i + t (j + 1))
  set Ag := Function.update A i (A i ∪ {j + 1})
  have hlb_g : IsPartialLoadBalancing m t Tg Ag (j + 1) := add_job hlb hi_mem
  by_cases hjm : j + 1 ≤ m
  · have hj1_range : j + 1 ∈ Set.Icc 1 m := ⟨Nat.succ_pos j, hjm⟩
    have hTj1 : T (j + 1) = 0 := hzero (j + 1) (Nat.lt_succ_self j)
    have hTi : T i = 0 := minArg_eq_zero_of_eq_zero hj1_range hTj1
    have hi_le : i ≤ j + 1 := minArg_le_of_eq_zero hj1_range hTj1
    have hTgi : Tg i = t (j + 1) := by simp [Tg, hTi]
    have hmk_g : makespan m Tg = sSup (t '' Set.Icc 1 (j + 1)) := by
      have hmax_le : sSup (t '' Set.Icc 1 (j + 1)) ≤ makespan m Tg :=
        max_job_lower_bound_makespan hlb_g
      apply le_antisymm _ hmax_le
      rw [makespan_le_iff hm]
      intro z hz
      by_cases hzi : z = i
      · subst hzi
        rw [hTgi]
        exact le_csSup ((Set.finite_Icc 1 (j + 1)).image t).bddAbove
          ⟨j + 1, ⟨Nat.succ_pos j, le_rfl⟩, rfl⟩
      · simp only [Tg, Function.update_of_ne hzi]
        have hTz_le : T z ≤ makespan m T := load_le_makespan hz
        rw [hsmall (Nat.le_of_succ_le hjm)] at hTz_le
        refine hTz_le.trans ?_
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · exact csSup_le_csSup ((Set.finite_Icc 1 (j + 1)).image t).bddAbove
            ⟨t 1, 1, ⟨le_rfl, Nat.pos_of_ne_zero hj0⟩, rfl⟩
            (Set.image_mono (Set.Icc_subset_Icc_right (Nat.le_succ j)))
    refine ⟨hlb_g, hjn, ?_, ?_, fun _ ↦ hmk_g⟩
    · intro T' A' hlb'
      have hopt : sSup (t '' Set.Icc 1 (j + 1)) ≤ makespan m T' :=
        max_job_lower_bound_makespan hlb'
      have hle : (makespan m Tg : ℝ) ≤ (makespan m T' : ℝ) := by
        rw [hmk_g]
        exact Nat.cast_le.mpr hopt
      have hnn : (0 : ℝ) ≤ (makespan m T' : ℝ) := Nat.cast_nonneg _
      linarith
    · intro x hx
      have hxi : x ≠ i := by omega
      simp only [Tg, Function.update_of_ne hxi]
      exact hzero x (by omega)
  · have hmj1 : m < j + 1 := Nat.lt_of_not_ge hjm
    refine ⟨hlb_g, hjn, ?_, ?_, fun h ↦ (hjm h).elim⟩
    · intro T₁ A₁ hlb₁
      obtain ⟨T₀, A₀, hlb₀, hmk01⟩ := smaller_optimum hm hlb₁
      have hmk_prev : (makespan m T : ℝ) ≤ (3 / 2 : ℝ) * (makespan m T₁ : ℝ) := by
        have h1 := happrox T₀ A₀ hlb₀
        have h2 : (makespan m T₀ : ℝ) ≤ (makespan m T₁ : ℝ) := Nat.cast_le.mpr hmk01
        linarith
      by_cases hcontrib : makespan m Tg = T i + t (j + 1)
      · have hmin_avg : m * T i ≤ ∑ x ∈ Finset.Icc 1 m, T x := by
          calc m * T i
              = ∑ _x ∈ Finset.Icc 1 m, T i := by simp [Finset.sum_const, Nat.card_Icc]
            _ ≤ ∑ x ∈ Finset.Icc 1 m, T x :=
                Finset.sum_le_sum fun x hx ↦ minArg_le T (by simpa using hx)
        have hTi_le : (T i : ℝ) ≤ (makespan m T₁ : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hsum_eq := sum_loads_eq_sum_jobs hlb
          have h1 : (T i : ℝ) ≤ ((∑ x ∈ Finset.Icc 1 j, t x : ℕ) : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hm_pos]
            have hnat : T i * m ≤ ∑ x ∈ Finset.Icc 1 j, t x := by
              rw [mul_comm, ← hsum_eq]
              exact hmin_avg
            exact_mod_cast hnat
          have h2 : ((∑ x ∈ Finset.Icc 1 j, t x : ℕ) : ℝ) / (m : ℝ) ≤ (makespan m T₀ : ℝ) :=
            job_dist_lower_bound_makespan hm hlb₀
          have h3 : (makespan m T₀ : ℝ) ≤ (makespan m T₁ : ℝ) := Nat.cast_le.mpr hmk01
          linarith
        have hsort_j1 : IsSortedDesc t (j + 1) := fun x hx y hy ↦
          hsort x ⟨hx.1, hx.2.trans hjn⟩ y hy
        have htj1_le : (2 : ℝ) * (t (j + 1) : ℝ) ≤ (makespan m T₁ : ℝ) := by
          exact_mod_cast sorted_job_lower_bound_makespan hlb₁ hmj1 hsort_j1
        have hcast : (makespan m Tg : ℝ) = (T i : ℝ) + (t (j + 1) : ℝ) := by
          exact_mod_cast hcontrib
        linarith
      · rw [remove_small_job hm hcontrib]
        exact hmk_prev
    · intro x hx
      have hxi : x ≠ i := by have := hi_mem.2; omega
      simp only [Tg, Function.update_of_ne hxi]
      exact hzero x (by omega)

/-- Preservation of `InvUnsorted` (`inv₁`) across one greedy iteration (`main.tex:876-883`). -/
theorem invUnsorted_step {m n j : ℕ} {t T : ℕ → ℕ} {A : ℕ → Set ℕ}
    (hm : 0 < m) (hinv : InvUnsorted m n t T A j) (hjn : j < n) :
    let i := minArg T m
    InvUnsorted m n t
      (Function.update T i (T i + t (j + 1)))
      (Function.update A i (A i ∪ {j + 1})) (j + 1) := by
  intro i
  obtain ⟨hlb, _, happrox⟩ := hinv
  have hi_mem : i ∈ Set.Icc 1 m := minArg_mem_Icc T hm
  set Tg := Function.update T i (T i + t (j + 1))
  set Ag := Function.update A i (A i ∪ {j + 1})
  refine ⟨add_job hlb hi_mem, hjn, ?_⟩
  intro T₁ A₁ hlb₁
  obtain ⟨T₀, A₀, hlb₀, hmk01⟩ := smaller_optimum hm hlb₁
  have hmk_prev : makespan m T ≤ 2 * makespan m T₁ :=
    (happrox T₀ A₀ hlb₀).trans (Nat.mul_le_mul_left 2 hmk01)
  by_cases hcontrib : makespan m Tg = T i + t (j + 1)
  · have hmin_avg : m * T i ≤ ∑ x ∈ Finset.Icc 1 m, T x := by
      calc m * T i
          = ∑ _x ∈ Finset.Icc 1 m, T i := by simp [Finset.sum_const, Nat.card_Icc]
        _ ≤ ∑ x ∈ Finset.Icc 1 m, T x :=
            Finset.sum_le_sum fun x hx ↦ minArg_le T (by simpa using hx)
    have hTi_le : T i ≤ makespan m T₁ := by
      have hsum_eq := sum_loads_eq_sum_jobs hlb
      have h1 : m * T i ≤ m * makespan m T₀ := by
        calc m * T i
            ≤ ∑ x ∈ Finset.Icc 1 j, t x := hsum_eq ▸ hmin_avg
          _ = ∑ x ∈ Finset.Icc 1 m, T₀ x := (sum_loads_eq_sum_jobs hlb₀).symm
          _ ≤ ∑ _x ∈ Finset.Icc 1 m, makespan m T₀ :=
              Finset.sum_le_sum fun x hx ↦ load_le_makespan (by simpa using hx)
          _ = m * makespan m T₀ := by simp [Finset.sum_const, Nat.card_Icc]
      exact (Nat.le_of_mul_le_mul_left h1 hm).trans hmk01
    have htj1_le : t (j + 1) ≤ makespan m T₁ := by
      have h1 : t (j + 1) ≤ sSup (t '' Set.Icc 1 (j + 1)) :=
        le_csSup ((Set.finite_Icc 1 (j + 1)).image t).bddAbove
          ⟨j + 1, ⟨Nat.succ_pos j, le_rfl⟩, rfl⟩
      exact h1.trans (max_job_lower_bound_makespan hlb₁)
    omega
  · rw [remove_small_job hm hcontrib]
    exact hmk_prev

/-- Program state for the greedy load-balancing algorithm (`T`, `A`, `j`, `i`). -/
@[ext]
structure LBState where
  /-- Machine load vector `T`. -/
  T : ℕ → ℕ
  /-- Machine job-set assignment `A`. -/
  A : ℕ → Set ℕ
  /-- Number of jobs scheduled so far `j`. -/
  j : ℕ
  /-- Index of the least-loaded machine `i`. -/
  i : ℕ

/-- Greedy load-balancing `WHILE` program (`main.tex:760-764`). -/
def lbProg (m n : ℕ) (t : ℕ → ℕ) : Com LBState :=
  .seq (.basic fun st ↦ { st with T := fun _ ↦ 0, A := fun _ ↦ ∅, j := 0 })
    (.while (fun st ↦ st.j < n)
      (.seq (.basic fun st ↦ { st with i := minArg st.T m })
        (.seq (.basic fun st ↦ { st with j := st.j + 1 })
          (.seq (.basic fun st ↦ { st with A := Function.update st.A st.i (st.A st.i ∪ {st.j}) })
                (.basic fun st ↦
                  { st with T := Function.update st.T st.i (st.T st.i + t st.j) })))))

private lemma invSorted_init {m n : ℕ} {t : ℕ → ℕ} (hm : 0 < m) :
    InvSorted m n t (fun _ ↦ 0) (fun _ ↦ ∅) 0 := by
  have hmk0 : makespan m (fun _ ↦ 0) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [makespan_le_iff hm]
    intro _ _
    exact le_rfl
  refine ⟨⟨fun _ _ _ _ _ ↦ by simp, by simp, fun _ _ ↦ by simp⟩,
    Nat.zero_le n, ?_, fun _ _ ↦ rfl, fun _ ↦ by simp [hmk0]⟩
  intro T' _ _
  rw [hmk0]
  have hnn : (0 : ℝ) ≤ (makespan m T' : ℝ) := Nat.cast_nonneg _
  simp only [Nat.cast_zero]
  linarith

private lemma invUnsorted_init {m n : ℕ} {t : ℕ → ℕ} (hm : 0 < m) :
    InvUnsorted m n t (fun _ ↦ 0) (fun _ ↦ ∅) 0 := by
  have hmk0 : makespan m (fun _ ↦ 0) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [makespan_le_iff hm]
    intro _ _
    exact le_rfl
  exact ⟨⟨fun _ _ _ _ _ ↦ by simp, by simp, fun _ _ ↦ by simp⟩,
    Nat.zero_le n, fun _ _ _ ↦ by simp [hmk0]⟩

/-- Partial correctness and `3/2`-approximation guarantee of greedy load balancing for sorted
jobs (framed conditional Hoare triple at `main.tex:757-767`). -/
theorem lb_sorted_hoare {m n : ℕ} {t : ℕ → ℕ} (hm : 0 < m) (hsort : IsSortedDesc t n) :
    HoareTriple (fun _ ↦ True) (lbProg m n t)
      (fun st ↦ IsPartialLoadBalancing m t st.T st.A n ∧
        ∀ T' A', IsPartialLoadBalancing m t T' A' n →
          (makespan m st.T : ℝ) ≤ (3 / 2 : ℝ) * (makespan m T' : ℝ)) := by
  refine hoare_seq (M := fun st ↦ InvSorted m n t st.T st.A st.j) ?_ ?_
  · exact hoare_basic_of fun _ _ ↦ invSorted_init hm
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · refine hoare_seq
        (M := fun st ↦
          InvSorted m n t
            (Function.update st.T st.i (st.T st.i + t (st.j + 1)))
            (Function.update st.A st.i (st.A st.i ∪ {st.j + 1})) (st.j + 1)) ?_ ?_
      · exact hoare_basic_of fun st ⟨hinv, hlt⟩ ↦ invSorted_step hm hsort hinv hlt
      · exact hoare_seq
          (M := fun st ↦
            InvSorted m n t
              (Function.update st.T st.i (st.T st.i + t st.j))
              (Function.update st.A st.i (st.A st.i ∪ {st.j})) st.j)
          (hoare_basic_of fun _ h ↦ h)
          (hoare_seq
            (M := fun st ↦
              InvSorted m n t (Function.update st.T st.i (st.T st.i + t st.j)) st.A st.j)
            (hoare_basic_of fun _ h ↦ h)
            (hoare_basic_of fun _ h ↦ h))
    · intro st ⟨⟨hlb, hle, happrox, _, _⟩, hnotlt⟩
      have hjn : st.j = n := by omega
      rw [hjn] at hlb happrox
      exact ⟨hlb, happrox⟩

/-- Partial correctness and `2`-approximation guarantee of greedy load balancing for arbitrary
unsorted jobs (`main.tex:876-883`). -/
theorem lb_unsorted_hoare {m n : ℕ} {t : ℕ → ℕ} (hm : 0 < m) :
    HoareTriple (fun _ ↦ True) (lbProg m n t)
      (fun st ↦ IsPartialLoadBalancing m t st.T st.A n ∧
        ∀ T' A', IsPartialLoadBalancing m t T' A' n →
          makespan m st.T ≤ 2 * makespan m T') := by
  refine hoare_seq (M := fun st ↦ InvUnsorted m n t st.T st.A st.j) ?_ ?_
  · exact hoare_basic_of fun _ _ ↦ invUnsorted_init hm
  · refine hoare_conseq_right (hoare_while ?_) ?_
    · refine hoare_seq
        (M := fun st ↦
          InvUnsorted m n t
            (Function.update st.T st.i (st.T st.i + t (st.j + 1)))
            (Function.update st.A st.i (st.A st.i ∪ {st.j + 1})) (st.j + 1)) ?_ ?_
      · exact hoare_basic_of fun st ⟨hinv, hlt⟩ ↦ invUnsorted_step hm hinv hlt
      · exact hoare_seq
          (M := fun st ↦
            InvUnsorted m n t
              (Function.update st.T st.i (st.T st.i + t st.j))
              (Function.update st.A st.i (st.A st.i ∪ {st.j})) st.j)
          (hoare_basic_of fun _ h ↦ h)
          (hoare_seq
            (M := fun st ↦
              InvUnsorted m n t (Function.update st.T st.i (st.T st.i + t st.j)) st.A st.j)
            (hoare_basic_of fun _ h ↦ h)
            (hoare_basic_of fun _ h ↦ h))
    · intro st ⟨⟨hlb, hle, happrox⟩, hnotlt⟩
      have hjn : st.j = n := by omega
      rw [hjn] at hlb happrox
      exact ⟨hlb, happrox⟩

/-- Termination of the greedy load-balancing algorithm. -/
theorem lb_terminates (m n : ℕ) (t : ℕ → ℕ) :
    Terminates (fun _ ↦ True) (lbProg m n t) := by
  refine terminates_seq (M := fun st ↦ st.j ≤ n)
    (hoare_basic_of fun _ _ ↦ Nat.zero_le n) (terminates_basic _ _) ?_
  refine terminates_while_nat (fun st ↦ n - st.j) ?_
  intro st _ hlt
  let st1 : LBState := { st with i := minArg st.T m }
  let st2 : LBState := { st1 with j := st1.j + 1 }
  let st3 : LBState := { st2 with A := Function.update st2.A st2.i (st2.A st2.i ∪ {st2.j}) }
  let st4 : LBState := { st3 with T := Function.update st3.T st3.i (st3.T st3.i + t st3.j) }
  refine ⟨st4,
    .seq (.basic _ st) (.seq (.basic _ st1) (.seq (.basic _ st2) (.basic _ st3))),
    by dsimp only [st4, st3, st2, st1]; omega,
    by dsimp only [st4, st3, st2, st1]; omega⟩

/-- Total correctness of sorted greedy load balancing (`3/2`-approximation). -/
theorem lb_sorted_total {m n : ℕ} {t : ℕ → ℕ} (hm : 0 < m) (hsort : IsSortedDesc t n) :
    TotalTriple (fun _ ↦ True) (lbProg m n t)
      (fun st ↦ IsPartialLoadBalancing m t st.T st.A n ∧
        ∀ T' A', IsPartialLoadBalancing m t T' A' n →
          (makespan m st.T : ℝ) ≤ (3 / 2 : ℝ) * (makespan m T' : ℝ)) :=
  totalTriple_of_hoare_terminates (lb_sorted_hoare hm hsort) (lb_terminates m n t)

/-- Total correctness of unsorted greedy load balancing (`2`-approximation). -/
theorem lb_unsorted_total {m n : ℕ} {t : ℕ → ℕ} (hm : 0 < m) :
    TotalTriple (fun _ ↦ True) (lbProg m n t)
      (fun st ↦ IsPartialLoadBalancing m t st.T st.A n ∧
        ∀ T' A', IsPartialLoadBalancing m t T' A' n →
          makespan m st.T ≤ 2 * makespan m T') :=
  totalTriple_of_hoare_terminates (lb_unsorted_hoare hm) (lb_terminates m n t)

/-- Non-degenerate intended-domain witness for `lb_sorted_total` with `m = 2` machines and
`n = 4` sorted jobs of loads `4, 3, 2, 1`. -/
theorem lb_nonvacuous_witness :
    ∃ (t : ℕ → ℕ) (st : LBState),
      IsSortedDesc t 4 ∧
      BigStep (lbProg 2 4 t) ⟨fun _ ↦ 0, fun _ ↦ ∅, 0, 0⟩ st ∧
      IsPartialLoadBalancing 2 t st.T st.A 4 ∧
      ∀ T' A', IsPartialLoadBalancing 2 t T' A' 4 →
        (makespan 2 st.T : ℝ) ≤ (3 / 2 : ℝ) * (makespan 2 T' : ℝ) := by
  let t : ℕ → ℕ := fun k ↦ 5 - k
  have hsort : IsSortedDesc t 4 := by
    intro x hx y hy
    simp only [Set.mem_Icc] at hx hy
    dsimp only [t]
    omega
  obtain ⟨st, hstep, hlb, happrox⟩ :=
    (lb_sorted_total (m := 2) (n := 4) (by omega) hsort).run
      (s := ⟨fun _ ↦ 0, fun _ ↦ ∅, 0, 0⟩) trivial
  exact ⟨t, st, hsort, hstep, hlb, happrox⟩

end Papers.arxiv_2104_13851.LoadBalancing

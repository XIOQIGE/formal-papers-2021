module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.CriticalSets
public import Papers.arxiv_2112_01169.NetworkConstructions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum Leader Sets and Controllability Indices of the Deterministic Scale-Free Network

This module formalizes Section 4.2 of Li Dai's *Minimum leader selection for Structural
Controllability of Undirected Graphs with Leader-follower Framework* (`arXiv:2112.01169`),
completely classifying the minimal perfect critical sets (MPCS), minimum leader sets, and
controllability indices `N₁` and `N₂` of the deterministic scale-free network `D(g)` on
`3 ^ g` vertices (`dsfnGraph g`) for every generation `g ≥ 1`. All results are proved using
only the standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_01169.dsfnTwinPair`, `isMinimalPerfectCriticalSet_dsfnTwinPair`,
  `dsfnTwinPair_pairwiseDisjoint`, and `dsfn_mpcs_classification`: complete classification of
  all minimal perfect critical sets of `dsfnGraph g` (`g ≥ 1`) as the `3 ^ (g - 1)` pairwise
  disjoint twin pairs `{3 * k + 1, 3 * k + 2}` (`0 ≤ k < 3 ^ (g - 1)`).
- `Papers.arxiv_2112_01169.isLeaderControllable_dsfn_iff`,
  `card_ge_of_isLeaderControllable_dsfn`, `isMinimumLeaderSet_dsfn_iff`,
  `exists_isMinimumLeaderSet_dsfn`, and `dsfn_indexN1_eq`: exact characterization of
  controllable and minimum leader sets (`n_l = 3 ^ (g - 1)`) and constant leader fraction
  `N₁ = n_l / n = 1 / 3`.
- `Papers.arxiv_2112_01169.card_minimumLeaderSets_dsfn`, `dsfn_indexN2_le`,
  `dsfn_indexN2_bound_tendsto`, and `dsfn_indexN2_tendsto`: exact enumeration
  `n_s = 2 ^ (3 ^ (g - 1))` of minimum leader sets and exponential decay
  `N₂(D(g)) ≤ (2 / 3) ^ (3 ^ (g - 1)) → 0` as `g → ∞`.

## Source correspondence

- `main.tex` §4.2 (L867–1091, Fig. 7 `\label{DSFN}`,
  Eq. `\label{eqOfN2}`): 1-based vertex labels `3k - 2, 3k - 1, 3k` (`1 ≤ k ≤ 3^{g-1}`)
  correspond to 0-based indices `3 * k, 3 * k + 1, 3 * k + 2` (`0 ≤ k < 3 ^ (g - 1)`).
-/

public section

namespace Papers.arxiv_2112_01169

section MPCSClassification

/-- The twin pair `{3 * k + 1, 3 * k + 2}` (representing `{3k - 1, 3k}` in 1-based indexing)
in `dsfnGraph g` for `1 ≤ g` and `k < 3 ^ (g - 1)`. -/
def dsfnTwinPair (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) : Finset (Fin (3 ^ g)) :=
  {⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩,
   ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩}

/-- Definitional formula for `dsfnTwinPair`. -/
theorem dsfnTwinPair_def (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    dsfnTwinPair g hg k hk =
      {⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩,
       ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩} := by
  rw [dsfnTwinPair]

/-- Membership characterization for `dsfnTwinPair`. -/
@[simp]
theorem mem_dsfnTwinPair_iff (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1))
    (v : Fin (3 ^ g)) :
    v ∈ dsfnTwinPair g hg k hk ↔ v.1 = 3 * k + 1 ∨ v.1 = 3 * k + 2 := by
  rw [dsfnTwinPair_def, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]

/-- Every `dsfnTwinPair` has cardinality `2`. -/
@[simp]
theorem card_dsfnTwinPair (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    (dsfnTwinPair g hg k hk).card = 2 := by
  rw [dsfnTwinPair_def, Finset.card_pair]
  intro h
  have hv : 3 * k + 1 = 3 * k + 2 := congrArg Fin.val h
  omega

/-- Every twin pair `{3 * k + 1, 3 * k + 2}` (`k < 3 ^ (g - 1)`) is a minimal perfect critical
set of `dsfnGraph g` (`g ≥ 1`). -/
theorem isMinimalPerfectCriticalSet_dsfnTwinPair (g : ℕ) (hg : 1 ≤ g) (k : ℕ)
    (hk : k < 3 ^ (g - 1)) :
    IsMinimalPerfectCriticalSet (dsfnGraph g) (dsfnTwinPair g hg k hk) := by
  have hcard : (dsfnTwinPair g hg k hk).card = 2 := card_dsfnTwinPair g hg k hk
  refine ((isMinimalPerfectCriticalKSet_iff (dsfnGraph g) (dsfnTwinPair g hg k hk) 2).mp
    ((isMinimalPerfectCriticalKSet_two_iff (dsfnGraph_connected g) hcard).mpr ?_)).1
  intro v _
  let u₁ : Fin (3 ^ g) := ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩
  let u₂ : Fin (3 ^ g) := ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩
  have hadj_iff : (dsfnGraph g).Adj v u₁ ↔ (dsfnGraph g).Adj v u₂ := by
    rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (v := u₂)]
    exact dsfnGraph_twin_adj_iff g hg k hk v
  by_cases h1 : (dsfnGraph g).Adj v u₁
  · right
    have h2 : (dsfnGraph g).Adj v u₂ := hadj_iff.mp h1
    ext w
    rw [mem_neighborsIn_iff, mem_dsfnTwinPair_iff]
    constructor
    · intro hw; exact hw.2
    · intro hw
      refine ⟨?_, hw⟩
      rcases hw with hw1 | hw2
      · exact (Fin.ext hw1 : w = u₁).symm ▸ h1
      · exact (Fin.ext hw2 : w = u₂).symm ▸ h2
  · left
    ext w
    rw [mem_neighborsIn_iff]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hadj, hw⟩
    rw [mem_dsfnTwinPair_iff] at hw
    rcases hw with hw1 | hw2
    · exact h1 ((Fin.ext hw1 : w = u₁) ▸ hadj)
    · exact (hadj_iff.not.mp h1) ((Fin.ext hw2 : w = u₂) ▸ hadj)

/-- Distinct indices `k₁ ≠ k₂` produce disjoint `dsfnTwinPair`s. -/
theorem dsfnTwinPair_pairwiseDisjoint (g : ℕ) (hg : 1 ≤ g) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < 3 ^ (g - 1)) (hk₂ : k₂ < 3 ^ (g - 1)) (hne : k₁ ≠ k₂) :
    Disjoint (dsfnTwinPair g hg k₁ hk₁) (dsfnTwinPair g hg k₂ hk₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_dsfnTwinPair_iff] at hv₁ hv₂
  omega

private lemma dsfn_three_mul_notMem_of_not_twinPair_subset {g : ℕ} (hg : 1 ≤ g)
    {S : Finset (Fin (3 ^ g))} (hPCS : IsPerfectCriticalSet (dsfnGraph g) S)
    (hnot : ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)), ¬ dsfnTwinPair g hg k hk ⊆ S) :
    ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)),
      (⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hmem
    have hor :
        (⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S ∨
        (⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S := by
      by_contra hboth
      push Not at hboth
      apply hnot k hk
      intro v hv
      rw [mem_dsfnTwinPair_iff] at hv
      rcases hv with hv1 | hv2
      · have hveq :
            v = ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ :=
          Fin.ext hv1
        exact hveq ▸ hboth.1
      · have hveq :
            v = ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ :=
          Fin.ext hv2
        exact hveq ▸ hboth.2
    have hstep :
        ∀ {r : ℕ} (hr12 : r = 1 ∨ r = 2),
          (⟨3 * k + r, dsfn_three_mul_add_lt g hg k r hk (by omega)⟩ : Fin (3 ^ g)) ∉ S →
            False := by
      intro r hr12 hw
      let w : Fin (3 ^ g) := ⟨3 * k + r, dsfn_three_mul_add_lt g hg k r hk (by omega)⟩
      let u₀ : Fin (3 ^ g) := ⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩
      have hsub : neighborsIn (dsfnGraph g) S w ⊆ {u₀} := by
        intro u hu
        rw [mem_neighborsIn_iff] at hu
        rcases dsfnGraph_adj_mod_lt hg hu.1 with ⟨hw3, _, _⟩ | ⟨hu3, _, hlt⟩
        · exfalso
          change (3 * k + r) % 3 = 0 at hw3
          omega
        · have hpow : 3 * 3 ^ (g - 1) = 3 ^ g := by rw [← pow_succ', Nat.sub_add_cancel hg]
          have hj_lt_pow : u.1 / 3 < 3 ^ (g - 1) := by omega
          have hle : u.1 / 3 ≤ k := by
            change u.1 < 3 * k + r at hlt
            omega
          rcases Nat.lt_or_eq_of_le hle with hj_lt | hj_eq
          · have hu_eq :
                u = ⟨3 * (u.1 / 3),
                  dsfn_three_mul_add_lt g hg (u.1 / 3) 0 hj_lt_pow (by omega)⟩ :=
              Fin.ext (by dsimp only; omega)
            exact absurd (hu_eq ▸ hu.2) (ih (u.1 / 3) hj_lt hj_lt_pow)
          · simp only [Finset.mem_singleton]
            exact Fin.ext (by change u.1 = 3 * k; omega)
      have hcard_le : (neighborsIn (dsfnGraph g) S w).card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      have hcard_ne : (neighborsIn (dsfnGraph g) S w).card ≠ 1 :=
        card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS hw
      have hemp : neighborsIn (dsfnGraph g) S w = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hadj : (dsfnGraph g).Adj w u₀ := by
        rcases hr12 with rfl | rfl
        · exact (dsfnGraph_adj_local_root_one g hg k hk).symm
        · exact (dsfnGraph_adj_local_root_two g hg k hk).symm
      have hu₀_in : u₀ ∈ neighborsIn (dsfnGraph g) S w :=
        (mem_neighborsIn_iff (dsfnGraph g) S w u₀).mpr ⟨hadj, hmem⟩
      rw [hemp] at hu₀_in
      exact Finset.notMem_empty u₀ hu₀_in
    rcases hor with h1 | h2
    · exact hstep (Or.inl rfl) h1
    · exact hstep (Or.inr rfl) h2

private lemma dsfn_twin_notMem_of_mod_ne_zero {g : ℕ} (hg : 1 ≤ g)
    {S : Finset (Fin (3 ^ g))} (hPCS : IsPerfectCriticalSet (dsfnGraph g) S)
    (hnot : ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)), ¬ dsfnTwinPair g hg k hk ⊆ S)
    (hroot : ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)),
      (⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S)
    {k : ℕ} (hk : k < 3 ^ (g - 1)) (hk3 : k % 3 ≠ 0) :
    (⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S ∧
    (⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S := by
  let u₀ : Fin (3 ^ g) := ⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩
  let u₁ : Fin (3 ^ g) := ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩
  let u₂ : Fin (3 ^ g) := ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩
  have hN : (dsfnGraph g).neighborFinset u₀ = {u₁, u₂} :=
    dsfnGraph_neighborFinset_local_root_of_mod_ne_zero g hg k hk hk3
  have hsub : neighborsIn (dsfnGraph g) S u₀ ⊆ dsfnTwinPair g hg k hk := by
    intro v hv
    rw [neighborsIn_def, Finset.mem_inter, hN] at hv
    exact hv.1
  have hlt : (neighborsIn (dsfnGraph g) S u₀).card < (dsfnTwinPair g hg k hk).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    apply hnot k hk
    intro v hv
    have hv' : v ∈ neighborsIn (dsfnGraph g) S u₀ := heq.symm ▸ hv
    exact (mem_neighborsIn_iff (dsfnGraph g) S u₀ v).mp hv' |>.2
  rw [card_dsfnTwinPair] at hlt
  have hne1 : (neighborsIn (dsfnGraph g) S u₀).card ≠ 1 :=
    card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS (hroot k hk)
  have hemp : neighborsIn (dsfnGraph g) S u₀ = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hmem1 : u₁ ∈ neighborsIn (dsfnGraph g) S u₀ :=
      (mem_neighborsIn_iff (dsfnGraph g) S u₀ u₁).mpr
        ⟨dsfnGraph_adj_local_root_one g hg k hk, h1⟩
    rw [hemp] at hmem1
    exact Finset.notMem_empty u₁ hmem1
  · have hmem2 : u₂ ∈ neighborsIn (dsfnGraph g) S u₀ :=
      (mem_neighborsIn_iff (dsfnGraph g) S u₀ u₂).mpr
        ⟨dsfnGraph_adj_local_root_two g hg k hk, h2⟩
    rw [hemp] at hmem2
    exact Finset.notMem_empty u₂ hmem2

private lemma dsfn_adj_three_mul_imp_mod_ne_zero :
    ∀ (g : ℕ) (hg : 1 ≤ g) {m k r : ℕ} (hm : m < 3 ^ (g - 1)) (hk : k < 3 ^ (g - 1))
      (hr : r = 1 ∨ r = 2), m ≠ k →
      (dsfnGraph g).Adj
        ⟨3 * m, dsfn_three_mul_add_lt g hg m 0 hm (by omega)⟩
        ⟨3 * k + r, dsfn_three_mul_add_lt g hg k r hk (by omega)⟩ →
      k % 3 ≠ 0 := by
  intro g
  induction g with
  | zero => intro hg; omega
  | succ g ih =>
    intro hg m k r hm hk hr hne hadj
    cases g with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero] at hm hk
      omega
    | succ g' =>
      have hg' : 1 ≤ g' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hp : 0 < 3 ^ g' := pow_pos (by norm_num) g'
      have hp1 : 0 < 3 ^ (g' + 1) := pow_pos (by norm_num) (g' + 1)
      have hpow : 3 ^ (g' + 1) = 3 * 3 ^ g' := by rw [pow_succ']
      let qm := m / 3 ^ g'
      let m' := m % 3 ^ g'
      let qk := k / 3 ^ g'
      let k' := k % 3 ^ g'
      have hm' : m' < 3 ^ g' := Nat.mod_lt m hp
      have hk' : k' < 3 ^ g' := Nat.mod_lt k hp
      have hum : 3 * m = qm * 3 ^ (g' + 1) + 3 * m' := by
        have hdm : m = qm * 3 ^ g' + m' := by
          simpa [qm, m', Nat.mul_comm] using (Nat.div_add_mod m (3 ^ g')).symm
        rw [hpow, hdm]; ring
      have huk : 3 * k + r = qk * 3 ^ (g' + 1) + (3 * k' + r) := by
        have hdk : k = qk * 3 ^ g' + k' := by
          simpa [qk, k', Nat.mul_comm] using (Nat.div_add_mod k (3 ^ g')).symm
        rw [hpow, hdk]; ring
      have hrem_m : 3 * m' < 3 ^ (g' + 1) := by rw [hpow]; omega
      have hrem_k : 3 * k' + r < 3 ^ (g' + 1) := by rw [hpow]; omega
      have hdiv_m : (3 * m) / 3 ^ (g' + 1) = qm := by
        rw [hum, add_comm, Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt hrem_m, zero_add]
      have hmod_m : (3 * m) % 3 ^ (g' + 1) = 3 * m' := by
        rw [hum, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_m]
      have hdiv_k : (3 * k + r) / 3 ^ (g' + 1) = qk := by
        rw [huk, add_comm, Nat.add_mul_div_right _ _ hp1, Nat.div_eq_of_lt hrem_k, zero_add]
      have hmod_k : (3 * k + r) % 3 ^ (g' + 1) = 3 * k' + r := by
        rw [huk, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_k]
      rw [dsfnGraph_succ_adj_iff] at hadj
      dsimp only at hadj
      simp only [hdiv_m, hmod_m, hdiv_k, hmod_k] at hadj
      rcases hadj with ⟨hq, hadj'⟩ | ⟨_, hqk, hper⟩ | ⟨hk0, _⟩
      · have hne' : m' ≠ k' := by
          intro heq
          apply hne
          have hdm : m = qm * 3 ^ g' + m' := by
            simpa [qm, m', Nat.mul_comm] using (Nat.div_add_mod m (3 ^ g')).symm
          have hdk : k = qk * 3 ^ g' + k' := by
            simpa [qk, k', Nat.mul_comm] using (Nat.div_add_mod k (3 ^ g')).symm
          rw [hdm, hdk, hq, heq]
        have hg'' : 1 ≤ g' := by
          by_contra hg0
          have hg0' : g' = 0 := by omega
          subst hg0'
          simp only [m', k', pow_zero, Nat.mod_one] at hne'
          exact hne' rfl
        have hk'3 : k' % 3 ≠ 0 := ih hg' hm' hk' hr hne' hadj'
        have h3dvd : 3 ∣ 3 ^ g' := dvd_pow_self 3 (Nat.ne_of_gt hg'')
        rwa [← Nat.mod_mod_of_dvd k h3dvd]
      · cases g' with
        | zero =>
          dsimp only [qk] at hqk
          simp only [pow_zero, Nat.div_one] at hqk
          simp only [Nat.add_sub_cancel] at hk
          omega
        | succ g'' =>
          have hdig := (isDsfnPeripheral_eq_true (g'' + 2) _).mp hper 1 (by omega)
          simp only [pow_one] at hdig
          have hdiv3 : (3 * k' + r) / 3 = k' := by rcases hr with rfl | rfl <;> omega
          rw [hdiv3] at hdig
          have h3dvd : 3 ∣ 3 ^ (g'' + 1) := dvd_pow_self 3 (Nat.succ_ne_zero _)
          rwa [← Nat.mod_mod_of_dvd k h3dvd]
      · omega

private lemma dsfn_twin_notMem_all {g : ℕ} (hg : 1 ≤ g)
    {S : Finset (Fin (3 ^ g))} (hPCS : IsPerfectCriticalSet (dsfnGraph g) S)
    (hnot : ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)), ¬ dsfnTwinPair g hg k hk ⊆ S)
    (hroot : ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)),
      (⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S)
    (hmodne : ∀ {k : ℕ} (hk : k < 3 ^ (g - 1)), k % 3 ≠ 0 →
      (⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S ∧
      (⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S)
    {k : ℕ} (hk : k < 3 ^ (g - 1)) :
    (⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S ∧
    (⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S := by
  let u₀ : Fin (3 ^ g) := ⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩
  let u₁ : Fin (3 ^ g) := ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩
  let u₂ : Fin (3 ^ g) := ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩
  have hsub : neighborsIn (dsfnGraph g) S u₀ ⊆ dsfnTwinPair g hg k hk := by
    intro v hv
    rw [mem_neighborsIn_iff] at hv
    rcases dsfnGraph_adj_mod_lt hg hv.1 with ⟨_, hv3, _⟩ | ⟨hv3, hu3, _⟩
    · have hpow : 3 * 3 ^ (g - 1) = 3 ^ g := by rw [← pow_succ', Nat.sub_add_cancel hg]
      have hj : v.1 / 3 < 3 ^ (g - 1) := by omega
      have hr : v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
      have hv_eq :
          v = ⟨3 * (v.1 / 3) + v.1 % 3,
            dsfn_three_mul_add_lt g hg (v.1 / 3) (v.1 % 3) hj (by omega)⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hjk : k = v.1 / 3
      · rw [mem_dsfnTwinPair_iff]
        omega
      · exfalso
        have hj3 : (v.1 / 3) % 3 ≠ 0 :=
          dsfn_adj_three_mul_imp_mod_ne_zero g hg hk hj hr hjk (hv_eq ▸ hv.1)
        have hnotv := hmodne hj hj3
        rcases hr with hr1 | hr2
        · have hv1 : v = ⟨3 * (v.1 / 3) + 1, dsfn_three_mul_add_lt g hg (v.1 / 3) 1 hj
              (by omega)⟩ := Fin.ext (by dsimp only; omega)
          exact hnotv.1 (hv1 ▸ hv.2)
        · have hv2 : v = ⟨3 * (v.1 / 3) + 2, dsfn_three_mul_add_lt g hg (v.1 / 3) 2 hj
              (by omega)⟩ := Fin.ext (by dsimp only; omega)
          exact hnotv.2 (hv2 ▸ hv.2)
    · exfalso
      change (3 * k) % 3 ≠ 0 at hu3
      omega
  have hlt : (neighborsIn (dsfnGraph g) S u₀).card < (dsfnTwinPair g hg k hk).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    apply hnot k hk
    intro v hv
    have hv' : v ∈ neighborsIn (dsfnGraph g) S u₀ := heq.symm ▸ hv
    exact (mem_neighborsIn_iff (dsfnGraph g) S u₀ v).mp hv' |>.2
  rw [card_dsfnTwinPair] at hlt
  have hne1 : (neighborsIn (dsfnGraph g) S u₀).card ≠ 1 :=
    card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS (hroot k hk)
  have hemp : neighborsIn (dsfnGraph g) S u₀ = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hmem1 : u₁ ∈ neighborsIn (dsfnGraph g) S u₀ :=
      (mem_neighborsIn_iff (dsfnGraph g) S u₀ u₁).mpr
        ⟨dsfnGraph_adj_local_root_one g hg k hk, h1⟩
    rw [hemp] at hmem1
    exact Finset.notMem_empty u₁ hmem1
  · have hmem2 : u₂ ∈ neighborsIn (dsfnGraph g) S u₀ :=
      (mem_neighborsIn_iff (dsfnGraph g) S u₀ u₂).mpr
        ⟨dsfnGraph_adj_local_root_two g hg k hk, h2⟩
    rw [hemp] at hmem2
    exact Finset.notMem_empty u₂ hmem2

/-- **MPCS classification for `D(g)`** (Section 4.2): for every generation `g ≥ 1`,
the minimal perfect critical sets of `dsfnGraph g` are precisely the twin pairs
`dsfnTwinPair g hg k hk` (`0 ≤ k < 3 ^ (g - 1)`). -/
theorem dsfn_mpcs_classification (g : ℕ) (hg : 1 ≤ g) (S : Finset (Fin (3 ^ g))) :
    IsMinimalPerfectCriticalSet (dsfnGraph g) S ↔
      ∃ (k : ℕ) (hk : k < 3 ^ (g - 1)), S = dsfnTwinPair g hg k hk := by
  constructor
  · intro hS
    rw [isMinimalPerfectCriticalSet_iff] at hS
    obtain ⟨hPCS, hmin⟩ := hS
    by_cases hex : ∃ (k : ℕ) (hk : k < 3 ^ (g - 1)), dsfnTwinPair g hg k hk ⊆ S
    · obtain ⟨k, hk, hsub⟩ := hex
      refine ⟨k, hk, ?_⟩
      by_contra hne
      have hssub : dsfnTwinPair g hg k hk ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
      have hTPCS :=
        (isMinimalPerfectCriticalSet_iff _ _).mp
          (isMinimalPerfectCriticalSet_dsfnTwinPair g hg k hk) |>.1
      exact hmin _ hssub hTPCS
    · exfalso
      push Not at hex
      have hroot := dsfn_three_mul_notMem_of_not_twinPair_subset hg hPCS hex
      have hmodne :
          ∀ {k : ℕ} (hk : k < 3 ^ (g - 1)), k % 3 ≠ 0 →
            (⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S ∧
            (⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S :=
        fun hk hk3 ↦ dsfn_twin_notMem_of_mod_ne_zero hg hPCS hex hroot hk hk3
      have htwin :
          ∀ {k : ℕ} (hk : k < 3 ^ (g - 1)),
            (⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S ∧
            (⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ : Fin (3 ^ g)) ∉ S :=
        fun hk ↦ dsfn_twin_notMem_all hg hPCS hex hroot hmodne hk
      have hall : ∀ v : Fin (3 ^ g), v ∉ S := by
        intro v hv
        have hpow : 3 * 3 ^ (g - 1) = 3 ^ g := by rw [← pow_succ', Nat.sub_add_cancel hg]
        have hk : v.1 / 3 < 3 ^ (g - 1) := by omega
        have hmod : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · have hv_eq :
              v = ⟨3 * (v.1 / 3),
                dsfn_three_mul_add_lt g hg (v.1 / 3) 0 hk (by omega)⟩ :=
            Fin.ext (by dsimp only; omega)
          exact hroot (v.1 / 3) hk (hv_eq ▸ hv)
        · have hv_eq :
              v = ⟨3 * (v.1 / 3) + 1,
                dsfn_three_mul_add_lt g hg (v.1 / 3) 1 hk (by omega)⟩ :=
            Fin.ext (by dsimp only; omega)
          exact (htwin hk).1 (hv_eq ▸ hv)
        · have hv_eq :
              v = ⟨3 * (v.1 / 3) + 2,
                dsfn_three_mul_add_lt g hg (v.1 / 3) 2 hk (by omega)⟩ :=
            Fin.ext (by dsimp only; omega)
          exact (htwin hk).2 (hv_eq ▸ hv)
      obtain ⟨v, hv⟩ := (isPerfectCriticalSet_iff (dsfnGraph g) S).mp hPCS |>.1
      exact hall v hv
  · rintro ⟨k, hk, rfl⟩
    exact isMinimalPerfectCriticalSet_dsfnTwinPair g hg k hk

end MPCSClassification

section MinimumLeaderSets

/-- For `1 ≤ g`, `dsfnGraph g` is controllable under follower set `F` (leader set `Fᶜ`) if and
only if `Fᶜ` intersects every twin pair `dsfnTwinPair g hg k hk` (`0 ≤ k < 3 ^ (g - 1)`). -/
theorem isLeaderControllable_dsfn_iff (g : ℕ) (hg : 1 ≤ g) (F : Finset (Fin (3 ^ g))) :
    IsLeaderControllable (dsfnGraph g) F ↔
      ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)), (dsfnTwinPair g hg k hk ∩ Fᶜ).Nonempty := by
  rw [isLeaderControllable_iff_forall_mpcs]
  constructor
  · intro h k hk
    exact h _ (isMinimalPerfectCriticalSet_dsfnTwinPair g hg k hk)
  · intro h S hS
    obtain ⟨k, hk, rfl⟩ := (dsfn_mpcs_classification g hg S).mp hS
    exact h k hk

/-- Every controllable leader set `Fᶜ` of `dsfnGraph g` (`g ≥ 1`) has cardinality at least
`3 ^ (g - 1)`. -/
theorem card_ge_of_isLeaderControllable_dsfn (g : ℕ) (hg : 1 ≤ g)
    (F : Finset (Fin (3 ^ g))) (hF : IsLeaderControllable (dsfnGraph g) F) :
    3 ^ (g - 1) ≤ Fᶜ.card := by
  have hhit := (isLeaderControllable_dsfn_iff g hg F).mp hF
  let T : Finset (Fin (3 ^ g)) :=
    (Finset.univ : Finset (Fin (3 ^ (g - 1)))).biUnion fun k ↦
      dsfnTwinPair g hg k.1 k.2 ∩ Fᶜ
  have hT_sub : T ⊆ Fᶜ := by
    refine Finset.biUnion_subset.mpr fun k _ ↦ Finset.inter_subset_right
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (3 ^ (g - 1)))))
        (fun k : Fin (3 ^ (g - 1)) ↦ dsfnTwinPair g hg k.1 k.2 ∩ Fᶜ) := by
    intro k₁ _ k₂ _ hne
    have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
    exact (dsfnTwinPair_pairwiseDisjoint g hg k₁.2 k₂.2 hval).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hcard_eq :
      T.card = ∑ k : Fin (3 ^ (g - 1)), (dsfnTwinPair g hg k.1 k.2 ∩ Fᶜ).card :=
    Finset.card_biUnion hdisj
  have hsum_ge : 3 ^ (g - 1) ≤ T.card := by
    rw [hcard_eq]
    calc
      3 ^ (g - 1) = ∑ _k : Fin (3 ^ (g - 1)), 1 := by simp
      _ ≤ ∑ k : Fin (3 ^ (g - 1)), (dsfnTwinPair g hg k.1 k.2 ∩ Fᶜ).card :=
        Finset.sum_le_sum fun k _ ↦ Finset.card_pos.mpr (hhit k.1 k.2)
  exact hsum_ge.trans (Finset.card_le_card hT_sub)

private def dsfnPick (g : ℕ) (hg : 1 ≤ g) (k : Fin (3 ^ (g - 1))) : Bool → Fin (3 ^ g)
  | false => ⟨3 * k.1 + 1, dsfn_three_mul_add_lt g hg k.1 1 k.2 (by omega)⟩
  | true  => ⟨3 * k.1 + 2, dsfn_three_mul_add_lt g hg k.1 2 k.2 (by omega)⟩

private def dsfnLeaderOfChoice (g : ℕ) (hg : 1 ≤ g) (f : Fin (3 ^ (g - 1)) → Bool) :
    Finset (Fin (3 ^ g)) :=
  Finset.univ.image fun k : Fin (3 ^ (g - 1)) ↦ dsfnPick g hg k (f k)

private lemma dsfnLeaderOfChoice_elem_inj (g : ℕ) (hg : 1 ≤ g)
    (f : Fin (3 ^ (g - 1)) → Bool) :
    Function.Injective fun k : Fin (3 ^ (g - 1)) ↦ dsfnPick g hg k (f k) := by
  intro k₁ k₂ heq
  have hval := congrArg Fin.val heq
  cases h1 : f k₁ <;> cases h2 : f k₂ <;> simp only [dsfnPick, h1, h2] at hval <;>
    exact Fin.ext (by omega)

private lemma card_dsfnLeaderOfChoice (g : ℕ) (hg : 1 ≤ g) (f : Fin (3 ^ (g - 1)) → Bool) :
    (dsfnLeaderOfChoice g hg f).card = 3 ^ (g - 1) := by
  rw [dsfnLeaderOfChoice, Finset.card_image_of_injective _ (dsfnLeaderOfChoice_elem_inj g hg f)]
  simp

private lemma dsfnLeaderOfChoice_inter_twin (g : ℕ) (hg : 1 ≤ g)
    (f : Fin (3 ^ (g - 1)) → Bool) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    (dsfnLeaderOfChoice g hg f ∩ dsfnTwinPair g hg k hk).card = 1 := by
  let v₀ : Fin (3 ^ g) := dsfnPick g hg ⟨k, hk⟩ (f ⟨k, hk⟩)
  have heq : dsfnLeaderOfChoice g hg f ∩ dsfnTwinPair g hg k hk = {v₀} := by
    ext v
    simp only [Finset.mem_inter, dsfnLeaderOfChoice, Finset.mem_image, Finset.mem_univ,
      true_and, mem_dsfnTwinPair_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj⟩, hv⟩
      have hjval : j.1 = k := by
        cases hfj : f j <;> simp only [dsfnPick, hfj] at hj
        · have h1 : 3 * j.1 + 1 = v.1 := congrArg Fin.val hj
          omega
        · have h2 : 3 * j.1 + 2 = v.1 := congrArg Fin.val hj
          omega
      have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjval
      rw [hj_eq] at hj
      exact hj.symm
    · rintro rfl
      refine ⟨⟨⟨k, hk⟩, rfl⟩, ?_⟩
      cases hf : f ⟨k, hk⟩ <;> simp [v₀, dsfnPick, hf]
  rw [heq, Finset.card_singleton]

private lemma dsfnLeaderOfChoice_inj (g : ℕ) (hg : 1 ≤ g) :
    Function.Injective (dsfnLeaderOfChoice g hg) := by
  intro f₁ f₂ heq
  funext k
  let v₁ : Fin (3 ^ g) := dsfnPick g hg k (f₁ k)
  have hv₁ : v₁ ∈ dsfnLeaderOfChoice g hg f₁ := by
    rw [dsfnLeaderOfChoice, Finset.mem_image]
    exact ⟨k, Finset.mem_univ k, rfl⟩
  rw [heq, dsfnLeaderOfChoice, Finset.mem_image] at hv₁
  obtain ⟨j, _, hj⟩ := hv₁
  have hval := congrArg Fin.val hj
  cases h1 : f₁ k <;> cases h2 : f₂ j <;> simp only [v₁, dsfnPick, h1, h2] at hval
  · have hkj : k = j := Fin.ext (by omega)
    rw [hkj, h2]
  · omega
  · omega
  · have hkj : k = j := Fin.ext (by omega)
    rw [hkj, h2]

/-- **Minimum leader set characterization for `D(g)`** (Section 4.2): for `1 ≤ g`,
`L` is a minimum leader set of `dsfnGraph g` if and only if `L.card = 3 ^ (g - 1)` and `L`
contains exactly one vertex from each twin pair `dsfnTwinPair g hg k hk`. -/
theorem isMinimumLeaderSet_dsfn_iff (g : ℕ) (hg : 1 ≤ g) (L : Finset (Fin (3 ^ g))) :
    IsMinimumLeaderSet (dsfnGraph g) L ↔
      L.card = 3 ^ (g - 1) ∧
        ∀ (k : ℕ) (hk : k < 3 ^ (g - 1)), (L ∩ dsfnTwinPair g hg k hk).card = 1 := by
  rw [isMinimumLeaderSet_iff]
  constructor
  · rintro ⟨hctrl, hmin⟩
    have hge : 3 ^ (g - 1) ≤ L.card := by
      simpa only [compl_compl] using card_ge_of_isLeaderControllable_dsfn g hg Lᶜ hctrl
    let L₀ := dsfnLeaderOfChoice g hg (fun _ ↦ false)
    have hL₀_ctrl : IsLeaderControllable (dsfnGraph g) L₀ᶜ := by
      rw [isLeaderControllable_dsfn_iff g hg]
      intro k hk
      rw [compl_compl, Finset.inter_comm]
      exact Finset.card_pos.mp (by rw [dsfnLeaderOfChoice_inter_twin g hg _ k hk]; omega)
    have hle : L.card ≤ 3 ^ (g - 1) :=
      (hmin L₀ hL₀_ctrl).trans_eq (card_dsfnLeaderOfChoice g hg _)
    have hcard : L.card = 3 ^ (g - 1) := le_antisymm hle hge
    refine ⟨hcard, fun k hk ↦ ?_⟩
    have hhit : ∀ j : Fin (3 ^ (g - 1)), 1 ≤ (L ∩ dsfnTwinPair g hg j.1 j.2).card := by
      intro j
      have hne := ((isLeaderControllable_dsfn_iff g hg Lᶜ).mp hctrl) j.1 j.2
      rw [compl_compl, Finset.inter_comm] at hne
      exact Finset.card_pos.mpr hne
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (3 ^ (g - 1)))))
          (fun j : Fin (3 ^ (g - 1)) ↦ L ∩ dsfnTwinPair g hg j.1 j.2) := by
      intro j₁ _ j₂ _ hne
      have hval : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
      exact (dsfnTwinPair_pairwiseDisjoint g hg j₁.2 j₂.2 hval).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hsum_le :
        ∑ j : Fin (3 ^ (g - 1)), (L ∩ dsfnTwinPair g hg j.1 j.2).card ≤ 3 ^ (g - 1) := by
      rw [← Finset.card_biUnion hdisj]
      calc
        ((Finset.univ : Finset (Fin (3 ^ (g - 1)))).biUnion
            fun j ↦ L ∩ dsfnTwinPair g hg j.1 j.2).card ≤ L.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ ↦ Finset.inter_subset_left)
        _ = 3 ^ (g - 1) := hcard
    have hsum_eq :
        ∑ j : Fin (3 ^ (g - 1)), (L ∩ dsfnTwinPair g hg j.1 j.2).card =
          ∑ _j : Fin (3 ^ (g - 1)), 1 := by
      have hge_sum :
          ∑ _j : Fin (3 ^ (g - 1)), 1 ≤
            ∑ j : Fin (3 ^ (g - 1)), (L ∩ dsfnTwinPair g hg j.1 j.2).card :=
        Finset.sum_le_sum fun j _ ↦ hhit j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hge_sum ⊢
      omega
    have hall_eq :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hhit j)).mp hsum_eq.symm
    exact (hall_eq ⟨k, hk⟩ (Finset.mem_univ _)).symm
  · rintro ⟨hcard, hinter⟩
    refine ⟨?_, fun L' hL' ↦ ?_⟩
    · rw [isLeaderControllable_dsfn_iff g hg]
      intro k hk
      rw [compl_compl, Finset.inter_comm]
      exact Finset.card_pos.mp (by rw [hinter k hk]; omega)
    · have hge := card_ge_of_isLeaderControllable_dsfn g hg L'ᶜ hL'
      rw [compl_compl] at hge
      omega

/-- Existence of a minimum leader set of `dsfnGraph g` (`1 ≤ g`) of cardinality
`3 ^ (g - 1)` (`n_l = 3 ^ (g - 1)`). -/
theorem exists_isMinimumLeaderSet_dsfn (g : ℕ) (hg : 1 ≤ g) :
    ∃ L : Finset (Fin (3 ^ g)), IsMinimumLeaderSet (dsfnGraph g) L ∧ L.card = 3 ^ (g - 1) := by
  refine ⟨dsfnLeaderOfChoice g hg (fun _ ↦ false), ?_, card_dsfnLeaderOfChoice g hg _⟩
  rw [isMinimumLeaderSet_dsfn_iff g hg]
  exact ⟨card_dsfnLeaderOfChoice g hg _, fun k hk ↦ dsfnLeaderOfChoice_inter_twin g hg _ k hk⟩

/-- **Index `N₁` of `D(g)`** (Section 4.2): for every `g ≥ 1`, the ratio of minimum leader
count `n_l = 3 ^ (g - 1)` to total network size `n = 3 ^ g` is `1 / 3`. -/
theorem dsfn_indexN1_eq (g : ℕ) (hg : 1 ≤ g) :
    ((3 ^ (g - 1) : ℕ) : ℝ) / ((3 ^ g : ℕ) : ℝ) = 1 / 3 := by
  have hpow : 3 ^ g = 3 * 3 ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
  have hpos : ((3 ^ (g - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hpos]

/-- For any minimum leader set `L` of `dsfnGraph g` (`g ≥ 1`), the leader fraction `N₁`
equals `1 / 3`. -/
theorem dsfn_indexN1_of_isMinimumLeaderSet (g : ℕ) (hg : 1 ≤ g)
    {L : Finset (Fin (3 ^ g))} (hL : IsMinimumLeaderSet (dsfnGraph g) L) :
    (L.card : ℝ) / (Fintype.card (Fin (3 ^ g)) : ℝ) = 1 / 3 := by
  have hcard := ((isMinimumLeaderSet_dsfn_iff g hg L).mp hL).1
  rw [hcard, Fintype.card_fin]
  exact dsfn_indexN1_eq g hg

end MinimumLeaderSets

section CountingAndIndexN2

/-- **Number of minimum leader sets of `D(g)`** (Section 4.2): for every `g ≥ 1`, there are
precisely `2 ^ (3 ^ (g - 1))` minimum leader sets of `dsfnGraph g`. -/
theorem card_minimumLeaderSets_dsfn (g : ℕ) (hg : 1 ≤ g) :
    {L : Finset (Fin (3 ^ g)) | IsMinimumLeaderSet (dsfnGraph g) L}.ncard = 2 ^ (3 ^ (g - 1)) := by
  classical
  rw [show {L : Finset (Fin (3 ^ g)) | IsMinimumLeaderSet (dsfnGraph g) L} =
    ↑(Finset.univ.filter fun L : Finset (Fin (3 ^ g)) ↦
      IsMinimumLeaderSet (dsfnGraph g) L) from by ext; simp, Set.ncard_coe_finset]
  have himg :
      Finset.univ.filter (fun L : Finset (Fin (3 ^ g)) ↦ IsMinimumLeaderSet (dsfnGraph g) L) =
        Finset.univ.image (dsfnLeaderOfChoice g hg) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hL
      rw [isMinimumLeaderSet_dsfn_iff g hg] at hL
      obtain ⟨hcard, hinter⟩ := hL
      let f : Fin (3 ^ (g - 1)) → Bool := fun k ↦
        decide
          ((⟨3 * k.1 + 2, dsfn_three_mul_add_lt g hg k.1 2 k.2 (by omega)⟩ : Fin (3 ^ g)) ∈ L)
      refine ⟨f, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        rw [dsfnLeaderOfChoice, Finset.mem_image] at hv
        obtain ⟨k, _, rfl⟩ := hv
        by_cases hf : f k = true
        · simp only [hf, dsfnPick]
          simpa [f] using hf
        · have hff : f k = false := Bool.eq_false_iff.mpr hf
          simp only [hff, dsfnPick]
          have h2not :
              (⟨3 * k.1 + 2, dsfn_three_mul_add_lt g hg k.1 2 k.2 (by omega)⟩ :
                Fin (3 ^ g)) ∉ L := by
            simpa [f] using hf
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hinter k.1 k.2]; omega)
          rw [Finset.mem_inter, mem_dsfnTwinPair_iff] at hw
          rcases hw.2 with hw1 | hw2
          · have hweq :
                w = ⟨3 * k.1 + 1, dsfn_three_mul_add_lt g hg k.1 1 k.2 (by omega)⟩ :=
              Fin.ext hw1
            exact hweq ▸ hw.1
          · have hweq :
                w = ⟨3 * k.1 + 2, dsfn_three_mul_add_lt g hg k.1 2 k.2 (by omega)⟩ :=
              Fin.ext hw2
            exact absurd (hweq ▸ hw.1) h2not
      · rw [card_dsfnLeaderOfChoice, hcard]
    · rintro ⟨f, rfl⟩
      rw [isMinimumLeaderSet_dsfn_iff g hg]
      exact ⟨card_dsfnLeaderOfChoice g hg f, fun k hk ↦ dsfnLeaderOfChoice_inter_twin g hg f k hk⟩
  rw [himg, Finset.card_image_of_injective _ (dsfnLeaderOfChoice_inj g hg), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma three_pow_le_choose_three_mul : ∀ m : ℕ, 3 ^ m ≤ Nat.choose (3 * m) m
  | 0 => by simp
  | m + 1 => by
    have ih := three_pow_le_choose_three_mul m
    have hmul :
        (3 * (m + 1)) * Nat.choose (3 * m + 2) m =
          Nat.choose (3 * (m + 1)) (m + 1) * (m + 1) := by
      simpa [Nat.mul_add, Nat.add_assoc] using Nat.add_one_mul_choose_eq (3 * m + 2) m
    have hmul' :
        (m + 1) * (3 * Nat.choose (3 * m + 2) m) =
          (m + 1) * Nat.choose (3 * (m + 1)) (m + 1) := by
      linarith
    have hsucc : Nat.choose (3 * (m + 1)) (m + 1) = 3 * Nat.choose (3 * m + 2) m :=
      (Nat.mul_left_cancel (Nat.succ_pos m) hmul').symm
    have hmono : Nat.choose (3 * m) m ≤ Nat.choose (3 * m + 2) m :=
      Nat.choose_le_choose m (by omega)
    calc
      3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      _ ≤ 3 * Nat.choose (3 * m) m := Nat.mul_le_mul_left 3 ih
      _ ≤ 3 * Nat.choose (3 * m + 2) m := Nat.mul_le_mul_left 3 hmono
      _ = Nat.choose (3 * (m + 1)) (m + 1) := hsucc.symm

/-- **Equation (`eqOfN2`)** (Section 4.2): for every `g ≥ 1`, the selection
probability index `N₂(D(g)) = n_s / C(3^g, 3^(g-1))` is bounded above by
`(2 / 3) ^ (3 ^ (g - 1))`. -/
theorem dsfn_indexN2_le (g : ℕ) (hg : 1 ≤ g) :
    (2 ^ (3 ^ (g - 1)) : ℝ) / ((Nat.choose (3 ^ g) (3 ^ (g - 1)) : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) ^ (3 ^ (g - 1)) := by
  have hpow : 3 ^ g = 3 * 3 ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
  have hchoose : 3 ^ (3 ^ (g - 1)) ≤ Nat.choose (3 ^ g) (3 ^ (g - 1)) := by
    rw [hpow]
    exact three_pow_le_choose_three_mul (3 ^ (g - 1))
  have hchooseR :
      ((3 : ℕ) ^ (3 ^ (g - 1)) : ℝ) ≤ ((Nat.choose (3 ^ g) (3 ^ (g - 1)) : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (3 ^ (g - 1)) := by positivity
  have h2pow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (3 ^ (g - 1)) := by positivity
  have hle :
      (2 ^ (3 ^ (g - 1)) : ℝ) / ((Nat.choose (3 ^ g) (3 ^ (g - 1)) : ℕ) : ℝ) ≤
        (2 ^ (3 ^ (g - 1)) : ℝ) / ((3 : ℝ) ^ (3 ^ (g - 1))) := by
    refine div_le_div_of_nonneg_left h2pow_nonneg h3pow_pos ?_
    simpa [Nat.cast_pow] using hchooseR
  simpa [div_pow] using hle

/-- Index-cardinality form of `dsfn_indexN2_le`, stated directly in terms
of the cardinality of the set of minimum leader sets of `dsfnGraph g`. -/
theorem dsfn_indexN2_card_le (g : ℕ) (hg : 1 ≤ g) :
    ({L : Finset (Fin (3 ^ g)) | IsMinimumLeaderSet (dsfnGraph g) L}.ncard : ℝ) /
      ((Nat.choose (3 ^ g) (3 ^ (g - 1)) : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) ^ (3 ^ (g - 1)) := by
  rw [card_minimumLeaderSets_dsfn g hg]
  simpa [Nat.cast_pow] using dsfn_indexN2_le g hg

/-- The upper bound `(2 / 3) ^ (3 ^ (g - 1))` converges to `0` as `g → ∞`. -/
theorem dsfn_indexN2_bound_tendsto :
    Filter.Tendsto (fun g : ℕ ↦ (2 / 3 : ℝ) ^ (3 ^ (g - 1))) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hexp : Filter.Tendsto (fun g : ℕ ↦ 3 ^ (g - 1)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun g hg ↦ ?_⟩
    have hlt : g - 1 < 3 ^ (g - 1) := Nat.lt_pow_self (by decide : 1 < 3)
    omega
  exact hbase.comp hexp

/-- **Asymptotic vanishing of `N₂(D(g))`** (Section 4.2): `N₂(D(g)) → 0` as
`g → ∞`. -/
theorem dsfn_indexN2_tendsto :
    Filter.Tendsto
      (fun g : ℕ ↦ (2 ^ (3 ^ (g - 1)) : ℝ) / ((Nat.choose (3 ^ g) (3 ^ (g - 1)) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dsfn_indexN2_bound_tendsto
    (Filter.Eventually.of_forall fun g ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with g hg
  exact dsfn_indexN2_le g hg

end CountingAndIndexN2

end Papers.arxiv_2112_01169

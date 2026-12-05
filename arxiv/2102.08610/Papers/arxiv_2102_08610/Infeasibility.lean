module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niangjun Chen, Christian Kurniawan, Yorie
   Nakahira, Lijun Chen, Steven H. Low, "Smoothed Least-Laxity-First Algorithm for EV Charging",
   arXiv:2102.08610 (v1), https://arxiv.org/abs/2102.08610, DOI:
   https://doi.org/10.1109/TSG.2021.3138615. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_08610.Algorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Infeasibility Partition, Laxity Ordering, and Sub-Instance Reduction

This module formalizes the Appendix A infeasibility analysis for `sLLF` under standard Lean
axioms, following Appendix A of Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen,
and Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».Instance.earliestNegTime`: earliest time $t_-$ at which some EV
  attains negative laxity under `sLLF.run`.
* `Papers.«arxiv-2102.08610».Instance.infeasF`,
  `Papers.«arxiv-2102.08610».Instance.infeasS1`,
  `Papers.«arxiv-2102.08610».Instance.infeasS2`,
  `Papers.«arxiv-2102.08610».Instance.infeasVtilde`: Appendix A partition
  $A_{t_-} = \mathscr{F} \cup \mathscr{S}_1 \cup \mathscr{S}_2$ and $\tilde{\mathscr{V}}$.
* `Papers.«arxiv-2102.08610».lemma_laxre`: Lemma 2 establishing strict laxity separation
  $\ell_j(s) < \ell_i(s)$ between $j \in \mathscr{F}$ and $i \in \mathscr{S}_2$.
* `Papers.«arxiv-2102.08610».Instance.restrict`,
  `Papers.«arxiv-2102.08610».corollary_equ`: restricted sub-instance $\tilde{\mathscr{I}}$ on
  $\tilde{\mathscr{V}}$ and Corollary 4 showing identical `sLLF` charging trajectories on
  $\mathscr{F}$ prior to $t_-$.
* Energy supply equalities and strict deficit inequalities `(18)–(23)` on $[0, t_- - 1]$ and
  $[0, t_-]$ comparing `sLLF.run` on $\mathscr{I}$ and $\tilde{\mathscr{I}}$ against any feasible
  offline schedule.

## Source correspondence

* Appendix A partition $t_-$, $\mathscr{F}$, $\mathscr{S}_1$, $\mathscr{S}_2$,
  $\tilde{\mathscr{V}}$: `Instance.earliestNegTime`, `Instance.infeasF`, `Instance.infeasS1`,
  `Instance.infeasS2`, `Instance.infeasVtilde`.
* `\label{lemma:laxre}`, `\label{eq:z_order1}`: `lemma_laxre`.
* `\label{corollary:equ}`: `Instance.restrict`, `corollary_equ`.
* `\label{eq:fes1}`, `\label{eq:fes2}`, `\label{eq:fevt}`, `\label{eq:fee}`, `\label{eq:fes1t}`,
  `\label{eq:feft}`, `\label{eq:fevtt}`: `energySupplied_S1_eq`, `energySupplied_F_lt`,
  `energySupplied_Vtilde_lt`, `energySupplied_F_restrict_eq`, `energySupplied_Vtilde_restrict_eq`,
  `energySupplied_S1_restrict_eq`, `energySupplied_F_restrict_lt`,
  `energySupplied_Vtilde_restrict_lt`, `energySupplied_Vtilde_restrict_lt_le`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2102_08610

namespace Instance

section EarliestNegTime

variable {V : Type*} [Fintype V]

/-- If `sLLF` is not feasible on `J`, then some EV attains negative laxity at some time
$t \le T$. -/
theorem exists_neg_laxity_of_not_sLLF_feasible (J : Instance V) (hn : ¬ sLLF.IsFeasibleOn J) :
    ∃ t ≤ J.T, ∃ i, J.laxity (sLLF.run J) i t < 0 := by
  rw [sLLF_isFeasibleOn_iff_laxity_nonneg] at hn
  push Not at hn
  rcases hn with ⟨i, t, ht, hl⟩
  exact ⟨t, mem_timeHorizon_iff.mp ht, i, hl⟩

/-- Earliest time $t_-$ at which some EV attains strictly negative laxity under `sLLF.run J`. -/
noncomputable def earliestNegTime (J : Instance V) (hn : ¬ sLLF.IsFeasibleOn J) : ℕ :=
  @Nat.find (fun t ↦ ∃ i, J.laxity (sLLF.run J) i t < 0) (Classical.decPred _)
    (let ⟨t, _, hi⟩ := J.exists_neg_laxity_of_not_sLLF_feasible hn; ⟨t, hi⟩)

/-- The earliest negative-laxity time $t_-$ lies within the horizon ($t_- \le T$). -/
theorem earliestNegTime_le_T (J : Instance V) (hn : ¬ sLLF.IsFeasibleOn J) :
    J.earliestNegTime hn ≤ J.T := by
  rcases J.exists_neg_laxity_of_not_sLLF_feasible hn with ⟨t, htT, hi⟩
  exact le_trans (@Nat.find_min' (fun s ↦ ∃ i, J.laxity (sLLF.run J) i s < 0)
    (Classical.decPred _) _ t hi) htT

/-- At time $t_-$, there exists at least one EV with strictly negative laxity. -/
theorem exists_neg_laxity_at_earliestNegTime (J : Instance V) (hn : ¬ sLLF.IsFeasibleOn J) :
    ∃ i, J.laxity (sLLF.run J) i (J.earliestNegTime hn) < 0 :=
  @Nat.find_spec (fun t ↦ ∃ i, J.laxity (sLLF.run J) i t < 0) (Classical.decPred _) _

/-- Prior to $t_-$, all EVs have non-negative laxity under `sLLF.run J`. -/
theorem laxity_nonneg_of_lt_earliestNegTime (J : Instance V) (hn : ¬ sLLF.IsFeasibleOn J)
    {t : ℕ} (ht : t < J.earliestNegTime hn) (i : V) :
    0 ≤ J.laxity (sLLF.run J) i t := by
  by_contra hneg
  have hex : ∃ j, J.laxity (sLLF.run J) j t < 0 := ⟨i, not_le.mp hneg⟩
  exact @Nat.find_min (fun s ↦ ∃ j, J.laxity (sLLF.run J) j s < 0)
    (Classical.decPred _) _ t ht hex

/-- If `I` is offline feasible and `J` shares its departure/demand with `I.rBar i ≤ J.rBar i`,
then laxity is non-negative at $t = 0$, so $1 \le t_-$. -/
theorem one_le_earliestNegTime {I J : Instance V} (hI : I.IsOfflineFeasible)
    (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) (hn : ¬ sLLF.IsFeasibleOn J) :
    1 ≤ J.earliestNegTime hn := by
  have h0 : ∀ i, 0 ≤ J.laxity (sLLF.run J) i 0 := by
    intro i
    have hdem : J.e i ≤ (J.d i : ℝ) * J.rBar i := by
      have h1 := I.demand_le_sojourn_mul_rBar_of_isOfflineFeasible hI i
      have h2 : ((I.d i : ℝ) - (I.a i : ℝ)) * I.rBar i ≤ (I.d i : ℝ) * I.rBar i := by
        nlinarith [I.rBar_nonneg i, (Nat.cast_nonneg (I.a i) : (0 : ℝ) ≤ I.a i)]
      have h3 : (I.d i : ℝ) * I.rBar i ≤ (J.d i : ℝ) * J.rBar i := by
        rw [hd]
        exact mul_le_mul_of_nonneg_left (hrBar i) (Nat.cast_nonneg (I.d i))
      rw [he]
      exact le_trans h1 (le_trans h2 h3)
    rw [J.laxity_of_le_d (sLLF.run J) i (Nat.zero_le _), J.remEnergy_zero]
    have hdiv : J.e i / J.rBar i ≤ (J.d i : ℝ) :=
      (div_le_iff₀ (J.rBar_pos i)).mpr hdem
    simp only [Nat.cast_zero, sub_zero]
    linarith
  rcases J.exists_neg_laxity_at_earliestNegTime hn with ⟨i, hi⟩
  by_contra hlt
  have hzero : J.earliestNegTime hn = 0 := by omega
  rw [hzero] at hi
  linarith [h0 i]

/-- Strict positivity $0 < t_-$ of the earliest negative-laxity time. -/
theorem earliestNegTime_pos {I J : Instance V} (hI : I.IsOfflineFeasible)
    (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) (hn : ¬ sLLF.IsFeasibleOn J) :
    0 < J.earliestNegTime hn :=
  one_le_earliestNegTime hI hd he hrBar hn

end EarliestNegTime

section Partition

variable {V : Type*} [Fintype V]

/-- Set $\mathscr{F} = \{i \in A_t : \ell_i(t) < 0\}$ of arrived EVs with negative laxity. -/
noncomputable def infeasF (J : Instance V) (t : ℕ) : Finset V :=
  (J.arrivedEVs t).filter (fun i ↦ J.laxity (sLLF.run J) i t < 0)

theorem infeasF_def (J : Instance V) (t : ℕ) :
    J.infeasF t = (J.arrivedEVs t).filter (fun i ↦ J.laxity (sLLF.run J) i t < 0) := by
  rfl

@[simp, grind =]
theorem mem_infeasF_iff {J : Instance V} {t : ℕ} {i : V} :
    i ∈ J.infeasF t ↔ J.a i ≤ t ∧ J.laxity (sLLF.run J) i t < 0 := by
  simp [infeasF]

/-- Set $\mathscr{S}_1 = \{i \in A_t : \ell_i(t) \ge 0 \text{ and } d_i \le t\}$ of arrived
EVs with non-negative laxity that have departed by time $t$. -/
noncomputable def infeasS1 (J : Instance V) (t : ℕ) : Finset V :=
  (J.arrivedEVs t).filter (fun i ↦ 0 ≤ J.laxity (sLLF.run J) i t ∧ J.d i ≤ t)

theorem infeasS1_def (J : Instance V) (t : ℕ) :
    J.infeasS1 t =
      (J.arrivedEVs t).filter (fun i ↦ 0 ≤ J.laxity (sLLF.run J) i t ∧ J.d i ≤ t) := by
  rfl

@[simp, grind =]
theorem mem_infeasS1_iff {J : Instance V} {t : ℕ} {i : V} :
    i ∈ J.infeasS1 t ↔ J.a i ≤ t ∧ 0 ≤ J.laxity (sLLF.run J) i t ∧ J.d i ≤ t := by
  simp [infeasS1]

/-- Set $\mathscr{S}_2 = \{i \in A_t : \ell_i(t) \ge 0 \text{ and } d_i > t\}$ of arrived EVs
with non-negative laxity remaining at the station at time $t$. -/
noncomputable def infeasS2 (J : Instance V) (t : ℕ) : Finset V :=
  (J.arrivedEVs t).filter (fun i ↦ 0 ≤ J.laxity (sLLF.run J) i t ∧ t < J.d i)

theorem infeasS2_def (J : Instance V) (t : ℕ) :
    J.infeasS2 t =
      (J.arrivedEVs t).filter (fun i ↦ 0 ≤ J.laxity (sLLF.run J) i t ∧ t < J.d i) := by
  rfl

@[simp, grind =]
theorem mem_infeasS2_iff {J : Instance V} {t : ℕ} {i : V} :
    i ∈ J.infeasS2 t ↔ J.a i ≤ t ∧ 0 ≤ J.laxity (sLLF.run J) i t ∧ t < J.d i := by
  simp [infeasS2]

/-- Reduced vehicle subset $\tilde{\mathscr{V}} = \mathscr{F} \cup \mathscr{S}_1$. -/
noncomputable def infeasVtilde [DecidableEq V] (J : Instance V) (t : ℕ) : Finset V :=
  J.infeasF t ∪ J.infeasS1 t

theorem infeasVtilde_def [DecidableEq V] (J : Instance V) (t : ℕ) :
    J.infeasVtilde t = J.infeasF t ∪ J.infeasS1 t := by
  rfl

@[simp, grind =]
theorem mem_infeasVtilde_iff [DecidableEq V] {J : Instance V} {t : ℕ} {i : V} :
    i ∈ J.infeasVtilde t ↔
      J.a i ≤ t ∧ (J.laxity (sLLF.run J) i t < 0 ∨
        (0 ≤ J.laxity (sLLF.run J) i t ∧ J.d i ≤ t)) := by
  simp only [infeasVtilde, Finset.mem_union, mem_infeasF_iff, mem_infeasS1_iff]
  constructor
  · rintro (⟨ha, hl⟩ | ⟨ha, hl, hd⟩)
    · exact ⟨ha, Or.inl hl⟩
    · exact ⟨ha, Or.inr ⟨hl, hd⟩⟩
  · rintro ⟨ha, hl | ⟨hl, hd⟩⟩
    · exact Or.inl ⟨ha, hl⟩
    · exact Or.inr ⟨ha, hl, hd⟩

theorem infeasF_subset_infeasVtilde [DecidableEq V] (J : Instance V) (t : ℕ) :
    J.infeasF t ⊆ J.infeasVtilde t := by
  rw [infeasVtilde_def]
  exact Finset.subset_union_left

theorem infeasS1_subset_infeasVtilde [DecidableEq V] (J : Instance V) (t : ℕ) :
    J.infeasS1 t ⊆ J.infeasVtilde t := by
  rw [infeasVtilde_def]
  exact Finset.subset_union_right

theorem disjoint_infeasF_infeasS1 (J : Instance V) (t : ℕ) :
    Disjoint (J.infeasF t) (J.infeasS1 t) := by
  rw [Finset.disjoint_left]
  intro i hiF hiS1
  rw [mem_infeasF_iff] at hiF
  rw [mem_infeasS1_iff] at hiS1
  linarith

theorem disjoint_infeasF_infeasS2 (J : Instance V) (t : ℕ) :
    Disjoint (J.infeasF t) (J.infeasS2 t) := by
  rw [Finset.disjoint_left]
  intro i hiF hiS2
  rw [mem_infeasF_iff] at hiF
  rw [mem_infeasS2_iff] at hiS2
  linarith

theorem disjoint_infeasS1_infeasS2 (J : Instance V) (t : ℕ) :
    Disjoint (J.infeasS1 t) (J.infeasS2 t) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_infeasS1_iff] at hi1
  rw [mem_infeasS2_iff] at hi2
  omega

theorem disjoint_infeasVtilde_infeasS2 [DecidableEq V] (J : Instance V) (t : ℕ) :
    Disjoint (J.infeasVtilde t) (J.infeasS2 t) := by
  rw [infeasVtilde_def]
  exact Finset.disjoint_union_left.mpr
    ⟨J.disjoint_infeasF_infeasS2 t, J.disjoint_infeasS1_infeasS2 t⟩

theorem infeasVtilde_union_infeasS2 [DecidableEq V] (J : Instance V) (t : ℕ) :
    J.infeasVtilde t ∪ J.infeasS2 t = J.arrivedEVs t := by
  ext i
  simp only [Finset.mem_union, mem_infeasVtilde_iff, mem_infeasS2_iff, mem_arrivedEVs_iff]
  constructor
  · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · intro ha
    by_cases hl : J.laxity (sLLF.run J) i t < 0
    · exact Or.inl ⟨ha, Or.inl hl⟩
    · have hl' : 0 ≤ J.laxity (sLLF.run J) i t := not_lt.mp hl
      by_cases hd : J.d i ≤ t
      · exact Or.inl ⟨ha, Or.inr ⟨hl', hd⟩⟩
      · exact Or.inr ⟨ha, hl', not_le.mp hd⟩

theorem infeasF_union_infeasS1_union_infeasS2 [DecidableEq V] (J : Instance V) (t : ℕ) :
    J.infeasF t ∪ J.infeasS1 t ∪ J.infeasS2 t = J.arrivedEVs t := by
  rw [← infeasVtilde_def]
  exact J.infeasVtilde_union_infeasS2 t

/-- Any EV with negative laxity at time `t` must have arrived strictly before `t` ($a_j < t$). -/
theorem a_lt_of_neg_laxity {I J : Instance V} (hI : I.IsOfflineFeasible)
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {j : V} {t : ℕ}
    (hlt : J.laxity (sLLF.run J) j t < 0) : J.a j < t := by
  by_contra hle
  have hta : t ≤ J.a j := not_lt.mp hle
  have htd : t ≤ J.d j := le_trans hta (J.a_lt_d j).le
  have hrem : J.remEnergy (sLLF.run J) j t = J.e j :=
    J.remEnergy_eq_e_of_le_a (sLLF_rateConstrained J) hta
  have hdem : J.e j ≤ ((J.d j : ℝ) - (t : ℝ)) * J.rBar j := by
    have h1 := I.demand_le_sojourn_mul_rBar_of_isOfflineFeasible hI j
    have h2 : ((I.d j : ℝ) - (I.a j : ℝ)) * I.rBar j ≤
        ((J.d j : ℝ) - (t : ℝ)) * I.rBar j := by
      have hta' : (t : ℝ) ≤ (I.a j : ℝ) := by
        rw [← ha]
        exact Nat.cast_le.mpr hta
      rw [hd]
      exact mul_le_mul_of_nonneg_right (by linarith) (I.rBar_nonneg j)
    have h3 : ((J.d j : ℝ) - (t : ℝ)) * I.rBar j ≤
        ((J.d j : ℝ) - (t : ℝ)) * J.rBar j := by
      exact mul_le_mul_of_nonneg_left (hrBar j) (sub_nonneg.mpr (Nat.cast_le.mpr htd))
    rw [he]
    exact le_trans h1 (le_trans h2 h3)
  have hnonneg : 0 ≤ J.laxity (sLLF.run J) j t := by
    rw [J.laxity_of_le_d (sLLF.run J) j htd, hrem]
    have hdiv : J.e j / J.rBar j ≤ (J.d j : ℝ) - (t : ℝ) :=
      (div_le_iff₀ (J.rBar_pos j)).mpr hdem
    linarith
  linarith

/-- At $t = t_-$, the negative-laxity subset $\mathscr{F}$ is non-empty. -/
theorem infeasF_nonempty {I J : Instance V} (hI : I.IsOfflineFeasible)
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) (hn : ¬ sLLF.IsFeasibleOn J) :
    (J.infeasF (J.earliestNegTime hn)).Nonempty := by
  rcases J.exists_neg_laxity_at_earliestNegTime hn with ⟨j, hj⟩
  refine ⟨j, mem_infeasF_iff.mpr ⟨?_, hj⟩⟩
  exact (a_lt_of_neg_laxity hI ha hd he hrBar hj).le

/-- Every EV in $\mathscr{F}$ arrived strictly before time $t$. -/
theorem a_lt_of_mem_infeasF {I J : Instance V} (hI : I.IsOfflineFeasible)
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {t : ℕ} {j : V}
    (hj : j ∈ J.infeasF t) : J.a j < t :=
  a_lt_of_neg_laxity hI ha hd he hrBar (mem_infeasF_iff.mp hj).2

/-- Every EV in $\mathscr{S}_1$ arrived strictly before time $t$. -/
theorem a_lt_of_mem_infeasS1 (J : Instance V) {t : ℕ} {k : V} (hk : k ∈ J.infeasS1 t) :
    J.a k < t :=
  lt_of_lt_of_le (J.a_lt_d k) (mem_infeasS1_iff.mp hk).2.2

/-- Every EV in $\mathscr{S}_1$ has zero remaining energy at time $t$. -/
theorem remEnergy_eq_zero_of_mem_infeasS1 (J : Instance V) {t : ℕ} {k : V}
    (hk : k ∈ J.infeasS1 t) : J.remEnergy (sLLF.run J) k t = 0 := by
  rcases mem_infeasS1_iff.mp hk with ⟨_, hl, hd⟩
  rw [J.laxity_of_d_le (sLLF.run J) k hd] at hl
  have hnonpos : J.remEnergy (sLLF.run J) k t / J.rBar k ≤ 0 := neg_nonneg.mp hl
  have hnonneg : 0 ≤ J.remEnergy (sLLF.run J) k t / J.rBar k :=
    div_nonneg (remEnergy_sLLF_nonneg J k t) (J.rBar_nonneg k)
  have hzero : J.remEnergy (sLLF.run J) k t / J.rBar k = 0 := le_antisymm hnonpos hnonneg
  exact (div_eq_zero_iff.mp hzero).resolve_right (J.rBar_ne_zero k)

end Partition

end Instance

section Lemma2

variable {V : Type*} [Fintype V]

/-- **Lemma 2** (`lemma:laxre`): For any $i \in \mathscr{S}_2(t)$ and $j \in \mathscr{F}(t)$,
$\ell_j(s) < \ell_i(s)$ holds at every time $s \in [\max(a_i, a_j), t]$ along `sLLF.run J`. -/
theorem lemma_laxre (J : Instance V) {t s : ℕ} {i j : V}
    (hi : i ∈ J.infeasS2 t) (hj : j ∈ J.infeasF t)
    (has : max (J.a i) (J.a j) ≤ s) (hst : s ≤ t) :
    J.laxity (sLLF.run J) j s < J.laxity (sLLF.run J) i s := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hst
  induction k generalizing s with
  | zero =>
    have hts : t = s := by omega
    rw [hts] at hj hi
    have hlt_j : J.laxity (sLLF.run J) j s < 0 := (Instance.mem_infeasF_iff.mp hj).2
    have hge_i : 0 ≤ J.laxity (sLLF.run J) i s := (Instance.mem_infeasS2_iff.mp hi).2.1
    exact lt_of_lt_of_le hlt_j hge_i
  | succ k ih =>
    have hst' : s + 1 ≤ t := by omega
    have has' : max (J.a i) (J.a j) ≤ s + 1 := le_trans has (Nat.le_succ s)
    have hlt_succ : J.laxity (sLLF.run J) j (s + 1) < J.laxity (sLLF.run J) i (s + 1) :=
      ih has' hst' (by omega)
    by_contra hle
    have hle' : J.laxity (sLLF.run J) i s ≤ J.laxity (sLLF.run J) j s := not_lt.mp hle
    have hai : J.a i ≤ s := le_trans (le_max_left _ _) has
    have haj : J.a j ≤ s := le_trans (le_max_right _ _) has
    rcases lemma_flip_conditions J hai haj hle' hlt_succ with
      ⟨hdi, _⟩ | ⟨_, _, hrem_zero, _⟩
    · have hdi_gt : t < J.d i := (Instance.mem_infeasS2_iff.mp hi).2.2
      omega
    · have hrem_nonneg : 0 ≤ J.remEnergy (sLLF.run J) j t := remEnergy_sLLF_nonneg J j t
      have hrem_le : J.remEnergy (sLLF.run J) j t ≤
          J.remEnergy (sLLF.run J) j (s + 1) :=
        J.remEnergy_anti (sLLF_rateConstrained J) j hst'
      have hrem_t : J.remEnergy (sLLF.run J) j t = 0 := by linarith
      have hlax_t : 0 ≤ J.laxity (sLLF.run J) j t := by
        rw [J.laxity_eq, hrem_t, zero_div, sub_zero]
        exact le_max_right _ _
      have hlt_t : J.laxity (sLLF.run J) j t < 0 := (Instance.mem_infeasF_iff.mp hj).2
      linarith

end Lemma2

namespace Instance

section Restrict

variable {V : Type*}

/-- Sub-instance $\tilde{\mathscr{I}}$ obtained by restricting an instance `I` to a finite subset
$S \subseteq \mathscr{V}$ of EVs while preserving horizon and station power limits. -/
def restrict (I : Instance V) (S : Finset V) : Instance { i : V // i ∈ S } where
  T := I.T
  a i := I.a i.1
  d i := I.d i.1
  e i := I.e i.1
  rBar i := I.rBar i.1
  P := I.P
  rBarMin := I.rBarMin
  rBarMax := I.rBarMax
  PMin := I.PMin
  PMax := I.PMax
  a_lt_d i := I.a_lt_d i.1
  d_le_T i := I.d_le_T i.1
  e_nonneg i := I.e_nonneg i.1
  rBarMin_pos := I.rBarMin_pos
  rBarMin_le i := I.rBarMin_le i.1
  le_rBarMax i := I.le_rBarMax i.1
  PMin_nonneg := I.PMin_nonneg
  PMin_le := I.PMin_le
  le_PMax := I.le_PMax

@[simp]
theorem restrict_T (I : Instance V) (S : Finset V) : (I.restrict S).T = I.T := by rfl

@[simp]
theorem restrict_a (I : Instance V) (S : Finset V) (i : { i : V // i ∈ S }) :
    (I.restrict S).a i = I.a i.1 := by rfl

@[simp]
theorem restrict_d (I : Instance V) (S : Finset V) (i : { i : V // i ∈ S }) :
    (I.restrict S).d i = I.d i.1 := by rfl

@[simp]
theorem restrict_e (I : Instance V) (S : Finset V) (i : { i : V // i ∈ S }) :
    (I.restrict S).e i = I.e i.1 := by rfl

@[simp]
theorem restrict_rBar (I : Instance V) (S : Finset V) (i : { i : V // i ∈ S }) :
    (I.restrict S).rBar i = I.rBar i.1 := by rfl

@[simp]
theorem restrict_P (I : Instance V) (S : Finset V) (t : ℕ) :
    (I.restrict S).P t = I.P t := by rfl

@[simp]
theorem restrict_PMin (I : Instance V) (S : Finset V) :
    (I.restrict S).PMin = I.PMin := by rfl

@[simp]
theorem restrict_PMax (I : Instance V) (S : Finset V) :
    (I.restrict S).PMax = I.PMax := by rfl

@[simp]
theorem restrict_rBarMin (I : Instance V) (S : Finset V) :
    (I.restrict S).rBarMin = I.rBarMin := by rfl

@[simp]
theorem restrict_rBarMax (I : Instance V) (S : Finset V) :
    (I.restrict S).rBarMax = I.rBarMax := by rfl

@[simp]
theorem restrict_timeHorizon (I : Instance V) (S : Finset V) :
    (I.restrict S).timeHorizon = I.timeHorizon := by
  ext t
  simp

theorem restrict_remEnergy (I : Instance V) (S : Finset V) (r : V → ℕ → ℝ)
    (i : { i : V // i ∈ S }) (t : ℕ) :
    (I.restrict S).remEnergy (fun j τ ↦ r j.1 τ) i t = I.remEnergy r i.1 t := by
  simp [remEnergy_def]

theorem restrict_laxity (I : Instance V) (S : Finset V) (r : V → ℕ → ℝ)
    (i : { i : V // i ∈ S }) (t : ℕ) :
    (I.restrict S).laxity (fun j τ ↦ r j.1 τ) i t = I.laxity r i.1 t := by
  simp [laxity_eq, restrict_remEnergy]

theorem mem_restrict_activeEVs_iff [Fintype V] {I : Instance V} {S : Finset V}
    {t : ℕ} {i : { i : V // i ∈ S }} :
    i ∈ (I.restrict S).activeEVs t ↔ i.1 ∈ I.activeEVs t := by
  simp [mem_activeEVs_iff]

/-- Any feasible schedule `r` on `I` restricts to a feasible schedule on `I.restrict S`. -/
theorem restrict_isFeasibleSchedule [Fintype V] {I : Instance V} {r : V → ℕ → ℝ}
    (hf : I.IsFeasibleSchedule r) (S : Finset V) :
    (I.restrict S).IsFeasibleSchedule (fun i τ ↦ r i.1 τ) := by
  rw [isFeasibleSchedule_iff]
  have hrc := hf.rateConstrained
  have hpc := hf.powerConstrained
  have hec := hf.energyConstrained
  rw [rateConstrained_iff] at hrc
  rw [powerConstrained_iff] at hpc
  rw [energyConstrained_iff] at hec
  refine ⟨?_, ?_, ?_⟩
  · rw [rateConstrained_iff]
    exact ⟨fun i τ hai hdi ↦ hrc.1 i.1 τ hai hdi, fun i τ hna ↦ hrc.2 i.1 τ hna⟩
  · rw [powerConstrained_iff]
    intro τ hτ
    rw [restrict_timeHorizon] at hτ
    rw [restrict_P, Finset.univ_eq_attach, Finset.sum_attach S (fun x ↦ r x τ)]
    have hsum : ∑ x ∈ S, r x τ ≤ ∑ x : V, r x τ :=
      Finset.sum_le_univ_sum_of_nonneg (fun x ↦ I.rate_nonneg hf.rateConstrained x τ)
    exact le_trans hsum (hpc τ hτ)
  · rw [energyConstrained_iff]
    intro i
    rw [restrict_timeHorizon, restrict_e]
    exact hec i.1

/-- Every sub-instance `I.restrict S` of an offline-feasible instance `I` is offline feasible. -/
theorem restrict_isOfflineFeasible [Fintype V] {I : Instance V} (hI : I.IsOfflineFeasible)
    (S : Finset V) : (I.restrict S).IsOfflineFeasible := by
  rcases isOfflineFeasible_iff.mp hI with ⟨r, hr⟩
  exact isOfflineFeasible_iff.mpr ⟨fun i τ ↦ r i.1 τ, restrict_isFeasibleSchedule hr S⟩

end Restrict

end Instance

section RestrictMonotonicity

variable {V : Type*}

private theorem clampRate_sub_eq {rB rem B : ℝ} (hrB : 0 ≤ rB) (hrem : 0 ≤ rem) :
    rem - clampRate (min rB rem) (B + rem) =
      min rem (max (max (rem - rB) 0) (-B)) := by
  by_cases hB : B + rem ≤ 0
  · rw [clampRate_of_le_zero _ hB, sub_zero, min_eq_left]
    exact le_trans (by linarith) (le_max_right _ _)
  · have hBpos : 0 < B + rem := not_le.mp hB
    have hmin_nonneg : 0 ≤ min (min rB rem) (B + rem) :=
      le_min (le_min hrB hrem) hBpos.le
    rw [clampRate_def, max_eq_right hmin_nonneg]
    have hge : max (max (rem - rB) 0) (-B) ≤ rem :=
      max_le (max_le (by linarith) hrem) (by linarith)
    rw [min_eq_right hge]
    rcases le_total rB rem with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total rB (B + rem) with h2 | h2
      · rw [min_eq_left h2]
        have h3 : 0 ≤ rem - rB := by linarith
        have h4 : -B ≤ rem - rB := by linarith
        rw [max_eq_left h3, max_eq_left h4]
      · rw [min_eq_right h2]
        have h3 : rem - rB ≤ -B := by linarith
        have h4 : 0 ≤ -B := by linarith
        have h5 : max (rem - rB) 0 ≤ -B := max_le h3 h4
        rw [max_eq_right h5]
        ring
    · rw [min_eq_right h1]
      rcases le_total rem (B + rem) with h2 | h2
      · rw [min_eq_left h2]
        have h3 : rem - rB ≤ 0 := by linarith
        have h4 : -B ≤ 0 := by linarith
        rw [max_eq_right h3, max_eq_left h4]
        ring
      · rw [min_eq_right h2]
        have h3 : rem - rB ≤ 0 := by linarith
        have h4 : 0 ≤ -B := by linarith
        rw [max_eq_right h3, max_eq_right h4]
        ring

private theorem thresholdRate_mono_rem (I : Instance V) {rem₁ rem₂ : V → ℝ} {t : ℕ}
    {L : ℝ} {i : V} (hact : I.a i ≤ t ∧ t < I.d i) (h0 : 0 ≤ rem₁ i) (hle : rem₁ i ≤ rem₂ i) :
    I.thresholdRate rem₁ t L i ≤ I.thresholdRate rem₂ t L i ∧
      rem₁ i - I.thresholdRate rem₁ t L i ≤ rem₂ i - I.thresholdRate rem₂ t L i := by
  have h1 : 0 ≤ rem₂ i := le_trans h0 hle
  rw [I.thresholdRate_of_active rem₁ L hact, I.thresholdRate_of_active rem₂ L hact,
    I.stepCap_of_nonneg h0, I.stepCap_of_nonneg h1]
  have hmul : ∀ x : ℝ, I.rBar i * (L - ((I.d i : ℝ) - (t : ℝ) - x / I.rBar i) + 1) =
      I.rBar i * (L - ((I.d i : ℝ) - (t : ℝ)) + 1) + x := by
    intro x
    have hdiv : I.rBar i * (x / I.rBar i) = x := mul_div_cancel₀ x (I.rBar_ne_zero i)
    linarith
  have hB₁ : I.rBar i * (L - I.laxityOfRem rem₁ t i + 1) =
      I.rBar i * (L - ((I.d i : ℝ) - (t : ℝ)) + 1) + rem₁ i := by
    rw [I.laxityOfRem_apply, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hact.2.le))]
    exact hmul (rem₁ i)
  have hB₂ : I.rBar i * (L - I.laxityOfRem rem₂ t i + 1) =
      I.rBar i * (L - ((I.d i : ℝ) - (t : ℝ)) + 1) + rem₂ i := by
    rw [I.laxityOfRem_apply, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hact.2.le))]
    exact hmul (rem₂ i)
  rw [hB₁, hB₂]
  constructor
  · rw [clampRate_def, clampRate_def]
    exact max_le_max_left 0 (min_le_min (min_le_min_left _ hle) (by linarith))
  · rw [clampRate_sub_eq (I.rBar_nonneg i) h0, clampRate_sub_eq (I.rBar_nonneg i) h1]
    exact min_le_min hle (max_le_max_right _ (max_le_max_right _ (by linarith)))

/-- Remaining energy under `sLLF` on any restricted sub-instance `J.restrict S` never exceeds
remaining energy under `sLLF` on `J`. -/
theorem remEnergy_restrict_le [Fintype V] (J : Instance V) (S : Finset V) (τ : ℕ)
    (i : V) (hi : i ∈ S) :
    (J.restrict S).remEnergy (sLLF.run (J.restrict S)) ⟨i, hi⟩ τ ≤
      J.remEnergy (sLLF.run J) i τ := by
  classical
  let Jtilde := J.restrict S
  have hall : ∀ (k : ℕ) (x : V) (hx : x ∈ S),
      Jtilde.remEnergy (sLLF.run Jtilde) ⟨x, hx⟩ k ≤ J.remEnergy (sLLF.run J) x k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Jtilde.remEnergy_zero, J.remEnergy_zero, J.restrict_e]
    | succ k ih =>
      intro x hx
      rw [Jtilde.remEnergy_succ, J.remEnergy_succ]
      by_cases hxact : x ∈ J.activeEVs k
      · have hxact' : (⟨x, hx⟩ : {y : V // y ∈ S}) ∈ Jtilde.activeEVs k :=
          Instance.mem_restrict_activeEVs_iff.mpr hxact
        have hxact_p : J.a x ≤ k ∧ k < J.d x := Instance.mem_activeEVs_iff.mp hxact
        set LT := Jtilde.sLLFRunThreshold k
        set LJ := J.sLLFRunThreshold k
        rcases le_total LJ LT with hL | hL
        · let remT_ext : V → ℝ := fun y ↦
            if hy : y ∈ S then Jtilde.remEnergy (sLLF.run Jtilde) ⟨y, hy⟩ k else 0
          let remJ_fn : V → ℝ := fun y ↦ J.remEnergy (sLLF.run J) y k
          have hremT : remT_ext x = Jtilde.remEnergy (sLLF.run Jtilde) ⟨x, hx⟩ k := by
            dsimp only [remT_ext]
            split_ifs
            rfl
          have hT_eq : sLLF.run Jtilde ⟨x, hx⟩ k = J.thresholdRate remT_ext k LT x := by
            rw [sLLF_run_of_mem_activeEVs Jtilde hxact',
              J.thresholdRate_of_active remT_ext LT hxact_p]
            have h0T : 0 ≤ remT_ext x := by
              rw [hremT]
              exact remEnergy_sLLF_nonneg Jtilde ⟨x, hx⟩ k
            have hlaxT : J.laxityOfRem remT_ext k x =
                Jtilde.laxity (sLLF.run Jtilde) ⟨x, hx⟩ k := by
              rw [Instance.laxityOfRem_apply, Instance.laxity_eq, J.restrict_d,
                J.restrict_rBar, hremT]
            rw [J.stepCap_of_nonneg h0T, hremT, hlaxT, J.restrict_rBar]
          have hJ_eq : sLLF.run J x k = J.thresholdRate remJ_fn k LJ x := by
            rw [sLLF_run_eq_thresholdRate]
          have h0T : 0 ≤ remT_ext x := by
            rw [hremT]
            exact remEnergy_sLLF_nonneg Jtilde ⟨x, hx⟩ k
          have hle_rem : remT_ext x ≤ remJ_fn x := by
            rw [hremT]
            exact ih x hx
          have hstep1 : remT_ext x - J.thresholdRate remT_ext k LT x ≤
              remT_ext x - J.thresholdRate remT_ext k LJ x := by
            linarith [J.thresholdRate_mono remT_ext k x hL]
          have hstep2 : remT_ext x - J.thresholdRate remT_ext k LJ x ≤
              remJ_fn x - J.thresholdRate remJ_fn k LJ x :=
            (thresholdRate_mono_rem J hxact_p h0T hle_rem).2
          rw [hT_eq, hJ_eq, ← hremT]
          exact le_trans hstep1 hstep2
        · by_cases hsum : ∑ y ∈ Jtilde.activeEVs k, sLLF.run Jtilde y k < Jtilde.P k
          · have hsum_u : ∑ y : {y : V // y ∈ S}, sLLF.run Jtilde y k < Jtilde.P k := by
              rw [← Jtilde.sum_activeEVs_eq_sum_univ (sLLF_rateConstrained Jtilde) k]
              exact hsum
            have hfull := sLLF_run_eq_min_of_sum_lt_P Jtilde hsum_u hxact'
            rw [hfull, J.restrict_rBar]
            have hT_next : Jtilde.remEnergy (sLLF.run Jtilde) ⟨x, hx⟩ k -
                min (J.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) ⟨x, hx⟩ k) =
                max (Jtilde.remEnergy (sLLF.run Jtilde) ⟨x, hx⟩ k - J.rBar x) 0 := by
              rcases le_total (J.rBar x) (Jtilde.remEnergy (sLLF.run Jtilde) ⟨x, hx⟩ k)
                with hr | hr
              · rw [min_eq_left hr, max_eq_left (by linarith)]
              · rw [min_eq_right hr, sub_self, max_eq_right (by linarith)]
            rw [hT_next]
            have hJ_nonneg : 0 ≤ J.remEnergy (sLLF.run J) x k - sLLF.run J x k := by
              rw [← J.remEnergy_succ]
              exact remEnergy_sLLF_nonneg J x (k + 1)
            have hJ_rBar : sLLF.run J x k ≤ J.rBar x :=
              J.rate_le_rBar (sLLF_rateConstrained J) x k
            exact max_le (by linarith [ih x hx]) hJ_nonneg
          · have hsum_ge : Jtilde.P k ≤ ∑ y ∈ Jtilde.activeEVs k, sLLF.run Jtilde y k :=
              not_lt.mp hsum
            have hpoint : ∀ y ∈ Jtilde.activeEVs k,
                sLLF.run Jtilde y k ≤ sLLF.run J y.1 k := by
              intro y hy
              have hy_act : y.1 ∈ J.activeEVs k := Instance.mem_restrict_activeEVs_iff.mp hy
              have hy_p := Instance.mem_activeEVs_iff.mp hy_act
              let remT_ext : V → ℝ := fun z ↦
                if hz : z ∈ S then Jtilde.remEnergy (sLLF.run Jtilde) ⟨z, hz⟩ k else 0
              let remJ_fn : V → ℝ := fun z ↦ J.remEnergy (sLLF.run J) z k
              have hremT : remT_ext y.1 = Jtilde.remEnergy (sLLF.run Jtilde) y k := by
                dsimp only [remT_ext]
                split_ifs with h
                · rfl
                · exact absurd y.2 h
              have hT_y : sLLF.run Jtilde y k = J.thresholdRate remT_ext k LT y.1 := by
                rw [sLLF_run_of_mem_activeEVs Jtilde hy,
                  J.thresholdRate_of_active remT_ext LT hy_p]
                have h0T : 0 ≤ remT_ext y.1 := by
                  rw [hremT]
                  exact remEnergy_sLLF_nonneg Jtilde y k
                have hlaxT : J.laxityOfRem remT_ext k y.1 =
                    Jtilde.laxity (sLLF.run Jtilde) y k := by
                  rw [Instance.laxityOfRem_apply, Instance.laxity_eq, J.restrict_d,
                    J.restrict_rBar, hremT]
                rw [J.stepCap_of_nonneg h0T, hremT, hlaxT, J.restrict_rBar]
              have hJ_y : sLLF.run J y.1 k = J.thresholdRate remJ_fn k LJ y.1 := by
                rw [sLLF_run_eq_thresholdRate]
              have h0T : 0 ≤ remT_ext y.1 := by
                rw [hremT]
                exact remEnergy_sLLF_nonneg Jtilde y k
              have hle_rem : remT_ext y.1 ≤ remJ_fn y.1 := by
                rw [hremT]
                exact ih y.1 y.2
              rw [hT_y, hJ_y]
              exact le_trans (J.thresholdRate_mono remT_ext k y.1 hL)
                (thresholdRate_mono_rem J hy_p h0T hle_rem).1
            have hsum_le_sub :
                ∑ y ∈ Jtilde.activeEVs k, sLLF.run Jtilde y k ≤
                  ∑ y ∈ Jtilde.activeEVs k, sLLF.run J y.1 k :=
              Finset.sum_le_sum hpoint
            have hsub_le_J :
                ∑ y ∈ Jtilde.activeEVs k, sLLF.run J y.1 k ≤
                  ∑ z ∈ J.activeEVs k, sLLF.run J z k := by
              have hinj : ∀ y₁ ∈ Jtilde.activeEVs k, ∀ y₂ ∈ Jtilde.activeEVs k,
                  y₁.1 = y₂.1 → y₁ = y₂ := fun _ _ _ _ h ↦ Subtype.ext h
              have himg : (Jtilde.activeEVs k).image Subtype.val ⊆ J.activeEVs k := by
                intro z hz
                rw [Finset.mem_image] at hz
                rcases hz with ⟨y, hy, rfl⟩
                exact Instance.mem_restrict_activeEVs_iff.mp hy
              have himg_sum : ∑ y ∈ Jtilde.activeEVs k, sLLF.run J y.1 k =
                  ∑ z ∈ (Jtilde.activeEVs k).image Subtype.val, sLLF.run J z k :=
                (Finset.sum_image (f := fun z ↦ sLLF.run J z k) hinj).symm
              rw [himg_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg himg
                (fun z _ _ ↦ J.rate_nonneg (sLLF_rateConstrained J) z k)
            have hJ_le_P : ∑ z ∈ J.activeEVs k, sLLF.run J z k ≤ J.P k := by
              rw [sum_activeEVs_sLLF_run]
              exact min_le_left _ _
            have heq_sums :
                ∑ y ∈ Jtilde.activeEVs k, sLLF.run Jtilde y k =
                  ∑ y ∈ Jtilde.activeEVs k, sLLF.run J y.1 k := by
              rw [J.restrict_P] at hsum_ge
              linarith
            have hrate_eq : sLLF.run Jtilde ⟨x, hx⟩ k = sLLF.run J x k :=
              (Finset.sum_eq_sum_iff_of_le hpoint).mp heq_sums ⟨x, hx⟩ hxact'
            rw [hrate_eq]
            linarith [ih x hx]
      · have hxact' : (⟨x, hx⟩ : {y : V // y ∈ S}) ∉ Jtilde.activeEVs k := by
          rw [Instance.mem_restrict_activeEVs_iff]
          exact hxact
        rw [sLLF_run_of_not_mem_activeEVs J hxact,
          sLLF_run_of_not_mem_activeEVs Jtilde hxact', sub_zero, sub_zero]
        exact ih x hx
  exact hall τ i hi

/-- Witness invariant for strict deficit on $\tilde{\mathscr{V}}$: if an EV
$i \in \tilde{\mathscr{V}}(t)$ has strictly smaller remaining energy at time $\tau \le t$ in the
restricted sub-instance than in `J`, then some $s \in \mathscr{S}_2(t)$ has arrived by $\tau$
with $\ell_s(\tau) \le \ell_i(\tau)$ along `sLLF.run J`. -/
theorem remEnergy_restrict_lt_witness [Fintype V] [DecidableEq V] (J : Instance V)
    (t : ℕ) (τ : ℕ) (hτ : τ ≤ t) (i : V) (hi : i ∈ J.infeasVtilde t)
    (hlt : (J.restrict (J.infeasVtilde t)).remEnergy
        (sLLF.run (J.restrict (J.infeasVtilde t))) ⟨i, hi⟩ τ <
      J.remEnergy (sLLF.run J) i τ) :
    ∃ s ∈ J.infeasS2 t, J.a s ≤ τ ∧
      J.laxity (sLLF.run J) s τ ≤ J.laxity (sLLF.run J) i τ := by
  let Jtilde := J.restrict (J.infeasVtilde t)
  revert hlt
  induction τ generalizing i with
  | zero =>
    intro hlt
    exfalso
    rw [Jtilde.remEnergy_zero, J.remEnergy_zero, J.restrict_e] at hlt
    exact lt_irrefl _ hlt
  | succ τ ih =>
    intro hlt
    have hτ_lt : τ < t := hτ
    have hτ_le : τ ≤ t := hτ_lt.le
    by_cases hprev : Jtilde.remEnergy (sLLF.run Jtilde) ⟨i, hi⟩ τ <
        J.remEnergy (sLLF.run J) i τ
    · rcases ih hτ_le i hi hprev with ⟨s, hsS2, has, hlax⟩
      refine ⟨s, hsS2, le_trans has (Nat.le_succ τ), ?_⟩
      by_contra hflip
      have hflip' : J.laxity (sLLF.run J) i (τ + 1) < J.laxity (sLLF.run J) s (τ + 1) :=
        not_le.mp hflip
      have hai : J.a i ≤ τ := by
        by_contra hnai
        have h1 : Jtilde.remEnergy (sLLF.run Jtilde) ⟨i, hi⟩ τ = Jtilde.e ⟨i, hi⟩ :=
          Jtilde.remEnergy_eq_e_of_le_a (sLLF_rateConstrained Jtilde) (not_le.mp hnai).le
        have h2 : J.remEnergy (sLLF.run J) i τ = J.e i :=
          J.remEnergy_eq_e_of_le_a (sLLF_rateConstrained J) (not_le.mp hnai).le
        rw [h1, h2, J.restrict_e] at hprev
        exact lt_irrefl _ hprev
      rcases lemma_flip_conditions J has hai hlax hflip' with
        ⟨hds, _⟩ | ⟨_, _, hrem_zero, _⟩
      · have hds_gt : t < J.d s := (Instance.mem_infeasS2_iff.mp hsS2).2.2
        omega
      · have hnonneg : 0 ≤ Jtilde.remEnergy (sLLF.run Jtilde) ⟨i, hi⟩ (τ + 1) :=
          remEnergy_sLLF_nonneg Jtilde ⟨i, hi⟩ (τ + 1)
        linarith
    · have hle_prev : Jtilde.remEnergy (sLLF.run Jtilde) ⟨i, hi⟩ τ ≤
          J.remEnergy (sLLF.run J) i τ :=
        remEnergy_restrict_le J (J.infeasVtilde t) τ i hi
      have heq_prev : Jtilde.remEnergy (sLLF.run Jtilde) ⟨i, hi⟩ τ =
          J.remEnergy (sLLF.run J) i τ :=
        le_antisymm hle_prev (not_lt.mp hprev)
      have hrate_lt : sLLF.run J i τ < sLLF.run Jtilde ⟨i, hi⟩ τ := by
        rw [Jtilde.remEnergy_succ, J.remEnergy_succ, heq_prev] at hlt
        linarith
      have hi_act' : (⟨i, hi⟩ : {y : V // y ∈ J.infeasVtilde t}) ∈ Jtilde.activeEVs τ := by
        by_contra hna
        have h0 := sLLF_run_of_not_mem_activeEVs Jtilde hna
        have hnonneg := J.rate_nonneg (sLLF_rateConstrained J) i τ
        linarith
      have hi_act : i ∈ J.activeEVs τ := Instance.mem_restrict_activeEVs_iff.mp hi_act'
      have hi_lt_min : sLLF.run J i τ < min (J.rBar i) (J.remEnergy (sLLF.run J) i τ) := by
        have hcap := sLLF_rate_le_min Jtilde ⟨i, hi⟩ τ
        rw [J.restrict_rBar, heq_prev] at hcap
        exact lt_of_lt_of_le hrate_lt hcap
      have hLJ_le_i : J.sLLFRunThreshold τ ≤ J.laxity (sLLF.run J) i (τ + 1) :=
        sLLF_threshold_le_laxity_succ_of_lt_min J hi_act hi_lt_min
      have hLJ_lt_LT : J.sLLFRunThreshold τ < Jtilde.sLLFRunThreshold τ := by
        by_contra hge
        have hL_le : Jtilde.sLLFRunThreshold τ ≤ J.sLLFRunThreshold τ := not_lt.mp hge
        have hT_eq : sLLF.run Jtilde ⟨i, hi⟩ τ =
            clampRate (min (J.rBar i) (J.remEnergy (sLLF.run J) i τ))
              (J.rBar i * (Jtilde.sLLFRunThreshold τ - J.laxity (sLLF.run J) i τ + 1)) := by
          rw [sLLF_run_of_mem_activeEVs Jtilde hi_act', Jtilde.laxity_eq, J.restrict_rBar,
            J.restrict_d, heq_prev, ← J.laxity_eq]
        have hJ_eq : sLLF.run J i τ =
            clampRate (min (J.rBar i) (J.remEnergy (sLLF.run J) i τ))
              (J.rBar i * (J.sLLFRunThreshold τ - J.laxity (sLLF.run J) i τ + 1)) :=
          sLLF_run_of_mem_activeEVs J hi_act
        have hle_rate : sLLF.run Jtilde ⟨i, hi⟩ τ ≤ sLLF.run J i τ := by
          rw [hT_eq, hJ_eq]
          exact clampRate_mono _ (mul_le_mul_of_nonneg_left (by linarith) (J.rBar_nonneg i))
        linarith
      have hsumJ_eq_P : ∑ z ∈ J.activeEVs τ, sLLF.run J z τ = J.P τ := by
        by_contra hneP
        have hleP : ∑ z ∈ J.activeEVs τ, sLLF.run J z τ ≤ J.P τ := by
          rw [sum_activeEVs_sLLF_run]
          exact min_le_left _ _
        have hltP : ∑ z ∈ J.activeEVs τ, sLLF.run J z τ < J.P τ :=
          lt_of_le_of_ne hleP hneP
        rw [J.sum_activeEVs_eq_sum_univ (sLLF_rateConstrained J) τ] at hltP
        have hfull := sLLF_run_eq_min_of_sum_lt_P J hltP hi_act
        linarith
      by_cases hS2_pos :
          ∃ s ∈ J.activeEVs τ, s ∉ J.infeasVtilde t ∧ 0 < sLLF.run J s τ
      · rcases hS2_pos with ⟨s, hs_act, hs_notV, hs_pos⟩
        have hs_arr : s ∈ J.arrivedEVs t :=
          J.arrivedEVs_mono hτ_le (J.activeEVs_subset_arrivedEVs τ hs_act)
        rw [← J.infeasVtilde_union_infeasS2 t, Finset.mem_union] at hs_arr
        have hsS2 : s ∈ J.infeasS2 t := hs_arr.resolve_left hs_notV
        have hs_le_LJ : J.laxity (sLLF.run J) s (τ + 1) ≤ J.sLLFRunThreshold τ :=
          sLLF_laxity_succ_le_threshold_of_pos J hs_act hs_pos
        exact ⟨s, hsS2, le_trans (Instance.mem_activeEVs_iff.mp hs_act).1 (Nat.le_succ τ),
          le_trans hs_le_LJ hLJ_le_i⟩
      · push Not at hS2_pos
        have hS2_zero : ∀ z ∈ J.activeEVs τ, z ∉ J.infeasVtilde t → sLLF.run J z τ = 0 := by
          intro z hz hnz
          exact le_antisymm (hS2_pos z hz hnz) (J.rate_nonneg (sLLF_rateConstrained J) z τ)
        have hsum_J_sub : ∑ y ∈ Jtilde.activeEVs τ, sLLF.run J y.1 τ = J.P τ := by
          have hinj : ∀ y₁ ∈ Jtilde.activeEVs τ, ∀ y₂ ∈ Jtilde.activeEVs τ,
              y₁.1 = y₂.1 → y₁ = y₂ := fun _ _ _ _ h ↦ Subtype.ext h
          have himg : (Jtilde.activeEVs τ).image Subtype.val ⊆ J.activeEVs τ := by
            intro z hz
            rw [Finset.mem_image] at hz
            rcases hz with ⟨y, hy, rfl⟩
            exact Instance.mem_restrict_activeEVs_iff.mp hy
          have himg_sum : ∑ y ∈ Jtilde.activeEVs τ, sLLF.run J y.1 τ =
              ∑ z ∈ (Jtilde.activeEVs τ).image Subtype.val, sLLF.run J z τ :=
            (Finset.sum_image (f := fun z ↦ sLLF.run J z τ) hinj).symm
          rw [himg_sum, ← hsumJ_eq_P]
          refine Finset.sum_subset himg fun z hz hnz ↦ ?_
          apply hS2_zero z hz
          intro hzV
          apply hnz
          rw [Finset.mem_image]
          exact ⟨⟨z, hzV⟩, Instance.mem_restrict_activeEVs_iff.mpr hz, rfl⟩
        have hsum_T_le_J :
            ∑ y ∈ Jtilde.activeEVs τ, sLLF.run Jtilde y τ ≤
              ∑ y ∈ Jtilde.activeEVs τ, sLLF.run J y.1 τ := by
          rw [hsum_J_sub, sum_activeEVs_sLLF_run, J.restrict_P]
          exact min_le_left _ _
        have hex_k : ∃ k ∈ Jtilde.activeEVs τ,
            sLLF.run Jtilde k τ < sLLF.run J k.1 τ := by
          by_contra hno
          push Not at hno
          have heq_sub :
              ∑ y ∈ Jtilde.activeEVs τ, sLLF.run Jtilde y τ =
                ∑ y ∈ Jtilde.activeEVs τ, sLLF.run J y.1 τ :=
            le_antisymm hsum_T_le_J (Finset.sum_le_sum hno)
          have hrate_eq :=
            (Finset.sum_eq_sum_iff_of_le hno).mp heq_sub.symm ⟨i, hi⟩ hi_act'
          linarith
        rcases hex_k with ⟨k, hk_act', hk_rate_lt⟩
        have hk_act : k.1 ∈ J.activeEVs τ := Instance.mem_restrict_activeEVs_iff.mp hk_act'
        have hk_pos : 0 < sLLF.run J k.1 τ :=
          lt_of_le_of_lt (Jtilde.rate_nonneg (sLLF_rateConstrained Jtilde) k τ) hk_rate_lt
        have hk_le_LJ : J.laxity (sLLF.run J) k.1 (τ + 1) ≤ J.sLLFRunThreshold τ :=
          sLLF_laxity_succ_le_threshold_of_pos J hk_act hk_pos
        have hk_rem_lt : Jtilde.remEnergy (sLLF.run Jtilde) k τ <
            J.remEnergy (sLLF.run J) k.1 τ := by
          have hk_le := remEnergy_restrict_le J (J.infeasVtilde t) τ k.1 k.2
          refine lt_of_le_of_ne hk_le ?_
          intro hk_eq
          have hT_k : sLLF.run Jtilde k τ =
              clampRate (min (J.rBar k.1) (J.remEnergy (sLLF.run J) k.1 τ))
                (J.rBar k.1 * (Jtilde.sLLFRunThreshold τ -
                  J.laxity (sLLF.run J) k.1 τ + 1)) := by
            rw [sLLF_run_of_mem_activeEVs Jtilde hk_act', Jtilde.laxity_eq, J.restrict_rBar,
              J.restrict_d, hk_eq, ← J.laxity_eq]
          have hJ_k : sLLF.run J k.1 τ =
              clampRate (min (J.rBar k.1) (J.remEnergy (sLLF.run J) k.1 τ))
                (J.rBar k.1 * (J.sLLFRunThreshold τ - J.laxity (sLLF.run J) k.1 τ + 1)) :=
            sLLF_run_of_mem_activeEVs J hk_act
          have hle_k : sLLF.run J k.1 τ ≤ sLLF.run Jtilde k τ := by
            rw [hJ_k, hT_k]
            exact clampRate_mono _
              (mul_le_mul_of_nonneg_left (by linarith) (J.rBar_nonneg k.1))
          linarith
        rcases ih hτ_le k.1 k.2 hk_rem_lt with ⟨s, hsS2, has, hlax_sk⟩
        have hs_le_LJ : J.laxity (sLLF.run J) s (τ + 1) ≤ J.sLLFRunThreshold τ := by
          have hsd : τ < J.d s := lt_trans hτ_lt (Instance.mem_infeasS2_iff.mp hsS2).2.2
          by_cases hrs0 : sLLF.run J s τ = 0
          · have hs_upd : J.laxity (sLLF.run J) s (τ + 1) =
                J.laxity (sLLF.run J) s τ - 1 := by
              rw [J.laxity_updates_of_rate_zero (sLLF.run J) s τ hrs0,
                ite_eq_left_iff.mpr (fun h ↦ absurd hsd h)]
            have hk_lb : J.laxity (sLLF.run J) k.1 τ - 1 ≤
                J.laxity (sLLF.run J) k.1 (τ + 1) :=
              J.laxity_sub_one_le_laxity_succ (sLLF_rateConstrained J) k.1 τ
            linarith
          · have hs_pos : 0 < sLLF.run J s τ :=
              lt_of_le_of_ne (J.rate_nonneg (sLLF_rateConstrained J) s τ) (Ne.symm hrs0)
            have hs_act : s ∈ J.activeEVs τ := Instance.mem_activeEVs_iff.mpr ⟨has, hsd⟩
            exact sLLF_laxity_succ_le_threshold_of_pos J hs_act hs_pos
        exact ⟨s, hsS2, le_trans has (Nat.le_succ τ), le_trans hs_le_LJ hLJ_le_i⟩

end RestrictMonotonicity

section Corollary4

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every EV $j \in \mathscr{F}(t)$ and $\tau \le t$, remaining energy in the restricted
sub-instance matches remaining energy in `J`. -/
theorem remEnergy_restrict_eq_of_mem_F (J : Instance V) {t τ : ℕ} (hτ : τ ≤ t) {j : V}
    (hj : j ∈ J.infeasF t) :
    (J.restrict (J.infeasVtilde t)).remEnergy (sLLF.run (J.restrict (J.infeasVtilde t)))
        ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ τ =
      J.remEnergy (sLLF.run J) j τ := by
  let Jtilde := J.restrict (J.infeasVtilde t)
  have hjV : j ∈ J.infeasVtilde t := J.infeasF_subset_infeasVtilde t hj
  refine le_antisymm (remEnergy_restrict_le J (J.infeasVtilde t) τ j hjV) ?_
  by_contra hlt
  have hlt' : Jtilde.remEnergy (sLLF.run Jtilde) ⟨j, hjV⟩ τ <
      J.remEnergy (sLLF.run J) j τ := not_le.mp hlt
  rcases remEnergy_restrict_lt_witness J t τ hτ j hjV hlt' with ⟨s, hsS2, has, hlax⟩
  have haj : J.a j ≤ τ := by
    by_contra hnaj
    have h1 : Jtilde.remEnergy (sLLF.run Jtilde) ⟨j, hjV⟩ τ = Jtilde.e ⟨j, hjV⟩ :=
      Jtilde.remEnergy_eq_e_of_le_a (sLLF_rateConstrained Jtilde) (not_le.mp hnaj).le
    have h2 : J.remEnergy (sLLF.run J) j τ = J.e j :=
      J.remEnergy_eq_e_of_le_a (sLLF_rateConstrained J) (not_le.mp hnaj).le
    rw [h1, h2, J.restrict_e] at hlt'
    exact lt_irrefl _ hlt'
  have hlt_lax := lemma_laxre J hsS2 hj (max_le has haj) hτ
  linarith

/-- **Corollary 4** (`corollary:equ`): Regardless of whether `sLLF` is executed on `J` or on
`J.restrict (J.infeasVtilde t)`, every EV $j \in \mathscr{F}(t)$ receives the exact same charging
rate at all times $\tau < t$. -/
theorem corollary_equ (J : Instance V) {t τ : ℕ} (hτ : τ < t) {j : V}
    (hj : j ∈ J.infeasF t) :
    sLLF.run J j τ =
      sLLF.run (J.restrict (J.infeasVtilde t)) ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ τ := by
  let Jtilde := J.restrict (J.infeasVtilde t)
  have h0 := remEnergy_restrict_eq_of_mem_F J hτ.le hj
  have h1 := remEnergy_restrict_eq_of_mem_F J hτ hj
  have hsub1 : J.remEnergy (sLLF.run J) j τ - J.remEnergy (sLLF.run J) j (τ + 1) =
      sLLF.run J j τ := by
    rw [J.remEnergy_succ]
    ring
  have hsub2 : Jtilde.remEnergy (sLLF.run Jtilde) ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ τ -
      Jtilde.remEnergy (sLLF.run Jtilde) ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ (τ + 1) =
      sLLF.run Jtilde ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ τ := by
    rw [Jtilde.remEnergy_succ]
    ring
  rw [← hsub1, ← hsub2, h0, h1]

/-- Every EV in $\mathscr{S}_1(t)$ also finishes charging by time $t$ in the restricted
sub-instance `J.restrict (J.infeasVtilde t)`. -/
theorem remEnergy_restrict_eq_zero_of_mem_S1 (J : Instance V) {t : ℕ} {k : V}
    (hk : k ∈ J.infeasS1 t) :
    (J.restrict (J.infeasVtilde t)).remEnergy (sLLF.run (J.restrict (J.infeasVtilde t)))
      ⟨k, J.infeasS1_subset_infeasVtilde t hk⟩ t = 0 := by
  let Jtilde := J.restrict (J.infeasVtilde t)
  have hnonneg : 0 ≤ Jtilde.remEnergy (sLLF.run Jtilde)
      ⟨k, J.infeasS1_subset_infeasVtilde t hk⟩ t :=
    remEnergy_sLLF_nonneg Jtilde _ t
  have hle : Jtilde.remEnergy (sLLF.run Jtilde) ⟨k, J.infeasS1_subset_infeasVtilde t hk⟩ t ≤
      J.remEnergy (sLLF.run J) k t :=
    remEnergy_restrict_le J (J.infeasVtilde t) t k (J.infeasS1_subset_infeasVtilde t hk)
  have h0 : J.remEnergy (sLLF.run J) k t = 0 := J.remEnergy_eq_zero_of_mem_infeasS1 hk
  linarith

/-- In the restricted sub-instance on $\tilde{\mathscr{V}}(t)$, every EV $j \in \mathscr{F}(t)$
still has strictly negative laxity at time $t$. -/
theorem laxity_restrict_lt_zero_of_mem_F (J : Instance V) {t : ℕ} {j : V}
    (hj : j ∈ J.infeasF t) :
    (J.restrict (J.infeasVtilde t)).laxity (sLLF.run (J.restrict (J.infeasVtilde t)))
      ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ t < 0 := by
  let Jtilde := J.restrict (J.infeasVtilde t)
  have hrem := remEnergy_restrict_eq_of_mem_F J le_rfl hj
  have hlax : Jtilde.laxity (sLLF.run Jtilde) ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ t =
      J.laxity (sLLF.run J) j t := by
    rw [Jtilde.laxity_eq, J.laxity_eq, J.restrict_d, J.restrict_rBar, hrem]
  rw [hlax]
  exact (Instance.mem_infeasF_iff.mp hj).2

/-- When `sLLF` is infeasible on `J`, it is also infeasible on the restricted sub-instance
`J.restrict (J.infeasVtilde (J.earliestNegTime hn))`. -/
theorem not_sLLF_isFeasibleOn_restrict {I J : Instance V} (hI : I.IsOfflineFeasible)
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) (hn : ¬ sLLF.IsFeasibleOn J) :
    ¬ sLLF.IsFeasibleOn (J.restrict (J.infeasVtilde (J.earliestNegTime hn))) := by
  set t := J.earliestNegTime hn
  rcases Instance.infeasF_nonempty (I := I) (J := J) hI ha hd he hrBar hn with ⟨j, hj⟩
  rw [sLLF_isFeasibleOn_iff_laxity_nonneg]
  push Not
  refine ⟨⟨j, J.infeasF_subset_infeasVtilde t hj⟩, t, ?_, ?_⟩
  · rw [Instance.restrict_timeHorizon, Instance.mem_timeHorizon_iff]
    exact J.earliestNegTime_le_T hn
  · exact laxity_restrict_lt_zero_of_mem_F J hj

end Corollary4

section EnergyInequalities

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem energySupplied_singleton_zero_pred {I : Instance V} (r : V → ℕ → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (i : V) :
    energySupplied r {i} 0 (t - 1) = I.e i - I.remEnergy r i t := by
  have hrange : Finset.Icc 0 (t - 1) = Finset.range t := by
    ext τ
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [energySupplied_singleton, hrange, I.remEnergy_def]
  ring

omit [Fintype V] in
private theorem energySupplied_singleton_zero_self {I : Instance V} (r : V → ℕ → ℝ)
    (t : ℕ) (i : V) :
    energySupplied r {i} 0 t = I.e i - I.remEnergy r i (t + 1) := by
  rw [I.remEnergy_succ_eq_sub_energySupplied]
  ring

private theorem remEnergy_star_lt_remEnergy_restrict_at_t {I J : Instance V}
    (hd : J.d = I.d) (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) [DecidableEq V] {t : ℕ} {j : V}
    (hj : j ∈ J.infeasF t) :
    I.remEnergy rStar j t <
      (J.restrict (J.infeasVtilde t)).remEnergy
        (sLLF.run (J.restrict (J.infeasVtilde t)))
        ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ t := by
  rw [remEnergy_restrict_eq_of_mem_F J le_rfl hj]
  have hlt : J.laxity (sLLF.run J) j t < 0 := (Instance.mem_infeasF_iff.mp hj).2
  rw [J.laxity_eq] at hlt
  have hJ_gt : max ((J.d j : ℝ) - (t : ℝ)) 0 * J.rBar j < J.remEnergy (sLLF.run J) j t :=
    (lt_div_iff₀ (J.rBar_pos j)).mp (by linarith)
  have hlax_star : 0 ≤ I.laxity rStar j t :=
    I.laxity_nonneg_of_isFeasibleSchedule hrStar j t
  rw [I.laxity_eq] at hlax_star
  have hstar_le : I.remEnergy rStar j t ≤ max ((I.d j : ℝ) - (t : ℝ)) 0 * I.rBar j :=
    (div_le_iff₀ (I.rBar_pos j)).mp (by linarith)
  have hmul_le : max ((I.d j : ℝ) - (t : ℝ)) 0 * I.rBar j ≤
      max ((J.d j : ℝ) - (t : ℝ)) 0 * J.rBar j := by
    rw [hd]
    exact mul_le_mul_of_nonneg_left (hrBar j) (le_max_right _ _)
  exact lt_of_le_of_lt (le_trans hstar_le hmul_le) hJ_gt

private theorem remEnergy_star_lt_remEnergy_restrict_at_succ {I J : Instance V}
    (hd : J.d = I.d) (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) [DecidableEq V] {t : ℕ} {j : V}
    (hj : j ∈ J.infeasF t) :
    I.remEnergy rStar j (t + 1) <
      (J.restrict (J.infeasVtilde t)).remEnergy
        (sLLF.run (J.restrict (J.infeasVtilde t)))
        ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ (t + 1) := by
  let Jtilde := J.restrict (J.infeasVtilde t)
  have hrem_eq := remEnergy_restrict_eq_of_mem_F J le_rfl hj
  by_cases hdt : J.d j ≤ t
  · have hdtI : I.d j ≤ t := by rw [← hd]; exact hdt
    have hstar_r0 : rStar j t = 0 := I.rate_eq_zero_of_d_le hrStar.rateConstrained hdtI
    have hT_r0 : sLLF.run Jtilde ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ t = 0 :=
      Jtilde.rate_eq_zero_of_d_le (sLLF_rateConstrained Jtilde) hdt
    rw [I.remEnergy_succ, Jtilde.remEnergy_succ, hstar_r0, hT_r0, sub_zero, sub_zero]
    exact remEnergy_star_lt_remEnergy_restrict_at_t hd hrBar hrStar hj
  · have htd : t < J.d j := not_le.mp hdt
    have htd_succ : t + 1 ≤ J.d j := htd
    have htdI_succ : t + 1 ≤ I.d j := by rw [← hd]; exact htd_succ
    have hlt_J : J.laxity (sLLF.run J) j t < 0 := (Instance.mem_infeasF_iff.mp hj).2
    rw [J.laxity_of_lt_d (sLLF.run J) j htd] at hlt_J
    have hremT_gt : ((J.d j : ℝ) - (t : ℝ)) * J.rBar j <
        Jtilde.remEnergy (sLLF.run Jtilde) ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ t := by
      rw [hrem_eq]
      exact (lt_div_iff₀ (J.rBar_pos j)).mp (by linarith)
    have hrate_le : sLLF.run Jtilde ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ t ≤ J.rBar j :=
      Jtilde.rate_le_rBar (sLLF_rateConstrained Jtilde) _ t
    have hremT_succ_gt : ((J.d j : ℝ) - ((t + 1 : ℕ) : ℝ)) * J.rBar j <
        Jtilde.remEnergy (sLLF.run Jtilde)
          ⟨j, J.infeasF_subset_infeasVtilde t hj⟩ (t + 1) := by
      rw [Jtilde.remEnergy_succ, Nat.cast_add, Nat.cast_one]
      have : ((J.d j : ℝ) - ((t : ℝ) + 1)) * J.rBar j =
          ((J.d j : ℝ) - (t : ℝ)) * J.rBar j - J.rBar j := by ring
      linarith
    have hlax_star : 0 ≤ I.laxity rStar j (t + 1) :=
      I.laxity_nonneg_of_isFeasibleSchedule hrStar j (t + 1)
    rw [I.laxity_of_le_d rStar j htdI_succ] at hlax_star
    have hstar_le : I.remEnergy rStar j (t + 1) ≤
        ((I.d j : ℝ) - ((t + 1 : ℕ) : ℝ)) * I.rBar j :=
      (div_le_iff₀ (I.rBar_pos j)).mp (by linarith)
    have hmul_le : ((I.d j : ℝ) - ((t + 1 : ℕ) : ℝ)) * I.rBar j ≤
        ((J.d j : ℝ) - ((t + 1 : ℕ) : ℝ)) * J.rBar j := by
      rw [hd]
      exact mul_le_mul_of_nonneg_left (hrBar j)
        (sub_nonneg.mpr (Nat.cast_le.mpr htdI_succ))
    exact lt_of_le_of_lt (le_trans hstar_le hmul_le) hremT_succ_gt

private theorem energySupplied_restrict_term_le_pred {I J : Instance V} [DecidableEq V]
    (hd : J.d = I.d) (he : J.e = I.e) (hrBar : ∀ i, I.rBar i ≤ J.rBar i)
    {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J)
    (i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) }) :
    (∑ τ ∈ Finset.Icc 0 (J.earliestNegTime hn - 1),
        sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))) i τ) ≤
      ∑ τ ∈ Finset.Icc 0 (J.earliestNegTime hn - 1), rStar i.1 τ := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  let t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  change (∑ τ ∈ Finset.Icc 0 (t - 1), sLLF.run Jtilde i τ) ≤
    ∑ τ ∈ Finset.Icc 0 (t - 1), rStar i.1 τ
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  have hsT := energySupplied_singleton_zero_pred (I := Jtilde) (sLLF.run Jtilde) ht1 i
  have hsS := energySupplied_singleton_zero_pred (I := I) rStar ht1 i.1
  rw [energySupplied_singleton] at hsT hsS
  rw [hsT, hsS, J.restrict_e, he]
  rcases Instance.mem_infeasVtilde_iff.mp i.2 with ⟨hai, hiF | hiS1⟩
  · have hiF' : i.1 ∈ J.infeasF t := Instance.mem_infeasF_iff.mpr ⟨hai, hiF⟩
    exact (sub_le_sub_iff_left _).mpr
      (remEnergy_star_lt_remEnergy_restrict_at_t hd hrBar hrStar hiF').le
  · have hiS1' : i.1 ∈ J.infeasS1 t := Instance.mem_infeasS1_iff.mpr ⟨hai, hiS1⟩
    have hdk : I.d i.1 ≤ t := by
      rw [← hd]
      exact hiS1.2
    rw [remEnergy_restrict_eq_zero_of_mem_S1 J hiS1',
      I.remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule hrStar hdk]

private theorem energySupplied_restrict_term_le_self {I J : Instance V} [DecidableEq V]
    (hd : J.d = I.d) (he : J.e = I.e) (hrBar : ∀ i, I.rBar i ≤ J.rBar i)
    {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J)
    (i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) }) :
    (∑ τ ∈ Finset.Icc 0 (J.earliestNegTime hn),
        sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))) i τ) ≤
      ∑ τ ∈ Finset.Icc 0 (J.earliestNegTime hn), rStar i.1 τ := by
  let t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  change (∑ τ ∈ Finset.Icc 0 t, sLLF.run Jtilde i τ) ≤ ∑ τ ∈ Finset.Icc 0 t, rStar i.1 τ
  have hsT := energySupplied_singleton_zero_self (I := Jtilde) (sLLF.run Jtilde) t i
  have hsS := energySupplied_singleton_zero_self (I := I) rStar t i.1
  rw [energySupplied_singleton] at hsT hsS
  rw [hsT, hsS, J.restrict_e, he]
  rcases Instance.mem_infeasVtilde_iff.mp i.2 with ⟨hai, hiF | hiS1⟩
  · have hiF' : i.1 ∈ J.infeasF t := Instance.mem_infeasF_iff.mpr ⟨hai, hiF⟩
    exact (sub_le_sub_iff_left _).mpr
      (remEnergy_star_lt_remEnergy_restrict_at_succ hd hrBar hrStar hiF').le
  · have hiS1' : i.1 ∈ J.infeasS1 t := Instance.mem_infeasS1_iff.mpr ⟨hai, hiS1⟩
    have hdk : I.d i.1 ≤ t := by
      rw [← hd]
      exact hiS1.2
    have hdk_succ : I.d i.1 ≤ t + 1 := le_trans hdk (Nat.le_succ t)
    have hT_r0 : sLLF.run Jtilde i t = 0 :=
      Jtilde.rate_eq_zero_of_d_le (sLLF_rateConstrained Jtilde)
        (by rw [J.restrict_d, hd]; exact hdk)
    have hremT : Jtilde.remEnergy (sLLF.run Jtilde) i (t + 1) = 0 := by
      rw [Jtilde.remEnergy_succ, remEnergy_restrict_eq_zero_of_mem_S1 J hiS1', hT_r0, sub_zero]
    rw [hremT, I.remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule hrStar hdk_succ]

/-- Equation `(18)`: on $\mathscr{S}_1(t_-)$, `sLLF.run J` supplies the exact same energy as any
offline feasible schedule `rStar` over $[0, t_- - 1]$. -/
theorem energySupplied_S1_eq {I J : Instance V} (hI : I.IsOfflineFeasible)
    (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run J) (J.infeasS1 (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) =
      energySupplied rStar (J.infeasS1 (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) := by
  set t := J.earliestNegTime hn
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hdk : I.d k ≤ t := by
    rw [← hd]
    exact (Instance.mem_infeasS1_iff.mp hk).2.2
  have hsJ := energySupplied_singleton_zero_pred (I := J) (sLLF.run J) ht1 k
  have hsS := energySupplied_singleton_zero_pred (I := I) rStar ht1 k
  rw [energySupplied_singleton] at hsJ hsS
  rw [hsJ, hsS, J.remEnergy_eq_zero_of_mem_infeasS1 hk,
    I.remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule hrStar hdk, he]

/-- Equation `(19)`: on $\mathscr{F}(t_-)$, `sLLF.run J` supplies strictly less energy than any
offline feasible schedule `rStar` over $[0, t_- - 1]$. -/
theorem energySupplied_F_lt {I J : Instance V}
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run J) (J.infeasF (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) <
      energySupplied rStar (J.infeasF (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) := by
  classical
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  set t := J.earliestNegTime hn
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  have hne : (J.infeasF t).Nonempty :=
    Instance.infeasF_nonempty (I := I) (J := J) hI ha hd he hrBar hn
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
  have hrem_eq := remEnergy_restrict_eq_of_mem_F J le_rfl hj
  have hrem_lt := remEnergy_star_lt_remEnergy_restrict_at_t hd hrBar hrStar hj
  rw [hrem_eq] at hrem_lt
  have hsJ := energySupplied_singleton_zero_pred (I := J) (sLLF.run J) ht1 j
  have hsS := energySupplied_singleton_zero_pred (I := I) rStar ht1 j
  rw [energySupplied_singleton] at hsJ hsS
  rw [hsJ, hsS, he]
  linarith

/-- Equation `(20)`: on $\tilde{\mathscr{V}}(t_-)$, `sLLF.run J` supplies strictly less energy
than any offline feasible schedule `rStar` over $[0, t_- - 1]$. -/
theorem energySupplied_Vtilde_lt {I J : Instance V} [DecidableEq V]
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run J) (J.infeasVtilde (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) <
      energySupplied rStar (J.infeasVtilde (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  set t := J.earliestNegTime hn
  have hdisj := J.disjoint_infeasF_infeasS1 t
  rw [J.infeasVtilde_def, energySupplied_union _ hdisj, energySupplied_union _ hdisj]
  have hS1 := energySupplied_S1_eq hI hd he hrBar hrStar hn
  have hF := energySupplied_F_lt ha hd he hrBar hrStar hn
  linarith

/-- Equation `(21)` on $\mathscr{F}$: energy supplied to $\mathscr{F}(t_-)$ over $[0, t_- - 1]$
is identical in `J` and in the restricted sub-instance `J.restrict (J.infeasVtilde t_-)`. -/
theorem energySupplied_F_restrict_eq {I J : Instance V} [DecidableEq V]
    (hI : I.IsOfflineFeasible) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run J) (J.infeasF (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) =
      energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        (Finset.univ.filter fun i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) } ↦
          i.1 ∈ J.infeasF (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) := by
  set t := J.earliestNegTime hn
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, J.infeasF_subset_infeasVtilde t hj⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2, Subtype.ext rfl⟩) (fun j hj ↦ ?_)
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  rw [Finset.mem_Icc] at hτ
  exact corollary_equ J (by omega) hj

/-- Equation `(21)` on $\tilde{\mathscr{V}}$: energy supplied to $\tilde{\mathscr{V}}(t_-)$ over
$[0, t_- - 1]$ is identical in `J` and in `J.restrict (J.infeasVtilde t_-)`. -/
theorem energySupplied_Vtilde_restrict_eq {I J : Instance V} [DecidableEq V]
    (hI : I.IsOfflineFeasible) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run J) (J.infeasVtilde (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) =
      energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        Finset.univ 0 (J.earliestNegTime hn - 1) := by
  set t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, hi⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i _ ↦ ⟨i.1, i.2, Subtype.ext rfl⟩) (fun i hi ↦ ?_)
  rw [J.infeasVtilde_def, Finset.mem_union] at hi
  rcases hi with hiF | hiS1
  · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Finset.mem_Icc] at hτ
    exact corollary_equ J (by omega) hiF
  · have h1 : (∑ τ ∈ Finset.Icc 0 (t - 1), sLLF.run J i τ) = J.e i := by
      have hs := energySupplied_singleton_zero_pred (I := J) (sLLF.run J) ht1 i
      rw [energySupplied_singleton, J.remEnergy_eq_zero_of_mem_infeasS1 hiS1, sub_zero] at hs
      exact hs
    have h2 : (∑ τ ∈ Finset.Icc 0 (t - 1),
        sLLF.run Jtilde ⟨i, J.infeasS1_subset_infeasVtilde t hiS1⟩ τ) = J.e i := by
      have hs := energySupplied_singleton_zero_pred (I := Jtilde) (sLLF.run Jtilde) ht1
        ⟨i, J.infeasS1_subset_infeasVtilde t hiS1⟩
      rw [energySupplied_singleton, remEnergy_restrict_eq_zero_of_mem_S1 J hiS1, sub_zero,
        J.restrict_e] at hs
      exact hs
    rw [h1, h2]

/-- Equation `(22)` on $\mathscr{S}_1$: in `J.restrict (J.infeasVtilde t_-)`, `sLLF` supplies the
exact same energy to $\mathscr{S}_1(t_-)$ over $[0, t_- - 1]$ as any offline feasible schedule
`rStar`. -/
theorem energySupplied_S1_restrict_eq {I J : Instance V} [DecidableEq V]
    (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        (Finset.univ.filter fun i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) } ↦
          i.1 ∈ J.infeasS1 (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) =
      energySupplied (fun i τ ↦ rStar i.1 τ)
        (Finset.univ.filter fun i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) } ↦
          i.1 ∈ J.infeasS1 (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  set t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkS1 : k.1 ∈ J.infeasS1 t := (Finset.mem_filter.mp hk).2
  have hdk : I.d k.1 ≤ t := by
    rw [← hd]
    exact (Instance.mem_infeasS1_iff.mp hkS1).2.2
  have hsT := energySupplied_singleton_zero_pred (I := Jtilde) (sLLF.run Jtilde) ht1 k
  have hsS := energySupplied_singleton_zero_pred (I := I) rStar ht1 k.1
  rw [energySupplied_singleton] at hsT hsS
  rw [hsT, hsS, remEnergy_restrict_eq_zero_of_mem_S1 J hkS1,
    I.remEnergy_eq_zero_of_d_le_of_isFeasibleSchedule hrStar hdk, J.restrict_e, he]

/-- Equation `(22)` on $\mathscr{F}$: in `J.restrict (J.infeasVtilde t_-)`, `sLLF` supplies
strictly less energy to $\mathscr{F}(t_-)$ over $[0, t_- - 1]$ than `rStar`. -/
theorem energySupplied_F_restrict_lt {I J : Instance V} [DecidableEq V]
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        (Finset.univ.filter fun i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) } ↦
          i.1 ∈ J.infeasF (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) <
      energySupplied (fun i τ ↦ rStar i.1 τ)
        (Finset.univ.filter fun i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) } ↦
          i.1 ∈ J.infeasF (J.earliestNegTime hn))
        0 (J.earliestNegTime hn - 1) := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  set t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  rcases Instance.infeasF_nonempty (I := I) (J := J) hI ha hd he hrBar hn with ⟨j₀, hj₀⟩
  have hne : (Finset.univ.filter fun i : {x : V // x ∈ J.infeasVtilde t} ↦
      i.1 ∈ J.infeasF t).Nonempty :=
    ⟨⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  rw [energySupplied_def, energySupplied_def]
  refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
  have hjF : j.1 ∈ J.infeasF t := (Finset.mem_filter.mp hj).2
  have hrem_lt := remEnergy_star_lt_remEnergy_restrict_at_t hd hrBar hrStar hjF
  have hsT := energySupplied_singleton_zero_pred (I := Jtilde) (sLLF.run Jtilde) ht1 j
  have hsS := energySupplied_singleton_zero_pred (I := I) rStar ht1 j.1
  rw [energySupplied_singleton] at hsT hsS
  rw [hsT, hsS, J.restrict_e, he]
  linarith

/-- Equation `(23)`: in `J.restrict (J.infeasVtilde t_-)`, `sLLF` supplies strictly less total
energy to $\tilde{\mathscr{V}}(t_-)$ over $[0, t_- - 1]$ than `rStar`. -/
theorem energySupplied_Vtilde_restrict_lt {I J : Instance V} [DecidableEq V]
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        Finset.univ 0 (J.earliestNegTime hn - 1) <
      energySupplied
        (fun (i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) }) τ ↦ rStar i.1 τ)
        Finset.univ 0 (J.earliestNegTime hn - 1) := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  set t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  rcases Instance.infeasF_nonempty (I := I) (J := J) hI ha hd he hrBar hn with ⟨j₀, hj₀⟩
  have ht1 : 1 ≤ t := Instance.one_le_earliestNegTime hI hd he hrBar hn
  have hlt_j₀ :
      (∑ τ ∈ Finset.Icc 0 (t - 1),
          sLLF.run Jtilde ⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩ τ) <
        ∑ τ ∈ Finset.Icc 0 (t - 1), rStar j₀ τ := by
    have hrem_lt := remEnergy_star_lt_remEnergy_restrict_at_t hd hrBar hrStar hj₀
    have hsT := energySupplied_singleton_zero_pred (I := Jtilde) (sLLF.run Jtilde) ht1
      ⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩
    have hsS := energySupplied_singleton_zero_pred (I := I) rStar ht1 j₀
    rw [energySupplied_singleton] at hsT hsS
    rw [hsT, hsS, J.restrict_e, he]
    linarith
  rw [energySupplied_def, energySupplied_def]
  exact Finset.sum_lt_sum
    (fun i _ ↦ energySupplied_restrict_term_le_pred hd he hrBar hrStar hn i)
    ⟨⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩, Finset.mem_univ _, hlt_j₀⟩

/-- For any subset $A \subseteq \tilde{\mathscr{V}}(t_-)$, `sLLF` on
`J.restrict (J.infeasVtilde t_-)` supplies at most as much energy to $A$ over $[0, t_- - 1]$ as
any offline feasible schedule `rStar`. -/
theorem energySupplied_subset_restrict_le {I J : Instance V} [DecidableEq V]
    (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J)
    (A : Finset { i : V // i ∈ J.infeasVtilde (J.earliestNegTime hn) }) :
    energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        A 0 (J.earliestNegTime hn - 1) ≤
      energySupplied (fun i τ ↦ rStar i.1 τ) A 0 (J.earliestNegTime hn - 1) := by
  rw [energySupplied_def, energySupplied_def]
  exact Finset.sum_le_sum fun i _ ↦
    energySupplied_restrict_term_le_pred hd he hrBar hrStar hn i

/-- `[0, t_-]` version of `(23)`: in `J.restrict (J.infeasVtilde t_-)`, `sLLF` supplies strictly
less total energy to $\tilde{\mathscr{V}}(t_-)$ over $[0, t_-]$ than any offline feasible schedule
`rStar`. -/
theorem energySupplied_Vtilde_restrict_lt_le {I J : Instance V} [DecidableEq V]
    (ha : J.a = I.a) (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J) :
    energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        Finset.univ 0 (J.earliestNegTime hn) <
      energySupplied
        (fun (i : { x : V // x ∈ J.infeasVtilde (J.earliestNegTime hn) }) τ ↦ rStar i.1 τ)
        Finset.univ 0 (J.earliestNegTime hn) := by
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  set t := J.earliestNegTime hn
  let Jtilde := J.restrict (J.infeasVtilde t)
  rcases Instance.infeasF_nonempty (I := I) (J := J) hI ha hd he hrBar hn with ⟨j₀, hj₀⟩
  have hlt_j₀ :
      (∑ τ ∈ Finset.Icc 0 t,
          sLLF.run Jtilde ⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩ τ) <
        ∑ τ ∈ Finset.Icc 0 t, rStar j₀ τ := by
    have hrem_lt := remEnergy_star_lt_remEnergy_restrict_at_succ hd hrBar hrStar hj₀
    have hsT := energySupplied_singleton_zero_self (I := Jtilde) (sLLF.run Jtilde) t
      ⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩
    have hsS := energySupplied_singleton_zero_self (I := I) rStar t j₀
    rw [energySupplied_singleton] at hsT hsS
    rw [hsT, hsS, J.restrict_e, he]
    linarith
  rw [energySupplied_def, energySupplied_def]
  exact Finset.sum_lt_sum
    (fun i _ ↦ energySupplied_restrict_term_le_self hd he hrBar hrStar hn i)
    ⟨⟨j₀, J.infeasF_subset_infeasVtilde t hj₀⟩, Finset.mem_univ _, hlt_j₀⟩

/-- For any subset $A \subseteq \tilde{\mathscr{V}}(t_-)$, `sLLF` on
`J.restrict (J.infeasVtilde t_-)` supplies at most as much energy to $A$ over $[0, t_-]$ as any
offline feasible schedule `rStar`. -/
theorem energySupplied_subset_restrict_le_of_le {I J : Instance V} [DecidableEq V]
    (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J)
    (A : Finset { i : V // i ∈ J.infeasVtilde (J.earliestNegTime hn) }) :
    energySupplied (sLLF.run (J.restrict (J.infeasVtilde (J.earliestNegTime hn))))
        A 0 (J.earliestNegTime hn) ≤
      energySupplied (fun i τ ↦ rStar i.1 τ) A 0 (J.earliestNegTime hn) := by
  rw [energySupplied_def, energySupplied_def]
  exact Finset.sum_le_sum fun i _ ↦
    energySupplied_restrict_term_le_self hd he hrBar hrStar hn i

end EnergyInequalities

end Papers.arxiv_2102_08610

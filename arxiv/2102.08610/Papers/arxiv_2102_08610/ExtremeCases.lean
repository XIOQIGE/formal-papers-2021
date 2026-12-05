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

public import Mathlib.Data.Matrix.Mul
public import «Papers».arxiv_2102_08610.Algorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extreme Scheduling Regimes, Matrix Power Constraints, and Non-Vacuity Witnesses

This module formalizes the two extreme feasibility regimes and the matrix-constraint extension
of offline laxity optimization under standard Lean axioms, following Section II-C (footnote on
Corollary 1) and Section III-A/B of Niangjun Chen, Christian Kurniawan, Yorie Nakahira,
Lijun Chen, and Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging*
(`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».sLLF_run_eq_min_of_sum_rBar_le_P`,
  `Papers.«arxiv-2102.08610».sLLF_isFeasibleOn_of_sum_rBar_le_P`: extreme case of high station
  power ($\sum_{i \in \mathscr{V}_t} \bar{r}_i \le P(t)$), where `sLLF` charges every active EV
  at full capacity and is feasible on every offline-feasible instance.
* `Papers.«arxiv-2102.08610».Instance.edfPrec`,
  `Papers.«arxiv-2102.08610».Instance.edfPrefixCap`,
  `Papers.«arxiv-2102.08610».edfStep`, `Papers.«arxiv-2102.08610».edf`,
  `Papers.«arxiv-2102.08610».edf_isFeasibleOn_of_P_le_rBar`: the causal Earliest-Deadline-First
  (`EDF`) online algorithm and its feasibility on every offline-feasible instance in the
  low-power extreme regime ($P(t) \le \bar{r}_i$).
* `Papers.«arxiv-2102.08610».Instance.MatrixPowerConstrained`,
  `Papers.«arxiv-2102.08610».Instance.IsMatrixFeasibleSchedule`,
  `Papers.«arxiv-2102.08610».Instance.IsMatrixOfflineFeasible`,
  `Papers.«arxiv-2102.08610».Instance.corollary_feasibility_matrix`: generalization of offline
  laxity optimization feasibility to matrix power constraints $A r(t) \le P(t)$.
* `Papers.«arxiv-2102.08610».highPowerWitnessInstance`,
  `Papers.«arxiv-2102.08610».highPower_nonvacuous_witness`,
  `Papers.«arxiv-2102.08610».edfWitnessInstance`,
  `Papers.«arxiv-2102.08610».edf_nonvacuous_witness`,
  `Papers.«arxiv-2102.08610».matrixWitnessInstance`,
  `Papers.«arxiv-2102.08610».matrix_nonvacuous_witness`: non-vacuity witnesses on concrete
  two-vehicle instances.

## Source correspondence

* High station power extreme case (Section III-A, `\label{SS:Augmentation Theory}`):
  `sLLF_run_eq_min_of_sum_rBar_le_P`, `sLLF_isFeasibleOn_of_sum_rBar_le_P`.
* Low station power EDF extreme case (`\label{SS:Augmentation Theory}`,
  `\label{itm:algorithms summary}`): `Instance.edfPrec`, `Instance.edfPrefixCap`, `edfStep`,
  `edf`, `edf_isFeasibleOn_of_P_le_rBar`.
* Matrix power constraint footnote on `\label{corollary:feasibility of optimization problem}`:
  `Instance.MatrixPowerConstrained`, `Instance.IsMatrixFeasibleSchedule`,
  `Instance.IsMatrixOfflineFeasible`, `Instance.corollary_feasibility_matrix`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2102_08610

section HighPowerExtremeCase

variable {V : Type*} [Fintype V]

/-- When total active peak charging rate does not exceed $P(t)$, `sLLF.run` charges every active
EV at its full cap $\min(\bar{r}_i, e_i(t))$. -/
theorem sLLF_run_eq_min_of_sum_rBar_le_P (I : Instance V) {t : ℕ}
    (hP : ∑ i ∈ I.activeEVs t, I.rBar i ≤ I.P t) {i : V} (hi : i ∈ I.activeEVs t) :
    sLLF.run I i t = min (I.rBar i) (I.remEnergy (sLLF.run I) i t) := by
  have hcap_le : ∑ j ∈ I.activeEVs t, min (I.rBar j) (I.remEnergy (sLLF.run I) j t) ≤ I.P t :=
    le_trans (Finset.sum_le_sum fun j _ ↦ min_le_left _ _) hP
  have hsum_eq : ∑ j ∈ I.activeEVs t, sLLF.run I j t =
      ∑ j ∈ I.activeEVs t, min (I.rBar j) (I.remEnergy (sLLF.run I) j t) := by
    rw [sum_activeEVs_sLLF_run I t, min_eq_right hcap_le]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ sLLF_rate_le_min I j t)).mp hsum_eq i hi

/-- High station power extreme case: if $\sum_{i \in \mathscr{V}_t} \bar{r}_i \le P(t)$ for all
$t \in \mathscr{T}$ on an offline-feasible instance, then `sLLF` is feasible on `I`. -/
theorem sLLF_isFeasibleOn_of_sum_rBar_le_P (I : Instance V)
    (hP : ∀ t ∈ I.timeHorizon, ∑ i ∈ I.activeEVs t, I.rBar i ≤ I.P t)
    (hI : I.IsOfflineFeasible) :
    sLLF.IsFeasibleOn I := by
  have hstep := sLLF_stepFeasible I
  rw [OnlineAlgorithm.isFeasibleOn_iff, Instance.isFeasibleSchedule_iff]
  refine ⟨hstep.rateConstrained, hstep.powerConstrained, ?_⟩
  rw [I.energyConstrained_iff_remEnergy_d_eq_zero hstep.rateConstrained]
  intro i
  have hbound : ∀ k : ℕ, I.a i + k ≤ I.d i →
      I.remEnergy (sLLF.run I) i (I.a i + k) ≤ max (I.e i - (k : ℝ) * I.rBar i) 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, I.remEnergy_eq_e_of_le_a hstep.rateConstrained le_rfl]
      simp
    | succ k ih =>
      intro hk
      have hk_lt : I.a i + k < I.d i := by omega
      have ih_le := ih hk_lt.le
      let t := I.a i + k
      have hrun := sLLF_run_eq_min_of_sum_rBar_le_P I
        (hP t (Instance.mem_timeHorizon_iff.mpr (le_trans hk_lt.le (I.d_le_T i))))
        (Instance.mem_activeEVs_iff.mpr ⟨Nat.le_add_right _ _, hk_lt⟩)
      rw [show I.a i + (k + 1) = t + 1 by omega, I.remEnergy_succ, hrun]
      rcases min_choice (I.rBar i) (I.remEnergy (sLLF.run I) i t) with hmin | hmin
      · rw [hmin, show I.e i - ((k + 1 : ℕ) : ℝ) * I.rBar i =
          (I.e i - (k : ℝ) * I.rBar i) - I.rBar i by rw [Nat.cast_add, Nat.cast_one]; ring]
        by_cases hnn : 0 ≤ I.e i - (k : ℝ) * I.rBar i
        · rw [max_eq_left hnn] at ih_le
          exact le_trans (sub_le_sub_right ih_le _) (le_max_left _ _)
        · rw [max_eq_right (not_le.mp hnn).le] at ih_le
          exact le_trans (by linarith [I.rBar_nonneg i]) (le_max_right _ _)
      · rw [hmin, sub_self]; exact le_max_right _ _
  have hk := hbound (I.d i - I.a i) (Nat.add_sub_cancel' (I.a_lt_d i).le).le
  rw [Nat.add_sub_cancel' (I.a_lt_d i).le] at hk
  have hnonpos : I.e i - ((I.d i - I.a i : ℕ) : ℝ) * I.rBar i ≤ 0 := by
    rw [Nat.cast_sub (I.a_lt_d i).le]
    linarith [I.demand_le_sojourn_mul_rBar_of_isOfflineFeasible hI i]
  rw [max_eq_right hnonpos] at hk
  exact le_antisymm hk (remEnergy_sLLF_nonneg I i (I.d i))

end HighPowerExtremeCase

section EDFExtremeCase

namespace Instance

/-- Strict Earliest-Deadline-First tie-broken precedence: $d_i < d_j$, or $d_i = d_j$ and
$i < j$ in the linear order on `V`. -/
def edfPrec {V : Type*} [LinearOrder V] (I : Instance V) (i j : V) : Prop :=
  I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j)

theorem edfPrec_def {V : Type*} [LinearOrder V] (I : Instance V) (i j : V) :
    I.edfPrec i j = (I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j)) := by
  rfl

@[simp]
theorem edfPrec_iff {V : Type*} [LinearOrder V] {I : Instance V} {i j : V} :
    I.edfPrec i j ↔ I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j) := by
  rfl

/-- Decidability of Earliest-Deadline-First precedence `I.edfPrec`. -/
instance instDecidableRelEdfPrec {V : Type*} [LinearOrder V] (I : Instance V) :
    DecidableRel I.edfPrec :=
  fun i j ↦ decidable_of_iff (I.d i < I.d j ∨ (I.d i = I.d j ∧ i < j)) I.edfPrec_iff.symm

private theorem edfPrec_irrefl {V : Type*} [LinearOrder V] (I : Instance V) (i : V) :
    ¬ I.edfPrec i i := by
  rw [edfPrec_iff]
  rintro (h | ⟨_, h⟩) <;> [exact Nat.lt_irrefl _ h; exact lt_irrefl _ h]

private theorem edfPrec_trans {V : Type*} [LinearOrder V] (I : Instance V) {i j k : V}
    (hij : I.edfPrec i j) (hjk : I.edfPrec j k) : I.edfPrec i k := by
  rw [edfPrec_iff] at hij hjk ⊢
  rcases hij with h1 | ⟨e1, l1⟩ <;> rcases hjk with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans l1 l2⟩

private theorem edfPrec_total {V : Type*} [LinearOrder V] (I : Instance V) (i j : V) :
    I.edfPrec i j ∨ i = j ∨ I.edfPrec j i := by
  rw [edfPrec_iff, edfPrec_iff]
  rcases lt_trichotomy (I.d i) (I.d j) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy i j with hij | rfl | hji <;>
      [exact Or.inl (Or.inr ⟨heq, hij⟩); exact Or.inr (Or.inl rfl);
        exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hji⟩))]
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Cumulative charging capacity of active EVs strictly preceding `i` in `edfPrec` order at
time `t`. -/
noncomputable def edfPrefixCap {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (remE : V → ℝ) (t : ℕ) (i : V) : ℝ :=
  ∑ j ∈ (I.activeEVs t).filter (fun j ↦ I.edfPrec j i), I.stepCap remE j

theorem edfPrefixCap_def {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (remE : V → ℝ) (t : ℕ) (i : V) :
    I.edfPrefixCap remE t i =
      ∑ j ∈ (I.activeEVs t).filter (fun j ↦ I.edfPrec j i), I.stepCap remE j := by
  rfl

end Instance

/-- Single-step decision rule of the Earliest-Deadline-First (`EDF`) charging algorithm. -/
noncomputable def edfStep {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (r : V → ℕ → ℝ) (t : ℕ) (i : V) : ℝ :=
  if i ∈ I.activeEVs t then
    min (I.stepCap (fun j ↦ I.remEnergy r j t) i)
      (max (I.P t - I.edfPrefixCap (fun j ↦ I.remEnergy r j t) t i) 0)
  else 0

theorem edfStep_def {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (r : V → ℕ → ℝ) (t : ℕ) (i : V) :
    edfStep I r t i =
      if i ∈ I.activeEVs t then
        min (I.stepCap (fun j ↦ I.remEnergy r j t) i)
          (max (I.P t - I.edfPrefixCap (fun j ↦ I.remEnergy r j t) t i) 0)
      else 0 := by
  rfl

/-- The Earliest-Deadline-First (`EDF`) causal online charging algorithm. -/
noncomputable def edf {V : Type*} [Fintype V] [LinearOrder V] : OnlineAlgorithm V where
  step := edfStep
  causal I₁ I₂ r₁ r₂ t hP ha hEV := by
    have hact_eq : I₁.activeEVs t = I₂.activeEVs t := by
      ext i; simp only [Instance.mem_activeEVs_iff]
      refine ⟨fun ⟨hai, hdi⟩ ↦ ?_, fun ⟨hai, hdi⟩ ↦ ?_⟩
      · rcases hEV i hai with ⟨_, hd_eq, _, _, _⟩; exact ⟨(ha i).mp hai, hd_eq ▸ hdi⟩
      · have hai₁ : I₁.a i ≤ t := (ha i).mpr hai
        rcases hEV i hai₁ with ⟨_, hd_eq, _, _, _⟩; exact ⟨hai₁, hd_eq.symm ▸ hdi⟩
    have hrem_eq : ∀ j ∈ I₁.activeEVs t, I₁.remEnergy r₁ j t = I₂.remEnergy r₂ j t := by
      intro j hj
      rcases hEV j (Instance.mem_activeEVs_iff.mp hj).1 with ⟨_, _, he_eq, _, hr_eq⟩
      simp only [Instance.remEnergy_def, he_eq]
      exact congrArg _ (Finset.sum_congr rfl fun τ hτ ↦ hr_eq τ (Finset.mem_range.mp hτ))
    have hcap_eq : ∀ j ∈ I₁.activeEVs t,
        I₁.stepCap (fun k ↦ I₁.remEnergy r₁ k t) j =
          I₂.stepCap (fun k ↦ I₂.remEnergy r₂ k t) j := fun j hj ↦ by
      rcases hEV j (Instance.mem_activeEVs_iff.mp hj).1 with ⟨_, _, _, hrBar_eq, _⟩
      simp only [Instance.stepCap_def, hrBar_eq, hrem_eq j hj]
    have hprec_eq : ∀ j ∈ I₁.activeEVs t, ∀ i ∈ I₁.activeEVs t,
        I₁.edfPrec j i ↔ I₂.edfPrec j i := fun j hj i hi ↦ by
      rcases hEV j (Instance.mem_activeEVs_iff.mp hj).1 with ⟨_, hdj, _, _, _⟩
      rcases hEV i (Instance.mem_activeEVs_iff.mp hi).1 with ⟨_, hdi, _, _, _⟩
      simp only [Instance.edfPrec_iff, hdj, hdi]
    ext i
    rw [edfStep_def, edfStep_def]
    by_cases hi : i ∈ I₁.activeEVs t
    · have hi₂ : i ∈ I₂.activeEVs t := hact_eq ▸ hi
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hi₂ h)]
      have hfilt : (I₁.activeEVs t).filter (fun j ↦ I₁.edfPrec j i) =
          (I₂.activeEVs t).filter (fun j ↦ I₂.edfPrec j i) := by
        rw [← hact_eq]; ext j; simp only [Finset.mem_filter]
        exact and_congr_right fun hj ↦ hprec_eq j hj i hi
      have hpref_eq : I₁.edfPrefixCap (fun k ↦ I₁.remEnergy r₁ k t) t i =
          I₂.edfPrefixCap (fun k ↦ I₂.remEnergy r₂ k t) t i := by
        rw [Instance.edfPrefixCap_def, Instance.edfPrefixCap_def, hfilt]
        exact Finset.sum_congr rfl fun j hj ↦ hcap_eq j (hact_eq ▸ Finset.filter_subset _ _ hj)
      rw [hcap_eq i hi, hP t le_rfl, hpref_eq]
    · have hi₂ : i ∉ I₂.activeEVs t := hact_eq ▸ hi
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi₂)]

/-- Unfolding `edf.run I i t` in terms of `edfStep`. -/
theorem edf_run_eq {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V) (i : V) (t : ℕ) :
    edf.run I i t = edfStep I (edf.run I) t i := by
  rw [OnlineAlgorithm.run_apply]; rfl

/-- Inactive EVs receive zero charging rate under `edf.run I`. -/
theorem edf_run_of_not_mem_activeEVs {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    {t : ℕ} {i : V} (hi : i ∉ I.activeEVs t) : edf.run I i t = 0 := by
  rw [edf_run_eq, edfStep_def]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hi)

/-- Explicit formula for `edf.run I i t` on active EVs $i \in \mathscr{V}_t$. -/
theorem edf_run_of_mem_activeEVs {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    {t : ℕ} {i : V} (hi : i ∈ I.activeEVs t) :
    edf.run I i t =
      min (I.stepCap (fun j ↦ I.remEnergy (edf.run I) j t) i)
        (max (I.P t - I.edfPrefixCap (fun j ↦ I.remEnergy (edf.run I) j t) t i) 0) := by
  rw [edf_run_eq, edfStep_def]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hi h)

/-- Existence of a maximum element in any nonempty finite set under a strict total order. -/
private theorem exists_max_of_strict_total {V : Type*} (lt : V → V → Prop)
    (htrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (htot : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → lt x m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨m, hm, hmax⟩
      rcases htot a m with ham | rfl | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs <;> [exact ham; exact hmax x hxs hxm]
      · exact absurd hm ha
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact absurd rfl hxa
        · by_cases hxm : x = m <;> [exact hxm ▸ hma; exact htrans (hmax x hxs hxm) hma]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
      exact ⟨a, Finset.mem_singleton_self a,
        fun x hx hxa ↦ absurd (Finset.mem_singleton.mp hx) hxa⟩

/-- Telescoping sum identity for sequential prefix greedy allocation under any strict total
order. -/
private theorem sum_prefix_min_cap {V : Type*} {lt : V → V → Prop} [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (htot : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (S : Finset V) (c : V → ℝ) (hc : ∀ i ∈ S, 0 ≤ c i) {P : ℝ} (hP : 0 ≤ P) :
    ∑ i ∈ S, min (c i) (max (P - ∑ j ∈ S.filter (fun j ↦ lt j i), c j) 0) =
      min P (∑ i ∈ S, c i) := by
  classical
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n → (∀ i ∈ S, 0 ≤ c i) →
      ∑ i ∈ S, min (c i) (max (P - ∑ j ∈ S.filter (fun j ↦ lt j i), c j) 0) =
        min P (∑ i ∈ S, c i) from h S.card S rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hcS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [min_eq_right hP]
    · rcases exists_max_of_strict_total lt htrans htot hne with ⟨m, hmS, hm_max⟩
      let S' := S.erase m
      have hIH := ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem hmS) S' rfl
        fun i hi ↦ hcS i (Finset.erase_subset _ _ hi)
      have hfilt_x : ∀ x ∈ S', S.filter (fun j ↦ lt j x) = S'.filter (fun j ↦ lt j x) := by
        intro x hx; ext j; simp only [Finset.mem_filter, S', Finset.mem_erase]
        refine ⟨fun ⟨hjS, hjx⟩ ↦ ⟨⟨?_, hjS⟩, hjx⟩, fun ⟨⟨_, hjS⟩, hjx⟩ ↦ ⟨hjS, hjx⟩⟩
        intro hjm; rw [hjm] at hjx
        exact hirr m (htrans hjx (hm_max x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1))
      have hfilt_m : S.filter (fun j ↦ lt j m) = S' := by
        ext j; simp only [Finset.mem_filter, S', Finset.mem_erase]
        refine ⟨fun ⟨hjS, hjm⟩ ↦ ⟨?_, hjS⟩, fun ⟨hjm, hjS⟩ ↦ ⟨hjS, hm_max j hjS hjm⟩⟩
        intro hjeq; subst hjeq; exact hirr j hjm
      rw [← Finset.sum_erase_add S _ hmS,
        Finset.sum_congr rfl fun x hx ↦ by rw [hfilt_x x hx], hIH, hfilt_m,
        ← Finset.sum_erase_add S c hmS]
      set A := ∑ i ∈ S', c i
      have hcm : 0 ≤ c m := hcS m hmS
      rcases le_or_gt P A with hPA | hAP
      · rw [min_eq_left hPA, max_eq_right (sub_nonpos.mpr hPA),
          min_eq_right hcm, add_zero, min_eq_left (by linarith)]
      · rw [min_eq_right hAP.le, max_eq_left (sub_nonneg.mpr hAP.le)]
        rcases le_or_gt (c m) (P - A) with hle | hlt
        · rw [min_eq_left hle, min_eq_right (by linarith)]
        · rw [min_eq_right hlt.le, min_eq_left (by linarith)]; ring

/-- `edf.run I` satisfies the individual charging rate constraint on every instance `I`. -/
theorem edf_rateConstrained {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V) :
    I.RateConstrained (edf.run I) := by
  rw [Instance.rateConstrained_iff]
  refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
  · rw [edf_run_of_mem_activeEVs I (Instance.mem_activeEVs_iff.mpr ⟨hai, hdi⟩)]
    exact ⟨le_min (I.stepCap_nonneg _ i) (le_max_right _ _),
      le_trans (min_le_left _ _) (I.stepCap_le_rBar _ i)⟩
  · rw [← Instance.mem_activeEVs_iff] at hna
    exact edf_run_of_not_mem_activeEVs I hna

/-- `edf.run I i t` never exceeds `I.stepCap`. -/
private theorem edf_rate_le_stepCap {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (i : V) (t : ℕ) :
    edf.run I i t ≤ I.stepCap (fun j ↦ I.remEnergy (edf.run I) j t) i := by
  by_cases hi : i ∈ I.activeEVs t
  · rw [edf_run_of_mem_activeEVs I hi]
    exact min_le_left _ _
  · rw [edf_run_of_not_mem_activeEVs I hi]
    exact I.stepCap_nonneg _ i

/-- Remaining energy demand under `edf.run I` is non-negative at all times. -/
theorem remEnergy_edf_nonneg {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (i : V) (t : ℕ) :
    0 ≤ I.remEnergy (edf.run I) i t := by
  induction t with
  | zero => rw [I.remEnergy_zero]; exact I.e_nonneg i
  | succ t ih =>
    rw [I.remEnergy_succ]
    linarith [le_trans (edf_rate_le_stepCap I i t) (I.stepCap_le_remE_of_nonneg ih)]

/-- Under `edf.run I`, charging rate at step $t$ is bounded by $\min(\bar{r}_i, e_i(t))$. -/
theorem edf_rate_le_min {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (i : V) (t : ℕ) :
    edf.run I i t ≤ min (I.rBar i) (I.remEnergy (edf.run I) i t) := by
  rw [← I.stepCap_of_nonneg (remE := fun j ↦ I.remEnergy (edf.run I) j t)
    (remEnergy_edf_nonneg I i t)]
  exact edf_rate_le_stepCap I i t

/-- Boundary power sum identity for `edf.run I` at every time $t$:
$\sum_{i \in \mathscr{V}_t} r_i(t) =
\min(P(t), \sum_{i \in \mathscr{V}_t} \min(\bar{r}_i, e_i(t)))$. -/
theorem sum_activeEVs_edf_run {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V) (t : ℕ) :
    ∑ i ∈ I.activeEVs t, edf.run I i t =
      min (I.P t) (∑ i ∈ I.activeEVs t, min (I.rBar i) (I.remEnergy (edf.run I) i t)) := by
  classical
  let c : V → ℝ := fun j ↦ I.stepCap (fun k ↦ I.remEnergy (edf.run I) k t) j
  have hrun : ∑ i ∈ I.activeEVs t, edf.run I i t =
      ∑ i ∈ I.activeEVs t,
        min (c i)
          (max (I.P t - ∑ j ∈ (I.activeEVs t).filter (fun j ↦ I.edfPrec j i), c j) 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [edf_run_of_mem_activeEVs I hi, Instance.edfPrefixCap_def]
  rw [hrun, sum_prefix_min_cap (I.edfPrec_irrefl) (I.edfPrec_trans) (I.edfPrec_total)
    (I.activeEVs t) c (fun i _ ↦ I.stepCap_nonneg _ i) (I.P_nonneg t)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ I.stepCap_of_nonneg (remEnergy_edf_nonneg I i t)

/-- `edf.run I` satisfies the station power supply constraint on every instance `I`. -/
theorem edf_powerConstrained {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V) :
    I.PowerConstrained (edf.run I) :=
  Instance.powerConstrained_iff.mpr fun t _ ↦ by
    rw [← I.sum_activeEVs_eq_sum_univ (edf_rateConstrained I) t, sum_activeEVs_edf_run]
    exact min_le_left _ _

/-- `edf.run I` is step-feasible on every instance `I`. -/
theorem edf_stepFeasible {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V) :
    I.StepFeasible (edf.run I) :=
  I.stepFeasible_iff.mpr ⟨edf_rateConstrained I, edf_powerConstrained I, fun i t ↦
    le_trans (edf_rate_le_stepCap I i t)
      (I.stepCap_le_remE_of_nonneg (remEnergy_edf_nonneg I i t))⟩

/-- Low station power extreme case: if $P(t) \le \bar{r}_i$ for all active EVs
$i \in \mathscr{V}_t$ and all $t \in \mathscr{T}$ on an offline-feasible instance, then `edf` is
feasible on `I`. -/
theorem edf_isFeasibleOn_of_P_le_rBar {V : Type*} [Fintype V] [LinearOrder V] (I : Instance V)
    (hP : ∀ t ∈ I.timeHorizon, ∀ i ∈ I.activeEVs t, I.P t ≤ I.rBar i)
    (hI : I.IsOfflineFeasible) :
    edf.IsFeasibleOn I := by
  classical
  by_contra hnot
  let r := edf.run I
  have hrc : I.RateConstrained r := edf_rateConstrained I
  have hpc : I.PowerConstrained r := edf_powerConstrained I
  have hnot_ec : ¬ I.EnergyConstrained r := fun hec ↦
    hnot (OnlineAlgorithm.isFeasibleOn_iff.mpr (I.isFeasibleSchedule_iff.mpr ⟨hrc, hpc, hec⟩))
  rw [I.energyConstrained_iff_remEnergy_d_eq_zero hrc] at hnot_ec
  push Not at hnot_ec
  let U : Finset V := Finset.univ.filter (fun k ↦ 0 < I.remEnergy r k (I.d k))
  have hU : U.Nonempty := by
    rcases hnot_ec with ⟨k, hkne⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      lt_of_le_of_ne (remEnergy_edf_nonneg I k (I.d k)) (Ne.symm hkne)⟩⟩
  rcases Finset.exists_min_image U I.d hU with ⟨k₀, hk₀U, _⟩
  let D : ℕ := I.d k₀
  have hk₀_rem : 0 < I.remEnergy r k₀ D := (Finset.mem_filter.mp hk₀U).2
  have hD_le_T : D ≤ I.T := I.d_le_T k₀
  let B : Finset ℕ := (Finset.range D).filter
    (fun s ↦ ∑ i ∈ I.activeEVs s, r i s < I.P s ∨ ∃ j : V, D < I.d j ∧ 0 < r j s)
  have hB_active : ∀ s ∈ B, ∀ i : V, i ∈ I.activeEVs s → I.d i ≤ D →
      I.remEnergy r i (s + 1) = 0 := by
    intro s hsB i hi_act hdiD
    have hsD : s < D := Finset.mem_range.mp (Finset.mem_filter.mp hsB).1
    have hPi : I.P s ≤ I.rBar i :=
      hP s (Instance.mem_timeHorizon_iff.mpr (le_trans hsD.le hD_le_T)) i hi_act
    let remE : V → ℝ := fun k ↦ I.remEnergy r k s
    have hcap_nn : ∀ k : V, 0 ≤ I.stepCap remE k := fun k ↦ I.stepCap_nonneg remE k
    have hcap_eq : ∀ k : V, I.stepCap remE k = min (I.rBar k) (remE k) :=
      fun k ↦ I.stepCap_of_nonneg (remEnergy_edf_nonneg I k s)
    have hfinish : I.stepCap remE i < I.P s → r i s = I.stepCap remE i →
        I.remEnergy r i (s + 1) = 0 := by
      intro hlt hri
      have hlt' : min (I.rBar i) (remE i) < I.P s := (hcap_eq i) ▸ hlt
      have hrem_i : I.stepCap remE i = remE i := by
        rw [hcap_eq i]
        rcases min_choice (I.rBar i) (remE i) with hmin | hmin
        · exact absurd (hmin ▸ hlt') (not_lt.mpr hPi)
        · exact hmin
      rw [I.remEnergy_succ, hri, hrem_i, sub_self]
    rcases (Finset.mem_filter.mp hsB).2 with hlt_sum | ⟨j, hDj, hrj_pos⟩
    · have hsum_edf := sum_activeEVs_edf_run I s
      have hsum_cap_lt' : ∑ k ∈ I.activeEVs s, min (I.rBar k) (remE k) < I.P s := by
        by_contra hge
        rw [min_eq_left (not_lt.mp hge)] at hsum_edf
        linarith
      have hsum_cap_lt : ∑ k ∈ I.activeEVs s, I.stepCap remE k < I.P s := by
        rwa [Finset.sum_congr rfl fun k _ ↦ hcap_eq k]
      have hsum_eq : ∑ k ∈ I.activeEVs s, r k s = ∑ k ∈ I.activeEVs s, I.stepCap remE k := by
        rw [hsum_edf, min_eq_right hsum_cap_lt'.le]
        exact Finset.sum_congr rfl fun k _ ↦ (hcap_eq k).symm
      exact hfinish
        (lt_of_le_of_lt (Finset.single_le_sum (fun k _ ↦ hcap_nn k) hi_act) hsum_cap_lt)
        ((Finset.sum_eq_sum_iff_of_le (fun k _ ↦ edf_rate_le_stepCap I k s)).mp hsum_eq i hi_act)
    · have hj_act : j ∈ I.activeEVs s := by
        by_contra hna
        linarith [edf_run_of_not_mem_activeEVs I hna]
      have hmax_pos : 0 < max (I.P s - I.edfPrefixCap remE s j) 0 := by
        have : 0 < min (I.stepCap remE j) (max (I.P s - I.edfPrefixCap remE s j) 0) :=
          (edf_run_of_mem_activeEVs I hj_act) ▸ hrj_pos
        exact (lt_min_iff.mp this).2
      have hpref_j_lt : I.edfPrefixCap remE s j < I.P s := by
        by_contra hge
        rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hge))] at hmax_pos
        exact lt_irrefl 0 hmax_pos
      have hij : I.edfPrec i j := Instance.edfPrec_iff.mpr (Or.inl (lt_of_le_of_lt hdiD hDj))
      have hi_not_mem : i ∉ (I.activeEVs s).filter (fun l ↦ I.edfPrec l i) := fun hm ↦
        I.edfPrec_irrefl i (Finset.mem_filter.mp hm).2
      have hsub : insert i ((I.activeEVs s).filter (fun l ↦ I.edfPrec l i)) ⊆
          (I.activeEVs s).filter (fun l ↦ I.edfPrec l j) := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl_mem
        · exact Finset.mem_filter.mpr ⟨hi_act, hij⟩
        · rcases Finset.mem_filter.mp hl_mem with ⟨hl_act, hli⟩
          exact Finset.mem_filter.mpr ⟨hl_act, I.edfPrec_trans hli hij⟩
      have hsum_pref : I.stepCap remE i + I.edfPrefixCap remE s i ≤ I.edfPrefixCap remE s j := by
        rw [Instance.edfPrefixCap_def, Instance.edfPrefixCap_def, ← Finset.sum_insert hi_not_mem]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hcap_nn k
      have hpref_i_nn : 0 ≤ I.edfPrefixCap remE s i := Finset.sum_nonneg fun k _ ↦ hcap_nn k
      have hcap_lt_max : I.stepCap remE i < max (I.P s - I.edfPrefixCap remE s i) 0 :=
        lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact hfinish (by linarith) (by
        change edf.run I i s = I.stepCap remE i
        rw [edf_run_of_mem_activeEVs I hi_act, min_eq_left hcap_lt_max.le])
  let t₀ : ℕ := if hB : B.Nonempty then B.max' hB + 1 else 0
  have ht₀_pos (hB : B.Nonempty) : t₀ = B.max' hB + 1 := by dsimp only [t₀]; split_ifs; rfl
  have ht₀_neg (hB : ¬ B.Nonempty) : t₀ = 0 := by dsimp only [t₀]; split_ifs; rfl
  have ht₀_le_ak₀ : t₀ ≤ I.a k₀ := by
    by_cases hB : B.Nonempty
    · rw [ht₀_pos hB]
      by_contra hlt
      have hsB := Finset.max'_mem B hB
      have hsD : B.max' hB < D := Finset.mem_range.mp (Finset.mem_filter.mp hsB).1
      have hzero := hB_active _ hsB k₀ (Instance.mem_activeEVs_iff.mpr ⟨by omega, hsD⟩) le_rfl
      linarith [I.remEnergy_anti hrc k₀ (by omega : B.max' hB + 1 ≤ D)]
    · rw [ht₀_neg hB]; exact Nat.zero_le _
  have hnot_B : ∀ τ : ℕ, t₀ ≤ τ → τ < D → τ ∉ B := fun τ hτ_ge hτ_lt hτB ↦ by
    by_cases hB : B.Nonempty
    · have := Finset.le_max' B τ hτB; have := ht₀_pos hB; omega
    · exact hB ⟨τ, hτB⟩
  let S_int : Finset V := Finset.univ.filter (fun i ↦ t₀ ≤ I.a i ∧ I.d i ≤ D)
  have hk₀_S : k₀ ∈ S_int := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ht₀_le_ak₀, le_rfl⟩
  have hS_pow : ∀ τ ∈ Finset.Ico t₀ D, ∑ i ∈ S_int, r i τ = I.P τ := by
    intro τ hτ
    rcases Finset.mem_Ico.mp hτ with ⟨hτ_ge, hτ_lt⟩
    have hτ_hor : τ ∈ I.timeHorizon :=
      Instance.mem_timeHorizon_iff.mpr (le_trans hτ_lt.le hD_le_T)
    have hnot_or : ¬ (∑ i ∈ I.activeEVs τ, r i τ < I.P τ ∨ ∃ j : V, D < I.d j ∧ 0 < r j τ) :=
      fun hor ↦ hnot_B τ hτ_ge hτ_lt (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hτ_lt, hor⟩)
    rw [not_or] at hnot_or
    have hsum_univ : ∑ i : V, r i τ = I.P τ := by
      have h1 : I.P τ ≤ ∑ i ∈ I.activeEVs τ, r i τ := not_lt.mp hnot_or.1
      rw [I.sum_activeEVs_eq_sum_univ hrc τ] at h1
      exact le_antisymm ((Instance.powerConstrained_iff.mp hpc) τ hτ_hor) h1
    rw [← hsum_univ]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiS ↦ ?_
    have hnot_cond : ¬ (t₀ ≤ I.a i ∧ I.d i ≤ D) :=
      fun hc ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
    by_cases hDi : D < I.d i
    · exact le_antisymm (not_lt.mp fun hpos ↦ hnot_or.2 ⟨i, hDi, hpos⟩) (I.rate_nonneg hrc i τ)
    · have hdiD : I.d i ≤ D := not_lt.mp hDi
      have hai_lt : I.a i < t₀ := by omega
      have hB : B.Nonempty := by by_contra hBn; have := ht₀_neg hBn; omega
      let s₀ := B.max' hB
      have ht₀_eq : t₀ = s₀ + 1 := ht₀_pos hB
      by_cases hdis : I.d i ≤ s₀
      · exact I.rate_eq_zero_of_d_le hrc (by omega)
      · have hrem_t₀ : I.remEnergy r i t₀ = 0 := ht₀_eq ▸ hB_active s₀ (Finset.max'_mem B hB) i
          (Instance.mem_activeEVs_iff.mpr ⟨by omega, not_le.mp hdis⟩) hdiD
        have hrem_τ : I.remEnergy r i τ = 0 :=
          le_antisymm (hrem_t₀ ▸ I.remEnergy_anti hrc i hτ_ge) (remEnergy_edf_nonneg I i τ)
        exact le_antisymm
          (le_trans (hrem_τ ▸ edf_rate_le_min I i τ) (min_le_right _ _))
          (I.rate_nonneg hrc i τ)
  have hIcc_eq : Finset.Icc t₀ (D - 1) = Finset.Ico t₀ D := by
    have := I.a_lt_d k₀; ext τ; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsub_eq : ∀ {r' : V → ℕ → ℝ}, I.RateConstrained r' →
      ∀ i : V, t₀ ≤ I.a i → I.d i ≤ D →
        ∑ τ ∈ Finset.Icc t₀ (D - 1), r' i τ = ∑ t ∈ I.timeHorizon, r' i t := by
    intro r' hr' i hai hdi
    rw [I.sum_timeHorizon_eq_sum_Ico hr' i, hIcc_eq]
    symm
    refine Finset.sum_subset ?_ fun τ _ hnot_mem ↦ ?_
    · intro τ hτ; rw [Finset.mem_Ico] at hτ ⊢; exact ⟨le_trans hai hτ.1, lt_of_lt_of_le hτ.2 hdi⟩
    · rw [Finset.mem_Ico, not_and_or] at hnot_mem
      rcases hnot_mem with h1 | h2
      · exact I.rate_eq_zero_of_lt_a hr' (not_le.mp h1)
      · exact I.rate_eq_zero_of_d_le hr' (not_lt.mp h2)
  have hed_sup_eq : energySupplied r S_int t₀ (D - 1) = ∑ τ ∈ Finset.Ico t₀ D, I.P τ := by
    rw [energySupplied_def, Finset.sum_comm, hIcc_eq]
    exact Finset.sum_congr rfl hS_pow
  have h_edf_le : ∀ i ∈ S_int, ∑ τ ∈ Finset.Icc t₀ (D - 1), r i τ ≤ I.e i := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨_, hai, hdi⟩
    rw [hsub_eq hrc i hai hdi, I.sum_timeHorizon_eq_sum_range_d hrc i]
    have hrem_nn := remEnergy_edf_nonneg I i (I.d i)
    rw [I.remEnergy_def] at hrem_nn; linarith
  have hk₀_lt : ∑ τ ∈ Finset.Icc t₀ (D - 1), r k₀ τ < I.e k₀ := by
    rw [hsub_eq hrc k₀ ht₀_le_ak₀ le_rfl, I.sum_timeHorizon_eq_sum_range_d hrc k₀]
    rw [I.remEnergy_def] at hk₀_rem; linarith
  have hP_lt_e : ∑ τ ∈ Finset.Ico t₀ D, I.P τ < ∑ i ∈ S_int, I.e i := by
    rw [← hed_sup_eq, energySupplied_def]
    exact Finset.sum_lt_sum h_edf_le ⟨k₀, hk₀_S, hk₀_lt⟩
  rw [Instance.isOfflineFeasible_iff] at hI
  rcases hI with ⟨rStar, hrStar⟩
  have hstar_eq : ∀ i ∈ S_int, ∑ τ ∈ Finset.Icc t₀ (D - 1), rStar i τ = I.e i := fun i hi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨_, hai, hdi⟩
    rw [hsub_eq hrStar.rateConstrained i hai hdi,
      (Instance.energyConstrained_iff.mp hrStar.energyConstrained) i]
  have he_le_P : ∑ i ∈ S_int, I.e i ≤ ∑ τ ∈ Finset.Ico t₀ D, I.P τ := by
    calc
      ∑ i ∈ S_int, I.e i = ∑ τ ∈ Finset.Icc t₀ (D - 1), ∑ i ∈ S_int, rStar i τ := by
        rw [Finset.sum_comm]; exact (Finset.sum_congr rfl hstar_eq).symm
      _ ≤ ∑ τ ∈ Finset.Icc t₀ (D - 1), I.P τ := by
        refine Finset.sum_le_sum fun τ hτ ↦ ?_
        have hτ_hor : τ ∈ I.timeHorizon := Instance.mem_timeHorizon_iff.mpr
          (le_trans (Finset.mem_Ico.mp (hIcc_eq ▸ hτ)).2.le hD_le_T)
        exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun i ↦
          I.rate_nonneg hrStar.rateConstrained i τ)
          ((Instance.powerConstrained_iff.mp hrStar.powerConstrained) τ hτ_hor)
      _ = ∑ τ ∈ Finset.Ico t₀ D, I.P τ := by rw [hIcc_eq]
  linarith

end EDFExtremeCase

section MatrixPowerConstraint

open scoped Matrix

namespace Instance

variable {V L : Type*} [Fintype V]

/-- Matrix power supply constraint: $(A r(t))_l \le P_l(t)$ for all $t \in \mathscr{T}$ and
$l \in L$. -/
def MatrixPowerConstrained (I : Instance V) (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ)
    (r : V → ℕ → ℝ) : Prop :=
  ∀ t ∈ I.timeHorizon, ∀ l : L, (A *ᵥ (fun i ↦ r i t)) l ≤ Pvec l t

theorem matrixPowerConstrained_def (I : Instance V) (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ)
    (r : V → ℕ → ℝ) :
    I.MatrixPowerConstrained A Pvec r =
      (∀ t ∈ I.timeHorizon, ∀ l : L, (A *ᵥ (fun i ↦ r i t)) l ≤ Pvec l t) := by
  rfl

@[simp]
theorem matrixPowerConstrained_iff {I : Instance V} {A : Matrix L V ℝ} {Pvec : L → ℕ → ℝ}
    {r : V → ℕ → ℝ} :
    I.MatrixPowerConstrained A Pvec r ↔
      ∀ t ∈ I.timeHorizon, ∀ l : L, (A *ᵥ (fun i ↦ r i t)) l ≤ Pvec l t := by
  rfl

/-- Feasibility of a charging rate schedule `r` under matrix power constraints
`A r(t) ≤ Pvec t`. -/
def IsMatrixFeasibleSchedule (I : Instance V) (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ)
    (r : V → ℕ → ℝ) : Prop :=
  I.RateConstrained r ∧ I.MatrixPowerConstrained A Pvec r ∧ I.EnergyConstrained r

theorem isMatrixFeasibleSchedule_def (I : Instance V) (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ)
    (r : V → ℕ → ℝ) :
    I.IsMatrixFeasibleSchedule A Pvec r =
      (I.RateConstrained r ∧ I.MatrixPowerConstrained A Pvec r ∧ I.EnergyConstrained r) := by
  rfl

@[simp]
theorem isMatrixFeasibleSchedule_iff {I : Instance V} {A : Matrix L V ℝ} {Pvec : L → ℕ → ℝ}
    {r : V → ℕ → ℝ} :
    I.IsMatrixFeasibleSchedule A Pvec r ↔
      I.RateConstrained r ∧ I.MatrixPowerConstrained A Pvec r ∧ I.EnergyConstrained r := by
  rfl

/-- Offline feasibility of an instance under matrix power constraints `A r(t) ≤ Pvec t`. -/
def IsMatrixOfflineFeasible (I : Instance V) (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ) : Prop :=
  ∃ r, I.IsMatrixFeasibleSchedule A Pvec r

theorem isMatrixOfflineFeasible_def (I : Instance V) (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ) :
    I.IsMatrixOfflineFeasible A Pvec = (∃ r, I.IsMatrixFeasibleSchedule A Pvec r) := by
  rfl

@[simp]
theorem isMatrixOfflineFeasible_iff {I : Instance V} {A : Matrix L V ℝ} {Pvec : L → ℕ → ℝ} :
    I.IsMatrixOfflineFeasible A Pvec ↔ ∃ r, I.IsMatrixFeasibleSchedule A Pvec r := by
  rfl

private theorem laxity_eq_zero_of_d_le_of_isMatrixFeasible {I : Instance V}
    {A : Matrix L V ℝ} {Pvec : L → ℕ → ℝ} {r : V → ℕ → ℝ}
    (hf : I.IsMatrixFeasibleSchedule A Pvec r) {i : V} {t : ℕ} (ht : I.d i ≤ t) :
    I.laxity r i t = 0 := by
  rw [I.laxity_of_d_le r i ht,
    (I.energyConstrained_iff_remEnergy_eq_zero_of_d_le hf.1).mp hf.2.2 i t ht, zero_div, neg_zero]

private theorem laxity_nonneg_of_isMatrixFeasible {I : Instance V}
    {A : Matrix L V ℝ} {Pvec : L → ℕ → ℝ} {r : V → ℕ → ℝ}
    (hf : I.IsMatrixFeasibleSchedule A Pvec r) (i : V) (t : ℕ) :
    0 ≤ I.laxity r i t := by
  by_cases ht : t ≤ I.d i
  · linarith [I.laxity_anti_of_le hf.1 i ht,
      laxity_eq_zero_of_d_le_of_isMatrixFeasible hf le_rfl (i := i)]
  · rw [laxity_eq_zero_of_d_le_of_isMatrixFeasible hf (not_le.mp ht).le]

private theorem offlineLaxityObj_eq_of_isMatrixFeasible {I : Instance V}
    {A : Matrix L V ℝ} {Pvec : L → ℕ → ℝ} {r : V → ℕ → ℝ}
    (hf : I.IsMatrixFeasibleSchedule A Pvec r) (f : ℝ → ℝ) :
    I.offlineLaxityObj f r = ∑ i : V, I.rBar i * f 0 := by
  rw [I.offlineLaxityObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [laxity_eq_zero_of_d_le_of_isMatrixFeasible hf (I.d_le_T i)]

/-- Matrix power constraint extension of offline laxity optimization feasibility: for any
matrix-offline-feasible instance, the offline laxity optimization problem with matrix constraint
$A r(t) \le P(t)$ admits a feasible schedule with non-negative laxities across $\mathscr{T}$,
terminal laxities $\ell_i(T) = 0$, and objective value
$\sum_{i \in \mathscr{V}} \bar{r}_i f(0)$. -/
theorem corollary_feasibility_matrix {I : Instance V} (A : Matrix L V ℝ) (Pvec : L → ℕ → ℝ)
    (hI : I.IsMatrixOfflineFeasible A Pvec) (f : ℝ → ℝ) :
    ∃ r, I.IsMatrixFeasibleSchedule A Pvec r ∧
      (∀ i, ∀ t ∈ I.timeHorizon, 0 ≤ I.laxity r i t) ∧
      (∀ i, I.laxity r i I.T = 0) ∧
      I.offlineLaxityObj f r = ∑ i : V, I.rBar i * f 0 ∧
      ∀ r', I.IsMatrixFeasibleSchedule A Pvec r' →
        I.offlineLaxityObj f r' ≤ I.offlineLaxityObj f r := by
  rcases isMatrixOfflineFeasible_iff.mp hI with ⟨r, hr⟩
  refine ⟨r, hr, fun i t _ ↦ laxity_nonneg_of_isMatrixFeasible hr i t,
    fun i ↦ laxity_eq_zero_of_d_le_of_isMatrixFeasible hr (I.d_le_T i),
    offlineLaxityObj_eq_of_isMatrixFeasible hr f, fun r' hr' ↦ ?_⟩
  rw [offlineLaxityObj_eq_of_isMatrixFeasible hr f,
    offlineLaxityObj_eq_of_isMatrixFeasible hr' f]

end Instance

end MatrixPowerConstraint

section NonVacuityWitnesses

private theorem witness_timeHorizon_two {V : Type*} {I : Instance V} (hT : I.T = 2) :
    I.timeHorizon = {0, 1, 2} := by
  rw [I.timeHorizon_def, hT]
  decide

private theorem twoEV_pulse_rate_energy {I : Instance (Fin 2)} (hT : I.T = 2)
    (ha : I.a = ![0, 0]) (hd : I.d = ![1, 2]) (he : I.e = ![1, 1]) (hrBar : I.rBar = ![1, 1]) :
    I.RateConstrained (fun _ t ↦ if t = 0 then 1 else 0) ∧
    I.EnergyConstrained (fun _ t ↦ if t = 0 then 1 else 0) := by
  refine ⟨I.rateConstrained_iff.mpr ⟨fun i t _ _ ↦ ?_, fun i t hna ↦ ?_⟩,
    I.energyConstrained_iff.mpr fun i ↦ ?_⟩
  · split_ifs <;> fin_cases i <;> simp [hrBar]
  · have ht0 : t ≠ 0 := by
      intro ht
      subst ht
      fin_cases i <;> exact hna (by simp [ha, hd])
    simp [ht0]
  · rw [witness_timeHorizon_two hT, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    fin_cases i <;> simp [he]

/-- Concrete two-EV instance in the high station power regime
($\sum_{i \in \mathscr{V}_t} \bar{r}_i \le P(t)$). -/
def highPowerWitnessInstance : Instance (Fin 2) where
  T := 2
  a := ![0, 0]
  d := ![1, 2]
  e := ![1, 1]
  rBar := ![1, 1]
  P _ := 2
  rBarMin := 1
  rBarMax := 1
  PMin := 2
  PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le _ := le_rfl
  le_PMax _ := le_rfl

/-- Non-vacuity witness for `sLLF_isFeasibleOn_of_sum_rBar_le_P` on `highPowerWitnessInstance`. -/
theorem highPower_nonvacuous_witness :
    (∀ t ∈ highPowerWitnessInstance.timeHorizon,
      ∑ i ∈ highPowerWitnessInstance.activeEVs t, highPowerWitnessInstance.rBar i ≤
        highPowerWitnessInstance.P t) ∧
    highPowerWitnessInstance.IsOfflineFeasible ∧
    sLLF.IsFeasibleOn highPowerWitnessInstance := by
  let I := highPowerWitnessInstance
  have hP : ∀ t ∈ I.timeHorizon, ∑ i ∈ I.activeEVs t, I.rBar i ≤ I.P t := fun t _ ↦ by
    calc
      ∑ i ∈ I.activeEVs t, I.rBar i ≤ ∑ i : Fin 2, I.rBar i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ I.rBar_nonneg i
      _ = 2 := by rw [Fin.sum_univ_two]; norm_num [I, highPowerWitnessInstance]
      _ = I.P t := rfl
  let rStar : Fin 2 → ℕ → ℝ := fun _ t ↦ if t = 0 then 1 else 0
  have hre := twoEV_pulse_rate_energy (I := I) rfl rfl rfl rfl rfl
  have hI : I.IsOfflineFeasible := by
    refine Instance.isOfflineFeasible_iff.mpr
      ⟨rStar, I.isFeasibleSchedule_iff.mpr ⟨hre.1, ?_, hre.2⟩⟩
    rw [I.powerConstrained_iff]
    intro t _
    rw [Fin.sum_univ_two]
    dsimp [rStar, I, highPowerWitnessInstance]
    split_ifs <;> norm_num
  exact ⟨hP, hI, sLLF_isFeasibleOn_of_sum_rBar_le_P I hP hI⟩

/-- Concrete two-EV instance in the low station power regime ($P(t) \le \bar{r}_i$) requiring
deadline prioritization. -/
def edfWitnessInstance : Instance (Fin 2) where
  T := 2
  a := ![0, 0]
  d := ![1, 2]
  e := ![1, 1]
  rBar := ![2, 2]
  P _ := 1
  rBarMin := 2
  rBarMax := 2
  PMin := 1
  PMax := 1
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le _ := le_rfl
  le_PMax _ := le_rfl

/-- Non-vacuity witness for `edf_isFeasibleOn_of_P_le_rBar` on `edfWitnessInstance`. -/
theorem edf_nonvacuous_witness :
    (∀ t ∈ edfWitnessInstance.timeHorizon,
      ∀ i ∈ edfWitnessInstance.activeEVs t,
        edfWitnessInstance.P t ≤ edfWitnessInstance.rBar i) ∧
    edfWitnessInstance.IsOfflineFeasible ∧
    edf.IsFeasibleOn edfWitnessInstance := by
  let I := edfWitnessInstance
  have hP : ∀ t ∈ I.timeHorizon, ∀ i ∈ I.activeEVs t, I.P t ≤ I.rBar i := fun _ _ i _ ↦ by
    fin_cases i <;> norm_num [I, edfWitnessInstance]
  let rStar : Fin 2 → ℕ → ℝ := fun i t ↦ if (i = 0 ∧ t = 0) ∨ (i = 1 ∧ t = 1) then 1 else 0
  have hI : I.IsOfflineFeasible := by
    refine Instance.isOfflineFeasible_iff.mpr ⟨rStar, I.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · refine I.rateConstrained_iff.mpr ⟨fun i t _ _ ↦ ?_, fun i t hna ↦ ?_⟩
      · dsimp [rStar]
        split_ifs <;> fin_cases i <;> norm_num [I, edfWitnessInstance]
      · dsimp [rStar]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd (by decide) hna
        · rfl
    · refine I.powerConstrained_iff.mpr fun t _ ↦ ?_
      rw [Fin.sum_univ_two]
      dsimp [rStar, I, edfWitnessInstance]
      by_cases ht0 : t = 0 <;> by_cases ht1 : t = 1 <;> simp [ht0, ht1]
    · refine I.energyConstrained_iff.mpr fun i ↦ ?_
      rw [witness_timeHorizon_two (I := I) rfl, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      fin_cases i <;> norm_num [rStar, I, edfWitnessInstance]
  exact ⟨hP, hI, edf_isFeasibleOn_of_P_le_rBar I hP hI⟩

/-- Two-EV instance for the matrix power constraint witness. -/
def matrixWitnessInstance : Instance (Fin 2) where
  T := 2
  a := ![0, 0]
  d := ![1, 2]
  e := ![1, 1]
  rBar := ![1, 1]
  P _ := 2
  rBarMin := 1
  rBarMax := 1
  PMin := 2
  PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le _ := le_rfl
  le_PMax _ := le_rfl

/-- Positive 2x2 constraint matrix $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ for the
matrix constraint witness. -/
def matrixWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, 2]]

/-- Per-row power limits $(2, 3)$ for the matrix constraint witness. -/
def matrixWitnessPvec (l : Fin 2) (_ : ℕ) : ℝ :=
  if l = 0 then 2 else 3

/-- Non-vacuity witness for `Instance.corollary_feasibility_matrix` on `matrixWitnessInstance`,
`matrixWitnessA`, and `matrixWitnessPvec`. -/
theorem matrix_nonvacuous_witness (f : ℝ → ℝ) :
    matrixWitnessInstance.IsMatrixOfflineFeasible matrixWitnessA matrixWitnessPvec ∧
    ∃ r, matrixWitnessInstance.IsMatrixFeasibleSchedule matrixWitnessA matrixWitnessPvec r ∧
      (∀ i, ∀ t ∈ matrixWitnessInstance.timeHorizon,
        0 ≤ matrixWitnessInstance.laxity r i t) ∧
      (∀ i, matrixWitnessInstance.laxity r i matrixWitnessInstance.T = 0) ∧
      matrixWitnessInstance.offlineLaxityObj f r =
        ∑ i : Fin 2, matrixWitnessInstance.rBar i * f 0 ∧
      ∀ r', matrixWitnessInstance.IsMatrixFeasibleSchedule matrixWitnessA matrixWitnessPvec r' →
        matrixWitnessInstance.offlineLaxityObj f r' ≤
          matrixWitnessInstance.offlineLaxityObj f r := by
  let I := matrixWitnessInstance
  let rStar : Fin 2 → ℕ → ℝ := fun _ t ↦ if t = 0 then 1 else 0
  have hre := twoEV_pulse_rate_energy (I := I) rfl rfl rfl rfl rfl
  have hI : I.IsMatrixOfflineFeasible matrixWitnessA matrixWitnessPvec := by
    refine Instance.isMatrixOfflineFeasible_iff.mpr
      ⟨rStar, I.isMatrixFeasibleSchedule_iff.mpr ⟨hre.1, ?_, hre.2⟩⟩
    refine I.matrixPowerConstrained_iff.mpr fun t _ l ↦ ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases l <;> dsimp [matrixWitnessA, matrixWitnessPvec, rStar] <;> split_ifs <;> norm_num
  exact ⟨hI, I.corollary_feasibility_matrix matrixWitnessA matrixWitnessPvec hI f⟩

end NonVacuityWitnesses

end Papers.arxiv_2102_08610

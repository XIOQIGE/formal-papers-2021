module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Zero-Partition Constraints and Linear Grid Counting for `gauss-lemm` Part (ii)

Provides the interval sign-partition linear constraint (`zeros_sign_partition`, `constTerm`,
`coeffTerm`, `exists_coeffTerm_ne_zero`) and the `O(n^{k-1})` grid-counting bound
(`gridSet_card_le`) used in Proposition `gauss-lemm` Part (ii).
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory Filter Topology Metric Set

public section

section CrossingGrid

private noncomputable def intervalGridPts {k : ℕ} (t : Fin k → unitInterval)
    (i : Fin (k + 2)) : ℝ :=
  if _h0 : i.1 = 0 then 0
  else if _hk : i.1 = k + 1 then 1
  else (t ⟨i.1 - 1, by omega⟩ : ℝ)

private lemma intervalGridPts_zero {k : ℕ} (t : Fin k → unitInterval) :
    intervalGridPts t 0 = 0 := by
  simp [intervalGridPts]

private lemma intervalGridPts_last {k : ℕ} (t : Fin k → unitInterval) :
    intervalGridPts t (Fin.last (k + 1)) = 1 := by
  simp [intervalGridPts]

private lemma intervalGridPts_castSucc_succ {k : ℕ} (t : Fin k → unitInterval) (m : Fin k) :
    intervalGridPts t m.castSucc.succ = (t m : ℝ) := by
  dsimp only [intervalGridPts]
  split_ifs with h0 hk
  · exfalso; simp at h0
  · exfalso; simp at hk; omega
  · rfl

/-- Constant offset in the level-set linear constraint on ordered crossings. -/
noncomputable def constTerm (k : ℕ) (S : Finset (Fin (k + 1))) : ℝ :=
  if ⟨k, Nat.lt_succ_self k⟩ ∈ S then 1 else 0

/-- Linear coefficient on crossing `t_m` in the level-set linear constraint. -/
noncomputable def coeffTerm (k : ℕ) (S : Finset (Fin (k + 1))) (m : Fin k) : ℝ :=
  (if m.castSucc ∈ S then 1 else 0) - (if m.succ ∈ S then 1 else 0)

theorem abs_coeffTerm_le_one {k : ℕ} (S : Finset (Fin (k + 1))) (m : Fin k) :
    |coeffTerm k S m| ≤ 1 := by
  simp only [coeffTerm]
  by_cases h1 : m.castSucc ∈ S <;> by_cases h2 : m.succ ∈ S <;> norm_num [h1, h2]

private lemma intervalGridPts_strictMono {k : ℕ} {t : Fin k → unitInterval}
    (ht_strict : StrictMono t) (ht_pos : ∀ m : Fin k, 0 < (t m : ℝ))
    (ht_lt1 : ∀ m : Fin k, (t m : ℝ) < 1) :
    StrictMono (intervalGridPts t) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  rcases eq_or_ne i.1 0 with h0 | h0
  · have hi0 : i.castSucc = 0 := Fin.ext h0
    rw [hi0, intervalGridPts_zero]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show i.succ = Fin.last 1 from Fin.ext (by simp), intervalGridPts_last]; exact one_pos
    · have hi1 : i.succ = (⟨0, Nat.pos_of_ne_zero hk0⟩ : Fin k).castSucc.succ :=
        Fin.ext (by simp [h0])
      rw [hi1, intervalGridPts_castSucc_succ]
      exact ht_pos _
  · have hi_m : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin k).castSucc.succ :=
      Fin.ext (by simp; omega)
    rw [hi_m, intervalGridPts_castSucc_succ]
    rcases eq_or_ne i.1 k with hik | hik
    · have his : i.succ = Fin.last (k + 1) := Fin.ext (by simp [hik])
      rw [his, intervalGridPts_last]
      exact ht_lt1 _
    · have his : i.succ = (⟨i.1, by omega⟩ : Fin k).castSucc.succ := Fin.ext (by simp)
      rw [his, intervalGridPts_castSucc_succ]
      exact ht_strict (Fin.mk_lt_mk.mpr (by omega))

private lemma sum_interval_eq_const_add_coeff {k : ℕ} (t : Fin k → unitInterval)
    (S : Finset (Fin (k + 1))) :
    ∑ i ∈ S, (intervalGridPts t i.succ - intervalGridPts t i.castSucc) =
      constTerm k S + ∑ m : Fin k, coeffTerm k S m * (t m : ℝ) := by
  classical
  let ind (i : Fin (k + 1)) : ℝ := if i ∈ S then 1 else 0
  have hsplit : ∑ i ∈ S, (intervalGridPts t i.succ - intervalGridPts t i.castSucc) =
      (∑ i : Fin (k + 1), ind i * intervalGridPts t i.succ) -
        (∑ i : Fin (k + 1), ind i * intervalGridPts t i.castSucc) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i ∈ S, (intervalGridPts t i.succ - intervalGridPts t i.castSucc)
        = ∑ i ∈ S, (ind i * intervalGridPts t i.succ - ind i * intervalGridPts t i.castSucc) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [ind, hi]
      _ = ∑ i : Fin (k + 1),
            (ind i * intervalGridPts t i.succ - ind i * intervalGridPts t i.castSucc) :=
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [ind, hi]
  have h1 : ∑ i : Fin (k + 1), ind i * intervalGridPts t i.succ =
      ind (Fin.last k) * 1 + ∑ m : Fin k, ind m.castSucc * (t m : ℝ) := by
    rw [Fin.sum_univ_castSucc, add_comm]
    congr 1
    · rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl, intervalGridPts_last]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [intervalGridPts_castSucc_succ]
  have h2 : ∑ i : Fin (k + 1), ind i * intervalGridPts t i.castSucc =
      0 + ∑ m : Fin k, ind m.succ * (t m : ℝ) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.castSucc_zero, intervalGridPts_zero, mul_zero]
    · exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show m.succ.castSucc = m.castSucc.succ from rfl, intervalGridPts_castSucc_succ]
  rw [hsplit, h1, h2]
  have hsub : (∑ m : Fin k, ind m.castSucc * (t m : ℝ)) -
      (∑ m : Fin k, ind m.succ * (t m : ℝ)) =
      ∑ m : Fin k, coeffTerm k S m * (t m : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [coeffTerm, ind]; ring
  have hc : ind (Fin.last k) * 1 = constTerm k S := by simp [constTerm, ind, Fin.last]
  linarith

private lemma fin_sum_sub_telescoping : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0
  | 0, _ => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have heq : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin k, ((fun j ↦ f j.castSucc) i.succ - (fun j ↦ f j.castSucc) i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← Fin.castSucc_succ]
    rw [heq, fin_sum_sub_telescoping k (fun j ↦ f j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Any nonempty proper subset of `Fin (k + 1)` yields at least one unit coefficient `±1`. -/
theorem exists_coeffTerm_ne_zero {k : ℕ} (S : Finset (Fin (k + 1)))
    (hne : S.Nonempty) (hprop : S ≠ Finset.univ) :
    ∃ m₀ : Fin k, coeffTerm k S m₀ ≠ 0 ∧ |coeffTerm k S m₀| = 1 := by
  by_contra hall
  push Not at hall
  have hstep : ∀ m : Fin k, m.castSucc ∈ S ↔ m.succ ∈ S := fun m ↦ by
    have h0 : coeffTerm k S m = 0 := by
      by_contra hne0
      apply hall m hne0
      simp only [coeffTerm] at hne0 ⊢
      by_cases h1 : m.castSucc ∈ S <;> by_cases h2 : m.succ ∈ S <;> simp [h1, h2] at hne0 ⊢
    simp only [coeffTerm, sub_eq_zero] at h0
    by_cases h1 : m.castSucc ∈ S <;> by_cases h2 : m.succ ∈ S <;> simp [h1, h2] at h0 ⊢
  have hconst : ∀ i : Fin (k + 1), i ∈ S ↔ (0 : Fin (k + 1)) ∈ S := by
    intro i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => rfl
    | succ m ih => exact (hstep ⟨m, by omega⟩).symm.trans (ih (by omega))
  by_cases h0 : (0 : Fin (k + 1)) ∈ S
  · exact hprop (Finset.eq_univ_iff_forall.mpr fun i ↦ (hconst i).mpr h0)
  · obtain ⟨i, hi⟩ := hne
    exact h0 ((hconst i).mp hi)

/-- Sign-interval partition of `{u | α < y u}` between finitely many level crossings `t`. -/
theorem zeros_sign_partition {y : C(unitInterval, ℝ)} {α z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hy0 : y 0 ≠ α) (hy1 : y 1 ≠ α)
    {k : ℕ} (t : Fin k → unitInterval) (ht_strict : StrictMono t)
    (ht_zeros : ∀ u : unitInterval, y u = α ↔ u ∈ Set.range t)
    (hmeas : (volume : Measure unitInterval).real {u : unitInterval | α < y u} = z) :
    ∃ S : Finset (Fin (k + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧
      constTerm k S + ∑ m : Fin k, coeffTerm k S m * (t m : ℝ) = z := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦
    ∃ u : unitInterval,
      intervalGridPts t i.castSucc < u.1 ∧ u.1 < intervalGridPts t i.succ ∧ α < y u
  have ht_pos : ∀ m : Fin k, 0 < (t m : ℝ) := fun m ↦ lt_of_le_of_ne (t m).2.1 fun h ↦ by
    have hm0 : t m = 0 := Subtype.ext h.symm
    exact hy0 (hm0 ▸ (ht_zeros (t m)).mpr ⟨m, rfl⟩)
  have ht_lt1 : ∀ m : Fin k, (t m : ℝ) < 1 := fun m ↦ lt_of_le_of_ne (t m).2.2 fun h ↦ by
    have hm1 : t m = 1 := Subtype.ext h
    exact hy1 (hm1 ▸ (ht_zeros (t m)).mpr ⟨m, rfl⟩)
  have hs_strict : StrictMono (intervalGridPts t) :=
    intervalGridPts_strictMono ht_strict ht_pos ht_lt1
  let I (i : Fin (k + 1)) : Set unitInterval :=
    {u | intervalGridPts t i.castSucc < u.1 ∧ u.1 < intervalGridPts t i.succ}
  let F : Set unitInterval := {u | ∃ i : Fin (k + 2), u.1 = intervalGridPts t i}
  have hF_zero : (volume : Measure unitInterval) F = 0 := by
    have hF_sub : F ⊆ Subtype.val ⁻¹' Set.range (intervalGridPts t) :=
      fun u ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩
    exact ((Set.finite_range (intervalGridPts t)).preimage
      Subtype.val_injective.injOn).subset hF_sub |>.measure_zero _
  have hI_meas : ∀ i : Fin (k + 1), MeasurableSet (I i) := fun i ↦
    (isOpen_Ioi.preimage continuous_subtype_val).measurableSet.inter
      (isOpen_Iio.preimage continuous_subtype_val).measurableSet
  have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_iff]
    intro u ⟨hui, huj⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : intervalGridPts t i.succ ≤ intervalGridPts t j.castSucc :=
        hs_strict.monotone (by change i.1 + 1 ≤ j.1; exact hlt)
      linarith [hui.2, huj.1]
    · have hle : intervalGridPts t j.succ ≤ intervalGridPts t i.castSucc :=
        hs_strict.monotone (by change j.1 + 1 ≤ i.1; exact hlt)
      linarith [hui.1, huj.2]
  have hI_sign : ∀ i ∈ S, ∀ u ∈ I i, α < y u := by
    intro i hi u hu
    obtain ⟨u₀, hu₀_1, hu₀_2, hyu₀⟩ := (Finset.mem_filter.mp hi).2
    by_contra hle
    rw [not_lt] at hle
    have hne : y u ≠ α := fun h ↦ by
      obtain ⟨m, hm⟩ := (ht_zeros u).mp h
      have hsm : intervalGridPts t m.castSucc.succ = u.1 :=
        (intervalGridPts_castSucc_succ t m).trans (congrArg Subtype.val hm)
      have h1 : i.castSucc < m.castSucc.succ := hs_strict.lt_iff_lt.mp (hsm ▸ hu.1)
      have h2 : m.castSucc.succ < i.succ := hs_strict.lt_iff_lt.mp (hsm ▸ hu.2)
      change i.1 < m.1 + 1 at h1; change m.1 + 1 < i.1 + 1 at h2; omega
    have hlt_y : y u < α := lt_of_le_of_ne hle hne
    have hcont : Continuous (Set.IccExtend zero_le_one y) := y.continuous.comp continuous_projIcc
    have hex_zero : ∃ w : ℝ, min u.1 u₀.1 ≤ w ∧ w ≤ max u.1 u₀.1 ∧
        Set.IccExtend zero_le_one y w = α := by
      rcases le_total u.1 u₀.1 with hu_le | hu_le
      · have hivt : α ∈ Set.IccExtend zero_le_one y '' Set.Icc u.1 u₀.1 :=
          intermediate_value_Icc hu_le hcont.continuousOn
            ⟨by rw [Set.IccExtend_of_mem zero_le_one y u.2]; exact hlt_y.le,
              by rw [Set.IccExtend_of_mem zero_le_one y u₀.2]; exact hyu₀.le⟩
        obtain ⟨w, ⟨hw1, hw2⟩, hwy⟩ := hivt
        exact ⟨w, min_le_of_left_le hw1, le_max_of_le_right hw2, hwy⟩
      · have hivt : α ∈ Set.IccExtend zero_le_one y '' Set.Icc u₀.1 u.1 :=
          intermediate_value_Icc' hu_le hcont.continuousOn
            ⟨by rw [Set.IccExtend_of_mem zero_le_one y u.2]; exact hlt_y.le,
              by rw [Set.IccExtend_of_mem zero_le_one y u₀.2]; exact hyu₀.le⟩
        obtain ⟨w, ⟨hw1, hw2⟩, hwy⟩ := hivt
        exact ⟨w, min_le_of_right_le hw1, le_max_of_le_left hw2, hwy⟩
    obtain ⟨w, hw1, hw2, hwy⟩ := hex_zero
    have hw01 : w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_min u.2.1 u₀.2.1).trans hw1, hw2.trans (max_le u.2.2 u₀.2.2)⟩
    have hyw : y ⟨w, hw01⟩ = α := by rwa [← Set.IccExtend_of_mem zero_le_one y hw01]
    obtain ⟨m, hm⟩ := (ht_zeros ⟨w, hw01⟩).mp hyw
    have hsm : intervalGridPts t m.castSucc.succ = w :=
      (intervalGridPts_castSucc_succ t m).trans (congrArg Subtype.val hm)
    have h1 : intervalGridPts t i.castSucc < w := (lt_min hu.1 hu₀_1).trans_le hw1
    have h2 : w < intervalGridPts t i.succ := hw2.trans_lt (max_lt hu.2 hu₀_2)
    have hlt1 : i.castSucc < m.castSucc.succ := hs_strict.lt_iff_lt.mp (hsm ▸ h1)
    have hlt2 : m.castSucc.succ < i.succ := hs_strict.lt_iff_lt.mp (hsm ▸ h2)
    change i.1 < m.1 + 1 at hlt1; change m.1 + 1 < i.1 + 1 at hlt2; omega
  have hcover : ∀ u : unitInterval, u ∉ F → ∃ i : Fin (k + 1), u ∈ I i := by
    intro u huF
    have h0 : intervalGridPts t 0 < u.1 :=
      lt_of_le_of_ne ((intervalGridPts_zero t).symm ▸ u.2.1) fun h ↦ huF ⟨0, h.symm⟩
    have hlast : u.1 < intervalGridPts t (Fin.last (k + 1)) :=
      lt_of_le_of_ne ((intervalGridPts_last t).symm ▸ u.2.2)
        fun h ↦ huF ⟨Fin.last (k + 1), h⟩
    let J : Finset (Fin (k + 2)) := Finset.univ.filter fun j ↦ intervalGridPts t j < u.1
    have hJ : J.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    let j₀ := J.max' hJ
    have hj₀ : intervalGridPts t j₀ < u.1 := (Finset.mem_filter.mp (J.max'_mem hJ)).2
    have hj₀_lt : j₀ < Fin.last (k + 1) :=
      lt_of_le_of_ne (Fin.le_last j₀) fun h ↦ by rw [h] at hj₀; linarith
    let i : Fin (k + 1) := ⟨j₀.1, hj₀_lt⟩
    refine ⟨i, hj₀, lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) fun heq ↦ huF ⟨i.succ, heq⟩⟩
    have hle := J.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    change j₀.1 + 1 ≤ j₀.1 at hle; omega
  have hae_eq :
      {u : unitInterval | α < y u} =ᵐ[(volume : Measure unitInterval)] ⋃ i ∈ S, I i := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) hF_zero
    by_contra huF
    obtain ⟨i, hui⟩ := hcover u huF
    by_cases hiS : i ∈ S
    · exact hu ⟨fun _ ↦ Set.mem_biUnion hiS hui,
        fun _ ↦ Set.mem_ofPred_eq.mpr (hI_sign i hiS u hui)⟩
    · have hnot : ¬(α < y u) :=
        fun hyu ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hui.1, hui.2, hyu⟩)
      have hnotU : u ∉ ⋃ j ∈ S, I j := fun h ↦ by
        obtain ⟨j, hjS, huj⟩ := Set.mem_iUnion₂.mp h
        rcases eq_or_ne i j with rfl | hij
        · exact hiS hjS
        · exact (Set.disjoint_iff.mp (hI_disj hij)) ⟨hui, huj⟩
      exact hu ⟨fun h ↦ absurd (Set.mem_ofPred_eq.mp h) hnot, fun h ↦ absurd h hnotU⟩
  have hI_vol : ∀ i : Fin (k + 1),
      (volume : Measure unitInterval).real (I i) =
        intervalGridPts t i.succ - intervalGridPts t i.castSucc := by
    intro i
    have hs0 : 0 ≤ intervalGridPts t i.castSucc :=
      (intervalGridPts_zero t) ▸ hs_strict.monotone (Fin.zero_le _)
    have hs1 : intervalGridPts t i.succ ≤ 1 :=
      (intervalGridPts_last t) ▸ hs_strict.monotone (Fin.le_last _)
    have hlt_i : intervalGridPts t i.castSucc < intervalGridPts t i.succ :=
      hs_strict (Fin.castSucc_lt_succ)
    let a : unitInterval := ⟨intervalGridPts t i.castSucc, hs0, hlt_i.le.trans hs1⟩
    let b : unitInterval := ⟨intervalGridPts t i.succ, hs0.trans hlt_i.le, hs1⟩
    have hI_eq : I i = Set.Ioo a b := by ext u; rfl
    rw [hI_eq, Measure.real_def, unitInterval.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlt_i.le)]
  have hsum_z : ∑ i ∈ S, (intervalGridPts t i.succ - intervalGridPts t i.castSucc) = z := by
    rw [← hmeas, measureReal_congr hae_eq,
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hI_disj hij) (fun i _ ↦ hI_meas i)]
    exact Finset.sum_congr rfl fun i _ ↦ (hI_vol i).symm
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum_z
    linarith
  have hS_prop : S ≠ Finset.univ := by
    intro h
    rw [h] at hsum_z
    have htot :
        ∑ i : Fin (k + 1), (intervalGridPts t i.succ - intervalGridPts t i.castSucc) = 1 := by
      rw [fin_sum_sub_telescoping (k + 1) (intervalGridPts t), intervalGridPts_last,
        intervalGridPts_zero, sub_zero]
    linarith
  exact ⟨S, hS_ne, hS_prop, (sum_interval_eq_const_add_coeff t S).symm.trans hsum_z⟩

/-- Cardinality bound `(2k + 1) n^{k-1}` on grid tuples near a linear hyperplane. -/
theorem gridSet_card_le {k n : ℕ}
    (c₀ z : ℝ) (a : Fin k → ℝ) (m₀ : Fin k) (hm₀ : |a m₀| = 1) :
    (Finset.univ.filter fun j : Fin k → Fin n ↦
      |(n : ℝ) * c₀ + ∑ m : Fin k, a m * (j m : ℝ) - (n : ℝ) * z| ≤ (k : ℝ)).card ≤
      (2 * k + 1) * n ^ (k - 1) := by
  classical
  let G := Finset.univ.filter fun j : Fin k → Fin n ↦
    |(n : ℝ) * c₀ + ∑ m : Fin k, a m * (j m : ℝ) - (n : ℝ) * z| ≤ (k : ℝ)
  let π : (Fin k → Fin n) → (Finset.univ.erase m₀ → Fin n) := fun j m ↦ j m.1
  have hcard_base : (G.image π).card ≤ n ^ (k - 1) := by
    calc (G.image π).card ≤ Fintype.card (Finset.univ.erase m₀ → Fin n) := Finset.card_le_univ _
      _ = n ^ (Finset.univ.erase m₀).card := by simp
      _ = n ^ (k - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_fin]
  have hcard_fiber : ∀ u ∈ G.image π, (G.filter fun j ↦ π j = u).card ≤ 2 * k + 1 := by
    intro u hu
    let F := G.filter fun j ↦ π j = u
    have hF_ne : F.Nonempty := by
      obtain ⟨j, hjG, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨j, Finset.mem_filter.mpr ⟨hjG, rfl⟩⟩
    let vals : Finset ℕ := F.image fun j ↦ (j m₀).1
    have hvals_ne : vals.Nonempty := hF_ne.image _
    let q₀ : ℕ := vals.min' hvals_ne
    have hF_inj : Set.InjOn (fun j : Fin k → Fin n ↦ (j m₀).1) (F : Set (Fin k → Fin n)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      ext m
      by_cases hm : m = m₀
      · subst hm; exact heq
      · have hmem : m ∈ Finset.univ.erase m₀ := Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩
        have h1 : π j₁ ⟨m, hmem⟩ = u ⟨m, hmem⟩ := congrFun (Finset.mem_filter.mp hj₁).2 ⟨m, hmem⟩
        have h2 : π j₂ ⟨m, hmem⟩ = u ⟨m, hmem⟩ := congrFun (Finset.mem_filter.mp hj₂).2 ⟨m, hmem⟩
        exact congrArg Fin.val (h1.trans h2.symm)
    have hF_sub : F.image (fun j ↦ (j m₀).1) ⊆ Finset.Icc q₀ (q₀ + 2 * k) := by
      intro q hq
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨j₀, hj₀, hq₀⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
      have hj₁G := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).2
      have hj₀G := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₀).1).2
      have hπ : π j₁ = π j₀ := (Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₀).2.symm
      have hdiff_sum : ∑ m : Fin k, a m * (j₁ m : ℝ) - ∑ m : Fin k, a m * (j₀ m : ℝ) =
          a m₀ * ((j₁ m₀ : ℝ) - (j₀ m₀ : ℝ)) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m₀]
        · ring
        · intro m _ hm
          have hmem : m ∈ Finset.univ.erase m₀ := Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩
          have hjm : (j₁ m : ℝ) = (j₀ m : ℝ) :=
            congrArg (Nat.cast (R := ℝ)) (congrArg Fin.val (congrFun hπ ⟨m, hmem⟩))
          rw [hjm, sub_self]
        · intro hm; exact absurd (Finset.mem_univ m₀) hm
      have habs_diff : |a m₀ * ((j₁ m₀ : ℝ) - (j₀ m₀ : ℝ))| ≤ 2 * (k : ℝ) := by
        have h1 : ((n : ℝ) * c₀ + ∑ m, a m * (j₁ m : ℝ) - (n : ℝ) * z) -
            ((n : ℝ) * c₀ + ∑ m, a m * (j₀ m : ℝ) - (n : ℝ) * z) =
            a m₀ * ((j₁ m₀ : ℝ) - (j₀ m₀ : ℝ)) := by
          linarith [hdiff_sum]
        rw [← h1]
        exact (abs_sub _ _).trans (by linarith [hj₁G, hj₀G])
      rw [abs_mul, hm₀, one_mul] at habs_diff
      have hq₀_le : q₀ ≤ (j₁ m₀).1 := Finset.min'_le vals _ (Finset.mem_image_of_mem _ hj₁)
      have hq₀' : ((j₀ m₀ : ℕ) : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq₀
      have hnat_le : (j₁ m₀).1 ≤ q₀ + 2 * k := by
        have hle_real : ((j₁ m₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) + 2 * (k : ℝ) := by
          linarith [(abs_le.mp habs_diff).2, hq₀']
        exact_mod_cast hle_real
      exact Finset.mem_Icc.mpr ⟨hq₀_le, hnat_le⟩
    calc F.card = (F.image (fun j ↦ (j m₀).1)).card := (Finset.card_image_of_injOn hF_inj).symm
      _ ≤ (Finset.Icc q₀ (q₀ + 2 * k)).card := Finset.card_le_card hF_sub
      _ = 2 * k + 1 := by simp [Nat.card_Icc]; omega
  calc G.card = ∑ u ∈ G.image π, (G.filter fun j ↦ π j = u).card :=
        Finset.card_eq_sum_card_fiberwise fun j hj ↦ Finset.mem_image_of_mem π hj
    _ ≤ ∑ _u ∈ G.image π, (2 * k + 1) := Finset.sum_le_sum hcard_fiber
    _ = (G.image π).card * (2 * k + 1) := by simp
    _ ≤ n ^ (k - 1) * (2 * k + 1) := Nat.mul_le_mul_right _ hcard_base
    _ = (2 * k + 1) * n ^ (k - 1) := Nat.mul_comm _ _

end CrossingGrid

end

end Papers.arxiv_2105_01412

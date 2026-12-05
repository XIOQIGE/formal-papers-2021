module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00880.AntPathLifting
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ant Random Walk: Radon--Nikodym Lower Bound (Lemma 5.3, Part 2)

This module proves Lemma 5.3, Part 2 for
the multi-particle Ant Random Walk from Dirk Erhard and Guilherme Reis, *Stochastic processes
with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI
`10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.antRnRatio_lower_bound_of_satisfiesA2`: uniform positive lower
  bound $\delta > 0$ on $\frac{d\vec{X}}{d\vec{Y}}(\pi_0^m)$ across all horizons `m`, starting
  states `(x₀, c₀)` obeying the total-flow balance, and monotone prefixes
  $\pi_0^m \in \mathcal{A}^\uparrow(D(x_0, c_0))$ under condition (4.5) (`SatisfiesA2`).

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 5.2 (`\label{lem:AntRW}`, lines 1131--1134,
  and Case 1 of `\label{sec:lem:AntRW}`, lines 1352--1371).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

section Lemma53Lower

variable {V : Type*}

private lemma one_add_inv_ge_exp_neg {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  have h1x : 0 < 1 + x := by linarith
  rw [inv_eq_one_div, le_div_iff₀ h1x]
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-x)).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma count_fin_lt_succ (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((Finset.range (k + 1)).filter P).card =
      ((Finset.range k).filter P).card + if P k then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hk
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma antLiftPrefix_entry_formula [DecidableEq V] {G : SimpleGraph V} {N : ℕ}
    [NeZero N] {x₀ : Fin N → V} {c₀ : V → V → ℤ} {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (v w : V) (r : ℕ)
    (hr : r ≤ m) :
    let D := antStopDigraph G x₀ c₀
    let mv : ℕ → V := fun t ↦ if ht : t < m then π ⟨t, Nat.lt_succ_of_lt ht⟩
      (antStepMover D π ⟨t, ht⟩) else v
    let ar : ℕ → V := fun t ↦ if ht : t < m then π ⟨t + 1, Nat.succ_lt_succ ht⟩
      (antStepMover D π ⟨t, ht⟩) else v
    (antLiftPrefix c₀ π ⟨r, Nat.lt_succ_of_le hr⟩).2 v w =
      c₀ v w +
        (((Finset.range r).filter (fun t ↦ mv t = v ∧ ar t = w)).card : ℤ) -
        (((Finset.range r).filter (fun t ↦ mv t = w ∧ ar t = v)).card : ℤ) := by
  classical
  intro D mv ar
  induction r with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, antLiftPrefix_zero]
    simp
  | succ r ih =>
    have hr_lt : r < m := Nat.lt_of_succ_le hr
    have hsucc_fin : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)) =
        (⟨r, hr_lt⟩ : Fin m).succ := rfl
    have hcast_fin : (⟨r, Nat.lt_succ_of_le hr_lt.le⟩ : Fin (m + 1)) =
        (⟨r, hr_lt⟩ : Fin m).castSucc := rfl
    have hih := ih hr_lt.le
    rw [hcast_fin] at hih
    have hstep := antLiftPrefix_step_at_vertex hπ v ⟨r, hr_lt⟩
    dsimp only at hstep
    have hmv_eq : mv r = π (⟨r, hr_lt⟩ : Fin m).castSucc (antStepMover D π ⟨r, hr_lt⟩) := by
      simp [mv, hr_lt]
    have har_eq : ar r = π (⟨r, hr_lt⟩ : Fin m).succ (antStepMover D π ⟨r, hr_lt⟩) := by
      simp [ar, hr_lt]
    have hne_mv : mv r ≠ ar r := by
      rw [hmv_eq, har_eq]
      exact (antStopDigraph_isLoopless G x₀ c₀).ne_of_adj (antStepMover_spec hπ ⟨r, hr_lt⟩).2
    rw [hsucc_fin]
    have h1 := count_fin_lt_succ (fun t ↦ mv t = v ∧ ar t = w) r
    have h2 := count_fin_lt_succ (fun t ↦ mv t = w ∧ ar t = v) r
    by_cases hmv_v : mv r = v
    · have hval := hstep.1 (by rwa [← hmv_eq]) w
      rw [hval, hih]
      by_cases har_w : ar r = w
      · have heq_w : π (⟨r, hr_lt⟩ : Fin m).succ (antStepMover D π ⟨r, hr_lt⟩) = w := by
          rw [← har_eq, har_w]
        have hnot : ¬ (mv r = w ∧ ar r = v) := fun h ↦ hne_mv (by rw [hmv_v, h.2])
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_w h), h1, h2,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hmv_v, har_w⟩ h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        push_cast; ring
      · have hne_w : π (⟨r, hr_lt⟩ : Fin m).succ (antStepMover D π ⟨r, hr_lt⟩) ≠ w := by
          rw [← har_eq]; exact har_w
        have hnot : ¬ (mv r = v ∧ ar r = w) := fun h ↦ har_w h.2
        have hnot2 : ¬ (mv r = w ∧ ar r = v) := fun h ↦ hne_mv (by rw [hmv_v, h.2])
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_w), h1, h2,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
        push_cast; ring
    · by_cases har_v : ar r = v
      · have hval := hstep.2.1 (by rwa [← har_eq]) w
        rw [hval, hih]
        by_cases hmv_w : mv r = w
        · have heq_u : π (⟨r, hr_lt⟩ : Fin m).castSucc (antStepMover D π ⟨r, hr_lt⟩) = w := by
            rw [← hmv_eq, hmv_w]
          have hnot1 : ¬ (mv r = v ∧ ar r = w) := fun h ↦ hmv_v h.1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq_u h), h1, h2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hmv_w, har_v⟩ h)]
          push_cast; ring
        · have hne_u : π (⟨r, hr_lt⟩ : Fin m).castSucc (antStepMover D π ⟨r, hr_lt⟩) ≠ w := by
            rw [← hmv_eq]; exact hmv_w
          have hnot1 : ¬ (mv r = v ∧ ar r = w) := fun h ↦ hmv_v h.1
          have hnot2 : ¬ (mv r = w ∧ ar r = v) := fun h ↦ hmv_w h.1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_u), h1, h2,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
          push_cast; ring
      · have hval := hstep.2.2 (by rwa [← hmv_eq]) (by rwa [← har_eq]) w
        rw [hval, hih, h1, h2, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hmv_v),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 har_v)]
        push_cast; ring

/-- At any vertex `v`, the ratio sum over all steps `k < m` where `v_k = v` is bounded by
`(4 * N + 1) * B` whenever `SatisfiesA2 G.maxDegree N W₁ W₂` holds with bound `B`. -/
private lemma vertex_ratio_sum_le_of_satisfiesA2 [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    {x₀ x_init : Fin N → V} {c₀ : V → V → ℤ}
    (hc_anti : IsAntisymmCross c₀) (hc_supp : IsSupportedOnGraph G c₀)
    (hflow : ∀ z : V, antTotalFlow G c₀ z =
      (∑ i : Fin N, if x_init i = z then (1 : ℤ) else 0) -
        ∑ i : Fin N, if x₀ i = z then (1 : ℤ) else 0)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d : ℕ, 1 ≤ d → d ≤ G.maxDegree → ∀ φ : ℕ → Fin d → ℤ, IsPhiSeq N d φ →
      Summable (fun n ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) ∧
        (∑' n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) ≤ B)
    {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (v : V) :
    ∑ k ∈ (Finset.univ : Finset (Fin m)).filter
        (fun k ↦ π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k) = v),
      upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
        upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) ≤
      (4 * (N : ℝ) + 1) * B := by
  classical
  let D := antStopDigraph G x₀ c₀
  let mv : Fin m → V := fun k ↦ π k.castSucc (antStepMover D π k)
  let ar : Fin m → V := fun k ↦ π k.succ (antStepMover D π k)
  let depFin : Finset (Fin m) := Finset.univ.filter (fun k ↦ mv k = v)
  by_cases hdep_empty : depFin = ∅
  · change ∑ k ∈ depFin, _ ≤ _
    rw [hdep_empty, Finset.sum_empty]
    positivity
  have hdep_ne : depFin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hdep_empty
  by_cases hall_pos : ∀ w ∈ G.neighborFinset v, 0 < c₀ v w
  · have hzero_sum : ∀ k ∈ depFin,
        upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) = 0 := by
      intro k hk
      have hprop := (antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc).2.2.1
      have hups0 :
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) = 0 := by
        rw [upsilonMinus_neighborSignVec]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw0 : 0 < c₀ v w := hall_pos w hw
        have hw_pos : 0 < (antLiftPrefix c₀ π k.castSucc).2 v w :=
          lt_of_lt_of_le hw0 (hprop v w hw0).2
        simp [not_le.mpr hw_pos]
      rw [hups0, zero_div]
    change ∑ k ∈ depFin, _ ≤ _
    rw [Finset.sum_eq_zero hzero_sum]
    positivity
  push Not at hall_pos
  obtain ⟨uNeg, huNeg_mem, huNeg_le⟩ := hall_pos
  obtain ⟨kAny, hkAny⟩ := hdep_ne
  have hkAny_mv : mv kAny = v := (Finset.mem_filter.mp hkAny).2
  have hadjD_any : D.Adj v (ar kAny) := by
    rw [← hkAny_mv]
    exact (antStepMover_spec hπ kAny).2
  have hadjD_any' := (antStopDigraph_adj G x₀ c₀ v (ar kAny)).mp hadjD_any
  let wPos : V := ar kAny
  have hwPos_mem : wPos ∈ G.neighborFinset v := (G.mem_neighborFinset v _).mpr hadjD_any'.2.2.1
  have hwPos_gt : 0 < c₀ v wPos := hadjD_any'.2.2.2
  have hdeg_pos : 1 ≤ G.degree v := by
    have hcard : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
    have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨wPos, hwPos_mem⟩
    omega
  have hdeg_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  let mvN : ℕ → V := fun t ↦ if ht : t < m then mv ⟨t, ht⟩ else v
  let arN : ℕ → V := fun t ↦ if ht : t < m then ar ⟨t, ht⟩ else v
  let arrFin : Finset (Fin m) := Finset.univ.filter (fun k ↦ ar k = v)
  let P : ℕ := depFin.card
  let Q : ℕ := arrFin.card
  let depEmb : Fin P ↪o Fin m := depFin.orderEmbOfFin rfl
  let arrEmb : Fin Q ↪o Fin m := arrFin.orderEmbOfFin rfl
  let q_of : Fin m → ℕ := fun k ↦ (arrFin.filter (fun t ↦ t < k)).card
  have hq_le_Q : ∀ k : Fin m, q_of k ≤ Q := fun k ↦
    Finset.card_le_card (Finset.filter_subset _ _)
  have hflow_v_eq : ∀ k : Fin m,
      antTotalFlow G (antLiftPrefix c₀ π k.castSucc).2 v =
        antTotalFlow G c₀ v +
          (((depFin.filter (fun t ↦ t < k)).card : ℤ) - (q_of k : ℤ)) := by
    intro k
    rw [antTotalFlow_def]
    have hsum_w : ∑ w ∈ G.neighborFinset v, (antLiftPrefix c₀ π k.castSucc).2 v w =
        ∑ w ∈ G.neighborFinset v, (c₀ v w +
          (((Finset.range k.1).filter (fun t ↦ mvN t = v ∧ arN t = w)).card : ℤ) -
          (((Finset.range k.1).filter (fun t ↦ mvN t = w ∧ arN t = v)).card : ℤ)) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have he := antLiftPrefix_entry_formula hπ v w k.1 (Nat.le_of_lt k.2)
      dsimp only at he
      exact he
    rw [hsum_w]
    simp only [add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← antTotalFlow_def]
    congr 2
    · have hpart_dep : ∑ w ∈ G.neighborFinset v,
            (((Finset.range k.1).filter (fun t ↦ mvN t = v ∧ arN t = w)).card : ℤ) =
          ((Finset.range k.1).filter (fun t ↦ mvN t = v)).card := by
        norm_cast
        have hbi : ∑ w ∈ G.neighborFinset v,
              ((Finset.range k.1).filter (fun t ↦ mvN t = v ∧ arN t = w)).card =
            ((Finset.range k.1).filter (fun t ↦ mvN t = v)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext t
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
              G.mem_neighborFinset]
            constructor
            · rintro ⟨w, _, ht, hmv, _⟩; exact ⟨ht, hmv⟩
            · rintro ⟨ht, hmv⟩
              have ht_m : t < m := lt_trans ht k.2
              have hadjG : G.Adj (mv ⟨t, ht_m⟩) (ar ⟨t, ht_m⟩) :=
                ((antStopDigraph_adj G x₀ c₀ _ _).mp
                  (antStepMover_spec hπ ⟨t, ht_m⟩).2).2.2.1
              have hmv_eq : mvN t = mv ⟨t, ht_m⟩ := by simp [mvN, ht_m]
              have har_eq : arN t = ar ⟨t, ht_m⟩ := by simp [arN, ht_m]
              rw [hmv_eq] at hmv
              exact ⟨ar ⟨t, ht_m⟩, hmv ▸ hadjG, ht, hmv_eq.symm ▸ hmv, har_eq⟩
          · intro w₁ _ w₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [Finset.mem_filter] at ht1 ht2
            exact hne (ht1.2.2.symm.trans ht2.2.2)
        rw [hbi]
      rw [hpart_dep]
      congr 1
      refine Finset.card_bij
        (fun t ht ↦ (⟨t, lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) k.2⟩ : Fin m))
        ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have ht_m : t < m := lt_trans ht.1 k.2
        have hmv_eq : mvN t = mv ⟨t, ht_m⟩ := by simp [mvN, ht_m]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hmv_eq ▸ ht.2⟩, ht.1⟩
      · intro t₁ _ t₂ _ heq; exact congrArg Fin.val heq
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, depFin] at ht
        refine ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.2, by simp [mvN, t.2, ht.1]⟩,
          Fin.ext rfl⟩
    · norm_cast
      have hpart_arr : ∑ w ∈ G.neighborFinset v,
            ((Finset.range k.1).filter (fun t ↦ mvN t = w ∧ arN t = v)).card =
          ((Finset.range k.1).filter (fun t ↦ arN t = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
            G.mem_neighborFinset]
          constructor
          · rintro ⟨w, _, ht, _, har⟩; exact ⟨ht, har⟩
          · rintro ⟨ht, har⟩
            have ht_m : t < m := lt_trans ht k.2
            have hadjG : G.Adj (mv ⟨t, ht_m⟩) (ar ⟨t, ht_m⟩) :=
              ((antStopDigraph_adj G x₀ c₀ _ _).mp
                (antStepMover_spec hπ ⟨t, ht_m⟩).2).2.2.1
            have hmv_eq : mvN t = mv ⟨t, ht_m⟩ := by simp [mvN, ht_m]
            have har_eq : arN t = ar ⟨t, ht_m⟩ := by simp [arN, ht_m]
            rw [har_eq] at har
            exact ⟨mv ⟨t, ht_m⟩, har ▸ hadjG.symm, ht, hmv_eq, har_eq.symm ▸ har⟩
        · intro w₁ _ w₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_filter] at ht1 ht2
          exact hne (ht1.2.1.symm.trans ht2.2.1)
      rw [hpart_arr]
      refine Finset.card_bij
        (fun t ht ↦ (⟨t, lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) k.2⟩ : Fin m))
        ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        have ht_m : t < m := lt_trans ht.1 k.2
        have har_eq : arN t = ar ⟨t, ht_m⟩ := by simp [arN, ht_m]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, har_eq ▸ ht.2⟩, ht.1⟩
      · intro t₁ _ t₂ _ heq; exact congrArg Fin.val heq
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, arrFin] at ht
        refine ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.2, by simp [arN, t.2, ht.1]⟩,
          Fin.ext rfl⟩
  have hflow_c₀_Icc : -(N : ℤ) ≤ antTotalFlow G c₀ v ∧ antTotalFlow G c₀ v ≤ N := by
    have hb := antLiftPrefix_totalFlow_mem_Icc G hflow hπ 0 v
    simpa [antLiftPrefix_zero] using hb
  have hdep_index : ∀ p : Fin P, (depFin.filter (fun t ↦ t < depEmb p)).card = p.1 := by
    intro p
    have hbij : depFin.filter (fun t ↦ t < depEmb p) =
        (Finset.univ.filter (fun q : Fin P ↦ q < p)).map depEmb.toEmbedding := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨ht, hlt⟩
        have hmem_rng : t ∈ Set.range depEmb := by
          simpa [depEmb, Finset.range_orderEmbOfFin] using ht
        obtain ⟨q, rfl⟩ := hmem_rng
        exact ⟨q, depEmb.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨q, hqp, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem depFin rfl q, depEmb.lt_iff_lt.mpr hqp⟩
    rw [hbij, Finset.card_map]
    have hlt_eq : Finset.univ.filter (fun q : Fin P ↦ q < p) =
        (Finset.range p.1).attach.map ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) p.2⟩,
          fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hqp; exact ⟨q.1, hqp, Fin.ext rfl⟩
      · rintro ⟨x, hx, hqx⟩; rw [← hqx]; exact hx
    rw [hlt_eq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have harr_index : ∀ q : Fin Q, (arrFin.filter (fun t ↦ t < arrEmb q)).card = q.1 := by
    intro q
    have hbij : arrFin.filter (fun t ↦ t < arrEmb q) =
        (Finset.univ.filter (fun r : Fin Q ↦ r < q)).map arrEmb.toEmbedding := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨ht, hlt⟩
        have hmem_rng : t ∈ Set.range arrEmb := by
          simpa [arrEmb, Finset.range_orderEmbOfFin] using ht
        obtain ⟨r, rfl⟩ := hmem_rng
        exact ⟨r, arrEmb.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨r, hrq, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem arrFin rfl r, arrEmb.lt_iff_lt.mpr hrq⟩
    rw [hbij, Finset.card_map]
    have hlt_eq : Finset.univ.filter (fun r : Fin Q ↦ r < q) =
        (Finset.range q.1).attach.map ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) q.2⟩,
          fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hrq; exact ⟨r.1, hrq, Fin.ext rfl⟩
      · rintro ⟨x, hx, hrx⟩; rw [← hrx]; exact hx
    rw [hlt_eq, Finset.card_map, Finset.card_attach, Finset.card_range]
  let δ_of : Fin P → ℤ := fun p ↦ (q_of (depEmb p) : ℤ) - (p.1 : ℤ)
  have hδ_mem : ∀ p : Fin P, δ_of p ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
    intro p
    have hfl := hflow_v_eq (depEmb p)
    rw [hdep_index p] at hfl
    have hmem := antLiftPrefix_totalFlow_mem_Icc G hflow hπ (depEmb p).castSucc v
    rw [hfl] at hmem
    rw [Finset.mem_Icc]
    dsimp only [δ_of]
    omega
  have hsum_split : ∑ k ∈ depFin,
        upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) =
      ∑ δ ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
        ∑ p ∈ (Finset.univ : Finset (Fin P)).filter (fun p ↦ δ_of p = δ),
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) /
            upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) := by
    have hbij_dep : ∑ k ∈ depFin,
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
            upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) =
        ∑ p : Fin P,
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) /
            upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ depEmb p) (fun p _ ↦ Finset.orderEmbOfFin_mem depFin rfl p)
        (fun _ _ _ _ h ↦ depEmb.injective h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      have hmem_rng : k ∈ Set.range depEmb := by
        simpa [depEmb, Finset.range_orderEmbOfFin] using hk
      obtain ⟨p, hp⟩ := hmem_rng
      exact ⟨p, Finset.mem_univ p, hp⟩
    rw [hbij_dep]
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) (g := δ_of) (fun p _ ↦ hδ_mem p) _
  have hcard_Icc : (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).card = 4 * N + 1 := by
    rw [Int.card_Icc]; omega
  change ∑ k ∈ depFin, _ ≤ _
  rw [hsum_split]
  calc ∑ δ ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)),
        ∑ p ∈ (Finset.univ : Finset (Fin P)).filter (fun p ↦ δ_of p = δ),
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) /
            upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v)
      ≤ ∑ _δ ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)), B := by
        refine Finset.sum_le_sum fun δ _ ↦ ?_
        let Sδ : Finset (Fin P) := (Finset.univ : Finset (Fin P)).filter (fun p ↦ δ_of p = δ)
        change ∑ p ∈ Sδ, _ ≤ B
        by_cases hS_empty : Sδ = ∅
        · rw [hS_empty, Finset.sum_empty]; exact hB0
        have hS_ne : Sδ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
        let pmin : Fin P := Sδ.min' hS_ne
        let pmax : Fin P := Sδ.max' hS_ne
        have hpmin_mem : δ_of pmin = δ := (Finset.mem_filter.mp (Sδ.min'_mem hS_ne)).2
        have hpmax_mem : δ_of pmax = δ := (Finset.mem_filter.mp (Sδ.max'_mem hS_ne)).2
        let qmin : ℕ := q_of (depEmb pmin)
        have hqmax_eq : q_of (depEmb pmax) = qmin + (pmax.1 - pmin.1) := by
          have hple : pmin.1 ≤ pmax.1 := Sδ.min'_le pmax (Sδ.max'_mem hS_ne)
          dsimp only [δ_of] at hpmin_mem hpmax_mem
          omega
        let stepDep : ℕ → V := fun p_idx ↦
          if hp : p_idx < P then ar (depEmb ⟨p_idx, hp⟩) else wPos
        let stepArr : ℕ → V := fun q_idx ↦
          if hq : q_idx < Q then mv (arrEmb ⟨q_idx, hq⟩) else uNeg
        let vec : ℕ → V → ℤ := fun r z ↦
          (antLiftPrefix c₀ π (depEmb pmin).castSucc).2 v z +
            (((Finset.range r).filter (fun s ↦ stepDep (pmin.1 + s) = z)).card : ℤ) -
            (((Finset.range r).filter (fun s ↦ stepArr (qmin + s) = z)).card : ℤ)
        have hstepDep_gt : ∀ s : ℕ, 0 < c₀ v (stepDep s) := fun s ↦ by
          dsimp only [stepDep]
          split_ifs with hs
          · have hmv_v : mv (depEmb ⟨s, hs⟩) = v :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem depFin rfl ⟨s, hs⟩)).2
            have hadjD : D.Adj v (ar (depEmb ⟨s, hs⟩)) := by
              rw [← hmv_v]
              exact (antStepMover_spec hπ _).2
            exact ((antStopDigraph_adj G x₀ c₀ _ _).mp hadjD).2.2.2
          · exact hwPos_gt
        have hstepArr_le : ∀ s : ℕ, c₀ v (stepArr s) ≤ 0 := fun s ↦ by
          dsimp only [stepArr]
          split_ifs with hs
          · have har_v : ar (arrEmb ⟨s, hs⟩) = v :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem arrFin rfl ⟨s, hs⟩)).2
            have hadjD : D.Adj (mv (arrEmb ⟨s, hs⟩)) v := by
              rw [← har_v]
              exact (antStepMover_spec hπ _).2
            have hc_pos : 0 < c₀ (mv (arrEmb ⟨s, hs⟩)) v :=
              ((antStopDigraph_adj G x₀ c₀ _ _).mp hadjD).2.2.2
            rw [(isAntisymmCross_def c₀).mp hc_anti v (mv (arrEmb ⟨s, hs⟩))]
            omega
          · exact huNeg_le
        have hstepDep_mem : ∀ s : ℕ, stepDep s ∈ G.neighborFinset v := fun s ↦ by
          dsimp only [stepDep]
          split_ifs with hs
          · have hmv_v : mv (depEmb ⟨s, hs⟩) = v :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem depFin rfl ⟨s, hs⟩)).2
            have hadjG : G.Adj v (ar (depEmb ⟨s, hs⟩)) := by
              have h := (antStepMover_spec hπ (depEmb ⟨s, hs⟩)).2
              change D.Adj (mv (depEmb ⟨s, hs⟩)) (ar (depEmb ⟨s, hs⟩)) at h
              rw [hmv_v] at h
              exact ((antStopDigraph_adj G x₀ c₀ _ _).mp h).2.2.1
            exact (G.mem_neighborFinset v _).mpr hadjG
          · exact hwPos_mem
        have hstepArr_mem : ∀ s : ℕ, stepArr s ∈ G.neighborFinset v := fun s ↦ by
          dsimp only [stepArr]
          split_ifs with hs
          · have har_v : ar (arrEmb ⟨s, hs⟩) = v :=
              (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem arrFin rfl ⟨s, hs⟩)).2
            have hadjG : G.Adj v (mv (arrEmb ⟨s, hs⟩)) := by
              have h := (antStepMover_spec hπ (arrEmb ⟨s, hs⟩)).2
              change D.Adj (mv (arrEmb ⟨s, hs⟩)) (ar (arrEmb ⟨s, hs⟩)) at h
              rw [har_v] at h
              exact ((antStopDigraph_adj G x₀ c₀ _ _).mp h).2.2.1.symm
            exact (G.mem_neighborFinset v _).mpr hadjG
          · exact huNeg_mem
        have hstep_ne : ∀ s t : ℕ, stepDep s ≠ stepArr t := fun s t heq ↦ by
          have h1 := hstepDep_gt s
          have h2 := hstepArr_le t
          rw [heq] at h1
          omega
        have hvec_stepDep_pos : ∀ r : ℕ, ∀ w : V, 0 < c₀ v w →
            0 < vec r w := fun r w hw ↦ by
          have hprop := (antLiftPrefix_cross_properties hc_anti hc_supp hπ
            (depEmb pmin).castSucc).2.2.1
          have hle_init : c₀ v w ≤ (antLiftPrefix c₀ π (depEmb pmin).castSucc).2 v w :=
            (hprop v w hw).2
          have hzero_arr : (Finset.range r).filter (fun s ↦ stepArr (qmin + s) = w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro s _ heq
            have hle := hstepArr_le (qmin + s)
            rw [heq] at hle
            omega
          dsimp only [vec]
          rw [hzero_arr, Finset.card_empty, Nat.cast_zero, sub_zero]
          omega
        have hvec_stepArr_nonpos : ∀ r : ℕ, ∀ w : V, c₀ v w ≤ 0 →
            vec r w ≤ 0 := fun r w hw ↦ by
          have hprop := (antLiftPrefix_cross_properties hc_anti hc_supp hπ
            (depEmb pmin).castSucc).2.2.2
          have hle_init : (antLiftPrefix c₀ π (depEmb pmin).castSucc).2 v w ≤ c₀ v w :=
            (hprop v w hw).1
          have hzero_dep : (Finset.range r).filter (fun s ↦ stepDep (pmin.1 + s) = w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro s _ heq
            have hgt := hstepDep_gt (pmin.1 + s)
            rw [heq] at hgt
            omega
          dsimp only [vec]
          rw [hzero_dep, Finset.card_empty, Nat.cast_zero, add_zero]
          omega
        let φ : ℕ → Fin (G.degree v) → ℤ := fun r ↦ neighborSignVec G (fun _ ↦ vec r) v
        have hsum_vec_const : ∀ r : ℕ, ∑ w ∈ G.neighborFinset v, vec r w =
            antTotalFlow G (antLiftPrefix c₀ π (depEmb pmin).castSucc).2 v := by
          intro r
          have hsplit : ∑ w ∈ G.neighborFinset v, vec r w =
              (∑ w ∈ G.neighborFinset v, (antLiftPrefix c₀ π (depEmb pmin).castSucc).2 v w) +
                (∑ w ∈ G.neighborFinset v,
                  (((Finset.range r).filter (fun s ↦ stepDep (pmin.1 + s) = w)).card : ℤ)) -
                ∑ w ∈ G.neighborFinset v,
                  (((Finset.range r).filter (fun s ↦ stepArr (qmin + s) = w)).card : ℤ) := by
            simp only [vec, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hsplit, ← antTotalFlow_def]
          have hd : ∑ w ∈ G.neighborFinset v,
                (((Finset.range r).filter (fun s ↦ stepDep (pmin.1 + s) = w)).card : ℤ) = r := by
            norm_cast
            rw [← Finset.card_biUnion]
            · have heq : (G.neighborFinset v).biUnion
                  (fun w ↦ (Finset.range r).filter (fun s ↦ stepDep (pmin.1 + s) = w)) =
                  Finset.range r := by
                ext s
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
                constructor
                · rintro ⟨_, _, hs, _⟩; exact hs
                · intro hs; exact ⟨stepDep (pmin.1 + s), hstepDep_mem _, hs, rfl⟩
              rw [heq, Finset.card_range]
            · intro w₁ _ w₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro s hs1 hs2
              simp only [Finset.mem_filter] at hs1 hs2
              exact hne (hs1.2.symm.trans hs2.2)
          have ha : ∑ w ∈ G.neighborFinset v,
                (((Finset.range r).filter (fun s ↦ stepArr (qmin + s) = w)).card : ℤ) = r := by
            norm_cast
            rw [← Finset.card_biUnion]
            · have heq : (G.neighborFinset v).biUnion
                  (fun w ↦ (Finset.range r).filter (fun s ↦ stepArr (qmin + s) = w)) =
                  Finset.range r := by
                ext s
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
                constructor
                · rintro ⟨_, _, hs, _⟩; exact hs
                · intro hs; exact ⟨stepArr (qmin + s), hstepArr_mem _, hs, rfl⟩
              rw [heq, Finset.card_range]
            · intro w₁ _ w₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro s hs1 hs2
              simp only [Finset.mem_filter] at hs1 hs2
              exact hne (hs1.2.symm.trans hs2.2)
          rw [hd, ha, add_sub_cancel_right]
        have hφ_phi : IsPhiSeq N (G.degree v) φ := by
          rw [isPhiSeq_def]
          let e := (G.neighborFinset v).equivFin
          have hdeg_card : (G.neighborFinset v).card = G.degree v :=
            G.card_neighborFinset_eq_degree v
          have hφ_at : ∀ r₀ j₀, φ r₀ j₀ =
              vec r₀ ((e.symm (Fin.cast hdeg_card.symm j₀)).1) := by
            intro r₀ j₀
            dsimp only [φ]
            rw [neighborSignVec_def]
            rfl
          have hsum_φ : ∀ r : ℕ, ∑ i : Fin (G.degree v), φ r i =
              antTotalFlow G (antLiftPrefix c₀ π (depEmb pmin).castSucc).2 v := fun r ↦ by
            have h1 : (∑ i : Fin (G.degree v), φ r i) =
                ∑ i : Fin (G.neighborFinset v).card, vec r (e.symm i).1 := by
              refine Finset.sum_bij (fun i _ ↦ Fin.cast hdeg_card.symm i)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ ↦ ⟨Fin.cast hdeg_card j, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun i _ ↦ hφ_at r i)
            rw [h1]
            calc ∑ i : Fin (G.neighborFinset v).card, vec r (e.symm i).1
                = ∑ x : G.neighborFinset v, vec r x.1 :=
                  Equiv.sum_comp e.symm (fun x : G.neighborFinset v ↦ vec r x.1)
              _ = ∑ w ∈ G.neighborFinset v, vec r w := Finset.sum_coe_sort _ _
              _ = _ := hsum_vec_const r
          refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
          · rw [hsum_φ r]
            exact antLiftPrefix_totalFlow_mem_Icc G hflow hπ (depEmb pmin).castSucc v
          · let w₁ := stepDep (pmin.1 + r)
            let w₂ := stepArr (qmin + r)
            let j₁ : Fin (G.degree v) := Fin.cast hdeg_card (e ⟨w₁, hstepDep_mem _⟩)
            let j₂ : Fin (G.degree v) := Fin.cast hdeg_card (e ⟨w₂, hstepArr_mem _⟩)
            have hj₁_eq : ((e.symm (Fin.cast hdeg_card.symm j₁)).1) = w₁ := by
              have hcast : Fin.cast hdeg_card.symm j₁ = e ⟨w₁, hstepDep_mem _⟩ := by
                ext; simp [j₁]
              rw [hcast, e.symm_apply_apply]
            have hj₂_eq : ((e.symm (Fin.cast hdeg_card.symm j₂)).1) = w₂ := by
              have hcast : Fin.cast hdeg_card.symm j₂ = e ⟨w₂, hstepArr_mem _⟩ := by
                ext; simp [j₂]
              rw [hcast, e.symm_apply_apply]
            have hj_eq_iff : ∀ (j : Fin (G.degree v)) (w : V) (hw : w ∈ G.neighborFinset v),
                ((e.symm (Fin.cast hdeg_card.symm j)).1 = w) ↔
                  j = Fin.cast hdeg_card (e ⟨w, hw⟩) := by
              intro j w hw
              constructor
              · intro h
                have hsub : e.symm (Fin.cast hdeg_card.symm j) = ⟨w, hw⟩ := Subtype.ext h
                have hcast : Fin.cast hdeg_card.symm j = e ⟨w, hw⟩ := by
                  have h' := congrArg e hsub
                  rwa [Equiv.apply_symm_apply] at h'
                ext; simpa using congrArg Fin.val hcast
              · rintro rfl
                have hcast : Fin.cast hdeg_card.symm (Fin.cast hdeg_card (e ⟨w, hw⟩)) =
                    e ⟨w, hw⟩ := by ext; simp
                rw [hcast, e.symm_apply_apply]
            have hstep_w : ∀ w : V, vec (r + 1) w = vec r w +
                (if stepDep (pmin.1 + r) = w then (1 : ℤ) else 0) -
                (if stepArr (qmin + r) = w then (1 : ℤ) else 0) := fun w ↦ by
              dsimp only [vec]
              rw [count_fin_lt_succ (fun s ↦ stepDep (pmin.1 + s) = w) r,
                count_fin_lt_succ (fun s ↦ stepArr (qmin + s) = w) r]
              push_cast; ring
            refine ⟨j₁, j₂, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hφ_at r j₁, hj₁_eq]
              exact hvec_stepDep_pos r w₁ (hstepDep_gt _)
            · rw [hφ_at (r + 1) j₁, hφ_at r j₁, hj₁_eq, hstep_w w₁,
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (hstep_ne _ _))]
              ring
            · rw [hφ_at r j₂, hj₂_eq]
              exact hvec_stepArr_nonpos r w₂ (hstepArr_le _)
            · rw [hφ_at (r + 1) j₂, hφ_at r j₂, hj₂_eq, hstep_w w₂,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (hstep_ne _ _)),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              ring
            · intro j hne1 hne2
              rw [hφ_at (r + 1) j, hφ_at r j]
              have hnw1 : (e.symm (Fin.cast hdeg_card.symm j)).1 ≠ w₁ := fun h ↦
                hne1 ((hj_eq_iff j w₁ (hstepDep_mem _)).mp h)
              have hnw2 : (e.symm (Fin.cast hdeg_card.symm j)).1 ≠ w₂ := fun h ↦
                hne2 ((hj_eq_iff j w₂ (hstepArr_mem _)).mp h)
              rw [hstep_w, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnw1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnw2)]
              ring
        have hvec_eq : ∀ p ∈ Sδ, ∀ w : V,
            vec (p.1 - pmin.1) w = (antLiftPrefix c₀ π (depEmb p).castSucc).2 v w := by
          intro p hp w
          have hp_ge : pmin.1 ≤ p.1 := Sδ.min'_le p hp
          have hp_δ : δ_of p = δ := (Finset.mem_filter.mp hp).2
          have hq_eq : q_of (depEmb p) = qmin + (p.1 - pmin.1) := by
            dsimp only [δ_of] at hpmin_mem hp_δ
            omega
          have hk_min := antLiftPrefix_entry_formula hπ v w (depEmb pmin).1
            (Nat.le_of_lt (depEmb pmin).2)
          have hk_p := antLiftPrefix_entry_formula hπ v w (depEmb p).1
            (Nat.le_of_lt (depEmb p).2)
          dsimp only at hk_min hk_p
          have hcast_min : (⟨(depEmb pmin).1, Nat.lt_succ_of_le
              (Nat.le_of_lt (depEmb pmin).2)⟩ : Fin (m + 1)) = (depEmb pmin).castSucc := rfl
          have hcast_p : (⟨(depEmb p).1, Nat.lt_succ_of_le
              (Nat.le_of_lt (depEmb p).2)⟩ : Fin (m + 1)) = (depEmb p).castSucc := rfl
          rw [hcast_min] at hk_min
          rw [hcast_p] at hk_p
          dsimp only [vec]
          have hmvN_congr : (fun t ↦ if ht : t < m then
              π ⟨t, Nat.lt_succ_of_lt ht⟩ (antStepMover D π ⟨t, ht⟩) else v) = mvN := by
            ext t; rfl
          have harN_congr : (fun t ↦ if ht : t < m then
              π ⟨t + 1, Nat.succ_lt_succ ht⟩ (antStepMover D π ⟨t, ht⟩) else v) = arN := by
            ext t; rfl
          have hdep_diff :
              ((Finset.range (depEmb p).1).filter (fun t ↦ mvN t = v ∧ arN t = w)).card =
                ((Finset.range (depEmb pmin).1).filter (fun t ↦ mvN t = v ∧ arN t = w)).card +
                  ((Finset.range (p.1 - pmin.1)).filter
                    (fun s ↦ stepDep (pmin.1 + s) = w)).card := by
            have hle_k : (depEmb pmin).1 ≤ (depEmb p).1 :=
              Fin.val_le_of_le (depEmb.monotone hp_ge)
            have hsplit_range : Finset.range (depEmb p).1 =
                Finset.range (depEmb pmin).1 ∪
                  Finset.Ico (depEmb pmin).1 (depEmb p).1 := by
              ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hsplit_range, Finset.filter_union, Finset.card_union_of_disjoint]
            · congr 1
              refine Finset.card_bij
                (fun t ht ↦ ((depFin.filter (fun u ↦ u < ⟨t, lt_trans
                  (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2 (depEmb p).2⟩)).card) -
                  pmin.1)
                ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_Ico] at ht
                have ht_m : t < m := lt_trans ht.1.2 (depEmb p).2
                have ht_mem : ⟨t, ht_m⟩ ∈ depFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mvN, ht_m] using ht.2.1⟩
                have hmem_rng : (⟨t, ht_m⟩ : Fin m) ∈ Set.range depEmb := by
                  simpa [depEmb, Finset.range_orderEmbOfFin] using ht_mem
                obtain ⟨q, hq⟩ := hmem_rng
                have hlt1 : depEmb pmin ≤ depEmb q := by
                  rw [hq]; exact Fin.mk_le_mk.mpr ht.1.1
                have hlt2 : depEmb q < depEmb p := by
                  rw [hq]; exact Fin.mk_lt_mk.mpr ht.1.2
                have hqp_ge : pmin ≤ q := depEmb.le_iff_le.mp hlt1
                have hqp_lt : q < p := depEmb.lt_iff_lt.mp hlt2
                have hidx := hdep_index q
                have hcard_eq : (depFin.filter (fun u ↦ u < ⟨t, ht_m⟩)).card = q.1 := by
                  rw [← hq]; exact hidx
                rw [hcard_eq, Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, ?_⟩
                have hps : pmin.1 + (q.1 - pmin.1) = q.1 := by omega
                have hqp_ltP : q.1 < P := q.2
                dsimp only [stepDep]
                rw [hps, dite_eq_left hqp_ltP]
                have har_eq : arN t = ar ⟨t, ht_m⟩ := by simp [arN, ht_m]
                have hqfin : (⟨q.1, hqp_ltP⟩ : Fin P) = q := Fin.ext rfl
                rw [hqfin, hq, ← har_eq]
                exact ht.2.2
              · intro t₁ ht₁ t₂ ht₂ heq
                simp only [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
                have ht₁_m : t₁ < m := lt_trans ht₁.1.2 (depEmb p).2
                have ht₂_m : t₂ < m := lt_trans ht₂.1.2 (depEmb p).2
                have hm₁ : (⟨t₁, ht₁_m⟩ : Fin m) ∈ depFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mvN, ht₁_m] using ht₁.2.1⟩
                have hm₂ : (⟨t₂, ht₂_m⟩ : Fin m) ∈ depFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mvN, ht₂_m] using ht₂.2.1⟩
                obtain ⟨q₁, hq₁⟩ := (by simpa [depEmb, Finset.range_orderEmbOfFin] using hm₁ :
                  (⟨t₁, ht₁_m⟩ : Fin m) ∈ Set.range depEmb)
                obtain ⟨q₂, hq₂⟩ := (by simpa [depEmb, Finset.range_orderEmbOfFin] using hm₂ :
                  (⟨t₂, ht₂_m⟩ : Fin m) ∈ Set.range depEmb)
                have h1ge : pmin ≤ q₁ := depEmb.le_iff_le.mp (hq₁.symm ▸ Fin.mk_le_mk.mpr ht₁.1.1)
                have h2ge : pmin ≤ q₂ := depEmb.le_iff_le.mp (hq₂.symm ▸ Fin.mk_le_mk.mpr ht₂.1.1)
                have hc1 : (depFin.filter (fun u ↦ u < ⟨t₁, ht₁_m⟩)).card = q₁.1 := by
                  rw [← hq₁]; exact hdep_index q₁
                have hc2 : (depFin.filter (fun u ↦ u < ⟨t₂, ht₂_m⟩)).card = q₂.1 := by
                  rw [← hq₂]; exact hdep_index q₂
                rw [hc1, hc2] at heq
                have hqeq : q₁ = q₂ := Fin.ext (by omega)
                subst hqeq
                have hteq : (⟨t₁, ht₁_m⟩ : Fin m) = ⟨t₂, ht₂_m⟩ := hq₁.symm.trans hq₂
                exact Fin.val_eq_of_eq hteq
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_range] at hs
                have hqs_lt : pmin.1 + s < P := by omega
                let q : Fin P := ⟨pmin.1 + s, hqs_lt⟩
                have hq_ge : pmin ≤ q := Fin.mk_le_mk.mpr (Nat.le_add_right _ _)
                have hq_lt : q < p := Fin.mk_lt_mk.mpr (by omega)
                have hmem := Finset.orderEmbOfFin_mem depFin rfl q
                have hmv_v : mv (depEmb q) = v := (Finset.mem_filter.mp hmem).2
                have hstep_w : ar (depEmb q) = w := by
                  have h := hs.2
                  dsimp only [stepDep] at h
                  rwa [dite_eq_left hqs_lt] at h
                have hq_val_lt : (depEmb q).1 < (depEmb p).1 := depEmb.strictMono hq_lt
                refine ⟨(depEmb q).1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
                  ⟨Fin.val_le_of_le (depEmb.monotone hq_ge), hq_val_lt⟩,
                  ⟨by simpa [mvN, (depEmb q).2] using hmv_v,
                    by simpa [arN, (depEmb q).2] using hstep_w⟩⟩, ?_⟩
                have hfin : (⟨(depEmb q).1, lt_trans hq_val_lt (depEmb p).2⟩ : Fin m) =
                    depEmb q := Fin.ext rfl
                rw [hfin, hdep_index q]
                dsimp only [q]
                omega
            · rw [Finset.disjoint_left]
              intro t ht1 ht2
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht1 ht2
              omega
          have harr_diff :
              ((Finset.range (depEmb p).1).filter (fun t ↦ mvN t = w ∧ arN t = v)).card =
                ((Finset.range (depEmb pmin).1).filter (fun t ↦ mvN t = w ∧ arN t = v)).card +
                  ((Finset.range (p.1 - pmin.1)).filter
                    (fun s ↦ stepArr (qmin + s) = w)).card := by
            have hle_k : (depEmb pmin).1 ≤ (depEmb p).1 :=
              Fin.val_le_of_le (depEmb.monotone hp_ge)
            have hsplit_range : Finset.range (depEmb p).1 =
                Finset.range (depEmb pmin).1 ∪
                  Finset.Ico (depEmb pmin).1 (depEmb p).1 := by
              ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hsplit_range, Finset.filter_union, Finset.card_union_of_disjoint]
            · congr 1
              refine Finset.card_bij
                (fun t ht ↦ ((arrFin.filter (fun u ↦ u < ⟨t, lt_trans
                  (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2 (depEmb p).2⟩)).card) - qmin)
                ?_ ?_ ?_
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_Ico] at ht
                have ht_m : t < m := lt_trans ht.1.2 (depEmb p).2
                have ht_mem : ⟨t, ht_m⟩ ∈ arrFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [arN, ht_m] using ht.2.2⟩
                obtain ⟨q, hq⟩ := (by simpa [arrEmb, Finset.range_orderEmbOfFin] using ht_mem :
                  (⟨t, ht_m⟩ : Fin m) ∈ Set.range arrEmb)
                have hlt1 : depEmb pmin ≤ arrEmb q := by
                  rw [hq]; exact Fin.mk_le_mk.mpr ht.1.1
                have hlt2 : arrEmb q < depEmb p := by
                  rw [hq]; exact Fin.mk_lt_mk.mpr ht.1.2
                have hqmin_le : qmin ≤ q.1 := by
                  dsimp only [qmin, q_of]
                  rw [← harr_index q]
                  refine Finset.card_le_card fun u hu ↦ ?_
                  simp only [Finset.mem_filter] at hu ⊢
                  exact ⟨hu.1, lt_of_lt_of_le hu.2 hlt1⟩
                have hqp_lt : q.1 < qmin + (p.1 - pmin.1) := by
                  rw [← hq_eq]
                  dsimp only [q_of]
                  rw [← harr_index q]
                  refine Finset.card_lt_card ?_
                  rw [Finset.ssubset_iff_of_subset]
                  · exact ⟨arrEmb q, Finset.mem_filter.mpr ⟨hq ▸ ht_mem, hlt2⟩,
                      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
                  · intro u hu
                    simp only [Finset.mem_filter] at hu ⊢
                    exact ⟨hu.1, lt_trans hu.2 hlt2⟩
                have hidx := harr_index q
                have hcard_eq : (arrFin.filter (fun u ↦ u < ⟨t, ht_m⟩)).card = q.1 := by
                  rw [← hq]; exact hidx
                rw [hcard_eq, Finset.mem_filter, Finset.mem_range]
                refine ⟨by omega, ?_⟩
                have hqs : qmin + (q.1 - qmin) = q.1 := by omega
                have hq_ltQ : q.1 < Q := q.2
                dsimp only [stepArr]
                rw [hqs, dite_eq_left hq_ltQ]
                have hmv_eq : mvN t = mv ⟨t, ht_m⟩ := by simp [mvN, ht_m]
                have hqfin : (⟨q.1, hq_ltQ⟩ : Fin Q) = q := Fin.ext rfl
                rw [hqfin, hq, ← hmv_eq]
                exact ht.2.1
              · intro t₁ ht₁ t₂ ht₂ heq
                simp only [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
                have ht₁_m : t₁ < m := lt_trans ht₁.1.2 (depEmb p).2
                have ht₂_m : t₂ < m := lt_trans ht₂.1.2 (depEmb p).2
                have hm₁ : (⟨t₁, ht₁_m⟩ : Fin m) ∈ arrFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [arN, ht₁_m] using ht₁.2.2⟩
                have hm₂ : (⟨t₂, ht₂_m⟩ : Fin m) ∈ arrFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [arN, ht₂_m] using ht₂.2.2⟩
                obtain ⟨q₁, hq₁⟩ := (by simpa [arrEmb, Finset.range_orderEmbOfFin] using hm₁ :
                  (⟨t₁, ht₁_m⟩ : Fin m) ∈ Set.range arrEmb)
                obtain ⟨q₂, hq₂⟩ := (by simpa [arrEmb, Finset.range_orderEmbOfFin] using hm₂ :
                  (⟨t₂, ht₂_m⟩ : Fin m) ∈ Set.range arrEmb)
                have hqmin1 : qmin ≤ q₁.1 := by
                  dsimp only [qmin, q_of]; rw [← harr_index q₁]
                  refine Finset.card_le_card fun u hu ↦ ?_
                  simp only [Finset.mem_filter] at hu ⊢
                  exact ⟨hu.1, lt_of_lt_of_le hu.2 (hq₁.symm ▸ Fin.mk_le_mk.mpr ht₁.1.1)⟩
                have hqmin2 : qmin ≤ q₂.1 := by
                  dsimp only [qmin, q_of]; rw [← harr_index q₂]
                  refine Finset.card_le_card fun u hu ↦ ?_
                  simp only [Finset.mem_filter] at hu ⊢
                  exact ⟨hu.1, lt_of_lt_of_le hu.2 (hq₂.symm ▸ Fin.mk_le_mk.mpr ht₂.1.1)⟩
                have hc1 : (arrFin.filter (fun u ↦ u < ⟨t₁, ht₁_m⟩)).card = q₁.1 := by
                  rw [← hq₁]; exact harr_index q₁
                have hc2 : (arrFin.filter (fun u ↦ u < ⟨t₂, ht₂_m⟩)).card = q₂.1 := by
                  rw [← hq₂]; exact harr_index q₂
                rw [hc1, hc2] at heq
                have hqeq : q₁ = q₂ := Fin.ext (by omega)
                subst hqeq
                exact Fin.val_eq_of_eq (hq₁.symm.trans hq₂)
              · intro s hs
                simp only [Finset.mem_filter, Finset.mem_range] at hs
                have hs_lt_pm : s < p.1 - pmin.1 := hs.1
                have hple_max : p.1 ≤ pmax.1 := Fin.val_le_of_le (Sδ.le_max' p hp)
                have hqp_max : q_of (depEmb pmax) ≤ Q := hq_le_Q (depEmb pmax)
                have hq_le_Q_s : qmin + s < Q := by omega
                let q : Fin Q := ⟨qmin + s, hq_le_Q_s⟩
                have hq_ge : depEmb pmin ≤ arrEmb q := by
                  by_contra hlt
                  push Not at hlt
                  have hsub : arrFin.filter (fun u ↦ u < arrEmb q) ⊂
                      arrFin.filter (fun u ↦ u < depEmb pmin) := by
                    rw [Finset.ssubset_iff_of_subset]
                    · exact ⟨arrEmb q, Finset.mem_filter.mpr
                        ⟨Finset.orderEmbOfFin_mem arrFin rfl q, hlt⟩,
                        fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩
                    · intro u hu
                      simp only [Finset.mem_filter] at hu ⊢
                      exact ⟨hu.1, lt_trans hu.2 hlt⟩
                  have hc_lt := Finset.card_lt_card hsub
                  rw [harr_index q] at hc_lt
                  change qmin + s < qmin at hc_lt
                  omega
                have hq_lt : arrEmb q < depEmb p := by
                  by_contra hle
                  push Not at hle
                  have hsub : arrFin.filter (fun u ↦ u < depEmb p) ⊆
                      arrFin.filter (fun u ↦ u < arrEmb q) := by
                    intro u hu
                    simp only [Finset.mem_filter] at hu ⊢
                    exact ⟨hu.1, lt_of_lt_of_le hu.2 hle⟩
                  have hc_le := Finset.card_le_card hsub
                  rw [harr_index q] at hc_le
                  change q_of (depEmb p) ≤ qmin + s at hc_le
                  omega
                have hmem := Finset.orderEmbOfFin_mem arrFin rfl q
                have har_v : ar (arrEmb q) = v := (Finset.mem_filter.mp hmem).2
                have hstep_w : mv (arrEmb q) = w := by
                  have h := hs.2
                  dsimp only [stepArr] at h
                  rwa [dite_eq_left hq_le_Q_s] at h
                have hq_val_lt : (arrEmb q).1 < (depEmb p).1 := hq_lt
                refine ⟨(arrEmb q).1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
                  ⟨Fin.val_le_of_le hq_ge, hq_val_lt⟩,
                  ⟨by simpa [mvN, (arrEmb q).2] using hstep_w,
                    by simpa [arN, (arrEmb q).2] using har_v⟩⟩, ?_⟩
                have hfin : (⟨(arrEmb q).1, lt_trans hq_val_lt (depEmb p).2⟩ : Fin m) =
                    arrEmb q := Fin.ext rfl
                rw [hfin, harr_index q]
                dsimp only [q]
                omega
            · rw [Finset.disjoint_left]
              intro t ht1 ht2
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht1 ht2
              omega
          have hsub1 : (Finset.range (depEmb pmin).1).filter
                (fun t ↦ (if ht : t < m then π ⟨t, Nat.lt_succ_of_lt ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = v ∧
                  (if ht : t < m then π ⟨t + 1, Nat.succ_lt_succ ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = w) =
              (Finset.range (depEmb pmin).1).filter (fun t ↦ mvN t = v ∧ arN t = w) := by
            ext t; rfl
          have hsub2 : (Finset.range (depEmb pmin).1).filter
                (fun t ↦ (if ht : t < m then π ⟨t, Nat.lt_succ_of_lt ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = w ∧
                  (if ht : t < m then π ⟨t + 1, Nat.succ_lt_succ ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = v) =
              (Finset.range (depEmb pmin).1).filter (fun t ↦ mvN t = w ∧ arN t = v) := by
            ext t; rfl
          have hsub3 : (Finset.range (depEmb p).1).filter
                (fun t ↦ (if ht : t < m then π ⟨t, Nat.lt_succ_of_lt ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = v ∧
                  (if ht : t < m then π ⟨t + 1, Nat.succ_lt_succ ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = w) =
              (Finset.range (depEmb p).1).filter (fun t ↦ mvN t = v ∧ arN t = w) := by
            ext t; rfl
          have hsub4 : (Finset.range (depEmb p).1).filter
                (fun t ↦ (if ht : t < m then π ⟨t, Nat.lt_succ_of_lt ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = w ∧
                  (if ht : t < m then π ⟨t + 1, Nat.succ_lt_succ ht⟩
                    (antStepMover D π ⟨t, ht⟩) else v) = v) =
              (Finset.range (depEmb p).1).filter (fun t ↦ mvN t = w ∧ arN t = v) := by
            ext t; rfl
          rw [hsub1, hsub2] at hk_min
          rw [hsub3, hsub4] at hk_p
          rw [hk_min, hk_p, hdep_diff, harr_diff]
          push_cast; ring
        rcases hB (G.degree v) hdeg_pos hdeg_le φ hφ_phi with ⟨hφ_sum, hφ_le⟩
        have hstep_eq : ∀ p ∈ Sδ,
            upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) /
              upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v) =
            upsilonMinus W₂ (φ (p.1 - pmin.1)) / upsilonPlus W₁ (φ (p.1 - pmin.1)) := by
          intro p hp
          have hvec_p : neighborSignVec G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v =
              φ (p.1 - pmin.1) := by
            ext i
            dsimp only [φ]
            rw [neighborSignVec_def, neighborSignVec_def]
            exact (hvec_eq p hp _).symm
          rw [hvec_p]
        rw [Finset.sum_congr rfl hstep_eq]
        have hinj_sub : Set.InjOn (fun p : Fin P ↦ p.1 - pmin.1) (Sδ : Set (Fin P)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have hp₁_ge : pmin.1 ≤ p₁.1 := Sδ.min'_le p₁ hp₁
          have hp₂_ge : pmin.1 ≤ p₂.1 := Sδ.min'_le p₂ hp₂
          have hveq : p₁.1 = p₂.1 := by omega
          exact Fin.ext hveq
        have hsum_img :
            ∑ p ∈ Sδ, upsilonMinus W₂ (φ (p.1 - pmin.1)) / upsilonPlus W₁ (φ (p.1 - pmin.1)) =
            ∑ n ∈ Sδ.image (fun p : Fin P ↦ p.1 - pmin.1),
              upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) := by
          symm
          exact Finset.sum_image hinj_sub
        rw [hsum_img]
        have hnn : ∀ n : ℕ, 0 ≤ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) := fun n ↦
          div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ_phi.upsilonPlus_pos hW₁ n).le
        exact (hφ_sum.sum_le_tsum _ fun n _ ↦ hnn n).trans hφ_le
    _ = ((Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (4 * (N : ℝ) + 1) * B := by
        rw [hcard_Icc]; push_cast; ring

/-- Lemma 5.3, Part 2 (`\label{lem:AntRW}`, lines 1131--1134 &
1352--1371): under condition (4.5) (`SatisfiesA2 G.maxDegree N W₁ W₂`), there exists a uniform
positive constant $\delta = \delta(|V|, \Delta(G), W_1, W_2) > 0$ (independent of horizon `m`,
path prefix `π`, and starting state `(x₀, c₀)` satisfying the flow invariant) such that
$\frac{d\vec{X}}{d\vec{Y}}(\pi_0^m) \ge \delta$ for all `m` and all monotone prefixes `π`. -/
theorem antRnRatio_lower_bound_of_satisfiesA2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (hA2 : SatisfiesA2 G.maxDegree N W₁ W₂) :
    ∃ δ > 0, ∀ (x_init x₀ : Fin N → V) (c₀ : V → V → ℤ),
      IsAntisymmCross c₀ → IsSupportedOnGraph G c₀ →
      (∀ z : V, antTotalFlow G c₀ z =
        (∑ i : Fin N, if x_init i = z then (1 : ℤ) else 0) -
          ∑ i : Fin N, if x₀ i = z then (1 : ℤ) else 0) →
      (∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w) →
      ∀ (m : ℕ) (π : Fin (m + 1) → Fin N → V),
        antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π →
        δ ≤ antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π := by
  classical
  obtain ⟨B, hB0, hB⟩ := (satisfiesA2_iff_exists_bound hW₁ hW₂).mp hA2
  set U := (Fintype.card V : ℝ) * ((4 * (N : ℝ) + 1) * B)
  refine ⟨Real.exp (-U), Real.exp_pos (-U),
    fun x_init x₀ c₀ hc_anti hc_supp hflow h_out m π hπ ↦ ?_⟩
  rw [antRnRatio_eq_prod G hdeg N W₁ W₂ hW₁ hW₂ hc_anti hc_supp h_out m hπ]
  let D := antStopDigraph G x₀ c₀
  have hterm_ge : ∀ k : Fin m,
      let v := π k.castSucc (antStepMover D π k)
      let cX := (antLiftPrefix c₀ π k.castSucc).2
      Real.exp (-(upsilonMinus W₂ (neighborSignVec G cX v) /
          upsilonPlus W₁ (neighborSignVec G cX v))) ≤
        (∑ w ∈ G.neighborFinset v, if 0 < cX v w then W₁ (cX v w).toNat else 0) /
          (∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (cX v w)) := by
    intro k v cX
    have hnum_eq : (∑ w ∈ G.neighborFinset v, if 0 < cX v w then W₁ (cX v w).toNat else 0) =
        upsilonPlus W₁ (neighborSignVec G cX v) :=
      (upsilonPlus_neighborSignVec G W₁ cX v).symm
    have hden_eq : (∑ w ∈ G.neighborFinset v, antSignedWeight W₁ W₂ (cX v w)) =
        upsilonPlus W₁ (neighborSignVec G cX v) + upsilonMinus W₂ (neighborSignVec G cX v) :=
      (upsilonPlus_add_upsilonMinus_eq_sum G W₁ W₂ cX v).symm
    have hspec := antStepMover_spec hπ k
    have hadjD : D.Adj v (π k.succ (antStepMover D π k)) := hspec.2
    have hadjD' := (antStopDigraph_adj G x₀ c₀ v _).mp hadjD
    have hprop := (antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc).2.2.1
    have hw_pos : 0 < cX v (π k.succ (antStepMover D π k)) :=
      lt_of_lt_of_le hadjD'.2.2.2 (hprop _ _ hadjD'.2.2.2).2
    have hup_pos : 0 < upsilonPlus W₁ (neighborSignVec G cX v) := by
      rw [← hnum_eq]
      refine Finset.sum_pos' (fun w _ ↦ ?_)
        ⟨_, (G.mem_neighborFinset v _).mpr hadjD'.2.2.1, ?_⟩
      · by_cases hw : 0 < cX v w
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]; exact (hW₁ _).le
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw_pos h)]; exact hW₁ _
    have hmin_nn : 0 ≤ upsilonMinus W₂ (neighborSignVec G cX v) :=
      IsPhiSeq.upsilonMinus_nonneg _ hW₂
    have hfrac_nn : 0 ≤ upsilonMinus W₂ (neighborSignVec G cX v) /
        upsilonPlus W₁ (neighborSignVec G cX v) :=
      div_nonneg hmin_nn hup_pos.le
    rw [hnum_eq, hden_eq]
    have hinv_eq : upsilonPlus W₁ (neighborSignVec G cX v) /
          (upsilonPlus W₁ (neighborSignVec G cX v) + upsilonMinus W₂ (neighborSignVec G cX v)) =
        (1 + upsilonMinus W₂ (neighborSignVec G cX v) /
          upsilonPlus W₁ (neighborSignVec G cX v))⁻¹ := by
      field_simp [hup_pos.ne']
    rw [hinv_eq]
    exact one_add_inv_ge_exp_neg hfrac_nn
  have hprod_ge : ∏ k : Fin m,
        Real.exp (-(upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))))) ≤
      ∏ k : Fin m,
        (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover D π k)),
            if 0 < (antLiftPrefix c₀ π k.castSucc).2
              (π k.castSucc (antStepMover D π k)) w
            then W₁ ((antLiftPrefix c₀ π k.castSucc).2
              (π k.castSucc (antStepMover D π k)) w).toNat else 0) /
          (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover D π k)),
            antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
              (π k.castSucc (antStepMover D π k)) w)) :=
    Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦ hterm_ge k
  refine le_trans ?_ hprod_ge
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hneg : ∑ k : Fin m,
        -(upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k)))) =
      -∑ k : Fin m,
        upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))) := by
    simp
  rw [hneg, neg_le_neg_iff]
  have hfiber : ∑ k : Fin m,
        upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
            (π k.castSucc (antStepMover D π k))) =
      ∑ v : V, ∑ k ∈ (Finset.univ : Finset (Fin m)).filter
          (fun k ↦ π k.castSucc (antStepMover D π k) = v),
        upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) := by
    have hcongr : ∑ v : V, ∑ k ∈ (Finset.univ : Finset (Fin m)).filter
            (fun k ↦ π k.castSucc (antStepMover D π k) = v),
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
            upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) =
        ∑ v : V, ∑ k ∈ (Finset.univ : Finset (Fin m)).filter
            (fun k ↦ π k.castSucc (antStepMover D π k) = v),
          upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
              (π k.castSucc (antStepMover D π k))) /
            upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2
              (π k.castSucc (antStepMover D π k))) := by
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [hcongr]
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun k : Fin m ↦ π k.castSucc (antStepMover D π k)) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfiber]
  calc ∑ v : V, ∑ k ∈ (Finset.univ : Finset (Fin m)).filter
          (fun k ↦ π k.castSucc (antStepMover D π k) = v),
        upsilonMinus W₂ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v) /
          upsilonPlus W₁ (neighborSignVec G (antLiftPrefix c₀ π k.castSucc).2 v)
      ≤ ∑ _v : V, ((4 * (N : ℝ) + 1) * B) :=
        Finset.sum_le_sum fun v _ ↦
          vertex_ratio_sum_le_of_satisfiesA2 G W₁ W₂ hW₁ hW₂ hc_anti hc_supp hflow hB0 hB hπ v
    _ = U := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Lemma53Lower

end Papers.arxiv_2105_00880

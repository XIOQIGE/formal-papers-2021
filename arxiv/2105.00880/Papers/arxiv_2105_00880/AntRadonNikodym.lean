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

public import Papers.arxiv_2105_00880.AntRadonNikodymLower
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Ant Random Walk: Radon--Nikodym Upper Bound (Lemma 5.3, Part 1)

This module proves Lemma 5.3, Part 1 and
Remark 5.4 for the multi-particle Ant Random Walk from Dirk Erhard and Guilherme Reis,
*Stochastic processes with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl. Probab.*,
DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `antRnRatio_eventually_lt_of_bound`: Lemma 5.3, Part 1 with uniform horizon threshold $m_0$
  depending on
  $(\varepsilon, |V|, N, W_1, W_2)$ and an initial positive-flow bound $F_0^+(v) \le F_0$.
- `Papers.arxiv_2105_00880.antRnRatio_eventually_lt`: fixed-initial-state statement of Lemma
  5.3, Part 1 (and Remark 5.4 for arbitrary stopped states $\xi_{\tau_\rho}$).

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 5.2 (`\label{lem:AntRW}`, Remark 5.4, lines
  1127--1130 and 1137--1138, and Case 2 of
  `\label{sec:lem:AntRW}`, lines 1373--1406).
-/

public section

namespace Papers.arxiv_2105_00880

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

section Lemma53Upper

variable {V : Type*}

private lemma one_add_inv_le_exp_neg_half {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    (1 + x)⁻¹ ≤ Real.exp (-(x / 2)) := by
  have h1x : 0 < 1 + x := by linarith
  rw [inv_eq_one_div, div_le_iff₀ h1x]
  have ht0 : 0 ≤ x / 2 := by linarith
  have ht1 : x / 2 ≤ 1 := by linarith
  have hbound := Real.exp_bound (x := x / 2) (n := 4)
    (by rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hsum4 : ∑ m ∈ Finset.range 4, (x / 2) ^ m / m.factorial =
      1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs := (abs_sub_le_iff.mp hbound).1
  rw [hsum4] at habs
  have ht2 : (x / 2) ^ 2 ≤ x / 2 := by nlinarith
  have ht3 : (x / 2) ^ 3 ≤ x / 2 := by nlinarith
  have ht4 : (x / 2) ^ 4 ≤ x / 2 := by nlinarith
  have habs_val : |x / 2| = x / 2 := abs_of_nonneg ht0
  rw [habs_val] at habs
  have hfac : (((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℝ) * ((4 : ℕ) : ℝ))) = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hfac] at habs
  have hexp_le : Real.exp (x / 2) ≤ 1 + x := by linarith
  calc 1 = Real.exp (x / 2) * Real.exp (-(x / 2)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ (1 + x) * Real.exp (-(x / 2)) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = Real.exp (-(x / 2)) * (1 + x) := mul_comm _ _

private lemma one_add_inv_le_exp_min {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    (1 + C * r)⁻¹ ≤ Real.exp (-(min (C / 2) (Real.log 3) * min 1 r)) := by
  set c' : ℝ := min (C / 2) (Real.log 3)
  have hc'_nn : 0 ≤ c' := le_min (by linarith) (Real.log_nonneg (by norm_num))
  have h1Cr : 0 < 1 + C * r := by positivity
  by_cases hle : C * r ≤ 2
  · have h1 := one_add_inv_le_exp_neg_half (mul_nonneg hC.le hr) hle
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    have hcm : c' ≤ C / 2 := min_le_left _ _
    have hrm : min 1 r ≤ r := min_le_right _ _
    calc c' * min 1 r ≤ (C / 2) * r := mul_le_mul hcm hrm (le_min zero_le_one hr) (by linarith)
      _ = C * r / 2 := by ring
  · have hgt : 2 < C * r := lt_of_not_ge hle
    have hinv_le : (1 + C * r)⁻¹ ≤ Real.exp (-Real.log 3) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      rw [inv_le_inv₀ h1Cr (by norm_num)]
      linarith
    refine hinv_le.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    have hcm : c' ≤ Real.log 3 := min_le_right _ _
    have hrm : min 1 r ≤ 1 := min_le_left _ _
    calc c' * min 1 r ≤ Real.log 3 * 1 :=
          mul_le_mul hcm hrm (le_min zero_le_one hr) (Real.log_nonneg (by norm_num))
      _ = Real.log 3 := mul_one _

private lemma not_summable_of_seriesSum_eq_top {W₁ W₂ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k)
    (hW₂ : ∀ k, 0 < W₂ k) (hdiv : seriesSum (fun n ↦ W₂ n / W₁ n) = ⊤) :
    ¬ Summable (fun n ↦ W₂ n / W₁ n) := by
  intro hs
  have hnn : ∀ n, 0 ≤ W₂ n / W₁ n := fun n ↦ div_nonneg (hW₂ n).le (hW₁ n).le
  have hlt := (seriesSum_lt_top_iff hnn).mpr hs
  rw [hdiv] at hlt
  exact lt_irrefl _ hlt

private lemma not_summable_min_one_div {W₁ W₂ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k)
    (hW₂ : ∀ k, 0 < W₂ k) (hdiv : seriesSum (fun n ↦ W₂ n / W₁ n) = ⊤) (M : ℕ) :
    ¬ Summable (fun n : ℕ ↦ min 1 (W₂ (M + n) / W₁ (M + n))) := by
  have hnot := not_summable_of_seriesSum_eq_top hW₁ hW₂ hdiv
  intro hs
  have htend : Filter.Tendsto (fun n : ℕ ↦ min 1 (W₂ (M + n) / W₁ (M + n)))
      Filter.atTop (nhds 0) := hs.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_lt_nhds zero_lt_one))
  have hs_shift : Summable (fun n : ℕ ↦ min 1 (W₂ (M + (n + K)) / W₁ (M + (n + K)))) :=
    (summable_nat_add_iff K).mpr hs
  have heq : (fun n : ℕ ↦ W₂ (M + K + n) / W₁ (M + K + n)) =
      fun n : ℕ ↦ min 1 (W₂ (M + (n + K)) / W₁ (M + (n + K))) := by
    funext n
    have hlt := hK (K + n) (Nat.le_add_right K n)
    have hWlt : W₂ (M + (K + n)) / W₁ (M + (K + n)) < 1 := by
      by_contra hge
      have hmin : min 1 (W₂ (M + (K + n)) / W₁ (M + (K + n))) = 1 :=
        min_eq_left (not_lt.mp hge)
      rw [hmin] at hlt
      exact lt_irrefl 1 hlt
    rw [Nat.add_comm n K, Nat.add_assoc, min_eq_right hWlt.le]
  have hs_tail : Summable (fun n : ℕ ↦ W₂ (n + (M + K)) / W₁ (n + (M + K))) := by
    refine (heq ▸ hs_shift).congr fun n ↦ ?_
    rw [Nat.add_comm]
  exact hnot ((summable_nat_add_iff (M + K)).mp hs_tail)

private lemma sum_antPosFlow_antLiftPrefix [Fintype V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀) {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin m) :
    let D := antStopDigraph G x₀ c₀
    let v := π k.castSucc (antStepMover D π k)
    antPosFlow G (antLiftPrefix c₀ π k.succ).2 v =
      antPosFlow G (antLiftPrefix c₀ π k.castSucc).2 v + 1 := by
  classical
  intro D v
  have hspec := antStepMover_spec hπ k
  set j := antStepMover D π k
  set w := π k.succ j
  have hadjD : D.Adj v w := hspec.2
  have hadjD' := (antStopDigraph_adj G x₀ c₀ v w).mp hadjD
  have hadjG : G.Adj v w := hadjD'.2.2.1
  have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadjG
  have hc₀_pos : 0 < c₀ v w := hadjD'.2.2.2
  have hprop := (antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc).2.2.1
  have hcX_pos : 0 < (antLiftPrefix c₀ π k.castSucc).2 v w :=
    lt_of_lt_of_le hc₀_pos (hprop v w hc₀_pos).2
  have hstep := (antLiftPrefix_step_at_vertex hπ v k).1 rfl
  rw [antPosFlow_def, antPosFlow_def, ← Finset.add_sum_erase _ _ hw_mem,
    ← Finset.add_sum_erase _ _ hw_mem]
  have hw_val : (antLiftPrefix c₀ π k.succ).2 v w =
      (antLiftPrefix c₀ π k.castSucc).2 v w + 1 := by
    have hw_raw := hstep w
    rwa [ite_eq_left rfl] at hw_raw
  have hw_pos1 : 0 < (antLiftPrefix c₀ π k.castSucc).2 v w + 1 := by omega
  have hrest : ∑ z ∈ (G.neighborFinset v).erase w,
        (if 0 < (antLiftPrefix c₀ π k.succ).2 v z then
          (antLiftPrefix c₀ π k.succ).2 v z else 0) =
      ∑ z ∈ (G.neighborFinset v).erase w,
        (if 0 < (antLiftPrefix c₀ π k.castSucc).2 v z then
          (antLiftPrefix c₀ π k.castSucc).2 v z else 0) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzw : w ≠ z := (Finset.ne_of_mem_erase hz).symm
    have heq := hstep z
    rw [ite_eq_right hzw, add_zero] at heq
    rw [heq]
  rw [hrest, hw_val, ite_eq_left hcX_pos, ite_eq_left hw_pos1]
  ring

private lemma antPosFlow_step_at_vertex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀) {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (v : V) (k : Fin m) :
    let D := antStopDigraph G x₀ c₀
    let mv := π k.castSucc (antStepMover D π k)
    antPosFlow G (antLiftPrefix c₀ π k.succ).2 v =
      if mv = v then antPosFlow G (antLiftPrefix c₀ π k.castSucc).2 v + 1
      else antPosFlow G (antLiftPrefix c₀ π k.castSucc).2 v := by
  classical
  intro D mv
  by_cases hmv : mv = v
  · subst hmv
    simpa [ite_true] using sum_antPosFlow_antLiftPrefix G hc_anti hc_supp hπ k
  · rw [ite_eq_right hmv]
    have hstep := antLiftPrefix_step_at_vertex hπ v k
    set j := antStepMover D π k
    set ar := π k.succ j
    have hadjD : D.Adj mv ar := (antStepMover_spec hπ k).2
    have hadjD' := (antStopDigraph_adj G x₀ c₀ mv ar).mp hadjD
    have hanti := antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc
    rw [antPosFlow_def, antPosFlow_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases har : ar = v
    · have hc₀_nonpos : c₀ v mv ≤ 0 := by
        rw [(isAntisymmCross_def c₀).mp hc_anti v mv, ← har]
        have := hadjD'.2.2.2
        omega
      have hcX_nonpos : (antLiftPrefix c₀ π k.castSucc).2 v mv ≤ 0 :=
        le_trans ((hanti.2.2.2 v mv hc₀_nonpos).1) hc₀_nonpos
      have hz_val := hstep.2.1 har z
      by_cases hzm : z = mv
      · have hz_neg : (antLiftPrefix c₀ π k.succ).2 v z ≤ 0 := by
          rw [hz_val, ite_eq_left hzm.symm, hzm]
          omega
        rw [ite_eq_right (not_lt.mpr hz_neg), ite_eq_right (not_lt.mpr (hzm ▸ hcX_nonpos))]
      · rw [hz_val, ite_eq_right (Ne.symm hzm), sub_zero]
    · rw [hstep.2.2 hmv har z]

/-- Positive flow `antPosFlow G c_k v` grows by `+1` exclusively when a particle departs `v`. -/
private lemma antPosFlow_at_step_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {N : ℕ} [NeZero N] {x₀ : Fin N → V} {c₀ : V → V → ℤ} (hc_anti : IsAntisymmCross c₀)
    (hc_supp : IsSupportedOnGraph G c₀) {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (v : V) (k : Fin m) :
    let D := antStopDigraph G x₀ c₀
    antPosFlow G (antLiftPrefix c₀ π k.castSucc).2 v =
      antPosFlow G c₀ v +
        (((Finset.univ : Finset (Fin m)).filter
          (fun t : Fin m ↦ π t.castSucc (antStepMover D π t) = v ∧ t < k)).card : ℤ) := by
  classical
  intro D
  obtain ⟨r, hr⟩ := k
  induction r with
  | zero =>
    have h0 : (⟨0, hr⟩ : Fin m).castSucc = 0 := rfl
    rw [h0, antLiftPrefix_zero]
    have hempty : (Finset.univ : Finset (Fin m)).filter
        (fun t : Fin m ↦ π t.castSucc (antStepMover D π t) = v ∧ t < ⟨0, hr⟩) = ∅ := by
      ext t; simp [Fin.lt_def]
    rw [hempty, Finset.card_empty, Nat.cast_zero, add_zero]
  | succ r ih =>
    have hr_lt : r < m := Nat.lt_of_succ_le (Nat.le_of_lt hr)
    let rk : Fin m := ⟨r, hr_lt⟩
    have hsucc_cast : (⟨r + 1, hr⟩ : Fin m).castSucc = rk.succ := rfl
    rw [hsucc_cast, antPosFlow_step_at_vertex G hc_anti hc_supp hπ v rk, ih hr_lt]
    have hfilt : (Finset.univ : Finset (Fin m)).filter
          (fun t : Fin m ↦ π t.castSucc (antStepMover D π t) = v ∧ t < ⟨r + 1, hr⟩) =
        (if π rk.castSucc (antStepMover D π rk) = v then
          insert rk ((Finset.univ : Finset (Fin m)).filter
            (fun t : Fin m ↦ π t.castSucc (antStepMover D π t) = v ∧ t < rk))
        else (Finset.univ : Finset (Fin m)).filter
          (fun t : Fin m ↦ π t.castSucc (antStepMover D π t) = v ∧ t < rk)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hmv
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, rk]
        constructor
        · rintro ⟨htv, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr ⟨htv, hlt'⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨htv, hlt⟩)
          · exact ⟨hmv, Nat.lt_succ_self r⟩
          · exact ⟨htv, Nat.lt_trans hlt (Nat.lt_succ_self r)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, rk]
        constructor
        · rintro ⟨htv, hlt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨htv, hlt'⟩
          · exfalso; apply hmv; have : rk = t := Fin.ext heq.symm; rwa [this]
        · rintro ⟨htv, hlt⟩
          exact ⟨htv, Nat.lt_trans hlt (Nat.lt_succ_self r)⟩
    rw [hfilt]
    split_ifs with hmv
    · have hnotin : rk ∉ (Finset.univ : Finset (Fin m)).filter
          (fun t : Fin m ↦ π t.castSucc (antStepMover D π t) = v ∧ t < rk) := fun h ↦
        lt_irrefl rk (Finset.mem_filter.mp h).2.2
      rw [Finset.card_insert_of_notMem hnotin]
      push_cast; ring
    · rfl

/-- Stepwise ratio lower bound (`\label{eq:boundW}`, lines 1385--1396) with constant uniform in
`(x_init, x₀, c₀)` at any step `k : Fin m` where `v_k` has a neighbor with `c₀ v_k w ≤ 0`. -/
private lemma step_upsilon_ratio_lower_of_memP [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {N : ℕ} [NeZero N] {W₁ W₂ : ℕ → ℝ} (hW₁ : ∀ k, 0 < W₁ k)
    (hW₂ : ∀ k, 0 < W₂ k) (h1 : MemPLe W₁) (h2 : MemPGe W₂)
    (hshift : ShiftBounded W₂ N) :
    ∃ c₀_ratio > 0, ∀ (x_init x₀ : Fin N → V) (c₀ : V → V → ℤ),
      IsAntisymmCross c₀ → IsSupportedOnGraph G c₀ →
      (∀ z : V, antTotalFlow G c₀ z =
        (∑ i : Fin N, if x_init i = z then (1 : ℤ) else 0) -
          ∑ i : Fin N, if x₀ i = z then (1 : ℤ) else 0) →
      ∀ {m : ℕ} {π : Fin (m + 1) → Fin N → V}
        (_hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π) (k : Fin m),
        let v := π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k)
        let cX := (antLiftPrefix c₀ π k.castSucc).2
        (∃ w : V, G.Adj v w ∧ c₀ v w ≤ 0) →
        c₀_ratio * (W₂ (antPosFlow G cX v).toNat / W₁ (antPosFlow G cX v).toNat) ≤
          upsilonMinus W₂ (neighborSignVec G cX v) / upsilonPlus W₁ (neighborSignVec G cX v) := by
  classical
  have hPLe_unif : ∃ C₁ ≥ 1, ∀ (d : ℕ), 1 ≤ d → d ≤ Fintype.card V →
      ∀ a : Fin d → ℕ, ∑ i : Fin d, W₁ (a i) ≤ C₁ * W₁ (∑ i : Fin d, a i) := by
    have hfun : ∀ d : ℕ, ∃ C > (0 : ℝ), 1 ≤ d →
        ∀ a : Fin d → ℕ, ∑ i : Fin d, W₁ (a i) ≤ C * W₁ (∑ i : Fin d, a i) := fun d ↦ by
      by_cases hd : 1 ≤ d
      · obtain ⟨C, hCpos, hC⟩ := ((memPLe_def W₁).mp h1).2 d hd
        exact ⟨C, hCpos, fun _ ↦ hC⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hd⟩
    choose Cfun hCpos hCspec using hfun
    let Cmax := max 1 ((Finset.range (Fintype.card V + 1)).sup' (by simp) Cfun)
    refine ⟨Cmax, le_max_left _ _, fun d hd₁ hd₂ a ↦ ?_⟩
    have hle : Cfun d ≤ Cmax := le_trans
      (Finset.le_sup' Cfun (Finset.mem_range.mpr (Nat.lt_succ_of_le hd₂))) (le_max_right _ _)
    exact (hCspec d hd₁ a).trans (mul_le_mul_of_nonneg_right hle (hW₁ _).le)
  have hPGe_unif : ∃ c₂ > 0, ∀ (d : ℕ), 1 ≤ d → d ≤ Fintype.card V →
      ∀ a : Fin d → ℕ, c₂ * W₂ (∑ i : Fin d, a i) ≤ ∑ i : Fin d, W₂ (a i) := by
    have hfun : ∀ d : ℕ, ∃ c > (0 : ℝ), 1 ≤ d →
        ∀ a : Fin d → ℕ, c * W₂ (∑ i : Fin d, a i) ≤ ∑ i : Fin d, W₂ (a i) := fun d ↦ by
      by_cases hd : 1 ≤ d
      · obtain ⟨c, hcpos, hc⟩ := ((memPGe_def W₂).mp h2).2 d hd
        exact ⟨c, hcpos, fun _ ↦ hc⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hd⟩
    choose cfun hcpos hcspec using hfun
    let cmin := min 1 ((Finset.range (Fintype.card V + 1)).inf' (by simp) cfun)
    have hcmin_pos : 0 < cmin := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      exact fun d _ ↦ hcpos d
    refine ⟨cmin, hcmin_pos, fun d hd₁ hd₂ a ↦ ?_⟩
    have hle : cmin ≤ cfun d := le_trans (min_le_right _ _)
      (Finset.inf'_le cfun (Finset.mem_range.mpr (Nat.lt_succ_of_le hd₂)))
    exact (mul_le_mul_of_nonneg_right hle (hW₂ _).le).trans (hcspec d hd₁ a)
  obtain ⟨C₁, _, hPLe⟩ := hPLe_unif
  obtain ⟨c₂, hc₂, hPGe⟩ := hPGe_unif
  obtain ⟨Csh, hCsh_pos, hCsh⟩ := (shiftBounded_iff_abs_sub_le W₂ N).mp hshift
  refine ⟨(c₂ / Csh) / C₁, by positivity,
    fun x_init x₀ c₀ hc_anti hc_supp hflow {m} {π} hπ k ⟨wNeg₀, hadjNeg₀, hc₀_neg₀⟩ ↦ ?_⟩
  let D := antStopDigraph G x₀ c₀
  let v := π k.castSucc (antStepMover D π k)
  let cX := (antLiftPrefix c₀ π k.castSucc).2
  have hspec := antStepMover_spec hπ k
  have hadjD' := (antStopDigraph_adj G x₀ c₀ v _).mp hspec.2
  have hcross := antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc
  have hwPos_gt : 0 < cX v (π k.succ (antStepMover D π k)) :=
    lt_of_lt_of_le hadjD'.2.2.2 (hcross.2.2.1 _ _ hadjD'.2.2.2).2
  have hwNeg_le : cX v wNeg₀ ≤ 0 :=
    le_trans ((hcross.2.2.2 _ _ hc₀_neg₀).1) hc₀_neg₀
  let posS : Finset V := (G.neighborFinset v).filter (fun w ↦ 0 < cX v w)
  let negS : Finset V := (G.neighborFinset v).filter (fun w ↦ cX v w ≤ 0)
  have hposS_ne : posS.Nonempty := ⟨π k.succ (antStepMover D π k),
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hadjD'.2.2.1, hwPos_gt⟩⟩
  have hnegS_ne : negS.Nonempty := ⟨wNeg₀,
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hadjNeg₀, hwNeg_le⟩⟩
  have hpos_card1 : 1 ≤ posS.card := Finset.card_pos.mpr hposS_ne
  have hpos_cardV : posS.card ≤ Fintype.card V := Finset.card_le_univ _
  have hneg_card1 : 1 ≤ negS.card := Finset.card_pos.mpr hnegS_ne
  have hneg_cardV : negS.card ≤ Fintype.card V := Finset.card_le_univ _
  have hup_le : upsilonPlus W₁ (neighborSignVec G cX v) ≤
      C₁ * W₁ (antPosFlow G cX v).toNat := by
    rw [upsilonPlus_neighborSignVec, ← Finset.sum_filter]
    change ∑ w ∈ posS, W₁ (cX v w).toNat ≤ _
    let ePos := posS.equivFin
    let aPos : Fin posS.card → ℕ := fun i ↦ (cX v (ePos.symm i).1).toNat
    have hsum_W : ∑ w ∈ posS, W₁ (cX v w).toNat = ∑ i : Fin posS.card, W₁ (aPos i) := by
      rw [← Finset.sum_coe_sort posS (fun w ↦ W₁ (cX v w).toNat),
        ← Equiv.sum_comp ePos.symm (fun x : posS ↦ W₁ (cX v x.1).toNat)]
    have hsum_N : (∑ i : Fin posS.card, aPos i) = (antPosFlow G cX v).toNat := by
      have hint : (∑ i : Fin posS.card, (aPos i : ℤ)) = antPosFlow G cX v := by
        calc ∑ i : Fin posS.card, (aPos i : ℤ)
            = ∑ i : Fin posS.card, cX v (ePos.symm i).1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hgt : 0 < cX v (ePos.symm i).1 := (Finset.mem_filter.mp (ePos.symm i).2).2
              dsimp only [aPos]
              omega
          _ = ∑ x : posS, cX v x.1 := Equiv.sum_comp ePos.symm (fun x : posS ↦ cX v x.1)
          _ = ∑ w ∈ posS, cX v w := Finset.sum_coe_sort posS (fun w ↦ cX v w)
          _ = ∑ w ∈ G.neighborFinset v, if 0 < cX v w then cX v w else 0 := by
              change ∑ w ∈ (G.neighborFinset v).filter (fun w ↦ 0 < cX v w), cX v w = _
              rw [Finset.sum_filter]
          _ = antPosFlow G cX v := (antPosFlow_def G cX v).symm
      have hcast : ((∑ i : Fin posS.card, aPos i : ℕ) : ℤ) = antPosFlow G cX v := by
        simpa using hint
      exact Int.ofNat.inj (hcast.trans (Int.toNat_of_nonneg (antPosFlow_nonneg G cX v)).symm)
    rw [hsum_W, ← hsum_N]
    exact hPLe posS.card hpos_card1 hpos_cardV aPos
  have hmin_ge : c₂ * W₂ (antNegFlow G cX v).toNat ≤
      upsilonMinus W₂ (neighborSignVec G cX v) := by
    rw [upsilonMinus_neighborSignVec, ← Finset.sum_filter]
    change _ ≤ ∑ w ∈ negS, W₂ (-cX v w).toNat
    let eNeg := negS.equivFin
    let aNeg : Fin negS.card → ℕ := fun i ↦ (-cX v (eNeg.symm i).1).toNat
    have hsum_W : ∑ w ∈ negS, W₂ (-cX v w).toNat = ∑ i : Fin negS.card, W₂ (aNeg i) := by
      rw [← Finset.sum_coe_sort negS (fun w ↦ W₂ (-cX v w).toNat),
        ← Equiv.sum_comp eNeg.symm (fun x : negS ↦ W₂ (-cX v x.1).toNat)]
    have hsum_N : (∑ i : Fin negS.card, aNeg i) = (antNegFlow G cX v).toNat := by
      have hint : (∑ i : Fin negS.card, (aNeg i : ℤ)) = antNegFlow G cX v := by
        calc ∑ i : Fin negS.card, (aNeg i : ℤ)
            = ∑ i : Fin negS.card, -cX v (eNeg.symm i).1 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hle : cX v (eNeg.symm i).1 ≤ 0 := (Finset.mem_filter.mp (eNeg.symm i).2).2
              dsimp only [aNeg]
              omega
          _ = ∑ x : negS, -cX v x.1 := Equiv.sum_comp eNeg.symm (fun x : negS ↦ -cX v x.1)
          _ = ∑ w ∈ negS, -cX v w := Finset.sum_coe_sort negS (fun w ↦ -cX v w)
          _ = ∑ w ∈ G.neighborFinset v, if cX v w ≤ 0 then -cX v w else 0 := by
              change ∑ w ∈ (G.neighborFinset v).filter (fun w ↦ cX v w ≤ 0), -cX v w = _
              rw [Finset.sum_filter]
          _ = antNegFlow G cX v := (antNegFlow_def G cX v).symm
      have hcast : ((∑ i : Fin negS.card, aNeg i : ℕ) : ℤ) = antNegFlow G cX v := by
        simpa using hint
      exact Int.ofNat.inj (hcast.trans (Int.toNat_of_nonneg (antNegFlow_nonneg G cX v)).symm)
    rw [hsum_W, ← hsum_N]
    exact hPGe negS.card hneg_card1 hneg_cardV aNeg
  have hshift_F : W₂ (antPosFlow G cX v).toNat ≤ Csh * W₂ (antNegFlow G cX v).toNat := by
    apply hCsh
    have hflow_Icc := antLiftPrefix_totalFlow_mem_Icc G hflow hπ k.castSucc v
    have hsub := antPosFlow_sub_antNegFlow G cX v
    have hnn1 := antPosFlow_nonneg G cX v
    have hnn2 := antNegFlow_nonneg G cX v
    have hc1 : ((antPosFlow G cX v).toNat : ℤ) = antPosFlow G cX v := Int.toNat_of_nonneg hnn1
    have hc2 : ((antNegFlow G cX v).toNat : ℤ) = antNegFlow G cX v := Int.toNat_of_nonneg hnn2
    have hInt : -(N : ℤ) ≤ ((antPosFlow G cX v).toNat : ℤ) - ((antNegFlow G cX v).toNat : ℤ) ∧
        ((antPosFlow G cX v).toNat : ℤ) - ((antNegFlow G cX v).toNat : ℤ) ≤ N := by
      change -(N : ℤ) ≤ antTotalFlow G cX v ∧ antTotalFlow G cX v ≤ N at hflow_Icc
      omega
    rw [abs_le]
    exact ⟨by exact_mod_cast hInt.1, by exact_mod_cast hInt.2⟩
  have hmin_pos_F : (c₂ / Csh) * W₂ (antPosFlow G cX v).toNat ≤
      upsilonMinus W₂ (neighborSignVec G cX v) := by
    have h1 : (c₂ / Csh) * W₂ (antPosFlow G cX v).toNat ≤ c₂ * W₂ (antNegFlow G cX v).toNat := by
      have hdiv : W₂ (antPosFlow G cX v).toNat / Csh ≤ W₂ (antNegFlow G cX v).toNat :=
        (div_le_iff₀' hCsh_pos).mpr hshift_F
      calc (c₂ / Csh) * W₂ (antPosFlow G cX v).toNat
          = c₂ * (W₂ (antPosFlow G cX v).toNat / Csh) := by ring
        _ ≤ c₂ * W₂ (antNegFlow G cX v).toNat := mul_le_mul_of_nonneg_left hdiv hc₂.le
    exact h1.trans hmin_ge
  have hup_pos : 0 < upsilonPlus W₁ (neighborSignVec G cX v) := by
    rw [upsilonPlus_neighborSignVec]
    refine Finset.sum_pos' (fun w _ ↦ ?_)
      ⟨_, (G.mem_neighborFinset v _).mpr hadjD'.2.2.1, ?_⟩
    · split_ifs
      · exact (hW₁ _).le
      · exact le_rfl
    · rw [ite_eq_left hwPos_gt]; exact hW₁ _
  have hdiv_step : ((c₂ / Csh) * W₂ (antPosFlow G cX v).toNat) /
        (C₁ * W₁ (antPosFlow G cX v).toNat) ≤
      upsilonMinus W₂ (neighborSignVec G cX v) / upsilonPlus W₁ (neighborSignVec G cX v) :=
    div_le_div₀ (IsPhiSeq.upsilonMinus_nonneg _ hW₂) hmin_pos_F hup_pos hup_le
  refine le_trans ?_ hdiv_step
  ring_nf; rfl

/-- On any vertex `v` whose initial neighbors all have `0 < c₀ v w`, at most `N` departures
can ever occur along any monotone prefix `π`. -/
private lemma source_vertex_departures_le_N [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {N : ℕ} [NeZero N] {x₀ : Fin N → V} {c₀ : V → V → ℤ}
    (hc_anti : IsAntisymmCross c₀) {m : ℕ} {π : Fin (m + 1) → Fin N → V}
    (hπ : antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π)
    {v : V} (hv : ∀ w ∈ G.neighborFinset v, 0 < c₀ v w) :
    ((Finset.univ : Finset (Fin m)).filter
      (fun k ↦ π k.castSucc (antStepMover (antStopDigraph G x₀ c₀) π k) = v)).card ≤ N := by
  classical
  let D := antStopDigraph G x₀ c₀
  let cnt : Fin (m + 1) → ℕ :=
    fun r ↦ ((Finset.univ : Finset (Fin N)).filter fun i ↦ π r i = v).card
  have htotal : cnt ⟨0, Nat.zero_lt_succ m⟩ = cnt ⟨m, Nat.lt_succ_self m⟩ +
      ((Finset.univ : Finset (Fin m)).filter
        (fun k ↦ π k.castSucc (antStepMover D π k) = v)).card := by
    have hind : ∀ r : ℕ, (hr : r ≤ m) →
        cnt ⟨0, Nat.zero_lt_succ m⟩ = cnt ⟨r, Nat.lt_succ_of_le hr⟩ +
          ((Finset.univ : Finset (Fin m)).filter
            (fun k ↦ π k.castSucc (antStepMover D π k) = v ∧ k.1 < r)).card := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr_lt : r < m := Nat.lt_of_succ_le hr
        let rk : Fin m := ⟨r, hr_lt⟩
        have hih := ih hr_lt.le
        have hsucc_eq : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)) = rk.succ := rfl
        have hcast_eq : (⟨r, Nat.lt_succ_of_le hr_lt.le⟩ : Fin (m + 1)) = rk.castSucc := rfl
        rw [hcast_eq] at hih
        have hst : cnt rk.castSucc = cnt rk.succ +
            if π rk.castSucc (antStepMover D π rk) = v then 1 else 0 := by
          have hupd := antAuxGoodPrefix_succ_eq_update hπ rk
          set j := antStepMover D π rk
          have hne_ar : π rk.succ j ≠ v := by
            intro har
            have hadjD := (antStepMover_spec hπ rk).2
            have hadjD' := (antStopDigraph_adj G x₀ c₀ _ _).mp hadjD
            have hadjG : G.Adj v (π rk.castSucc j) := har ▸ hadjD'.2.2.1.symm
            have hgt := hv _ ((G.mem_neighborFinset v _).mpr hadjG)
            have hanti := (isAntisymmCross_def c₀).mp hc_anti v (π rk.castSucc j)
            rw [har] at hadjD'
            have hpos_v : 0 < c₀ (π rk.castSucc j) v := hadjD'.2.2.2
            omega
          have hpart : ∀ i : Fin N, i ≠ j → (π rk.succ i = v ↔ π rk.castSucc i = v) :=
            fun i hij ↦ by rw [hupd, Function.update_of_ne hij]
          by_cases hmv : π rk.castSucc j = v
          · rw [ite_eq_left hmv]
            have hcard_eq : (Finset.univ.filter fun i ↦ π rk.castSucc i = v) =
                insert j (Finset.univ.filter fun i ↦ π rk.succ i = v) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hij : i = j
              · subst hij; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hmv⟩
              · simp [hij, hpart i hij]
            have hnotin : j ∉ (Finset.univ.filter fun i ↦ π rk.succ i = v) := by simp [hne_ar]
            dsimp only [cnt]
            rw [hcard_eq, Finset.card_insert_of_notMem hnotin]
          · rw [ite_eq_right hmv]
            have hcard_eq : (Finset.univ.filter fun i ↦ π rk.castSucc i = v) =
                Finset.univ.filter fun i ↦ π rk.succ i = v := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hij : i = j
              · subst hij; simp [hmv, hne_ar]
              · exact (hpart i hij).symm
            dsimp only [cnt]
            rw [hcard_eq, add_zero]
        have hfilt : (Finset.univ : Finset (Fin m)).filter
              (fun k ↦ π k.castSucc (antStepMover D π k) = v ∧ k.1 < r + 1) =
            (if π rk.castSucc (antStepMover D π rk) = v then
              insert rk ((Finset.univ : Finset (Fin m)).filter
                (fun k ↦ π k.castSucc (antStepMover D π k) = v ∧ k.1 < r))
            else (Finset.univ : Finset (Fin m)).filter
              (fun k ↦ π k.castSucc (antStepMover D π k) = v ∧ k.1 < r)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hmv
          · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hkv, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact Or.inr ⟨hkv, hlt'⟩
              · exact Or.inl (Fin.ext heq)
            · rintro (rfl | ⟨hkv, hlt⟩)
              · exact ⟨hmv, Nat.lt_succ_self r⟩
              · exact ⟨hkv, Nat.lt_trans hlt (Nat.lt_succ_self r)⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hkv, hlt⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact ⟨hkv, hlt'⟩
              · exfalso; apply hmv; have : rk = k := Fin.ext heq.symm; rwa [this]
            · rintro ⟨hkv, hlt⟩
              exact ⟨hkv, Nat.lt_trans hlt (Nat.lt_succ_self r)⟩
        rw [hsucc_eq, hih, hst, hfilt]
        split_ifs with hmv
        · rw [Finset.card_insert_of_notMem (by simp [rk])]
          omega
        · omega
    have hm := hind m le_rfl
    have heq : (Finset.univ : Finset (Fin m)).filter
          (fun k ↦ π k.castSucc (antStepMover D π k) = v ∧ k.1 < m) =
        (Finset.univ : Finset (Fin m)).filter
          (fun k ↦ π k.castSucc (antStepMover D π k) = v) := by
      ext k; simp
    rwa [heq] at hm
  have hcnt0 : cnt ⟨0, Nat.zero_lt_succ m⟩ ≤ N := by
    change ((Finset.univ : Finset (Fin N)).filter fun i ↦ π ⟨0, Nat.zero_lt_succ m⟩ i = v).card ≤ N
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hdep_le : ((Finset.univ : Finset (Fin m)).filter
        (fun k ↦ π k.castSucc (antStepMover D π k) = v)).card ≤
      cnt ⟨0, Nat.zero_lt_succ m⟩ := by
    rw [htotal]; exact Nat.le_add_left _ _
  exact hdep_le.trans hcnt0

/-- Lemma 5.3, Part 1 (`\label{lem:AntRW}`, lines 1127--1130 &
1373--1406) with explicit uniform dependence of $m_0$ on $(\varepsilon, |V|, N, W_1, W_2)$ and an
initial positive-flow bound `F₀_bound`. -/
theorem antRnRatio_eventually_lt_of_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (h1 : MemPLe W₁) (h2 : MemPGe W₂)
    (hshift : ShiftBounded W₂ N)
    (hdiv : seriesSum (fun k ↦ W₂ k / W₁ k) = ⊤)
    (F₀_bound : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (x_init x₀ : Fin N → V) (c₀ : V → V → ℤ),
      IsAntisymmCross c₀ → IsSupportedOnGraph G c₀ →
      (∀ z : V, antTotalFlow G c₀ z =
        (∑ i : Fin N, if x_init i = z then (1 : ℤ) else 0) -
          ∑ i : Fin N, if x₀ i = z then (1 : ℤ) else 0) →
      (∀ v : V, antPosFlow G c₀ v ≤ F₀_bound) →
      (∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w) →
      ∀ m ≥ m₀, ∀ π : Fin (m + 1) → Fin N → V,
        antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π →
        antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π < ε := by
  classical
  by_cases hV_empty : IsEmpty V
  · refine ⟨0, fun x_init x₀ c₀ _ _ _ _ _ m _ π _ ↦ ?_⟩
    exact False.elim (hV_empty.false (x₀ 0))
  let _ : Nonempty V := not_isEmpty_iff.mp hV_empty
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  by_cases hε_gt1 : 1 < ε
  · refine ⟨0, fun x_init x₀ c₀ hc_anti hc_supp _ _ h_out m _ π hπ ↦ ?_⟩
    exact (antRnRatio_le_one G hdeg N W₁ W₂ hW₁ hW₂ hc_anti hc_supp h_out m hπ).trans_lt hε_gt1
  have hε_le1 : ε ≤ 1 := not_lt.mp hε_gt1
  have hlog_neg : 0 ≤ -(Real.log ε) := by
    have := Real.log_nonpos hε.le hε_le1
    linarith
  obtain ⟨Cbar, hCbar_pos, hCbar⟩ :=
    step_upsilon_ratio_lower_of_memP G hW₁ hW₂ h1 h2 hshift
  set c' : ℝ := min (Cbar / 2) (Real.log 3)
  have hc'_pos : 0 < c' := lt_min (by positivity) (Real.log_pos (by norm_num))
  have hnot_min := not_summable_min_one_div hW₁ hW₂ hdiv F₀_bound
  have htend : Filter.Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.range K, min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n)))
      Filter.atTop Filter.atTop := by
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg
      (fun n ↦ le_min zero_le_one (div_nonneg (hW₂ _).le (hW₁ _).le))] at hnot_min
    exact not_not.mp hnot_min
  have hK : ∃ K₁ : ℕ, 1 ≤ K₁ ∧
      -(Real.log ε) / c' <
        ∑ n ∈ Finset.range K₁, min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n)) := by
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually
      (Filter.eventually_ge_atTop (-(Real.log ε) / c' + 1)))
    exact ⟨max K₀ 1, le_max_right _ _,
      lt_of_lt_of_le (by linarith) (hK₀ _ (le_max_left _ _))⟩
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := hK
  let m₀ := Fintype.card V * N + Fintype.card V * (F₀_bound + K₁)
  refine ⟨m₀, fun x_init x₀ c₀ hc_anti hc_supp hflow hF₀ h_out m hm π hπ ↦ ?_⟩
  let D := antStopDigraph G x₀ c₀
  let mv : Fin m → V := fun k ↦ π k.castSucc (antStepMover D π k)
  let goodSteps : Finset (Fin m) :=
    Finset.univ.filter (fun k ↦ ∃ w : V, G.Adj (mv k) w ∧ c₀ (mv k) w ≤ 0)
  let badSteps : Finset (Fin m) :=
    Finset.univ.filter (fun k ↦ ¬ ∃ w : V, G.Adj (mv k) w ∧ c₀ (mv k) w ≤ 0)
  have hdisj : Disjoint goodSteps badSteps := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : goodSteps ∪ badSteps = Finset.univ := by
    ext k
    simp only [goodSteps, badSteps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hbad_le : badSteps.card ≤ Fintype.card V * N := by
    have hsub : badSteps ⊆ (Finset.univ.filter
        fun v : V ↦ ∀ w ∈ G.neighborFinset v, 0 < c₀ v w).biUnion
        (fun v ↦ Finset.univ.filter fun k : Fin m ↦ mv k = v) := by
      intro k hk
      simp only [badSteps, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
        not_le] at hk
      rw [Finset.mem_biUnion]
      refine ⟨mv k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦
        hk w ((G.mem_neighborFinset _ _).mp hw)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc badSteps.card
        ≤ ((Finset.univ.filter fun v : V ↦ ∀ w ∈ G.neighborFinset v, 0 < c₀ v w).biUnion
            (fun v ↦ Finset.univ.filter fun k : Fin m ↦ mv k = v)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ (Finset.univ.filter fun v : V ↦ ∀ w ∈ G.neighborFinset v, 0 < c₀ v w),
            (Finset.univ.filter fun k : Fin m ↦ mv k = v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ (Finset.univ.filter fun v : V ↦ ∀ w ∈ G.neighborFinset v, 0 < c₀ v w), N := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          exact source_vertex_departures_le_N G hc_anti hπ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ _v : V, N := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = Fintype.card V * N := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hgood_ge : Fintype.card V * (F₀_bound + K₁) ≤ goodSteps.card := by
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum_card
    omega
  have hgood_sum_eq : goodSteps.card =
      ∑ v : V, (goodSteps.filter (fun k ↦ mv k = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext k; simp [Finset.mem_biUnion]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter] at hk1 hk2
      exact hne (hk1.2.symm.trans hk2.2)
  have hex_v : ∃ v : V, F₀_bound + K₁ ≤ (goodSteps.filter (fun k ↦ mv k = v)).card := by
    by_contra hnone
    push Not at hnone
    have hlt_sum : ∑ v : V, (goodSteps.filter (fun k ↦ mv k = v)).card ≤
        ∑ _v : V, (F₀_bound + K₁ - 1) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have h := hnone v
      omega
    have h1 : Fintype.card V * (F₀_bound + K₁) ≤ Fintype.card V * (F₀_bound + K₁ - 1) := by
      calc Fintype.card V * (F₀_bound + K₁) ≤ goodSteps.card := hgood_ge
        _ = ∑ v : V, (goodSteps.filter (fun k ↦ mv k = v)).card := hgood_sum_eq
        _ ≤ ∑ _v : V, (F₀_bound + K₁ - 1) := hlt_sum
        _ = Fintype.card V * (F₀_bound + K₁ - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hle_sub : F₀_bound + K₁ ≤ F₀_bound + K₁ - 1 := Nat.le_of_mul_le_mul_left h1 hVpos
    omega
  obtain ⟨v₀, hv₀⟩ := hex_v
  let S_v₀ : Finset (Fin m) := goodSteps.filter (fun k ↦ mv k = v₀)
  let depFin : Finset (Fin m) := Finset.univ.filter (fun k ↦ mv k = v₀)
  have hS_sub : S_v₀ ⊆ depFin := fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  have hv₀_neg : ∃ w : V, G.Adj v₀ w ∧ c₀ v₀ w ≤ 0 := by
    have hSne : S_v₀.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hv₀)
    obtain ⟨k0, hk0⟩ := hSne
    have hk0' := Finset.mem_filter.mp hk0
    have hk0_good := (Finset.mem_filter.mp hk0'.1).2
    rwa [hk0'.2] at hk0_good
  have hdep_eq_S : depFin = S_v₀ := by
    refine Finset.Subset.antisymm (fun k hk ↦ ?_) hS_sub
    have hmvk : mv k = v₀ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmvk ▸ hv₀_neg⟩, hmvk⟩
  have hdep_ge : F₀_bound + K₁ ≤ depFin.card := by rwa [hdep_eq_S]
  let depEmb : Fin depFin.card ↪o Fin m := depFin.orderEmbOfFin rfl
  let F_idx : Fin depFin.card → ℕ := fun p ↦
    (antPosFlow G (antLiftPrefix c₀ π (depEmb p).castSucc).2 v₀).toNat
  have hdep_lt_eq : ∀ p : Fin depFin.card,
      (Finset.univ.filter (fun t : Fin m ↦ mv t = v₀ ∧ t < depEmb p)).card = p.1 := by
    intro p
    have hbij : Finset.univ.filter (fun t : Fin m ↦ mv t = v₀ ∧ t < depEmb p) =
        (Finset.univ.filter (fun q : Fin depFin.card ↦ q < p)).map depEmb.toEmbedding := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hmv, hlt⟩
        have ht_mem : t ∈ depFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv⟩
        have hmem_rng : t ∈ Set.range depEmb := by
          simpa [depEmb, Finset.range_orderEmbOfFin] using ht_mem
        obtain ⟨q, rfl⟩ := hmem_rng
        exact ⟨q, depEmb.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨q, hqp, rfl⟩
        have hmem := Finset.orderEmbOfFin_mem depFin rfl q
        exact ⟨(Finset.mem_filter.mp hmem).2, depEmb.lt_iff_lt.mpr hqp⟩
    rw [hbij, Finset.card_map]
    have hlt_eq : Finset.univ.filter (fun q : Fin depFin.card ↦ q < p) =
        (Finset.range p.1).attach.map ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) p.2⟩,
          fun a b h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hqp; exact ⟨q.1, hqp, Fin.ext rfl⟩
      · rintro ⟨x, hx, hqx⟩; rw [← hqx]; exact hx
    rw [hlt_eq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hF_idx_eq : ∀ p : Fin depFin.card,
      F_idx p = (antPosFlow G c₀ v₀).toNat + p.1 := by
    intro p
    have hflow_p := antPosFlow_at_step_eq G hc_anti hc_supp hπ v₀ (depEmb p)
    have hpos_c₀ : 0 ≤ antPosFlow G c₀ v₀ := antPosFlow_nonneg G c₀ v₀
    dsimp only [F_idx]
    rw [hflow_p, hdep_lt_eq p]
    omega
  have hF0_nat : (antPosFlow G c₀ v₀).toNat ≤ F₀_bound := by
    have hnn := antPosFlow_nonneg G c₀ v₀
    have hle := hF₀ v₀
    omega
  let d₀ := F₀_bound - (antPosFlow G c₀ v₀).toNat
  have hd₀_eq : (antPosFlow G c₀ v₀).toNat + d₀ = F₀_bound := Nat.add_sub_cancel' hF0_nat
  let factor : Fin m → ℝ := fun k ↦
    (∑ w ∈ G.neighborFinset (mv k), if 0 < (antLiftPrefix c₀ π k.castSucc).2 (mv k) w
      then W₁ ((antLiftPrefix c₀ π k.castSucc).2 (mv k) w).toNat else 0) /
    (∑ w ∈ G.neighborFinset (mv k),
      antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2 (mv k) w))
  have hfactor_nn : ∀ k : Fin m, 0 ≤ factor k := fun k ↦ by
    refine div_nonneg (Finset.sum_nonneg fun w _ ↦ ?_) (Finset.sum_nonneg fun w _ ↦ ?_)
    · split_ifs
      · exact (hW₁ _).le
      · exact le_rfl
    · exact (antSignedWeight_pos hW₁ hW₂ _).le
  have hfactor_le_one : ∀ k : Fin m, factor k ≤ 1 := fun k ↦ by
    have hspec := antStepMover_spec hπ k
    have hadjG : G.Adj (mv k) (π k.succ (antStepMover D π k)) :=
      ((antStopDigraph_adj G x₀ c₀ _ _).mp hspec.2).2.2.1
    have hden_pos : 0 < ∑ w ∈ G.neighborFinset (mv k),
        antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2 (mv k) w) :=
      Finset.sum_pos (fun w _ ↦ antSignedWeight_pos hW₁ hW₂ _)
        ⟨_, (G.mem_neighborFinset (mv k) _).mpr hadjG⟩
    refine div_le_one_of_le₀ (Finset.sum_le_sum fun w _ ↦ ?_) hden_pos.le
    by_cases hw : 0 < (antLiftPrefix c₀ π k.castSucc).2 (mv k) w
    · rw [ite_eq_left hw, antSignedWeight_of_pos _ _ hw]
    · rw [ite_eq_right hw]
      exact (antSignedWeight_pos hW₁ hW₂ _).le
  have hfactor_dep : ∀ k ∈ depFin,
      factor k ≤ Real.exp (-(c' * min 1
        (W₂ (antPosFlow G (antLiftPrefix c₀ π k.castSucc).2 v₀).toNat /
         W₁ (antPosFlow G (antLiftPrefix c₀ π k.castSucc).2 v₀).toNat))) := by
    intro k hk
    have hmv_eq : mv k = v₀ := (Finset.mem_filter.mp hk).2
    let cX := (antLiftPrefix c₀ π k.castSucc).2
    have hnum_eq : (∑ w ∈ G.neighborFinset (mv k),
        if 0 < cX (mv k) w then W₁ (cX (mv k) w).toNat else 0) =
        upsilonPlus W₁ (neighborSignVec G cX v₀) := by
      rw [← hmv_eq, upsilonPlus_neighborSignVec]
    have hden_eq : (∑ w ∈ G.neighborFinset (mv k), antSignedWeight W₁ W₂ (cX (mv k) w)) =
        upsilonPlus W₁ (neighborSignVec G cX v₀) + upsilonMinus W₂ (neighborSignVec G cX v₀) := by
      rw [← hmv_eq, upsilonPlus_add_upsilonMinus_eq_sum]
    have hspec := antStepMover_spec hπ k
    have hadjD' := (antStopDigraph_adj G x₀ c₀ (mv k) _).mp hspec.2
    have hprop := (antLiftPrefix_cross_properties hc_anti hc_supp hπ k.castSucc).2.2.1
    have hw_pos : 0 < cX v₀ (π k.succ (antStepMover D π k)) := by
      rw [← hmv_eq]
      exact lt_of_lt_of_le hadjD'.2.2.2 (hprop _ _ hadjD'.2.2.2).2
    have hup_pos : 0 < upsilonPlus W₁ (neighborSignVec G cX v₀) := by
      rw [upsilonPlus_neighborSignVec]
      refine Finset.sum_pos' (fun w _ ↦ ?_)
        ⟨_, (G.mem_neighborFinset v₀ _).mpr (hmv_eq ▸ hadjD'.2.2.1), ?_⟩
      · split_ifs
        · exact (hW₁ _).le
        · exact le_rfl
      · rw [ite_eq_left hw_pos]; exact hW₁ _
    have hmin_nn : 0 ≤ upsilonMinus W₂ (neighborSignVec G cX v₀) :=
      IsPhiSeq.upsilonMinus_nonneg _ hW₂
    have hex_neg : ∃ w, G.Adj (mv k) w ∧ c₀ (mv k) w ≤ 0 := by
      rw [hmv_eq]; exact hv₀_neg
    have hstep_C := hCbar x_init x₀ c₀ hc_anti hc_supp hflow hπ k hex_neg
    change Cbar * (W₂ (antPosFlow G cX (mv k)).toNat / W₁ (antPosFlow G cX (mv k)).toNat) ≤
        upsilonMinus W₂ (neighborSignVec G cX (mv k)) /
          upsilonPlus W₁ (neighborSignVec G cX (mv k)) at hstep_C
    rw [hmv_eq] at hstep_C
    have hfactor_inv : factor k =
        (1 + upsilonMinus W₂ (neighborSignVec G cX v₀) /
          upsilonPlus W₁ (neighborSignVec G cX v₀))⁻¹ := by
      change (∑ w ∈ G.neighborFinset (mv k),
          if 0 < cX (mv k) w then W₁ (cX (mv k) w).toNat else 0) /
        (∑ w ∈ G.neighborFinset (mv k), antSignedWeight W₁ W₂ (cX (mv k) w)) = _
      rw [hnum_eq, hden_eq]
      field_simp [hup_pos.ne']
    have hr_nn : 0 ≤ W₂ (antPosFlow G cX v₀).toNat / W₁ (antPosFlow G cX v₀).toNat :=
      div_nonneg (hW₂ _).le (hW₁ _).le
    have hmono : (1 + upsilonMinus W₂ (neighborSignVec G cX v₀) /
          upsilonPlus W₁ (neighborSignVec G cX v₀))⁻¹ ≤
        (1 + Cbar * (W₂ (antPosFlow G cX v₀).toNat / W₁ (antPosFlow G cX v₀).toNat))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    rw [hfactor_inv]
    exact hmono.trans (one_add_inv_le_exp_min hCbar_pos hr_nn)
  let pickK : Fin K₁ → Fin m := fun n ↦
    depEmb ⟨d₀ + n.1, by omega⟩
  have hpickK_inj : Function.Injective pickK := by
    intro a b hab
    have h1 := depEmb.injective hab
    have h2 : d₀ + a.1 = d₀ + b.1 := congrArg Fin.val h1
    exact Fin.ext (by omega)
  let hitK : Finset (Fin m) := Finset.univ.image pickK
  have hhitK_sub : hitK ⊆ depFin := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨n, _, rfl⟩ := hk
    exact Finset.orderEmbOfFin_mem depFin rfl _
  have hprod_split : (∏ k : Fin m, factor k) =
      (∏ k ∈ hitK, factor k) * ∏ k ∈ Finset.univ \ hitK, factor k := by
    rw [← Finset.prod_sdiff (Finset.subset_univ hitK), mul_comm]
  have hrest_le : ∏ k ∈ Finset.univ \ hitK, factor k ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ hfactor_nn k) (fun k _ ↦ hfactor_le_one k)
  have hhit_le : ∏ k ∈ hitK, factor k ≤
      ∏ n : Fin K₁, Real.exp (-(c' * min 1 (W₂ (F₀_bound + n.1) / W₁ (F₀_bound + n.1)))) := by
    have hhit_img : ∏ k ∈ hitK, factor k = ∏ n : Fin K₁, factor (pickK n) := by
      exact Finset.prod_image fun a _ b _ hab ↦ hpickK_inj hab
    rw [hhit_img]
    refine Finset.prod_le_prod₀ (fun n _ ↦ hfactor_nn (pickK n)) fun n _ ↦ ?_
    have hk_mem : pickK n ∈ depFin := hhitK_sub (Finset.mem_image_of_mem pickK (Finset.mem_univ n))
    have hle := hfactor_dep (pickK n) hk_mem
    have hidx_eq : (antPosFlow G (antLiftPrefix c₀ π (pickK n).castSucc).2 v₀).toNat =
        F₀_bound + n.1 := by
      have h1 := hF_idx_eq ⟨d₀ + n.1, by omega⟩
      dsimp only [F_idx] at h1
      dsimp only [pickK]
      omega
    rwa [hidx_eq] at hle
  have hsum_finK : ∑ n : Fin K₁, -(c' * min 1 (W₂ (F₀_bound + n.1) / W₁ (F₀_bound + n.1))) =
      -(c' * ∑ n ∈ Finset.range K₁, min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n))) := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ -(c' * min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n)))),
      Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hexp_lt :
      Real.exp (-(c' * ∑ n ∈ Finset.range K₁, min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n)))) <
        ε := by
    rw [← Real.exp_log hε]
    apply Real.exp_lt_exp.mpr
    have hmul : -(Real.log ε) <
        c' * ∑ n ∈ Finset.range K₁, min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n)) :=
      (div_lt_iff₀' hc'_pos).mp hK₁
    linarith
  rw [antRnRatio_eq_prod G hdeg N W₁ W₂ hW₁ hW₂ hc_anti hc_supp h_out m hπ]
  have hprod_factor : ∏ k : Fin m,
      (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover D π k)),
        if 0 < (antLiftPrefix c₀ π k.castSucc).2 (π k.castSucc (antStepMover D π k)) w
        then W₁ ((antLiftPrefix c₀ π k.castSucc).2
          (π k.castSucc (antStepMover D π k)) w).toNat
        else 0) /
      (∑ w ∈ G.neighborFinset (π k.castSucc (antStepMover D π k)),
        antSignedWeight W₁ W₂ ((antLiftPrefix c₀ π k.castSucc).2
          (π k.castSucc (antStepMover D π k)) w)) = ∏ k : Fin m, factor k := rfl
  rw [hprod_factor, hprod_split]
  have hhit_nn : 0 ≤ ∏ k ∈ hitK, factor k := Finset.prod_nonneg fun k _ ↦ hfactor_nn k
  calc (∏ k ∈ hitK, factor k) * ∏ k ∈ Finset.univ \ hitK, factor k
      ≤ (∏ k ∈ hitK, factor k) * 1 := mul_le_mul_of_nonneg_left hrest_le hhit_nn
    _ = ∏ k ∈ hitK, factor k := mul_one _
    _ ≤ ∏ n : Fin K₁, Real.exp (-(c' * min 1 (W₂ (F₀_bound + n.1) / W₁ (F₀_bound + n.1)))) :=
        hhit_le
    _ = Real.exp (∑ n : Fin K₁, -(c' * min 1 (W₂ (F₀_bound + n.1) / W₁ (F₀_bound + n.1)))) := by
        rw [← Real.exp_sum]
    _ = Real.exp
          (-(c' * ∑ n ∈ Finset.range K₁, min 1 (W₂ (F₀_bound + n) / W₁ (F₀_bound + n)))) := by
        rw [hsum_finK]
    _ < ε := hexp_lt

/-- Lemma 5.3, Part 1 (`\label{lem:AntRW}`, lines 1127--1130):
fixed starting state `(x₀, c₀)` version matching Lemma 5.3 and Remark 5.4. -/
theorem antRnRatio_eventually_lt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (h1 : MemPLe W₁) (h2 : MemPGe W₂)
    (hshift : ShiftBounded W₂ N)
    (hdiv : seriesSum (fun k ↦ W₂ k / W₁ k) = ⊤)
    (x_init x₀ : Fin N → V) (c₀ : V → V → ℤ)
    (hc_anti : IsAntisymmCross c₀) (hc_supp : IsSupportedOnGraph G c₀)
    (hflow : ∀ z : V, antTotalFlow G c₀ z =
      (∑ i : Fin N, if x_init i = z then (1 : ℤ) else 0) -
        ∑ i : Fin N, if x₀ i = z then (1 : ℤ) else 0)
    (h_out : ∀ v ∈ antStopVerts G x₀ c₀, ∃ w, (antStopDigraph G x₀ c₀).Adj v w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ π : Fin (m + 1) → Fin N → V,
      antAuxGoodPrefix (antStopDigraph G x₀ c₀) x₀ m π →
      antRnRatio G hdeg (antStopDigraph G x₀ c₀) N W₁ W₂ hW₁ hW₂ (x₀, c₀) m π < ε := by
  classical
  by_cases hV_empty : IsEmpty V
  · exact ⟨0, fun _ _ _ _ ↦ False.elim (hV_empty.false (x₀ 0))⟩
  let _ : Nonempty V := not_isEmpty_iff.mp hV_empty
  let F₀_bound := Finset.univ.sup' Finset.univ_nonempty fun v : V ↦ (antPosFlow G c₀ v).toNat
  obtain ⟨m₀, hm₀⟩ := antRnRatio_eventually_lt_of_bound G hdeg N W₁ W₂ hW₁ hW₂ h1 h2 hshift
    hdiv F₀_bound hε
  refine ⟨m₀, hm₀ x_init x₀ c₀ hc_anti hc_supp hflow (fun v ↦ ?_) h_out⟩
  have hle : (antPosFlow G c₀ v).toNat ≤ F₀_bound :=
    Finset.le_sup' (fun v : V ↦ (antPosFlow G c₀ v).toNat) (Finset.mem_univ v)
  have hnn := antPosFlow_nonneg G c₀ v
  omega

end Lemma53Upper

end Papers.arxiv_2105_00880

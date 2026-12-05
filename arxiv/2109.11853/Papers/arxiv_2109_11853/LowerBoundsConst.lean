module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.LowerBoundModel

import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Factor Space Lower Bound and Multi-Scale Layered Engine

This module formalizes:

* `theorem_lower_bound_constant` (Theorem `th:lower-bound-constant`, `main.tex:1023-1028`): any
  deterministic oblivious `c`-approximation algorithm in `ℝ` (`k ≥ 1`, `z ≥ 1`, `c ≥ 1`) requires
  at least `(k + 1) * (z + 1)` stored objects on an instance of spread `(k + 1)z + k(cz + 1)`.
* `layered_cluster_lower_bound`: unified adversarial engine for multi-scale layered clusters in
  `ℝ`, used in `LowerBounds.lean` to prove Theorem `th:lower-bound-eps` for all `0 < ε < 1`.
-/

namespace Papers.arxiv_2109_11853

public section

/-! ### Theorem `th:lower-bound-constant` (`main.tex:973-1028`) -/

/-- Spread upper bound `(k + 1) * z + k * (c * z + 1)` for the constant-factor lower bound
(`main.tex:983`). -/
@[expose] noncomputable def constLowerBoundSpread (k z : ℕ) (c : ℝ) : ℝ :=
  ((k : ℝ) + 1) * (z : ℝ) + (k : ℝ) * (c * (z : ℝ) + 1)

/-- For `k ≥ 1`, `z ≥ 1`, and `c ≤ 2`, `constLowerBoundSpread k z c ≤ 5 * k * z`. -/
theorem constLowerBoundSpread_le_five_mul {k z : ℕ} {c : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hc : c ≤ 2) :
    constLowerBoundSpread k z c ≤ 5 * (k : ℝ) * (z : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hk_le : (k : ℝ) ≤ (k : ℝ) * (z : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg k) hz1
  have hz_le : (z : ℝ) ≤ (k : ℝ) * (z : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg z) hk1
  have hckz : c * ((k : ℝ) * (z : ℝ)) ≤ 2 * ((k : ℝ) * (z : ℝ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  dsimp only [constLowerBoundSpread]
  linarith

/-- General form of Theorem `th:lower-bound-constant` (`main.tex:1023-1028`) for any spread ceiling
`dmax ≥ (k + 1) * z + k * (c * z + 1)`: any `c`-approximation algorithm in `SlidingWindowAlg` must
store at least `(k + 1) * (z + 1)` objects on some valid stream of spread at most `dmax`. -/
theorem theorem_lower_bound_constant_of_spread_le {k z : ℕ} {W dmax c : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hW : 0 < W) (hc : 1 ≤ c)
    (hdmax : constLowerBoundSpread k z c ≤ dmax)
    (alg : SlidingWindowAlg k z W 1 dmax c) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 dmax ∧
      (k + 1) * (z + 1) ≤ (alg.state stream t).card := by
  classical
  let N : ℕ := (k + 1) * (z + 1)
  have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos z)
  let step : ℝ := (z : ℝ) + c * (z : ℝ) + 1
  let loc : Fin N → ℝ := fun m ↦ ((m.1 / (z + 1) : ℕ) : ℝ) * step + ((m.1 % (z + 1) : ℕ) : ℝ)
  let S0 : AdversarialSchedule N 0 :=
    { W := W, hW := hW, initLocs := loc, mStar := ⟨0, hN_pos⟩, addLocs := Fin.elim0 }
  have hspread_loc : ∀ m₁ m₂ : Fin N,
      (loc m₁ ≠ loc m₂ → 1 ≤ dist (loc m₁) (loc m₂)) ∧
        dist (loc m₁) (loc m₂) ≤ dmax := by
    intro m₁ m₂
    have hq₁ : m₁.1 / (z + 1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).2
      (by simp [N]))
    have hq₂ : m₂.1 / (z + 1) ≤ k := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).2
      (by simp [N]))
    have hr₁ : m₁.1 % (z + 1) ≤ z := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos z))
    have hr₂ : m₂.1 % (z + 1) ≤ z := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos z))
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hstep_ge : (z : ℝ) + 2 ≤ step := by dsimp only [step]; nlinarith
    have hst : 0 ≤ step := by linarith
    have hlo₁ : 0 ≤ loc m₁ := by dsimp only [loc]; positivity
    have hlo₂ : 0 ≤ loc m₂ := by dsimp only [loc]; positivity
    have hhi_eq : (k : ℝ) * step + (z : ℝ) = constLowerBoundSpread k z c := by
      dsimp only [step, constLowerBoundSpread]; ring
    have hhi₁ : loc m₁ ≤ constLowerBoundSpread k z c := by
      dsimp only [loc]
      have hq₁' : ((m₁.1 / (z + 1) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hq₁
      have hr₁' : ((m₁.1 % (z + 1) : ℕ) : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 hr₁
      nlinarith
    have hhi₂ : loc m₂ ≤ constLowerBoundSpread k z c := by
      dsimp only [loc]
      have hq₂' : ((m₂.1 / (z + 1) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hq₂
      have hr₂' : ((m₂.1 % (z + 1) : ℕ) : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 hr₂
      nlinarith
    constructor
    · intro hne
      rw [Real.dist_eq]
      rcases lt_trichotomy (m₁.1 / (z + 1)) (m₂.1 / (z + 1)) with hlt | heq | hgt
      · have hq : ((m₁.1 / (z + 1) : ℕ) : ℝ) + 1 ≤ ((m₂.1 / (z + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        have hr₁' : ((m₁.1 % (z + 1) : ℕ) : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 hr₁
        have hr₂' : (0 : ℝ) ≤ ((m₂.1 % (z + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        have hdiff : 1 ≤ loc m₂ - loc m₁ := by dsimp only [loc]; nlinarith
        rw [abs_sub_comm]
        exact hdiff.trans (le_abs_self _)
      · have hrm_ne : m₁.1 % (z + 1) ≠ m₂.1 % (z + 1) := by
          intro hrm
          apply hne
          dsimp only [loc]
          rw [heq, hrm]
        have hsub : loc m₁ - loc m₂ =
            ((m₁.1 % (z + 1) : ℕ) : ℝ) - ((m₂.1 % (z + 1) : ℕ) : ℝ) := by
          dsimp only [loc]
          rw [heq]
          ring
        rw [hsub]
        rcases lt_or_gt_of_ne hrm_ne with hlt | hgt
        · have h1 : ((m₁.1 % (z + 1) : ℕ) : ℝ) + 1 ≤ ((m₂.1 % (z + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_sub_comm]
          exact (by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _)
        · have h1 : ((m₂.1 % (z + 1) : ℕ) : ℝ) + 1 ≤ ((m₁.1 % (z + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          exact (by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _)
      · have hq : ((m₂.1 / (z + 1) : ℕ) : ℝ) + 1 ≤ ((m₁.1 / (z + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        have hr₂' : ((m₂.1 % (z + 1) : ℕ) : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 hr₂
        have hr₁' : (0 : ℝ) ≤ ((m₁.1 % (z + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        have hdiff : 1 ≤ loc m₁ - loc m₂ := by dsimp only [loc]; nlinarith
        exact hdiff.trans (le_abs_self _)
    · rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  have hdmax_ge1 : 1 ≤ dmax := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hterm : (0 : ℝ) ≤ (k : ℝ) * (c * (z : ℝ) + 1) := by positivity
    dsimp only [constLowerBoundSpread] at hdmax
    nlinarith
  have hsp₀ : HasSpreadBounds S0.stream₀ 1 dmax := by
    refine ⟨zero_lt_one, hdmax_ge1, ?_, ?_⟩
    · intro p hp q hq hne
      obtain ⟨mp, rfl⟩ := S0.mem_stream₀.1 hp
      obtain ⟨mq, rfl⟩ := S0.mem_stream₀.1 hq
      rw [S0.initPt_point, S0.initPt_point] at hne ⊢
      exact (hspread_loc mp mq).1 hne
    · intro p hp q hq
      obtain ⟨mp, rfl⟩ := S0.mem_stream₀.1 hp
      obtain ⟨mq, rfl⟩ := S0.mem_stream₀.1 hq
      rw [S0.initPt_point, S0.initPt_point]
      exact (hspread_loc mp mq).2
  by_cases hge : N ≤ (alg.state S0.stream₀ S0.t₀).card
  · exact ⟨S0.stream₀, S0.t₀, S0.valid_stream₀, hsp₀, hge⟩
  · exfalso
    push Not at hge
    have hlt : (alg.state S0.stream₀ S0.t₀).card < S0.stream₀.card := by
      rw [S0.card_stream₀]; exact hge
    obtain ⟨pStar, hpStar_mem, hmiss⟩ :=
      exists_missing_exp_of_card_lt alg S0.valid_stream₀ Finset.Subset.rfl hlt
    obtain ⟨mStar, rfl⟩ := S0.mem_stream₀.1 hpStar_mem
    let S : AdversarialSchedule N mStar.1 :=
      { W := W
        hW := hW
        initLocs := loc
        mStar := mStar
        addLocs := fun r ↦ loc ⟨r.1, lt_trans r.2 mStar.2⟩ }
    obtain ⟨hstream₀_eq, ht₀_eq, hinit_eq⟩ := AdversarialSchedule.same_initial S S0 rfl rfl
    have hsp : HasSpreadBounds S.stream 1 dmax := by
      have hloc_of_mem : ∀ p ∈ S.stream, ∃ m : Fin N, p.point = loc m := by
        intro p hp
        rcases S.mem_stream.1 hp with ⟨m, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨m, S.initPt_point m⟩
        · exact ⟨⟨r.1, lt_trans r.2 mStar.2⟩, S.addPt_point r⟩
      refine ⟨zero_lt_one, hdmax_ge1, ?_, ?_⟩
      · intro p hp q hq hne
        obtain ⟨mp, hmp⟩ := hloc_of_mem p hp
        obtain ⟨mq, hmq⟩ := hloc_of_mem q hq
        rw [hmp, hmq] at hne ⊢
        exact (hspread_loc mp mq).1 hne
      · intro p hp q hq
        obtain ⟨mp, hmp⟩ := hloc_of_mem p hp
        obtain ⟨mq, hmq⟩ := hloc_of_mem q hq
        rw [hmp, hmq]
        exact (hspread_loc mp mq).2
    let rep : Fin N → TimedPoint ℝ := fun m ↦
      if h : m.1 < mStar.1 then S.addPt ⟨m.1, h⟩ else S.initPt m
    have hrep_loc : ∀ m : Fin N, (rep m).point = loc m := by
      intro m
      dsimp only [rep]
      split_ifs with h
      · exact S.addPt_point _
      · exact S.initPt_point _
    have hrep_inj : Function.Injective rep := by
      intro m₁ m₂ heq
      dsimp only [rep] at heq
      by_cases h₁ : m₁.1 < mStar.1 <;> by_cases h₂ : m₂.1 < mStar.1 <;>
        simp only [h₁, h₂, ↓reduceDIte] at heq
      · have hfin := S.addPt_injective heq
        exact Fin.ext (congrArg (Fin.val : Fin mStar.1 → ℕ) hfin)
      · exfalso
        have ht1 := S.addPt_arrTime_gt_half_W ⟨m₁.1, h₁⟩
        have ht2 := (S.initPt_arrTime_bounds m₂).2.1.trans (S.initPt_arrTime_bounds m₂).2.2
        have ht := congrArg TimedPoint.arrTime heq
        linarith [S.hW]
      · exfalso
        have ht1 := (S.initPt_arrTime_bounds m₁).2.1.trans (S.initPt_arrTime_bounds m₁).2.2
        have ht2 := S.addPt_arrTime_gt_half_W ⟨m₂.1, h₂⟩
        have ht := congrArg TimedPoint.arrTime heq
        linarith [S.hW]
      · exact S.initPt_injective heq
    have hrep_minus : ∀ m : Fin N, rep m ∈ activePoints S.stream W S.tMinus := by
      intro m
      rw [S.mem_activePoints_tMinus]
      dsimp only [rep]
      split_ifs with h
      · exact Or.inr ⟨⟨m.1, h⟩, rfl⟩
      · exact Or.inl ⟨m, Fin.le_def.2 (Nat.le_of_not_lt h), rfl⟩
    let mkIdx : Fin (k + 1) → Fin (z + 1) → Fin N := fun i j ↦
      ⟨i.1 * (z + 1) + j.1, by
        have hmul : i.1 * (z + 1) + j.1 < (i.1 + 1) * (z + 1) := by
          have : (i.1 + 1) * (z + 1) = i.1 * (z + 1) + (z + 1) := by ring
          omega
        exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right (z + 1) (Nat.succ_le_of_lt i.2))⟩
    have hmk_div : ∀ i j, (mkIdx i j).1 / (z + 1) = i.1 := fun i j ↦ by
      dsimp only [mkIdx]
      rw [Nat.mul_comm i.1 (z + 1), Nat.mul_add_div (Nat.succ_pos z), Nat.div_eq_of_lt j.2,
        Nat.add_zero]
    have hmk_mod : ∀ i j, (mkIdx i j).1 % (z + 1) = j.1 := fun i j ↦ by
      dsimp only [mkIdx]
      rw [Nat.mul_comm i.1 (z + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hmk_loc : ∀ i j, loc (mkIdx i j) = (i.1 : ℝ) * step + (j.1 : ℝ) := fun i j ↦ by
      dsimp only [loc]
      rw [hmk_div, hmk_mod]
    let C : Fin (k + 1) → Finset (TimedPoint ℝ) := fun i ↦
      Finset.univ.image fun j : Fin (z + 1) ↦ rep (mkIdx i j)
    have hC_sub : ∀ i, C i ⊆ activePoints S.stream W S.tMinus := by
      intro i p hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
      exact hrep_minus _
    have hC_card : ∀ i, z + 1 ≤ (C i).card := by
      intro i
      have hinj : Function.Injective fun j : Fin (z + 1) ↦ rep (mkIdx i j) := by
        intro j₁ j₂ heq
        have hval := congrArg Fin.val (hrep_inj heq)
        dsimp only [mkIdx] at hval
        exact Fin.ext (by omega)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hC_sep : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ p ∈ C i₁, ∀ q ∈ C i₂,
        c * (z : ℝ) + 1 ≤ dist p.point q.point := by
      intro i₁ i₂ hne p hp q hq
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.1 hq
      rw [hrep_loc, hrep_loc, hmk_loc, hmk_loc, Real.dist_eq]
      have hj₁ : (j₁.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ j₁.2)
      have hj₂ : (j₂.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ j₂.2)
      have hj₁0 : (0 : ℝ) ≤ (j₁.1 : ℝ) := Nat.cast_nonneg _
      have hj₂0 : (0 : ℝ) ≤ (j₂.1 : ℝ) := Nat.cast_nonneg _
      have hst : 0 ≤ step := by dsimp only [step]; positivity
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hi : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_sub_comm]
        have hdiff : c * (z : ℝ) + 1 ≤
            ((i₂.1 : ℝ) * step + (j₂.1 : ℝ)) - ((i₁.1 : ℝ) * step + (j₁.1 : ℝ)) := by
          dsimp only [step] at *; nlinarith
        exact hdiff.trans (le_abs_self _)
      · have hi : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hdiff : c * (z : ℝ) + 1 ≤
            ((i₁.1 : ℝ) * step + (j₁.1 : ℝ)) - ((i₂.1 : ℝ) * step + (j₂.1 : ℝ)) := by
          dsimp only [step] at *; nlinarith
        exact hdiff.trans (le_abs_self _)
    have hopt_minus : (c * (z : ℝ) + 1) / 2 ≤ optRadius k z (activePoints S.stream W S.tMinus) :=
      optRadius_ge_half_gap_of_k_plus_one_clusters hk hC_sub hC_card hC_sep
    let iStar : Fin (k + 1) :=
      ⟨mStar.1 / (z + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).2 (by simp [N])⟩
    let jStar : Fin (z + 1) := ⟨mStar.1 % (z + 1), Nat.mod_lt _ (Nat.succ_pos z)⟩
    have hmStar_eq : mkIdx iStar jStar = mStar := by
      apply Fin.ext
      dsimp only [mkIdx, iStar, jStar]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod mStar.1 (z + 1)
    let O : Finset (TimedPoint ℝ) :=
      (Finset.univ.filter fun j : Fin (z + 1) ↦ j ≠ jStar).image fun j ↦ rep (mkIdx iStar j)
    have hO_sub : O ⊆ activePoints S.stream W S.tPlus := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      have hjne : j ≠ jStar := (Finset.mem_filter.1 hj).2
      have hne_m : mkIdx iStar j ≠ mStar := by
        intro heq
        apply hjne
        have hmod := congrArg (fun m : Fin N ↦ m.1 % (z + 1)) heq
        rw [hmk_mod] at hmod
        exact Fin.ext hmod
      rw [S.mem_activePoints_tPlus]
      dsimp only [rep]
      split_ifs with hlt
      · exact Or.inr ⟨⟨(mkIdx iStar j).1, hlt⟩, rfl⟩
      · refine Or.inl ⟨mkIdx iStar j, ?_, rfl⟩
        exact lt_of_le_of_ne (Fin.le_def.2 (Nat.le_of_not_lt hlt)) hne_m.symm
    have hO_card : O.card ≤ z := by
      calc O.card ≤ (Finset.univ.filter fun j : Fin (z + 1) ↦ j ≠ jStar).card :=
            Finset.card_image_le
        _ = (Finset.univ.erase jStar).card := by
            congr 1; ext j; simp [Finset.mem_erase, and_comm]
        _ = z := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]; omega
    let lo : Fin k → ℝ := fun idx ↦ ((iStar.succAbove idx).1 : ℝ) * step
    let hi : Fin k → ℝ := fun idx ↦ lo idx + (z : ℝ)
    have hopt_plus : optRadius k z (activePoints S.stream W S.tPlus) ≤ (z : ℝ) / 2 := by
      refine optRadius_le_half_width_of_intervals (lo := lo) (hi := hi) (Nat.cast_nonneg z)
        hO_sub hO_card (fun idx ↦ by dsimp only [hi]; linarith) ?_
      intro p hp hpO
      rw [S.mem_activePoints_tPlus] at hp
      have hrep_p : ∃ m : Fin N, m ≠ mStar ∧ p = rep m := by
        rcases hp with ⟨m, hgt, rfl⟩ | ⟨r, rfl⟩
        · refine ⟨m, (ne_of_lt hgt).symm, ?_⟩
          dsimp only [rep]
          have hnot : ¬ m.1 < mStar.1 := not_lt.2 (le_of_lt hgt)
          simp [hnot]
        · refine ⟨⟨r.1, lt_trans r.2 mStar.2⟩, Fin.ne_of_lt r.2, ?_⟩
          dsimp only [rep]
          simp [r.2]
      obtain ⟨m, hm_ne, rfl⟩ := hrep_p
      let ci : Fin (k + 1) :=
        ⟨m.1 / (z + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).2 (by simp [N])⟩
      let cj : Fin (z + 1) := ⟨m.1 % (z + 1), Nat.mod_lt _ (Nat.succ_pos z)⟩
      have hm_eq : mkIdx ci cj = m := by
        apply Fin.ext
        dsimp only [mkIdx, ci, cj]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod m.1 (z + 1)
      have hci_ne : ci ≠ iStar := by
        intro hci
        apply hpO
        have hcj_ne : cj ≠ jStar := by
          intro hcj
          apply hm_ne
          rw [← hm_eq, hci, hcj, hmStar_eq]
        refine Finset.mem_image.2 ⟨cj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcj_ne⟩, ?_⟩
        rw [← hci, hm_eq]
      obtain ⟨idx, hidx⟩ := Fin.exists_succAbove_eq hci_ne
      refine ⟨idx, ?_, ?_⟩
      · rw [hrep_loc, ← hm_eq, hmk_loc, ← hidx]
        dsimp only [lo]
        linarith [Nat.cast_nonneg (α := ℝ) cj.1]
      · rw [hrep_loc, ← hm_eq, hmk_loc, ← hidx]
        dsimp only [hi, lo]
        have hcj_le : (cj.1 : ℝ) ≤ (z : ℝ) := Nat.cast_le.2 (Nat.le_of_lt_succ cj.2)
        linarith
    have hratio : c * optRadius k z (activePoints S.stream W S.tPlus) <
        optRadius k z (activePoints S.stream W S.tMinus) := by
      have hc0 : 0 ≤ c := by linarith
      nlinarith
    exact S.contradiction_of_missing_exp alg hsp
      (by simpa [hstream₀_eq, ht₀_eq, hinit_eq] using hmiss) hratio

/-- Theorem `th:lower-bound-constant` (`main.tex:1023-1028`): any deterministic oblivious
`c`-approximation algorithm (`k ≥ 1`, `z ≥ 1`, `c ≥ 1`) in `ℝ` requires at least
`(k + 1) * (z + 1)` stored objects on an instance of spread `(k + 1) * z + k * (c * z + 1)`. -/
theorem theorem_lower_bound_constant {k z : ℕ} {W c : ℝ}
    (hk : 0 < k) (hz : 0 < z) (hW : 0 < W) (hc : 1 ≤ c)
    (alg : SlidingWindowAlg k z W 1 (constLowerBoundSpread k z c) c) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 (constLowerBoundSpread k z c) ∧
      (k + 1) * (z + 1) ≤ (alg.state stream t).card :=
  theorem_lower_bound_constant_of_spread_le hk hz hW hc le_rfl alg

/-! ### Unified layered multi-scale adversarial engine (`main.tex:1055-1169`) -/

private theorem nat_mul_add_div_eq {a b B : ℕ} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := Nat.pos_of_ne_zero (by omega)
  rw [Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem nat_mul_add_mod_eq {a b B : ℕ} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem nat_lex_lt_iff {a b c d B : ℕ} (hc : c < B) (hd : d < B) :
    a * B + c < b * B + d ↔ a < b ∨ (a = b ∧ c < d) := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have h1 : (b + 1) * B ≤ a * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hab)
      have h2 : (b + 1) * B = b * B + B := by ring
      omega
  · rintro (hab | ⟨rfl, hcd⟩)
    · have h1 : (a + 1) * B ≤ b * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hab)
      have h2 : (a + 1) * B = a * B + B := by ring
      omega
    · omega

private theorem nat_lex_eq_iff {a b c d B : ℕ} (hc : c < B) (hd : d < B) :
    a * B + c = b * B + d ↔ a = b ∧ c = d := by
  constructor
  · intro h
    have hdiv := congrArg (· / B) h
    have hmod := congrArg (· % B) h
    rw [nat_mul_add_div_eq hc, nat_mul_add_div_eq hd] at hdiv
    rw [nat_mul_add_mod_eq hc, nat_mul_add_mod_eq hd] at hmod
    exact ⟨hdiv, hmod⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Index encoding for layered multi-scale streams: `(j, ℓ, i, r)` arrives in descending
lexicographic order of `(j, ℓ, i)` and ascending order of `r` (`main.tex:1080-1081`). -/
private def layerEncode {k z s M : ℕ} (j : Fin s) (ℓ : Fin M) (i : Fin k) (r : Fin (z + 1)) :
    Fin (s * M * k * (z + 1)) :=
  ⟨((((s - 1 - j.1) * M + (M - 1 - ℓ.1)) * k + (k - 1 - i.1)) * (z + 1)) + r.1, by
    have hj : s - 1 - j.1 + 1 ≤ s := by omega
    have hℓ : M - 1 - ℓ.1 < M := by omega
    have hi : k - 1 - i.1 < k := by omega
    have hr : r.1 < z + 1 := r.2
    have h1 : (s - 1 - j.1) * M + (M - 1 - ℓ.1) + 1 ≤ s * M := by
      have hm := Nat.mul_le_mul_right M hj
      have heq : (s - 1 - j.1 + 1) * M = (s - 1 - j.1) * M + M := by ring
      omega
    have h2 : ((s - 1 - j.1) * M + (M - 1 - ℓ.1)) * k + (k - 1 - i.1) + 1 ≤ s * M * k := by
      have hm := Nat.mul_le_mul_right k h1
      have heq : (((s - 1 - j.1) * M + (M - 1 - ℓ.1)) + 1) * k =
          ((s - 1 - j.1) * M + (M - 1 - ℓ.1)) * k + k := by ring
      omega
    have hm := Nat.mul_le_mul_right (z + 1) h2
    have heq : ((((s - 1 - j.1) * M + (M - 1 - ℓ.1)) * k + (k - 1 - i.1)) + 1) * (z + 1) =
        (((s - 1 - j.1) * M + (M - 1 - ℓ.1)) * k + (k - 1 - i.1)) * (z + 1) + (z + 1) := by ring
    omega⟩

private def layerDecode {k z s M : ℕ} (hk : 0 < k) (hs : 0 < s) (hM : 0 < M)
    (m : Fin (s * M * k * (z + 1))) : Fin s × Fin M × Fin k × Fin (z + 1) :=
  let r : ℕ := m.1 % (z + 1)
  let q1 : ℕ := m.1 / (z + 1)
  let w : ℕ := q1 % k
  let q2 : ℕ := q1 / k
  let v : ℕ := q2 % M
  let u : ℕ := q2 / M
  have hs1 : s - 1 - u < s := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hs zero_lt_one)
  have hM1 : M - 1 - v < M := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hM zero_lt_one)
  have hk1 : k - 1 - w < k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hk zero_lt_one)
  (⟨s - 1 - u, hs1⟩, ⟨M - 1 - v, hM1⟩, ⟨k - 1 - w, hk1⟩, ⟨r, Nat.mod_lt _ (Nat.succ_pos z)⟩)

private theorem layerEncode_decode {k z s M : ℕ} (hk : 0 < k) (hs : 0 < s) (hM : 0 < M)
    (m : Fin (s * M * k * (z + 1))) :
    let d := layerDecode hk hs hM m
    layerEncode d.1 d.2.1 d.2.2.1 d.2.2.2 = m := by
  dsimp only [layerDecode, layerEncode]
  apply Fin.ext
  dsimp only
  set q1 := m.1 / (z + 1)
  set q2 := q1 / k
  set u := q2 / M
  have hq1 : q1 < s * M * k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).2 m.2
  have hq2 : q2 < s * M := (Nat.div_lt_iff_lt_mul hk).2 hq1
  have hu : u < s := (Nat.div_lt_iff_lt_mul hM).2 hq2
  have hv : q2 % M < M := Nat.mod_lt _ hM
  have hw : q1 % k < k := Nat.mod_lt _ hk
  have h1 : s - 1 - (s - 1 - u) = u := Nat.sub_sub_self (Nat.le_sub_one_of_lt hu)
  have h2 : M - 1 - (M - 1 - q2 % M) = q2 % M := Nat.sub_sub_self (Nat.le_sub_one_of_lt hv)
  have h3 : k - 1 - (k - 1 - q1 % k) = q1 % k := Nat.sub_sub_self (Nat.le_sub_one_of_lt hw)
  rw [h1, h2, h3]
  have heq2 : u * M + q2 % M = q2 := by rw [Nat.mul_comm]; exact Nat.div_add_mod q2 M
  have heq1 : q2 * k + q1 % k = q1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod q1 k
  have heq0 : q1 * (z + 1) + m.1 % (z + 1) = m.1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod m.1 (z + 1)
  rw [heq2, heq1, heq0]

private theorem layerDecode_encode {k z s M : ℕ} (hk : 0 < k) (hs : 0 < s) (hM : 0 < M)
    (j : Fin s) (ℓ : Fin M) (i : Fin k) (r : Fin (z + 1)) :
    layerDecode hk hs hM (layerEncode j ℓ i r) = (j, ℓ, i, r) := by
  dsimp only [layerDecode, layerEncode]
  set u := s - 1 - j.1
  set v := M - 1 - ℓ.1
  set w := k - 1 - i.1
  have hw_lt : w < k := by omega
  have hv_lt : v < M := by omega
  have hq1 : (((u * M + v) * k + w) * (z + 1) + r.1) / (z + 1) = (u * M + v) * k + w :=
    nat_mul_add_div_eq r.2
  have hr : (((u * M + v) * k + w) * (z + 1) + r.1) % (z + 1) = r.1 :=
    nat_mul_add_mod_eq r.2
  have hq2 : ((u * M + v) * k + w) / k = u * M + v := nat_mul_add_div_eq hw_lt
  have hw : ((u * M + v) * k + w) % k = w := nat_mul_add_mod_eq hw_lt
  have hu : (u * M + v) / M = u := nat_mul_add_div_eq hv_lt
  have hv : (u * M + v) % M = v := nat_mul_add_mod_eq hv_lt
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · dsimp only; rw [hq1, hq2, hu]; omega
  · dsimp only; rw [hq1, hq2, hv]; omega
  · dsimp only; rw [hq1, hw]; omega
  · dsimp only; exact hr

private theorem layerEncode_lt_iff {k z s M : ℕ}
    {j₁ j₂ : Fin s} {ℓ₁ ℓ₂ : Fin M} {i₁ i₂ : Fin k} {r₁ r₂ : Fin (z + 1)} :
    layerEncode j₁ ℓ₁ i₁ r₁ < layerEncode j₂ ℓ₂ i₂ r₂ ↔
      j₂.1 < j₁.1 ∨
      (j₁ = j₂ ∧ ℓ₂.1 < ℓ₁.1) ∨
      (j₁ = j₂ ∧ ℓ₁ = ℓ₂ ∧ i₂.1 < i₁.1) ∨
      (j₁ = j₂ ∧ ℓ₁ = ℓ₂ ∧ i₁ = i₂ ∧ r₁.1 < r₂.1) := by
  dsimp only [layerEncode]
  rw [Fin.lt_def]
  dsimp only
  set u₁ := s - 1 - j₁.1
  set u₂ := s - 1 - j₂.1
  set v₁ := M - 1 - ℓ₁.1
  set v₂ := M - 1 - ℓ₂.1
  set w₁ := k - 1 - i₁.1
  set w₂ := k - 1 - i₂.1
  have hv₁ : v₁ < M := by omega
  have hv₂ : v₂ < M := by omega
  have hw₁ : w₁ < k := by omega
  have hw₂ : w₂ < k := by omega
  rw [nat_lex_lt_iff r₁.2 r₂.2, nat_lex_lt_iff hw₁ hw₂, nat_lex_lt_iff hv₁ hv₂,
    nat_lex_eq_iff hw₁ hw₂, nat_lex_eq_iff hv₁ hv₂]
  have hu_lt : u₁ < u₂ ↔ j₂.1 < j₁.1 := by omega
  have hu_eq : u₁ = u₂ ↔ j₁ = j₂ := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; rfl⟩
  have hv_lt : v₁ < v₂ ↔ ℓ₂.1 < ℓ₁.1 := by omega
  have hv_eq : v₁ = v₂ ↔ ℓ₁ = ℓ₂ := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; rfl⟩
  have hw_lt : w₁ < w₂ ↔ i₂.1 < i₁.1 := by omega
  have hw_eq : w₁ = w₂ ↔ i₁ = i₂ := ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; rfl⟩
  rw [hu_lt, hu_eq, hv_lt, hv_eq, hw_lt, hw_eq]
  constructor
  · rintro (((h1 | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩))
  · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Unified adversarial lower bound for layered multi-scale constructions: given `k` clusters of
`s ≥ 2` groups with `M ≥ 1` subgroups of `z + 1` uniformly spaced integer-coordinate points each,
together with an adversarial left-shifted subgroup `gNew` for every `jStar ≥ 1` that yields a
ratio gap `c * W_plus < W_minus` (`c ≥ 0`) and cluster separation `sep ≥ W_minus`, any
`c`-approximation algorithm in `SlidingWindowAlg` must store at least `k * (s - 1) * M * (z + 1)`
objects. -/
theorem layered_cluster_lower_bound {k z s M : ℕ} {W c dmax lo hi sep : ℝ}
    (hk : 0 < k) (hs : 2 ≤ s) (hM : 0 < M) (hW : 0 < W) (hc : 0 ≤ c)
    (hdmax : 1 ≤ dmax) (hspan : hi - lo ≤ dmax)
    (base : Fin k → ℝ) (subStart : Fin s → Fin M → ℝ) (subStep : Fin s → ℝ)
    (gNewStart : Fin s → ℝ) (Wplus Wminus : Fin s → Fin M → ℝ)
    (hstep_nn : ∀ j, 0 ≤ subStep j)
    (hint_init : ∀ i j ℓ (r : Fin (z + 1)),
      ∃ n : ℤ, base i + subStart j ℓ + (r.1 : ℝ) * subStep j = (n : ℝ))
    (hint_new : ∀ i j (r : Fin (z + 1)), 1 ≤ j.1 →
      ∃ n : ℤ, base i + gNewStart j + (r.1 : ℝ) * subStep j = (n : ℝ))
    (hbnd_init : ∀ i j ℓ (r : Fin (z + 1)),
      lo ≤ base i + subStart j ℓ + (r.1 : ℝ) * subStep j ∧
        base i + subStart j ℓ + (r.1 : ℝ) * subStep j ≤ hi)
    (hbnd_new : ∀ i j (r : Fin (z + 1)), 1 ≤ j.1 →
      lo ≤ base i + gNewStart j + (r.1 : ℝ) * subStep j ∧
        base i + gNewStart j + (r.1 : ℝ) * subStep j ≤ hi)
    (hsep_init : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ ℓ₁ r₁ j₂ ℓ₂ r₂,
      sep ≤ dist (base i₁ + subStart j₁ ℓ₁ + ((r₁ : Fin (z + 1)).1 : ℝ) * subStep j₁)
        (base i₂ + subStart j₂ ℓ₂ + ((r₂ : Fin (z + 1)).1 : ℝ) * subStep j₂))
    (hsep_new : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ (r₁ : Fin (z + 1)), 1 ≤ j₁.1 →
      ∀ j₂ ℓ₂ (r₂ : Fin (z + 1)),
      sep ≤ dist (base i₁ + gNewStart j₁ + (r₁.1 : ℝ) * subStep j₁)
        (base i₂ + subStart j₂ ℓ₂ + (r₂.1 : ℝ) * subStep j₂))
    (hWminus_eq : ∀ j ℓ, 1 ≤ j.1 → Wminus j ℓ = subStart j ℓ - gNewStart j)
    (hWminus_le_sep : ∀ j ℓ, 1 ≤ j.1 → Wminus j ℓ ≤ sep)
    (hWplus_nn : ∀ j ℓ, 1 ≤ j.1 → 0 ≤ Wplus j ℓ)
    (hratio : ∀ j ℓ, 1 ≤ j.1 → c * (Wplus j ℓ / 2) < Wminus j ℓ / 2)
    (hcov_le : ∀ jStar ℓStar, 1 ≤ jStar.1 → ∀ j ℓ (r : Fin (z + 1)),
      (j.1 < jStar.1 ∨ (j = jStar ∧ ℓ.1 ≤ ℓStar.1)) →
      subStart ⟨0, by omega⟩ ⟨0, hM⟩ ≤ subStart j ℓ + (r.1 : ℝ) * subStep j ∧
        subStart j ℓ + (r.1 : ℝ) * subStep j ≤ subStart ⟨0, by omega⟩ ⟨0, hM⟩ + Wplus jStar ℓStar)
    (hcov_lt : ∀ jStar ℓStar, 1 ≤ jStar.1 → ∀ j ℓ (r : Fin (z + 1)),
      (j.1 < jStar.1 ∨ (j = jStar ∧ ℓ.1 < ℓStar.1)) →
      gNewStart jStar ≤ subStart j ℓ + (r.1 : ℝ) * subStep j ∧
        subStart j ℓ + (r.1 : ℝ) * subStep j ≤ gNewStart jStar + Wplus jStar ℓStar)
    (hcov_new : ∀ jStar ℓStar, 1 ≤ jStar.1 → ∀ (r : Fin (z + 1)),
      gNewStart jStar ≤ gNewStart jStar + (r.1 : ℝ) * subStep jStar ∧
        gNewStart jStar + (r.1 : ℝ) * subStep jStar ≤ gNewStart jStar + Wplus jStar ℓStar)
    (alg : SlidingWindowAlg k z W 1 dmax c) :
    ∃ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
      ValidStream stream W ∧
      HasSpreadBounds stream 1 dmax ∧
      k * (s - 1) * M * (z + 1) ≤ (alg.state stream t).card := by
  classical
  have hs0 : 0 < s := by omega
  let N : ℕ := s * M * k * (z + 1)
  have hN_pos : 0 < N := by positivity
  let loc : Fin N → ℝ := fun m ↦
    let d := layerDecode hk hs0 hM m
    base d.2.2.1 + subStart d.1 d.2.1 + (d.2.2.2.1 : ℝ) * subStep d.1
  let S0 : AdversarialSchedule N 0 :=
    { W := W, hW := hW, initLocs := loc, mStar := ⟨0, hN_pos⟩, addLocs := Fin.elim0 }
  have hsp₀ : HasSpreadBounds S0.stream₀ 1 dmax := by
    refine hasSpreadBounds_of_int_coords hdmax hspan ?_ ?_
    · intro p hp
      obtain ⟨m, rfl⟩ := S0.mem_stream₀.1 hp
      rw [S0.initPt_point]
      exact hint_init _ _ _ _
    · intro p hp
      obtain ⟨m, rfl⟩ := S0.mem_stream₀.1 hp
      rw [S0.initPt_point]
      exact hbnd_init _ _ _ _
  by_cases hge : k * (s - 1) * M * (z + 1) ≤ (alg.state S0.stream₀ S0.t₀).card
  · exact ⟨S0.stream₀, S0.t₀, S0.valid_stream₀, hsp₀, hge⟩
  · exfalso
    push Not at hge
    let T_idx : Finset (Fin N) := Finset.univ.filter fun m ↦ 1 ≤ (layerDecode hk hs0 hM m).1.1
    let T : Finset (TimedPoint ℝ) := T_idx.image S0.initPt
    have hT_sub : T ⊆ S0.stream₀ := by
      intro p hp
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
      exact S0.mem_stream₀.2 ⟨m, rfl⟩
    have hT_card : T.card = k * (s - 1) * M * (z + 1) := by
      rw [Finset.card_image_of_injective _ S0.initPt_injective]
      have hcard_idx : T_idx.card =
          (Finset.univ : Finset (Fin (s - 1) × Fin M × Fin k × Fin (z + 1))).card := by
        apply Finset.card_bij (fun m _ ↦
          let d := layerDecode hk hs0 hM m
          (⟨d.1.1 - 1, by have := d.1.2; omega⟩, d.2.1, d.2.2.1, d.2.2.2))
        · intro _ _; exact Finset.mem_univ _
        · intro m₁ hm₁ m₂ hm₂ heq
          have hj1 : 1 ≤ (layerDecode hk hs0 hM m₁).1.1 := (Finset.mem_filter.1 hm₁).2
          have hj2 : 1 ≤ (layerDecode hk hs0 hM m₂).1.1 := (Finset.mem_filter.1 hm₂).2
          have heq1 := congrArg (fun x ↦ x.1.1) heq
          have heq2 := congrArg (fun x ↦ x.2.1) heq
          have heq3 := congrArg (fun x ↦ x.2.2.1) heq
          have heq4 := congrArg (fun x ↦ x.2.2.2) heq
          dsimp only at heq1 heq2 heq3 heq4
          have hj_eq : (layerDecode hk hs0 hM m₁).1 = (layerDecode hk hs0 hM m₂).1 :=
            Fin.ext (by omega)
          have hdec : layerDecode hk hs0 hM m₁ = layerDecode hk hs0 hM m₂ :=
            Prod.ext hj_eq (Prod.ext heq2 (Prod.ext heq3 heq4))
          have h1 := layerEncode_decode hk hs0 hM m₁
          have h2 := layerEncode_decode hk hs0 hM m₂
          rw [← h1, ← h2, hdec]
        · intro ⟨j', ℓ, i, r⟩ _
          let j : Fin s := ⟨j'.1 + 1, by omega⟩
          refine ⟨layerEncode j ℓ i r, ?_, ?_⟩
          · simp only [T_idx, Finset.mem_filter, Finset.mem_univ, true_and, layerDecode_encode]
            dsimp only [j]; omega
          · simp only [layerDecode_encode]
            refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Prod.ext rfl rfl))
            dsimp only [j]; omega
      rw [hcard_idx, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      ring
    have hlt : (alg.state S0.stream₀ S0.t₀).card < T.card := by omega
    obtain ⟨pStar, hpStar_T, hmiss⟩ :=
      exists_missing_exp_of_card_lt alg S0.valid_stream₀ hT_sub hlt
    obtain ⟨mStar, hmStar_T, rfl⟩ := Finset.mem_image.1 hpStar_T
    set dStar := layerDecode hk hs0 hM mStar
    set jStar : Fin s := dStar.1
    set ℓStar : Fin M := dStar.2.1
    set iStar : Fin k := dStar.2.2.1
    set rStar : Fin (z + 1) := dStar.2.2.2
    have hjStar_ge1 : 1 ≤ jStar.1 := (Finset.mem_filter.1 hmStar_T).2
    have hmStar_enc : layerEncode jStar ℓStar iStar rStar = mStar :=
      layerEncode_decode hk hs0 hM mStar
    let L : ℕ := (z + 1) + rStar.1
    let addLocs : Fin L → ℝ := fun idx ↦
      if h : idx.1 < z + 1 then
        base iStar + gNewStart jStar + (idx.1 : ℝ) * subStep jStar
      else
        base iStar + subStart jStar ℓStar + ((idx.1 - (z + 1) : ℕ) : ℝ) * subStep jStar
    let S : AdversarialSchedule N L :=
      { W := W, hW := hW, initLocs := loc, mStar := mStar, addLocs := addLocs }
    obtain ⟨hstream₀_eq, ht₀_eq, hinit_eq⟩ := AdversarialSchedule.same_initial S S0 rfl rfl
    have hsp : HasSpreadBounds S.stream 1 dmax := by
      refine hasSpreadBounds_of_int_coords hdmax hspan ?_ ?_
      · intro p hp
        rcases S.mem_stream.1 hp with ⟨m, rfl⟩ | ⟨idx, rfl⟩
        · rw [S.initPt_point]; exact hint_init _ _ _ _
        · rw [S.addPt_point]
          change ∃ n : ℤ, addLocs idx = (n : ℝ)
          dsimp only [addLocs]
          split_ifs with hlt
          · exact hint_new iStar jStar ⟨idx.1, hlt⟩ hjStar_ge1
          · exact hint_init iStar jStar ℓStar ⟨idx.1 - (z + 1), by omega⟩
      · intro p hp
        rcases S.mem_stream.1 hp with ⟨m, rfl⟩ | ⟨idx, rfl⟩
        · rw [S.initPt_point]; exact hbnd_init _ _ _ _
        · rw [S.addPt_point]
          change lo ≤ addLocs idx ∧ addLocs idx ≤ hi
          dsimp only [addLocs]
          split_ifs with hlt
          · exact hbnd_new iStar jStar ⟨idx.1, hlt⟩ hjStar_ge1
          · exact hbnd_init iStar jStar ℓStar ⟨idx.1 - (z + 1), by omega⟩
    let clusOf : TimedPoint ℝ → Fin k := fun p ↦
      if h : ∃ m : Fin N, p = S.initPt m then (layerDecode hk hs0 hM h.choose).2.2.1 else iStar
    have hclus_init : ∀ m : Fin N, clusOf (S.initPt m) = (layerDecode hk hs0 hM m).2.2.1 := by
      intro m
      dsimp only [clusOf]
      have hex : ∃ m' : Fin N, S.initPt m = S.initPt m' := ⟨m, rfl⟩
      simp only [hex, ↓reduceDIte]
      rw [← S.initPt_injective hex.choose_spec]
    have hclus_add : ∀ idx : Fin L, clusOf (S.addPt idx) = iStar := by
      intro idx
      dsimp only [clusOf]
      have hnot : ¬ ∃ m : Fin N, S.addPt idx = S.initPt m := by
        rintro ⟨m, heq⟩
        have h1 := S.addPt_arrTime_gt_half_W idx
        have h2 := (S.initPt_arrTime_bounds m).2.1.trans (S.initPt_arrTime_bounds m).2.2
        have ht := congrArg TimedPoint.arrTime heq
        linarith [S.hW]
      simp only [hnot, ↓reduceDIte]
    let C : Fin k → Finset (TimedPoint ℝ) := fun i ↦
      (activePoints S.stream W S.tMinus).filter fun p ↦ clusOf p = i
    have hC_sub : ∀ i, C i ⊆ activePoints S.stream W S.tMinus := fun _ ↦ Finset.filter_subset _ _
    have hC_card : ∀ i, z + 1 ≤ (C i).card := by
      intro i
      let j0 : Fin s := ⟨0, hs0⟩
      let ℓ0 : Fin M := ⟨0, hM⟩
      let g0 : Fin (z + 1) → TimedPoint ℝ := fun r ↦ S.initPt (layerEncode j0 ℓ0 i r)
      have hg0_inj : Function.Injective g0 := by
        intro r₁ r₂ heq
        have hdec := congrArg (layerDecode hk hs0 hM) (S.initPt_injective heq)
        simp only [layerDecode_encode] at hdec
        exact congrArg (fun x ↦ x.2.2.2) hdec
      have hg0_sub : Finset.univ.image g0 ⊆ C i := by
        intro p hp
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [S.mem_activePoints_tMinus]
          refine Or.inl ⟨layerEncode j0 ℓ0 i r, ?_, rfl⟩
          change mStar ≤ layerEncode j0 ℓ0 i r
          rw [← hmStar_enc]
          have hlt : layerEncode jStar ℓStar iStar rStar < layerEncode j0 ℓ0 i r := by
            rw [layerEncode_lt_iff]
            exact Or.inl (by dsimp only [j0]; omega)
          exact hlt.le
        · dsimp only [g0]
          rw [hclus_init, layerDecode_encode]
      calc z + 1 = (Finset.univ.image g0).card := by
            rw [Finset.card_image_of_injective _ hg0_inj, Finset.card_univ, Fintype.card_fin]
        _ ≤ (C i).card := Finset.card_le_card hg0_sub
    have hC_sep : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ p ∈ C i₁, ∀ q ∈ C i₂, sep ≤ dist p.point q.point := by
      intro i₁ i₂ hne p hp q hq
      obtain ⟨hpA, hpc⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqA, hqc⟩ := Finset.mem_filter.1 hq
      have hdesc : ∀ (i : Fin k) (x : TimedPoint ℝ),
          x ∈ activePoints S.stream W S.tMinus → clusOf x = i →
          (∃ (j : Fin s) (ℓ : Fin M) (r : Fin (z + 1)),
            x.point = base i + subStart j ℓ + (r.1 : ℝ) * subStep j) ∨
          (∃ (r : Fin (z + 1)), i = iStar ∧
            x.point = base iStar + gNewStart jStar + (r.1 : ℝ) * subStep jStar) := by
        intro i x hxA hxc
        rw [S.mem_activePoints_tMinus] at hxA
        rcases hxA with ⟨m, _, rfl⟩ | ⟨idx, rfl⟩
        · rw [hclus_init] at hxc
          left
          refine ⟨(layerDecode hk hs0 hM m).1, (layerDecode hk hs0 hM m).2.1,
            (layerDecode hk hs0 hM m).2.2.2, ?_⟩
          rw [S.initPt_point]
          change loc m = _
          dsimp only [loc]
          rw [hxc]
        · rw [hclus_add] at hxc
          rw [S.addPt_point]
          change (∃ (j : Fin s) (ℓ : Fin M) (r : Fin (z + 1)),
            addLocs idx = base i + subStart j ℓ + (r.1 : ℝ) * subStep j) ∨
            (∃ (r : Fin (z + 1)), i = iStar ∧
              addLocs idx = base iStar + gNewStart jStar + (r.1 : ℝ) * subStep jStar)
          dsimp only [addLocs]
          split_ifs with hlt
          · exact Or.inr ⟨⟨idx.1, hlt⟩, hxc.symm, rfl⟩
          · left
            refine ⟨jStar, ℓStar, ⟨idx.1 - (z + 1), by omega⟩, ?_⟩
            rw [hxc]
      rcases hdesc i₁ p hpA hpc with ⟨j₁, ℓ₁, r₁, hp_eq⟩ | ⟨r₁, hi₁, hp_eq⟩ <;>
      rcases hdesc i₂ q hqA hqc with ⟨j₂, ℓ₂, r₂, hq_eq⟩ | ⟨r₂, hi₂, hq_eq⟩
      · rw [hp_eq, hq_eq]
        exact hsep_init i₁ i₂ hne j₁ ℓ₁ r₁ j₂ ℓ₂ r₂
      · rw [hp_eq, hq_eq, dist_comm]
        exact hsep_new iStar i₁ (by rw [← hi₂]; exact hne.symm) jStar r₂ hjStar_ge1 j₁ ℓ₁ r₁
      · rw [hp_eq, hq_eq]
        exact hsep_new iStar i₂ (by rw [← hi₁]; exact hne) jStar r₁ hjStar_ge1 j₂ ℓ₂ r₂
      · exact absurd (hi₁.trans hi₂.symm) hne
    let a : Fin (z + 1) → TimedPoint ℝ := fun m ↦ S.addPt ⟨m.1, by omega⟩
    let b : Fin (z + 1) → TimedPoint ℝ := fun n ↦
      if h : n.1 < rStar.1 then S.addPt ⟨(z + 1) + n.1, by omega⟩
      else S.initPt (layerEncode jStar ℓStar iStar n)
    have ha_inj : Function.Injective a := fun m₁ m₂ heq ↦
      Fin.ext (congrArg (Fin.val : Fin L → ℕ) (S.addPt_injective heq))
    have hb_inj : Function.Injective b := by
      intro n₁ n₂ heq
      dsimp only [b] at heq
      by_cases h₁ : n₁.1 < rStar.1 <;> by_cases h₂ : n₂.1 < rStar.1 <;>
        simp only [h₁, h₂, ↓reduceDIte] at heq
      · have hfin := congrArg Fin.val (S.addPt_injective heq)
        dsimp only at hfin
        exact Fin.ext (by omega)
      · exfalso
        have h1 := S.addPt_arrTime_gt_half_W ⟨(z + 1) + n₁.1, by omega⟩
        have hb2 := S.initPt_arrTime_bounds (layerEncode jStar ℓStar iStar n₂)
        have h2 := hb2.2.1.trans hb2.2.2
        have ht := congrArg TimedPoint.arrTime heq
        linarith [S.hW]
      · exfalso
        have hb1 := S.initPt_arrTime_bounds (layerEncode jStar ℓStar iStar n₁)
        have h1 := hb1.2.1.trans hb1.2.2
        have h2 := S.addPt_arrTime_gt_half_W ⟨(z + 1) + n₂.1, by omega⟩
        have ht := congrArg TimedPoint.arrTime heq
        linarith [S.hW]
      · have hdec := congrArg (layerDecode hk hs0 hM) (S.initPt_injective heq)
        simp only [layerDecode_encode] at hdec
        exact congrArg (fun x ↦ x.2.2.2) hdec
    have haC : ∀ m, a m ∈ C iStar := fun m ↦
      Finset.mem_filter.2 ⟨S.mem_activePoints_tMinus.2 (Or.inr ⟨⟨m.1, by omega⟩, rfl⟩),
        hclus_add _⟩
    have hbC : ∀ n, b n ∈ C iStar := by
      intro n
      rw [Finset.mem_filter]
      dsimp only [b]
      split_ifs with hlt
      · exact ⟨S.mem_activePoints_tMinus.2 (Or.inr ⟨⟨(z + 1) + n.1, by omega⟩, rfl⟩), hclus_add _⟩
      · refine ⟨S.mem_activePoints_tMinus.2 (Or.inl ⟨layerEncode jStar ℓStar iStar n, ?_, rfl⟩), ?_⟩
        · change mStar ≤ layerEncode jStar ℓStar iStar n
          rw [← hmStar_enc]
          by_cases heq : n = rStar
          · rw [heq]
          · apply le_of_lt
            rw [layerEncode_lt_iff]
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩))
        · rw [hclus_init, layerDecode_encode]
    have hdisj : ∀ m n, a m ≠ b n := by
      intro m n heq
      dsimp only [a, b] at heq
      split_ifs at heq with hlt
      · have hval := congrArg Fin.val (S.addPt_injective heq)
        dsimp only at hval
        omega
      · have h1 := S.addPt_arrTime_gt_half_W ⟨m.1, by omega⟩
        have hb2 := S.initPt_arrTime_bounds (layerEncode jStar ℓStar iStar n)
        have h2 := hb2.2.1.trans hb2.2.2
        have ht := congrArg TimedPoint.arrTime heq
        linarith [S.hW]
    have ha_loc : ∀ m : Fin (z + 1),
        (a m).point = (base iStar + gNewStart jStar) + (m.1 : ℝ) * subStep jStar := by
      intro m
      dsimp only [a]
      rw [S.addPt_point]
      change addLocs ⟨m.1, _⟩ = _
      dsimp only [addLocs]
      simp [m.2]
    have hb_loc : ∀ n : Fin (z + 1),
        (b n).point = (base iStar + subStart jStar ℓStar) + (n.1 : ℝ) * subStep jStar := by
      intro n
      dsimp only [b]
      split_ifs with hlt
      · rw [S.addPt_point]
        change addLocs ⟨(z + 1) + n.1, _⟩ = _
        dsimp only [addLocs]
        have hnot : ¬ (z + 1) + n.1 < z + 1 := by omega
        simp [hnot]
      · rw [S.initPt_point]
        change loc _ = _
        dsimp only [loc]
        rw [layerDecode_encode]
    have hspan_eq : (base iStar + subStart jStar ℓStar) - (base iStar + gNewStart jStar) =
        Wminus jStar ℓStar := by
      rw [hWminus_eq jStar ℓStar hjStar_ge1]; ring
    have hopt_minus :
        Wminus jStar ℓStar / 2 ≤ optRadius k z (activePoints S.stream W S.tMinus) := by
      rw [← hspan_eq]
      exact optRadius_ge_half_span_of_k_clusters_two_grids iStar hC_sub hC_card hC_sep
        ha_inj hb_inj haC hbC hdisj (hstep_nn jStar) ha_loc hb_loc
        (by rw [hspan_eq]; exact hWminus_le_sep jStar ℓStar hjStar_ge1)
    let O : Finset (TimedPoint ℝ) :=
      (Finset.univ.filter fun n : Fin (z + 1) ↦ n ≠ rStar).image b
    have hO_sub : O ⊆ activePoints S.stream W S.tPlus := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
      have hne : n ≠ rStar := (Finset.mem_filter.1 hn).2
      rw [S.mem_activePoints_tPlus]
      dsimp only [b]
      split_ifs with hlt
      · exact Or.inr ⟨⟨(z + 1) + n.1, by omega⟩, rfl⟩
      · refine Or.inl ⟨layerEncode jStar ℓStar iStar n, ?_, rfl⟩
        change mStar < layerEncode jStar ℓStar iStar n
        rw [← hmStar_enc, layerEncode_lt_iff]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, by omega⟩))
    have hO_card : O.card ≤ z := by
      calc O.card ≤ (Finset.univ.filter fun n : Fin (z + 1) ↦ n ≠ rStar).card :=
            Finset.card_image_le
        _ = (Finset.univ.erase rStar).card := by
            congr 1; ext n; simp [Finset.mem_erase, and_comm]
        _ = z := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]; omega
    let loI : Fin k → ℝ := fun i ↦
      if i = iStar then base i + gNewStart jStar else base i + subStart ⟨0, hs0⟩ ⟨0, hM⟩
    let hiI : Fin k → ℝ := fun i ↦ loI i + Wplus jStar ℓStar
    have hopt_plus : optRadius k z (activePoints S.stream W S.tPlus) ≤ Wplus jStar ℓStar / 2 := by
      refine optRadius_le_half_width_of_intervals (lo := loI) (hi := hiI)
        (hWplus_nn jStar ℓStar hjStar_ge1) hO_sub hO_card (fun i ↦ by dsimp only [hiI]; linarith) ?_
      intro p hp hpO
      rw [S.mem_activePoints_tPlus] at hp
      rcases hp with ⟨m, hgt, rfl⟩ | ⟨idx, rfl⟩
      · set d := layerDecode hk hs0 hM m
        have hm_enc : layerEncode d.1 d.2.1 d.2.2.1 d.2.2.2 = m := layerEncode_decode hk hs0 hM m
        change mStar < m at hgt
        rw [← hmStar_enc, ← hm_enc, layerEncode_lt_iff] at hgt
        refine ⟨d.2.2.1, ?_⟩
        rw [S.initPt_point]
        change loI d.2.2.1 ≤ loc m ∧ loc m ≤ hiI d.2.2.1
        dsimp only [loc, hiI, loI]
        by_cases hi_eq : d.2.2.1 = iStar
        · simp only [hi_eq, ↓reduceIte]
          have hlt_lex : d.1.1 < jStar.1 ∨ (d.1 = jStar ∧ d.2.1.1 < ℓStar.1) := by
            rcases hgt with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1.symm, h2⟩
            · exfalso; rw [hi_eq] at h3; omega
            · exfalso
              apply hpO
              have hnr : d.2.2.2 ≠ rStar := Fin.ne_of_gt h4
              refine Finset.mem_image.2 ⟨d.2.2.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnr⟩, ?_⟩
              dsimp only [b]
              have hnot : ¬ d.2.2.2.1 < rStar.1 := by omega
              simp only [hnot, ↓reduceDIte]
              rw [h1, h2, h3, hm_enc]
          obtain ⟨h1, h2⟩ := hcov_lt jStar ℓStar hjStar_ge1 d.1 d.2.1 d.2.2.2 hlt_lex
          rw [hi_eq]
          constructor <;> linarith
        · simp only [hi_eq, ↓reduceIte]
          have hle_lex : d.1.1 < jStar.1 ∨ (d.1 = jStar ∧ d.2.1.1 ≤ ℓStar.1) := by
            rcases hgt with h1 | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1.symm, h2.le⟩
            · exact Or.inr ⟨h1.symm, by rw [h2]⟩
            · exact Or.inr ⟨h1.symm, by rw [h2]⟩
          obtain ⟨h1, h2⟩ := hcov_le jStar ℓStar hjStar_ge1 d.1 d.2.1 d.2.2.2 hle_lex
          constructor <;> linarith
      · by_cases hlt : idx.1 < z + 1
        · refine ⟨iStar, ?_⟩
          rw [S.addPt_point]
          change loI iStar ≤ addLocs idx ∧ addLocs idx ≤ hiI iStar
          dsimp only [addLocs, hiI, loI]
          simp only [hlt, ↓reduceDIte, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hcov_new jStar ℓStar hjStar_ge1 ⟨idx.1, hlt⟩
          constructor <;> linarith
        · exfalso
          apply hpO
          have hidx_lt : idx.1 < (z + 1) + rStar.1 := idx.2
          let n : Fin (z + 1) := ⟨idx.1 - (z + 1), by omega⟩
          have hnr : n ≠ rStar := Fin.ne_of_lt (by change idx.1 - (z + 1) < rStar.1; omega)
          refine Finset.mem_image.2 ⟨n, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnr⟩, ?_⟩
          dsimp only [b]
          have hnlt : n.1 < rStar.1 := by change idx.1 - (z + 1) < rStar.1; omega
          simp only [hnlt, ↓reduceDIte]
          congr 1
          exact Fin.ext (by change (z + 1) + (idx.1 - (z + 1)) = idx.1; omega)
    have hratio_act : c * optRadius k z (activePoints S.stream W S.tPlus) <
        optRadius k z (activePoints S.stream W S.tMinus) := by
      have h1 := hratio jStar ℓStar hjStar_ge1
      have h2 := mul_le_mul_of_nonneg_left hopt_plus hc
      linarith
    exact S.contradiction_of_missing_exp alg hsp
      (by simpa [hstream₀_eq, ht₀_eq, hinit_eq] using hmiss) hratio_act

end

end Papers.arxiv_2109_11853

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.LocalCorrection

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Dictator Testing and Two-Stage Random-Restriction Isolation

Provides the spectral dictator characterization, two-stage random-restriction coordinate isolation
lower bound, empirical dictator testing, and pairwise correlation deduplication primitives used in
the constructive proof of Corollary 4.3 (`corollary:get-oracles`, `main-no-comments.tex:555-558`) of
Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section DictatorTestingAndIsolation

local instance instNeZeroMaxOne (n : ℕ) : NeZero (max 1 n) := ⟨by positivity⟩

/-! ### Dictator Test Identities and Soundness -/

private theorem fourierCoeff_neg_fn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (fun x ↦ -h x) S = -fourierCoeff h S := by
  simp only [fourierCoeff, neg_mul, expect_neg_distrib]

private theorem fourierCoeff_comp_addLeft {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → Bool) → ℝ) (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun z ↦ G (a + z)) S = fourierCoeff G S * chi ℝ S a := by
  have hinv (z : ι → Bool) : (a + z) + a = z := by
    ext i
    simp only [Pi.add_apply, Bool.add_eq_xor]
    cases a i <;> cases z i <;> rfl
  have hchi (z : ι → Bool) : chi ℝ S z = chi ℝ S (a + z) * chi ℝ S a := by
    conv_lhs => rw [← hinv z]
    rw [chi_add]
  change (𝔼 z, G (a + z) * chi ℝ S z) = fourierCoeff G S * chi ℝ S a
  have hpt (z : ι → Bool) :
      G (a + z) * chi ℝ S z = (G (a + z) * chi ℝ S (a + z)) * chi ℝ S a := by
    rw [hchi]; ring
  simp_rw [hpt, ← expect_mul]
  congr 1
  exact Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ ↦ rfl

private theorem expect_four_point_eq_sum_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → Bool) → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, G x * G y * G z * G (x + y + z)) =
      ∑ S, fourierCoeff G S ^ 4 := by
  have dinner (x y : ι → Bool) :
      (𝔼 z, G x * G y * G z * G (x + y + z)) =
        ∑ S, fourierCoeff G S ^ 2 * (G x * chi ℝ S x) * (G y * chi ℝ S y) := by
    have hfactor : (fun z ↦ G x * G y * G z * G (x + y + z)) =
        fun z ↦ (G x * G y) * (G z * G ((x + y) + z)) := by ext z; ring
    rw [hfactor, ← mul_expect, expect_mul_eq_sum_fourierCoeff_mul, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [fourierCoeff_comp_addLeft, chi_add]
    ring
  simp_rw [dinner, expect_sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  have h1 (x : ι → Bool) :
      (𝔼 y, fourierCoeff G S ^ 2 * (G x * chi ℝ S x) * (G y * chi ℝ S y)) =
        (fourierCoeff G S ^ 2 * fourierCoeff G S) * (G x * chi ℝ S x) := by
    rw [← mul_expect]
    change fourierCoeff G S ^ 2 * (G x * chi ℝ S x) * fourierCoeff G S = _
    ring
  simp_rw [h1, ← mul_expect]
  change (fourierCoeff G S ^ 2 * fourierCoeff G S) * fourierCoeff G S = _
  ring

private theorem expect_half_stab_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → Bool) → ℝ) :
    (𝔼 b : ι → Bool, 𝔼 x, 𝔼 c, G x * G ((maskFinset b).piecewise x c)) =
      ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff G S ^ 2 := by
  have dinner (b : ι → Bool) :
      (𝔼 x, 𝔼 c, G x * G ((maskFinset b).piecewise x c)) =
        ∑ S, fourierCoeff G S ^ 2 * (if S ⊆ maskFinset b then 1 else 0) := by
    have h1 : (fun x ↦ 𝔼 c, G x * G ((maskFinset b).piecewise x c)) =
        fun x ↦ G x * 𝔼 c, G ((maskFinset b).piecewise x c) := by
      ext x; rw [← mul_expect]
    rw [h1, expect_mul_expect_piecewise, sum_filter]
    exact sum_congr rfl fun S _ ↦ by split_ifs <;> ring
  simp_rw [dinner, ← bernoulliAverage_one_half, bernoulliAverage_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [bernoulliAverage_const_mul]
  let gFactor (j : ι) (bit : Bool) : ℝ :=
    if j ∈ S then (if bit then 1 else 0) else 1
  have hprod : (fun b : ι → Bool ↦ if S ⊆ maskFinset b then (1 : ℝ) else 0) =
      fun b ↦ ∏ j : ι, gFactor j (b j) := by
    ext b
    by_cases hS : S ⊆ maskFinset b
    · rw [ite_eq_left hS]
      symm
      refine prod_eq_one fun j _ ↦ ?_
      dsimp [gFactor]
      by_cases hj : j ∈ S
      · have hbj : b j = true := (mem_filter.mp (hS hj)).2
        simp [hj, hbj]
      · simp [hj]
    · rw [ite_eq_right hS]
      symm
      obtain ⟨j, hjS, hjnot⟩ := not_subset.mp hS
      have hbj : b j = false := by
        by_contra htrue
        exact hjnot (mem_filter.mpr ⟨mem_univ j, Bool.eq_true_of_not_eq_false htrue⟩)
      exact prod_eq_zero (mem_univ j) (by simp [gFactor, hjS, hbj])
  rw [hprod, bernoulliAverage_prod (1 / 2) gFactor]
  have hterm (j : ι) :
      ((1 - (1 / 2 : ℝ)) * gFactor j false + (1 / 2 : ℝ) * gFactor j true) =
        if j ∈ S then (1 / 2 : ℝ) else 1 := by
    dsimp [gFactor]
    by_cases hj : j ∈ S <;> simp [hj]
  simp_rw [hterm]
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ S)]
  have hf1 : univ.filter (· ∈ S) = S := by ext j; simp
  have hp2 : (∏ x ∈ univ.filter (· ∉ S), if x ∈ S then (1 / 2 : ℝ) else 1) = 1 :=
    prod_eq_one fun x hx ↦ by simp [(mem_filter.mp hx).2]
  rw [hf1, hp2, mul_one, prod_congr rfl (g := fun _ ↦ (1 / 2 : ℝ)) fun x hx ↦ by simp [hx],
    prod_const, mul_comm]

private theorem fourierCoeff_dictator_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    fourierCoeff (toRealSign (dictator i)) {j} = if i = j then 1 else 0 := by
  rw [toRealSign_dictator, fourierCoeff_chi]
  by_cases hij : i = j <;> simp [hij]

private theorem fourierCoeff_antiDictator_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    fourierCoeff (toRealSign (antiDictator i)) {j} = if i = j then -1 else 0 := by
  rw [toRealSign_antiDictator_eq_neg, fourierCoeff_neg_fn, fourierCoeff_dictator_singleton]
  split_ifs <;> ring

private theorem relDist_of_isSignedDictator_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j j' : ι} (hne : j ≠ j') {d₁ d₂ : (ι → Bool) → Bool}
    (hd₁ : IsSignedDictator j d₁) (hd₂ : IsSignedDictator j' d₂) :
    relDist d₁ d₂ = 1 / 2 := by
  rw [relDist_eq_one_sub_boolCorr_div_two]
  have hc0 : boolCorr d₁ d₂ = 0 := by
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · rw [← fourierCoeff_toRealSign_singleton, fourierCoeff_dictator_singleton,
        ite_eq_right hne]
    · rw [boolCorr_antiDictator_right, ← fourierCoeff_toRealSign_singleton,
        fourierCoeff_dictator_singleton, ite_eq_right hne, neg_zero]
    · rw [← fourierCoeff_toRealSign_singleton, fourierCoeff_antiDictator_singleton,
        ite_eq_right hne]
    · rw [boolCorr_antiDictator_right, ← fourierCoeff_toRealSign_singleton,
        fourierCoeff_antiDictator_singleton, ite_eq_right hne, neg_zero]
  linarith

/-- Uniqueness of close signed-dictator coordinates whenever `ν < 1 / 4`. -/
theorem isCloseToSignedDictator_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ℝ} (hν : ν < 1 / 4) {g : (ι → Bool) → Bool} {j j' : ι}
    (hj : IsCloseToSignedDictator ν j g) (hj' : IsCloseToSignedDictator ν j' g) :
    j = j' := by
  by_contra hne
  obtain ⟨d₁, hd₁s, hd₁c⟩ : ∃ d₁, IsSignedDictator j d₁ ∧ relDist g d₁ ≤ ν := by
    rcases hj with h | h
    · exact ⟨dictator j, Or.inl rfl, h⟩
    · exact ⟨antiDictator j, Or.inr rfl, h⟩
  obtain ⟨d₂, hd₂s, hd₂c⟩ : ∃ d₂, IsSignedDictator j' d₂ ∧ relDist g d₂ ≤ ν := by
    rcases hj' with h | h
    · exact ⟨dictator j', Or.inl rfl, h⟩
    · exact ⟨antiDictator j', Or.inr rfl, h⟩
  have htri := relDist_triangle d₁ g d₂
  rw [relDist_comm d₁ g, relDist_of_isSignedDictator_ne hne hd₁s hd₂s] at htri
  linarith

private theorem isCloseToSignedDictator_of_stats {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool}
    (h0 : |fourierCoeff (toRealSign g) ∅| ≤ 7 / 100)
    (hstab : 43 / 100 ≤ ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff (toRealSign g) S ^ 2)
    (h4 : 81 / 100 ≤ ∑ S, fourierCoeff (toRealSign g) S ^ 4) :
    ∃! j : ι, IsCloseToSignedDictator (1 / 20) j g := by
  set G := toRealSign g
  have hparseval : ∑ S, fourierCoeff G S ^ 2 = 1 := fact_parseval_bool g
  have hexists_heavy : ∃ S : Finset ι, 81 / 100 ≤ fourierCoeff G S ^ 2 := by
    by_contra hall
    push Not at hall
    obtain ⟨S₀, _, hS₀_pos⟩ : ∃ S₀ ∈ (univ : Finset (Finset ι)), 0 < fourierCoeff G S₀ ^ 2 := by
      by_contra hzero
      push Not at hzero
      have hsum0 : ∑ S, fourierCoeff G S ^ 2 = 0 :=
        sum_eq_zero fun S hS ↦ le_antisymm (hzero S hS) (sq_nonneg _)
      linarith
    have hlt_sum : ∑ S, fourierCoeff G S ^ 4 < ∑ S, (81 / 100 : ℝ) * fourierCoeff G S ^ 2 := by
      refine sum_lt_sum (fun S _ ↦ ?_) ⟨S₀, mem_univ S₀, ?_⟩
      · calc fourierCoeff G S ^ 4
            = fourierCoeff G S ^ 2 * fourierCoeff G S ^ 2 := by ring
          _ ≤ (81 / 100 : ℝ) * fourierCoeff G S ^ 2 :=
              mul_le_mul_of_nonneg_right (hall S).le (sq_nonneg _)
      · calc fourierCoeff G S₀ ^ 4
            = fourierCoeff G S₀ ^ 2 * fourierCoeff G S₀ ^ 2 := by ring
          _ < (81 / 100 : ℝ) * fourierCoeff G S₀ ^ 2 :=
              mul_lt_mul_of_pos_right (hall S₀) hS₀_pos
    rw [← mul_sum, hparseval, mul_one] at hlt_sum
    linarith
  obtain ⟨Sstar, hSstar⟩ := hexists_heavy
  have hSstar_ne : Sstar ≠ ∅ := by
    intro heq
    subst heq
    have hsq0 : fourierCoeff G ∅ ^ 2 ≤ (7 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (fourierCoeff G ∅)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    linarith
  have hSstar_le1 : #Sstar ≤ 1 := by
    by_contra hgt1
    have hge2 : 2 ≤ #Sstar := by omega
    have hpow_le : (1 / 2 : ℝ) ^ #Sstar ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ #Sstar
          ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hge2
        _ = 1 / 4 := by norm_num
    have hsplit := (add_sum_erase univ (fun S ↦ (1 / 2 : ℝ) ^ #S * fourierCoeff G S ^ 2)
      (mem_univ Sstar)).symm
    have hsplit_p := (add_sum_erase univ (fun S ↦ fourierCoeff G S ^ 2)
      (mem_univ Sstar)).symm
    rw [hparseval] at hsplit_p
    have hrest : ∑ S ∈ univ.erase Sstar, (1 / 2 : ℝ) ^ #S * fourierCoeff G S ^ 2 ≤
        1 - fourierCoeff G Sstar ^ 2 := by
      calc ∑ S ∈ univ.erase Sstar, (1 / 2 : ℝ) ^ #S * fourierCoeff G S ^ 2
          ≤ ∑ S ∈ univ.erase Sstar, 1 * fourierCoeff G S ^ 2 :=
            sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_one₀ (by norm_num) (by norm_num)) (sq_nonneg _)
        _ = 1 - fourierCoeff G Sstar ^ 2 := by simp only [one_mul]; linarith
    have hterm_le : (1 / 2 : ℝ) ^ #Sstar * fourierCoeff G Sstar ^ 2 ≤
        (1 / 4) * fourierCoeff G Sstar ^ 2 :=
      mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    linarith
  have hcard1 : #Sstar = 1 := by
    have hpos : 0 < #Sstar := (nonempty_iff_ne_empty.mpr hSstar_ne).card_pos
    omega
  obtain ⟨j, rfl⟩ := card_eq_one.mp hcard1
  have habs_ge : 9 / 10 ≤ |fourierCoeff G {j}| := by
    have hsq : (9 / 10 : ℝ) ^ 2 ≤ |fourierCoeff G {j}| ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (fourierCoeff G {j})]
  have hj_close : IsCloseToSignedDictator (1 / 20) j g := by
    rw [fourierCoeff_toRealSign_singleton] at habs_ge
    rcases le_abs.mp habs_ge with hpos | hneg
    · exact Or.inl (isClose_iff_boolCorr.mpr (by linarith))
    · right
      rw [isClose_iff_boolCorr, boolCorr_antiDictator_right]
      linarith
  exact ⟨j, hj_close, fun j' hj' ↦
    (isCloseToSignedDictator_unique (by norm_num : (1 / 20 : ℝ) < 1 / 4) hj_close hj').symm⟩

private theorem stats_of_isCloseToSignedDictator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i : ι} {g : (ι → Bool) → Bool}
    (hg : IsCloseToSignedDictator (1 / 50) i g) :
    |fourierCoeff (toRealSign g) ∅| ≤ 1 / 20 ∧
      9 / 20 ≤ ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff (toRealSign g) S ^ 2 ∧
      84 / 100 ≤ ∑ S, fourierCoeff (toRealSign g) S ^ 4 := by
  set G := toRealSign g
  have hgi_ge : 24 / 25 ≤ |fourierCoeff G {i}| := by
    rw [fourierCoeff_toRealSign_singleton]
    rcases hg with h | h
    · have h1 := isClose_iff_boolCorr.mp h
      exact (by linarith : 24 / 25 ≤ boolCorr g (dictator i)).trans (le_abs_self _)
    · have h1 := isClose_iff_boolCorr.mp h
      rw [boolCorr_antiDictator_right] at h1
      exact (by linarith : 24 / 25 ≤ -boolCorr g (dictator i)).trans (neg_le_abs _)
  have hgi_sq : (24 / 25 : ℝ) ^ 2 ≤ fourierCoeff G {i} ^ 2 := by
    rw [← sq_abs (fourierCoeff G {i})]
    exact pow_le_pow_left₀ (by norm_num) hgi_ge 2
  have h0_le : |fourierCoeff G ∅| ≤ 1 / 20 := by
    have hmean_dict : ∀ d, IsSignedDictator i d → fourierCoeff (toRealSign d) ∅ = 0 := by
      intro d hd
      rcases hd with rfl | rfl
      · rw [toRealSign_dictator, fourierCoeff_chi]
        simp
      · rw [toRealSign_antiDictator, fourierCoeff_neg_fn, fourierCoeff_chi]
        simp
    obtain ⟨d, hds, hdc⟩ : ∃ d, IsSignedDictator i d ∧ relDist g d ≤ 1 / 50 := by
      rcases hg with h | h
      · exact ⟨dictator i, Or.inl rfl, h⟩
      · exact ⟨antiDictator i, Or.inr rfl, h⟩
    have hd0 := hmean_dict d hds
    rw [fourierCoeff_empty] at hd0 ⊢
    have hdiff : |(𝔼 x, G x) - 𝔼 x, toRealSign d x| ≤ 2 * relDist g d := by
      rw [← expect_sub_distrib]
      calc |𝔼 x, (G x - toRealSign d x)|
          ≤ 𝔼 x, |G x - toRealSign d x| := abs_expect_le _ _
        _ = 2 * relDist g d := by
            have hpt (x : ι → Bool) : |G x - toRealSign d x| =
                2 * (if g x ≠ d x then (1 : ℝ) else 0) :=
              abs_toRealSign_sub_toRealSign g d x
            simp_rw [hpt, ← mul_expect, Fintype.expect_eq_sum_div_card, sum_boole,
              Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
            congr 1
    rw [hd0, sub_zero] at hdiff
    linarith
  have hstab_ge : 9 / 20 ≤ ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff G S ^ 2 := by
    have hsingle := single_le_sum (f := fun S : Finset ι ↦ (1 / 2 : ℝ) ^ #S * fourierCoeff G S ^ 2)
      (fun S _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) (mem_univ ({i} : Finset ι))
    simp only [card_singleton, pow_one] at hsingle
    linarith
  have h4_ge : 84 / 100 ≤ ∑ S, fourierCoeff G S ^ 4 := by
    have hsingle := single_le_sum (f := fun S : Finset ι ↦ fourierCoeff G S ^ 4)
      (fun S _ ↦ by positivity) (mem_univ ({i} : Finset ι))
    have hpow4 : (24 / 25 : ℝ) ^ 4 ≤ fourierCoeff G {i} ^ 4 := by
      calc (24 / 25 : ℝ) ^ 4
          = ((24 / 25 : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (fourierCoeff G {i} ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hgi_sq 2
        _ = fourierCoeff G {i} ^ 4 := by ring
    linarith [show (84 / 100 : ℝ) ≤ (24 / 25 : ℝ) ^ 4 by norm_num]
  exact ⟨h0_le, hstab_ge, h4_ge⟩

/-! ### Two-Stage Random-Restriction Isolation Probability -/

private theorem uniformOfFintype_prob_ge_of_expect_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Φ : Ω → ℝ} {c : ℝ} (hΦ1 : ∀ ω, Φ ω ≤ 1) (hexp : 2 * c ≤ 𝔼 ω, Φ ω) :
    c ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ Φ ω}).toReal := by
  classical
  have hsum := Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul Φ
  have hprob := Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite
    (PMF.uniformOfFintype Ω) {ω | c ≤ Φ ω}
  have hpt (ω : Ω) : Φ ω ≤ c + (if ω ∈ {ω | c ≤ Φ ω} then (1 : ℝ) else 0) * (1 - c) := by
    split_ifs with hω
    · linarith [hΦ1 ω]
    · simp only [Set.mem_ofPred_eq, not_le] at hω
      linarith
  have hle : ∑ ω, ((PMF.uniformOfFintype Ω) ω).toReal * Φ ω ≤
      c + (1 - c) * ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ Φ ω}).toReal := by
    calc ∑ ω, ((PMF.uniformOfFintype Ω) ω).toReal * Φ ω
        ≤ ∑ ω, ((PMF.uniformOfFintype Ω) ω).toReal *
            (c + (if ω ∈ {ω | c ≤ Φ ω} then (1 : ℝ) else 0) * (1 - c)) :=
          sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
      _ = c + (1 - c) * ∑ ω, ((PMF.uniformOfFintype Ω) ω).toReal *
            (if ω ∈ {ω | c ≤ Φ ω} then (1 : ℝ) else 0) := by
          simp only [mul_add, sum_add_distrib, ← sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
          congr 1; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = c + (1 - c) * ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ Φ ω}).toReal := by
          rw [hprob]
  rw [hsum] at hle
  have hc1 : c ≤ 1 := by
    have hle1 : 𝔼 ω, Φ ω ≤ 1 := (expect_le_expect fun ω _ ↦ hΦ1 ω).trans (by simp)
    linarith
  have hp0 : 0 ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ Φ ω}).toReal :=
    ENNReal.toReal_nonneg
  have hp_le1 : ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | c ≤ Φ ω}).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one (PMF.uniformOfFintype Ω) {ω | c ≤ Φ ω})
    rwa [ENNReal.toReal_one] at h1
  nlinarith

/-- Markov's inequality for uniform distributions on finite nonempty types. -/
theorem uniformOfFintype_prob_le_markov {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Φ : Ω → ℝ} {a : ℝ} (hΦ0 : ∀ ω, 0 ≤ Φ ω) (ha : 0 < a) :
    ((PMF.uniformOfFintype Ω).toOuterMeasure {ω | a ≤ Φ ω}).toReal ≤ (𝔼 ω, Φ ω) / a := by
  classical
  rw [le_div_iff₀ ha, mul_comm,
    ← Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, mul_sum]
  refine sum_le_sum fun ω _ ↦ ?_
  rw [mul_comm a, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with hω
  · simpa using (show a ≤ Φ ω from hω)
  · simpa using hΦ0 ω

/-- Raw two-stage candidate sample tuple `((mA, z), mB, wu)`. -/
abbrev RawCand (ι : Type*) (k Q_B M_disc : ℕ) : Type _ :=
  ((ι → Fin (max 1 (2 * k))) × (ι → Bool)) ×
    (ι → Fin (max 1 Q_B)) × (Fin M_disc → (ι → Bool) × (ι → Bool))

/-- Build an unboosted `OracleDesc ι` from a raw candidate tuple `t`. -/
@[expose] def mkRawDesc {ι : Type*} [Fintype ι] {k Q_B M_disc : ℕ}
    (t : RawCand ι k Q_B M_disc) : OracleDesc ι where
  firstMask := maskFinset fun j ↦ decide ((t.1.1 j : ℕ) < 1)
  firstFix := t.1.2
  secondMask := maskFinset fun j ↦ decide ((t.2.1 j : ℕ) < 1)
  numPairs := M_disc
  pairs := t.2.2
  numBoost := 0
  boostMasks := Fin.elim0

/-- `mkRawDesc t` has `numPairs = M_disc`. -/
theorem mkRawDesc_numPairs {ι : Type*} [Fintype ι] {k Q_B M_disc : ℕ}
    (t : RawCand ι k Q_B M_disc) : (mkRawDesc t).numPairs = M_disc :=
  rfl

/-- Attach `R` local-correction boosting masks `ys` to an `OracleDesc ι`. -/
@[expose] def withBoostMasks {ι : Type*} (θ : OracleDesc ι) (R : ℕ)
    (ys : Fin R → (ι → Bool)) : OracleDesc ι :=
  { θ with numBoost := R, boostMasks := ys }

/-- Attaching local-correction boosting masks leaves `evalRawDesc` unchanged. -/
@[simp]
theorem evalRawDesc_withBoostMasks {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ : OracleDesc ι) (R : ℕ) (ys : Fin R → (ι → Bool)) :
    evalRawDesc f (withBoostMasks θ R ys) = evalRawDesc f θ := rfl

/-- Single-draw two-stage isolation probability lower bound: for any coordinate `i` with
`τ ≤ lowDegInf k i (toRealSign f)`, a uniform `RawCand` yields a `1 / 50`-close signed dictator on
`i` with probability at least `τ / (64 * k * Q_B)`. -/
theorem sampleRawCand_hit_prob {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool)
    {τ : ℝ} (hτ0 : 0 < τ)
    {i : ι} (hi : τ ≤ lowDegInf k i (toRealSign f)) :
    let γ := Real.sqrt (τ / (8 * (k : ℝ)))
    let Q_B := max 2 (Nat.ceil (1600 / γ ^ 2))
    let M_disc := max 1 (fourierSampleCount (γ / 4) (1 / 400))
    τ / (64 * (k : ℝ) * (Q_B : ℝ)) ≤
      ((PMF.uniformOfFintype (RawCand ι k Q_B M_disc)).toOuterMeasure
        {t | IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}).toReal := by
  intro γ Q_B M_disc
  set F := toRealSign f
  have hk_pos : (0 : ℝ) < k := by positivity
  have hγ_sq : γ ^ 2 = τ / (8 * (k : ℝ)) := Real.sq_sqrt (by positivity)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
  set pB : ℝ := 1 / (Q_B : ℝ)
  have hQB_pos : (0 : ℝ) < Q_B := by positivity
  have hpB_pos : 0 < pB := by positivity
  have hpB_le_half : pB ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Q_B := by exact_mod_cast le_max_left 2 _
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hpB_le_γ : pB ≤ γ ^ 2 / 1600 := by
    have hceil : 1600 / γ ^ 2 ≤ Q_B :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
    rw [div_le_iff₀ (sq_pos_of_pos hγ_pos)] at hceil
    rw [le_div_iff₀ (by norm_num)]
    have hpQ : pB * (Q_B : ℝ) = 1 := one_div_mul_cancel hQB_pos.ne'
    nlinarith
  have hmax2k : max 1 (2 * k) = 2 * k := max_eq_right (by omega)
  have hmaxQB : max 1 Q_B = Q_B := max_eq_right (le_trans (by norm_num) (le_max_left 2 _))
  let h1Fn (az : (ι → Fin (max 1 (2 * k))) × (ι → Bool)) : (ι → Bool) → ℝ :=
    restrictCompl (maskFinset fun j ↦ decide ((az.1 j : ℕ) < 1)) az.2 F
  have hstage1_exp : 2 * γ ^ 2 ≤ 𝔼 az : (ι → Fin (max 1 (2 * k))) × (ι → Bool),
      fourierCoeff (h1Fn az) {i} ^ 2 := by
    have hprod_exp : (𝔼 az : (ι → Fin (max 1 (2 * k))) × (ι → Bool),
        fourierCoeff (h1Fn az) {i} ^ 2) =
        𝔼 mA : ι → Fin (max 1 (2 * k)), 𝔼 z : ι → Bool, fourierCoeff (h1Fn (mA, z)) {i} ^ 2 := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
        Fintype.sum_prod_type, sum_div]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [hprod_exp]
    have hbern := expect_fin_lt_eq_bernoulliAverage (ι := ι) (q := max 1 (2 * k)) (a := 1)
      (by positivity) (by omega)
      (fun b ↦ 𝔼 z : ι → Bool, fourierCoeff (restrictCompl (maskFinset b) z F) {i} ^ 2)
    simp only [Nat.cast_one] at hbern
    rw [hbern, hmax2k, Nat.cast_mul, Nat.cast_ofNat,
      bernoulliAverage_expect_fourierCoeff_restrictCompl_sq]
    simp only [singleton_subset_iff, card_singleton, pow_one]
    rw [hγ_sq, show 2 * (τ / (8 * (k : ℝ))) = (1 / (4 * (k : ℝ))) * τ by ring]
    calc (1 / (4 * (k : ℝ))) * τ
        ≤ (1 / (4 * (k : ℝ))) * lowDegInf k i F :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ ∑ S with i ∈ S, fourierCoeff F S ^ 2 *
            (1 / (2 * (k : ℝ)) * (1 - 1 / (2 * (k : ℝ))) ^ (#S - 1)) := by
          refine mul_lowDegreeInfluence_le_sum (c := 1 / (4 * (k : ℝ))) (k := k)
            (w := fun s ↦ 1 / (2 * (k : ℝ)) * (1 - 1 / (2 * (k : ℝ))) ^ (s - 1))
            (fun s _ ↦ ?_) (fun s _ hsk ↦ ?_) i F
          · refine mul_nonneg (by positivity) (pow_nonneg ?_ _)
            have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num)
                (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hk])
            linarith
          · have hpow : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) ^ (s - 1) := by
              have ha : (-2 : ℝ) ≤ -(1 / (2 * (k : ℝ))) := by
                have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
                  one_div_le_one_div_of_le (by norm_num)
                    (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hk])
                linarith
              have hb := one_add_mul_le_pow ha (s - 1)
              rw [← sub_eq_add_neg, mul_neg] at hb
              have hle_half : ((s - 1 : ℕ) : ℝ) * (1 / (2 * (k : ℝ))) ≤ 1 / 2 := by
                have hle_k : ((s - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s 1).trans hsk
                calc ((s - 1 : ℕ) : ℝ) * (1 / (2 * (k : ℝ)))
                    ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) :=
                      mul_le_mul_of_nonneg_right hle_k (by positivity)
                  _ = 1 / 2 := by field_simp
              linarith
            calc 1 / (4 * (k : ℝ))
                = 1 / (2 * (k : ℝ)) * (1 / 2) := by ring
              _ ≤ 1 / (2 * (k : ℝ)) * (1 - 1 / (2 * (k : ℝ))) ^ (s - 1) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
  have hstage1_prob : γ ^ 2 ≤
      ((PMF.uniformOfFintype ((ι → Fin (max 1 (2 * k))) × (ι → Bool))).toOuterMeasure
        {az | γ ^ 2 ≤ fourierCoeff (h1Fn az) {i} ^ 2}).toReal :=
    uniformOfFintype_prob_ge_of_expect_ge
      (fun az ↦ (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ ({i} : Finset ι))).trans_eq
        (fact_parseval_bool
          (fun x ↦ f ((maskFinset fun j ↦ decide ((az.1 j : ℕ) < 1)).piecewise x az.2))))
      hstage1_exp
  let goodB (az : (ι → Fin (max 1 (2 * k))) × (ι → Bool)) : Set (ι → Fin (max 1 Q_B)) :=
    {mB | i ∈ maskFinset (fun j ↦ decide ((mB j : ℕ) < 1)) ∧
      (∑ S with S.Nonempty ∧ S ≠ {i} ∧ S ⊆ maskFinset (fun j ↦ decide ((mB j : ℕ) < 1)),
        fourierCoeff (h1Fn az) S ^ 2) ≤ 2 * pB}
  have hstage2_prob (az : (ι → Fin (max 1 (2 * k))) × (ι → Bool)) :
      pB / 2 ≤ ((PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).toOuterMeasure (goodB az)).toReal := by
    let Bfn (mB : ι → Fin (max 1 Q_B)) := maskFinset fun j ↦ decide ((mB j : ℕ) < 1)
    let noiseFn (mB : ι → Fin (max 1 Q_B)) : ℝ :=
      (if i ∈ Bfn mB then 1 else 0) *
        ∑ S with S.Nonempty ∧ S ≠ {i} ∧ S ⊆ Bfn mB, fourierCoeff (h1Fn az) S ^ 2
    have hnoise_exp : (𝔼 mB : ι → Fin (max 1 Q_B), noiseFn mB) ≤ pB ^ 2 := by
      have hrew : noiseFn = fun mB ↦
          ∑ S with S.Nonempty ∧ S ≠ {i},
            fourierCoeff (h1Fn az) S ^ 2 *
              (if insert i S ⊆ Bfn mB then 1 else 0) := by
        ext mB
        dsimp [noiseFn]
        rw [mul_sum, sum_filter, sum_filter]
        refine sum_congr rfl fun S _ ↦ ?_
        by_cases hSne : S.Nonempty ∧ S ≠ {i}
        · by_cases hiB : i ∈ Bfn mB <;> by_cases hSB : S ⊆ Bfn mB
          · have hins : insert i S ⊆ Bfn mB := insert_subset hiB hSB
            simp [hSne.1, hSne.2, hiB, hSB, hins]
          · have hins : ¬insert i S ⊆ Bfn mB := fun h ↦ hSB ((subset_insert i S).trans h)
            simp [hSne.1, hSne.2, hSB, hins]
          · have hins : ¬insert i S ⊆ Bfn mB := fun h ↦ hiB (h (mem_insert_self i S))
            simp [hSne.1, hSne.2, hiB, hSB, hins]
          · have hins : ¬insert i S ⊆ Bfn mB := fun h ↦ hiB (h (mem_insert_self i S))
            simp [hSne.1, hSne.2, hSB, hins]
        · have hnot : ¬(S.Nonempty ∧ S ≠ {i} ∧ S ⊆ Bfn mB) := fun h ↦ hSne ⟨h.1, h.2.1⟩
          rw [ite_eq_right hnot, ite_eq_right hSne]
      rw [hrew]
      have hbern := expect_fin_lt_eq_bernoulliAverage (ι := ι) (q := max 1 Q_B) (a := 1)
        (by positivity) (by have : 2 ≤ Q_B := le_max_left 2 _; omega)
        (fun b ↦ ∑ S with S.Nonempty ∧ S ≠ {i},
          fourierCoeff (h1Fn az) S ^ 2 * (if insert i S ⊆ maskFinset b then 1 else 0))
      simp only [Nat.cast_one] at hbern
      change (𝔼 mB : ι → Fin (max 1 Q_B), _) ≤ pB ^ 2
      rw [hbern, hmaxQB, show (1 : ℝ) / Q_B = pB from rfl, bernoulliAverage_sum]
      calc ∑ S with S.Nonempty ∧ S ≠ {i},
            bernoulliAverage pB (fun b ↦ fourierCoeff (h1Fn az) S ^ 2 *
              (if insert i S ⊆ maskFinset b then 1 else 0))
          ≤ ∑ S with S.Nonempty ∧ S ≠ {i}, fourierCoeff (h1Fn az) S ^ 2 * pB ^ 2 := by
            refine sum_le_sum fun S hS ↦ ?_
            obtain ⟨_, hSne, hS_ne_i⟩ := mem_filter.mp hS
            rw [bernoulliAverage_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            let gFac (j : ι) (bit : Bool) : ℝ :=
              if j ∈ insert i S then (if bit then 1 else 0) else 1
            have hprod : (fun b : ι → Bool ↦ if insert i S ⊆ maskFinset b then (1 : ℝ) else 0) =
                fun b ↦ ∏ j : ι, gFac j (b j) := by
              ext b
              by_cases hsub : insert i S ⊆ maskFinset b
              · rw [ite_eq_left hsub]; symm; refine prod_eq_one fun j _ ↦ ?_
                dsimp [gFac]
                by_cases hj : j ∈ insert i S
                · simp [hj, (mem_filter.mp (hsub hj)).2]
                · simp [hj]
              · rw [ite_eq_right hsub]; symm
                obtain ⟨j, hjS, hjnot⟩ := not_subset.mp hsub
                have hbj : b j = false := by
                  by_contra htrue
                  exact hjnot (mem_filter.mpr ⟨mem_univ j, Bool.eq_true_of_not_eq_false htrue⟩)
                exact prod_eq_zero (mem_univ j) (by dsimp [gFac]; rw [ite_eq_left hjS, hbj]; simp)
            rw [hprod, bernoulliAverage_prod pB gFac]
            have hterm (j : ι) :
                ((1 - pB) * gFac j false + pB * gFac j true) =
                  if j ∈ insert i S then pB else 1 := by
              dsimp [gFac]
              by_cases hj : j ∈ insert i S <;> simp [hj]
            simp_rw [hterm]
            rw [← prod_filter_mul_prod_filter_not univ (· ∈ insert i S)]
            have hf1 : univ.filter (· ∈ insert i S) = insert i S := by ext j; simp
            have hp2 : (∏ x ∈ univ.filter (· ∉ insert i S),
                if x ∈ insert i S then pB else 1) = 1 :=
              prod_eq_one fun x hx ↦ by simp [(mem_filter.mp hx).2]
            rw [hf1, hp2, mul_one, prod_congr rfl (g := fun _ ↦ pB) fun x hx ↦ by simp [hx],
              prod_const]
            have hcard2 : 2 ≤ #(insert i S) := by
              obtain ⟨j, hjS, hj_ne⟩ : ∃ j ∈ S, j ≠ i := by
                by_contra hall_i
                push Not at hall_i
                obtain ⟨x₀, hx₀⟩ := hSne
                apply hS_ne_i
                ext y
                exact ⟨fun hy ↦ mem_singleton.mpr (hall_i y hy),
                  fun hy ↦ (mem_singleton.mp hy).symm ▸ hall_i x₀ hx₀ ▸ hx₀⟩
              calc 2 = #({i, j} : Finset ι) := (card_pair hj_ne.symm).symm
                _ ≤ #(insert i S) := card_le_card (by
                    intro y hy
                    rcases mem_insert.mp hy with hy1 | hy2
                    · exact hy1 ▸ mem_insert_self i S
                    · exact mem_insert_of_mem ((mem_singleton.mp hy2) ▸ hjS))
            exact pow_le_pow_of_le_one hpB_pos.le (by linarith) hcard2
        _ ≤ (∑ S, fourierCoeff (h1Fn az) S ^ 2) * pB ^ 2 := by
            rw [sum_mul]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
        _ = pB ^ 2 := by
            have hparseval1 : ∑ S, fourierCoeff (h1Fn az) S ^ 2 = 1 :=
              fact_parseval_bool
                (fun x ↦ f ((maskFinset fun j ↦ decide ((az.1 j : ℕ) < 1)).piecewise x az.2))
            rw [hparseval1, one_mul]
    have hi_prob : ((PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).toOuterMeasure
        {mB | i ∈ Bfn mB}).toReal = pB := by
      classical
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
        Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
      have hbern := expect_fin_lt_eq_bernoulliAverage (ι := ι) (q := max 1 Q_B) (a := 1)
        (by positivity) (by have : 2 ≤ Q_B := le_max_left 2 _; omega)
        (fun b ↦ if b i then (1 : ℝ) else 0)
      simp only [Nat.cast_one] at hbern
      have heq_fn :
          (fun mB : ι → Fin (max 1 Q_B) ↦ if mB ∈ {mB | i ∈ Bfn mB} then (1 : ℝ) else 0) =
          fun mB ↦ if decide ((mB i : ℕ) < 1) then 1 else 0 := by
        ext mB; simp [Bfn]
      rw [heq_fn, hbern, hmaxQB, bernoulliAverage_coordinate]
    have hbad_le : ((PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).toOuterMeasure
        {mB | 2 * pB ≤ noiseFn mB}).toReal ≤ pB / 2 := by
      have hm := uniformOfFintype_prob_le_markov (Φ := noiseFn) (a := 2 * pB)
        (fun _ ↦ mul_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _))
        (by positivity)
      calc ((PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).toOuterMeasure
          {mB | 2 * pB ≤ noiseFn mB}).toReal
          ≤ pB ^ 2 / (2 * pB) := hm.trans (div_le_div_of_nonneg_right hnoise_exp (by positivity))
        _ = pB / 2 := by field_simp
    have hcover : {mB : ι → Fin (max 1 Q_B) | i ∈ Bfn mB} ⊆
        goodB az ∪ {mB | 2 * pB ≤ noiseFn mB} := by
      intro mB hmB
      by_cases hle : (∑ S with S.Nonempty ∧ S ≠ {i} ∧ S ⊆ Bfn mB,
          fourierCoeff (h1Fn az) S ^ 2) ≤ 2 * pB
      · exact Or.inl ⟨hmB, hle⟩
      · right
        change 2 * pB ≤ (if i ∈ Bfn mB then 1 else 0) *
          ∑ S with S.Nonempty ∧ S ≠ {i} ∧ S ⊆ Bfn mB, fourierCoeff (h1Fn az) S ^ 2
        have hi_mem : i ∈ Bfn mB := hmB
        rw [ite_eq_left hi_mem, one_mul]
        linarith
    set μB := (PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).toOuterMeasure
    have hmono := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
      ((MeasureTheory.measure_mono (μ := μB) hcover).trans
        (MeasureTheory.measure_union_le (μ := μB) _ _))
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), hi_prob] at hmono
    linarith
  have hstage3_prob (az : (ι → Fin (max 1 (2 * k))) × (ι → Bool))
      (h_az : γ ^ 2 ≤ fourierCoeff (h1Fn az) {i} ^ 2)
      (mB : ι → Fin (max 1 Q_B)) (h_mB : mB ∈ goodB az) :
      (1 / 2 : ℝ) ≤
        ((PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).toOuterMeasure
          {wu | IsCloseToSignedDictator (1 / 50) i
            (evalRawDesc f (mkRawDesc (az, mB, wu)))}).toReal := by
    set B := maskFinset fun j ↦ decide ((mB j : ℕ) < 1)
    set h₁ := h1Fn az
    let dTarget : (ι → Bool) → Bool :=
      if 0 ≤ fourierCoeff h₁ {i} then dictator i else antiDictator i
    have hd_sign : IsSignedDictator i dTarget := by
      dsimp [dTarget]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    let gIdeal (x : ι → Bool) : ℝ := projAvg B h₁ x - 𝔼 u, h₁ u
    let rem (x : ι → Bool) : ℝ :=
      ∑ S with S.Nonempty ∧ S ≠ {i} ∧ S ⊆ B, fourierCoeff h₁ S * chi ℝ S x
    have hgIdeal_eq (x : ι → Bool) :
        gIdeal x = fourierCoeff h₁ {i} * signVal (x i) + rem x := by
      dsimp [gIdeal, rem]
      rw [projAvg_eq_sum_fourierCoeff, ← fourierCoeff_empty]
      have hsplit1 : (univ.filter fun S : Finset ι ↦ S ⊆ B) =
          insert ∅ (univ.filter fun S : Finset ι ↦ S.Nonempty ∧ S ⊆ B) := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_insert, nonempty_iff_ne_empty]
        by_cases hS0 : S = ∅ <;> simp [hS0]
      rw [hsplit1, sum_insert (by simp)]
      have hsplit2 : (univ.filter fun S : Finset ι ↦ S.Nonempty ∧ S ⊆ B) =
          insert {i} (univ.filter fun S : Finset ι ↦ S.Nonempty ∧ S ≠ {i} ∧ S ⊆ B) := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨hne, hSB⟩
          by_cases hSi : S = {i}
          · exact Or.inl hSi
          · exact Or.inr ⟨hne, hSi, hSB⟩
        · rintro (rfl | ⟨hne, _, hSB⟩)
          · exact ⟨singleton_nonempty i, singleton_subset_iff.mpr h_mB.1⟩
          · exact ⟨hne, hSB⟩
      rw [hsplit2, sum_insert (by simp), chi_singleton, chi_empty, mul_one]
      ring
    have hrem_sq_exp : (𝔼 x, rem x ^ 2) ≤ γ ^ 2 / 800 := by
      have horth : (𝔼 x, rem x ^ 2) =
          ∑ S with S.Nonempty ∧ S ≠ {i} ∧ S ⊆ B, fourierCoeff h₁ S ^ 2 := by
        rw [expect_sq_eq_sum_fourierCoeff_sq]
        have hfc (T : Finset ι) : fourierCoeff rem T =
            if T.Nonempty ∧ T ≠ {i} ∧ T ⊆ B then fourierCoeff h₁ T else 0 := by
          dsimp [rem, fourierCoeff]
          simp_rw [sum_mul, expect_sum_comm, mul_assoc, ← mul_expect, expect_chi_mul_chi,
            mul_ite, mul_one, mul_zero]
          by_cases hT : T.Nonempty ∧ T ≠ {i} ∧ T ⊆ B
          · rw [ite_eq_left hT, sum_eq_single T]
            · simp
            · intro S _ hST; simp [hST]
            · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ T, hT⟩) hnot
          · rw [ite_eq_right hT]
            refine sum_eq_zero fun S hS ↦ ?_
            by_cases hST : S = T
            · subst hST; exact absurd (mem_filter.mp hS).2 hT
            · simp [hST]
        simp_rw [hfc, ite_pow, zero_pow two_ne_zero, ← sum_filter]
      rw [horth]
      linarith [h_mB.2, hpB_le_γ]
    have hrem_bad_prob : ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
        {x | (γ / 2) ^ 2 ≤ rem x ^ 2}).toReal ≤ 1 / 200 := by
      have hm := uniformOfFintype_prob_le_markov (Φ := fun x ↦ rem x ^ 2)
        (a := (γ / 2) ^ 2) (fun _ ↦ sq_nonneg _) (by positivity)
      calc ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {x | (γ / 2) ^ 2 ≤ rem x ^ 2}).toReal
          ≤ (γ ^ 2 / 800) / (γ / 2) ^ 2 :=
            hm.trans (div_le_div_of_nonneg_right hrem_sq_exp (by positivity))
        _ = 1 / 200 := by
            have hne : γ ^ 2 ≠ 0 := (sq_pos_of_pos hγ_pos).ne'
            field_simp; norm_num
    let gEmp (wu : Fin M_disc → (ι → Bool) × (ι → Bool)) (x : ι → Bool) : ℝ :=
      (∑ m : Fin M_disc, (h₁ (B.piecewise x (wu m).1) - h₁ (wu m).2)) / (M_disc : ℝ)
    have hemp_bad_prob (x : ι → Bool) :
        ((PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).toOuterMeasure
          {wu | γ / 2 ≤ |gEmp wu x - gIdeal x|}).toReal ≤ 1 / 200 := by
      have hm_ge : fourierSampleCount (γ / 4) (1 / 400) ≤ M_disc := le_max_right 1 _
      let s₁ (p : (ι → Bool) × (ι → Bool)) : ℝ := h₁ (B.piecewise x p.1)
      let s₂ (p : (ι → Bool) × (ι → Bool)) : ℝ := h₁ p.2
      have hs1_exp : (𝔼 p : (ι → Bool) × (ι → Bool), s₁ p) = projAvg B h₁ x := by
        have hfst : (𝔼 p : (ι → Bool) × (ι → Bool), s₁ p) = 𝔼 w : ι →
          Bool, h₁ (B.piecewise x w) := by
          simp only [s₁, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
            Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
          have hcard_ne : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
          field_simp
          rw [← mul_sum]
        rw [hfst, expect_piecewise_eq_sum, ← projAvg_eq_sum_fourierCoeff]
      have hs2_exp : (𝔼 p : (ι → Bool) × (ι → Bool), s₂ p) = 𝔼 u, h₁ u := by
        simp only [s₂, Fintype.expect_eq_sum_div_card, Fintype.card_prod,
          Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
        have hcard_ne : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
        field_simp
      have hcov : {wu : Fin M_disc → (ι → Bool) × (ι → Bool) | γ / 2 ≤ |gEmp wu x - gIdeal x|} ⊆
          {wu | γ / 4 ≤ |(∑ m, s₁ (wu m)) / (M_disc : ℝ) - 𝔼 p, s₁ p|} ∪
          {wu | γ / 4 ≤ |(∑ m, s₂ (wu m)) / (M_disc : ℝ) - 𝔼 p, s₂ p|} := by
        intro wu hwu
        simp only [Set.mem_ofPred_eq] at hwu ⊢
        rw [hs1_exp, hs2_exp]
        have hsplit_emp : gEmp wu x - gIdeal x =
            ((∑ m, s₁ (wu m)) / (M_disc : ℝ) - projAvg B h₁ x) -
              ((∑ m, s₂ (wu m)) / (M_disc : ℝ) - 𝔼 u, h₁ u) := by
          dsimp [gEmp, gIdeal, s₁, s₂]
          rw [sum_sub_distrib, sub_div]
          ring
        rw [hsplit_emp] at hwu
        have habs := hwu.trans (abs_sub _ _)
        by_contra hneither
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hneither
        linarith
      have hb1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := M_disc) s₁
          (fun _ ↦ (abs_toRealSign f _).le) (γ := γ / 4) (by positivity))
      have hb2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := M_disc) s₂
          (fun _ ↦ (abs_toRealSign f _).le) (γ := γ / 4) (by positivity))
      rw [ENNReal.toReal_ofReal (by positivity)] at hb1 hb2
      have hdecay := two_mul_exp_neg_le_of_fourierSampleCount (by positivity : 0 < γ / 4)
        (by norm_num : (0 : ℝ) < 1 / 400) hm_ge
      set μC := (PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).toOuterMeasure
      have hu := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
        ((MeasureTheory.measure_mono (μ := μC) hcov).trans
          (MeasureTheory.measure_union_le (μ := μC) _ _))
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hu
      linarith
    have hpt_agree (wu : Fin M_disc → (ι → Bool) × (ι → Bool)) (x : ι → Bool)
        (hrem_lt : ¬(γ / 2) ^ 2 ≤ rem x ^ 2)
        (hemp_lt : ¬γ / 2 ≤ |gEmp wu x - gIdeal x|) :
        signRound (gEmp wu) x = dTarget x := by
      have habs_rem : |rem x| < γ / 2 := by
        rw [not_le] at hrem_lt
        have hsq : |rem x| ^ 2 < (γ / 2) ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (rem x)]
      have habs_emp : |gEmp wu x - gIdeal x| < γ / 2 := not_le.mp hemp_lt
      obtain ⟨hrem1, hrem2⟩ := abs_lt.mp habs_rem
      obtain ⟨hemp1, hemp2⟩ := abs_lt.mp habs_emp
      have hfc_abs : γ ≤ |fourierCoeff h₁ {i}| := by
        have hsq : γ ^ 2 ≤ |fourierCoeff h₁ {i}| ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (fourierCoeff h₁ {i})]
      rw [signRound_apply]
      dsimp [dTarget]
      split_ifs with hfc_nn
      · have hfc_ge : γ ≤ fourierCoeff h₁ {i} := by rwa [abs_of_nonneg hfc_nn] at hfc_abs
        change decide (gEmp wu x < 0) = x i
        cases hxi : x i
        · have hgI : γ / 2 < gIdeal x := by
            rw [hgIdeal_eq, hxi]; norm_num [signVal]; linarith
          have hpos : ¬gEmp wu x < 0 := by linarith
          simp [hpos]
        · have hgI : gIdeal x < -(γ / 2) := by
            rw [hgIdeal_eq, hxi]; norm_num [signVal]; linarith
          have hneg : gEmp wu x < 0 := by linarith
          simp [hneg]
      · have hfc_le : fourierCoeff h₁ {i} ≤ -γ := by
          rw [abs_of_neg (not_le.mp hfc_nn)] at hfc_abs; linarith
        change decide (gEmp wu x < 0) = !x i
        cases hxi : x i
        · have hgI : gIdeal x < -(γ / 2) := by
            rw [hgIdeal_eq, hxi]; norm_num [signVal]; linarith
          have hneg : gEmp wu x < 0 := by linarith
          simp [hneg]
        · have hgI : γ / 2 < gIdeal x := by
            rw [hgIdeal_eq, hxi]; norm_num [signVal]; linarith
          have hpos : ¬gEmp wu x < 0 := by linarith
          simp [hpos]
    let distFn (wu : Fin M_disc → (ι → Bool) × (ι → Bool)) : ℝ :=
      relDist (signRound (gEmp wu)) dTarget
    have hexp_dist : (𝔼 wu, distFn wu) ≤ 1 / 100 := by
      have hdist_eq (wu : Fin M_disc → (ι → Bool) × (ι → Bool)) :
          distFn wu = 𝔼 x : ι → Bool, if signRound (gEmp wu) x ≠ dTarget x then 1 else 0 := by
        dsimp [distFn]
        rw [← toOuterMeasure_uniform_ne_eq_relDist,
          Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
          Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
        rfl
      simp_rw [hdist_eq]
      rw [expect_comm]
      calc 𝔼 x : ι → Bool, 𝔼 wu, (if signRound (gEmp wu) x ≠ dTarget x then (1 : ℝ) else 0)
          ≤ 𝔼 x : ι → Bool,
              ((if (γ / 2) ^ 2 ≤ rem x ^ 2 then (1 : ℝ) else 0) + 1 / 200) := by
            refine expect_le_expect fun x _ ↦ ?_
            by_cases hrem : (γ / 2) ^ 2 ≤ rem x ^ 2
            · simp only [hrem, ↓reduceIte]
              have hle1 : (𝔼 wu : Fin M_disc → (ι → Bool) × (ι → Bool),
                  if signRound (gEmp wu) x ≠ dTarget x then (1 : ℝ) else 0) ≤ 1 :=
                (expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦
                  by split_ifs <;> norm_num).trans (expect_const univ_nonempty 1).le
              linarith
            · simp only [hrem, ↓reduceIte, zero_add]
              calc (𝔼 wu, if signRound (gEmp wu) x ≠ dTarget x then (1 : ℝ) else 0)
                  ≤ 𝔼 wu, if γ / 2 ≤ |gEmp wu x - gIdeal x| then (1 : ℝ) else 0 := by
                    refine expect_le_expect fun wu _ ↦ ?_
                    by_cases hemp : γ / 2 ≤ |gEmp wu x - gIdeal x|
                    · simp only [hemp, ↓reduceIte]; split_ifs <;> norm_num
                    · rw [ite_eq_right hemp, hpt_agree wu x hrem hemp,
                        ite_eq_right (not_not.mpr rfl)]
                _ = ((PMF.uniformOfFintype _).toOuterMeasure
                      {wu | γ / 2 ≤ |gEmp wu x - gIdeal x|}).toReal := by
                    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
                      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
                    rfl
                _ ≤ 1 / 200 := hemp_bad_prob x
        _ = (𝔼 x : ι → Bool, if (γ / 2) ^ 2 ≤ rem x ^ 2 then (1 : ℝ) else 0) + 1 / 200 := by
            rw [expect_add_distrib, expect_const univ_nonempty]
        _ ≤ 1 / 100 := by
            have hrem_eq : (𝔼 x : ι → Bool, if (γ / 2) ^ 2 ≤ rem x ^ 2 then (1 : ℝ) else 0) =
                ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
                  {x | (γ / 2) ^ 2 ≤ rem x ^ 2}).toReal := by
              rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
                Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
              rfl
            linarith [hrem_bad_prob]
    have hbad_wu : ((PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).toOuterMeasure
        {wu | 1 / 50 ≤ distFn wu}).toReal ≤ 1 / 2 := by
      have hm := uniformOfFintype_prob_le_markov (Φ := distFn) (a := 1 / 50)
        (fun _ ↦ relDist_nonneg _ _) (by norm_num)
      linarith
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool)))
      {wu | 1 / 50 ≤ distFn wu}
    have hmono :
        ((PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).toOuterMeasure
          {wu | 1 / 50 ≤ distFn wu}ᶜ).toReal ≤
        ((PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).toOuterMeasure
          {wu | IsCloseToSignedDictator (1 / 50) i
            (evalRawDesc f (mkRawDesc (az, mB, wu)))}).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun wu hwu ↦ ?_)
      have hle : distFn wu ≤ 1 / 50 := le_of_not_ge hwu
      have heq_fn : evalRawDesc f (mkRawDesc (az, mB, wu)) = signRound (gEmp wu) := rfl
      simp only [Set.mem_ofPred_eq, heq_fn]
      rcases hd_sign with heq | heq
      · exact Or.inl (heq ▸ hle)
      · exact Or.inr (heq ▸ hle)
    linarith
  have hunif_decomp : PMF.uniformOfFintype (RawCand ι k Q_B M_disc) =
      (PMF.uniformOfFintype ((ι → Fin (max 1 (2 * k))) × (ι → Bool))).bind fun az ↦
        (PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).bind fun mB ↦
          (PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).map fun wu ↦
            (az, mB, wu) := by
    set A := (ι → Fin (max 1 (2 * k))) × (ι → Bool)
    set B := ι → Fin (max 1 Q_B)
    set C := Fin M_disc → (ι → Bool) × (ι → Bool)
    change PMF.uniformOfFintype (A × B × C) =
      (PMF.uniformOfFintype A).bind fun az ↦
        (PMF.uniformOfFintype B).bind fun mB ↦
          (PMF.uniformOfFintype C).map fun wu ↦ (az, mB, wu)
    ext ⟨az, mB, wu⟩
    simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, Fintype.card_prod,
      Nat.cast_mul]
    rw [tsum_eq_single az]
    · rw [tsum_eq_single mB]
      · rw [tsum_eq_single wu]
        · simp only [↓reduceIte]
          have hA0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hB0 : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hC0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [ENNReal.mul_inv (Or.inl hA0) (Or.inr (mul_ne_zero hB0 hC0)),
            ENNReal.mul_inv (Or.inl hB0) (Or.inr hC0)]
        · intro wu' hne; simp [hne.symm]
      · intro mB' hne
        simp only [mul_eq_zero, tsum_eq_zero_iff, ite_eq_right_iff]
        right; intro wu' heq; exact absurd (Prod.mk.inj (Prod.mk.inj heq).2).1.symm hne
    · intro az' hne
      simp only [mul_eq_zero, tsum_eq_zero_iff, ite_eq_right_iff]
      right; intro mB'; right; intro wu' heq; exact absurd (Prod.mk.inj heq).1.symm hne
  rw [hunif_decomp]
  set E := {t : RawCand ι k Q_B M_disc |
    IsCloseToSignedDictator (1 / 50) i (evalRawDesc f (mkRawDesc t))}
  have hbind2 (az : (ι → Fin (max 1 (2 * k))) × (ι → Bool))
      (h_az : γ ^ 2 ≤ fourierCoeff (h1Fn az) {i} ^ 2) :
      ENNReal.ofReal (pB / 4) ≤
        (((PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).bind fun mB ↦
          (PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).map fun wu ↦
            (az, mB, wu)).toOuterMeasure E) := by
    rw [show pB / 4 = (pB / 2) * (1 / 2) by ring, ENNReal.ofReal_mul (by positivity)]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ (goodB az) E
      ((ENNReal.ofReal_le_iff_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
        (hstage2_prob az))
      fun mB _ hmB ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact (ENNReal.ofReal_le_iff_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
      (hstage3_prob az h_az mB hmB)
  have hbind1 : ENNReal.ofReal (γ ^ 2 * (pB / 4)) ≤
      (((PMF.uniformOfFintype ((ι → Fin (max 1 (2 * k))) × (ι → Bool))).bind fun az ↦
        (PMF.uniformOfFintype (ι → Fin (max 1 Q_B))).bind fun mB ↦
          (PMF.uniformOfFintype (Fin M_disc → (ι → Bool) × (ι → Bool))).map fun wu ↦
            (az, mB, wu)).toOuterMeasure E) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _
      {az | γ ^ 2 ≤ fourierCoeff (h1Fn az) {i} ^ 2} E
      ((ENNReal.ofReal_le_iff_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
        hstage1_prob)
      fun az _ haz ↦ hbind2 az haz
  have htoReal := (ENNReal.ofReal_le_iff_le_toReal
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mp hbind1
  have heq_lhs : γ ^ 2 * (pB / 4) = τ / (32 * (k : ℝ) * (Q_B : ℝ)) := by
    rw [hγ_sq]; simp only [pB]; field_simp; ring
  have hhalf_le : τ / (64 * (k : ℝ) * (Q_B : ℝ)) ≤ γ ^ 2 * (pB / 4) := by
    rw [heq_lhs]
    have hpos_num : 0 ≤ τ / ((k : ℝ) * (Q_B : ℝ)) := by positivity
    linarith [
      show τ / (64 * (k : ℝ) * (Q_B : ℝ)) = (1 / 64) * (τ / ((k : ℝ) * (Q_B : ℝ))) by ring,
      show τ / (32 * (k : ℝ) * (Q_B : ℝ)) = (1 / 32) * (τ / ((k : ℝ) * (Q_B : ℝ))) by ring]
  exact hhalf_le.trans htoReal

/-! ### Empirical Dictator Testing and Pairwise Deduplication -/

/-- Empirical dictator test on a raw candidate `θ` using `mTest` trials: checks
`|μ̂₀| ≤ 0.06 ∧ 0.44 ≤ μ̂_stab ∧ 0.82 ≤ μ̂₄`. -/
noncomputable def testRawCandidate {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : OracleDesc ι) (mTest : ℕ) : QueryAlg ι Bool :=
  empiricalMeanAlg
    (sampleUniform (ι → Bool) >>= fun x ↦ runRawDesc θ x)
    signVal mTest >>= fun m0 ↦
  empiricalMeanAlg
    (sampleUniform ((ι → Bool) × (ι → Bool) × (ι → Bool)) >>= fun bxc ↦ do
      let v1 ← runRawDesc θ bxc.2.1
      let v2 ← runRawDesc θ ((maskFinset bxc.1).piecewise bxc.2.1 bxc.2.2)
      return (v1, v2))
    (fun p : Bool × Bool ↦ signVal p.1 * signVal p.2) mTest >>= fun mStab ↦
  (fun m4 ↦ decide (|m0| ≤ 6 / 100 ∧ 44 / 100 ≤ mStab ∧ 82 / 100 ≤ m4)) <$>
    empiricalMeanAlg
      (sampleUniform ((ι → Bool) × (ι → Bool) × (ι → Bool)) >>= fun xyz ↦ do
        let v1 ← runRawDesc θ xyz.1
        let v2 ← runRawDesc θ xyz.2.1
        let v3 ← runRawDesc θ xyz.2.2
        let v4 ← runRawDesc θ (xyz.1 + xyz.2.1 + xyz.2.2)
        return ((v1, v2), (v3, v4)))
      (fun p : (Bool × Bool) × (Bool × Bool) ↦
        signVal p.1.1 * signVal p.1.2 * signVal p.2.1 * signVal p.2.2) mTest

/-- Completeness, soundness, and worst-case query bound of `testRawCandidate`. -/
theorem testRawCandidate_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ : OracleDesc ι)
    {δ_t : ℝ} {mTest : ℕ} (hδ : 0 < δ_t)
    (hm : fourierSampleCount (1 / 100) (δ_t / 3) ≤ mTest) :
    let g := evalRawDesc f θ
    ProbOracleComp.IsQueryBounded (testRawCandidate θ mTest) (14 * mTest * θ.numPairs) ∧
      ((∃ i, IsCloseToSignedDictator (1 / 50) i g) →
        (evalQueryAlg (testRawCandidate θ mTest) f false).toReal ≤ δ_t) ∧
      ((¬∃ j, IsCloseToSignedDictator (1 / 20) j g) →
        (evalQueryAlg (testRawCandidate θ mTest) f true).toReal ≤ δ_t) := by
  intro g
  set H := OracleComp.sumHandler ProbComp.unifOracle (fnOracle f)
  have hraw (x : ι → Bool) : OracleComp.evalWith H (runRawDesc θ x) = PMF.pure (g x) :=
    (runRawDesc_spec f θ x).2
  let T0 : QueryAlg ι Bool := sampleUniform (ι → Bool) >>= fun x ↦ runRawDesc θ x
  have hT0_q : ProbOracleComp.IsQueryBounded T0 (2 * θ.numPairs) := by
    simpa [T0] using (isQueryBounded_sampleUniform (ι → Bool)).bind
      fun x ↦ (runRawDesc_spec f θ x).1
  have hT0_mean : ∑ b : Bool, ((OracleComp.evalWith H T0) b).toReal * signVal b =
      fourierCoeff (toRealSign g) ∅ := by
    have hev : OracleComp.evalWith H T0 = (PMF.uniformOfFintype (ι → Bool)).map g := by
      simp only [T0, OracleComp.evalWith_bind, hraw, H, evalWith_sampleUniform]
      ext b; simp [PMF.bind_apply, PMF.map_apply]
    rw [hev, Cslib.Probability.PMF.sum_map_mul,
      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, fourierCoeff_empty]
    rfl
  have hm0_spec := empiricalMeanAlg_spec (ora := fnOracle f) hT0_q signVal
    (fun b ↦ (abs_signVal b).le) (by norm_num : (0 : ℝ) < 1 / 100) (by positivity : 0 < δ_t / 3) hm
  rw [hT0_mean] at hm0_spec
  let TStab : QueryAlg ι (Bool × Bool) :=
    sampleUniform ((ι → Bool) × (ι → Bool) × (ι → Bool)) >>= fun bxc ↦ do
      let v1 ← runRawDesc θ bxc.2.1
      let v2 ← runRawDesc θ ((maskFinset bxc.1).piecewise bxc.2.1 bxc.2.2)
      return (v1, v2)
  have hTStab_q : ProbOracleComp.IsQueryBounded TStab (4 * θ.numPairs) := by
    rw [show 4 * θ.numPairs = 0 + (2 * θ.numPairs + (2 * θ.numPairs + 0)) by ring]
    exact (isQueryBounded_sampleUniform _).bind fun bxc ↦
      (runRawDesc_spec f θ bxc.2.1).1.bind fun v1 ↦
        (runRawDesc_spec f θ ((maskFinset bxc.1).piecewise bxc.2.1 bxc.2.2)).1.bind fun v2 ↦
          .pure (v1, v2) 0
  have hTStab_mean : ∑ p : Bool × Bool,
      ((OracleComp.evalWith H TStab) p).toReal * (signVal p.1 * signVal p.2) =
      ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff (toRealSign g) S ^ 2 := by
    have hev : OracleComp.evalWith H TStab =
        (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool) × (ι → Bool))).map
          (fun bxc ↦ (g bxc.2.1, g ((maskFinset bxc.1).piecewise bxc.2.1 bxc.2.2))) := by
      simp only [TStab, OracleComp.evalWith_bind, OracleComp.evalWith_pure, hraw, PMF.pure_bind]
      rw [show H = OracleComp.sumHandler ProbComp.unifOracle (fnOracle f) from rfl,
        evalWith_sampleUniform]
      ext p; simp [PMF.bind_apply, PMF.map_apply]
    rw [hev, Cslib.Probability.PMF.sum_map_mul,
      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, ← expect_half_stab_eq_sum]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, sum_div]
    exact sum_congr rfl fun b _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun c _ ↦ by
      have h1 : toRealSign g x = signVal (g x) := rfl
      have h2 : toRealSign g ((maskFinset b).piecewise x c) =
          signVal (g ((maskFinset b).piecewise x c)) := rfl
      rw [h1, h2]
      ring
  have hmStab_spec := empiricalMeanAlg_spec (ora := fnOracle f) hTStab_q
    (fun p : Bool × Bool ↦ signVal p.1 * signVal p.2)
    (fun p ↦ by simp [abs_mul]) (by norm_num : (0 : ℝ) < 1 / 100) (by positivity : 0 < δ_t / 3) hm
  rw [hTStab_mean] at hmStab_spec
  let T4 : QueryAlg ι ((Bool × Bool) × (Bool × Bool)) :=
    sampleUniform ((ι → Bool) × (ι → Bool) × (ι → Bool)) >>= fun xyz ↦ do
      let v1 ← runRawDesc θ xyz.1
      let v2 ← runRawDesc θ xyz.2.1
      let v3 ← runRawDesc θ xyz.2.2
      let v4 ← runRawDesc θ (xyz.1 + xyz.2.1 + xyz.2.2)
      return ((v1, v2), (v3, v4))
  have hT4_q : ProbOracleComp.IsQueryBounded T4 (8 * θ.numPairs) := by
    rw [show 8 * θ.numPairs =
      0 + (2 * θ.numPairs + (2 * θ.numPairs + (2 * θ.numPairs + (2 * θ.numPairs + 0)))) by ring]
    exact (isQueryBounded_sampleUniform _).bind fun xyz ↦
      (runRawDesc_spec f θ xyz.1).1.bind fun v1 ↦
        (runRawDesc_spec f θ xyz.2.1).1.bind fun v2 ↦
          (runRawDesc_spec f θ xyz.2.2).1.bind fun v3 ↦
            (runRawDesc_spec f θ (xyz.1 + xyz.2.1 + xyz.2.2)).1.bind fun v4 ↦
              .pure ((v1, v2), (v3, v4)) 0
  have hT4_mean : ∑ p : (Bool × Bool) × (Bool × Bool),
      ((OracleComp.evalWith H T4) p).toReal *
        (signVal p.1.1 * signVal p.1.2 * signVal p.2.1 * signVal p.2.2) =
      ∑ S, fourierCoeff (toRealSign g) S ^ 4 := by
    have hev : OracleComp.evalWith H T4 =
        (PMF.uniformOfFintype ((ι → Bool) × (ι → Bool) × (ι → Bool))).map
          (fun xyz ↦ ((g xyz.1, g xyz.2.1), (g xyz.2.2, g (xyz.1 + xyz.2.1 + xyz.2.2)))) := by
      simp only [T4, OracleComp.evalWith_bind, OracleComp.evalWith_pure, hraw, PMF.pure_bind]
      rw [show H = OracleComp.sumHandler ProbComp.unifOracle (fnOracle f) from rfl,
        evalWith_sampleUniform]
      ext p; simp [PMF.bind_apply, PMF.map_apply]
    rw [hev, Cslib.Probability.PMF.sum_map_mul,
      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, ← expect_four_point_eq_sum_pow_four]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
      Fintype.sum_prod_type, sum_div]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
      have h1 : toRealSign g x = signVal (g x) := rfl
      have h2 : toRealSign g y = signVal (g y) := rfl
      have h3 : toRealSign g z = signVal (g z) := rfl
      have h4 : toRealSign g (x + y + z) = signVal (g (x + y + z)) := rfl
      rw [h1, h2, h3, h4]
      ring
  have hm4_spec := empiricalMeanAlg_spec (ora := fnOracle f) hT4_q
    (fun p : (Bool × Bool) × (Bool × Bool) ↦
      signVal p.1.1 * signVal p.1.2 * signVal p.2.1 * signVal p.2.2)
    (fun p ↦ by simp [abs_mul]) (by norm_num : (0 : ℝ) < 1 / 100) (by positivity : 0 < δ_t / 3) hm
  rw [hT4_mean] at hm4_spec
  have hq_tot : ProbOracleComp.IsQueryBounded (testRawCandidate θ mTest)
      (14 * mTest * θ.numPairs) := by
    rw [show 14 * mTest * θ.numPairs =
      mTest * (2 * θ.numPairs) + (mTest * (4 * θ.numPairs) + mTest * (8 * θ.numPairs)) by ring]
    exact hm0_spec.1.bind fun _ ↦
      hmStab_spec.1.bind fun _ ↦
        isQueryBounded_map _ hm4_spec.1
  let G0 : Set ℝ := {r | |r - fourierCoeff (toRealSign g) ∅| < 1 / 100}
  let GStab : Set ℝ :=
    {r | |r - ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff (toRealSign g) S ^ 2| < 1 / 100}
  let G4 : Set ℝ := {r | |r - ∑ S, fourierCoeff (toRealSign g) S ^ 4| < 1 / 100}
  have hG0_c : G0ᶜ = {r | 1 / 100 ≤ |r - fourierCoeff (toRealSign g) ∅|} := by
    ext r; simp [G0]
  have hGStab_c : GStabᶜ =
      {r | 1 / 100 ≤ |r - ∑ S, (1 / 2 : ℝ) ^ #S * fourierCoeff (toRealSign g) S ^ 2|} := by
    ext r; simp [GStab]
  have hG4_c : G4ᶜ = {r | 1 / 100 ≤ |r - ∑ S, fourierCoeff (toRealSign g) S ^ 4|} := by
    ext r; simp [G4]
  refine ⟨hq_tot, ?_, ?_⟩
  · rintro ⟨i, hgi⟩
    obtain ⟨hs0, hsstab, hs4⟩ := stats_of_isCloseToSignedDictator hgi
    rw [← PMF.toOuterMeasure_apply_singleton]
    dsimp [testRawCandidate]
    simp only [evalQueryAlg_bind, evalQueryAlg_map]
    rw [show δ_t = δ_t / 3 + (δ_t / 3 + δ_t / 3) by ring]
    refine toOuterMeasure_bind_le_add _ _ G0 _ (hG0_c ▸ hm0_spec.2) (by positivity)
      fun m0 hm0 ↦ toOuterMeasure_bind_le_add _ _ GStab _ (hGStab_c ▸ hmStab_spec.2)
        (by positivity) fun mStab hmStab ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun m4 hm4 ↦ ?_)).trans (hG4_c ▸ hm4_spec.2)
    rw [Set.mem_compl_iff]
    intro hm4_good
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not] at hm4
    apply hm4
    dsimp [G0] at hm0
    dsimp [GStab] at hmStab
    dsimp [G4] at hm4_good
    have h1 := (abs_lt.mp hm0).2
    have h2 := (abs_lt.mp hm0).1
    obtain ⟨h0a, h0b⟩ := abs_le.mp hs0
    have h3 := (abs_lt.mp hmStab).1
    have h4a := (abs_lt.mp hm4_good).1
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro hnot
    rw [← PMF.toOuterMeasure_apply_singleton]
    dsimp [testRawCandidate]
    simp only [evalQueryAlg_bind, evalQueryAlg_map]
    rw [show δ_t = δ_t / 3 + (δ_t / 3 + δ_t / 3) by ring]
    refine toOuterMeasure_bind_le_add _ _ G0 _ (hG0_c ▸ hm0_spec.2) (by positivity)
      fun m0 hm0 ↦ toOuterMeasure_bind_le_add _ _ GStab _ (hGStab_c ▸ hmStab_spec.2)
        (by positivity) fun mStab hmStab ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun m4 hm4 ↦ ?_)).trans (hG4_c ▸ hm4_spec.2)
    rw [Set.mem_compl_iff]
    intro hm4_good
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hm4
    obtain ⟨hm0_le, hmStab_ge, hm4_ge⟩ := hm4
    obtain ⟨hm0a, hm0b⟩ := abs_le.mp hm0_le
    dsimp [G0] at hm0
    dsimp [GStab] at hmStab
    dsimp [G4] at hm4_good
    have h1 := (abs_lt.mp hm0).1
    have h2 := (abs_lt.mp hm0).2
    have h3 := (abs_lt.mp hmStab).2
    have h4a := (abs_lt.mp hm4_good).2
    obtain ⟨j, hj, _⟩ := isCloseToSignedDictator_of_stats (g := g)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) (by linarith)
    exact hnot ⟨j, hj⟩

/-- Empirical pairwise correlation check `|boolCorr| ≥ 0.5` between two accepted descriptors. -/
noncomputable def sameCoordTest {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ₁ θ₂ : OracleDesc ι) (mCorr : ℕ) : QueryAlg ι Bool :=
  (fun cEst ↦ decide (1 / 2 ≤ |cEst|)) <$>
    empiricalMeanAlg
      (sampleUniform (ι → Bool) >>= fun x ↦ do
        let b₁ ← runRawDesc θ₁ x
        let b₂ ← runRawDesc θ₂ x
        return (b₁, b₂))
      (fun p : Bool × Bool ↦ signVal p.1 * signVal p.2) mCorr

/-- Completeness and soundness of `sameCoordTest` on `1 / 20`-close signed dictators. -/
theorem sameCoordTest_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ₁ θ₂ : OracleDesc ι)
    {j₁ j₂ : ι}
    (h₁ : IsCloseToSignedDictator (1 / 20) j₁ (evalRawDesc f θ₁))
    (h₂ : IsCloseToSignedDictator (1 / 20) j₂ (evalRawDesc f θ₂))
    {δ_c : ℝ} {mCorr : ℕ} (hδ : 0 < δ_c)
    (hm : fourierSampleCount (1 / 5) δ_c ≤ mCorr) :
    (j₁ = j₂ → (evalQueryAlg (sameCoordTest θ₁ θ₂ mCorr) f false).toReal ≤ δ_c) ∧
      (j₁ ≠ j₂ → (evalQueryAlg (sameCoordTest θ₁ θ₂ mCorr) f true).toReal ≤ δ_c) := by
  set g₁ := evalRawDesc f θ₁
  set g₂ := evalRawDesc f θ₂
  set H := OracleComp.sumHandler ProbComp.unifOracle (fnOracle f)
  let T : QueryAlg ι (Bool × Bool) :=
    sampleUniform (ι → Bool) >>= fun x ↦ do
      let b₁ ← runRawDesc θ₁ x
      let b₂ ← runRawDesc θ₂ x
      return (b₁, b₂)
  have hT_q : ProbOracleComp.IsQueryBounded T (2 * θ₁.numPairs + 2 * θ₂.numPairs) := by
    rw [show 2 * θ₁.numPairs + 2 * θ₂.numPairs =
      0 + (2 * θ₁.numPairs + (2 * θ₂.numPairs + 0)) by ring]
    exact (isQueryBounded_sampleUniform _).bind fun x ↦
      (runRawDesc_spec f θ₁ x).1.bind fun b₁ ↦
        (runRawDesc_spec f θ₂ x).1.bind fun b₂ ↦ .pure (b₁, b₂) 0
  have hT_mean : ∑ p : Bool × Bool,
      ((OracleComp.evalWith H T) p).toReal * (signVal p.1 * signVal p.2) = boolCorr g₁ g₂ := by
    have hraw1 (x : ι → Bool) : OracleComp.evalWith H (runRawDesc θ₁ x) = PMF.pure (g₁ x) :=
      (runRawDesc_spec f θ₁ x).2
    have hraw2 (x : ι → Bool) : OracleComp.evalWith H (runRawDesc θ₂ x) = PMF.pure (g₂ x) :=
      (runRawDesc_spec f θ₂ x).2
    have hev : OracleComp.evalWith H T =
        (PMF.uniformOfFintype (ι → Bool)).map (fun x ↦ (g₁ x, g₂ x)) := by
      simp only [T, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
        hraw1, hraw2, PMF.pure_bind]
      rw [show H = OracleComp.sumHandler ProbComp.unifOracle (fnOracle f) from rfl,
        evalWith_sampleUniform]
      ext p; simp [PMF.bind_apply, PMF.map_apply]
    rw [hev, Cslib.Probability.PMF.sum_map_mul,
      Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rfl
  have hc_spec := empiricalMeanAlg_spec (ora := fnOracle f) hT_q
    (fun p : Bool × Bool ↦ signVal p.1 * signVal p.2)
    (fun p ↦ by simp [abs_mul]) (by norm_num : (0 : ℝ) < 1 / 5) hδ hm
  rw [hT_mean] at hc_spec
  have hnot_dist (g h : (ι → Bool) → Bool) :
      relDist g (fun x ↦ !h x) = 1 - relDist g h := by
    have hc1 := boolCorr_eq_one_sub_two_mul_relDist g h
    have hc2 := boolCorr_eq_one_sub_two_mul_relDist g (fun x ↦ !h x)
    have hneg := boolCorr_not_right g h
    linarith
  constructor
  · intro heq
    subst heq
    have hcorr_ge : 4 / 5 ≤ |boolCorr g₁ g₂| := by
      rcases h₁ with h1a | h1b <;> rcases h₂ with h2a | h2b
      · have htri := relDist_triangle g₁ (dictator j₁) g₂
        rw [relDist_comm (dictator j₁) g₂] at htri
        have h1a' : relDist g₁ (dictator j₁) ≤ 1 / 20 := h1a
        have h2a' : relDist g₂ (dictator j₁) ≤ 1 / 20 := h2a
        have hc := boolCorr_eq_one_sub_two_mul_relDist g₁ g₂
        exact le_trans (by linarith) (le_abs_self _)
      · have h2'' : relDist (dictator j₁) (fun x ↦ !g₂ x) = relDist g₂ (antiDictator j₁) := by
          rw [hnot_dist (dictator j₁) g₂, relDist_comm (dictator j₁) g₂,
            ← hnot_dist g₂ (dictator j₁)]
          rfl
        have htri2 := relDist_triangle g₁ (dictator j₁) (fun x ↦ !g₂ x)
        rw [h2'', hnot_dist g₁ g₂] at htri2
        have h1a' : relDist g₁ (dictator j₁) ≤ 1 / 20 := h1a
        have h2b' : relDist g₂ (antiDictator j₁) ≤ 1 / 20 := h2b
        have hc := boolCorr_eq_one_sub_two_mul_relDist g₁ g₂
        exact le_trans (by linarith) (neg_le_abs _)
      · have h1' : relDist (dictator j₁) (fun x ↦ !g₁ x) = relDist g₁ (antiDictator j₁) := by
          rw [hnot_dist (dictator j₁) g₁, relDist_comm (dictator j₁) g₁,
            ← hnot_dist g₁ (dictator j₁)]
          rfl
        have htri2 := relDist_triangle g₂ (dictator j₁) (fun x ↦ !g₁ x)
        rw [h1', hnot_dist g₂ g₁, relDist_comm g₂ g₁] at htri2
        have h1b' : relDist g₁ (antiDictator j₁) ≤ 1 / 20 := h1b
        have h2a' : relDist g₂ (dictator j₁) ≤ 1 / 20 := h2a
        have hc := boolCorr_eq_one_sub_two_mul_relDist g₁ g₂
        exact le_trans (by linarith) (neg_le_abs _)
      · have htri := relDist_triangle g₁ (antiDictator j₁) g₂
        rw [relDist_comm (antiDictator j₁) g₂] at htri
        have h1b' : relDist g₁ (antiDictator j₁) ≤ 1 / 20 := h1b
        have h2b' : relDist g₂ (antiDictator j₁) ≤ 1 / 20 := h2b
        have hc := boolCorr_eq_one_sub_two_mul_relDist g₁ g₂
        exact le_trans (by linarith) (le_abs_self _)
    rw [← PMF.toOuterMeasure_apply_singleton]
    dsimp [sameCoordTest]
    rw [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun cEst hcEst ↦ ?_)).trans hc_spec.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_le] at hcEst
    simp only [Set.mem_ofPred_eq]
    have hsub := abs_sub_abs_le_abs_sub (boolCorr g₁ g₂) cEst
    rw [abs_sub_comm] at hsub
    linarith
  · intro hne
    obtain ⟨d₁, hd₁s, hd₁c⟩ : ∃ d₁, IsSignedDictator j₁ d₁ ∧ relDist g₁ d₁ ≤ 1 / 20 := by
      rcases h₁ with h | h
      · exact ⟨dictator j₁, Or.inl rfl, h⟩
      · exact ⟨antiDictator j₁, Or.inr rfl, h⟩
    obtain ⟨d₂, hd₂s, hd₂c⟩ : ∃ d₂, IsSignedDictator j₂ d₂ ∧ relDist g₂ d₂ ≤ 1 / 20 := by
      rcases h₂ with h | h
      · exact ⟨dictator j₂, Or.inl rfl, h⟩
      · exact ⟨antiDictator j₂, Or.inr rfl, h⟩
    have hhalf := relDist_of_isSignedDictator_ne hne hd₁s hd₂s
    have htri_ub : relDist g₁ g₂ ≤ 3 / 5 := by
      have ht1 := relDist_triangle g₁ d₁ g₂
      have ht2 := relDist_triangle d₁ d₂ g₂
      rw [relDist_comm d₂ g₂, hhalf] at ht2
      linarith
    have htri_lb : 2 / 5 ≤ relDist g₁ g₂ := by
      have ht1 := relDist_triangle d₁ g₁ d₂
      have ht2 := relDist_triangle g₁ g₂ d₂
      rw [relDist_comm d₁ g₁, hhalf] at ht1
      linarith
    have hcorr_le : |boolCorr g₁ g₂| ≤ 1 / 5 := by
      have hc := boolCorr_eq_one_sub_two_mul_relDist g₁ g₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← PMF.toOuterMeasure_apply_singleton]
    dsimp [sameCoordTest]
    rw [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun cEst hcEst ↦ ?_)).trans hc_spec.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hcEst
    simp only [Set.mem_ofPred_eq]
    have hsub := abs_sub_abs_le_abs_sub cEst (boolCorr g₁ g₂)
    linarith

/-- Worst-case query bound of `sameCoordTest`. -/
theorem sameCoordTest_isQueryBounded {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ₁ θ₂ : OracleDesc ι) (mCorr : ℕ) :
    ProbOracleComp.IsQueryBounded (sameCoordTest θ₁ θ₂ mCorr)
      (mCorr * (2 * θ₁.numPairs + 2 * θ₂.numPairs)) := by
  have hT_q : ProbOracleComp.IsQueryBounded
      (sampleUniform (ι → Bool) >>= fun x ↦ do
        let b₁ ← runRawDesc θ₁ x
        let b₂ ← runRawDesc θ₂ x
        return (b₁, b₂)) (2 * θ₁.numPairs + 2 * θ₂.numPairs) := by
    rw [show 2 * θ₁.numPairs + 2 * θ₂.numPairs =
      0 + (2 * θ₁.numPairs + (2 * θ₂.numPairs + 0)) by ring]
    exact (isQueryBounded_sampleUniform _).bind fun x ↦
      (runRawDesc_spec (fun _ ↦ false) θ₁ x).1.bind fun b₁ ↦
        (runRawDesc_spec (fun _ ↦ false) θ₂ x).1.bind fun b₂ ↦ .pure (b₁, b₂) 0
  exact isQueryBounded_map _ (isQueryBounded_map _ (isQueryBounded_replicateFin mCorr hT_q))

/-- Product-distribution miss-probability power bound across `L` independent trials. -/
theorem pi_forall_toOuterMeasure_le_pow {α : Type*} [Finite α]
    (p : PMF α) (B : Set α) {q : ℝ} (hq0 : 0 ≤ q)
    (hB : (p.toOuterMeasure B).toReal ≤ q) :
    ∀ L : ℕ, ((Cslib.Probability.PMF.pi fun _ : Fin L ↦ p).toOuterMeasure
      {ω : Fin L → α | ∀ a, ω a ∈ B}).toReal ≤ q ^ L
  | 0 => by
    simp only [pow_zero]
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one
        (Cslib.Probability.PMF.pi fun _ : Fin 0 ↦ p) {ω : Fin 0 → α | ∀ a, ω a ∈ B})
    rwa [ENNReal.toReal_one] at h1
  | L + 1 => by
    have hdecomp : (Cslib.Probability.PMF.pi fun _ : Fin (L + 1) ↦ p) =
        p.bind fun head ↦
          (Cslib.Probability.PMF.pi fun _ : Fin L ↦ p).map
            (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail) := by
      let _ := Fintype.ofFinite α
      ext ω
      simp only [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, PMF.map_apply]
      rw [Fin.prod_univ_succ, tsum_eq_single (ω 0)]
      · congr 1
        rw [tsum_eq_single (Fin.tail ω)]
        · have hcons : Fin.cons (α := fun _ ↦ α) (ω 0) (Fin.tail ω) = ω := Fin.cons_self_tail ω
          simp [hcons, Fin.tail]
        · intro tail htail
          have hne : ω ≠ Fin.cons (α := fun _ ↦ α) (ω 0) tail := fun heq ↦
            htail (by simpa [Fin.tail_cons] using (congrArg Fin.tail heq).symm)
          simp [hne]
      · intro head hhead
        simp only [mul_eq_zero, tsum_eq_zero_iff, ite_eq_right_iff]
        right
        intro tail heq
        exfalso
        apply hhead
        simpa [Fin.cons_zero] using (congrArg (fun f ↦ f 0) heq).symm
    rw [hdecomp, PMF.toOuterMeasure_bind_apply]
    set pTail := Cslib.Probability.PMF.pi fun _ : Fin L ↦ p
    set tailVal := pTail.toOuterMeasure {tail : Fin L → α | ∀ a, tail a ∈ B}
    have hpt (head : α) :
        p head * ((pTail.map (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail)).toOuterMeasure
          {ω : Fin (L + 1) → α | ∀ a, ω a ∈ B}) =
          B.indicator p head * tailVal := by
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hh : head ∈ B
      · rw [Set.indicator_of_mem hh]
        congr 2; ext tail
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h a ↦ by simpa using h a.succ, fun h a ↦ Fin.cases hh h a⟩
      · rw [Set.indicator_of_notMem hh, zero_mul]
        have hempty : ((fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail) ⁻¹'
            {ω : Fin (L + 1) → α | ∀ a, ω a ∈ B}) = ∅ := by
          ext tail
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hall; exact hh (by simpa using hall 0)
        simp [hempty]
    simp_rw [hpt]
    rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply,
      ENNReal.toReal_mul, pow_succ']
    exact mul_le_mul hB (pi_forall_toOuterMeasure_le_pow p B hq0 hB L)
      ENNReal.toReal_nonneg hq0

end DictatorTestingAndIsolation

end Papers.arxiv_2106_00287

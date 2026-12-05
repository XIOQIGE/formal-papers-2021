module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2108_06253.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.BinomialBounds
import Papers.arxiv_2108_06253.RobustFreiman
import Papers.arxiv_2108_06253.Supersaturation

/-!
# Container Trichotomy and Counting Bounds in `ℤ`

This module establishes the container-free structural and counting building blocks of Section 4 of
Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».maxBoundedSubgroupCard_int_eq_one`,
  `Papers.«arxiv-2108.06253».maxBoundedSubgroupCard_int_le_one`:
  triviality of finite additive subgroups of `ℤ` (`β(t) = 1` for `t ≥ 1`).
* `Papers.«arxiv-2108.06253».card_boundedSumsetPairs_ge_ringChoose`:
  lower bound on `#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)` via pairs of
  subsets drawn from intervals `[1, ⌈s_i * m / (s₁ + s₂)⌉₊] ⊆ [n]`.
* `Papers.«arxiv-2108.06253».container_triple_trichotomy`:
  supersaturation size bound and three-way structural dichotomy for single container triples
  `(A₁, A₂, B)` in `ℤ`.
* `Papers.«arxiv-2108.06253».card_type_a_subsets_le`,
  `Papers.«arxiv-2108.06253».card_type_b_subsets_le`,
  `Papers.«arxiv-2108.06253».card_type_c_outlier_subsets_le`:
  binomial upper bounds for container triples of types `(a)`, `(b)`, and `(c)`.

## Source correspondence

* `main.tex:791-798` — single-container supersaturation and relative stability trichotomy:
  `container_triple_trichotomy`.
* `main.tex:803-847` — single-container subset counting estimates for types `(a)`, `(b)`, and
  `(c)`: `card_type_a_subsets_le`, `card_type_b_subsets_le`, `card_type_c_outlier_subsets_le`.
* `main.tex:849` — progression-pair lower bound on bounded-sumset pairs in `[n]`:
  `card_boundedSumsetPairs_ge_ringChoose`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Finite additive subgroups of `ℤ` and lower bound on `boundedSumsetPairs` -/

private lemma finite_addSubgroup_int_eq_bot (H : AddSubgroup ℤ) (hfin : (H : Set ℤ).Finite) :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  by_contra hne
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) * h) := by
    intro k₁ k₂ heq
    exact Int.ofNat.inj (mul_right_cancel₀ hne heq)
  have hmaps : Set.MapsTo (fun k : ℕ ↦ (k : ℤ) * h) Set.univ (H : Set ℤ) := by
    intro k _
    simpa [zsmul_eq_mul] using zsmul_mem hh (k : ℤ)
  exact Set.infinite_univ (hfin.subset hmaps.image_subset |>.of_finite_image (hinj.injOn))

/-- Every finite additive subgroup of `ℤ` is trivial, so `β(t) = maxBoundedSubgroupCard ℤ t = 1`
for every threshold `t ≥ 1`. -/
theorem maxBoundedSubgroupCard_int_eq_one {t : ℝ} (ht : 1 ≤ t) :
    maxBoundedSubgroupCard ℤ t = 1 := by
  apply le_antisymm
  · rw [maxBoundedSubgroupCard_def]
    refine csSup_le ⟨1, ⊥, by simp [AddSubgroup.coe_bot], by simp [AddSubgroup.coe_bot],
      by exact_mod_cast ht⟩ ?_
    rintro k ⟨H, hfin, rfl, _⟩
    rw [finite_addSubgroup_int_eq_bot H hfin, AddSubgroup.coe_bot, Set.ncard_singleton]
  · exact one_le_maxBoundedSubgroupCard ℤ ht

/-- For any real threshold `t`, `(maxBoundedSubgroupCard ℤ t : ℝ) ≤ 1`. -/
theorem maxBoundedSubgroupCard_int_le_one (t : ℝ) :
    (maxBoundedSubgroupCard ℤ t : ℝ) ≤ 1 := by
  by_cases ht : 1 ≤ t
  · simp [maxBoundedSubgroupCard_int_eq_one ht]
  · push Not at ht
    have hempty : {k : ℕ | ∃ H : AddSubgroup ℤ,
        (H : Set ℤ).Finite ∧ (H : Set ℤ).ncard = k ∧ (k : ℝ) ≤ t} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k ⟨H, hfin, hk, hle⟩
      rw [finite_addSubgroup_int_eq_bot H hfin, AddSubgroup.coe_bot, Set.ncard_singleton] at hk
      subst hk
      norm_num at hle
      linarith
    rw [maxBoundedSubgroupCard_def, hempty]
    simp

/-- Lower bound on `#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m)`: when
`1 ≤ s₁ ≤ s₂`, `s₁ + s₂ ≤ m`, and `s₂ * m ≤ (s₁ + s₂) * n`, choosing `s₁`-subsets from
`[1, ⌈s₁ * m / (s₁ + s₂)⌉₊]` and `s₂`-subsets from `[1, ⌈s₂ * m / (s₁ + s₂)⌉₊]` yields at least
`Ring.choose (s₁ * m / (s₁ + s₂)) s₁ * Ring.choose (s₂ * m / (s₁ + s₂)) s₂` valid pairs. -/
theorem card_boundedSumsetPairs_ge_ringChoose {s₁ s₂ m n : ℕ}
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (hsm : s₁ + s₂ ≤ m) (hfit : s₂ * m ≤ (s₁ + s₂) * n) :
    Ring.choose ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
      Ring.choose ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ ≤
      (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hsm_r : S ≤ (m : ℝ) := by dsimp [S]; exact_mod_cast hsm
  have hfit_r : (s₂ : ℝ) * (m : ℝ) ≤ S * (n : ℝ) := by dsimp [S]; exact_mod_cast hfit
  set x₁ : ℝ := (s₁ : ℝ) * (m : ℝ) / S
  set x₂ : ℝ := (s₂ : ℝ) * (m : ℝ) / S
  let L₁ : ℕ := ⌈x₁⌉₊
  let L₂ : ℕ := ⌈x₂⌉₊
  have hx₁_ge : (s₁ : ℝ) ≤ x₁ :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hs_r, hsm_r])
  have hx₂_ge : (s₂ : ℝ) ≤ x₂ :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hs_r, hsm_r])
  have hx₁_le_x₂ : x₁ ≤ x₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs_r (by positivity)) hS_pos.le
  have hx₂_le_n : x₂ ≤ (n : ℝ) := (div_le_iff₀ hS_pos).mpr (by linarith only [hfit_r])
  have hL₁_le_n : L₁ ≤ n := (Nat.ceil_mono hx₁_le_x₂).trans (Nat.ceil_le.mpr hx₂_le_n)
  have hL₂_le_n : L₂ ≤ n := Nat.ceil_le.mpr hx₂_le_n
  have hL_sum : L₁ + L₂ ≤ m + 1 := by
    have hlt₁ : (L₁ : ℝ) < x₁ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlt₂ : (L₂ : ℝ) < x₂ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx_sum : x₁ + x₂ = (m : ℝ) := by
      dsimp [x₁, x₂, S]; field_simp
    have hlt_r : ((L₁ + L₂ : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
      push_cast; linarith only [hlt₁, hlt₂, hx_sum]
    have hlt_nat : L₁ + L₂ < m + 2 := by exact_mod_cast hlt_r
    omega
  let P₁ := natInterval L₁
  let P₂ := natInterval L₂
  have hP₁_sub : P₁ ⊆ natInterval n := by
    intro z hz
    rw [mem_natInterval_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans (by exact_mod_cast hL₁_le_n)⟩
  have hP₂_sub : P₂ ⊆ natInterval n := by
    intro z hz
    rw [mem_natInterval_iff] at hz ⊢
    exact ⟨hz.1, hz.2.trans (by exact_mod_cast hL₂_le_n)⟩
  have hprod_sub : P₁.powersetCard s₁ ×ˢ P₂.powersetCard s₂ ⊆
      boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m := by
    intro p hp
    rw [mem_product, mem_powersetCard, mem_powersetCard] at hp
    rw [mem_boundedSumsetPairs_iff]
    refine ⟨hp.1.1.trans hP₁_sub, hp.1.2, hp.2.1.trans hP₂_sub, hp.2.2, ?_⟩
    have hsum_sub : p.1 + p.2 ⊆ Icc (2 : ℤ) ((L₁ + L₂ : ℕ) : ℤ) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      have ha' := mem_natInterval_iff.mp (hp.1.1 ha)
      have hb' := mem_natInterval_iff.mp (hp.2.1 hb)
      rw [mem_Icc]
      constructor <;> omega
    calc #(p.1 + p.2) ≤ #(Icc (2 : ℤ) ((L₁ + L₂ : ℕ) : ℤ)) := card_le_card hsum_sub
      _ ≤ m := by rw [Int.card_Icc]; omega
  have hcard_prod : #(P₁.powersetCard s₁ ×ˢ P₂.powersetCard s₂) =
      L₁.choose s₁ * L₂.choose s₂ := by
    rw [card_product, card_powersetCard, card_powersetCard, card_natInterval, card_natInterval]
  have hle_nat : (L₁.choose s₁ : ℝ) * (L₂.choose s₂ : ℝ) ≤
      (#(boundedSumsetPairs (natInterval n) (natInterval n) s₁ s₂ m) : ℝ) := by
    rw [← Nat.cast_mul, ← hcard_prod]
    exact Nat.cast_le.mpr (card_le_card hprod_sub)
  refine (mul_le_mul (ringChoose_le_natChoose_ceil s₁ (by linarith only [hx₁_ge]))
    (ringChoose_le_natChoose_ceil s₂ (by linarith only [hx₂_ge]))
    (ringChoose_nonneg (by linarith only [hx₂_ge])) (by positivity)).trans hle_nat

/-! ### Single-container supersaturation and relative stability trichotomy -/

/-- Supersaturation size bound and three-way structural dichotomy for a single container triple
`(A₁, A₂, B)` of nonempty integer subsets with `#B ≤ m`: when either
`max(|A₁|, |A₂|) ≤ m / log n` or fewer than `ε² |A₁| |A₂|` pairs in `A₁ ×ˢ A₂` sum outside `B`,
we have `|A₁| + |A₂| ≤ (1 + 2ε)(m + 1)` and at least one of the three structural cases `(a)`,
`(b)`, or `(c)` holds. -/
theorem container_triple_trichotomy {s₁ s₂ m n : ℕ} {ε : ℝ}
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2)
    (hm_ε : 8 / ε ≤ (m : ℝ))
    (hlog_ε : 2 / Real.log (n : ℝ) ≤ 1 - ε)
    {A₁ A₂ B : Finset ℤ} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hBm : #B ≤ m)
    (hcont : max (#A₁ : ℝ) (#A₂ : ℝ) ≤ (m : ℝ) / Real.log (n : ℝ) ∨
      (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ) < ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ)) :
    (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1) ∧
      (((#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 - ε) * (m : ℝ)) ∨
        (((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) < (#A₁ : ℝ) ∨
          ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) < (#A₂ : ℝ)) ∨
        (∃ (d : ℤ) (P₁ P₂ : Finset ℤ),
          IsIntArithProg d P₁ ∧ IsIntArithProg d P₂ ∧
          (#P₁ : ℝ) ≤ ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 4 * Real.sqrt ε) * (m : ℝ) ∧
          (#P₂ : ℝ) ≤ ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 4 * Real.sqrt ε) * (m : ℝ) ∧
          (#(A₁ \ P₁) : ℝ) ≤ ε * (#A₁ : ℝ) ∧
          (#(A₂ \ P₂) : ℝ) ≤ ε * (#A₂ : ℝ))) := by
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hS_pos : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := by linarith only [hs₁_r, hs_r]
  have hratio_le : (s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hS_pos (by norm_num)]; linarith only [hs_r]
  have hε_small : ε ≤ 1 / 1024 := by
    have hsq : ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2 ≤ (1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio_le 2
    have h28 : (2⁻¹ : ℝ) ^ 8 = 1 / 256 := by norm_num
    nlinarith only [hε₁, hsq, h28]
  have hm_r_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases hcont with hmax_small | hfew_bad
  · have hsum_a : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 - ε) * (m : ℝ) := by
      have h2max : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ 2 * max (#A₁ : ℝ) (#A₂ : ℝ) := by
        linarith [le_max_left (#A₁ : ℝ) (#A₂ : ℝ), le_max_right (#A₁ : ℝ) (#A₂ : ℝ)]
      calc (#A₁ : ℝ) + (#A₂ : ℝ)
          ≤ 2 * ((m : ℝ) / Real.log (n : ℝ)) := by linarith only [h2max, hmax_small]
        _ = (2 / Real.log (n : ℝ)) * (m : ℝ) := by ring
        _ ≤ (1 - ε) * (m : ℝ) := mul_le_mul_of_nonneg_right hlog_ε hm_r_nn
    refine ⟨?_, Or.inl hsum_a⟩
    calc (#A₁ : ℝ) + (#A₂ : ℝ)
        ≤ (1 - ε) * (m : ℝ) := hsum_a
      _ ≤ (1 + 2 * ε) * ((m : ℝ) + 1) := by nlinarith only [hε₀, hm_r_nn]
  · have hB_ne : B.Nonempty := by
      by_contra hB_emp
      rw [not_nonempty_iff_eq_empty] at hB_emp
      subst hB_emp
      have hbad_all : (A₁ ×ˢ A₂).filter (fun p : ℤ × ℤ ↦ p.1 + p.2 ∉ (∅ : Finset ℤ)) =
          A₁ ×ˢ A₂ := by simp
      rw [hbad_all, card_product, Nat.cast_mul] at hfew_bad
      have hpos_prod : 0 < (#A₁ : ℝ) * (#A₂ : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hA₁.card_pos) (Nat.cast_pos.mpr hA₂.card_pos)
      have hε2 : ε ^ 2 < 1 := by nlinarith only [hε₀, hε_small]
      nlinarith only [hfew_bad, hpos_prod, hε2]
    have hsum_ub : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1) := by
      by_contra hgt
      push Not at hgt
      have hB_pos : (1 : ℝ) ≤ (#B : ℝ) := Nat.one_le_cast.mpr hB_ne.card_pos
      have hβ : maxBoundedSubgroupCard ℤ ((1 + 4 * ε) * (#B : ℝ)) = 1 :=
        maxBoundedSubgroupCard_int_eq_one (by nlinarith only [hε₀, hB_pos])
      have hBm_r : (#B : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hBm
      have hsup_hyp :
          (1 + 2 * ε) *
              ((#B : ℝ) + (maxBoundedSubgroupCard ℤ ((1 + 4 * ε) * (#B : ℝ)) : ℝ)) ≤
            (#A₁ : ℝ) + (#A₂ : ℝ) := by
        rw [hβ, Nat.cast_one]
        nlinarith only [hgt, hBm_r, hε₀]
      have hsup := cor_supersat hA₁ hA₂ hB_ne hε₀ (by linarith only [hε_small]) hsup_hyp
      linarith only [hsup, hfew_bad]
    refine ⟨hsum_ub, ?_⟩
    by_cases ha : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 - ε) * (m : ℝ)
    · exact Or.inl ha
    by_cases hb :
        ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) < (#A₁ : ℝ) ∨
          ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) < (#A₂ : ℝ)
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at ha hb
    let pad := intArithProg (B.max' hB_ne + 1) 1 (m - #B)
    let B' := B ∪ pad
    have hdisj : Disjoint B pad := by
      rw [Finset.disjoint_left]
      intro x hxB hxP
      obtain ⟨k, _, rfl⟩ := mem_intArithProg_iff.mp hxP
      have hle := le_max' B _ hxB
      omega
    have hB'_card : #B' = m := by
      rw [card_union_of_disjoint hdisj, card_intArithProg one_ne_zero, Nat.add_sub_of_le hBm]
    have hB_sub : B ⊆ B' := subset_union_left
    have hbad_B' : (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B')) : ℝ) <
        ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ) := by
      refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card fun p hp ↦ ?_)) hfew_bad
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, fun hmem ↦ hp.2 (hB_sub hmem)⟩
    have hmax_ge : 2 / ε ≤ (max #A₁ #A₂ : ℝ) := by
      have h2max : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ 2 * max (#A₁ : ℝ) (#A₂ : ℝ) := by
        linarith [le_max_left (#A₁ : ℝ) (#A₂ : ℝ), le_max_right (#A₁ : ℝ) (#A₂ : ℝ)]
      have hm_div4 : (m : ℝ) / 4 ≤ max (#A₁ : ℝ) (#A₂ : ℝ) := by
        nlinarith only [ha, h2max, hε_small, hm_r_nn]
      have h2ε_le : 2 / ε ≤ (m : ℝ) / 4 := by
        rw [div_le_div_iff₀ hε₀ (by norm_num)]
        have h8 := (div_le_iff₀ hε₀).mp hm_ε
        linarith only [h8]
      exact h2ε_le.trans hm_div4
    have hB'_r : (#B' : ℝ) = (m : ℝ) := by exact_mod_cast hB'_card
    rcases cor_relativestability (A₁ := A₁) (A₂ := A₂) (B := B') hs₁ hs hε₀ hε₁ hmax_ge
        (by rw [hB'_r]; exact ha.le) (by rw [hB'_r]; exact hb.1) (by rw [hB'_r]; exact hb.2) with
      hmany | ⟨d, P₁, P₂, hP₁, hP₂, hlen₁, hlen₂, hsd₁, hsd₂⟩
    · linarith only [hmany, hbad_B']
    · rw [hB'_r] at hlen₁ hlen₂
      exact ⟨d, P₁, P₂, hP₁, hP₂, by linarith only [hlen₁], by linarith only [hlen₂], hsd₁, hsd₂⟩

/-! ### Single-container subset counting estimates for types `(a)`, `(b)`, and `(c)` -/

/-- Type `(a)` container subset bound (`main.tex:808-813`): when `|A₁| + |A₂| ≤ (1 - ε) m`,
`2 ≤ ε m`, and `s₁ + s₂ ≤ (1 - ε / 2) m`, the number of `(s₁, s₂)`-subset pairs inside `A₁ × A₂`
is at most `exp (-(ε / 2)(s₁ + s₂))` times the baseline binomial product. -/
theorem card_type_a_subsets_le {s₁ s₂ m : ℕ} {ε : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hm_ε : 2 ≤ ε * (m : ℝ))
    (hsm : (s₁ : ℝ) + (s₂ : ℝ) ≤ (1 - ε / 2) * (m : ℝ))
    {A₁ A₂ : Finset ℤ} (hsum : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 - ε) * (m : ℝ)) :
    (#(A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂) : ℝ) ≤
      Real.exp (-(ε / 2) * ((s₁ : ℝ) + (s₂ : ℝ))) *
        Ring.choose ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs₂_r : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂
  have hS_pos : 0 < S := by dsimp [S]; linarith only [hs₁_r, hs₂_r]
  have hm_ge : S ≤ (m : ℝ) := by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [hsm, hε₀, hm_nn]
  have hx₁_ge : (s₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / S :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hm_ge])
  have hx₂_ge : (s₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / S :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₂_r, hm_ge])
  rw [card_product, card_powersetCard, card_powersetCard, Nat.cast_mul]
  by_cases hlt : #A₁ < s₁ ∨ #A₂ < s₂
  · rw [natChoose_mul_eq_zero_of_lt hlt]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (ringChoose_nonneg (by linarith)))
      (ringChoose_nonneg (by linarith))
  push Not at hlt
  have hS_le_A : S ≤ (#A₁ : ℝ) + (#A₂ : ℝ) := by
    have h1 : (s₁ : ℝ) ≤ (#A₁ : ℝ) := by exact_mod_cast hlt.1
    have h2 : (s₂ : ℝ) ≤ (#A₂ : ℝ) := by exact_mod_cast hlt.2
    dsimp [S]; linarith only [h1, h2]
  let M : ℝ := (1 - ε) * (m : ℝ)
  have hpeak := natChoose_mul_le_ringChoose_add_one (by omega : 1 ≤ s₁ + s₂) hsum
    (hS_le_A.trans hsum)
  have hM1_le : M + 1 ≤ (1 - ε / 2) * (m : ℝ) := by dsimp [M]; linarith only [hm_ε]
  have harg₁_le : (s₁ : ℝ) * (M + 1) / S ≤ (1 - ε / 2) * ((s₁ : ℝ) * (m : ℝ) / S) := by
    rw [show (1 - ε / 2) * ((s₁ : ℝ) * (m : ℝ) / S) =
        (s₁ : ℝ) * ((1 - ε / 2) * (m : ℝ)) / S by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_le (by positivity)) hS_pos.le
  have harg₂_le : (s₂ : ℝ) * (M + 1) / S ≤ (1 - ε / 2) * ((s₂ : ℝ) * (m : ℝ) / S) := by
    rw [show (1 - ε / 2) * ((s₂ : ℝ) * (m : ℝ) / S) =
        (s₂ : ℝ) * ((1 - ε / 2) * (m : ℝ)) / S by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_le (by positivity)) hS_pos.le
  have hSM1 : S ≤ M + 1 := by dsimp [M]; linarith only [hS_le_A, hsum]
  have hlo₁ : (s₁ : ℝ) ≤ (s₁ : ℝ) * (M + 1) / S :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hSM1])
  have hlo₂ : (s₂ : ℝ) ≤ (s₂ : ℝ) * (M + 1) / S :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₂_r, hSM1])
  have hsub₁ : (s₁ : ℝ) ≤ (1 - ε / 2) * ((s₁ : ℝ) * (m : ℝ) / S) := by
    rw [show (1 - ε / 2) * ((s₁ : ℝ) * (m : ℝ) / S) =
        (s₁ : ℝ) * ((1 - ε / 2) * (m : ℝ)) / S by ring]
    exact (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hsm])
  have hsub₂ : (s₂ : ℝ) ≤ (1 - ε / 2) * ((s₂ : ℝ) * (m : ℝ) / S) := by
    rw [show (1 - ε / 2) * ((s₂ : ℝ) * (m : ℝ) / S) =
        (s₂ : ℝ) * ((1 - ε / 2) * (m : ℝ)) / S by ring]
    exact (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₂_r, hsm])
  have hb₁ := (ringChoose_mono s₁ (by linarith only [hlo₁]) harg₁_le).trans
    (ringChoose_one_sub_mul_le s₁ (by linarith only [hε₀]) (by linarith only [hε₁]) hsub₁)
  have hb₂ := (ringChoose_mono s₂ (by linarith only [hlo₂]) harg₂_le).trans
    (ringChoose_one_sub_mul_le s₂ (by linarith only [hε₀]) (by linarith only [hε₁]) hsub₂)
  refine hpeak.trans ?_
  refine (mul_le_mul hb₁ hb₂ (ringChoose_nonneg (by linarith only [hlo₂]))
    (mul_nonneg (Real.exp_nonneg _) (ringChoose_nonneg (by linarith only [hx₁_ge])))).trans_eq ?_
  calc (Real.exp (-(ε / 2) * (s₁ : ℝ)) * Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁) *
        (Real.exp (-(ε / 2) * (s₂ : ℝ)) * Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂)
      = (Real.exp (-(ε / 2) * (s₁ : ℝ)) * Real.exp (-(ε / 2) * (s₂ : ℝ))) *
          Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by ring
    _ = Real.exp (-(ε / 2) * S) *
          Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by
        rw [← Real.exp_add]
        congr 3
        dsimp [S]
        ring

private lemma natChoose_mul_le_type_b_one_side {a_t a_s s t m : ℕ} {α ε : ℝ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hm_lo : (1 + α) * ((s : ℝ) + (t : ℝ)) ≤ (m : ℝ))
    (hε_lo : 2 ^ 10 / (m : ℝ) ^ 2 ≤ ε)
    (hε_αm : 16 / (α * (m : ℝ)) ≤ ε)
    (hε_hi : ε ≤ α ^ 2 * min ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) /
      (2 ^ 10 * ((s : ℝ) + (t : ℝ)) ^ 2))
    (ha_sum : (a_t : ℝ) + (a_s : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1))
    (ha_s : ((s : ℝ) / ((s : ℝ) + (t : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) ≤ (a_s : ℝ)) :
    (a_t.choose t : ℝ) * (a_s.choose s : ℝ) ≤
      Real.exp (-(ε / 2) * ((s : ℝ) + (t : ℝ))) *
        Ring.choose ((s : ℝ) * (m : ℝ) / ((s : ℝ) + (t : ℝ))) s *
        Ring.choose ((t : ℝ) * (m : ℝ) / ((s : ℝ) + (t : ℝ))) t := by
  set S : ℝ := (s : ℝ) + (t : ℝ)
  set δ : ℝ := Real.sqrt ε
  let M : ℝ := (1 + 2 * ε) * ((m : ℝ) + 1)
  let X_s : ℝ := ((s : ℝ) / S + 2 * δ) * (m : ℝ)
  let b : ℝ := ((t : ℝ) / S - 2 * δ + 2 * ε) * (m : ℝ)
  have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hS_pos : 0 < S := by dsimp [S]; linarith only [hs_r, ht_r]
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε_pos
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hδm_lo : 32 ≤ δ * (m : ℝ) := by
    have hsq : (32 / (m : ℝ)) ^ 2 ≤ δ ^ 2 := by
      rw [hδ_sq]; convert hε_lo using 1; ring
    exact (div_le_iff₀ hm_pos).mp (abs_le_of_sq_le_sq' hsq hδ_pos.le).2
  have hmin_le_t : min ((s : ℝ) ^ 2) ((t : ℝ) ^ 2) ≤ (t : ℝ) ^ 2 := min_le_right _ _
  have hδ_hi_t : δ ≤ α * (t : ℝ) / (32 * S) := by
    have hsq : δ ^ 2 ≤ (α * (t : ℝ) / (32 * S)) ^ 2 := by
      rw [hδ_sq]
      refine hε_hi.trans ?_
      rw [div_pow, mul_pow, mul_pow, show (32 : ℝ) ^ 2 = 2 ^ 10 by norm_num]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmin_le_t (sq_nonneg α)) (by positivity)
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hδ_le_inv32 : δ ≤ 1 / 32 := by
    have h1 : α * (t : ℝ) ≤ S := by
      have htS : (t : ℝ) ≤ S := by dsimp [S]; linarith only [hs_r]
      nlinarith only [hα₀, hα₁, ht_r, htS]
    have h2 : α * (t : ℝ) / (32 * S) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1]
    exact hδ_hi_t.trans h2
  have h2ε_le_δ : 16 * ε ≤ δ := by
    rw [← hδ_sq]; nlinarith only [hδ_pos, hδ_le_inv32]
  have hε_small : ε ≤ 1 / 512 := by nlinarith only [h2ε_le_δ, hδ_le_inv32]
  have hts_M : (t : ℝ) + (s : ℝ) ≤ M := by
    have hSm : S ≤ (m : ℝ) := by nlinarith only [hm_lo, hα₀, hS_pos]
    dsimp [M, S] at hSm ⊢
    nlinarith only [hSm, hε_pos, hm_pos]
  have hXs_peak : (s : ℝ) * (M + 1) ≤ ((t : ℝ) + (s : ℝ)) * X_s := by
    have hts_eq : (t : ℝ) + (s : ℝ) = S := by dsimp [S]; ring
    rw [hts_eq]
    have h1 : S * X_s = (s : ℝ) * (m : ℝ) + 2 * δ * S * (m : ℝ) := by
      dsimp [X_s]; field_simp
    have h2 : (s : ℝ) * (M + 1) =
        (s : ℝ) * (m : ℝ) + (s : ℝ) * (2 * ε * (m : ℝ) + 2 + 2 * ε) := by
      dsimp [M]; ring
    have h3 : 2 * ε * (m : ℝ) + 2 + 2 * ε ≤ 2 * (δ * (m : ℝ)) := by
      nlinarith only [hδm_lo, h2ε_le_δ, hε_small, hm_pos]
    have hsS : (s : ℝ) ≤ S := by dsimp [S]; linarith only [ht_r]
    have h4 : (s : ℝ) * (2 * ε * (m : ℝ) + 2 + 2 * ε) ≤ 2 * δ * S * (m : ℝ) := by
      calc (s : ℝ) * (2 * ε * (m : ℝ) + 2 + 2 * ε)
          ≤ (s : ℝ) * (2 * (δ * (m : ℝ))) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ S * (2 * (δ * (m : ℝ))) := mul_le_mul_of_nonneg_right hsS (by positivity)
        _ = 2 * δ * S * (m : ℝ) := by ring
    linarith only [h1, h2, h4]
  have hb_gap : (7 / 16) * α * ((t : ℝ) / S) * (m : ℝ) ≤ b - (t : ℝ) := by
    have hmS : (α / 2) * (m : ℝ) ≤ (m : ℝ) - S := by
      have hmS_nn : 0 ≤ (m : ℝ) - S := by nlinarith only [hm_lo, hα₀, hS_pos]
      have hid : (1 + α) * ((m : ℝ) - S) = α * (m : ℝ) + ((m : ℝ) - (1 + α) * S) := by ring
      nlinarith only [hm_lo, hα₁, hmS_nn, hid]
    have hgap1 : (α / 2) * ((t : ℝ) / S) * (m : ℝ) ≤ ((t : ℝ) / S) * ((m : ℝ) - S) := by
      have htS_nn : 0 ≤ (t : ℝ) / S := by positivity
      calc (α / 2) * ((t : ℝ) / S) * (m : ℝ)
          = ((t : ℝ) / S) * ((α / 2) * (m : ℝ)) := by ring
        _ ≤ ((t : ℝ) / S) * ((m : ℝ) - S) := mul_le_mul_of_nonneg_left hmS htS_nn
    have hgap2 : 2 * (δ - ε) * (m : ℝ) ≤ (α / 16) * ((t : ℝ) / S) * (m : ℝ) := by
      have h2δ : 2 * (δ - ε) ≤ (α / 16) * ((t : ℝ) / S) := by
        have h1 : 2 * δ ≤ (α / 16) * ((t : ℝ) / S) := by
          calc 2 * δ ≤ 2 * (α * (t : ℝ) / (32 * S)) :=
                mul_le_mul_of_nonneg_left hδ_hi_t (by norm_num)
            _ = (α / 16) * ((t : ℝ) / S) := by field_simp; ring
        linarith only [h1, hε_pos]
      calc 2 * (δ - ε) * (m : ℝ)
          ≤ ((α / 16) * ((t : ℝ) / S)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right h2δ hm_pos.le
        _ = (α / 16) * ((t : ℝ) / S) * (m : ℝ) := by ring
    have hb_eq : b - (t : ℝ) = ((t : ℝ) / S) * ((m : ℝ) - S) - 2 * (δ - ε) * (m : ℝ) := by
      dsimp [b]; field_simp; ring
    linarith only [hb_eq, hgap1, hgap2]
  have hb_gt_t : (t : ℝ) < b := by
    have hpos : 0 < (7 / 16) * α * ((t : ℝ) / S) * (m : ℝ) := by positivity
    linarith only [hb_gap, hpos]
  have hMX_eq : M - X_s = b + (1 + 2 * ε) := by
    dsimp [M, X_s, b, S]; field_simp; ring
  have hstep₁ := natChoose_mul_le_ringChoose_of_ge ht hs hts_M hXs_peak
    (by linarith only [hb_gt_t, hMX_eq, hε_pos]) ha_sum ha_s
  have hbt_pos : 0 < b - (t : ℝ) := sub_pos.mpr hb_gt_t
  have hshift : Ring.choose (M - X_s) t ≤
      Real.exp ((ε / 2) * S) * Ring.choose b t := by
    have hpow := ringChoose_le_pow_mul_ringChoose t hb_gt_t
      (by linarith only [hMX_eq, hε_pos] : b ≤ M - X_s)
    refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (ringChoose_nonneg (by linarith)))
    have hquot : (M - X_s - (t : ℝ)) / (b - (t : ℝ)) = 1 + (1 + 2 * ε) / (b - (t : ℝ)) := by
      rw [hMX_eq]; field_simp; ring
    rw [hquot]
    have hexp1 : 1 + (1 + 2 * ε) / (b - (t : ℝ)) ≤
        Real.exp ((1 + 2 * ε) / (b - (t : ℝ))) := by
      linarith [Real.add_one_le_exp ((1 + 2 * ε) / (b - (t : ℝ)))]
    have hexp_pow : (1 + (1 + 2 * ε) / (b - (t : ℝ))) ^ t ≤
        Real.exp ((t : ℝ) * ((1 + 2 * ε) / (b - (t : ℝ)))) := by
      calc (1 + (1 + 2 * ε) / (b - (t : ℝ))) ^ t
          ≤ (Real.exp ((1 + 2 * ε) / (b - (t : ℝ)))) ^ t :=
            pow_le_pow_left₀ (by positivity) hexp1 t
        _ = Real.exp ((t : ℝ) * ((1 + 2 * ε) / (b - (t : ℝ)))) :=
            (Real.exp_nat_mul _ t).symm
    refine hexp_pow.trans (Real.exp_le_exp.mpr ?_)
    rw [← mul_div_assoc, div_le_iff₀ hbt_pos]
    have h12ε : (t : ℝ) * (1 + 2 * ε) ≤ 2 * (t : ℝ) := by nlinarith only [ht_r, hε_small]
    have h16 : 16 ≤ ε * α * (m : ℝ) := by
      have hαm_pos : 0 < α * (m : ℝ) := mul_pos hα₀ hm_pos
      have h := (div_le_iff₀ hαm_pos).mp hε_αm
      linarith only [h]
    have hprod_ge : 2 * (t : ℝ) ≤ (ε / 2) * S * ((7 / 16) * α * ((t : ℝ) / S) * (m : ℝ)) := by
      have hsimp : (ε / 2) * S * ((7 / 16) * α * ((t : ℝ) / S) * (m : ℝ)) =
          (7 / 32) * (ε * α * (m : ℝ)) * (t : ℝ) := by field_simp; ring
      rw [hsimp]
      nlinarith only [h16, ht_r]
    calc (t : ℝ) * (1 + 2 * ε)
        ≤ 2 * (t : ℝ) := h12ε
      _ ≤ (ε / 2) * S * ((7 / 16) * α * ((t : ℝ) / S) * (m : ℝ)) := hprod_ge
      _ ≤ (ε / 2) * S * (b - (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hb_gap (by positivity)
  have hlem := lem_binom_prod_bound hm hs ht hα₀ hα₁ hm_lo hε_lo hε_hi
  have hXs_ge : (s : ℝ) - 1 ≤ X_s := by
    have hmS : S ≤ (m : ℝ) := by nlinarith only [hm_lo, hα₀, hS_pos]
    have hs_le : (s : ℝ) ≤ (s : ℝ) * (m : ℝ) / S :=
      (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs_r, hmS])
    have hXs_eq : X_s = (s : ℝ) * (m : ℝ) / S + 2 * δ * (m : ℝ) := by dsimp [X_s]; ring
    have h2δm : 0 ≤ 2 * δ * (m : ℝ) := by positivity
    linarith only [hs_le, hXs_eq, h2δm]
  calc (a_t.choose t : ℝ) * (a_s.choose s : ℝ)
      ≤ Ring.choose (M - X_s) t * Ring.choose X_s s := hstep₁
    _ ≤ (Real.exp ((ε / 2) * S) * Ring.choose b t) * Ring.choose X_s s :=
        mul_le_mul_of_nonneg_right hshift (ringChoose_nonneg hXs_ge)
    _ = Real.exp ((ε / 2) * S) * (Ring.choose b t * Ring.choose X_s s) := by ring
    _ ≤ Real.exp ((ε / 2) * S) *
          (Real.exp (-ε * S) *
            Ring.choose ((s : ℝ) * (m : ℝ) / S) s *
            Ring.choose ((t : ℝ) * (m : ℝ) / S) t) :=
        mul_le_mul_of_nonneg_left hlem (Real.exp_nonneg _)
    _ = (Real.exp ((ε / 2) * S) * Real.exp (-ε * S)) *
          Ring.choose ((s : ℝ) * (m : ℝ) / S) s *
          Ring.choose ((t : ℝ) * (m : ℝ) / S) t := by ring
    _ = Real.exp (-(ε / 2) * S) *
          Ring.choose ((s : ℝ) * (m : ℝ) / S) s *
          Ring.choose ((t : ℝ) * (m : ℝ) / S) t := by
        rw [← Real.exp_add]
        congr 3
        ring

/-- Type `(b)` container subset bound (`main.tex:815-822`): when `|A₁| + |A₂| ≤ (1 + 2ε)(m + 1)`
and `|A_i| > (s_i / (s₁ + s₂) + 2 √ε) m` for `i = 1` or `i = 2`, the number of `(s₁, s₂)`-subset
pairs inside `A₁ × A₂` is at most `exp (-(ε / 2)(s₁ + s₂))` times the baseline binomial
product. -/
theorem card_type_b_subsets_le {s₁ s₂ m : ℕ} {α ε : ℝ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hm : 1 ≤ m)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hm_lo : (1 + α) * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (m : ℝ))
    (hε_lo : 2 ^ 10 / (m : ℝ) ^ 2 ≤ ε)
    (hε_αm : 16 / (α * (m : ℝ)) ≤ ε)
    (hε_hi : ε ≤ α ^ 2 * min ((s₁ : ℝ) ^ 2) ((s₂ : ℝ) ^ 2) /
      (2 ^ 10 * ((s₁ : ℝ) + (s₂ : ℝ)) ^ 2))
    {A₁ A₂ : Finset ℤ}
    (hsum : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1))
    (hlarge :
      ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) < (#A₁ : ℝ) ∨
        ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ) < (#A₂ : ℝ)) :
    (#(A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂) : ℝ) ≤
      Real.exp (-(ε / 2) * ((s₁ : ℝ) + (s₂ : ℝ))) *
        Ring.choose ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  rw [card_product, card_powersetCard, card_powersetCard, Nat.cast_mul]
  rcases hlarge with h₁ | h₂
  · rw [mul_comm ((#A₁).choose s₁ : ℝ)]
    exact natChoose_mul_le_type_b_one_side (a_t := #A₂) (a_s := #A₁)
      hs₁ hs₂ hm hα₀ hα₁ hm_lo hε_lo hε_αm hε_hi (by linarith only [hsum]) h₁.le
  · have h := natChoose_mul_le_type_b_one_side (a_t := #A₁) (a_s := #A₂)
      hs₂ hs₁ hm hα₀ hα₁ (by linarith only [hm_lo]) hε_lo hε_αm
      (by rw [min_comm, add_comm ((s₂ : ℝ)) ((s₁ : ℝ))]; exact hε_hi)
      hsum (by rw [add_comm ((s₂ : ℝ)) ((s₁ : ℝ))]; exact h₂.le)
    rw [add_comm ((s₂ : ℝ)) ((s₁ : ℝ))] at h
    linarith only [h]

private lemma sum_range_half_pow_eq (d : ℕ) :
    ∑ j ∈ range d, (2⁻¹ : ℝ) ^ j = 2 - 2 * (2⁻¹ : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih]
    ring

private lemma sum_filter_half_pow_le (k s : ℕ) :
    ∑ r ∈ (range (s + 1)).filter (fun r ↦ k ≤ r), (2⁻¹ : ℝ) ^ r ≤ 2 * (2⁻¹ : ℝ) ^ k := by
  have hsub : (range (s + 1)).filter (fun r ↦ k ≤ r) ⊆
      (range (s + 1)).image (fun j ↦ k + j) := by
    intro r hr
    rw [mem_filter, mem_range] at hr
    rw [mem_image]
    exact ⟨r - k, mem_range.mpr (by omega), by omega⟩
  have hinj : Set.InjOn (fun j : ℕ ↦ k + j) ↑(range (s + 1)) := fun _ _ _ _ h ↦ by
    dsimp at h; omega
  calc ∑ r ∈ (range (s + 1)).filter (fun r ↦ k ≤ r), (2⁻¹ : ℝ) ^ r
      ≤ ∑ r ∈ (range (s + 1)).image (fun j ↦ k + j), (2⁻¹ : ℝ) ^ r :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ range (s + 1), (2⁻¹ : ℝ) ^ (k + j) := sum_image hinj
    _ = (2⁻¹ : ℝ) ^ k * ∑ j ∈ range (s + 1), (2⁻¹ : ℝ) ^ j := by
        simp_rw [pow_add]
        rw [← mul_sum]
    _ ≤ (2⁻¹ : ℝ) ^ k * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_range_half_pow_eq]
        have : 0 ≤ 2 * (2⁻¹ : ℝ) ^ (s + 1) := by positivity
        linarith
    _ = 2 * (2⁻¹ : ℝ) ^ k := mul_comm _ _

private lemma card_powersetCard_sdiff_ge_le {A P : Finset ℤ} {s k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hε₀ : 0 ≤ ε) (h4s : 4 * s ≤ #A)
    (hsd : (#(A \ P) : ℝ) ≤ ε * (#A : ℝ))
    (hratio : 4 * ε * (s : ℝ) / (k : ℝ) ≤ 1 / 2) :
    (#((A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P))) : ℝ) ≤
      2 * (2⁻¹ : ℝ) ^ k * ((#A).choose s : ℝ) := by
  let R := (range (s + 1)).filter (fun r ↦ k ≤ r)
  have hmaps : ∀ X ∈ (A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P)), #(X \ P) ∈ R := by
    intro X hX
    rw [mem_filter, mem_powersetCard] at hX
    rw [mem_filter, mem_range]
    have hle : #(X \ P) ≤ #X := card_le_card sdiff_subset
    omega
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hterm : ∀ r ∈ R,
      (#(((A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P))).filter (fun X ↦ #(X \ P) = r)) : ℝ) ≤
        ((#A).choose s : ℝ) * (2⁻¹ : ℝ) ^ r := by
    intro r hr
    rw [mem_filter, mem_range] at hr
    have hr_pos : 1 ≤ r := hk.trans hr.2
    have hrs : r ≤ s := by omega
    let Fib := ((A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P))).filter (fun X ↦ #(X \ P) = r)
    have hcard_fib : #Fib ≤ (#A).choose (s - r) * (#(A \ P)).choose r := by
      rw [← card_powersetCard, ← card_powersetCard, ← card_product]
      refine card_le_card_of_injOn (fun X ↦ (X ∩ P, X \ P)) ?_ ?_
      · intro X hX
        simp only [Fib, mem_coe, mem_filter, mem_powersetCard] at hX
        rcases hX with ⟨⟨⟨hXA, hXs⟩, _⟩, hXr⟩
        rw [mem_coe, mem_product, mem_powersetCard, mem_powersetCard]
        have hpart := card_inter_add_card_sdiff X P
        refine ⟨⟨inter_subset_left.trans hXA, by dsimp; omega⟩,
          ⟨sdiff_subset_sdiff hXA Subset.rfl, hXr⟩⟩
      · intro X₁ _ X₂ _ heq
        have h1 : X₁ ∩ P = X₂ ∩ P := (Prod.mk.inj heq).1
        have h2 : X₁ \ P = X₂ \ P := (Prod.mk.inj heq).2
        rw [← sdiff_union_inter X₁ P, ← sdiff_union_inter X₂ P, h1, h2]
    have hchoose := natChoose_sub_mul_le_of_le_mul hr_pos hrs h4s hsd
    have hbase_le : 4 * ε * (s : ℝ) / (r : ℝ) ≤ 2⁻¹ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkr : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.2
      have h1 : 4 * ε * (s : ℝ) / (r : ℝ) ≤ 4 * ε * (s : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hk_pos hkr
      linarith only [h1, hratio]
    calc (#Fib : ℝ)
        ≤ ((#A).choose (s - r) : ℝ) * ((#(A \ P)).choose r : ℝ) := by exact_mod_cast hcard_fib
      _ ≤ ((#A).choose s : ℝ) * (4 * ε * (s : ℝ) / (r : ℝ)) ^ r := hchoose
      _ ≤ ((#A).choose s : ℝ) * (2⁻¹ : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le r) (by positivity)
  have hfib_r : (#((A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P))) : ℝ) =
      ∑ r ∈ R,
        (#(((A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P))).filter
          (fun X ↦ #(X \ P) = r)) : ℝ) := by
    exact_mod_cast hfib
  rw [hfib_r]
  calc ∑ r ∈ R,
        (#(((A.powersetCard s).filter (fun X ↦ k ≤ #(X \ P))).filter
          (fun X ↦ #(X \ P) = r)) : ℝ)
      ≤ ∑ r ∈ R, ((#A).choose s : ℝ) * (2⁻¹ : ℝ) ^ r := sum_le_sum hterm
    _ = ((#A).choose s : ℝ) * ∑ r ∈ R, (2⁻¹ : ℝ) ^ r := (mul_sum _ _ _).symm
    _ ≤ ((#A).choose s : ℝ) * (2 * (2⁻¹ : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (sum_filter_half_pow_le k s) (by positivity)
    _ = 2 * (2⁻¹ : ℝ) ^ k * ((#A).choose s : ℝ) := by ring

private lemma half_pow_le_exp_neg_two_thirds (k : ℕ) :
    (2⁻¹ : ℝ) ^ k ≤ Real.exp (-(2 / 3) * (k : ℝ)) := by
  have hexp23_lt2 : Real.exp (2 / 3) < 2 := by
    have hcube : (Real.exp (2 / 3)) ^ 3 < (2 : ℝ) ^ 3 := by
      have hpow : (Real.exp (2 / 3)) ^ 3 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_nat_mul, show (3 : ℕ) * (2 / 3 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      have he_pos := Real.exp_pos 1
      rw [hpow]
      nlinarith only [he1, he_pos]
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith only [hcube, this]
  have hinv_le : (2⁻¹ : ℝ) ≤ Real.exp (-(2 / 3)) := by
    rw [Real.exp_neg, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    exact hexp23_lt2.le
  calc (2⁻¹ : ℝ) ^ k
      ≤ (Real.exp (-(2 / 3))) ^ k := pow_le_pow_left₀ (by norm_num) hinv_le k
    _ = Real.exp (-(2 / 3) * (k : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]

private lemma card_ge_four_mul_of_sum_lb {s₁ s₂ m : ℕ} {ε : ℝ}
    (hs_pos : 0 < (s₁ : ℝ)) (hS_pos : 0 < (s₁ : ℝ) + (s₂ : ℝ))
    (hm_gt : 5 * ((s₁ : ℝ) + (s₂ : ℝ)) < (m : ℝ))
    (hε₂δ : ε + 2 * Real.sqrt ε ≤ (1 / 5) * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))))
    {A₁ A₂ : Finset ℤ}
    (hsum_lb : (1 - ε) * (m : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ))
    (hA₂_ub : (#A₂ : ℝ) ≤ ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ)) :
    4 * s₁ ≤ #A₁ := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  have hm_pos : 0 < (m : ℝ) := by linarith only [hm_gt, hS_pos]
  have hsum_frac : (1 : ℝ) - (s₂ : ℝ) / S = (s₁ : ℝ) / S := by dsimp [S]; field_simp; ring
  have hlb : ((s₁ : ℝ) / S - ε - 2 * Real.sqrt ε) * (m : ℝ) ≤ (#A₁ : ℝ) := by
    have h1 : (1 - ε - ((s₂ : ℝ) / S + 2 * Real.sqrt ε)) * (m : ℝ) ≤ (#A₁ : ℝ) := by
      linarith only [hsum_lb, hA₂_ub]
    rwa [show 1 - ε - ((s₂ : ℝ) / S + 2 * Real.sqrt ε) =
      (s₁ : ℝ) / S - ε - 2 * Real.sqrt ε by linarith only [hsum_frac]] at h1
  have h45 : (4 / 5) * ((s₁ : ℝ) / S) * (m : ℝ) ≤ (#A₁ : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hε₂δ]) hm_pos.le).trans hlb
  have hgt : 4 * (s₁ : ℝ) < (#A₁ : ℝ) := by
    have h5 : 4 * (s₁ : ℝ) < (4 / 5) * ((s₁ : ℝ) / S) * (m : ℝ) := by
      rw [show 4 * (s₁ : ℝ) = (4 / 5) * ((s₁ : ℝ) / S) * (5 * S) by field_simp]
      exact mul_lt_mul_of_pos_left hm_gt (by positivity)
    linarith only [h5, h45]
  exact_mod_cast hgt.le

/-- Type `(c)` container outlier bound (`main.tex:823-847`): for a container triple `(A₁, A₂, B)`
not falling into types `(a)` or `(b)` and progressions `(P₁, P₂)` with `|A_i \ P_i| ≤ ε |A_i|`,
the number of `(s₁, s₂)`-subset pairs `(X₁, X₂)` inside `A₁ × A₂` with `#(X₁ \ P₁) ≥ k` or
`#(X₂ \ P₂) ≥ k` (for `k ≥ 8 α⁻¹ ε (s₁ + s₂)`) is at most `exp (- α⁻¹ ε (s₁ + s₂))` times the
baseline binomial product whenever `6 ≤ α⁻¹ ε (s₁ + s₂)`. -/
theorem card_type_c_outlier_subsets_le {s₁ s₂ m k : ℕ} {α ε : ℝ}
    (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (hsm : s₁ + s₂ ≤ m)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 2⁻¹ ^ 8 * ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) ^ 2)
    (hm_ε : 3 ≤ ε * (m : ℝ))
    (hk : 8 * α⁻¹ * ε * ((s₁ : ℝ) + (s₂ : ℝ)) ≤ (k : ℝ))
    (h6 : 6 ≤ α⁻¹ * ε * ((s₁ : ℝ) + (s₂ : ℝ)))
    {A₁ A₂ P₁ P₂ : Finset ℤ}
    (hsum_ub : (#A₁ : ℝ) + (#A₂ : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1))
    (hsum_lb : (1 - ε) * (m : ℝ) ≤ (#A₁ : ℝ) + (#A₂ : ℝ))
    (hA₁_ub : (#A₁ : ℝ) ≤ ((s₁ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ))
    (hA₂_ub : (#A₂ : ℝ) ≤ ((s₂ : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ)) + 2 * Real.sqrt ε) * (m : ℝ))
    (hsd₁ : (#(A₁ \ P₁) : ℝ) ≤ ε * (#A₁ : ℝ))
    (hsd₂ : (#(A₂ \ P₂) : ℝ) ≤ ε * (#A₂ : ℝ)) :
    (#((A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂).filter
        (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂))) : ℝ) ≤
      Real.exp (-(α⁻¹ * ε * ((s₁ : ℝ) + (s₂ : ℝ)))) *
        Ring.choose ((s₁ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₁ *
        Ring.choose ((s₂ : ℝ) * (m : ℝ) / ((s₁ : ℝ) + (s₂ : ℝ))) s₂ := by
  set S : ℝ := (s₁ : ℝ) + (s₂ : ℝ)
  set δ : ℝ := Real.sqrt ε
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hs_r : (s₁ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs
  have hS_pos : 0 < S := by dsimp [S]; linarith only [hs₁_r, hs_r]
  have hS_ge2 : 2 ≤ S := by dsimp [S]; linarith only [hs₁_r, hs_r]
  have hsm_r : S ≤ (m : ℝ) := by dsimp [S]; exact_mod_cast hsm
  have hx₁_ge : (s₁ : ℝ) ≤ (s₁ : ℝ) * (m : ℝ) / S :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hsm_r])
  have hx₂_ge : (s₂ : ℝ) ≤ (s₂ : ℝ) * (m : ℝ) / S :=
    (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hs_r, hsm_r])
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hε₀
  have hδ_sq : δ ^ 2 = ε := Real.sq_sqrt hε₀.le
  have hδ_hi : δ ≤ (s₁ : ℝ) / (16 * S) := by
    have hsq : δ ^ 2 ≤ ((s₁ : ℝ) / (16 * S)) ^ 2 := by
      rw [hδ_sq]; convert hε₁ using 1
      rw [show (2⁻¹ : ℝ) ^ 8 = 1 / 256 by norm_num]; field_simp; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hδ_le_inv32 : δ ≤ 1 / 32 := by
    have h1 : (s₁ : ℝ) / (16 * S) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * (s₁ : ℝ) ≤ S := by dsimp [S]; linarith only [hs_r]
      linarith
    exact hδ_hi.trans h1
  have hε_small : ε ≤ 1 / 1024 := by rw [← hδ_sq]; nlinarith only [hδ_pos, hδ_le_inv32]
  have h1_le_αinv : 1 ≤ α⁻¹ := (one_le_inv₀ hα₀).mpr hα₁
  by_cases hm_small : (m : ℝ) ≤ 5 * S
  · have hA_sum_lt : (#A₁ : ℝ) + (#A₂ : ℝ) < 6 * S := by
      have hm1 : (m : ℝ) + 1 ≤ (11 / 2) * S := by linarith only [hm_small, hS_ge2]
      nlinarith only [hsum_ub, hm1, hε_small, hS_ge2]
    have hk_gt_6εS : 6 * ε * S < (k : ℝ) := by
      have hεS_pos : 0 < ε * S := mul_pos hε₀ hS_pos
      have h8 := mul_le_mul_of_nonneg_right h1_le_αinv hεS_pos.le
      linarith only [hk, h8, hεS_pos]
    have hsd₁_lt : #(A₁ \ P₁) < k := by
      have hA₁_lt : (#A₁ : ℝ) < 6 * S := by
        linarith only [hA_sum_lt, (Nat.cast_nonneg (#A₂) : (0 : ℝ) ≤ (#A₂ : ℝ))]
      exact_mod_cast
        (by nlinarith only [hsd₁, hA₁_lt, hε₀, hk_gt_6εS] : (#(A₁ \ P₁) : ℝ) < (k : ℝ))
    have hsd₂_lt : #(A₂ \ P₂) < k := by
      have hA₂_lt : (#A₂ : ℝ) < 6 * S := by
        linarith only [hA_sum_lt, (Nat.cast_nonneg (#A₁) : (0 : ℝ) ≤ (#A₁ : ℝ))]
      exact_mod_cast
        (by nlinarith only [hsd₂, hA₂_lt, hε₀, hk_gt_6εS] : (#(A₂ \ P₂) : ℝ) < (k : ℝ))
    have hemp : (A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂).filter
        (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro X hX hbad
      rw [mem_product, mem_powersetCard, mem_powersetCard] at hX
      rcases hbad with h1 | h2
      · have := card_le_card (sdiff_subset_sdiff hX.1.1 (Subset.rfl : P₁ ⊆ P₁)); omega
      · have := card_le_card (sdiff_subset_sdiff hX.2.1 (Subset.rfl : P₂ ⊆ P₂)); omega
    rw [hemp, card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (ringChoose_nonneg (by linarith only [hx₁_ge])))
      (ringChoose_nonneg (by linarith only [hx₂_ge]))
  · push Not at hm_small
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_small, hS_pos]
    have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by linarith only [hs₁_r, hs_r]
    have hε2δ_le₁ : ε + 2 * δ ≤ (1 / 5) * ((s₁ : ℝ) / S) := by
      have hε_hi_s₁ : ε ≤ (s₁ : ℝ) / (512 * S) := by
        have h1 : ε ≤ (1 / 32) * δ := by rw [← hδ_sq]; nlinarith only [hδ_pos, hδ_le_inv32]
        have h2 : (1 / 32) * δ ≤ (s₁ : ℝ) / (512 * S) := by
          calc (1 / 32) * δ ≤ (1 / 32) * ((s₁ : ℝ) / (16 * S)) :=
                mul_le_mul_of_nonneg_left hδ_hi (by norm_num)
            _ = (s₁ : ℝ) / (512 * S) := by field_simp; ring
        exact h1.trans h2
      have h3 : (s₁ : ℝ) / (512 * S) + 2 * ((s₁ : ℝ) / (16 * S)) ≤ (1 / 5) * ((s₁ : ℝ) / S) := by
        have hsS_nn : 0 ≤ (s₁ : ℝ) / S := by positivity
        rw [show (s₁ : ℝ) / (512 * S) = (1 / 512) * ((s₁ : ℝ) / S) by field_simp,
          show (s₁ : ℝ) / (16 * S) = (1 / 16) * ((s₁ : ℝ) / S) by field_simp]
        linarith only [hsS_nn]
      linarith only [hε_hi_s₁, hδ_hi, h3]
    have hε2δ_le₂ : ε + 2 * δ ≤ (1 / 5) * ((s₂ : ℝ) / S) :=
      hε2δ_le₁.trans (by
        have := div_le_div_of_nonneg_right hs_r hS_pos.le
        linarith only [this])
    have h4s₁ : 4 * s₁ ≤ #A₁ :=
      card_ge_four_mul_of_sum_lb (by linarith) hS_pos hm_small hε2δ_le₁ hsum_lb hA₂_ub
    have h4s₂ : 4 * s₂ ≤ #A₂ :=
      card_ge_four_mul_of_sum_lb (A₁ := A₂) (A₂ := A₁) hs₂_pos
        (by rw [add_comm]; exact hS_pos) (by rw [add_comm]; exact hm_small)
        (by rw [show (s₂ : ℝ) + (s₁ : ℝ) = S by dsimp [S]; ring]; exact hε2δ_le₂)
        (by linarith only [hsum_lb])
        (by rw [add_comm ((s₂ : ℝ)) ((s₁ : ℝ))]; exact hA₁_ub)
    have hk_pos : 1 ≤ k := by exact_mod_cast (by linarith only [hk, h6] : (1 : ℝ) ≤ (k : ℝ))
    have hk_r_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have h8εS_le_k : 8 * ε * S ≤ (k : ℝ) := by
      have hεS_pos : 0 < ε * S := mul_pos hε₀ hS_pos
      have := mul_le_mul_of_nonneg_right h1_le_αinv hεS_pos.le
      linarith only [hk, this]
    have hrat₁ : 4 * ε * (s₁ : ℝ) / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_r_pos (by norm_num)]
      have hs₁S : (s₁ : ℝ) ≤ S := by dsimp [S]; linarith only [hs₁_r, hs_r]
      nlinarith only [hε₀, hs₁S, h8εS_le_k]
    have hrat₂ : 4 * ε * (s₂ : ℝ) / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_r_pos (by norm_num)]
      have hs₂S : (s₂ : ℝ) ≤ S := by dsimp [S]; linarith only [hs₁_r]
      nlinarith only [hε₀, hs₂S, h8εS_le_k]
    have hout₁ := card_powersetCard_sdiff_ge_le hk_pos hε₀.le h4s₁ hsd₁ hrat₁
    have hout₂ := card_powersetCard_sdiff_ge_le hk_pos hε₀.le h4s₂ hsd₂ hrat₂
    have hunion_le :
        (#((A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂).filter
            (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂))) : ℝ) ≤
          4 * (2⁻¹ : ℝ) ^ k * (((#A₁).choose s₁ : ℝ) * ((#A₂).choose s₂ : ℝ)) := by
      let B₁ := ((A₁.powersetCard s₁).filter (fun X₁ ↦ k ≤ #(X₁ \ P₁))) ×ˢ A₂.powersetCard s₂
      let B₂ := A₁.powersetCard s₁ ×ˢ ((A₂.powersetCard s₂).filter (fun X₂ ↦ k ≤ #(X₂ \ P₂)))
      have hsub : (A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂).filter
          (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂)) ⊆ B₁ ∪ B₂ := by
        intro X hX; rw [mem_filter, mem_product] at hX
        rw [mem_union, mem_product, mem_product, mem_filter, mem_filter]
        rcases hX.2 with h1 | h2
        · exact Or.inl ⟨⟨hX.1.1, h1⟩, hX.1.2⟩
        · exact Or.inr ⟨hX.1.1, ⟨hX.1.2, h2⟩⟩
      have hcu_r : (#((A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂).filter
          (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂))) : ℝ) ≤ (#B₁ : ℝ) + (#B₂ : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le B₁ B₂)
      have hB₁_r : (#B₁ : ℝ) ≤
          2 * (2⁻¹ : ℝ) ^ k * ((#A₁).choose s₁ : ℝ) * ((#A₂).choose s₂ : ℝ) := by
        rw [card_product, card_powersetCard, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right hout₁ (by positivity)
      have hB₂_r : (#B₂ : ℝ) ≤
          ((#A₁).choose s₁ : ℝ) * (2 * (2⁻¹ : ℝ) ^ k * ((#A₂).choose s₂ : ℝ)) := by
        rw [card_product, card_powersetCard, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hout₂ (by positivity)
      linarith only [hcu_r, hB₁_r, hB₂_r]
    let M : ℝ := (1 + 2 * ε) * ((m : ℝ) + 1)
    have hSM : S ≤ M := by dsimp [M]; nlinarith only [hsm_r, hε₀, hm_pos]
    have hpeak := natChoose_mul_le_ringChoose_add_one (by omega : 1 ≤ s₁ + s₂) hsum_ub hSM
    have hM1_sub : M + 1 - (m : ℝ) ≤ 3 * ε * (m : ℝ) := by
      have hid : M + 1 - (m : ℝ) = 2 * ε * (m : ℝ) + 2 + 2 * ε := by dsimp [M]; ring
      linarith only [hid, hm_ε, hε_small]
    have hscale_one : ∀ s : ℕ, 1 ≤ s →
        Ring.choose ((s : ℝ) * (M + 1) / S) s ≤
          Real.exp (4 * ε * (s : ℝ)) * Ring.choose ((s : ℝ) * (m : ℝ) / S) s := by
      intro s hs_one
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_one
      let b_s : ℝ := (s : ℝ) * (m : ℝ) / S
      let a_s : ℝ := (s : ℝ) * (M + 1) / S
      have hbs_gap : (4 / 5) * b_s ≤ b_s - (s : ℝ) := by
        rw [show b_s - (s : ℝ) = ((s : ℝ) / S) * ((m : ℝ) - S) by dsimp [b_s]; field_simp,
          show (4 / 5) * b_s = ((s : ℝ) / S) * ((4 / 5) * (m : ℝ)) by dsimp [b_s]; ring]
        exact mul_le_mul_of_nonneg_left (by linarith only [hm_small]) (by positivity)
      have hbs_pos : 0 < b_s := by dsimp [b_s]; positivity
      have hbs_gt_s : (s : ℝ) < b_s := by linarith only [hbs_gap, hbs_pos]
      have hab_le : b_s ≤ a_s := by
        dsimp [a_s, b_s]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hs_pos.le) hS_pos.le
        dsimp [M]; nlinarith only [hε₀, hm_pos]
      refine (ringChoose_le_pow_mul_ringChoose s hbs_gt_s hab_le).trans
        (mul_le_mul_of_nonneg_right ?_ (ringChoose_nonneg (by linarith only [hbs_gt_s])))
      have hab_diff : a_s - b_s ≤ 3 * ε * b_s := by
        rw [show a_s - b_s = ((s : ℝ) / S) * (M + 1 - (m : ℝ)) by dsimp [a_s, b_s]; ring,
          show 3 * ε * b_s = ((s : ℝ) / S) * (3 * ε * (m : ℝ)) by dsimp [b_s]; ring]
        exact mul_le_mul_of_nonneg_left hM1_sub (by positivity)
      have hquot_le : (a_s - (s : ℝ)) / (b_s - (s : ℝ)) ≤ 1 + 4 * ε := by
        rw [div_le_iff₀ (sub_pos.mpr hbs_gt_s)]
        have h4 : 3 * ε * b_s ≤ 4 * ε * (b_s - (s : ℝ)) := by
          calc 3 * ε * b_s ≤ (16 / 5) * ε * b_s := by nlinarith only [hε₀, hbs_pos]
            _ = 4 * ε * ((4 / 5) * b_s) := by ring
            _ ≤ 4 * ε * (b_s - (s : ℝ)) := mul_le_mul_of_nonneg_left hbs_gap (by positivity)
        linarith only [show a_s - (s : ℝ) = (b_s - (s : ℝ)) + (a_s - b_s) by ring, hab_diff, h4]
      calc ((a_s - (s : ℝ)) / (b_s - (s : ℝ))) ^ s
          ≤ (1 + 4 * ε) ^ s := pow_le_pow_left₀
            (div_nonneg (by linarith only [hbs_gt_s, hab_le]) (by linarith only [hbs_gt_s]))
            hquot_le s
        _ ≤ (Real.exp (4 * ε)) ^ s :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * ε)]) s
        _ = Real.exp (4 * ε * (s : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    have hSM1 : S ≤ M + 1 := by linarith only [hSM]
    have hlo₁ : (s₁ : ℝ) ≤ (s₁ : ℝ) * (M + 1) / S :=
      (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hSM1])
    have hlo₂ : (s₂ : ℝ) ≤ (s₂ : ℝ) * (M + 1) / S :=
      (le_div_iff₀ hS_pos).mpr (by nlinarith only [hs₁_r, hs_r, hSM1])
    have hprod_le : ((#A₁).choose s₁ : ℝ) * ((#A₂).choose s₂ : ℝ) ≤
        Real.exp (4 * ε * S) *
          Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
          Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by
      refine hpeak.trans ?_
      refine (mul_le_mul (hscale_one s₁ hs₁) (hscale_one s₂ (hs₁.trans hs))
        (ringChoose_nonneg (by linarith only [hlo₂]))
        (mul_nonneg (Real.exp_nonneg _)
          (ringChoose_nonneg (by linarith only [hx₁_ge])))).trans_eq ?_
      calc (Real.exp (4 * ε * (s₁ : ℝ)) * Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁) *
            (Real.exp (4 * ε * (s₂ : ℝ)) * Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂)
          = (Real.exp (4 * ε * (s₁ : ℝ)) * Real.exp (4 * ε * (s₂ : ℝ))) *
              Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by ring
        _ = Real.exp (4 * ε * S) *
              Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by
            rw [← Real.exp_add]; congr 3; dsimp [S]; ring
    have hcoeff_le : 4 * (2⁻¹ : ℝ) ^ k * Real.exp (4 * ε * S) ≤
        Real.exp (-(α⁻¹ * ε * S)) := by
      have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
        have he2 := Real.exp_one_gt_two
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        nlinarith only [he2]
      have hprod_exp : 4 * (2⁻¹ : ℝ) ^ k * Real.exp (4 * ε * S) ≤
          Real.exp (2 + (-(2 / 3) * (k : ℝ)) + 4 * ε * S) := by
        calc 4 * (2⁻¹ : ℝ) ^ k * Real.exp (4 * ε * S)
            ≤ Real.exp 2 * Real.exp (-(2 / 3) * (k : ℝ)) * Real.exp (4 * ε * S) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h4_le_exp2 (half_pow_le_exp_neg_two_thirds k)
                  (by positivity) (Real.exp_nonneg _))
                (Real.exp_nonneg _)
          _ = Real.exp (2 + (-(2 / 3) * (k : ℝ)) + 4 * ε * S) := by
              rw [Real.exp_add, Real.exp_add]
      refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
      have h4α : 4 * (ε * S) ≤ 4 * (α⁻¹ * ε * S) := by
        have := mul_le_mul_of_nonneg_right h1_le_αinv (show 0 ≤ ε * S by positivity)
        linarith
      linarith only [hk, h6, h4α]
    have hbase_nn : 0 ≤ Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
        Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ :=
      mul_nonneg (ringChoose_nonneg (by linarith only [hx₁_ge]))
        (ringChoose_nonneg (by linarith only [hx₂_ge]))
    calc (#((A₁.powersetCard s₁ ×ˢ A₂.powersetCard s₂).filter
            (fun X ↦ k ≤ #(X.1 \ P₁) ∨ k ≤ #(X.2 \ P₂))) : ℝ)
        ≤ 4 * (2⁻¹ : ℝ) ^ k * (((#A₁).choose s₁ : ℝ) * ((#A₂).choose s₂ : ℝ)) := hunion_le
      _ ≤ 4 * (2⁻¹ : ℝ) ^ k *
            (Real.exp (4 * ε * S) *
              Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (4 * (2⁻¹ : ℝ) ^ k * Real.exp (4 * ε * S)) *
            (Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂) := by ring
      _ ≤ Real.exp (-(α⁻¹ * ε * S)) *
            (Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
              Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂) :=
          mul_le_mul_of_nonneg_right hcoeff_le hbase_nn
      _ = Real.exp (-(α⁻¹ * ε * S)) *
            Ring.choose ((s₁ : ℝ) * (m : ℝ) / S) s₁ *
            Ring.choose ((s₂ : ℝ) * (m : ℝ) / S) s₂ := by ring

end Papers.arxiv_2108_06253

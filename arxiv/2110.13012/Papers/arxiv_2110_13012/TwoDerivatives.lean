module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiruk Lahiri, Ilan Newman, Nithin Varma,
   "Parameterized Convexity Testing", arXiv:2110.13012, https://arxiv.org/abs/2110.13012.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13012.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Adaptive Convexity Tester for Functions with ≤ 2 Discrete Derivatives

This module formalizes Section 3 (excluding Subsection 3.1) and Theorem 1.1 of Abhiruk Lahiri,
Ilan Newman, and Nithin Varma, *Parameterized Convexity Testing* (`arXiv:2110.13012`).

## Main definitions

* `twoPiecewiseLinear`: the canonical 2-slope piecewise linear convex function `f_{a, r₁, j, r₂}`
  from Observation 3.1 (`obs:0.2`).
* `adaptiveTwoDerivAlgo`: deterministic adaptive 5-query convexity decider (`alg:determine-test`).

## Main results

* `convex_two_derivs_eq_twoPiecewiseLinear`: Observation 3.1 (`obs:0.2`, `main.tex:176-183`).
* `lemma_adaptive_two_derivs`, `thm_convexity_2_deriv_test_adaptive`: Lemma 3.3 and Theorem 1.1
  (`thm:convexity-2-deriv-test-adaptive`, `main.tex:86-88, 236-240`).
* `remark_intersection_counterexample`, `exists_intersection_of_distinct_endpoint_derivs`,
  `exists_intersection_of_endpoint_convex`: counterexample and sharp repairs for Remark 3.2
  (`main.tex:233`).
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Observation 3.1: Structure of Convex Functions with ≤ 2 Discrete Derivatives -/

/-- The canonical two-slope piecewise linear function `f_{a, r₁, j, r₂}` on `Fin n`
(`obs:0.2`, `main.tex:179-182`). -/
def twoPiecewiseLinear (n : ℕ) (a r₁ : ℝ) (j : Fin n) (r₂ : ℝ) (i : Fin n) : ℝ :=
  if i.val ≤ j.val then a + r₁ * (i.val : ℝ)
  else a + r₁ * (j.val : ℝ) + r₂ * ((i.val : ℝ) - j.val)

/-- Evaluation formula for `twoPiecewiseLinear`. -/
theorem twoPiecewiseLinear_apply (n : ℕ) (a r₁ : ℝ) (j : Fin n) (r₂ : ℝ) (i : Fin n) :
    twoPiecewiseLinear n a r₁ j r₂ i =
      if i.val ≤ j.val then a + r₁ * (i.val : ℝ)
      else a + r₁ * (j.val : ℝ) + r₂ * ((i.val : ℝ) - j.val) := by
  rw [twoPiecewiseLinear]

/-- Evaluation of `twoPiecewiseLinear` on the left piece `i.val ≤ j.val`. -/
theorem twoPiecewiseLinear_of_le {n : ℕ} (a r₁ : ℝ) {j : Fin n} (r₂ : ℝ) {i : Fin n}
    (h : i.val ≤ j.val) :
    twoPiecewiseLinear n a r₁ j r₂ i = a + r₁ * (i.val : ℝ) := by
  rw [twoPiecewiseLinear_apply, ite_eq_left h]

/-- Evaluation of `twoPiecewiseLinear` on the right piece `j.val < i.val`. -/
theorem twoPiecewiseLinear_of_gt {n : ℕ} (a r₁ : ℝ) {j : Fin n} (r₂ : ℝ) {i : Fin n}
    (h : j.val < i.val) :
    twoPiecewiseLinear n a r₁ j r₂ i =
      a + r₁ * (j.val : ℝ) + r₂ * ((i.val : ℝ) - j.val) := by
  rw [twoPiecewiseLinear_apply, ite_eq_right (not_le.mpr h)]

/-- `twoPiecewiseLinear n a r₁ j r₂` is convex whenever `r₁ ≤ r₂`. -/
theorem isConvex_twoPiecewiseLinear {n : ℕ} (a r₁ : ℝ) (j : Fin n) (r₂ : ℝ) (hr : r₁ ≤ r₂) :
    IsConvex (twoPiecewiseLinear n a r₁ j r₂) := by
  rw [isConvex_iff_monotone_discreteDeriv]
  have hderiv : ∀ k : Fin (n - 1),
      discreteDeriv (twoPiecewiseLinear n a r₁ j r₂) k = if k.val < j.val then r₁ else r₂ := by
    intro k
    rw [discreteDeriv_apply]
    simp only [twoPiecewiseLinear]
    by_cases hk : k.val < j.val
    · have h1 : k.val + 1 ≤ j.val := hk
      have h2 : k.val ≤ j.val := le_of_lt hk
      simp only [h1, h2, hk, ↓reduceIte]
      push_cast; ring
    · by_cases hkeq : k.val = j.val
      · have h1 : ¬ (k.val + 1 ≤ j.val) := by omega
        have h2 : k.val ≤ j.val := by omega
        simp only [h1, h2, hk, ↓reduceIte]
        have hcast : (k.val : ℝ) = (j.val : ℝ) := by exact_mod_cast hkeq
        push_cast; rw [hcast]; ring
      · have h1 : ¬ (k.val + 1 ≤ j.val) := by omega
        have h2 : ¬ (k.val ≤ j.val) := by omega
        simp only [h1, h2, hk, ↓reduceIte]
        push_cast; ring
  intro i k hik
  rw [hderiv i, hderiv k]
  split_ifs with h1 h2
  · exact le_rfl
  · exact hr
  · omega
  · exact le_rfl

/-- **Observation 3.1** (`obs:0.2`, `main.tex:176-183`): Every convex function `f : Fin n → ℝ`
(`n ≥ 1`) with at most `2` distinct discrete derivatives has the form
`twoPiecewiseLinear n a r₁ j r₂` for some `a`, `r₁ < r₂`, and `j : Fin n`. -/
theorem convex_two_derivs_eq_twoPiecewiseLinear {n : ℕ} (hn : 1 ≤ n) {f : Fin n → ℝ}
    (hcv : IsConvex f) (h2 : HasAtMostDerivs f 2) :
    ∃ (a r₁ r₂ : ℝ) (j : Fin n), r₁ < r₂ ∧ f = twoPiecewiseLinear n a r₁ j r₂ := by
  classical
  have hmono : Monotone (discreteDeriv f) := isConvex_iff_monotone_discreteDeriv.mp hcv
  by_cases hn2 : n ≤ 1
  · refine ⟨f ⟨0, by omega⟩, 0, 1, ⟨0, by omega⟩, by norm_num, ?_⟩
    funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    simp [twoPiecewiseLinear]
  · let r₁ := discreteDeriv f ⟨0, by omega⟩
    let r₂ := discreteDeriv f ⟨n - 2, by omega⟩
    have hr12 : r₁ ≤ r₂ := hmono (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ ⟨n - 2, by omega⟩ by
      change 0 ≤ n - 2; omega)
    rcases eq_or_lt_of_le hr12 with heq | hlt
    · have hall : ∀ k : Fin (n - 1), discreteDeriv f k = r₁ := by
        intro k
        have hlo : r₁ ≤ discreteDeriv f k :=
          hmono (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ k from Nat.zero_le k.val)
        have hhi : discreteDeriv f k ≤ r₂ :=
          hmono (show k ≤ ⟨n - 2, by omega⟩ by change k.val ≤ n - 2; omega)
        linarith
      refine ⟨f ⟨0, by omega⟩, r₁, r₁ + 1, ⟨n - 1, by omega⟩, by linarith, ?_⟩
      funext i
      have hle : i.val ≤ n - 1 := by omega
      simp only [twoPiecewiseLinear, hle, ↓reduceIte]
      have htel := sub_eq_sum_discreteDeriv f (show (⟨0, by omega⟩ : Fin n) ≤ i from Nat.zero_le _)
      have hcard : (Finset.univ.filter (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < i.val)).card =
          i.val := by
        simpa only [Nat.sub_zero] using card_filter_Ico_fin (m := n - 1) (a := 0) (b := i.val)
          (by omega)
      have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < i.val),
          discreteDeriv f k = r₁ * (i.val : ℝ) := by
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < i.val),
                discreteDeriv f k
            = ∑ _k ∈ Finset.univ.filter (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < i.val), r₁ :=
              sum_congr rfl fun k _ => hall k
          _ = (i.val : ℝ) * r₁ := by rw [sum_const, hcard, nsmul_eq_mul]
          _ = r₁ * (i.val : ℝ) := mul_comm _ _
      linarith
    · have hvals : ∀ k : Fin (n - 1), discreteDeriv f k = r₁ ∨ discreteDeriv f k = r₂ := by
        intro k
        have hsub : ({r₁, r₂} : Finset ℝ) ⊆ Finset.univ.image (discreteDeriv f) := by
          intro v hv
          rcases mem_insert.mp hv with rfl | hv2
          · exact mem_image_of_mem _ (mem_univ _)
          · rw [mem_singleton.mp hv2]
            exact mem_image_of_mem _ (mem_univ _)
        have hcard2 : ({r₁, r₂} : Finset ℝ).card = 2 := card_pair (ne_of_lt hlt)
        have heq_img : ({r₁, r₂} : Finset ℝ) = Finset.univ.image (discreteDeriv f) :=
          eq_of_subset_of_card_le hsub (by
            rw [hcard2, ← numDiscreteDerivs_eq_card_image]
            exact hasAtMostDerivs_iff.mp h2)
        have hmem : discreteDeriv f k ∈ ({r₁, r₂} : Finset ℝ) := by
          rw [heq_img]; exact mem_image_of_mem _ (mem_univ k)
        simpa only [mem_insert, mem_singleton] using hmem
      let S1 := Finset.univ.filter (fun k : Fin (n - 1) => discreteDeriv f k = r₁)
      have hS1_le : S1.card ≤ n - 1 := by
        simpa using card_filter_le (Finset.univ : Finset (Fin (n - 1))) _
      let j : Fin n := ⟨S1.card, by omega⟩
      have hderiv_split : ∀ k : Fin (n - 1),
          discreteDeriv f k = if k.val < j.val then r₁ else r₂ := by
        have hS1_eq : S1 = Finset.univ.filter (fun k : Fin (n - 1) => k.val < S1.card) := by
          apply eq_of_subset_of_card_le
          · intro k hk
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            by_contra hge
            push Not at hge
            have hinit : Finset.univ.filter (fun m : Fin (n - 1) => m.val < k.val + 1) ⊆ S1 := by
              intro m hm
              rw [mem_filter]
              refine ⟨mem_univ _, ?_⟩
              have hle : m ≤ k := Nat.lt_succ_iff.mp (mem_filter.mp hm).2
              have hm1 := hmono hle
              have hk1 : discreteDeriv f k = r₁ := (mem_filter.mp hk).2
              rcases hvals m with hmr | hmr
              · exact hmr
              · linarith
            have := card_le_card hinit
            rw [card_filter_lt_fin (by omega)] at this
            omega
          · rw [card_filter_lt_fin hS1_le]
        intro k
        by_cases hk : k.val < j.val
        · have hkS : k ∈ S1 := by rw [hS1_eq, mem_filter]; exact ⟨mem_univ _, hk⟩
          simp only [hk, ↓reduceIte]
          exact (mem_filter.mp hkS).2
        · have hkS : k ∉ S1 := by
            rw [hS1_eq, mem_filter]
            intro h; exact hk h.2
          simp only [hk, ↓reduceIte]
          rcases hvals k with h1 | h2
          · exact absurd (mem_filter.mpr ⟨mem_univ k, h1⟩) hkS
          · exact h2
      refine ⟨f ⟨0, by omega⟩, r₁, r₂, j, hlt, ?_⟩
      funext i
      have heq_at : ∀ m : ℕ, ∀ (hm : m < n),
          f ⟨m, hm⟩ = twoPiecewiseLinear n (f ⟨0, by omega⟩) r₁ j r₂ ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero => intro hm; simp [twoPiecewiseLinear]
        | succ m ih =>
          intro hm
          have hstep : f ⟨m + 1, hm⟩ - f ⟨m, by omega⟩ = discreteDeriv f ⟨m, by omega⟩ :=
            (discreteDeriv_apply f ⟨m, by omega⟩).symm
          rw [hderiv_split ⟨m, by omega⟩] at hstep
          have hprev := ih (by omega)
          simp only [twoPiecewiseLinear] at hprev ⊢
          by_cases hmj : m < j.val
          · have h1 : m + 1 ≤ j.val := hmj
            have h2 : m ≤ j.val := le_of_lt hmj
            simp only [h1, h2, hmj, ↓reduceIte] at hstep hprev ⊢
            push_cast; linarith
          · by_cases hmeq : m = j.val
            · have h1 : ¬ (m + 1 ≤ j.val) := by omega
              have h2 : m ≤ j.val := by omega
              simp only [h1, h2, hmj, ↓reduceIte] at hstep hprev ⊢
              have hcast : (m : ℝ) = (j.val : ℝ) := by exact_mod_cast hmeq
              push_cast; rw [hcast] at hprev ⊢; linarith
            · have h1 : ¬ (m + 1 ≤ j.val) := by omega
              have h2 : ¬ (m ≤ j.val) := by omega
              simp only [h1, h2, hmj, ↓reduceIte] at hstep hprev ⊢
              push_cast; linarith
      exact heq_at i.val i.isLt

/-! ### Shared Helper Lemmas for Functions with ≤ 2 Distinct Discrete Derivatives -/

/-- If `f` has at most `2` distinct discrete derivatives and `r₁ ≠ r₂` both appear as discrete
derivatives of `f`, then every discrete derivative of `f` equals either `r₁` or `r₂`. -/
theorem discreteDeriv_mem_pair {n : ℕ} {f : Fin n → ℝ} (h2 : HasAtMostDerivs f 2)
    {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂)
    (h1 : ∃ i : Fin (n - 1), discreteDeriv f i = r₁)
    (h2' : ∃ j : Fin (n - 1), discreteDeriv f j = r₂) (k : Fin (n - 1)) :
    discreteDeriv f k = r₁ ∨ discreteDeriv f k = r₂ := by
  classical
  have hsub : ({r₁, r₂} : Finset ℝ) ⊆ Finset.univ.image (discreteDeriv f) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv2
    · obtain ⟨i, rfl⟩ := h1; exact mem_image_of_mem _ (mem_univ i)
    · rw [mem_singleton.mp hv2]
      obtain ⟨j, rfl⟩ := h2'; exact mem_image_of_mem _ (mem_univ j)
  have heq : ({r₁, r₂} : Finset ℝ) = Finset.univ.image (discreteDeriv f) :=
    eq_of_subset_of_card_le hsub (by
      rw [card_pair hne, ← numDiscreteDerivs_eq_card_image]
      exact hasAtMostDerivs_iff.mp h2)
  have hmem : discreteDeriv f k ∈ ({r₁, r₂} : Finset ℝ) := by
    rw [heq]; exact mem_image_of_mem _ (mem_univ k)
  simpa only [mem_insert, mem_singleton] using hmem

/-- If every discrete derivative of `f` on `[a, b)` is `≥ r₁` and `f b - f a = r₁ * (b - a)`,
then every discrete derivative on `[a, b)` equals `r₁`. -/
theorem discreteDeriv_eq_of_sum_eq_lower {n : ℕ} {f : Fin n → ℝ} {a b : Fin n}
    (hab : a ≤ b) {r₁ : ℝ}
    (hge : ∀ k : Fin (n - 1), a.val ≤ k.val → k.val < b.val → r₁ ≤ discreteDeriv f k)
    (hsum : f b - f a = r₁ * ((b.val : ℝ) - a.val)) :
    ∀ k : Fin (n - 1), a.val ≤ k.val → k.val < b.val → discreteDeriv f k = r₁ := by
  let S := Finset.univ.filter (fun k : Fin (n - 1) => a.val ≤ k.val ∧ k.val < b.val)
  have hcard : S.card = b.val - a.val := card_filter_Ico_fin (by omega)
  have htel := sub_eq_sum_discreteDeriv f hab
  have hconst : ∑ _k ∈ S, r₁ = r₁ * ((b.val : ℝ) - a.val) := by
    rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hab, mul_comm]
  have hzero : ∑ k ∈ S, (discreteDeriv f k - r₁) = 0 := by
    rw [sum_sub_distrib, hconst, ← htel, hsum, sub_self]
  intro k hka hkb
  have hkS : k ∈ S := mem_filter.mpr ⟨mem_univ _, hka, hkb⟩
  have hnonneg : ∀ m ∈ S, 0 ≤ discreteDeriv f m - r₁ := fun m hm =>
    sub_nonneg.mpr (hge m (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2)
  have hmk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero k hkS
  linarith

/-- Symmetric version: if every discrete derivative on `[a, b)` is `≤ r₂` and
`f b - f a = r₂ * (b - a)`, then every discrete derivative on `[a, b)` equals `r₂`. -/
theorem discreteDeriv_eq_of_sum_eq_upper {n : ℕ} {f : Fin n → ℝ} {a b : Fin n}
    (hab : a ≤ b) {r₂ : ℝ}
    (hle : ∀ k : Fin (n - 1), a.val ≤ k.val → k.val < b.val → discreteDeriv f k ≤ r₂)
    (hsum : f b - f a = r₂ * ((b.val : ℝ) - a.val)) :
    ∀ k : Fin (n - 1), a.val ≤ k.val → k.val < b.val → discreteDeriv f k = r₂ := by
  let S := Finset.univ.filter (fun k : Fin (n - 1) => a.val ≤ k.val ∧ k.val < b.val)
  have hcard : S.card = b.val - a.val := card_filter_Ico_fin (by omega)
  have htel := sub_eq_sum_discreteDeriv f hab
  have hconst : ∑ _k ∈ S, r₂ = r₂ * ((b.val : ℝ) - a.val) := by
    rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hab, mul_comm]
  have hzero : ∑ k ∈ S, (r₂ - discreteDeriv f k) = 0 := by
    rw [sum_sub_distrib, hconst, ← htel, hsum, sub_self]
  intro k hka hkb
  have hkS : k ∈ S := mem_filter.mpr ⟨mem_univ _, hka, hkb⟩
  have hnonneg : ∀ m ∈ S, 0 ≤ r₂ - discreteDeriv f m := fun m hm =>
    sub_nonneg.mpr (hle m (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2)
  have hmk := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero k hkS
  linarith

/-- If `f` has at most `2` distinct discrete derivatives, `r = Δ_f(0)`, and
`f(n - 1) - f(0) = r * (n - 1)`, then every discrete derivative of `f` equals `r`, so `f` is
convex. -/
theorem isConvex_of_two_derivs_eq_slope_sum {n : ℕ} (hn : 2 ≤ n) {f : Fin n → ℝ}
    (h2 : HasAtMostDerivs f 2)
    (hsum : f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ =
      discreteDeriv f ⟨0, by omega⟩ * ((n - 1 : ℕ) : ℝ)) : IsConvex f := by
  classical
  let r := discreteDeriv f ⟨0, by omega⟩
  by_cases hall : ∀ k : Fin (n - 1), discreteDeriv f k = r
  · rw [isConvex_iff_monotone_discreteDeriv]
    intro i j _; rw [hall i, hall j]
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    let r' := discreteDeriv f k₀
    have hvals := discreteDeriv_mem_pair h2 (Ne.symm hk₀) ⟨⟨0, by omega⟩, rfl⟩ ⟨k₀, rfl⟩
    let S' := Finset.univ.filter (fun k : Fin (n - 1) => discreteDeriv f k = r')
    have hS'_pos : 0 < S'.card := Finset.card_pos.mpr ⟨k₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have htel := sub_eq_sum_discreteDeriv f (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from
      Nat.zero_le _)
    have hall_filt : Finset.univ.filter
        (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < n - 1) = Finset.univ := by
      ext k; simp
    rw [hall_filt] at htel
    have hsplit : ∑ k : Fin (n - 1), discreteDeriv f k =
        (∑ k ∈ S', discreteDeriv f k) + (∑ k ∈ Finset.univ \ S', discreteDeriv f k) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S')]
    have h1 : ∑ k ∈ S', discreteDeriv f k = (S'.card : ℝ) * r' := by
      calc ∑ k ∈ S', discreteDeriv f k = ∑ _k ∈ S', r' :=
            sum_congr rfl fun k hk => (mem_filter.mp hk).2
        _ = (S'.card : ℝ) * r' := by rw [sum_const, nsmul_eq_mul]
    have h2s : ∑ k ∈ Finset.univ \ S', discreteDeriv f k =
        (((n - 1) - S'.card : ℕ) : ℝ) * r := by
      have hcard_c : (Finset.univ \ S').card = (n - 1) - S'.card := by
        rw [card_sdiff_of_subset (subset_univ S'), card_univ, Fintype.card_fin]
      calc ∑ k ∈ Finset.univ \ S', discreteDeriv f k = ∑ _k ∈ Finset.univ \ S', r := by
            refine sum_congr rfl fun k hk => ?_
            have hk' : k ∉ S' := (mem_sdiff.mp hk).2
            rcases hvals k with hr | hr'
            · exact hr
            · exact absurd (mem_filter.mpr ⟨mem_univ k, hr'⟩) hk'
        _ = (((n - 1) - S'.card : ℕ) : ℝ) * r := by rw [sum_const, hcard_c, nsmul_eq_mul]
    have hS'_le : S'.card ≤ n - 1 := by
      simpa using card_filter_le (Finset.univ : Finset (Fin (n - 1))) _
    rw [hsplit, h1, h2s, Nat.cast_sub hS'_le] at htel
    have hmul : (S'.card : ℝ) * (r' - r) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hcard0 | hrr'
    · have : S'.card = 0 := Nat.cast_eq_zero.mp hcard0
      omega
    · exact absurd (sub_eq_zero.mp hrr') hk₀

/-! ### Algorithm 1 (`alg:determine-test`), Lemma 3.3, Remark 3.2, and Theorem 1.1 -/

/-- **Algorithm 1** (`alg:determine-test`, `main.tex:206-217`): deterministic adaptive algorithm
making at most `5` queries to decide convexity of functions with at most `2` distinct discrete
derivatives. -/
noncomputable def adaptiveTwoDerivAlgo (n : ℕ) : DetAlgo n :=
  if h2 : n ≤ 2 then
    pure true
  else if h3 : n = 3 then do
    let v0 ← Cslib.OracleComp.query (spec := funcSpec n) ⟨0, by omega⟩
    let v1 ← Cslib.OracleComp.query (spec := funcSpec n) ⟨1, by omega⟩
    let v2 ← Cslib.OracleComp.query (spec := funcSpec n) ⟨2, by omega⟩
    pure (decide (v1 - v0 ≤ v2 - v1))
  else do
    let v0 ← Cslib.OracleComp.query (spec := funcSpec n) ⟨0, by omega⟩
    let v1 ← Cslib.OracleComp.query (spec := funcSpec n) ⟨1, by omega⟩
    let vm ← Cslib.OracleComp.query (spec := funcSpec n) ⟨n - 2, by omega⟩
    let vn ← Cslib.OracleComp.query (spec := funcSpec n) ⟨n - 1, by omega⟩
    let r₁ := v1 - v0
    let r₂ := vn - vm
    if r₁ * ((n - 3 : ℕ) : ℝ) ≤ vm - v1 ∧ vm - v1 ≤ r₂ * ((n - 3 : ℕ) : ℝ) then
      if r₁ = r₂ then
        pure true
      else
        let k : ℕ := Int.toNat ⌊(vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂)⌋
        if hk : k < n then
          let f1k := v0 + r₁ * (k : ℝ)
          let f2k := vn - r₂ * (((n - 1 : ℕ) : ℝ) - (k : ℝ))
          if f1k = f2k then do
            let vk ← Cslib.OracleComp.query (spec := funcSpec n) ⟨k, hk⟩
            pure (decide (vk = f1k))
          else
            pure false
        else
          pure false
    else
      pure false

/-- `adaptiveTwoDerivAlgo n` makes at most `5` adaptive queries on every input. -/
theorem isQueryBounded_adaptiveTwoDerivAlgo (n : ℕ) :
    (adaptiveTwoDerivAlgo n).IsQueryBounded 5 := by
  unfold adaptiveTwoDerivAlgo
  split_ifs with h2 h3
  · exact .pure _ _
  · refine ((Cslib.OracleComp.IsCostBounded.query _).bind fun _ =>
      (Cslib.OracleComp.IsCostBounded.query _).bind fun _ =>
        (Cslib.OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  · refine ((Cslib.OracleComp.IsCostBounded.query _).bind fun _ =>
      (Cslib.OracleComp.IsCostBounded.query _).bind fun _ =>
        (Cslib.OracleComp.IsCostBounded.query _).bind fun _ =>
          (Cslib.OracleComp.IsCostBounded.query _).bind (m := 1) fun _ => ?_).mono (by omega)
    dsimp only
    split_ifs
    · exact .pure _ 1
    · exact ((Cslib.OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
    · exact .pure _ 1
    · exact .pure _ 1
    · exact .pure _ 1

/-- **Lemma 3.3** (`main.tex:236-240`): `adaptiveTwoDerivAlgo n` is a deterministic `5`-query
exact convexity decider for functions on `Fin n` having at most `2` distinct discrete
derivatives. -/
theorem lemma_adaptive_two_derivs (n : ℕ) :
    IsDetConvexityDecider (adaptiveTwoDerivAlgo n) 2 5 where
  queryBounded := isQueryBounded_adaptiveTwoDerivAlgo n
  decides f hf2 := by
    classical
    unfold adaptiveTwoDerivAlgo
    split_ifs with h2 h3
    · simp only [detEval_pure, true_iff]
      rw [isConvex_iff_mul]
      intro x y z hxy hyz
      have : x.val < y.val := hxy
      have : y.val < z.val := hyz
      omega
    · simp only [detEval_query_bind, detEval_pure, decide_eq_true_eq,
        isConvex_iff_monotone_discreteDeriv]
      constructor
      · intro h i j hij
        have hi : i.val = 0 ∨ i.val = 1 := by omega
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
        · have : i = j := Fin.ext (by omega); subst this; exact le_rfl
        · have h0lt : 0 < n - 1 := by omega
          have h1lt : 1 < n - 1 := by omega
          have hi' : i = ⟨0, h0lt⟩ := Fin.ext hi0
          have hj' : j = ⟨1, h1lt⟩ := Fin.ext hj1
          rw [hi', hj', discreteDeriv_apply, discreteDeriv_apply]
          exact h
        · exfalso; change i.val ≤ j.val at hij; omega
        · have : i = j := Fin.ext (by omega); subst this; exact le_rfl
      · intro hmono
        have hstep := hmono (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ ⟨1, by omega⟩ by
          change 0 ≤ 1; omega)
        rw [discreteDeriv_apply, discreteDeriv_apply] at hstep
        exact hstep
    · have hn4 : 4 ≤ n := by omega
      simp only [detEval_query_bind]
      set v0 := f ⟨0, by omega⟩
      set v1 := f ⟨1, by omega⟩
      set vm := f ⟨n - 2, by omega⟩
      set vn := f ⟨n - 1, by omega⟩
      set r₁ := v1 - v0
      set r₂ := vn - vm
      have hr1_eq : r₁ = discreteDeriv f ⟨0, by omega⟩ := by
        rw [discreteDeriv_apply]
      have hr2_eq : r₂ = discreteDeriv f ⟨n - 2, by omega⟩ := by
        rw [discreteDeriv_apply]
        dsimp only [r₂, vn, vm]
        congr 2; apply Fin.ext; dsimp; omega
      have hpos3 : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 3)
      by_cases hmid : r₁ * ((n - 3 : ℕ) : ℝ) ≤ vm - v1 ∧ vm - v1 ≤ r₂ * ((n - 3 : ℕ) : ℝ)
      · rw [ite_eq_left hmid]
        by_cases hEq : r₁ = r₂
        · simp only [ite_eq_left hEq, detEval_pure, true_iff]
          have hvm : vm - v1 = r₁ * ((n - 3 : ℕ) : ℝ) := le_antisymm (hEq ▸ hmid.2) hmid.1
          have hsum : vn - v0 = r₁ * ((n - 1 : ℕ) : ℝ) := by
            have hcast : ((n - 1 : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) + 2 := by
              have : n - 1 = (n - 3) + 2 := by omega
              rw [this]; push_cast; ring
            rw [hcast]
            linarith
          exact isConvex_of_two_derivs_eq_slope_sum (by omega) hf2 (by rw [← hr1_eq]; exact hsum)
        · rw [ite_eq_right hEq]
          have hr12_lt : r₁ < r₂ := by
            have : r₁ * ((n - 3 : ℕ) : ℝ) ≤ r₂ * ((n - 3 : ℕ) : ℝ) := hmid.1.trans hmid.2
            exact lt_of_le_of_ne (le_of_mul_le_mul_right this hpos3) hEq
          have hvals := discreteDeriv_mem_pair hf2 hEq
            ⟨⟨0, by omega⟩, hr1_eq.symm⟩ ⟨⟨n - 2, by omega⟩, hr2_eq.symm⟩
          let S1 := Finset.univ.filter (fun i : Fin (n - 1) => discreteDeriv f i = r₁)
          have hS1_lt : S1.card < n - 1 := by
            have hmem : (⟨n - 2, by omega⟩ : Fin (n - 1)) ∈ Finset.univ \ S1 := by
              rw [mem_sdiff, mem_filter]
              refine ⟨mem_univ _, fun h => hEq (hr2_eq.trans h.2).symm⟩
            have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
            rw [card_sdiff_of_subset (subset_univ S1), card_univ, Fintype.card_fin] at hpos
            omega
          have htel := sub_eq_sum_discreteDeriv f
            (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from Nat.zero_le _)
          have hall_filt : Finset.univ.filter
              (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < n - 1) = Finset.univ := by
            ext i; simp
          rw [hall_filt] at htel
          have hsplit : ∑ i : Fin (n - 1), discreteDeriv f i =
              (∑ i ∈ S1, discreteDeriv f i) + (∑ i ∈ Finset.univ \ S1, discreteDeriv f i) := by
            rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S1)]
          have hs1 : ∑ i ∈ S1, discreteDeriv f i = (S1.card : ℝ) * r₁ := by
            calc ∑ i ∈ S1, discreteDeriv f i = ∑ _i ∈ S1, r₁ :=
                  sum_congr rfl fun i hi => (mem_filter.mp hi).2
              _ = (S1.card : ℝ) * r₁ := by rw [sum_const, nsmul_eq_mul]
          have hs2 : ∑ i ∈ Finset.univ \ S1, discreteDeriv f i =
              (((n - 1) - S1.card : ℕ) : ℝ) * r₂ := by
            have hcard_c : (Finset.univ \ S1).card = (n - 1) - S1.card := by
              rw [card_sdiff_of_subset (subset_univ S1), card_univ, Fintype.card_fin]
            calc ∑ i ∈ Finset.univ \ S1, discreteDeriv f i = ∑ _i ∈ Finset.univ \ S1, r₂ := by
                  refine sum_congr rfl fun i hi => ?_
                  rcases hvals i with h1 | h2'
                  · exact absurd (mem_filter.mpr ⟨mem_univ i, h1⟩) (mem_sdiff.mp hi).2
                  · exact h2'
              _ = (((n - 1) - S1.card : ℕ) : ℝ) * r₂ := by rw [sum_const, hcard_c, nsmul_eq_mul]
          have hvn_v0 : vn - v0 = (S1.card : ℝ) * r₁ + (((n - 1 : ℕ) : ℝ) - S1.card) * r₂ := by
            rw [htel, hsplit, hs1, hs2, Nat.cast_sub (le_of_lt hS1_lt)]
          have hdiv : (vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂) = (S1.card : ℝ) := by
            rw [div_eq_iff (sub_ne_zero.mpr hEq)]; linarith
          have hk_eq : Int.toNat ⌊(vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂)⌋ = S1.card := by
            rw [hdiv, Int.floor_natCast, Int.toNat_natCast]
          have hk_lt : Int.toNat ⌊(vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂)⌋ < n := by
            rw [hk_eq]; omega
          have hf12 : v0 + r₁ * ((S1.card : ℕ) : ℝ) =
              vn - r₂ * (((n - 1 : ℕ) : ℝ) - ((S1.card : ℕ) : ℝ)) := by linarith
          rw [dite_eq_left_of_eq_true (eq_true hk_lt)]
          have hf12' : v0 + r₁ * ((Int.toNat
              ⌊(vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂)⌋ : ℕ) : ℝ) =
              vn - r₂ * (((n - 1 : ℕ) : ℝ) - ((Int.toNat
                ⌊(vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂)⌋ : ℕ) : ℝ)) := by
            rw [hk_eq]; exact hf12
          rw [ite_eq_left hf12']
          simp only [detEval_query_bind, detEval_pure, decide_eq_true_eq]
          have hfin_eq : (⟨Int.toNat ⌊(vn - v0 - ((n - 1 : ℕ) : ℝ) * r₂) / (r₁ - r₂)⌋,
              hk_lt⟩ : Fin n) = ⟨S1.card, by omega⟩ := Fin.ext hk_eq
          rw [hfin_eq, hk_eq]
          constructor
          · intro hfk
            have hall_left : ∀ i : Fin (n - 1), 0 ≤ i.val → i.val < S1.card →
                discreteDeriv f i = r₁ :=
              discreteDeriv_eq_of_sum_eq_lower
                (show (⟨0, by omega⟩ : Fin n) ≤ ⟨S1.card, by omega⟩ from Nat.zero_le _)
                (fun i _ _ => by rcases hvals i with h1 | h2' <;> linarith)
                (by simp only [Nat.cast_zero, sub_zero]; linarith)
            have hall_right : ∀ i : Fin (n - 1), S1.card ≤ i.val → i.val < n - 1 →
                discreteDeriv f i = r₂ :=
              discreteDeriv_eq_of_sum_eq_upper
                (show (⟨S1.card, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
                  change S1.card ≤ n - 1; omega)
                (fun i _ _ => by rcases hvals i with h1 | h2' <;> linarith)
                (by linarith)
            rw [isConvex_iff_monotone_discreteDeriv]
            intro i j hij
            by_cases hi : i.val < S1.card
            · by_cases hj : j.val < S1.card
              · rw [hall_left i (Nat.zero_le _) hi, hall_left j (Nat.zero_le _) hj]
              · rw [hall_left i (Nat.zero_le _) hi, hall_right j (by omega) j.isLt]
                exact le_of_lt hr12_lt
            · have hj : S1.card ≤ j.val := by change i.val ≤ j.val at hij; omega
              rw [hall_right i (by omega) i.isLt, hall_right j hj j.isLt]
          · intro hcv
            have hmono := isConvex_iff_monotone_discreteDeriv.mp hcv
            have hS1_init : ∀ i : Fin (n - 1), i.val < S1.card → discreteDeriv f i = r₁ := by
              intro i hi
              by_contra hne
              have hi_r2 : discreteDeriv f i = r₂ := (hvals i).resolve_left hne
              have hsub : S1 ⊆ Finset.univ.filter (fun m : Fin (n - 1) => m.val < i.val) := by
                intro m hm
                rw [mem_filter]
                refine ⟨mem_univ _, ?_⟩
                by_contra hge
                push Not at hge
                have := hmono (show i ≤ m from hge)
                have hm1 : discreteDeriv f m = r₁ := (mem_filter.mp hm).2
                linarith
              have := card_le_card hsub
              rw [card_filter_lt_fin (by omega)] at this
              omega
            have htel_k := sub_eq_sum_discreteDeriv f
              (show (⟨0, by omega⟩ : Fin n) ≤ ⟨S1.card, by omega⟩ from Nat.zero_le _)
            have hcard_k : (Finset.univ.filter
                (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < S1.card)).card = S1.card := by
              simpa only [Nat.sub_zero] using card_filter_Ico_fin (m := n - 1) (a := 0)
                (b := S1.card) (by omega)
            have hsum_k : ∑ i ∈ Finset.univ.filter
                (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < S1.card), discreteDeriv f i =
                r₁ * (S1.card : ℝ) := by
              calc ∑ i ∈ Finset.univ.filter
                      (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < S1.card), discreteDeriv f i
                  = ∑ _i ∈ Finset.univ.filter
                      (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < S1.card), r₁ :=
                    sum_congr rfl fun i hi => hS1_init i (mem_filter.mp hi).2.2
                _ = (S1.card : ℝ) * r₁ := by rw [sum_const, hcard_k, nsmul_eq_mul]
                _ = r₁ * (S1.card : ℝ) := mul_comm _ _
            linarith
      · rw [ite_eq_right hmid, detEval_pure]
        simp only [Bool.false_eq_true, false_iff]
        intro hcv
        apply hmid
        have h1 := isConvex_iff_mul.mp hcv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 2, by omega⟩
          (by change 0 < 1; omega) (by change 1 < n - 2; omega)
        have h2' := isConvex_iff_mul.mp hcv ⟨1, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
          (by change 1 < n - 2; omega) (by change n - 2 < n - 1; omega)
        have hc1 : ((n - 2 : ℕ) : ℝ) - (1 : ℕ) = ((n - 3 : ℕ) : ℝ) := by
          have : n - 2 = (n - 3) + 1 := by omega
          rw [this]; push_cast; ring
        have hc2 : ((n - 1 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) = 1 := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this]; push_cast; ring
        have hc0 : ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1 := by push_cast; ring
        simp only [hc1, hc2, hc0, mul_one] at h1 h2'
        exact ⟨h1, h2'⟩

/-- **Theorem 1.1** (`thm:convexity-2-deriv-test-adaptive`, `main.tex:86-88`): There exists a
deterministic adaptive algorithm making at most `5` queries that exactly decides convexity of any
function `f : Fin n → ℝ` having at most `2` distinct discrete derivatives. -/
theorem thm_convexity_2_deriv_test_adaptive (n : ℕ) :
    ∃ A : DetAlgo n, IsDetConvexityDecider A 2 5 :=
  ⟨adaptiveTwoDerivAlgo n, lemma_adaptive_two_derivs n⟩

/-! ### Formalization Note 1: Counterexample and Sharp Repairs for Remark 3.2 -/

/-- Counterexample to the literal assertion in Remark 3.2 (`main.tex:233`): the function
`f = ![0, 0, 1, 1, 1]` on `Fin 5` has at most `2` distinct discrete derivatives (`{0, 1}`), yet
`f₁(x) = f(0) + x (f(1) - f(0)) = 0` and `f₂(x) = f(4) - (4 - x)(f(4) - f(3)) = 1` have no
intersection point in `Fin 5`. -/
theorem remark_intersection_counterexample :
    let f : Fin 5 → ℝ := ![0, 0, 1, 1, 1]
    HasAtMostDerivs f 2 ∧
      ∀ j : Fin 5,
        f 0 + (j.val : ℝ) * (f 1 - f 0) ≠
          f 4 - ((4 - j.val : ℕ) : ℝ) * (f 4 - f 3) := by
  intro f
  constructor
  · refine hasAtMostDerivs_of_forall_mem (S := ({0, 1} : Finset ℝ)) (fun i => ?_) card_le_two
    rw [discreteDeriv_apply]
    fin_cases i <;> simp [f]
  · intro j
    simp [f]

/-- Sharp repair of Remark 3.2 (`main.tex:233`): if `f : Fin n → ℝ` (`n ≥ 2`) has at most `2`
distinct discrete derivatives and `f(1) - f(0) ≠ f(n - 1) - f(n - 2)`, then there exists a unique
`j : Fin n` such that `f₁(j) = f₂(j)`. -/
theorem exists_intersection_of_distinct_endpoint_derivs {n : ℕ} (hn : 2 ≤ n) {f : Fin n → ℝ}
    (h2 : HasAtMostDerivs f 2)
    (hne : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ ≠ f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩) :
    ∃! j : Fin n,
      f ⟨0, by omega⟩ + (j.val : ℝ) * (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) =
        f ⟨n - 1, by omega⟩ -
          (((n - 1 : ℕ) : ℝ) - j.val) * (f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩) := by
  classical
  set r₁ := f ⟨1, by omega⟩ - f ⟨0, by omega⟩
  set r₂ := f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩
  have hr1 : discreteDeriv f ⟨0, by omega⟩ = r₁ := discreteDeriv_apply f _
  have hr2 : discreteDeriv f ⟨n - 2, by omega⟩ = r₂ := by
    rw [discreteDeriv_apply]
    dsimp only [r₂]; congr 2; apply Fin.ext; dsimp; omega
  have hvals := discreteDeriv_mem_pair h2 hne ⟨⟨0, by omega⟩, hr1⟩ ⟨⟨n - 2, by omega⟩, hr2⟩
  let S1 := Finset.univ.filter (fun i : Fin (n - 1) => discreteDeriv f i = r₁)
  have hS1_le : S1.card ≤ n - 1 := by
    simpa using card_filter_le (Finset.univ : Finset (Fin (n - 1))) _
  have htel := sub_eq_sum_discreteDeriv f
    (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from Nat.zero_le _)
  have hall_filt : Finset.univ.filter
      (fun i : Fin (n - 1) => 0 ≤ i.val ∧ i.val < n - 1) = Finset.univ := by
    ext i; simp
  rw [hall_filt] at htel
  have hsplit : ∑ i : Fin (n - 1), discreteDeriv f i =
      (∑ i ∈ S1, discreteDeriv f i) + (∑ i ∈ Finset.univ \ S1, discreteDeriv f i) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S1)]
  have hs1 : ∑ i ∈ S1, discreteDeriv f i = (S1.card : ℝ) * r₁ := by
    calc ∑ i ∈ S1, discreteDeriv f i = ∑ _i ∈ S1, r₁ :=
          sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = (S1.card : ℝ) * r₁ := by rw [sum_const, nsmul_eq_mul]
  have hs2 : ∑ i ∈ Finset.univ \ S1, discreteDeriv f i = (((n - 1) - S1.card : ℕ) : ℝ) * r₂ := by
    have hcard_c : (Finset.univ \ S1).card = (n - 1) - S1.card := by
      rw [card_sdiff_of_subset (subset_univ S1), card_univ, Fintype.card_fin]
    calc ∑ i ∈ Finset.univ \ S1, discreteDeriv f i = ∑ _i ∈ Finset.univ \ S1, r₂ := by
          refine sum_congr rfl fun i hi => ?_
          rcases hvals i with h1 | h2'
          · exact absurd (mem_filter.mpr ⟨mem_univ i, h1⟩) (mem_sdiff.mp hi).2
          · exact h2'
      _ = (((n - 1) - S1.card : ℕ) : ℝ) * r₂ := by rw [sum_const, hcard_c, nsmul_eq_mul]
  have hvn_v0 : f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ =
      (S1.card : ℝ) * r₁ + (((n - 1 : ℕ) : ℝ) - S1.card) * r₂ := by
    rw [htel, hsplit, hs1, hs2, Nat.cast_sub hS1_le]
  refine ⟨⟨S1.card, by omega⟩, by dsimp; linarith, ?_⟩
  intro j hj
  have hmul : ((j.val : ℝ) - (S1.card : ℝ)) * (r₁ - r₂) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hdiff | hrr
  · exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hdiff))
  · exact absurd (sub_eq_zero.mp hrr) hne

/-- Companion repair of Remark 3.2 (`main.tex:233`): if `f : Fin n → ℝ` (`n ≥ 4`) has at most `2`
distinct discrete derivatives and its restriction to `{0, 1, n - 2, n - 1}` is convex, then there
exists `j : Fin n` with `f₁(j) = f₂(j)`. -/
theorem exists_intersection_of_endpoint_convex {n : ℕ} (hn : 4 ≤ n) {f : Fin n → ℝ}
    (h2 : HasAtMostDerivs f 2)
    (hcv : IsConvexOn {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} f) :
    ∃ j : Fin n,
      f ⟨0, by omega⟩ + (j.val : ℝ) * (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) =
        f ⟨n - 1, by omega⟩ -
          (((n - 1 : ℕ) : ℝ) - j.val) * (f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩) := by
  by_cases hne : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ = f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have h1 := isConvexOn_iff_mul.mp hcv ⟨0, by omega⟩ (by simp) ⟨1, by omega⟩ (by simp)
      ⟨n - 2, by omega⟩ (by simp) (by change 0 < 1; omega) (by change 1 < n - 2; omega)
    have h2' := isConvexOn_iff_mul.mp hcv ⟨1, by omega⟩ (by simp) ⟨n - 2, by omega⟩ (by simp)
      ⟨n - 1, by omega⟩ (by simp) (by change 1 < n - 2; omega) (by change n - 2 < n - 1; omega)
    have hc1 : ((n - 2 : ℕ) : ℝ) - (1 : ℕ) = ((n - 3 : ℕ) : ℝ) := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this]; push_cast; ring
    have hc2 : ((n - 1 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) = 1 := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this]; push_cast; ring
    have hc0 : ((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1 := by push_cast; ring
    have hc3 : ((n - 1 : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) + 2 := by
      have : n - 1 = (n - 3) + 2 := by omega
      rw [this]; push_cast; ring
    simp only [hc1, hc2, hc0, mul_one] at h1 h2'
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero]
    rw [hc3]
    nlinarith
  · obtain ⟨j, hj, _⟩ := exists_intersection_of_distinct_endpoint_derivs (by omega) h2 hne
    exact ⟨j, hj⟩

end Papers.arxiv_2110_13012

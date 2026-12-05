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

public import Papers.arxiv_2110_13012.TwoDerivatives
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Nonadaptive Convexity Tester for Functions with ≤ 2 Discrete Derivatives

This module formalizes Subsection 3.1 and Theorem 1.2 of Abhiruk Lahiri, Ilan Newman, and Nithin
Varma, *Parameterized Convexity Testing* (`arXiv:2110.13012`).

## Main definitions

* `literalNonadaptiveTwoDerivAccepts`: literal acceptance predicate of `alg:nonadaptive-test`
  (`main.tex:397-410`), used for counterexample witnesses in Formalization Notes.
* `nonadaptiveTwoDerivQueries`, `nonadaptiveTwoDerivAlgo`: repaired deterministic nonadaptive
  `O(1/ε)`-query 1-sided error convexity tester for functions with at most `2` discrete derivatives.

## Main results

* `exists_indistinguishable_two_derivs_of_card_lt`, `no_det_nonadaptive_exact_two_derivs`:
  unnumbered nonadaptive exactness lower bound (`main.tex:380-388`).
* `literal_nonadaptive_two_deriv_counterexample_eq_slopes`,
  `literal_nonadaptive_two_deriv_counterexample_early_bend`: counterexamples to literal
  `alg:nonadaptive-test` (`main.tex:397-410`).
* `claim_nonadaptive_two_derivs`, `thm_convexity_2_deriv_test_nonadaptive`: repaired Claim 3.4
  and Theorem 1.2 (`thm:convexity-2-deriv-test-nonadaptive`, `main.tex:94-96, 423-428`).
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Nonadaptive Exactness Lower Bound (`main.tex:380-388`) -/

/-- Unnumbered claim (`main.tex:380-388`): for any `n ≥ 3` and any proper query subset `Q ⊂ Fin n`
(in particular `Q.card < n - 1`), there exist functions `g, h : Fin n → ℝ` with at most `2`
distinct discrete derivatives agreeing on `Q` such that `g` is convex and `h` is not convex. -/
theorem exists_indistinguishable_two_derivs_of_card_lt {n : ℕ} (hn : 3 ≤ n)
    (Q : Finset (Fin n)) (hQ : Q.card < n) :
    ∃ g h : Fin n → ℝ,
      HasAtMostDerivs g 2 ∧ HasAtMostDerivs h 2 ∧
      (∀ x ∈ Q, g x = h x) ∧ IsConvex g ∧ ¬ IsConvex h := by
  classical
  have hne : (Finset.univ \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Finset.univ ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := card_le_card this
    simp only [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨u, hu⟩ := hne
  have huQ : u ∉ Q := (mem_sdiff.mp hu).2
  by_cases hu0 : u.val = 0
  · let g : Fin n → ℝ := fun _ => 0
    let h : Fin n → ℝ := fun x => if x.val = 0 then -1 else 0
    refine ⟨g, h, ?_, ?_, ?_, isConvex_const 0, ?_⟩
    · refine hasAtMostDerivs_of_forall_mem (S := ({0} : Finset ℝ)) (fun i => ?_) (by simp)
      rw [discreteDeriv_apply]; simp [g]
    · refine hasAtMostDerivs_of_forall_mem (S := ({0, 1} : Finset ℝ)) (fun i => ?_) card_le_two
      rw [discreteDeriv_apply]
      simp only [h, mem_insert, mem_singleton]
      by_cases hi : i.val = 0
      · right; simp [hi]
      · left; simp [hi]
    · intro x hx
      have hxu : x ≠ u := fun heq => huQ (heq ▸ hx)
      have hx0 : x.val ≠ 0 := fun h0 => hxu (Fin.ext (by omega))
      simp [g, h, hx0]
    · rw [isConvex_iff_monotone_discreteDeriv]
      intro hmono
      have hle := hmono (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ ⟨1, by omega⟩ by change 0 ≤ 1; omega)
      rw [discreteDeriv_apply, discreteDeriv_apply] at hle
      dsimp only [h] at hle
      norm_num at hle
  · by_cases hun : u.val = n - 1
    · let g : Fin n → ℝ := fun _ => 0
      let h : Fin n → ℝ := fun x => if x.val = n - 1 then -1 else 0
      refine ⟨g, h, ?_, ?_, ?_, isConvex_const 0, ?_⟩
      · refine hasAtMostDerivs_of_forall_mem (S := ({0} : Finset ℝ)) (fun i => ?_) (by simp)
        rw [discreteDeriv_apply]; simp [g]
      · refine hasAtMostDerivs_of_forall_mem (S := ({-1, 0} : Finset ℝ)) (fun i => ?_) card_le_two
        rw [discreteDeriv_apply]
        simp only [h, mem_insert, mem_singleton]
        by_cases hi : i.val + 1 = n - 1
        · left; have hi' : i.val ≠ n - 1 := by omega
          simp [hi, hi']
        · right; have hi' : i.val ≠ n - 1 := by omega
          simp [hi, hi']
      · intro x hx
        have hxu : x ≠ u := fun heq => huQ (heq ▸ hx)
        have hxn : x.val ≠ n - 1 := fun h1 => hxu (Fin.ext (by omega))
        simp [g, h, hxn]
      · rw [isConvex_iff_monotone_discreteDeriv]
        intro hmono
        have hle := hmono (show (⟨n - 3, by omega⟩ : Fin (n - 1)) ≤ ⟨n - 2, by omega⟩ by
          change n - 3 ≤ n - 2; omega)
        rw [discreteDeriv_apply, discreteDeriv_apply] at hle
        simp only [h] at hle
        have h1 : ¬ (n - 3 + 1 = n - 1) := by omega
        have h2 : ¬ (n - 3 = n - 1) := by omega
        have h3 : n - 2 + 1 = n - 1 := by omega
        have h4 : ¬ (n - 2 = n - 1) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte] at hle
        linarith
    · let g : Fin n → ℝ := fun x => if x.val ≤ u.val then 0 else (x.val : ℝ) - u.val
      let h : Fin n → ℝ := fun x => if x = u then 1 else g x
      refine ⟨g, h, ?_, ?_, ?_, ?_, ?_⟩
      · refine hasAtMostDerivs_of_forall_mem (S := ({0, 1} : Finset ℝ)) (fun i => ?_) card_le_two
        rw [discreteDeriv_apply]
        simp only [g, mem_insert, mem_singleton]
        by_cases hi : i.val + 1 ≤ u.val
        · left; have hi' : i.val ≤ u.val := by omega
          simp [hi, hi']
        · right
          by_cases hi' : i.val ≤ u.val
          · have heq : i.val = u.val := by omega
            simp only [hi, hi', ↓reduceIte]
            have hcast : (i.val : ℝ) = (u.val : ℝ) := by exact_mod_cast heq
            push_cast; rw [hcast]; ring
          · simp only [hi, hi', ↓reduceIte]; push_cast; ring
      · refine hasAtMostDerivs_of_forall_mem (S := ({0, 1} : Finset ℝ)) (fun i => ?_) card_le_two
        rw [discreteDeriv_apply]
        simp only [h, g, mem_insert, mem_singleton]
        by_cases h1 : (⟨i.val + 1, by omega⟩ : Fin n) = u
        · right
          have hiu : i.val + 1 = u.val := congrArg Fin.val h1
          have h2 : (⟨i.val, by omega⟩ : Fin n) ≠ u := by
            intro e; have := congrArg Fin.val e; dsimp at this; omega
          have h3 : i.val ≤ u.val := by omega
          simp [h1, h2, h3]
        · by_cases h2 : (⟨i.val, by omega⟩ : Fin n) = u
          · left
            have hiu : i.val = u.val := congrArg Fin.val h2
            have h3 : ¬ (i.val + 1 ≤ u.val) := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            have hcast : (i.val : ℝ) = (u.val : ℝ) := by exact_mod_cast hiu
            push_cast; rw [hcast]; ring
          · by_cases h3 : i.val + 1 ≤ u.val
            · left
              have h4 : i.val ≤ u.val := by omega
              simp [h1, h2, h3, h4]
            · right
              have h4 : ¬ (i.val ≤ u.val) := by
                intro hl; have : i.val = u.val := by omega
                exact h2 (Fin.ext this)
              simp only [h1, h2, h3, h4, ↓reduceIte]; push_cast; ring
      · intro x hx
        have hxu : x ≠ u := fun heq => huQ (heq ▸ hx)
        simp [h, hxu]
      · have hg_eq : g = twoPiecewiseLinear n 0 0 u 1 := by
          funext x
          rw [twoPiecewiseLinear_apply]
          simp only [g]
          split_ifs <;> ring
        rw [hg_eq]
        exact isConvex_twoPiecewiseLinear 0 0 u 1 zero_le_one
      · rw [isConvex_iff_monotone_discreteDeriv]
        intro hmono
        have hle := hmono (show (⟨u.val - 1, by omega⟩ : Fin (n - 1)) ≤ ⟨u.val, by omega⟩ by
          change u.val - 1 ≤ u.val; omega)
        rw [discreteDeriv_apply, discreteDeriv_apply] at hle
        have heq1 : (⟨u.val - 1 + 1, by omega⟩ : Fin n) = u := Fin.ext (by dsimp; omega)
        have hne1 : (⟨u.val - 1, by omega⟩ : Fin n) ≠ u := by
          intro e; have := congrArg Fin.val e; dsimp at this; omega
        have hne2 : (⟨u.val + 1, by omega⟩ : Fin n) ≠ u := by
          intro e; have := congrArg Fin.val e; dsimp at this; omega
        have heq2 : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
        simp only [h, g, heq1, heq2, hne1, hne2, ↓reduceIte] at hle
        have hl1 : u.val - 1 ≤ u.val := by omega
        have hl2 : ¬ (u.val + 1 ≤ u.val) := by omega
        simp only [hl1, hl2, ↓reduceIte] at hle
        push_cast at hle
        linarith

/-- Corollary (`main.tex:385-386`): no deterministic nonadaptive algorithm making at most `n - 2`
(in fact `< n`) queries can exactly decide convexity of functions having at most `2` distinct
discrete derivatives. -/
theorem no_det_nonadaptive_exact_two_derivs {n q : ℕ} (hn : 3 ≤ n) (hq : q < n)
    (A : DetAlgo n) (hna : IsDetNonadaptive A q) : ¬ IsDetConvexityDecider A 2 q := by
  classical
  intro hdec
  rw [isDetNonadaptive_iff] at hna
  obtain ⟨Q, output, rfl⟩ := hna
  let Qset : Finset (Fin n) := Finset.univ.image Q
  have hQcard : Qset.card < n := by
    calc Qset.card ≤ (Finset.univ : Finset (Fin q)).card := card_image_le
      _ = q := by simp
      _ < n := hq
  obtain ⟨g, h, hg2, hh2, hagree, hcvg, hnch⟩ :=
    exists_indistinguishable_two_derivs_of_card_lt hn Qset hQcard
  have heq : g ∘ Q = h ∘ Q := by
    funext i
    exact hagree (Q i) (mem_image_of_mem Q (mem_univ i))
  have hgt : detEval (detNonadaptive Q output) g = true := (hdec.decides g hg2).mpr hcvg
  have hht : detEval (detNonadaptive Q output) h = true := by
    rw [detEval_detNonadaptive, ← heq]
    exact (detEval_detNonadaptive Q output g).symm.trans hgt
  exact hnch ((hdec.decides h hh2).mp hht)

/-! ### Formalization Note 2: Counterexamples to Literal `alg:nonadaptive-test` -/

/-- Literal acceptance condition of Algorithm `alg:nonadaptive-test` (`main.tex:397-410`) for a
grid `x : Fin m → Fin n`: `r₁ ≤ r₂`, and for the largest `j : Fin m` with
`f (x j) = f 0 + r₁ * (x j)`, every `i > j` satisfies `f (x i) = f (n - 1) - r₂ * (n - 1 - x i)`. -/
def literalNonadaptiveTwoDerivAccepts (n m : ℕ) (x : Fin m → Fin n) (hn : 4 ≤ n)
    (f : Fin n → ℝ) : Prop :=
  let r₁ := f ⟨1, by omega⟩ - f ⟨0, by omega⟩
  let r₂ := f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩
  r₁ ≤ r₂ ∧
    ∃ j : Fin m,
      f (x j) = f ⟨0, by omega⟩ + r₁ * ((x j).val : ℝ) ∧
      (∀ i : Fin m, j < i → f (x i) ≠ f ⟨0, by omega⟩ + r₁ * ((x i).val : ℝ)) ∧
      (∀ i : Fin m, j < i →
        f (x i) = f ⟨n - 1, by omega⟩ - r₂ * (((n - 1 : ℕ) : ℝ) - ((x i).val : ℝ)))

/-- Counterexample 1 to literal `alg:nonadaptive-test` (`main.tex:397-410`, Claim `main.tex:423`):
on `n = 100` with `ε = 1 / 10` and `x_i = 10 i` (`1`-indexed `10, 20, ..., 100`), the step
function `f(t) = 0` for `t < 50` and `f(t) = 1` for `t ≥ 50` has `≤ 2` distinct discrete
derivatives and is `(1 / 10)`-far from convex (in fact `(49 / 100)`-far), yet satisfies
`literalNonadaptiveTwoDerivAccepts` because `r₁ = r₂ = 0`. -/
theorem literal_nonadaptive_two_deriv_counterexample_eq_slopes :
    let x : Fin 10 → Fin 100 := fun i => ⟨10 * (i.val + 1) - 1, by omega⟩
    let f : Fin 100 → ℝ := fun t => if t.val < 50 then 0 else 1
    HasAtMostDerivs f 2 ∧ IsFarFromConvex f (1 / 10) ∧
      literalNonadaptiveTwoDerivAccepts 100 10 x (by omega) f := by
  classical
  intro x f
  refine ⟨?_, ?_, ?_⟩
  · refine hasAtMostDerivs_of_forall_mem (S := ({0, 1} : Finset ℝ)) (fun i => ?_) card_le_two
    rw [discreteDeriv_apply]
    simp only [f, mem_insert, mem_singleton]
    by_cases h1 : i.val + 1 < 50
    · left
      have h2 : i.val < 50 := by omega
      simp [h1, h2]
    · by_cases h2 : i.val < 50
      · right; simp [h1, h2]
      · left; simp [h1, h2]
  · rw [isFarFromConvex_iff_hammingDist]
    intro g hg
    let L := Finset.univ.filter (fun t : Fin 100 => t.val < 50 ∧ f t = g t)
    let R := Finset.univ.filter (fun t : Fin 100 => 50 ≤ t.val ∧ f t = g t)
    have hno : ¬ (1 ≤ L.card ∧ 2 ≤ R.card) := by
      rintro ⟨hL, hR⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      obtain ⟨ha1, ha2⟩ := (mem_filter.mp ha).2
      obtain ⟨hb1, hb2⟩ := (mem_filter.mp hb).2
      obtain ⟨hc1, hc2⟩ := (mem_filter.mp hc).2
      have hga : g a = 0 := by rw [← ha2]; simp [f, ha1]
      have hgb : g b = 1 := by rw [← hb2]; simp [f, not_lt.mpr hb1]
      have hgc : g c = 1 := by rw [← hc2]; simp [f, not_lt.mpr hc1]
      rcases lt_or_gt_of_ne hbc with hlt | hlt
      · have hab : a < b := by change a.val < b.val; omega
        have hcv := isConvex_iff_mul.mp hg a b c hab hlt
        rw [hga, hgb, hgc] at hcv
        have hpos : (0 : ℝ) < (c.val : ℝ) - b.val := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        nlinarith
      · have hac : a < c := by change a.val < c.val; omega
        have hcv := isConvex_iff_mul.mp hg a c b hac hlt
        rw [hga, hgb, hgc] at hcv
        have hpos : (0 : ℝ) < (b.val : ℝ) - c.val := sub_pos.mpr (Nat.cast_lt.mpr hlt)
        nlinarith
    have hdist_nat : 49 ≤ hammingDist f g := by
      by_cases hL0 : L.card = 0
      · have hsub : Finset.univ.filter (fun t : Fin 100 => t.val < 50) ⊆
            Finset.univ.filter (fun t : Fin 100 => f t ≠ g t) := by
          intro t ht
          refine mem_filter.mpr ⟨mem_univ _, fun heq => ?_⟩
          have htL : t ∈ L := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2, heq⟩
          have := Finset.card_pos.mpr ⟨t, htL⟩
          omega
        have hcardL : (Finset.univ.filter (fun t : Fin 100 => t.val < 50)).card = 50 := by decide
        have := card_le_card hsub
        rw [hcardL] at this
        rw [hammingDist]; omega
      · have hR1 : R.card ≤ 1 := by omega
        have hsub : (Finset.univ.filter (fun t : Fin 100 => 50 ≤ t.val)) \ R ⊆
            Finset.univ.filter (fun t : Fin 100 => f t ≠ g t) := by
          intro t ht
          obtain ⟨ht1, ht2⟩ := mem_sdiff.mp ht
          refine mem_filter.mpr ⟨mem_univ _, fun heq => ht2 ?_⟩
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht1).2, heq⟩
        have hRsub : R ⊆ Finset.univ.filter (fun t : Fin 100 => 50 ≤ t.val) :=
          fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.1⟩
        have hcardR : (Finset.univ.filter (fun t : Fin 100 => 50 ≤ t.val)).card = 50 := by decide
        have := card_le_card hsub
        rw [card_sdiff_of_subset hRsub, hcardR] at this
        rw [hammingDist]; omega
    have hcast : (49 : ℝ) ≤ (hammingDist f g : ℝ) := by exact_mod_cast hdist_nat
    linarith
  · refine ⟨by simp [f], ⟨4, by omega⟩, ?_, ?_, ?_⟩
    · simp [x, f]
    · intro i hi
      have hival : 50 ≤ (x i).val := by change 4 < i.val at hi; dsimp [x]; omega
      simp [f, not_lt.mpr hival]
    · intro i hi
      have hival : 50 ≤ (x i).val := by change 4 < i.val at hi; dsimp [x]; omega
      simp [f, not_lt.mpr hival]

/-- Counterexample 2 to literal `alg:nonadaptive-test` (`main.tex:397-410`, line 5): for the
convex function `f(t) = max(0, t - 1)` on `Fin 100` (with `2` distinct discrete derivatives
`{0, 1}` and bend at `t = 1 < x_0 = 9`), no index `j ∈ Fin 10` satisfies
`f(x_j) = f(0) + (f(1) - f(0)) * x_j`. -/
theorem literal_nonadaptive_two_deriv_counterexample_early_bend :
    let x : Fin 10 → Fin 100 := fun i => ⟨10 * (i.val + 1) - 1, by omega⟩
    let f : Fin 100 → ℝ := twoPiecewiseLinear 100 0 0 ⟨1, by omega⟩ 1
    HasAtMostDerivs f 2 ∧ IsConvex f ∧
      ¬ literalNonadaptiveTwoDerivAccepts 100 10 x (by omega) f := by
  classical
  intro x f
  refine ⟨?_, isConvex_twoPiecewiseLinear 0 0 ⟨1, by omega⟩ 1 zero_le_one, ?_⟩
  · refine hasAtMostDerivs_of_forall_mem (S := ({0, 1} : Finset ℝ)) (fun i => ?_) card_le_two
    rw [discreteDeriv_apply]
    simp only [f, twoPiecewiseLinear_apply, mem_insert, mem_singleton]
    by_cases hi : i.val = 0
    · left
      have h1 : i.val + 1 ≤ 1 := by omega
      have h2 : i.val ≤ 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      ring
    · right
      have h1 : ¬ (i.val + 1 ≤ 1) := by omega
      by_cases h2 : i.val ≤ 1
      · have heq : i.val = 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        have hcast : (i.val : ℝ) = 1 := by exact_mod_cast heq
        push_cast; rw [hcast]; ring
      · simp only [h1, h2, ↓reduceIte]; push_cast; ring
  · rintro ⟨_, j, hj, _, _⟩
    have hx_gt : 1 < (x j).val := by dsimp [x]; omega
    have hval : 9 ≤ (x j).val := by dsimp [x]; omega
    dsimp only [f] at hj
    rw [twoPiecewiseLinear_of_gt (h := hx_gt)] at hj
    have h0 : twoPiecewiseLinear 100 0 0 ⟨1, by omega⟩ 1 ⟨0, by omega⟩ = 0 := by
      rw [twoPiecewiseLinear_of_le (h := Nat.zero_le _)]; ring
    have h1 : twoPiecewiseLinear 100 0 0 ⟨1, by omega⟩ 1 ⟨1, by omega⟩ = 0 := by
      rw [twoPiecewiseLinear_of_le (h := le_rfl)]; ring
    rw [h0, h1] at hj
    have hcast : (9 : ℝ) ≤ ((x j).val : ℝ) := by exact_mod_cast hval
    norm_num at hj
    linarith

/-! ### Repaired Nonadaptive Deterministic `O(1/ε)` Tester (Claim 3.4 & Theorem 1.2) -/

/-- Query count for the repaired deterministic nonadaptive `2`-derivative convexity tester. -/
noncomputable def nonadaptiveTwoDerivQueries (n : ℕ) (ε : ℝ) : ℕ :=
  if n ≤ ⌈2 / ε⌉₊ + 4 then n
  else 4 + ((n - 1) / ⌊ε * (n : ℝ)⌋₊ + 2)

/-- Repaired deterministic nonadaptive `1`-sided error `ε`-tester for convexity of functions with
at most `2` distinct discrete derivatives (`alg:nonadaptive-test`, repaired for `r₁ = r₂`,
`j = 0`, and arbitrary non-integer `ε n` / `1 / ε`). -/
noncomputable def nonadaptiveTwoDerivAlgo (n : ℕ) (ε : ℝ) : DetAlgo n := by
  classical
  exact if hsmall : n ≤ ⌈2 / ε⌉₊ + 4 then
    detNonadaptive (id : Fin n → Fin n) (fun vals => decide (IsConvex vals))
  else
    let L : ℕ := ⌊ε * (n : ℝ)⌋₊
    let m : ℕ := (n - 1) / L + 1
    let grid : Fin (m + 1) → Fin n := fun i => ⟨min (i.val * L) (n - 1), by omega⟩
    let Q : Fin (4 + (m + 1)) → Fin n := fun idx =>
      match hidx : idx.val with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨1, by omega⟩
      | 2 => ⟨n - 2, by omega⟩
      | 3 => ⟨n - 1, by omega⟩
      | k + 4 => grid ⟨k, by have := idx.isLt; omega⟩
    let output : (Fin (4 + (m + 1)) → ℝ) → Bool := fun ans =>
      let v0 := ans ⟨0, Nat.lt_add_right (m + 1) (by decide : 0 < 4)⟩
      let v1 := ans ⟨1, Nat.lt_add_right (m + 1) (by decide : 1 < 4)⟩
      let vm := ans ⟨2, Nat.lt_add_right (m + 1) (by decide : 2 < 4)⟩
      let vn := ans ⟨3, Nat.lt_add_right (m + 1) (by decide : 3 < 4)⟩
      let r₁ := v1 - v0
      let r₂ := vn - vm
      let g : Fin (m + 1) → ℝ := fun i => ans ⟨i.val + 4, by have := i.isLt; omega⟩
      decide (r₁ ≤ r₂ ∧
        (r₁ = r₂ → vn = v0 + r₁ * ((n - 1 : ℕ) : ℝ)) ∧
        (r₁ < r₂ → ∃ j : Fin (m + 1),
          (∀ i : Fin (m + 1), i ≤ j → g i = v0 + r₁ * ((grid i).val : ℝ)) ∧
          (∀ i : Fin (m + 1), j < i → g i = vn - r₂ * (((n - 1 : ℕ) : ℝ) - (grid i).val))))
    detNonadaptive Q output

/-- `nonadaptiveTwoDerivAlgo n ε` is deterministic nonadaptive with
`nonadaptiveTwoDerivQueries n ε` queries. -/
theorem isDetNonadaptive_nonadaptiveTwoDerivAlgo (n : ℕ) (ε : ℝ) :
    IsDetNonadaptive (nonadaptiveTwoDerivAlgo n ε) (nonadaptiveTwoDerivQueries n ε) := by
  classical
  unfold nonadaptiveTwoDerivAlgo nonadaptiveTwoDerivQueries
  split_ifs with hsmall
  · exact isDetNonadaptive_detNonadaptive _ _
  · exact isDetNonadaptive_detNonadaptive _ _

/-- Query complexity upper bound `nonadaptiveTwoDerivQueries n ε ≤ 10 / ε` for `ε ∈ (0, 1)`. -/
theorem nonadaptiveTwoDerivQueries_le {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (nonadaptiveTwoDerivQueries n ε : ℝ) ≤ 10 / ε := by
  unfold nonadaptiveTwoDerivQueries
  have h1e : (1 : ℝ) < 1 / ε := (one_lt_div hε0).mpr hε1
  have h2e : (2 : ℝ) / ε = 2 * (1 / ε) := by ring
  have h10e : (10 : ℝ) / ε = 10 * (1 / ε) := by ring
  have hceil : (⌈2 / ε⌉₊ : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  split_ifs with hsmall
  · have hn : (n : ℝ) ≤ (⌈2 / ε⌉₊ : ℝ) + 4 := by exact_mod_cast hsmall
    linarith
  · push Not at hsmall
    have hgt2 : (2 : ℝ) / ε < (n : ℝ) := by
      have h1 : (2 : ℝ) / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈2 / ε⌉₊ + 4 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hsmall
      push_cast at h2; linarith
    have hεn : (2 : ℝ) < ε * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hgt2 hε0
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    set L : ℕ := ⌊ε * (n : ℝ)⌋₊
    have hL_ge : (ε * (n : ℝ)) / 2 < (L : ℝ) := by
      have hsub : ε * (n : ℝ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hdiv_le : (((n - 1) / L : ℕ) : ℝ) ≤ 2 / ε := by
      have h1 : (((n - 1) / L : ℕ) : ℝ) * (L : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (n - 1) L
      have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have h3 : (((n - 1) / L : ℕ) : ℝ) * ((ε * (n : ℝ)) / 2) ≤ (n : ℝ) := by
        have hnonneg : (0 : ℝ) ≤ (((n - 1) / L : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hεn2_pos : (0 : ℝ) < (ε * (n : ℝ)) / 2 := by positivity
      have h4 : (((n - 1) / L : ℕ) : ℝ) ≤ (n : ℝ) / ((ε * (n : ℝ)) / 2) :=
        (le_div_iff₀ hεn2_pos).mpr h3
      have hsimp : (n : ℝ) / ((ε * (n : ℝ)) / 2) = 2 / ε := by
        field_simp [hn_pos.ne', hε0.ne']
      linarith
    push_cast
    linarith

/-- **Claim 3.4** (repaired, `main.tex:423-428`): `nonadaptiveTwoDerivAlgo n ε` is a deterministic
nonadaptive 1-sided error `ε`-tester for convexity of functions on `Fin n` (`n ≥ 1`) with at most
`2` distinct discrete derivatives, making at most `10 / ε` queries. -/
theorem claim_nonadaptive_two_derivs {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsDetNonadaptive (nonadaptiveTwoDerivAlgo n ε) (nonadaptiveTwoDerivQueries n ε) ∧
      (nonadaptiveTwoDerivQueries n ε : ℝ) ≤ 10 / ε ∧
      IsDetOneSidedConvexityTester (nonadaptiveTwoDerivAlgo n ε) 2 ε
        (nonadaptiveTwoDerivQueries n ε) := by
  classical
  refine ⟨isDetNonadaptive_nonadaptiveTwoDerivAlgo n ε, nonadaptiveTwoDerivQueries_le hε0 hε1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have hna := isDetNonadaptive_nonadaptiveTwoDerivAlgo n ε
    rw [isDetNonadaptive_iff] at hna
    obtain ⟨Q, out, hEq⟩ := hna
    rw [hEq]
    exact isQueryBounded_detNonadaptive Q out
  · -- Completeness
    intro f hf2 hcv
    unfold nonadaptiveTwoDerivAlgo
    split_ifs with hsmall
    · rw [detEval_detNonadaptive]
      simpa using hcv
    · rw [detEval_detNonadaptive]
      simp only [Function.comp_apply, decide_eq_true_eq]
      have hn5 : 5 ≤ n := by omega
      have hgt2 : (2 : ℝ) / ε < (n : ℝ) := by
        have h1 : (2 : ℝ) / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈2 / ε⌉₊ + 4 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast not_le.mp hsmall
        push_cast at h2; linarith
      have hεn : (2 : ℝ) < ε * (n : ℝ) := by
        have := mul_lt_mul_of_pos_left hgt2 hε0
        rwa [mul_div_cancel₀ _ hε0.ne'] at this
      set L : ℕ := ⌊ε * (n : ℝ)⌋₊
      set m : ℕ := (n - 1) / L + 1
      let grid : Fin (m + 1) → Fin n := fun i => ⟨min (i.val * L) (n - 1), by omega⟩
      have hmono := isConvex_iff_monotone_discreteDeriv.mp hcv
      have hr12 : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ ≤
          f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩ := by
        have hstep := hmono (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ ⟨n - 2, by omega⟩ by
          change 0 ≤ n - 2; omega)
        rw [discreteDeriv_apply, discreteDeriv_apply] at hstep
        have heq1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [heq1] at hstep
      refine ⟨hr12, ?_, ?_⟩
      · intro hEq
        have hall : ∀ k : Fin (n - 1),
            discreteDeriv f k = f ⟨1, by omega⟩ - f ⟨0, by omega⟩ := by
          intro k
          have hlo : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ ≤ discreteDeriv f k := by
            rw [← discreteDeriv_apply f ⟨0, by omega⟩]
            exact hmono (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ k from Nat.zero_le _)
          have hhi : discreteDeriv f k ≤ f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩ := by
            have := hmono (show k ≤ ⟨n - 2, by omega⟩ by change k.val ≤ n - 2; omega)
            rw [discreteDeriv_apply f ⟨n - 2, by omega⟩] at this
            have heq1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [heq1] at this
          linarith
        have htel := sub_eq_sum_discreteDeriv f
          (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from Nat.zero_le _)
        have hall_filt : Finset.univ.filter
            (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < n - 1) = Finset.univ := by
          ext k; simp
        rw [hall_filt] at htel
        have hsum : ∑ k : Fin (n - 1), discreteDeriv f k =
            (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) * ((n - 1 : ℕ) : ℝ) := by
          calc ∑ k : Fin (n - 1), discreteDeriv f k =
                ∑ _k : Fin (n - 1), (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) :=
                sum_congr rfl fun k _ => hall k
            _ = ((n - 1 : ℕ) : ℝ) * (f ⟨1, by omega⟩ - f ⟨0, by omega⟩) := by
                rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = _ := mul_comm _ _
        linarith
      · intro hlt
        obtain ⟨a, s₁, s₂, jStar, hs12, hfeq⟩ :=
          convex_two_derivs_eq_twoPiecewiseLinear (by omega) hcv hf2
        have ha : f ⟨0, by omega⟩ = a := by
          rw [hfeq, twoPiecewiseLinear_of_le (h := Nat.zero_le _)]; simp
        have hjStar_pos : 1 ≤ jStar.val := by
          by_contra h0
          have hj0 : jStar.val = 0 := by omega
          have h1 : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ = s₂ := by
            rw [hfeq, twoPiecewiseLinear_of_gt (h := by dsimp; omega),
              twoPiecewiseLinear_of_le (h := Nat.zero_le _), hj0]
            simp
          have h2 : f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩ = s₂ := by
            rw [hfeq, twoPiecewiseLinear_of_gt (h := by dsimp; omega),
              twoPiecewiseLinear_of_gt (h := by dsimp; omega)]
            have : (n - 1 : ℕ) = (n - 2) + 1 := by omega
            dsimp; rw [this]; push_cast; ring
          linarith
        have hjStar_lt : jStar.val < n - 1 := by
          by_contra hge
          have hjn : jStar.val = n - 1 := by omega
          have h1 : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ = s₁ := by
            rw [hfeq, twoPiecewiseLinear_of_le (h := by dsimp; omega),
              twoPiecewiseLinear_of_le (h := Nat.zero_le _)]
            simp
          have h2 : f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩ = s₁ := by
            rw [hfeq, twoPiecewiseLinear_of_le (h := by dsimp; omega),
              twoPiecewiseLinear_of_le (h := by dsimp; omega)]
            have : (n - 1 : ℕ) = (n - 2) + 1 := by omega
            dsimp; rw [this]; push_cast; ring
          linarith
        have hs1_eq : f ⟨1, by omega⟩ - f ⟨0, by omega⟩ = s₁ := by
          rw [hfeq, twoPiecewiseLinear_of_le (h := hjStar_pos),
            twoPiecewiseLinear_of_le (h := Nat.zero_le _)]
          simp
        have hs2_eq : f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩ = s₂ := by
          rw [hfeq, twoPiecewiseLinear_of_gt (h := hjStar_lt)]
          by_cases h2 : n - 2 ≤ jStar.val
          · have heq : jStar.val = n - 2 := by omega
            rw [twoPiecewiseLinear_of_le (h := h2)]
            have hcast : (jStar.val : ℝ) = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast heq
            have : (n - 1 : ℕ) = (n - 2) + 1 := by omega
            dsimp; rw [this, hcast]; push_cast; ring
          · rw [twoPiecewiseLinear_of_gt (h := by dsimp; omega)]
            have : (n - 1 : ℕ) = (n - 2) + 1 := by omega
            dsimp; rw [this]; push_cast; ring
        have hfn : f ⟨n - 1, by omega⟩ =
            a + s₁ * (jStar.val : ℝ) + s₂ * (((n - 1 : ℕ) : ℝ) - jStar.val) := by
          rw [hfeq, twoPiecewiseLinear_of_gt (h := hjStar_lt)]
        let good := Finset.univ.filter (fun i : Fin (m + 1) => (grid i).val ≤ jStar.val)
        have hgood_ne : good.Nonempty :=
          ⟨⟨0, Nat.zero_lt_succ _⟩, mem_filter.mpr ⟨mem_univ _, by simp [grid]⟩⟩
        let j := good.max' hgood_ne
        have hj_le : (grid j).val ≤ jStar.val := (mem_filter.mp (Finset.max'_mem good hgood_ne)).2
        refine ⟨j, ?_, ?_⟩
        · intro i hij
          have hi_le : (grid i).val ≤ jStar.val := by
            calc (grid i).val ≤ (grid j).val := by
                  dsimp only [grid]
                  exact min_le_min_right _ (Nat.mul_le_mul_right L hij)
              _ ≤ jStar.val := hj_le
          rw [hfeq, twoPiecewiseLinear_of_le (h := hi_le), ← hfeq, hs1_eq, ha]
        · intro i hij
          have hi_gt : jStar.val < (grid i).val := by
            by_contra hle
            push Not at hle
            exact not_le_of_gt hij (Finset.le_max' good i (mem_filter.mpr ⟨mem_univ _, hle⟩))
          rw [hfeq, twoPiecewiseLinear_of_gt (h := hi_gt), ← hfeq, hs2_eq, hfn]
          ring
  · -- Soundness
    intro f hf2 hfar
    have hεn_pos : (0 : ℝ) < ε * (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have hnot_cv : ¬ IsConvex f := fun hcv => by
      have hdist := isFarFromConvex_iff_hammingDist.mp hfar f hcv
      rw [hammingDist_self, Nat.cast_zero] at hdist
      linarith
    unfold nonadaptiveTwoDerivAlgo
    split_ifs with hsmall
    · rw [detEval_detNonadaptive]
      simp only [Function.comp_id, decide_eq_false_iff_not]
      exact hnot_cv
    · rw [detEval_detNonadaptive]
      simp only [Function.comp_apply, decide_eq_false_iff_not]
      have hn5 : 5 ≤ n := by omega
      have hgt2 : (2 : ℝ) / ε < (n : ℝ) := by
        have h1 : (2 : ℝ) / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈2 / ε⌉₊ + 4 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast not_le.mp hsmall
        push_cast at h2; linarith
      have hεn2 : (2 : ℝ) < ε * (n : ℝ) := by
        have := mul_lt_mul_of_pos_left hgt2 hε0
        rwa [mul_div_cancel₀ _ hε0.ne'] at this
      set L : ℕ := ⌊ε * (n : ℝ)⌋₊
      have hL_ge2 : 2 ≤ L := Nat.le_floor (by norm_num; linarith)
      have hL_le : (L : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le hεn_pos.le
      set m : ℕ := (n - 1) / L + 1
      let grid : Fin (m + 1) → Fin n := fun i => ⟨min (i.val * L) (n - 1), by omega⟩
      rintro ⟨hr12, hEqCase, hLtCase⟩
      set r₁ := f ⟨1, by omega⟩ - f ⟨0, by omega⟩
      set r₂ := f ⟨n - 1, by omega⟩ - f ⟨n - 2, by omega⟩
      rcases eq_or_lt_of_le hr12 with hEq | hLt
      · have hfn := hEqCase hEq
        have hsum : f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ =
            discreteDeriv f ⟨0, by omega⟩ * ((n - 1 : ℕ) : ℝ) := by
          rw [discreteDeriv_apply]; linarith
        exact hnot_cv (isConvex_of_two_derivs_eq_slope_sum (by omega) hf2 hsum)
      · obtain ⟨j, hleft, hright⟩ := hLtCase hLt
        have hr1_eq : discreteDeriv f ⟨0, by omega⟩ = r₁ := discreteDeriv_apply f _
        have hr2_eq : discreteDeriv f ⟨n - 2, by omega⟩ = r₂ := by
          rw [discreteDeriv_apply]
          dsimp only [r₂]; congr 2; apply Fin.ext; dsimp; omega
        have hvals := discreteDeriv_mem_pair hf2 (ne_of_lt hLt)
          ⟨⟨0, by omega⟩, hr1_eq⟩ ⟨⟨n - 2, by omega⟩, hr2_eq⟩
        have hfj : f (grid j) = f ⟨0, by omega⟩ + r₁ * ((grid j).val : ℝ) := hleft j le_rfl
        have hall_left : ∀ k : Fin (n - 1), 0 ≤ k.val → k.val < (grid j).val →
            discreteDeriv f k = r₁ :=
          discreteDeriv_eq_of_sum_eq_lower
            (show (⟨0, by omega⟩ : Fin n) ≤ grid j from Nat.zero_le _)
            (fun k _ _ => by rcases hvals k with h1 | h2 <;> linarith)
            (by simp only [Nat.cast_zero, sub_zero]; linarith)
        by_cases hjm : j.val = m
        · have hgrid_end : (grid j).val = n - 1 := by
            dsimp only [grid]; rw [hjm]
            have hmL : n - 1 ≤ m * L := by
              have := Nat.div_add_mod (n - 1) L
              have hmod := Nat.mod_lt (n - 1) (by omega : 0 < L)
              have hm_def : m = (n - 1) / L + 1 := rfl
              nlinarith
            exact Nat.min_eq_right hmL
          have hcv : IsConvex f := by
            rw [isConvex_iff_monotone_discreteDeriv]
            intro a b _
            rw [hall_left a (Nat.zero_le _) (by rw [hgrid_end]; exact a.isLt),
              hall_left b (Nat.zero_le _) (by rw [hgrid_end]; exact b.isLt)]
          exact hnot_cv hcv
        · have hj_lt_m : j.val < m :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjm
          let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj_lt_m⟩
          have hjj1 : j < j1 := by change j.val < j.val + 1; omega
          have hfj1 : f (grid j1) =
              f ⟨n - 1, by omega⟩ - r₂ * (((n - 1 : ℕ) : ℝ) - (grid j1).val) := hright j1 hjj1
          have hall_right : ∀ k : Fin (n - 1), (grid j1).val ≤ k.val → k.val < n - 1 →
              discreteDeriv f k = r₂ :=
            discreteDeriv_eq_of_sum_eq_upper
              (show grid j1 ≤ ⟨n - 1, by omega⟩ by change (grid j1).val ≤ n - 1; omega)
              (fun k _ _ => by rcases hvals k with h1 | h2 <;> linarith)
              (by linarith)
          have hgj_le_gj1 : grid j ≤ grid j1 := by
            change min (j.val * L) (n - 1) ≤ min ((j.val + 1) * L) (n - 1)
            exact min_le_min_right _ (Nat.mul_le_mul_right L (Nat.le_succ _))
          let I : Finset (Fin (n - 1)) := Finset.univ.filter
            (fun k : Fin (n - 1) => (grid j).val ≤ k.val ∧ k.val < (grid j1).val)
          let S1 := I.filter (fun k : Fin (n - 1) => discreteDeriv f k = r₁)
          have hI_card : I.card = (grid j1).val - (grid j).val := card_filter_Ico_fin (by omega)
          have hS1_le_I : S1.card ≤ (grid j1).val - (grid j).val := by
            rw [← hI_card]; exact card_filter_le I _
          let jStar : Fin n := ⟨(grid j).val + S1.card, by omega⟩
          let g := twoPiecewiseLinear n (f ⟨0, by omega⟩) r₁ jStar r₂
          have hg_cv : IsConvex g := isConvex_twoPiecewiseLinear _ _ _ _ (le_of_lt hLt)
          have htel_mid := sub_eq_sum_discreteDeriv f hgj_le_gj1
          have hsplit_mid : ∑ k ∈ I, discreteDeriv f k =
              (∑ k ∈ S1, discreteDeriv f k) + (∑ k ∈ I \ S1, discreteDeriv f k) := by
            rw [← sum_union disjoint_sdiff_self_right,
              union_sdiff_of_subset (filter_subset _ I)]
          have hs1_mid : ∑ k ∈ S1, discreteDeriv f k = (S1.card : ℝ) * r₁ := by
            calc ∑ k ∈ S1, discreteDeriv f k = ∑ _k ∈ S1, r₁ :=
                  sum_congr rfl fun k hk => (mem_filter.mp hk).2
              _ = (S1.card : ℝ) * r₁ := by rw [sum_const, nsmul_eq_mul]
          have hs2_mid : ∑ k ∈ I \ S1, discreteDeriv f k =
              ((((grid j1).val - (grid j).val) - S1.card : ℕ) : ℝ) * r₂ := by
            have hcard_c : (I \ S1).card = ((grid j1).val - (grid j).val) - S1.card := by
              rw [card_sdiff_of_subset (filter_subset _ I), hI_card]
            calc ∑ k ∈ I \ S1, discreteDeriv f k = ∑ _k ∈ I \ S1, r₂ := by
                  refine sum_congr rfl fun k hk => ?_
                  rcases hvals k with h1 | h2
                  · exact absurd (mem_filter.mpr ⟨(mem_sdiff.mp hk).1, h1⟩) (mem_sdiff.mp hk).2
                  · exact h2
              _ = ((((grid j1).val - (grid j).val) - S1.card : ℕ) : ℝ) * r₂ := by
                  rw [sum_const, hcard_c, nsmul_eq_mul]
          have hfg_mid : f (grid j1) - f (grid j) =
              (S1.card : ℝ) * r₁ +
                (((grid j1).val : ℝ) - (grid j).val - S1.card) * r₂ := by
            rw [htel_mid, hsplit_mid, hs1_mid, hs2_mid, Nat.cast_sub hS1_le_I,
              Nat.cast_sub hgj_le_gj1]
          have hagree_le : ∀ t : Fin n, t ≤ grid j → f t = g t := by
            intro t ht
            have ht_le : t.val ≤ jStar.val := by
              change t.val ≤ (grid j).val at ht; dsimp only [jStar]; omega
            dsimp only [g]
            rw [twoPiecewiseLinear_of_le (h := ht_le)]
            have htel_t := sub_eq_sum_discreteDeriv f (show (⟨0, by omega⟩ : Fin n) ≤ t from
              Nat.zero_le _)
            have hcard_t : (Finset.univ.filter
                (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < t.val)).card = t.val := by
              simpa only [Nat.sub_zero] using card_filter_Ico_fin (m := n - 1) (a := 0)
                (b := t.val) (by omega)
            have hsum_t : ∑ k ∈ Finset.univ.filter
                (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < t.val), discreteDeriv f k =
                r₁ * (t.val : ℝ) := by
              calc ∑ k ∈ Finset.univ.filter
                      (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < t.val), discreteDeriv f k
                  = ∑ _k ∈ Finset.univ.filter
                      (fun k : Fin (n - 1) => 0 ≤ k.val ∧ k.val < t.val), r₁ :=
                    sum_congr rfl fun k hk => hall_left k (Nat.zero_le _)
                      (lt_of_lt_of_le (mem_filter.mp hk).2.2 ht)
                _ = (t.val : ℝ) * r₁ := by rw [sum_const, hcard_t, nsmul_eq_mul]
                _ = r₁ * (t.val : ℝ) := mul_comm _ _
            linarith
          have hagree_ge : ∀ t : Fin n, grid j1 ≤ t → f t = g t := by
            intro t ht
            have htel_t := sub_eq_sum_discreteDeriv f ht
            have hcard_t : (Finset.univ.filter
                (fun k : Fin (n - 1) => (grid j1).val ≤ k.val ∧ k.val < t.val)).card =
                t.val - (grid j1).val := card_filter_Ico_fin (by omega)
            have hsum_t : ∑ k ∈ Finset.univ.filter
                (fun k : Fin (n - 1) => (grid j1).val ≤ k.val ∧ k.val < t.val),
                discreteDeriv f k = r₂ * ((t.val : ℝ) - (grid j1).val) := by
              calc ∑ k ∈ Finset.univ.filter
                      (fun k : Fin (n - 1) => (grid j1).val ≤ k.val ∧ k.val < t.val),
                      discreteDeriv f k
                  = ∑ _k ∈ Finset.univ.filter
                      (fun k : Fin (n - 1) => (grid j1).val ≤ k.val ∧ k.val < t.val), r₂ :=
                    sum_congr rfl fun k hk => hall_right k (mem_filter.mp hk).2.1 k.isLt
                _ = ((t.val - (grid j1).val : ℕ) : ℝ) * r₂ := by
                    rw [sum_const, hcard_t, nsmul_eq_mul]
                _ = r₂ * ((t.val : ℝ) - (grid j1).val) := by rw [Nat.cast_sub ht, mul_comm]
            have hgt_eq : g t = f ⟨0, by omega⟩ + r₁ * (jStar.val : ℝ) +
                r₂ * ((t.val : ℝ) - jStar.val) := by
              dsimp only [g]
              by_cases htle : t.val ≤ jStar.val
              · have heq_t : t.val = jStar.val := by
                  change (grid j1).val ≤ t.val at ht; dsimp only [jStar] at htle ⊢; omega
                rw [twoPiecewiseLinear_of_le (h := htle), heq_t]
                ring
              · rw [twoPiecewiseLinear_of_gt (h := not_le.mp htle)]
            have hjStar_cast : (jStar.val : ℝ) = ((grid j).val : ℝ) + (S1.card : ℝ) := by
              dsimp only [jStar]; push_cast; ring
            rw [hgt_eq, hjStar_cast]
            linarith
          have hsub_diff : Finset.univ.filter (fun t : Fin n => f t ≠ g t) ⊆
              Finset.univ.filter (fun t : Fin n => (grid j).val + 1 ≤ t.val ∧
                t.val < (grid j1).val) := by
            intro t ht
            have hne := (mem_filter.mp ht).2
            rw [mem_filter]
            refine ⟨mem_univ _, ?_, ?_⟩
            · by_contra hle; exact hne (hagree_le t (by change t.val ≤ (grid j).val; omega))
            · by_contra hge; exact hne (hagree_ge t (not_lt.mp hge))
          have hgap_le : (grid j1).val - (grid j).val ≤ L := by
            dsimp only [grid, j1]
            have hmul : (j.val + 1) * L = j.val * L + L := by ring
            rw [hmul]; omega
          have hcard_open : (Finset.univ.filter (fun t : Fin n => (grid j).val + 1 ≤ t.val ∧
              t.val < (grid j1).val)).card ≤ L - 1 := by
            rw [card_filter_Ico_fin (by omega)]
            omega
          have hham_le : hammingDist f g ≤ L - 1 := by
            rw [hammingDist]
            exact (card_le_card hsub_diff).trans hcard_open
          have hdist := isFarFromConvex_iff_hammingDist.mp hfar g hg_cv
          have hham_lt : (hammingDist f g : ℝ) < (L : ℝ) := by
            have : hammingDist f g < L := by omega
            exact_mod_cast this
          linarith

/-- **Theorem 1.2** (`thm:convexity-2-deriv-test-nonadaptive`, `main.tex:94-96`): There exists a
universal constant `C > 0` (`C = 10`) such that for every `ε ∈ (0, 1)` and every `n ≥ 1`, there is
a deterministic nonadaptive `1`-sided error `ε`-tester for convexity of functions `f : Fin n → ℝ`
having at most `2` distinct discrete derivatives with query complexity at most `C / ε`. -/
theorem thm_convexity_2_deriv_test_nonadaptive :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C / ε ∧
        ∃ A : DetAlgo n, IsDetNonadaptive A q ∧ IsDetOneSidedConvexityTester A 2 ε q := by
  refine ⟨10, by norm_num, fun ε hε0 hε1 n hn => ?_⟩
  obtain ⟨hna, hq, htest⟩ := claim_nonadaptive_two_derivs hn hε0 hε1
  exact ⟨nonadaptiveTwoDerivQueries n ε, hq, nonadaptiveTwoDerivAlgo n ε, hna, htest⟩

end Papers.arxiv_2110_13012

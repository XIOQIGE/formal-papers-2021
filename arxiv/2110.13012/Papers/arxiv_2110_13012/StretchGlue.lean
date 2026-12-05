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

public import Papers.arxiv_2110_13012.LowerBoundCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stretching Reduction and Multi-Block Faber–Schauder Gluing (Section 5)

This module provides the Yao two-distribution helper, the Section 5 piecewise-linear stretching
reduction (`stretchFunc`, `simStretch`, `main.tex:621-642`), and the piecewise-linear convex base
and multi-block Faber–Schauder gluing (`blockBase`, `glueFS`) used to prove Lemma 5.1 and
Theorem 1.4 of Abhiruk Lahiri, Ilan Newman, and Nithin Varma, *Parameterized Convexity Testing*
(`arXiv:2110.13012`).

## Main definitions

* `stretchFunc`: piecewise-linear stretching of `g : Fin s → ℝ` to `Fin n → ℝ` (`2 ≤ s ≤ n`).
* `simStretch`: `2 * q`-query deterministic simulation on `stretchFunc`.
* `blockBase`, `glueFS`: piecewise-linear convex base and multi-block Faber–Schauder gluing.

## Main results

* `yao_distinguish_exists`: Yao minimax distinguishing lower bound for two uniform finite families.
* `discreteDeriv_stretchFunc`, `hasAtMostDerivs_stretchFunc`, `isConvex_stretchFunc`,
  `isQueryBounded_simStretch`, `detEval_simStretch`, `isFarFromConvex_stretchFunc_of_slice_far`.
* `blockBase_step`, `blockBase_block_eq`, `glueFS_of_lt`, `glueFS_of_ge`, `discreteDeriv_glueFS`,
  `isConvex_glueFS`, `glueFS_slice_disagree_block`.
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Yao Helper for Two Uniformly Sampled Finite Families -/

/-- Yao's principle specialized to two nonempty finite families `F0 : I0 → (Fin n → ℝ)` (convex,
`≤ s` derivatives) and `F1 : I1 → (Fin n → ℝ)` (`ε`-far, `≤ s` derivatives): any `q`-query
`ε`-tester yields a `q`-query deterministic algorithm distinguishing `F0` from `F1` with advantage
at least `1 / 3`. -/
theorem yao_distinguish_exists {n s q : ℕ} {ε : ℝ} {T : RandAlgo n}
    (hT : IsConvexityTester T s ε q)
    {α β : Type*}
    (I0 : Finset α) (hI0 : I0.Nonempty) (F0 : α → Fin n → ℝ)
    (hF0_deriv : ∀ a ∈ I0, HasAtMostDerivs (F0 a) s)
    (hF0_cv : ∀ a ∈ I0, IsConvex (F0 a))
    (I1 : Finset β) (hI1 : I1.Nonempty) (F1 : β → Fin n → ℝ)
    (hF1_deriv : ∀ b ∈ I1, HasAtMostDerivs (F1 b) s)
    (hF1_far : ∀ b ∈ I1, IsFarFromConvex (F1 b) ε) :
    ∃ A : DetAlgo n, A.IsQueryBounded q ∧
      (1 / 3 : ℝ) ≤
        (∑ a ∈ I0, if detEval A (F0 a) then (1 : ℝ) else 0) / (I0.card : ℝ) -
        (∑ b ∈ I1, if detEval A (F1 b) then (1 : ℝ) else 0) / (I1.card : ℝ) := by
  classical
  let W : Finset (Fin n → ℝ) := I0.image F0 ∪ I1.image F1
  let w : (Fin n → ℝ) → ℝ := fun f =>
    ((I0.filter (fun a => F0 a = f)).card : ℝ) / (I0.card : ℝ) -
    ((I1.filter (fun b => F1 b = f)).card : ℝ) / (I1.card : ℝ)
  have hweight_sum : ∀ p : (Fin n → ℝ) → ℝ,
      ∑ f ∈ W, w f * p f =
        (∑ a ∈ I0, p (F0 a)) / (I0.card : ℝ) - (∑ b ∈ I1, p (F1 b)) / (I1.card : ℝ) := by
    intro p
    have hsum0 : ∑ f ∈ W, ((I0.filter (fun a => F0 a = f)).card : ℝ) / (I0.card : ℝ) * p f =
        (∑ a ∈ I0, p (F0 a)) / (I0.card : ℝ) := by
      have h1 : ∑ f ∈ W, ((I0.filter (fun a => F0 a = f)).card : ℝ) * p f =
          ∑ a ∈ I0, p (F0 a) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := I0) (t := W) (g := F0)
          (fun a ha => mem_union_left _ (mem_image_of_mem F0 ha))]
        refine sum_congr rfl fun f _ => ?_
        have hconst : ∑ a ∈ I0.filter (fun a => F0 a = f), p (F0 a) =
            ∑ _a ∈ I0.filter (fun a => F0 a = f), p f :=
          sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
        rw [hconst, sum_const, nsmul_eq_mul]
      rw [← h1, Finset.sum_div]
      refine sum_congr rfl fun f _ => by ring
    have hsum1 : ∑ f ∈ W, ((I1.filter (fun b => F1 b = f)).card : ℝ) / (I1.card : ℝ) * p f =
        (∑ b ∈ I1, p (F1 b)) / (I1.card : ℝ) := by
      have h1 : ∑ f ∈ W, ((I1.filter (fun b => F1 b = f)).card : ℝ) * p f =
          ∑ b ∈ I1, p (F1 b) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := I1) (t := W) (g := F1)
          (fun b hb => mem_union_right _ (mem_image_of_mem F1 hb))]
        refine sum_congr rfl fun f _ => ?_
        have hconst : ∑ b ∈ I1.filter (fun b => F1 b = f), p (F1 b) =
            ∑ _b ∈ I1.filter (fun b => F1 b = f), p f :=
          sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
        rw [hconst, sum_const, nsmul_eq_mul]
      rw [← h1, Finset.sum_div]
      refine sum_congr rfl fun f _ => by ring
    have hsplit : ∑ f ∈ W, w f * p f =
        (∑ f ∈ W, ((I0.filter (fun a => F0 a = f)).card : ℝ) / (I0.card : ℝ) * p f) -
        (∑ f ∈ W, ((I1.filter (fun b => F1 b = f)).card : ℝ) / (I1.card : ℝ) * p f) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun f _ => by dsimp only [w]; ring
    rw [hsplit, hsum0, hsum1]
  obtain ⟨A, hAq, hAle⟩ := yao_derandomize T hT.queryBounded W w
  refine ⟨A, hAq, ?_⟩
  rw [hweight_sum, hweight_sum] at hAle
  have hI0_pos : (0 : ℝ) < (I0.card : ℝ) := by exact_mod_cast hI0.card_pos
  have hI1_pos : (0 : ℝ) < (I1.card : ℝ) := by exact_mod_cast hI1.card_pos
  have havg0 : (2 / 3 : ℝ) ≤ (∑ a ∈ I0, acceptProb T (F0 a)) / (I0.card : ℝ) := by
    rw [le_div_iff₀ hI0_pos]
    calc (2 / 3 : ℝ) * (I0.card : ℝ) = ∑ _a ∈ I0, (2 / 3 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ I0, acceptProb T (F0 a) :=
            sum_le_sum fun a ha => hT.accept (F0 a) (hF0_deriv a ha) (hF0_cv a ha)
  have havg1 : (∑ b ∈ I1, acceptProb T (F1 b)) / (I1.card : ℝ) ≤ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ hI1_pos]
    calc ∑ b ∈ I1, acceptProb T (F1 b) ≤ ∑ _b ∈ I1, (1 / 3 : ℝ) :=
            sum_le_sum fun b hb => hT.reject (F1 b) (hF1_deriv b hb) (hF1_far b hb)
      _ = (1 / 3 : ℝ) * (I1.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-! ### Piecewise-Linear Stretching Reduction (Section 5, `main.tex:621-642`) -/

/-- Piecewise-linear stretching of `g : Fin s → ℝ` to `Fin n → ℝ` (`2 ≤ s ≤ n`), using step width
`k = n / s`: linearly interpolates between `g i` and `g (i + 1)` on `[i * k, (i + 1) * k)` for
`i < s - 1`, and extends with constant slope `(g (s - 1) - g (s - 2)) / k` on the remainder tail
`[(s - 1) * k, n)`. -/
noncomputable def stretchFunc (s n : ℕ) (hs : 2 ≤ s) (hns : s ≤ n) (g : Fin s → ℝ) : Fin n → ℝ :=
  let k := n / s
  have hk : 0 < k := Nat.div_pos hns (by omega)
  fun x =>
    if h : x.val < (s - 1) * k then
      let i := x.val / k
      let r := x.val % k
      have hi : i < s - 1 := (Nat.div_lt_iff_lt_mul hk).mpr h
      g ⟨i, by omega⟩ + ((r : ℝ) / (k : ℝ)) * (g ⟨i + 1, by omega⟩ - g ⟨i, by omega⟩)
    else
      g ⟨s - 1, by omega⟩ +
        (((x.val - (s - 1) * k : ℕ) : ℝ) / (k : ℝ)) *
          (g ⟨s - 1, by omega⟩ - g ⟨s - 2, by omega⟩)

/-- Exact discrete derivative of `stretchFunc s n hs hns g`: every step equals
`discreteDeriv g (min (j / k) (s - 2)) / k`. -/
theorem discreteDeriv_stretchFunc {s n : ℕ} (hs : 2 ≤ s) (hns : s ≤ n) (g : Fin s → ℝ)
    (j : Fin (n - 1)) :
    discreteDeriv (stretchFunc s n hs hns g) j =
      discreteDeriv g ⟨min (j.val / (n / s)) (s - 2), by omega⟩ / ((n / s : ℕ) : ℝ) := by
  rw [discreteDeriv_apply, discreteDeriv_apply]
  unfold stretchFunc
  dsimp only
  have hk : 0 < n / s := Nat.div_pos hns (by omega)
  have hk_r : ((n / s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  by_cases hj : j.val < (s - 1) * (n / s)
  · have hi_lt : j.val / (n / s) < s - 1 := (Nat.div_lt_iff_lt_mul hk).mpr hj
    have hmin : min (j.val / (n / s)) (s - 2) = j.val / (n / s) := Nat.min_eq_left (by omega)
    have hr_lt : j.val % (n / s) < n / s := Nat.mod_lt _ hk
    have hdm : (n / s) * (j.val / (n / s)) + j.val % (n / s) = j.val :=
      Nat.div_add_mod j.val (n / s)
    by_cases hrem : j.val % (n / s) + 1 < n / s
    · have hj1 : j.val + 1 < (s - 1) * (n / s) := by
        have : j.val + 1 = (n / s) * (j.val / (n / s)) + (j.val % (n / s) + 1) := by omega
        have : (j.val / (n / s) + 1) * (n / s) ≤ (s - 1) * (n / s) :=
          Nat.mul_le_mul_right (n / s) (by omega)
        nlinarith
      have hdiv1 : (j.val + 1) / (n / s) = j.val / (n / s) := by
        have h1 : j.val + 1 = (j.val % (n / s) + 1) + (n / s) * (j.val / (n / s)) := by omega
        rw [h1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hrem, zero_add]
      have hmod1 : (j.val + 1) % (n / s) = j.val % (n / s) + 1 := by
        have h1 : j.val + 1 = (j.val % (n / s) + 1) + (n / s) * (j.val / (n / s)) := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
      simp only [hj, hj1, ↓reduceDIte]
      have hfin0 : (⟨(j.val + 1) / (n / s), by omega⟩ : Fin s) = ⟨j.val / (n / s), by omega⟩ :=
        Fin.ext hdiv1
      have hfin1 : (⟨(j.val + 1) / (n / s) + 1, by omega⟩ : Fin s) =
          ⟨j.val / (n / s) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hfin2 : (⟨min (j.val / (n / s)) (s - 2), by omega⟩ : Fin s) =
          ⟨j.val / (n / s), by omega⟩ := Fin.ext hmin
      have hfin3 : (⟨min (j.val / (n / s)) (s - 2) + 1, by omega⟩ : Fin s) =
          ⟨j.val / (n / s) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin0, hfin1, hfin2, hfin3, hmod1]
      push_cast; field_simp [hk_r]; ring
    · have hr_eq : j.val % (n / s) + 1 = n / s := by omega
      have hj1_eq : j.val + 1 = (j.val / (n / s) + 1) * (n / s) := by nlinarith
      have hval1 : (if h : j.val + 1 < (s - 1) * (n / s) then
          g ⟨(j.val + 1) / (n / s), by have := (Nat.div_lt_iff_lt_mul hk).mpr h; omega⟩ +
            (((j.val + 1) % (n / s) : ℕ) : ℝ) / ((n / s : ℕ) : ℝ) *
              (g ⟨(j.val + 1) / (n / s) + 1, by have := (Nat.div_lt_iff_lt_mul hk).mpr h; omega⟩ -
                g ⟨(j.val + 1) / (n / s), by have := (Nat.div_lt_iff_lt_mul hk).mpr h; omega⟩)
        else
          g ⟨s - 1, by omega⟩ +
            ((((j.val + 1) - (s - 1) * (n / s) : ℕ) : ℝ) / ((n / s : ℕ) : ℝ)) *
              (g ⟨s - 1, by omega⟩ - g ⟨s - 2, by omega⟩)) = g ⟨j.val / (n / s) + 1, by omega⟩ := by
        by_cases hj1 : j.val + 1 < (s - 1) * (n / s)
        · simp only [hj1, ↓reduceDIte]
          have hdiv1 : (j.val + 1) / (n / s) = j.val / (n / s) + 1 := by
            rw [hj1_eq, Nat.mul_div_cancel _ hk]
          have hmod1 : (j.val + 1) % (n / s) = 0 := by rw [hj1_eq, Nat.mul_mod_left]
          have hfin : (⟨(j.val + 1) / (n / s), by
              have := (Nat.div_lt_iff_lt_mul hk).mpr hj1; omega⟩ : Fin s) =
              ⟨j.val / (n / s) + 1, by omega⟩ := Fin.ext hdiv1
          rw [hfin, hmod1]; simp
        · simp only [hj1, ↓reduceDIte]
          have hlast : j.val / (n / s) + 1 = s - 1 := by
            have : (s - 1) * (n / s) ≤ (j.val / (n / s) + 1) * (n / s) := by omega
            have := Nat.le_of_mul_le_mul_right this hk
            omega
          have hsub0 : j.val + 1 - (s - 1) * (n / s) = 0 := by rw [hj1_eq, hlast]; omega
          have hfin : (⟨s - 1, by omega⟩ : Fin s) = ⟨j.val / (n / s) + 1, by omega⟩ :=
            Fin.ext hlast.symm
          rw [hfin, hsub0]; simp
      simp only [hj, ↓reduceDIte]
      rw [hval1]
      have hfin2 : (⟨min (j.val / (n / s)) (s - 2), by omega⟩ : Fin s) =
          ⟨j.val / (n / s), by omega⟩ := Fin.ext hmin
      have hfin3 : (⟨min (j.val / (n / s)) (s - 2) + 1, by omega⟩ : Fin s) =
          ⟨j.val / (n / s) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin2, hfin3]
      have hr_r : ((j.val % (n / s) : ℕ) : ℝ) = ((n / s : ℕ) : ℝ) - 1 := by
        have : ((j.val % (n / s) + 1 : ℕ) : ℝ) = ((n / s : ℕ) : ℝ) := by exact_mod_cast hr_eq
        push_cast at this; linarith
      rw [hr_r]; field_simp [hk_r]; ring
  · have hj_ge : (s - 1) * (n / s) ≤ j.val := by omega
    have hj1 : ¬ (j.val + 1 < (s - 1) * (n / s)) := by omega
    have hdiv_ge : s - 1 ≤ j.val / (n / s) := (Nat.le_div_iff_mul_le hk).mpr hj_ge
    have hmin : min (j.val / (n / s)) (s - 2) = s - 2 := Nat.min_eq_right (by omega)
    simp only [hj, hj1, ↓reduceDIte]
    have hfin2 : (⟨min (j.val / (n / s)) (s - 2), by omega⟩ : Fin s) = ⟨s - 2, by omega⟩ :=
      Fin.ext hmin
    have hfin3 : (⟨min (j.val / (n / s)) (s - 2) + 1, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin2, hfin3]
    have hsub : j.val + 1 - (s - 1) * (n / s) = (j.val - (s - 1) * (n / s)) + 1 := by omega
    rw [hsub]; push_cast; field_simp [hk_r]; ring

/-- `stretchFunc s n hs hns g` has at most `s` distinct discrete derivatives. -/
theorem hasAtMostDerivs_stretchFunc {s n : ℕ} (hs : 2 ≤ s) (hns : s ≤ n) (g : Fin s → ℝ) :
    HasAtMostDerivs (stretchFunc s n hs hns g) s := by
  classical
  rw [hasAtMostDerivs_iff, numDiscreteDerivs_eq_card_image]
  have hsub : Finset.univ.image (discreteDeriv (stretchFunc s n hs hns g)) ⊆
      Finset.univ.image (fun i : Fin (s - 1) => discreteDeriv g i / ((n / s : ℕ) : ℝ)) := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [discreteDeriv_stretchFunc]
    exact mem_image.mpr ⟨⟨min (j.val / (n / s)) (s - 2), by omega⟩, mem_univ _, rfl⟩
  calc (Finset.univ.image (discreteDeriv (stretchFunc s n hs hns g))).card
      ≤ (Finset.univ.image (fun i : Fin (s - 1) =>
          discreteDeriv g i / ((n / s : ℕ) : ℝ))).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (s - 1))).card := card_image_le
    _ = s - 1 := by rw [card_univ, Fintype.card_fin]
    _ ≤ s := Nat.sub_le s 1

/-- `stretchFunc` preserves convexity. -/
theorem isConvex_stretchFunc {s n : ℕ} (hs : 2 ≤ s) (hns : s ≤ n) {g : Fin s → ℝ}
    (hg : IsConvex g) : IsConvex (stretchFunc s n hs hns g) := by
  rw [isConvex_iff_monotone_discreteDeriv] at hg ⊢
  intro i j hij
  rw [discreteDeriv_stretchFunc, discreteDeriv_stretchFunc]
  have hidx : (⟨min (i.val / (n / s)) (s - 2), by omega⟩ : Fin (s - 1)) ≤
      ⟨min (j.val / (n / s)) (s - 2), by omega⟩ := by
    change min (i.val / (n / s)) (s - 2) ≤ min (j.val / (n / s)) (s - 2)
    exact min_le_min_right _ (Nat.div_le_div_right hij)
  exact div_le_div_of_nonneg_right (hg hidx) (Nat.cast_nonneg _)

/-- Simulate a deterministic oracle algorithm `A : DetAlgo n` against `stretchFunc s n hs hns g`
using at most `2 * q` queries to `g : Fin s → ℝ`. -/
noncomputable def simStretch (s n : ℕ) (hs : 2 ≤ s) (hns : s ≤ n) (A : DetAlgo n) : DetAlgo s :=
  let k := n / s
  have hk : 0 < k := Nat.div_pos hns (by omega)
  Cslib.OracleComp.interpret (fun x =>
    if h : x.val < (s - 1) * k then
      let i := x.val / k
      let r := x.val % k
      have hi : i < s - 1 := (Nat.div_lt_iff_lt_mul hk).mpr h
      do
        let y0 ← Cslib.OracleComp.query (spec := funcSpec s) ⟨i, by omega⟩
        let y1 ← Cslib.OracleComp.query (spec := funcSpec s) ⟨i + 1, by omega⟩
        pure (y0 + ((r : ℝ) / (k : ℝ)) * (y1 - y0))
    else
      do
        let y0 ← Cslib.OracleComp.query (spec := funcSpec s) ⟨s - 2, by omega⟩
        let y1 ← Cslib.OracleComp.query (spec := funcSpec s) ⟨s - 1, by omega⟩
        pure (y1 + (((x.val - (s - 1) * k : ℕ) : ℝ) / (k : ℝ)) * (y1 - y0))) A

/-- `simStretch` multiplies the query complexity by at most `2`. -/
theorem isQueryBounded_simStretch {s n q : ℕ} (hs : 2 ≤ s) (hns : s ≤ n) {A : DetAlgo n}
    (hA : A.IsQueryBounded q) : (simStretch s n hs hns A).IsQueryBounded (2 * q) := by
  induction A using Cslib.OracleComp.induction generalizing q with
  | pure b =>
    unfold simStretch
    rw [Cslib.OracleComp.interpret_pure]
    exact .pure b (2 * q)
  | query_bind x cont ih =>
    have hcost := (Cslib.OracleComp.IsCostBounded.liftBind_iff).mp hA
    have hq1 : 1 ≤ q := hcost.1
    have hsub : ∀ y : ℝ, (cont y).IsQueryBounded (q - 1) := fun y => by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind] using hcost.2 y
    unfold simStretch
    rw [PFunctor.FreeM.bind_eq_bind, Cslib.OracleComp.interpret_bind,
      Cslib.OracleComp.interpret_query]
    dsimp only
    split_ifs
    · refine Cslib.OracleComp.IsCostBounded.mono
        (Cslib.OracleComp.IsCostBounded.bind (n := 2) (m := 2 * (q - 1)) ?_
          (fun y => ih y (hsub y))) (by omega)
      exact ((Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
          .pure _ 0).mono (by omega)
    · refine Cslib.OracleComp.IsCostBounded.mono
        (Cslib.OracleComp.IsCostBounded.bind (n := 2) (m := 2 * (q - 1)) ?_
          (fun y => ih y (hsub y))) (by omega)
      exact ((Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
          .pure _ 0).mono (by omega)

/-- Evaluating `simStretch s n hs hns A` on `g` equals evaluating `A` on `stretchFunc s n hs hns g`.
-/
theorem detEval_simStretch {s n : ℕ} (hs : 2 ≤ s) (hns : s ≤ n) (A : DetAlgo n) (g : Fin s → ℝ) :
    detEval (simStretch s n hs hns A) g = detEval A (stretchFunc s n hs hns g) := by
  induction A using Cslib.OracleComp.induction with
  | pure b =>
    unfold simStretch
    rw [Cslib.OracleComp.interpret_pure, detEval_pure, detEval_pure]
  | query_bind x cont ih =>
    have hstep : detEval (simStretch s n hs hns
          (PFunctor.FreeM.bind (Cslib.OracleComp.query x) cont)) g =
        detEval (simStretch s n hs hns (cont (stretchFunc s n hs hns g x))) g := by
      unfold simStretch
      rw [PFunctor.FreeM.bind_eq_bind, Cslib.OracleComp.interpret_bind,
        Cslib.OracleComp.interpret_query]
      dsimp only
      split_ifs with hx
      · rw [bind_assoc]
        simp_rw [bind_assoc, pure_bind]
        rw [detEval_query_bind, detEval_query_bind]
        have hval : stretchFunc s n hs hns g x =
            g ⟨x.val / (n / s), by
              have hk : 0 < n / s := Nat.div_pos hns (by omega)
              have := (Nat.div_lt_iff_lt_mul hk).mpr hx; omega⟩ +
            ((x.val % (n / s) : ℕ) : ℝ) / ((n / s : ℕ) : ℝ) *
              (g ⟨x.val / (n / s) + 1, by
                have hk : 0 < n / s := Nat.div_pos hns (by omega)
                have := (Nat.div_lt_iff_lt_mul hk).mpr hx; omega⟩ -
               g ⟨x.val / (n / s), by
                have hk : 0 < n / s := Nat.div_pos hns (by omega)
                have := (Nat.div_lt_iff_lt_mul hk).mpr hx; omega⟩) := by
          unfold stretchFunc; simp only [hx, ↓reduceDIte]
        rw [hval]
      · rw [bind_assoc]
        simp_rw [bind_assoc, pure_bind]
        rw [detEval_query_bind, detEval_query_bind]
        have hval : stretchFunc s n hs hns g x =
            g ⟨s - 1, by omega⟩ +
            (((x.val - (s - 1) * (n / s) : ℕ) : ℝ) / ((n / s : ℕ) : ℝ)) *
              (g ⟨s - 1, by omega⟩ - g ⟨s - 2, by omega⟩) := by
          unfold stretchFunc; simp only [hx, ↓reduceDIte]
        rw [hval]
    rw [hstep, PFunctor.FreeM.bind_eq_bind, detEval_query_bind, ih]

/-- Slice-farness criterion for `stretchFunc`: for `n ≥ 10 * s`, if every linearly interpolated
slice `(1 - α) * g i + α * g (i + 1)` (`α ∈ [0, 1]`) has Hamming distance at least
`(11 / 10) * ε * s` from every convex function on `Fin (s - 1)`, then `stretchFunc s n hs hns g`
is `ε`-far from convex on `Fin n`. -/
theorem isFarFromConvex_stretchFunc_of_slice_far {s n : ℕ} (hs : 2 ≤ s) (hns : 10 * s ≤ n)
    {ε D : ℝ} (hε0 : 0 < ε) (hD : (11 / 10 : ℝ) * ε * (s : ℝ) ≤ D) {g : Fin s → ℝ}
    (hslice : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ h : Fin (s - 1) → ℝ, IsConvex h →
      D ≤ ((Finset.univ.filter (fun i : Fin (s - 1) =>
        (1 - α) * g ⟨i.val, by omega⟩ + α * g ⟨i.val + 1, by omega⟩ ≠ h i)).card : ℝ)) :
    IsFarFromConvex (stretchFunc s n hs (by omega) g) ε := by
  classical
  set k := n / s
  have hk10 : 10 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hk_pos : 0 < k := by omega
  have hks_le : k * s ≤ n := Nat.div_mul_le_self n s
  have h10n : 10 * n ≤ 11 * (k * s) := by
    have hrem : n < (k + 1) * s := by
      have hdm : s * k + n % s = n := Nat.div_add_mod n s
      have hmod := Nat.mod_lt n (by omega : 0 < s)
      nlinarith
    nlinarith
  rw [isFarFromConvex_iff_hammingDist]
  intro h hh
  rw [hammingDist]
  let idxOf : Fin k → Fin (s - 1) → Fin n := fun r i =>
    ⟨i.val * k + r.val, by
      have hi : i.val + 1 ≤ s - 1 := i.isLt
      have hr : r.val < k := r.isLt
      have h1 : i.val * k + r.val < (s - 1) * k := by nlinarith
      have h2 : (s - 1) * k ≤ k * s := by
        rw [Nat.mul_comm k s]; exact Nat.mul_le_mul_right k (Nat.sub_le s 1)
      omega⟩
  let Sbad : Fin k → Finset (Fin n) := fun r =>
    (Finset.univ.filter (fun i : Fin (s - 1) =>
      stretchFunc s n hs (by omega) g (idxOf r i) ≠ h (idxOf r i))).image (idxOf r)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) Sbad := by
    intro r1 _ r2 _ hne
    change Disjoint (Sbad r1) (Sbad r2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i1, _, rfl⟩ := mem_image.mp hx1
    obtain ⟨i2, _, heq⟩ := mem_image.mp hx2
    have hval : i2.val * k + r2.val = i1.val * k + r1.val := congrArg Fin.val heq
    have hm1 : (i1.val * k + r1.val) % k = r1.val := by
      rw [Nat.mul_add_mod_of_lt r1.isLt]
    have hm2 : (i2.val * k + r2.val) % k = r2.val := by
      rw [Nat.mul_add_mod_of_lt r2.isLt]
    apply hne
    exact Fin.ext (by rw [← hm1, ← hm2, hval])
  have hsub_all : Finset.univ.biUnion Sbad ⊆
      Finset.univ.filter (fun x : Fin n => stretchFunc s n hs (by omega) g x ≠ h x) := by
    intro x hx
    obtain ⟨r, _, hxr⟩ := mem_biUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxr
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  have hper_r : ∀ r : Fin k, D ≤ ((Sbad r).card : ℝ) := by
    intro r
    have hinj : Function.Injective (idxOf r) := by
      intro i1 i2 heq
      have hval : i1.val * k + r.val = i2.val * k + r.val := congrArg Fin.val heq
      have hmul : i1.val * k = i2.val * k := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk_pos hmul)
    have hcard_eq : (Sbad r).card =
        (Finset.univ.filter (fun i : Fin (s - 1) =>
          stretchFunc s n hs (by omega) g (idxOf r i) ≠ h (idxOf r i))).card :=
      card_image_of_injective _ hinj
    rw [hcard_eq]
    let α : ℝ := (r.val : ℝ) / (k : ℝ)
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by
      dsimp only [α]
      rw [div_le_one (by exact_mod_cast hk_pos)]
      exact_mod_cast le_of_lt r.isLt
    have hcv_r : IsConvex (fun i : Fin (s - 1) => h (idxOf r i)) := by
      rw [isConvex_iff_mul] at hh ⊢
      intro a b c hab hbc
      have hab' : idxOf r a < idxOf r b := by
        change a.val * k + r.val < b.val * k + r.val
        have : a.val * k < b.val * k := Nat.mul_lt_mul_of_pos_right hab hk_pos
        omega
      have hbc' : idxOf r b < idxOf r c := by
        change b.val * k + r.val < c.val * k + r.val
        have : b.val * k < c.val * k := Nat.mul_lt_mul_of_pos_right hbc hk_pos
        omega
      have hmul := hh (idxOf r a) (idxOf r b) (idxOf r c) hab' hbc'
      have hd1 : ((idxOf r c).val : ℝ) - ((idxOf r b).val : ℝ) =
          (k : ℝ) * ((c.val : ℝ) - (b.val : ℝ)) := by
        dsimp only [idxOf]; push_cast; ring
      have hd2 : ((idxOf r b).val : ℝ) - ((idxOf r a).val : ℝ) =
          (k : ℝ) * ((b.val : ℝ) - (a.val : ℝ)) := by
        dsimp only [idxOf]; push_cast; ring
      rw [hd1, hd2] at hmul
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      nlinarith
    have heq_f : ∀ i : Fin (s - 1),
        stretchFunc s n hs (by omega) g (idxOf r i) =
          (1 - α) * g ⟨i.val, by omega⟩ + α * g ⟨i.val + 1, by omega⟩ := by
      intro i
      unfold stretchFunc
      dsimp only
      have hlt : (idxOf r i).val < (s - 1) * (n / s) := by
        dsimp only [idxOf]; have := i.isLt; have := r.isLt; change i.val * k + r.val < (s - 1) * k
        nlinarith
      simp only [hlt, ↓reduceDIte]
      have hdiv : (idxOf r i).val / (n / s) = i.val := by
        change (i.val * k + r.val) / k = i.val
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (idxOf r i).val % (n / s) = r.val := by
        change (i.val * k + r.val) % k = r.val
        exact Nat.mul_add_mod_of_lt r.isLt
      have hfin0 : (⟨(idxOf r i).val / (n / s), by
          have := (Nat.div_lt_iff_lt_mul hk_pos).mpr hlt; omega⟩ : Fin s) = ⟨i.val, by omega⟩ :=
        Fin.ext hdiv
      have hfin1 : (⟨(idxOf r i).val / (n / s) + 1, by
          have := (Nat.div_lt_iff_lt_mul hk_pos).mpr hlt; omega⟩ : Fin s) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin0, hfin1, hmod]
      dsimp only [α, k]; ring
    have hfilt_eq : Finset.univ.filter (fun i : Fin (s - 1) =>
          stretchFunc s n hs (by omega) g (idxOf r i) ≠ h (idxOf r i)) =
        Finset.univ.filter (fun i : Fin (s - 1) =>
          (1 - α) * g ⟨i.val, by omega⟩ + α * g ⟨i.val + 1, by omega⟩ ≠ h (idxOf r i)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, heq_f]
    rw [hfilt_eq]
    exact hslice α hα0 hα1 (fun i => h (idxOf r i)) hcv_r
  have hsum_card : (k : ℝ) * D ≤
      ((Finset.univ.filter (fun x : Fin n =>
        stretchFunc s n hs (by omega) g x ≠ h x)).card : ℝ) := by
    calc (k : ℝ) * D = ∑ _r : Fin k, D := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin k, ((Sbad r).card : ℝ) := sum_le_sum fun r _ => hper_r r
      _ = ((Finset.univ.biUnion Sbad).card : ℝ) := by
            rw [card_biUnion hdisj]; push_cast; rfl
      _ ≤ ((Finset.univ.filter (fun x : Fin n =>
            stretchFunc s n hs (by omega) g x ≠ h x)).card : ℝ) := by
            exact_mod_cast card_le_card hsub_all
  have h10n_r : 10 * (n : ℝ) ≤ 11 * ((k : ℝ) * (s : ℝ)) := by exact_mod_cast h10n
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmulD : (k : ℝ) * ((11 / 10 : ℝ) * ε * (s : ℝ)) ≤ (k : ℝ) * D :=
    mul_le_mul_of_nonneg_left hD hk_nonneg
  nlinarith

/-! ### Piecewise-Linear Block Base and Multi-Block Faber–Schauder Gluing -/

/-- Piecewise-linear convex base function on `ℕ` having constant discrete derivative `2 * j` on
block `[j * W, (j + 1) * W)` (`0 ≤ j < M`) and `2 * M` on the tail `x ≥ M * W`. -/
def blockBase (W M x : ℕ) : ℝ :=
  if x < M * W then
    let j : ℝ := ((x / W : ℕ) : ℝ)
    let r : ℝ := ((x % W : ℕ) : ℝ)
    j * (j - 1) * (W : ℝ) + 2 * j * r
  else
    (M : ℝ) * ((M : ℝ) - 1) * (W : ℝ) + 2 * (M : ℝ) * ((x - M * W : ℕ) : ℝ)

/-- Exact discrete derivative of `blockBase W M`: `2 * min (x / W) M`. -/
theorem blockBase_step {W M : ℕ} (hW : 1 ≤ W) (x : ℕ) :
    blockBase W M (x + 1) - blockBase W M x = 2 * ((min (x / W) M : ℕ) : ℝ) := by
  unfold blockBase
  by_cases hx : x < M * W
  · have hj_lt : x / W < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
    have hmin : min (x / W) M = x / W := Nat.min_eq_left (by omega)
    have hr_lt : x % W < W := Nat.mod_lt x (by omega)
    have hdm : W * (x / W) + x % W = x := Nat.div_add_mod x W
    by_cases hr1 : x % W + 1 < W
    · have hx1 : x + 1 < M * W := by
        have : (x / W + 1) * W ≤ M * W := Nat.mul_le_mul_right W (by omega)
        nlinarith
      have hdiv1 : (x + 1) / W = x / W := by
        have h1 : x + 1 = (x % W + 1) + W * (x / W) := by omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr1, zero_add]
      have hmod1 : (x + 1) % W = x % W + 1 := by
        have h1 : x + 1 = (x % W + 1) + W * (x / W) := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
      simp only [hx, hx1, ↓reduceIte, hdiv1, hmod1, hmin]
      push_cast; ring
    · have hr_eq : x % W + 1 = W := by omega
      have hx1_eq : x + 1 = (x / W + 1) * W := by nlinarith
      have hr_r : ((x % W : ℕ) : ℝ) = (W : ℝ) - 1 := by
        have : ((x % W + 1 : ℕ) : ℝ) = (W : ℝ) := by exact_mod_cast hr_eq
        push_cast at this; linarith
      have hval1 : (if x + 1 < M * W then
          (((x + 1) / W : ℕ) : ℝ) * ((((x + 1) / W : ℕ) : ℝ) - 1) * (W : ℝ) +
            2 * (((x + 1) / W : ℕ) : ℝ) * (((x + 1) % W : ℕ) : ℝ)
        else
          (M : ℝ) * ((M : ℝ) - 1) * (W : ℝ) + 2 * (M : ℝ) * ((x + 1 - M * W : ℕ) : ℝ)) =
        (((x / W : ℕ) : ℝ) + 1) * ((x / W : ℕ) : ℝ) * (W : ℝ) := by
        by_cases hx1 : x + 1 < M * W
        · simp only [hx1, ↓reduceIte]
          have hdiv1 : (x + 1) / W = x / W + 1 := by rw [hx1_eq, Nat.mul_div_cancel _ (by omega)]
          have hmod1 : (x + 1) % W = 0 := by rw [hx1_eq, Nat.mul_mod_left]
          rw [hdiv1, hmod1]; push_cast; ring
        · simp only [hx1, ↓reduceIte]
          have hlast : x / W + 1 = M := by
            have : M * W ≤ (x / W + 1) * W := by omega
            have := Nat.le_of_mul_le_mul_right this (by omega)
            omega
          have hsub0 : x + 1 - M * W = 0 := by rw [hx1_eq, hlast]; omega
          rw [hsub0, ← hlast]; push_cast; ring
      simp only [hx, ↓reduceIte, hmin]
      rw [hval1, hr_r]; ring
  · have hx_ge : M * W ≤ x := by omega
    have hx1 : ¬ (x + 1 < M * W) := by omega
    have hdiv_ge : M ≤ x / W := (Nat.le_div_iff_mul_le (by omega)).mpr hx_ge
    have hmin : min (x / W) M = M := Nat.min_eq_right hdiv_ge
    have hsub : x + 1 - M * W = (x - M * W) + 1 := by omega
    simp only [hx, hx1, ↓reduceIte, hmin, hsub]
    push_cast; ring

/-- Exact closed form of `blockBase W M (j * W + r)` for `j < M` and `r ≤ W`. -/
theorem blockBase_block_eq {W M j r : ℕ} (hW : 1 ≤ W) (hj : j < M) (hr : r ≤ W) :
    blockBase W M (j * W + r) =
      (j : ℝ) * ((j : ℝ) - 1) * (W : ℝ) + 2 * (j : ℝ) * (r : ℝ) := by
  induction r with
  | zero =>
    unfold blockBase
    have hlt : j * W < M * W := Nat.mul_lt_mul_of_pos_right hj (by omega)
    simp only [add_zero, hlt, ↓reduceIte, Nat.mul_div_cancel _ (by omega : 0 < W),
      Nat.mul_mod_left, Nat.cast_zero, mul_zero]
  | succ r ih =>
    have hstep := blockBase_step (W := W) (M := M) hW (j * W + r)
    have hih := ih (by omega)
    have hdiv : (j * W + r) / W = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmin : min ((j * W + r) / W) M = j := by rw [hdiv]; exact Nat.min_eq_left (by omega)
    rw [hmin] at hstep
    have hadd : j * W + (r + 1) = (j * W + r) + 1 := by omega
    rw [hadd]
    push_cast; linarith

/-- Multi-block Faber–Schauder gluing on `Fin s`: on block `j : Fin M`
(`[j * 2^L, (j + 1) * 2^L)`), adds `fsFunc L (vs j) / (2 * fsMaxSlope L)` to `blockBase (2^L) M`.
-/
noncomputable def glueFS (L M s : ℕ) (vs : Fin M → (Fin L → ℤ)) : Fin s → ℝ := fun x =>
  blockBase (2 ^ L) M x.val +
    if h : x.val < M * 2 ^ L then
      fsFunc L (vs ⟨x.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr h⟩)
        ⟨x.val % 2 ^ L, by have := Nat.mod_lt x.val (by positivity : 0 < 2 ^ L); omega⟩ /
        (2 * (fsMaxSlope L : ℝ))
    else 0

/-- Exact discrete derivative of `glueFS` on `Fin (s - 1)`. -/
theorem discreteDeriv_glueFS {L M s : ℕ} (vs : Fin M → (Fin L → ℤ)) (x : Fin (s - 1)) :
    discreteDeriv (glueFS L M s vs) x =
      if h : x.val < M * 2 ^ L then
        2 * ((x.val / 2 ^ L : ℕ) : ℝ) +
          discreteDeriv (fsFunc L (vs ⟨x.val / 2 ^ L,
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr h⟩))
            ⟨x.val % 2 ^ L, by have := Nat.mod_lt x.val (by positivity : 0 < 2 ^ L); omega⟩ /
            (2 * (fsMaxSlope L : ℝ))
      else 2 * (M : ℝ) := by
  rw [discreteDeriv_apply]
  unfold glueFS
  have hW : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have hbase := blockBase_step (W := 2 ^ L) (M := M) hW x.val
  by_cases hx : x.val < M * 2 ^ L
  · have hj_lt : x.val / 2 ^ L < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hx
    have hmin : min (x.val / 2 ^ L) M = x.val / 2 ^ L := Nat.min_eq_left (by omega)
    rw [hmin] at hbase
    have hr_lt : x.val % 2 ^ L < 2 ^ L := Nat.mod_lt x.val (by omega)
    have hdm : 2 ^ L * (x.val / 2 ^ L) + x.val % 2 ^ L = x.val := Nat.div_add_mod x.val (2 ^ L)
    simp only [hx, ↓reduceDIte]
    rw [discreteDeriv_apply]
    have hnext : (if h : x.val + 1 < M * 2 ^ L then
        fsFunc L (vs ⟨(x.val + 1) / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr h⟩)
          ⟨(x.val + 1) % 2 ^ L, by
            have := Nat.mod_lt (x.val + 1) (by positivity : 0 < 2 ^ L); omega⟩ /
          (2 * (fsMaxSlope L : ℝ))
      else 0) =
      fsFunc L (vs ⟨x.val / 2 ^ L, hj_lt⟩) ⟨x.val % 2 ^ L + 1, by omega⟩ /
        (2 * (fsMaxSlope L : ℝ)) := by
      by_cases hr1 : x.val % 2 ^ L + 1 < 2 ^ L
      · have hx1 : x.val + 1 < M * 2 ^ L := by
          have : (x.val / 2 ^ L + 1) * 2 ^ L ≤ M * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) (by omega)
          nlinarith
        have hdiv1 : (x.val + 1) / 2 ^ L = x.val / 2 ^ L := by
          have h1 : x.val + 1 = (x.val % 2 ^ L + 1) + 2 ^ L * (x.val / 2 ^ L) := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr1, zero_add]
        have hmod1 : (x.val + 1) % 2 ^ L = x.val % 2 ^ L + 1 := by
          have h1 : x.val + 1 = (x.val % 2 ^ L + 1) + 2 ^ L * (x.val / 2 ^ L) := by omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
        simp only [hx1, ↓reduceDIte]
        congr 2
        · exact congrArg vs (Fin.ext hdiv1)
        · exact Fin.ext hmod1
      · have hr_eq : x.val % 2 ^ L + 1 = 2 ^ L := by omega
        have hx1_eq : x.val + 1 = (x.val / 2 ^ L + 1) * 2 ^ L := by nlinarith
        have hend : fsFunc L (vs ⟨x.val / 2 ^ L, hj_lt⟩) ⟨x.val % 2 ^ L + 1, by omega⟩ = 0 := by
          have hfin : (⟨x.val % 2 ^ L + 1, by omega⟩ : Fin (2 ^ L + 1)) =
              ⟨2 ^ L, Nat.lt_succ_self (2 ^ L)⟩ := Fin.ext hr_eq
          rw [hfin]; exact fsFunc_end L _
        rw [hend, zero_div]
        split_ifs with hx1
        · have hmod0 : (x.val + 1) % 2 ^ L = 0 := by rw [hx1_eq, Nat.mul_mod_left]
          have hfin0 : (⟨(x.val + 1) % 2 ^ L, by omega⟩ : Fin (2 ^ L + 1)) =
              ⟨0, Nat.zero_lt_succ (2 ^ L)⟩ := Fin.ext hmod0
          rw [hfin0, fsFunc_zero, zero_div]
        · rfl
    rw [hnext]
    linarith [sub_div (fsFunc L (vs ⟨x.val / 2 ^ L, hj_lt⟩) ⟨x.val % 2 ^ L + 1, by omega⟩)
      (fsFunc L (vs ⟨x.val / 2 ^ L, hj_lt⟩) ⟨x.val % 2 ^ L, by omega⟩) (2 * (fsMaxSlope L : ℝ))]
  · have hx1 : ¬ (x.val + 1 < M * 2 ^ L) := by omega
    have hdiv_ge : M ≤ x.val / 2 ^ L := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmin : min (x.val / 2 ^ L) M = M := Nat.min_eq_right hdiv_ge
    rw [hmin] at hbase
    simp only [hx, hx1, ↓reduceDIte, add_zero]
    exact hbase

/-- If every block vector `vs j` lies in `fsBox0 L` (`L ≥ 5`), then `glueFS L M s vs` is convex on
`Fin s`. -/
theorem isConvex_glueFS {L M s : ℕ} (hL : 5 ≤ L)
    {vs : Fin M → (Fin L → ℤ)} (hvs : ∀ j : Fin M, vs j ∈ fsBox0 L) :
    IsConvex (glueFS L M s vs) := by
  rw [isConvex_iff_monotone_discreteDeriv]
  intro a b hab
  have hms_pos : (0 : ℝ) < (fsMaxSlope L : ℝ) := by exact_mod_cast fsMaxSlope_pos (by omega)
  have hsl : ∀ (j : Fin M) (r : Fin (2 ^ L + 1 - 1)),
      |discreteDeriv (fsFunc L (vs j)) r| / (2 * (fsMaxSlope L : ℝ)) ≤ 1 / 2 := by
    intro j r
    have hb := fsFunc_slope_bound (by omega) (abs_le_two_fsA_of_mem_fsBox0 (hvs j)) r
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [discreteDeriv_glueFS, discreteDeriv_glueFS]
  by_cases ha : a.val < M * 2 ^ L
  · by_cases hb : b.val < M * 2 ^ L
    · simp only [ha, hb, ↓reduceDIte]
      have hda_le_db : a.val / 2 ^ L ≤ b.val / 2 ^ L := Nat.div_le_div_right hab
      rcases eq_or_lt_of_le hda_le_db with heq | hlt
      · have hrem_le : a.val % 2 ^ L ≤ b.val % 2 ^ L := by
          have h1 := Nat.div_add_mod a.val (2 ^ L)
          have h2 := Nat.div_add_mod b.val (2 ^ L)
          rw [heq] at h1; omega
        have hcv := (isConvex_iff_monotone_discreteDeriv.mp
          (fsFunc_isConvex_of_mem_fsBox0 hL (hvs ⟨b.val / 2 ^ L,
            (Nat.div_lt_iff_lt_mul (by positivity)).mpr hb⟩)))
          (a := ⟨a.val % 2 ^ L, by have := Nat.mod_lt a.val (by positivity : 0 < 2 ^ L); omega⟩)
          (b := ⟨b.val % 2 ^ L, by have := Nat.mod_lt b.val (by positivity : 0 < 2 ^ L); omega⟩)
          hrem_le
        have hv_eq : vs ⟨a.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr ha⟩ =
            vs ⟨b.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hb⟩ :=
          congrArg vs (Fin.ext heq)
        rw [hv_eq, heq]
        have := div_le_div_of_nonneg_right hcv (by positivity : (0 : ℝ) ≤ 2 * (fsMaxSlope L : ℝ))
        linarith
      · have ha_abs : |discreteDeriv (fsFunc L
            (vs ⟨a.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr ha⟩))
            ⟨a.val % 2 ^ L, by have := Nat.mod_lt a.val (by positivity : 0 < 2 ^ L); omega⟩ /
            (2 * (fsMaxSlope L : ℝ))| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (fsMaxSlope L : ℝ))]
          exact hsl _ _
        have hb_abs : |discreteDeriv (fsFunc L
            (vs ⟨b.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hb⟩))
            ⟨b.val % 2 ^ L, by have := Nat.mod_lt b.val (by positivity : 0 < 2 ^ L); omega⟩ /
            (2 * (fsMaxSlope L : ℝ))| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (fsMaxSlope L : ℝ))]
          exact hsl _ _
        have ha_bd := abs_le.mp ha_abs
        have hb_bd := abs_le.mp hb_abs
        have hgap : ((a.val / 2 ^ L : ℕ) : ℝ) + 1 ≤ ((b.val / 2 ^ L : ℕ) : ℝ) := by
          exact_mod_cast hlt
        linarith
    · simp only [ha, hb, ↓reduceDIte]
      have ha_abs : |discreteDeriv (fsFunc L
          (vs ⟨a.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr ha⟩))
          ⟨a.val % 2 ^ L, by have := Nat.mod_lt a.val (by positivity : 0 < 2 ^ L); omega⟩ /
          (2 * (fsMaxSlope L : ℝ))| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (fsMaxSlope L : ℝ))]
        exact hsl _ _
      have ha_bd := abs_le.mp ha_abs
      have hja_lt : a.val / 2 ^ L < M := (Nat.div_lt_iff_lt_mul (by positivity)).mpr ha
      have hgap : ((a.val / 2 ^ L : ℕ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hja_lt
      linarith
  · have hb : ¬ (b.val < M * 2 ^ L) := by
      have : a.val ≤ b.val := hab; omega
    simp only [ha, hb, ↓reduceDIte, le_rfl]

/-- On any block `j : Fin M` with `vs j ∈ fsBox1 L tStar` (`5 ≤ L`, `4 ≤ tStar.val`), every
`α`-interpolated slice (`α ∈ [0, 1]`) of `glueFS L M s vs` disagrees with any convex
`h : Fin (s - 1) → ℝ` on at least `2^L / 4` indices inside block `j`. -/
theorem glueFS_slice_disagree_block {L M s : ℕ} (hL : 5 ≤ L) (hMW : M * 2 ^ L < s)
    {vs : Fin M → (Fin L → ℤ)} {j : Fin M} {tStar : Fin L} (htStar : 4 ≤ tStar.val)
    (hvj : vs j ∈ fsBox1 L tStar) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : Fin (s - 1) → ℝ) (hh : IsConvex h) :
    (2 ^ L : ℝ) / 4 ≤
      ((Finset.univ.filter (fun i : Fin (s - 1) =>
        j.val * 2 ^ L ≤ i.val ∧ i.val < (j.val + 1) * 2 ^ L ∧
          (1 - α) * glueFS L M s vs ⟨i.val, by omega⟩ +
            α * glueFS L M s vs ⟨i.val + 1, by omega⟩ ≠ h i)).card : ℝ) := by
  classical
  set W := 2 ^ L
  have hW : 1 ≤ W := Nat.one_le_pow L 2 (by decide)
  have hms_pos : (0 : ℝ) < (fsMaxSlope L : ℝ) := by exact_mod_cast fsMaxSlope_pos (by omega)
  have hjW_le : (j.val + 1) * W ≤ M * W := Nat.mul_le_mul_right W j.isLt
  let emb : Fin W → Fin (s - 1) := fun r => ⟨j.val * W + r.val, by
    have : j.val * W + r.val < (j.val + 1) * W := by have := r.isLt; nlinarith
    omega⟩
  let c0 : ℝ := (j.val : ℝ) * ((j.val : ℝ) - 1) * (W : ℝ) + 2 * (j.val : ℝ) * α
  let hScaled : Fin W → ℝ := fun r =>
    2 * (fsMaxSlope L : ℝ) * (h (emb r) - (c0 + 2 * (j.val : ℝ) * (r.val : ℝ)))
  have hhScaled_cv : IsConvex hScaled := by
    rw [isConvex_iff_mul] at hh ⊢
    intro a b c hab hbc
    have hab' : emb a < emb b := by change j.val * W + a.val < j.val * W + b.val; omega
    have hbc' : emb b < emb c := by change j.val * W + b.val < j.val * W + c.val; omega
    have hmul := hh (emb a) (emb b) (emb c) hab' hbc'
    have hd1 : ((emb c).val : ℝ) - ((emb b).val : ℝ) = (c.val : ℝ) - (b.val : ℝ) := by
      dsimp only [emb]; push_cast; ring
    have hd2 : ((emb b).val : ℝ) - ((emb a).val : ℝ) = (b.val : ℝ) - (a.val : ℝ) := by
      dsimp only [emb]; push_cast; ring
    rw [hd1, hd2] at hmul
    dsimp only [hScaled]
    nlinarith
  have hslice_eq : ∀ r : Fin W,
      (1 - α) * glueFS L M s vs ⟨(emb r).val, by omega⟩ +
        α * glueFS L M s vs ⟨(emb r).val + 1, by omega⟩ =
      c0 + 2 * (j.val : ℝ) * (r.val : ℝ) +
        fsFuncInterp L (vs j) α r / (2 * (fsMaxSlope L : ℝ)) := by
    intro r
    have hr_lt : r.val < W := r.isLt
    have hx_lt : j.val * W + r.val < M * W := by
      have : j.val * W + r.val < (j.val + 1) * W := by nlinarith
      omega
    have hval0 : glueFS L M s vs ⟨(emb r).val, by omega⟩ =
        (j.val : ℝ) * ((j.val : ℝ) - 1) * (W : ℝ) + 2 * (j.val : ℝ) * (r.val : ℝ) +
          fsFunc L (vs j) ⟨r.val, by omega⟩ / (2 * (fsMaxSlope L : ℝ)) := by
      unfold glueFS
      dsimp only [emb]
      change blockBase W M (j.val * W + r.val) +
          (if h : j.val * W + r.val < M * W then
            fsFunc L (vs ⟨(j.val * W + r.val) / W,
              (Nat.div_lt_iff_lt_mul (by positivity)).mpr h⟩)
              ⟨(j.val * W + r.val) % W, by
                have := Nat.mod_lt (j.val * W + r.val) (by positivity : 0 < W); omega⟩ /
              (2 * (fsMaxSlope L : ℝ))
          else 0) = _
      simp only [hx_lt, ↓reduceDIte]
      rw [blockBase_block_eq hW j.isLt (le_of_lt hr_lt)]
      have hdiv : (j.val * W + r.val) / W = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, add_zero]
      have hmod : (j.val * W + r.val) % W = r.val := Nat.mul_add_mod_of_lt hr_lt
      congr 3
      · exact congrArg vs (Fin.ext hdiv)
      · exact Fin.ext hmod
    have hval1 : glueFS L M s vs ⟨(emb r).val + 1, by omega⟩ =
        (j.val : ℝ) * ((j.val : ℝ) - 1) * (W : ℝ) + 2 * (j.val : ℝ) * ((r.val : ℝ) + 1) +
          fsFunc L (vs j) ⟨r.val + 1, by omega⟩ / (2 * (fsMaxSlope L : ℝ)) := by
      have hfin_eq : (⟨(emb r).val + 1, by omega⟩ : Fin s) =
          ⟨j.val * W + (r.val + 1), by have := (emb r).isLt; dsimp [emb] at this ⊢; omega⟩ :=
        Fin.ext (by dsimp [emb]; omega)
      rw [hfin_eq]
      unfold glueFS
      change blockBase W M (j.val * W + (r.val + 1)) +
          (if h : j.val * W + (r.val + 1) < M * W then
            fsFunc L (vs ⟨(j.val * W + (r.val + 1)) / W,
              (Nat.div_lt_iff_lt_mul (by positivity)).mpr h⟩)
              ⟨(j.val * W + (r.val + 1)) % W, by
                have := Nat.mod_lt (j.val * W + (r.val + 1)) (by positivity : 0 < W); omega⟩ /
              (2 * (fsMaxSlope L : ℝ))
          else 0) = _
      rw [blockBase_block_eq hW j.isLt (by omega)]
      push_cast
      congr 1
      by_cases hr1 : r.val + 1 < W
      · have hx1 : j.val * W + (r.val + 1) < M * W := by
          have : j.val * W + (r.val + 1) < (j.val + 1) * W := by nlinarith
          omega
        simp only [hx1, ↓reduceDIte]
        have hdiv : (j.val * W + (r.val + 1)) / W = j.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, add_zero]
        have hmod : (j.val * W + (r.val + 1)) % W = r.val + 1 := Nat.mul_add_mod_of_lt hr1
        congr 2
        · exact congrArg vs (Fin.ext hdiv)
        · exact Fin.ext hmod
      · have hr_eq : r.val + 1 = W := by omega
        have hend : fsFunc L (vs j) ⟨r.val + 1, by omega⟩ = 0 := by
          have hfin : (⟨r.val + 1, by omega⟩ : Fin (W + 1)) = ⟨W, Nat.lt_succ_self W⟩ :=
            Fin.ext hr_eq
          rw [hfin]; exact fsFunc_end L _
        rw [hend, zero_div]
        split_ifs with hx1
        · have hmod0 : (j.val * W + (r.val + 1)) % W = 0 := by
            rw [hr_eq, show j.val * W + W = (j.val + 1) * W by ring, Nat.mul_mod_left]
          have hfin0 : (⟨(j.val * W + (r.val + 1)) % W, by omega⟩ : Fin (W + 1)) =
              ⟨0, Nat.zero_lt_succ W⟩ := Fin.ext hmod0
          rw [hfin0, fsFunc_zero, zero_div]
        · rfl
    rw [hval0, hval1, fsFuncInterp_apply]
    dsimp only [c0]; ring
  have hfar := fsFunc_interp_far_of_mem_fsBox1 hL htStar hvj hα0 hα1 hScaled hhScaled_cv
  have hinj : Function.Injective emb := fun a b hab => by
    have : j.val * W + a.val = j.val * W + b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hcard_le : (Finset.univ.filter (fun r : Fin W =>
        fsFuncInterp L (vs j) α r ≠ hScaled r)).card ≤
      (Finset.univ.filter (fun i : Fin (s - 1) =>
        j.val * W ≤ i.val ∧ i.val < (j.val + 1) * W ∧
          (1 - α) * glueFS L M s vs ⟨i.val, by omega⟩ +
            α * glueFS L M s vs ⟨i.val + 1, by omega⟩ ≠ h i)).card := by
    calc (Finset.univ.filter (fun r : Fin W => fsFuncInterp L (vs j) α r ≠ hScaled r)).card
        = ((Finset.univ.filter (fun r : Fin W =>
            fsFuncInterp L (vs j) α r ≠ hScaled r)).image emb).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ _ := by
          refine card_le_card fun i hi => ?_
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
          have hne := (mem_filter.mp hr).2
          refine mem_filter.mpr ⟨mem_univ _, by dsimp [emb]; omega, by
            dsimp [emb]; have := r.isLt; nlinarith, fun heq => hne ?_⟩
          rw [hslice_eq r] at heq
          dsimp only [hScaled]
          have h2ms : (2 * (fsMaxSlope L : ℝ)) ≠ 0 := by positivity
          have : fsFuncInterp L (vs j) α r / (2 * (fsMaxSlope L : ℝ)) =
              h (emb r) - (c0 + 2 * (j.val : ℝ) * (r.val : ℝ)) := by linarith
          rw [← this]; field_simp [h2ms]
  have hcast : ((Finset.univ.filter (fun r : Fin W =>
        fsFuncInterp L (vs j) α r ≠ hScaled r)).card : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin (s - 1) =>
        j.val * W ≤ i.val ∧ i.val < (j.val + 1) * W ∧
          (1 - α) * glueFS L M s vs ⟨i.val, by omega⟩ +
            α * glueFS L M s vs ⟨i.val + 1, by omega⟩ ≠ h i)).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith


/-- Evaluation of `glueFS` inside the `M` active blocks (`x.val < M * 2^L`). -/
theorem glueFS_of_lt {L M s : ℕ} (vs : Fin M → (Fin L → ℤ))
    {x : Fin s} (hx : x.val < M * 2 ^ L) :
    glueFS L M s vs x = blockBase (2 ^ L) M x.val +
      fsFunc L (vs ⟨x.val / 2 ^ L, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx⟩)
        ⟨x.val % 2 ^ L, by have := Nat.mod_lt x.val (by positivity : 0 < 2 ^ L); omega⟩ /
        (2 * (fsMaxSlope L : ℝ)) := by
  unfold glueFS; simp only [hx, ↓reduceDIte]

/-- Evaluation of `glueFS` on the remainder tail (`M * 2^L ≤ x.val`). -/
theorem glueFS_of_ge {L M s : ℕ} (vs : Fin M → (Fin L → ℤ))
    {x : Fin s} (hx : M * 2 ^ L ≤ x.val) :
    glueFS L M s vs x = blockBase (2 ^ L) M x.val := by
  unfold glueFS
  have hnot : ¬ (x.val < M * 2 ^ L) := by omega
  simp only [hnot, ↓reduceDIte, add_zero]

end Papers.arxiv_2110_13012

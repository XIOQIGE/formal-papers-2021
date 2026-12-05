module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-norm TSP 1.78 Inapproximability (`main.tex:455-457, 683-710, 854-866`)

This module formalizes Section 3.2 and the Appendix of Farhadi–Toriello–Tetali
(`arXiv:2107.10454`):

* `LinePt`, `metricSpaceLinePt`: finite line pseudometrics and genuine real-line `MetricSpace`s.
* `canonicalLineRoute`, `visitTime_canonicalLineRoute`, `exists_canonicalLineRoute_le`: every route
  on a one-left-point line metric is coordinatewise dominated by one of the `R + 1` canonical
  turn-around routes.
* `theorem_allNorm_inapprox_appendix`: on the exact 150-point Appendix line pseudometric
  (`main.tex:858`), no route achieves $\le 1.78$-approximation across $\{L_1, L_2, L_\infty\}$.
* `theorem_allNorm_inapprox_metricSpace`: on a strictly distinct 150-point real-line `MetricSpace`,
  no route achieves $\le 1.78$-approximation across all positive-definite symmetric norms
  (`allnormTSPlowerbound`, independent of $P = NP$).
* `expLine_linf_ratio`: exact $L_\infty$ ratio $(2b^n - 1)/(b^n + 1)$ for the exponential line
  family (`main.tex:689-694`).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

section Inapproximability

/-- A point in a finite line pseudometric space induced by coordinates `x : Fin n → ℝ`. -/
@[ext]
structure LinePt {n : ℕ} (_x : Fin n → ℝ) where
  /-- Index of the point in `Fin n`. -/
  val : Fin n

/-- Equivalence between `LinePt x` and `Fin n`. -/
def linePtEquiv {n : ℕ} (x : Fin n → ℝ) : LinePt x ≃ Fin n where
  toFun := LinePt.val
  invFun := LinePt.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLinePt {n : ℕ} (x : Fin n → ℝ) : Fintype (LinePt x) :=
  Fintype.ofEquiv (Fin n) (linePtEquiv x).symm

instance instDecidableEqLinePt {n : ℕ} (x : Fin n → ℝ) : DecidableEq (LinePt x) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨LinePt.ext, congrArg LinePt.val⟩

/-- Cardinality of `LinePt x` is `n`. -/
@[simp]
theorem card_linePt {n : ℕ} (x : Fin n → ℝ) : Fintype.card (LinePt x) = n :=
  (Fintype.card_congr (linePtEquiv x)).trans (Fintype.card_fin n)

/-- Pseudometric `dist a b = |x a.val - x b.val|` on `LinePt x`. -/
noncomputable instance instPseudoMetricSpaceLinePt {n : ℕ} (x : Fin n → ℝ) :
    PseudoMetricSpace (LinePt x) :=
  PseudoMetricSpace.induced (fun p : LinePt x ↦ x p.val) inferInstance

/-- Explicit distance formula on `LinePt x`. -/
theorem dist_linePt {n : ℕ} {x : Fin n → ℝ} (a b : LinePt x) :
    dist a b = |x a.val - x b.val| :=
  rfl

/-- When `x : Fin n → ℝ` is injective (strictly distinct points on `ℝ`), `LinePt x` is a genuine
`MetricSpace` isometric to a finite subset of `ℝ`. -/
@[instance_reducible]
noncomputable def metricSpaceLinePt {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    MetricSpace (LinePt x) :=
  MetricSpace.induced (fun p : LinePt x ↦ x p.val) (fun _ _ h ↦ LinePt.ext (hx h)) inferInstance

/-- Underlying turn-around permutation on `Fin (R + 2)`: visits `1, 2, ..., k + 1`, then `0`,
then `k + 2, ..., R + 1`. -/
def canonicalPerm (R : ℕ) (k : Fin (R + 1)) : Fin (R + 2) ≃ Fin (R + 2) where
  toFun i :=
    if h0 : i.val = 0 then ⟨1, by omega⟩
    else if hle : i.val ≤ k.val then ⟨i.val + 1, by omega⟩
    else if heq : i.val = k.val + 1 then ⟨0, by omega⟩
    else ⟨i.val, by omega⟩
  invFun v :=
    if hv0 : v.val = 0 then ⟨k.val + 1, by omega⟩
    else if hv1 : v.val = 1 then ⟨0, by omega⟩
    else if hvle : v.val ≤ k.val + 1 then ⟨v.val - 1, by omega⟩
    else ⟨v.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hle : i.val ≤ k.val
      · have h3 : i.val + 1 ≤ k.val + 1 := by omega
        simp [h0, hle, h3]
      · by_cases heq : i.val = k.val + 1
        · simp [heq]
        · have h2 : i.val ≠ 1 := by omega
          have h3 : ¬ i.val ≤ k.val + 1 := by omega
          simp [h0, hle, heq, h2, h3]
  right_inv v := by
    apply Fin.ext
    dsimp only
    by_cases hv0 : v.val = 0
    · have h2 : ¬ k.val + 1 ≤ k.val := by omega
      simp [hv0, h2]
    · by_cases hv1 : v.val = 1
      · simp [hv1]
      · by_cases hvle : v.val ≤ k.val + 1
        · have h1 : v.val - 1 ≠ 0 := by omega
          have h2 : v.val - 1 ≤ k.val := by omega
          have h3 : v.val - 1 + 1 = v.val := by omega
          simp [hv0, hv1, hvle, h1, h2, h3]
        · have h1 : ¬ v.val ≤ k.val := by omega
          have h2 : v.val ≠ k.val + 1 := by omega
          simp [hv0, hv1, hvle, h1, h2]

/-- The canonical turn-around route `canonicalLineRoute x k` on a one-left-point line instance
`x : Fin (R + 2) → ℝ` (with `0` on the left, `1` the origin, and `2, ..., R + 1` on the right). -/
def canonicalLineRoute {R : ℕ} (x : Fin (R + 2) → ℝ) (k : Fin (R + 1)) :
    Route (LinePt x) ⟨⟨1, by omega⟩⟩ where
  order := (Fin.castOrderIso (card_linePt x)).toEquiv.trans
    ((canonicalPerm R k).trans (linePtEquiv x).symm)
  start_eq := by
    apply LinePt.ext
    apply Fin.ext
    simp [canonicalPerm, linePtEquiv]

private theorem canonicalLineRoute_order_val {R : ℕ} (x : Fin (R + 2) → ℝ) (k : Fin (R + 1))
    (i : Fin (Fintype.card (LinePt x))) :
    ((canonicalLineRoute x k).order i).val =
      canonicalPerm R k ⟨i.val, by have := card_linePt x; omega⟩ := by
  rfl

private theorem canonicalLineRoute_symm_val {R : ℕ} (x : Fin (R + 2) → ℝ) (k : Fin (R + 1))
    (v : LinePt x) :
    ((canonicalLineRoute x k).order.symm v).val = ((canonicalPerm R k).symm v.val).val := by
  rfl

/-- Closed-form visit times for `canonicalLineRoute x k` when `x 0 ≤ x 1` and the right points
are non-decreasing (`x 1 ≤ x 2 ≤ ... ≤ x (R + 1)`). -/
theorem visitTime_canonicalLineRoute {R : ℕ} {x : Fin (R + 2) → ℝ}
    (hleft : x ⟨0, by omega⟩ ≤ x ⟨1, by omega⟩)
    (hright : ∀ i : Fin R, x ⟨1, by omega⟩ ≤ x ⟨i.val + 2, by omega⟩)
    (hmono : ∀ i j : Fin R, i ≤ j → x ⟨i.val + 2, by omega⟩ ≤ x ⟨j.val + 2, by omega⟩)
    (k : Fin (R + 1)) :
    let lastR : ℝ := if h : k.val = 0 then x ⟨1, by omega⟩ else x ⟨k.val + 1, by omega⟩
    let tZero : ℝ := (lastR - x ⟨1, by omega⟩) + (lastR - x ⟨0, by omega⟩)
    (visitTime (canonicalLineRoute x k) ⟨⟨1, by omega⟩⟩ = 0) ∧
    (visitTime (canonicalLineRoute x k) ⟨⟨0, by omega⟩⟩ = tZero) ∧
    (∀ j : Fin R, j.val < k.val →
      visitTime (canonicalLineRoute x k) ⟨⟨j.val + 2, by omega⟩⟩ =
        x ⟨j.val + 2, by omega⟩ - x ⟨1, by omega⟩) ∧
    (∀ j : Fin R, k.val ≤ j.val →
      visitTime (canonicalLineRoute x k) ⟨⟨j.val + 2, by omega⟩⟩ =
        tZero + (x ⟨j.val + 2, by omega⟩ - x ⟨0, by omega⟩)) := by
  have hcard : Fintype.card (LinePt x) = R + 2 := card_linePt x
  set σ := canonicalLineRoute x k
  -- Step times for `0 ≤ i ≤ k`: `stepTime σ i = x (i + 1) - x 1`.
  have hstep_le : ∀ (i : ℕ) (hi : i ≤ k.val),
      stepTime σ ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ - x ⟨1, by omega⟩ := by
    intro i
    induction i with
    | zero => intro _; rw [stepTime_zero]; ring
    | succ i ih =>
      intro hi
      rw [stepTime_succ σ (by omega), ih (by omega), dist_linePt,
        canonicalLineRoute_order_val, canonicalLineRoute_order_val]
      have h1 : canonicalPerm R k ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
        apply Fin.ext
        by_cases h0 : i = 0
        · simp [canonicalPerm, h0]
        · simp [canonicalPerm, h0, show i ≤ k.val by omega]
      have h2 : canonicalPerm R k ⟨i + 1, by omega⟩ = ⟨i + 2, by omega⟩ := by
        apply Fin.ext
        simp [canonicalPerm, show i + 1 ≤ k.val by omega]
      rw [h1, h2]
      have hle : x ⟨i + 1, by omega⟩ ≤ x ⟨i + 2, by omega⟩ := by
        by_cases h0 : i = 0
        · subst h0; exact hright ⟨0, by omega⟩
        · have hm := hmono ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
          have hi1 : (⟨i - 1 + 2, by omega⟩ : Fin (R + 2)) = ⟨i + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hi1] at hm
      rw [abs_of_nonpos (by linarith)]
      ring
  -- Step time at `k + 1` (visiting `0`).
  have hstep_turn : stepTime σ ⟨k.val + 1, by omega⟩ =
      ((if h : k.val = 0 then x ⟨1, by omega⟩ else x ⟨k.val + 1, by omega⟩) - x ⟨1, by omega⟩) +
      ((if h : k.val = 0 then x ⟨1, by omega⟩ else x ⟨k.val + 1, by omega⟩) - x ⟨0, by omega⟩) := by
    rw [stepTime_succ σ (by omega), hstep_le k.val le_rfl, dist_linePt,
      canonicalLineRoute_order_val, canonicalLineRoute_order_val]
    have h1 : canonicalPerm R k ⟨k.val, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
      apply Fin.ext
      by_cases h0 : k.val = 0
      · simp [canonicalPerm, h0]
      · simp [canonicalPerm, h0]
    have h2 : canonicalPerm R k ⟨k.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [canonicalPerm]
    rw [h1, h2]
    have hge : x ⟨0, by omega⟩ ≤ x ⟨k.val + 1, by omega⟩ := by
      by_cases h0 : k.val = 0
      · simpa [h0] using hleft
      · have hr := hleft.trans (hright ⟨k.val - 1, by omega⟩)
        have hk1 : (⟨k.val - 1 + 2, by omega⟩ : Fin (R + 2)) = ⟨k.val + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hk1] at hr
    rw [abs_of_nonneg (by linarith)]
    split_ifs with h0
    · simp [h0]
    · rfl
  -- Step times for `k + 1 ≤ i < R + 2`.
  have hstep_gt : ∀ (d : ℕ) (hd : k.val + 1 + d < R + 2),
      stepTime σ ⟨k.val + 1 + d, by omega⟩ =
        stepTime σ ⟨k.val + 1, by omega⟩ +
          (x (if d = 0 then ⟨0, by omega⟩ else ⟨k.val + 1 + d, hd⟩) - x ⟨0, by omega⟩) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hsucc := stepTime_succ σ (i := k.val + 1 + d) (by omega)
      have heq : (⟨k.val + 1 + (d + 1), by omega⟩ : Fin (Fintype.card (LinePt x))) =
          ⟨k.val + 1 + d + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hsucc, ih (by omega), dist_linePt,
        canonicalLineRoute_order_val, canonicalLineRoute_order_val]
      have h2 : canonicalPerm R k ⟨k.val + 1 + d + 1, by omega⟩ =
          ⟨k.val + 1 + d + 1, by omega⟩ := by
        apply Fin.ext
        have ha : ¬ k.val + 1 + d + 1 = 0 := by omega
        have hb : ¬ k.val + 1 + d + 1 ≤ k.val := by omega
        have hc : ¬ k.val + 1 + d + 1 = k.val + 1 := by omega
        simp only [canonicalPerm, Equiv.coe_fn_mk, ha, hb, hc, ↓reduceDIte]
      rw [h2]
      by_cases hd0 : d = 0
      · subst hd0
        have h1 : canonicalPerm R k ⟨k.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; simp [canonicalPerm]
        rw [h1]
        have hge : x ⟨0, by omega⟩ ≤ x ⟨k.val + 2, by omega⟩ :=
          hleft.trans (hright ⟨k.val, by omega⟩)
        have hidx : (⟨k.val + 1 + 0 + 1, by omega⟩ : Fin (R + 2)) = ⟨k.val + 2, by omega⟩ :=
          Fin.ext (by dsimp)
        simp only [↓reduceIte, sub_self, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hidx' : (⟨k.val + 1 + (0 + 1), hd⟩ : Fin (R + 2)) = ⟨k.val + 2, by omega⟩ :=
          Fin.ext (by dsimp)
        rw [hidx, hidx', abs_of_nonpos (by linarith)]
        ring
      · have h1 : canonicalPerm R k ⟨k.val + 1 + d, by omega⟩ = ⟨k.val + 1 + d, by omega⟩ := by
          apply Fin.ext
          have ha : ¬ k.val + 1 + d = 0 := by omega
          have hb : ¬ k.val + 1 + d ≤ k.val := by omega
          have hc : ¬ k.val + 1 + d = k.val + 1 := by omega
          simp only [canonicalPerm, Equiv.coe_fn_mk, ha, hb, hc, ↓reduceDIte]
        rw [h1]
        have hle : x ⟨k.val + 1 + d, by omega⟩ ≤ x ⟨k.val + 1 + d + 1, by omega⟩ := by
          have hm := hmono ⟨k.val + d - 1, by omega⟩ ⟨k.val + d, by omega⟩
            (Fin.mk_le_mk.mpr (by omega))
          have hi1 : (⟨k.val + d - 1 + 2, by omega⟩ : Fin (R + 2)) = ⟨k.val + 1 + d, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hi2 : (⟨k.val + d + 2, by omega⟩ : Fin (R + 2)) = ⟨k.val + 1 + d + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [hi1, hi2] at hm
        have hidx' : (⟨k.val + 1 + (d + 1), hd⟩ : Fin (R + 2)) = ⟨k.val + 1 + d + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hd0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rw [hidx', abs_of_nonpos (by linarith)]
        ring
  refine ⟨visitTime_start σ, ?_, ?_, ?_⟩
  · have hsym : σ.order.symm ⟨⟨0, by omega⟩⟩ = ⟨k.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [canonicalLineRoute_symm_val]
      simp [canonicalPerm]
    rw [visitTime_eq_stepTime_symm, hsym, hstep_turn]
  · intro j hjk
    have hsym : σ.order.symm ⟨⟨j.val + 2, by omega⟩⟩ = ⟨j.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [canonicalLineRoute_symm_val]
      have ha : ¬ j.val + 2 = 0 := by omega
      have hb : ¬ j.val + 2 = 1 := by omega
      have hc : j.val + 2 ≤ k.val + 1 := by omega
      simp only [canonicalPerm, Equiv.coe_fn_symm_mk, ha, hb, hc, ↓reduceDIte]
      omega
    rw [visitTime_eq_stepTime_symm, hsym, hstep_le (j.val + 1) (by omega)]
  · intro j hkj
    have hsym : σ.order.symm ⟨⟨j.val + 2, by omega⟩⟩ = ⟨j.val + 2, by omega⟩ := by
      apply Fin.ext
      rw [canonicalLineRoute_symm_val]
      have ha : ¬ j.val + 2 = 0 := by omega
      have hb : ¬ j.val + 2 = 1 := by omega
      have hc : ¬ j.val + 2 ≤ k.val + 1 := by omega
      simp only [canonicalPerm, Equiv.coe_fn_symm_mk, ha, hb, hc, ↓reduceDIte]
    rw [visitTime_eq_stepTime_symm, hsym]
    set d := j.val + 1 - k.val
    have hd_pos : d ≠ 0 := by omega
    have hidx : (⟨j.val + 2, by omega⟩ : Fin (Fintype.card (LinePt x))) =
        ⟨k.val + 1 + d, by omega⟩ := Fin.ext (by dsimp [d]; omega)
    rw [hidx, hstep_gt d (by omega), hstep_turn]
    simp only [hd_pos, ↓reduceIte]
    have hidx2 : (⟨k.val + 1 + d, by omega⟩ : Fin (R + 2)) = ⟨j.val + 2, by omega⟩ :=
      Fin.ext (by dsimp [d]; omega)
    rw [hidx2]

/-- **Line-metric dominance lemma**: On any one-left-point line metric, EVERY arbitrary feasible
route `σ` is coordinatewise dominated by one of the `R + 1` canonical turn-around routes
`canonicalLineRoute x k`. -/
theorem exists_canonicalLineRoute_le {R : ℕ} {x : Fin (R + 2) → ℝ}
    (hleft : x ⟨0, by omega⟩ ≤ x ⟨1, by omega⟩)
    (hright : ∀ i : Fin R, x ⟨1, by omega⟩ ≤ x ⟨i.val + 2, by omega⟩)
    (hmono : ∀ i j : Fin R, i ≤ j → x ⟨i.val + 2, by omega⟩ ≤ x ⟨j.val + 2, by omega⟩)
    (σ : Route (LinePt x) ⟨⟨1, by omega⟩⟩) :
    ∃ k : Fin (R + 1), ∀ v : LinePt x, visitTime (canonicalLineRoute x k) v ≤ visitTime σ v := by
  let Sbefore : Finset (Fin R) :=
    Finset.univ.filter fun i : Fin R ↦
      σ.order.symm ⟨⟨i.val + 2, by omega⟩⟩ < σ.order.symm ⟨⟨0, by omega⟩⟩
  let k : Fin (R + 1) :=
    if hne : Sbefore.Nonempty then ⟨(Sbefore.max' hne).val + 1, by omega⟩
    else ⟨0, Nat.zero_lt_succ R⟩
  refine ⟨k, fun v ↦ ?_⟩
  have hcanon := visitTime_canonicalLineRoute hleft hright hmono k
  have h0_le : visitTime (canonicalLineRoute x k) ⟨⟨0, by omega⟩⟩ ≤
      visitTime σ ⟨⟨0, by omega⟩⟩ := by
    rw [hcanon.2.1]
    by_cases hne : Sbefore.Nonempty
    · set imax := Sbefore.max' hne
      have hk_eq : k.val = imax.val + 1 := by simp [k, hne, imax]
      have hne0 : k.val ≠ 0 := by omega
      have hbefore : σ.order.symm ⟨⟨imax.val + 2, by omega⟩⟩ ≤ σ.order.symm ⟨⟨0, by omega⟩⟩ :=
        (Finset.mem_filter.mp (Finset.max'_mem Sbefore hne)).2.le
      have h1 := dist_start_le_visitTime σ ⟨⟨imax.val + 2, by omega⟩⟩
      have h2 := visitTime_add_dist_le_of_le σ hbefore
      rw [dist_linePt] at h1 h2
      have hge1 : x ⟨1, by omega⟩ ≤ x ⟨imax.val + 2, by omega⟩ := hright imax
      have hge0 : x ⟨0, by omega⟩ ≤ x ⟨imax.val + 2, by omega⟩ := hleft.trans hge1
      rw [abs_of_nonpos (by linarith)] at h1
      rw [abs_of_nonneg (by linarith)] at h2
      have hidx : (⟨k.val + 1, by omega⟩ : Fin (R + 2)) = ⟨imax.val + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [hne0, ↓reduceDIte, hidx]
      linarith
    · have hk0 : k.val = 0 := by simp [k, hne]
      have h1 := dist_start_le_visitTime σ ⟨⟨0, by omega⟩⟩
      rw [dist_linePt, abs_of_nonneg (by linarith)] at h1
      simp only [hk0, ↓reduceDIte]
      linarith
  by_cases hv0 : v.val.val = 0
  · have hv : v = ⟨⟨0, by omega⟩⟩ := LinePt.ext (Fin.ext hv0)
    exact hv ▸ h0_le
  · by_cases hv1 : v.val.val = 1
    · have hv : v = ⟨⟨1, by omega⟩⟩ := LinePt.ext (Fin.ext hv1)
      rw [hv, visitTime_start, visitTime_start]
    · set j : Fin R := ⟨v.val.val - 2, by omega⟩
      have hv : v = ⟨⟨j.val + 2, by omega⟩⟩ := LinePt.ext (Fin.ext (by dsimp [j]; omega))
      rw [hv]
      by_cases hjk : j.val < k.val
      · rw [hcanon.2.2.1 j hjk]
        have h1 := dist_start_le_visitTime σ ⟨⟨j.val + 2, by omega⟩⟩
        rw [dist_linePt, abs_of_nonpos (by linarith [hright j])] at h1
        linarith
      · push Not at hjk
        rw [hcanon.2.2.2 j hjk]
        have hjnot : j ∉ Sbefore := by
          intro hmem
          have hne : Sbefore.Nonempty := ⟨j, hmem⟩
          have hle := Finset.le_max' Sbefore j hmem
          have hk_eq : k.val = (Sbefore.max' hne).val + 1 := by simp [k, hne]
          have : j.val ≤ (Sbefore.max' hne).val := hle
          omega
        have hafter : σ.order.symm ⟨⟨0, by omega⟩⟩ ≤ σ.order.symm ⟨⟨j.val + 2, by omega⟩⟩ := by
          by_contra hlt
          push Not at hlt
          exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have h2 := visitTime_add_dist_le_of_le σ hafter
        rw [dist_linePt, abs_of_nonpos (by linarith [hleft.trans (hright j)])] at h2
        rw [hcanon.2.1] at h0_le
        linarith

/-! ### Exact O(n) chunked single-pass kernel certificate for 150-point line instances -/

/-- Chunk 0 (37 points) of the exact 150-point Appendix line instance (`main.tex:858`). -/
def appendixRight0 : List ℕ :=
  [202, 204, 206, 208, 210, 212, 214, 216, 217, 218, 219, 220, 221,
   222, 223, 224, 225, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246,
   250, 254, 258, 262, 266, 270, 274, 278, 282]

/-- Chunk 1 (37 points) of the exact 150-point Appendix line instance (`main.tex:858`). -/
def appendixRight1 : List ℕ :=
  [286, 289, 292, 295, 298, 301, 304, 307, 310, 313, 316, 316, 316, 316, 316,
   316, 316, 316, 316, 316, 316, 322, 328, 334, 340, 346, 352, 358, 364, 370,
   376, 382, 388, 394, 400, 406, 412]

/-- Chunk 2 (37 points) of the exact 150-point Appendix line instance (`main.tex:858`). -/
def appendixRight2 : List ℕ :=
  [418, 424, 430, 436, 446, 456, 466, 476, 486, 496, 506, 516, 526, 536, 540,
   544, 548, 552, 556, 560, 564, 568, 572, 576, 595, 614, 633, 652, 671, 690,
   709, 728, 747, 766, 775, 784, 793]

/-- Chunk 3 (37 points) of the exact 150-point Appendix line instance (`main.tex:858`). -/
def appendixRight3 : List ℕ :=
  [802, 811, 820, 829, 838, 847, 856, 888, 920, 952, 984, 1016, 1048, 1080,
   1112, 1144, 1176, 1199, 1222, 1245, 1268, 1291, 1314, 1337, 1360, 1383,
   1406, 1519, 1632, 1745, 1858, 1971, 2084, 2197, 2310, 2423, 2536]

/-- Right-side coordinates (148 points) of the exact 150-point Appendix line instance
(`main.tex:858`, left point `0`, origin `s = 200`). -/
def appendixRightList : List ℕ :=
  appendixRight0 ++ appendixRight1 ++ appendixRight2 ++ appendixRight3

/-- Chunk 0 (37 points) of the strictly distinct real-line `MetricSpace` instance. -/
def distinctRight0 : List ℕ :=
  [20200, 20400, 20600, 20800, 21000, 21200, 21400, 21600, 21700, 21800, 21900, 22000,
   22100, 22200, 22300, 22400, 22500, 22600, 22800, 23000, 23200, 23400, 23600, 23800,
   24000, 24200, 24400, 24600, 25000, 25400, 25800, 26200, 26600, 27000, 27400, 27800, 28200]

/-- Chunk 1 (37 points) of the strictly distinct real-line `MetricSpace` instance. -/
def distinctRight1 : List ℕ :=
  [28600, 28900, 29200, 29500, 29800, 30100, 30400, 30700, 31000, 31300, 31600, 31601,
   31602, 31603, 31604, 31605, 31606, 31607, 31608, 31609, 31610, 32200, 32800, 33400,
   34000, 34600, 35200, 35800, 36400, 37000, 37600, 38200, 38800, 39400, 40000, 40600, 41200]

/-- Chunk 2 (37 points) of the strictly distinct real-line `MetricSpace` instance. -/
def distinctRight2 : List ℕ :=
  [41800, 42400, 43000, 43600, 44600, 45600, 46600, 47600, 48600, 49600, 50600, 51600,
   52600, 53600, 54000, 54400, 54800, 55200, 55600, 56000, 56400, 56800, 57200, 57600,
   59500, 61400, 63300, 65200, 67100, 69000, 70900, 72800, 74700, 76600, 77500, 78400, 79300]

/-- Chunk 3 (37 points) of the strictly distinct real-line `MetricSpace` instance. -/
def distinctRight3 : List ℕ :=
  [80200, 81100, 82000, 82900, 83800, 84700, 85600, 88800, 92000, 95200, 98400, 101600,
   104800, 108000, 111200, 114400, 117600, 119900, 122200, 124500, 126800, 129100, 131400,
   133700, 136000, 138300, 140600, 151900, 163200, 174500, 185800, 197100, 208400, 219700,
   231000, 242300, 253600]

/-- Strictly distinct right-side coordinates (148 points, left point `0`, origin `s = 20000`),
scaled by `100` from `appendixRightList` with the 11 copies of `316` separated by `0..10`. -/
def distinctRightList : List ℕ :=
  distinctRight0 ++ distinctRight1 ++ distinctRight2 ++ distinctRight3

/-- Coordinate array `Fin (r.length + 2) → ℝ` with left point `0`, origin `s`, and right points
from `r`. -/
def lineCoordsOfRight (s : ℕ) (r : List ℕ) (i : Fin (r.length + 2)) : ℝ :=
  if h0 : i.val = 0 then 0
  else if h1 : i.val = 1 then (s : ℝ)
  else (r[i.val - 2]'(by omega) : ℝ)

/-- Exact natural-number $L_1$ value of canonical route `k` from prefix/suffix moments. -/
def momentL1 (s k lastR p1 s1 m : ℕ) : ℕ :=
  let tZero := 2 * lastR - s
  tZero + (p1 - k * s) + (m * tZero + s1)

/-- Exact natural-number squared $L_2$ norm of canonical route `k` from prefix/suffix moments. -/
def momentL2Sq (s k lastR p1 p2 s1 s2 m : ℕ) : ℕ :=
  let tZero := 2 * lastR - s
  tZero ^ 2 + (p2 + k * s ^ 2 - 2 * s * p1) + (m * tZero ^ 2 + 2 * tZero * s1 + s2)

/-- Exact natural-number $L_\infty$ norm of canonical route `k` from `lastR`, `lastX`, and `m`. -/
def momentLInf (s lastR lastX m : ℕ) : ℕ :=
  let tZero := 2 * lastR - s
  if m = 0 then tZero else tZero + lastX

/-- Single-pass prefix checker for a chunk of `suf` (without evaluating the trailing empty state),
using an explicit remaining-length accumulator `m` so kernel evaluation stays $O(|chunk|)$. -/
def checkCertChunk (strict : Bool) (s lastX l1Ref l2Ref linfRef : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, _, _, _, _, [] => true
  | k, lastR, p1, p2, s1, s2, m, x :: xs =>
    let ok := decide (178 * l1Ref < 100 * momentL1 s k lastR p1 s1 m ∨
      31684 * l2Ref < 10000 * momentL2Sq s k lastR p1 p2 s1 s2 m ∨
      178 * linfRef < 100 * momentLInf s lastR lastX m)
    let hord := if strict then decide (lastR < x) else decide (lastR ≤ x)
    ok && hord &&
      checkCertChunk strict s lastX l1Ref l2Ref linfRef
        (k + 1) x (p1 + x) (p2 + x ^ 2) (s1 - x) (s2 - x ^ 2) (m - 1) xs

/-- Full single-pass verifier over `suf`, including the final split `d = suf.length`. -/
def checkCertStep (strict : Bool) (s lastX l1Ref l2Ref linfRef : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | k, lastR, p1, p2, s1, s2, m, [] =>
    decide (178 * l1Ref < 100 * momentL1 s k lastR p1 s1 m ∨
      31684 * l2Ref < 10000 * momentL2Sq s k lastR p1 p2 s1 s2 m ∨
      178 * linfRef < 100 * momentLInf s lastR lastX m)
  | k, lastR, p1, p2, s1, s2, m, x :: xs =>
    let ok := decide (178 * l1Ref < 100 * momentL1 s k lastR p1 s1 m ∨
      31684 * l2Ref < 10000 * momentL2Sq s k lastR p1 p2 s1 s2 m ∨
      178 * linfRef < 100 * momentLInf s lastR lastX m)
    let hord := if strict then decide (lastR < x) else decide (lastR ≤ x)
    ok && hord &&
      checkCertStep strict s lastX l1Ref l2Ref linfRef
        (k + 1) x (p1 + x) (p2 + x ^ 2) (s1 - x) (s2 - x ^ 2) (m - 1) xs

private theorem getLastD_eq_getLast (d : ℕ) :
    ∀ (l : List ℕ) (h : l ≠ []), l.getLastD d = l.getLast h
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: tl, _ => getLastD_eq_getLast d (b :: tl) (List.cons_ne_nil _ _)

private theorem getLastD_append_singleton (l : List ℕ) (x d : ℕ) :
    (l ++ [x]).getLastD d = x := by
  rw [getLastD_eq_getLast d _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
    List.getLast_append_singleton]

private theorem getLastD_append_of_ne_nil (a b : List ℕ) (d : ℕ) (hb : b ≠ []) :
    (a ++ b).getLastD d = b.getLastD d := by
  rw [getLastD_eq_getLast d _ (List.append_ne_nil_of_right_ne_nil _ hb),
    getLastD_eq_getLast d b hb, List.getLast_append_of_ne_nil _ hb]

private theorem checkCertStep_append (strict : Bool) (s lastX l1Ref l2Ref linfRef : ℕ) :
    ∀ (a b : List ℕ) (k lastR p1 p2 s1 s2 m : ℕ),
      a.sum ≤ s1 → (a.map (· ^ 2)).sum ≤ s2 → a.length ≤ m →
      checkCertChunk strict s lastX l1Ref l2Ref linfRef k lastR p1 p2 s1 s2 m a = true →
      checkCertStep strict s lastX l1Ref l2Ref linfRef
        (k + a.length) (a.getLastD lastR) (p1 + a.sum) (p2 + (a.map (· ^ 2)).sum)
        (s1 - a.sum) (s2 - (a.map (· ^ 2)).sum) (m - a.length) b = true →
      checkCertStep strict s lastX l1Ref l2Ref linfRef k lastR p1 p2 s1 s2 m (a ++ b) = true
  | [], b, k, lastR, p1, p2, s1, s2, m, _, _, _, _, hb => by simpa using hb
  | x :: xs, b, k, lastR, p1, p2, s1, s2, m, hs1, hs2, hm, ha, hb => by
    simp only [checkCertChunk, Bool.and_eq_true] at ha
    simp only [List.cons_append, checkCertStep, Bool.and_eq_true]
    refine ⟨ha.1, ?_⟩
    have hs1' : xs.sum ≤ s1 - x := by simp only [List.sum_cons] at hs1; omega
    have hs2' : (xs.map (· ^ 2)).sum ≤ s2 - x ^ 2 := by
      simp only [List.map_cons, List.sum_cons] at hs2; omega
    have hm' : xs.length ≤ m - 1 := by simp only [List.length_cons] at hm; omega
    have hlast : (x :: xs).getLastD lastR = xs.getLastD x := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [getLastD_eq_getLast lastR _ (List.cons_ne_nil _ _),
          getLastD_eq_getLast x _ (List.cons_ne_nil _ _)]
        rfl
    have hb' : checkCertStep strict s lastX l1Ref l2Ref linfRef
        (k + 1 + xs.length) (xs.getLastD x) (p1 + x + xs.sum)
        (p2 + x ^ 2 + (xs.map (· ^ 2)).sum)
        (s1 - x - xs.sum) (s2 - x ^ 2 - (xs.map (· ^ 2)).sum) (m - 1 - xs.length) b = true := by
      have hk : k + 1 + xs.length = k + (x :: xs).length := by simp; omega
      have hp1 : p1 + x + xs.sum = p1 + (x :: xs).sum := by simp; omega
      have hp2 : p2 + x ^ 2 + (xs.map (· ^ 2)).sum = p2 + ((x :: xs).map (· ^ 2)).sum := by
        simp; omega
      have hsub1 : s1 - x - xs.sum = s1 - (x :: xs).sum := by simp [Nat.sub_sub]
      have hsub2 : s2 - x ^ 2 - (xs.map (· ^ 2)).sum = s2 - ((x :: xs).map (· ^ 2)).sum := by
        simp [Nat.sub_sub]
      have hsubm : m - 1 - xs.length = m - (x :: xs).length := by
        simp [Nat.sub_sub, Nat.add_comm]
      rwa [hk, ← hlast, hp1, hp2, hsub1, hsub2, hsubm]
    exact checkCertStep_append strict s lastX l1Ref l2Ref linfRef
      xs b (k + 1) x (p1 + x) (p2 + x ^ 2) (s1 - x) (s2 - x ^ 2) (m - 1) hs1' hs2' hm' ha.2 hb'

private theorem sum_sub_cast_eq (s : ℕ) :
    ∀ l : List ℕ, (∀ y ∈ l, s ≤ y) →
      (l.map fun y : ℕ ↦ (y : ℝ) - s).sum = ((l.sum - l.length * s : ℕ) : ℝ) ∧
      l.length * s ≤ l.sum
  | [], _ => by simp
  | x :: xs, hall => by
    have hx : s ≤ x := hall x List.mem_cons_self
    obtain ⟨ih_eq, ih_le⟩ := sum_sub_cast_eq s xs (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy))
    have hle : (xs.length + 1) * s ≤ x + xs.sum := by nlinarith
    refine ⟨?_, by simpa [List.length_cons, List.sum_cons] using hle⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih_eq]
    rw [Nat.cast_sub ih_le, Nat.cast_sub hle]
    push_cast
    ring

private theorem sum_sub_sq_cast_eq (s : ℕ) :
    ∀ l : List ℕ,
      (l.map fun y : ℕ ↦ ((y : ℝ) - s) ^ 2).sum =
        (((l.map (· ^ 2)).sum + l.length * s ^ 2 - 2 * s * l.sum : ℕ) : ℝ) ∧
      2 * s * l.sum ≤ (l.map (· ^ 2)).sum + l.length * s ^ 2
  | [] => by simp
  | x :: xs => by
    obtain ⟨ih_eq, ih_le⟩ := sum_sub_sq_cast_eq s xs
    have h1 : 2 * s * x ≤ x ^ 2 + s ^ 2 := by
      have hz : 2 * (s : ℤ) * x ≤ (x : ℤ) ^ 2 + (s : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((x : ℤ) - (s : ℤ))]
      exact_mod_cast hz
    have hle : 2 * s * (x + xs.sum) ≤
        (x ^ 2 + (xs.map (· ^ 2)).sum) + (xs.length + 1) * s ^ 2 := by nlinarith
    refine ⟨?_, by simpa [List.map_cons, List.sum_cons, List.length_cons] using hle⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih_eq]
    rw [Nat.cast_sub ih_le, Nat.cast_sub hle]
    push_cast
    ring

private theorem sum_add_cast_eq (t : ℕ) :
    ∀ l : List ℕ,
      (l.map fun y : ℕ ↦ (t : ℝ) + y).sum = ((l.length * t + l.sum : ℕ) : ℝ)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_add_cast_eq t xs]
    push_cast
    ring

private theorem sum_add_sq_cast_eq (t : ℕ) :
    ∀ l : List ℕ,
      (l.map fun y : ℕ ↦ ((t : ℝ) + y) ^ 2).sum =
        ((l.length * t ^ 2 + 2 * t * l.sum + (l.map (· ^ 2)).sum : ℕ) : ℝ)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_add_sq_cast_eq t xs]
    push_cast
    ring

/-- Soundness of `checkCertStep`: if `checkCertStep` returns `true` on `(pref, suf)`, then
`lastR :: suf` is (strictly/weakly) increasing and EVERY intermediate split `d ≤ suf.length`
satisfies the `(L1, L2, L∞)` certificate inequality. -/
private theorem checkCertStep_sound (strict : Bool) (s lastX l1Ref l2Ref linfRef : ℕ) :
    ∀ (suf pref : List ℕ) (lastR : ℕ),
      lastR = pref.getLastD s →
      checkCertStep strict s lastX l1Ref l2Ref linfRef
        pref.length lastR pref.sum (pref.map (· ^ 2)).sum
        suf.sum (suf.map (· ^ 2)).sum suf.length suf = true →
      (List.Pairwise (if strict then (· < ·) else (· ≤ ·)) (lastR :: suf)) ∧
      (∀ d : ℕ, d ≤ suf.length →
        let pref' := pref ++ suf.take d
        let suf' := suf.drop d
        let lastR' := pref'.getLastD s
        let l1 := momentL1 s pref'.length lastR' pref'.sum suf'.sum suf'.length
        let l2 := momentL2Sq s pref'.length lastR' pref'.sum (pref'.map (· ^ 2)).sum
          suf'.sum (suf'.map (· ^ 2)).sum suf'.length
        let linf := momentLInf s lastR' lastX suf'.length
        178 * l1Ref < 100 * l1 ∨ 31684 * l2Ref < 10000 * l2 ∨ 178 * linfRef < 100 * linf)
  | [], pref, lastR, hlast, hchk => by
    simp only [checkCertStep, List.length_nil, List.sum_nil, List.map_nil,
      decide_eq_true_eq] at hchk
    refine ⟨List.pairwise_singleton _ _, fun d hd ↦ ?_⟩
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by simpa only [List.length_nil] using hd)
    subst hd0
    simpa [hlast] using hchk
  | x :: xs, pref, lastR, hlast, hchk => by
    simp only [checkCertStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hok, hord⟩, hrec⟩
    have hrec' : checkCertStep strict s lastX l1Ref l2Ref linfRef
        (pref ++ [x]).length x (pref ++ [x]).sum ((pref ++ [x]).map (· ^ 2)).sum
        xs.sum (xs.map (· ^ 2)).sum xs.length xs = true := by
      simpa [List.length_append, List.sum_append, List.map_append, List.sum_cons,
        Nat.add_sub_cancel_left] using hrec
    have hlast_next : x = (pref ++ [x]).getLastD s := (getLastD_append_singleton pref x s).symm
    obtain ⟨hpw_xs, hcert_xs⟩ :=
      checkCertStep_sound strict s lastX l1Ref l2Ref linfRef xs (pref ++ [x]) x hlast_next hrec'
    constructor
    · refine List.pairwise_cons.mpr ⟨?_, hpw_xs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · cases strict <;> simpa using hord
      · have hxy := (List.pairwise_cons.mp hpw_xs).1 y hmem
        cases strict
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hord hxy ⊢
          exact hord.trans hxy
        · simp only [↓reduceIte, decide_eq_true_eq] at hord hxy ⊢
          exact hord.trans hxy
    · intro d hd
      cases d with
      | zero =>
        simpa [hlast] using hok
      | succ d =>
        have h1 := hcert_xs d (by simp at hd; omega)
        have htake : pref ++ (x :: xs).take (d + 1) = (pref ++ [x]) ++ xs.take d := by
          simp [List.append_assoc]
        have hdrop : (x :: xs).drop (d + 1) = xs.drop d := rfl
        simpa only [htake, hdrop] using h1

/-- Bridge from `checkCertStep = true` to the full 1.78 all-norm inapproximability theorem on
`LinePt (lineCoordsOfRight s r)`. -/
private theorem line_inapprox_of_checkCertStep (strict : Bool) (s : ℕ) (r : List ℕ)
    (hr_pos : 0 < r.length) (hs_strict : strict = true → 0 < s)
    (hstep : checkCertStep strict s (r.getLastD s)
      (momentL1 s r.length (r.getLastD s) r.sum 0 0)
      (momentL2Sq s r.length (r.getLastD s) r.sum (r.map (· ^ 2)).sum 0 0 0)
      (momentLInf s s (r.getLastD s) r.length)
      0 s 0 0 r.sum (r.map (· ^ 2)).sum r.length r = true) :
    let x := lineCoordsOfRight s r
    (strict = true → Function.Injective x) ∧
    ∀ σ : Route (LinePt x) ⟨⟨1, by omega⟩⟩,
      ∃ p : ℝ≥0∞, (p = 1 ∨ p = 2 ∨ p = ⊤) ∧
        ∃ σ' : Route (LinePt x) ⟨⟨1, by omega⟩⟩,
          (1.78 : ℝ) * lpCost p σ' < lpCost p σ := by
  intro x
  obtain ⟨hpw, hall_k⟩ :=
    checkCertStep_sound strict s (r.getLastD s)
      (momentL1 s r.length (r.getLastD s) r.sum 0 0)
      (momentL2Sq s r.length (r.getLastD s) r.sum (r.map (· ^ 2)).sum 0 0 0)
      (momentLInf s s (r.getLastD s) r.length)
      r [] s rfl (by simpa using hstep)
  have hpw_le : (s :: r).Pairwise (· ≤ ·) := by
    cases strict
    · simpa using hpw
    · exact hpw.imp fun h ↦ le_of_lt h
  have hright_nat : ∀ i : Fin r.length, s ≤ r[i.val] := fun i ↦
    (List.pairwise_cons.mp hpw_le).1 _ (List.getElem_mem _)
  have hmono_nat : ∀ i j : Fin r.length, i ≤ j → r[i.val] ≤ r[j.val] := fun i j hij ↦ by
    rcases (hij : i.val ≤ j.val).eq_or_lt with heq | hlt
    · simp [heq]
    · exact List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpw_le).2
        i.val j.val i.isLt j.isLt hlt
  have hleft : x ⟨0, by omega⟩ ≤ x ⟨1, by omega⟩ := by
    simp [x, lineCoordsOfRight]
  have hright : ∀ i : Fin r.length, x ⟨1, by omega⟩ ≤ x ⟨i.val + 2, by omega⟩ := fun i ↦ by
    have h10 : (1 : ℕ) ≠ 0 := by norm_num
    simp only [x, lineCoordsOfRight, h10, ↓reduceDIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, show i.val + 2 ≠ 1 by omega, Nat.add_sub_cancel]
    exact_mod_cast hright_nat i
  have hrmono : ∀ i j : Fin r.length, i ≤ j →
      x ⟨i.val + 2, by omega⟩ ≤ x ⟨j.val + 2, by omega⟩ := fun i j hij ↦ by
    simp only [x, lineCoordsOfRight, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceDIte, show i.val + 2 ≠ 1 by omega, show j.val + 2 ≠ 1 by omega, Nat.add_sub_cancel]
    exact_mod_cast hmono_nat i j hij
  constructor
  · -- Injectivity when `strict = true`.
    intro hstr
    have hs_pos : 0 < s := hs_strict hstr
    subst hstr
    have hpw_lt : (s :: r).Pairwise (· < ·) := by simpa using hpw
    let natCoord : Fin (r.length + 2) → ℕ := fun i ↦
      if h0 : i.val = 0 then 0 else if h1 : i.val = 1 then s else r[i.val - 2]'(by omega)
    have hx_eq : ∀ i, x i = (natCoord i : ℝ) := fun i ↦ by
      dsimp only [x, lineCoordsOfRight, natCoord]
      split_ifs <;> simp
    have hstrict_nat : StrictMono natCoord := by
      intro a b hab
      have hab' : a.val < b.val := hab
      dsimp only [natCoord]
      by_cases ha0 : a.val = 0
      · have hb0 : b.val ≠ 0 := by omega
        by_cases hb1 : b.val = 1
        · simp [ha0, hb1, hs_pos]
        · simp only [ha0, hb0, hb1, ↓reduceDIte]
          exact lt_of_lt_of_le hs_pos (hright_nat ⟨b.val - 2, by omega⟩)
      · by_cases ha1 : a.val = 1
        · have hb0 : b.val ≠ 0 := by omega
          have hb1 : b.val ≠ 1 := by omega
          simp only [ha1, hb0, hb1, ↓reduceDIte]
          exact (List.pairwise_cons.mp hpw_lt).1 _ (List.getElem_mem _)
        · have hb0 : b.val ≠ 0 := by omega
          have hb1 : b.val ≠ 1 := by omega
          simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
          exact List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpw_lt).2
            (a.val - 2) (b.val - 2) (by omega) (by omega) (by omega)
    intro a b hab
    rw [hx_eq a, hx_eq b] at hab
    exact hstrict_nat.injective (Nat.cast_injective hab)
  · -- 1.78 inapproximability across `{L1, L2, L∞}`.
    intro σ
    obtain ⟨k, hk_dom⟩ := exists_canonicalLineRoute_le hleft hright hrmono σ
    have hlastR_eq : ∀ q : Fin (r.length + 1),
        ((r.take q.val).getLastD s : ℝ) =
          if h : q.val = 0 then x ⟨1, by omega⟩ else x ⟨q.val + 1, by omega⟩ := fun q ↦ by
      by_cases h0 : q.val = 0
      · simp [h0, x, lineCoordsOfRight]
      · simp only [h0, ↓reduceDIte, x, lineCoordsOfRight, show q.val + 1 ≠ 0 by omega,
          show q.val + 1 ≠ 1 by omega]
        have hlen : (r.take q.val).length = q.val := List.length_take_of_le (by omega)
        have hne : r.take q.val ≠ [] := by
          intro hnil; rw [hnil] at hlen; simp at hlen; omega
        rw [getLastD_eq_getLast s _ hne, List.getLast_eq_getElem]
        simp only [hlen, List.getElem_take]
        congr 2
    have hs_le_lastR : ∀ q : Fin (r.length + 1), s ≤ (r.take q.val).getLastD s := fun q ↦ by
      by_cases h0 : q.val = 0
      · simp [h0]
      · have hlen : (r.take q.val).length = q.val := List.length_take_of_le (by omega)
        have hne : r.take q.val ≠ [] := by
          intro hnil; rw [hnil] at hlen; simp at hlen; omega
        rw [getLastD_eq_getLast s _ hne, List.getLast_eq_getElem]
        simp only [hlen, List.getElem_take]
        exact hright_nat ⟨q.val - 1, by omega⟩
    have htZero_cast : ∀ q : Fin (r.length + 1),
        ((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) =
          ((if h : q.val = 0 then x ⟨1, by omega⟩ else x ⟨q.val + 1, by omega⟩) -
            x ⟨1, by omega⟩) +
          ((if h : q.val = 0 then x ⟨1, by omega⟩ else x ⟨q.val + 1, by omega⟩) -
            x ⟨0, by omega⟩) := fun q ↦ by
      have hle := hs_le_lastR q
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, hlastR_eq q]
      simp only [x, lineCoordsOfRight, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
      ring
    have hsum_split : ∀ (q : Fin (r.length + 1)) (f : ℝ → ℝ),
        ∑ v : LinePt x, f (visitTime (canonicalLineRoute x q) v) =
          f ((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) + f 0 +
          ((r.take q.val).map fun y : ℕ ↦ f ((y : ℝ) - s)).sum +
          ((r.drop q.val).map fun y : ℕ ↦
            f (((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) + y)).sum := by
      intro q f
      have hc := visitTime_canonicalLineRoute hleft hright hrmono q
      rw [← Equiv.sum_comp (linePtEquiv x).symm]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [linePtEquiv, Equiv.coe_fn_symm_mk]
      have h0 : f (visitTime (canonicalLineRoute x q) ⟨0⟩) =
          f ((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) := by
        change f (visitTime (canonicalLineRoute x q) ⟨⟨0, by omega⟩⟩) = _
        rw [hc.2.1, htZero_cast q]
      have h1 : f (visitTime (canonicalLineRoute x q) ⟨Fin.succ 0⟩) = f 0 := by
        change f (visitTime (canonicalLineRoute x q) ⟨⟨1, by omega⟩⟩) = _
        rw [hc.1]
      have htail : ∑ i : Fin r.length,
          f (visitTime (canonicalLineRoute x q) ⟨i.succ.succ⟩) =
          ((r.take q.val).map fun y : ℕ ↦ f ((y : ℝ) - s)).sum +
          ((r.drop q.val).map fun y : ℕ ↦
            f (((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) + y)).sum := by
        have hlist : (List.ofFn fun j : Fin r.length ↦
            f (visitTime (canonicalLineRoute x q) ⟨j.succ.succ⟩)) =
            ((r.take q.val).map fun y : ℕ ↦ f ((y : ℝ) - s)) ++
            ((r.drop q.val).map fun y : ℕ ↦
              f (((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) + y)) := by
          refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
          have hj : j < r.length := by simpa using hj1
          simp only [List.getElem_ofFn]
          have hsucc : (⟨j, hj⟩ : Fin r.length).succ.succ = ⟨j + 2, by omega⟩ := Fin.ext rfl
          rw [hsucc]
          by_cases hlt : j < q.val
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map, List.getElem_take]
            rw [hc.2.2.1 ⟨j, hj⟩ hlt]
            simp [x, lineCoordsOfRight, show j + 2 ≠ 1 by omega]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_take, min_eq_left (by omega : q.val ≤ r.length),
              List.getElem_map, List.getElem_drop]
            rw [hc.2.2.2 ⟨j, hj⟩ (by dsimp only; omega)]
            conv_lhs => rw [← htZero_cast q]
            have hidx : q.val + (j - q.val) = j := by omega
            simp [x, lineCoordsOfRight, show j + 2 ≠ 1 by omega, hidx]
        rw [← List.sum_ofFn, hlist, List.sum_append]
      rw [h0, h1, htail]
      ring
    have hL1_eq : ∀ q : Fin (r.length + 1),
        lpCost 1 (canonicalLineRoute x q) =
          (momentL1 s (r.take q.val).length ((r.take q.val).getLastD s)
            (r.take q.val).sum (r.drop q.val).sum (r.drop q.val).length : ℝ) := fun q ↦ by
      rw [lpCost_eq_rpow_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
      have hs1 := hsum_split q id
      simp only [id_eq] at hs1
      rw [hs1]
      have htake_ge : ∀ y ∈ r.take q.val, s ≤ y := fun y hy ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hy)
        exact hright_nat ⟨idx, hidx⟩
      rw [(sum_sub_cast_eq s _ htake_ge).1, sum_add_cast_eq]
      unfold momentL1
      simp only [Nat.cast_add, Nat.cast_mul]
      ring
    have hL2_eq : ∀ q : Fin (r.length + 1),
        (lpCost 2 (canonicalLineRoute x q)) ^ 2 =
          (momentL2Sq s (r.take q.val).length ((r.take q.val).getLastD s)
            (r.take q.val).sum ((r.take q.val).map (· ^ 2)).sum
            (r.drop q.val).sum ((r.drop q.val).map (· ^ 2)).sum
              (r.drop q.val).length : ℝ) := fun q ↦ by
      rw [lpCost_eq_rpow_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hpow1 : (((∑ v : LinePt x, visitTime (canonicalLineRoute x q) v ^ 2) ^
          (1 / (2 : ℝ))) ^ 2) = ∑ v : LinePt x, visitTime (canonicalLineRoute x q) v ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        norm_num
      rw [hpow1]
      have hs2 := hsum_split q (· ^ 2)
      rw [hs2, (sum_sub_sq_cast_eq s _).1, sum_add_sq_cast_eq]
      unfold momentL2Sq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hLInf_eq : ∀ q : Fin (r.length + 1),
        lpCost ⊤ (canonicalLineRoute x q) =
          (momentLInf s ((r.take q.val).getLastD s) (r.getLastD s) (r.drop q.val).length : ℝ) := by
      intro q
      rw [lpCost_top_eq_ciSup]
      have hc := visitTime_canonicalLineRoute hleft hright hrmono q
      have hne_r : r ≠ [] := List.ne_nil_of_length_pos hr_pos
      have hlastX_eq : (r.getLastD s : ℝ) = x ⟨r.length + 1, by omega⟩ := by
        rw [getLastD_eq_getLast s r hne_r, List.getLast_eq_getElem]
        have ha : ¬ r.length + 1 = 0 := by omega
        have hb : ¬ r.length + 1 = 1 := by omega
        simp only [x, lineCoordsOfRight, ha, hb, ↓reduceDIte]
        congr 2
      have hlastX_ge : ∀ j : Fin r.length, r[j.val] ≤ r.getLastD s := fun j ↦ by
        rw [getLastD_eq_getLast s r hne_r, List.getLast_eq_getElem]
        exact hmono_nat j ⟨r.length - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      have : Nonempty (LinePt x) := ⟨⟨⟨0, by omega⟩⟩⟩
      unfold momentLInf
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun v ↦ ?_
        by_cases hv1 : v.val.val = 1
        · have hv : v = ⟨⟨1, by omega⟩⟩ := LinePt.ext (Fin.ext hv1)
          rw [hv, hc.1]; positivity
        · by_cases hv0 : v.val.val = 0
          · have hv : v = ⟨⟨0, by omega⟩⟩ := LinePt.ext (Fin.ext hv0)
            rw [hv, hc.2.1, ← htZero_cast q]
            split_ifs <;> [exact le_rfl; exact_mod_cast Nat.le_add_right _ _]
          · set j : Fin r.length := ⟨v.val.val - 2, by omega⟩
            have hv : v = ⟨⟨j.val + 2, by omega⟩⟩ := LinePt.ext (Fin.ext (by dsimp [j]; omega))
            rw [hv]
            by_cases hjk : j.val < q.val
            · rw [hc.2.2.1 j hjk]
              have hle_lastR : r[j.val] ≤ (r.take q.val).getLastD s := by
                have hlen : (r.take q.val).length = q.val := List.length_take_of_le (by omega)
                have hne : r.take q.val ≠ [] := by
                  intro hnil; rw [hnil] at hlen; simp at hlen; omega
                rw [getLastD_eq_getLast s _ hne, List.getLast_eq_getElem]
                simp only [hlen, List.getElem_take]
                have hjle : j.val ≤ q.val - 1 := by omega
                exact hmono_nat j ⟨q.val - 1, by omega⟩ (Fin.mk_le_mk.mpr hjle)
              have hxj : x ⟨j.val + 2, by omega⟩ - x ⟨1, by omega⟩ ≤
                  ((2 * (r.take q.val).getLastD s - s : ℕ) : ℝ) := by
                simp only [x, lineCoordsOfRight, show j.val + 2 ≠ 0 by omega,
                  show j.val + 2 ≠ 1 by omega, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega,
                  Nat.add_sub_cancel]
                rw [Nat.cast_sub (by have := hs_le_lastR q; omega)]
                have h1 : (r[j.val] : ℝ) ≤ ((r.take q.val).getLastD s : ℝ) := by
                  exact_mod_cast hle_lastR
                have h2 : (s : ℝ) ≤ ((r.take q.val).getLastD s : ℝ) := by
                  exact_mod_cast hs_le_lastR q
                push_cast; linarith
              split_ifs
              · exact hxj
              · exact hxj.trans (by exact_mod_cast Nat.le_add_right _ _)
            · push Not at hjk
              have hdrop_ne : (r.drop q.val).length ≠ 0 := by simp; omega
              simp only [hdrop_ne, ↓reduceIte]
              rw [hc.2.2.2 j hjk, ← htZero_cast q]
              simp only [x, lineCoordsOfRight, show j.val + 2 ≠ 0 by omega,
                show j.val + 2 ≠ 1 by omega, ↓reduceDIte, sub_zero, Nat.cast_add,
                Nat.add_sub_cancel]
              have hle : (r[j.val] : ℝ) ≤ (r.getLastD s : ℝ) := by exact_mod_cast hlastX_ge j
              linarith
      · split_ifs with hm0
        · have hle := le_ciSup
            (Set.Finite.bddAbove
              (Set.finite_range fun v : LinePt x ↦ visitTime (canonicalLineRoute x q) v))
            (⟨⟨0, by omega⟩⟩ : LinePt x)
          rw [hc.2.1, ← htZero_cast q] at hle
          exact hle
        · have hq_lt : q.val < r.length := by simp at hm0; omega
          have hle := le_ciSup
            (Set.Finite.bddAbove
              (Set.finite_range fun v : LinePt x ↦ visitTime (canonicalLineRoute x q) v))
            (⟨⟨r.length + 1, by omega⟩⟩ : LinePt x)
          have hlast_vt := hc.2.2.2 ⟨r.length - 1, by omega⟩ (by dsimp only; omega)
          have hidx : (⟨r.length - 1 + 2, by omega⟩ : Fin (r.length + 2)) =
              ⟨r.length + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hvt : visitTime (canonicalLineRoute x q) ⟨⟨r.length + 1, by omega⟩⟩ =
              ((2 * (r.take q.val).getLastD s - s + r.getLastD s : ℕ) : ℝ) := by
            have hvt' : visitTime (canonicalLineRoute x q) ⟨⟨r.length - 1 + 2, by omega⟩⟩ = _ :=
              hlast_vt
            rw [show (⟨⟨r.length - 1 + 2, by omega⟩⟩ : LinePt x) = ⟨⟨r.length + 1, by omega⟩⟩ from
              LinePt.ext hidx] at hvt'
            rw [hvt', ← htZero_cast q, hidx, ← hlastX_eq]
            simp only [x, lineCoordsOfRight, ↓reduceDIte, sub_zero, Nat.cast_add]
          rw [hvt] at hle
          exact hle
    have hmono_lp : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
        lpCost p (canonicalLineRoute x k) ≤ lpCost p σ := fun p _ ↦ by
      have h := seminorm_visitTime_le_of_visitTime_le (α := 1) zero_le_one
        (fun v ↦ by simpa using hk_dom v) (isSymmetricGauge_lpSeminorm p)
      rw [lpCost_eq_lpSeminorm, lpCost_eq_lpSeminorm]
      simpa using h
    have hk_cert := hall_k k.val (by omega)
    simp only [List.nil_append] at hk_cert
    rcases hk_cert with h1 | h2 | hinf
    · refine ⟨1, Or.inl rfl, canonicalLineRoute x ⟨r.length, Nat.lt_succ_self _⟩, ?_⟩
      have hreal : (178 : ℝ) * (momentL1 s r.length (r.getLastD s) r.sum 0 0 : ℝ) <
          100 * (momentL1 s (r.take k.val).length ((r.take k.val).getLastD s)
            (r.take k.val).sum (r.drop k.val).sum (r.drop k.val).length : ℝ) := by
        exact_mod_cast h1
      have hle := hmono_lp 1
      have href := hL1_eq ⟨r.length, Nat.lt_succ_self _⟩
      simp only [List.take_length, List.drop_length, List.sum_nil, List.length_nil] at href
      rw [href]
      rw [hL1_eq k] at hle
      linarith
    · refine ⟨2, Or.inr (Or.inl rfl), canonicalLineRoute x ⟨r.length, Nat.lt_succ_self _⟩, ?_⟩
      have hreal : (31684 : ℝ) *
          (momentL2Sq s r.length (r.getLastD s) r.sum (r.map (· ^ 2)).sum 0 0 0 : ℝ) <
          10000 * (momentL2Sq s (r.take k.val).length ((r.take k.val).getLastD s)
            (r.take k.val).sum ((r.take k.val).map (· ^ 2)).sum
            (r.drop k.val).sum ((r.drop k.val).map (· ^ 2)).sum (r.drop k.val).length : ℝ) := by
        exact_mod_cast h2
      have href := hL2_eq ⟨r.length, Nat.lt_succ_self _⟩
      simp only [List.take_length, List.drop_length, List.sum_nil, List.map_nil,
        List.length_nil] at href
      have hsq : ((1.78 : ℝ) * lpCost 2 (canonicalLineRoute x ⟨r.length, Nat.lt_succ_self _⟩)) ^ 2 <
          (lpCost 2 (canonicalLineRoute x k)) ^ 2 := by
        rw [mul_pow, href, hL2_eq k]
        linarith
      have hlt_k : (1.78 : ℝ) * lpCost 2 (canonicalLineRoute x ⟨r.length, Nat.lt_succ_self _⟩) <
          lpCost 2 (canonicalLineRoute x k) := by
        by_contra hge
        push Not at hge
        have := mul_self_le_mul_self (lpCost_nonneg 2 _) hge
        nlinarith
      exact lt_of_lt_of_le hlt_k (hmono_lp 2)
    · refine ⟨⊤, Or.inr (Or.inr rfl), canonicalLineRoute x ⟨0, Nat.zero_lt_succ _⟩, ?_⟩
      have hreal : (178 : ℝ) * (momentLInf s s (r.getLastD s) r.length : ℝ) <
          100 * (momentLInf s ((r.take k.val).getLastD s) (r.getLastD s)
            (r.drop k.val).length : ℝ) := by
        exact_mod_cast hinf
      have hle := hmono_lp ⊤
      have href := hLInf_eq ⟨0, Nat.zero_lt_succ _⟩
      simp only [List.take_zero, List.getLastD_nil, List.drop_zero] at href
      rw [href]
      rw [hLInf_eq k] at hle
      linarith

/-- Combine 4 chunk checks (each of length ≤ 37) into a full `checkCertStep` certificate. -/
private theorem checkCertStep_of_four_chunks (strict : Bool) (s : ℕ)
    (c0 c1 c2 c3 : List ℕ) (hc3 : c3 ≠ [])
    (h0 : checkCertChunk strict s (c3.getLastD s)
      (momentL1 s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum) 0 0)
      (momentL2Sq s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum)
        ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum +
          (c3.map (· ^ 2)).sum) 0 0 0)
      (momentLInf s s (c3.getLastD s) (c0.length + c1.length + c2.length + c3.length))
      0 s 0 0 (c0.sum + c1.sum + c2.sum + c3.sum)
      ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum)
      (c0.length + c1.length + c2.length + c3.length) c0 = true)
    (h1 : checkCertChunk strict s (c3.getLastD s)
      (momentL1 s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum) 0 0)
      (momentL2Sq s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum)
        ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum +
          (c3.map (· ^ 2)).sum) 0 0 0)
      (momentLInf s s (c3.getLastD s) (c0.length + c1.length + c2.length + c3.length))
      c0.length (c0.getLastD s) c0.sum (c0.map (· ^ 2)).sum
      (c1.sum + c2.sum + c3.sum)
      ((c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum)
      (c1.length + c2.length + c3.length) c1 = true)
    (h2 : checkCertChunk strict s (c3.getLastD s)
      (momentL1 s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum) 0 0)
      (momentL2Sq s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum)
        ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum +
          (c3.map (· ^ 2)).sum) 0 0 0)
      (momentLInf s s (c3.getLastD s) (c0.length + c1.length + c2.length + c3.length))
      (c0.length + c1.length) (c1.getLastD (c0.getLastD s)) (c0.sum + c1.sum)
      ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum) (c2.sum + c3.sum)
      ((c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum) (c2.length + c3.length) c2 = true)
    (h3 : checkCertStep strict s (c3.getLastD s)
      (momentL1 s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum) 0 0)
      (momentL2Sq s (c0.length + c1.length + c2.length + c3.length) (c3.getLastD s)
        (c0.sum + c1.sum + c2.sum + c3.sum)
        ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum +
          (c3.map (· ^ 2)).sum) 0 0 0)
      (momentLInf s s (c3.getLastD s) (c0.length + c1.length + c2.length + c3.length))
      (c0.length + c1.length + c2.length) (c2.getLastD (c1.getLastD (c0.getLastD s)))
      (c0.sum + c1.sum + c2.sum)
      ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum)
      c3.sum (c3.map (· ^ 2)).sum c3.length c3 = true) :
    let r := c0 ++ c1 ++ c2 ++ c3
    checkCertStep strict s (r.getLastD s)
      (momentL1 s r.length (r.getLastD s) r.sum 0 0)
      (momentL2Sq s r.length (r.getLastD s) r.sum (r.map (· ^ 2)).sum 0 0 0)
      (momentLInf s s (r.getLastD s) r.length)
      0 s 0 0 r.sum (r.map (· ^ 2)).sum r.length r = true := by
  intro r
  have hlast : r.getLastD s = c3.getLastD s := by
    dsimp only [r]
    exact getLastD_append_of_ne_nil (c0 ++ c1 ++ c2) c3 s hc3
  have hlen : r.length = c0.length + c1.length + c2.length + c3.length := by
    simp only [r, List.length_append]
  have hsum : r.sum = c0.sum + c1.sum + c2.sum + c3.sum := by
    simp only [r, List.sum_append]
  have hsum2 : (r.map (· ^ 2)).sum =
      (c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum +
        (c3.map (· ^ 2)).sum := by
    simp only [r, List.map_append, List.sum_append]
  rw [hlast, hlen, hsum, hsum2]
  have hr_assoc : r = c0 ++ (c1 ++ (c2 ++ c3)) := by simp [r, List.append_assoc]
  rw [hr_assoc]
  have h23 := checkCertStep_append strict s (c3.getLastD s) _ _ _
    c2 c3 (c0.length + c1.length) (c1.getLastD (c0.getLastD s)) (c0.sum + c1.sum)
    ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum) (c2.sum + c3.sum)
    ((c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum) (c2.length + c3.length)
    (by omega) (by omega) (by omega) h2 (by simpa [Nat.add_sub_cancel_left] using h3)
  have h123 := checkCertStep_append strict s (c3.getLastD s) _ _ _
    c1 (c2 ++ c3) c0.length (c0.getLastD s) c0.sum (c0.map (· ^ 2)).sum
    (c1.sum + c2.sum + c3.sum) ((c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum)
    (c1.length + c2.length + c3.length) (by omega) (by omega) (by omega) h1
    (by
      have hs1 : c1.sum + c2.sum + c3.sum - c1.sum = c2.sum + c3.sum := by omega
      have hs2 : (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum -
          (c1.map (· ^ 2)).sum = (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum := by omega
      have hm : c1.length + c2.length + c3.length - c1.length = c2.length + c3.length := by omega
      simpa only [hs1, hs2, hm] using h23)
  exact checkCertStep_append strict s (c3.getLastD s) _ _ _
    c0 (c1 ++ (c2 ++ c3)) 0 s 0 0 (c0.sum + c1.sum + c2.sum + c3.sum)
    ((c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum)
    (c0.length + c1.length + c2.length + c3.length) (by omega) (by omega) (by omega) h0
    (by
      have hs1 : c0.sum + c1.sum + c2.sum + c3.sum - c0.sum = c1.sum + c2.sum + c3.sum := by omega
      have hs2 : (c0.map (· ^ 2)).sum + (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum +
          (c3.map (· ^ 2)).sum - (c0.map (· ^ 2)).sum =
          (c1.map (· ^ 2)).sum + (c2.map (· ^ 2)).sum + (c3.map (· ^ 2)).sum := by omega
      have hm : c0.length + c1.length + c2.length + c3.length - c0.length =
          c1.length + c2.length + c3.length := by omega
      simpa only [Nat.zero_add, hs1, hs2, hm] using h123)

private theorem appendix_cert_ok :
    let r := appendixRightList
    checkCertStep false 200 (r.getLastD 200)
      (momentL1 200 r.length (r.getLastD 200) r.sum 0 0)
      (momentL2Sq 200 r.length (r.getLastD 200) r.sum (r.map (· ^ 2)).sum 0 0 0)
      (momentLInf 200 200 (r.getLastD 200) r.length)
      0 200 0 0 r.sum (r.map (· ^ 2)).sum r.length r = true :=
  checkCertStep_of_four_chunks false 200
    appendixRight0 appendixRight1 appendixRight2 appendixRight3 (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem distinct_cert_ok :
    let r := distinctRightList
    checkCertStep true 20000 (r.getLastD 20000)
      (momentL1 20000 r.length (r.getLastD 20000) r.sum 0 0)
      (momentL2Sq 20000 r.length (r.getLastD 20000) r.sum (r.map (· ^ 2)).sum 0 0 0)
      (momentLInf 20000 20000 (r.getLastD 20000) r.length)
      0 20000 0 0 r.sum (r.map (· ^ 2)).sum r.length r = true :=
  checkCertStep_of_four_chunks true 20000
    distinctRight0 distinctRight1 distinctRight2 distinctRight3 (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem appendixRightList_pos : 0 < appendixRightList.length := by
  simp only [appendixRightList, List.length_append]
  have : 0 < appendixRight0.length := by decide
  omega

private theorem distinctRightList_pos : 0 < distinctRightList.length := by
  simp only [distinctRightList, List.length_append]
  have : 0 < distinctRight0.length := by decide
  omega

/-- **Theorem (`allnormTSPlowerbound`, exact Appendix instance, `main.tex:455-457, 858`)**:
On the exact 150-point Appendix line metric (`x = [0, 200, 202, ..., 2536]`), no feasible route
achieves $\le 1.78$-approximation simultaneously across $L_1$, $L_2$, and $L_\infty$. -/
theorem theorem_allNorm_inapprox_appendix :
    let x := lineCoordsOfRight 200 appendixRightList
    ∀ σ : Route (LinePt x) ⟨⟨1, by omega⟩⟩,
      ∃ p : ℝ≥0∞, (p = 1 ∨ p = 2 ∨ p = ⊤) ∧
        ∃ σ' : Route (LinePt x) ⟨⟨1, by omega⟩⟩,
          (1.78 : ℝ) * lpCost p σ' < lpCost p σ :=
  (line_inapprox_of_checkCertStep false 200 appendixRightList appendixRightList_pos
    (fun h ↦ by cases h) appendix_cert_ok).2

/-- **Theorem (`allnormTSPlowerbound`, genuine `MetricSpace`, `main.tex:455-457, 686-700`)**:
There exists a finite `MetricSpace` (150 strictly distinct points on the real line with Euclidean
distance $|x - y|$) and origin `s` such that NO feasible route achieves $\le 1.78$-approximation
for all positive-definite symmetric norms (independent of $P = NP$). -/
theorem theorem_allNorm_inapprox_metricSpace :
    ∃ (n : ℕ) (x : Fin n → ℝ) (_ : Function.Injective x) (s : LinePt x),
      ∀ σ : Route (LinePt x) s,
        ∃ (N : Seminorm ℝ (LinePt x → ℝ)),
          N.IsSymmetricGauge ∧ (∀ f, N f = 0 → f = 0) ∧
          ∃ σ' : Route (LinePt x) s, (1.78 : ℝ) * N (visitTime σ') < N (visitTime σ) := by
  have hmain := line_inapprox_of_checkCertStep true 20000 distinctRightList distinctRightList_pos
    (fun _ ↦ by norm_num) distinct_cert_ok
  refine ⟨distinctRightList.length + 2, lineCoordsOfRight 20000 distinctRightList,
    hmain.1 rfl, ⟨⟨1, by omega⟩⟩, fun σ ↦ ?_⟩
  obtain ⟨p, hp, σ', hlt⟩ := hmain.2 σ
  have hp1 : Fact (1 ≤ p) := ⟨by rcases hp with rfl | rfl | rfl <;> simp⟩
  refine ⟨lpSeminorm (LinePt _) p, isSymmetricGauge_lpSeminorm p,
    fun _ hf ↦ eq_zero_of_lpSeminorm_eq_zero p hf, σ', ?_⟩
  rw [← lpCost_eq_lpSeminorm, ← lpCost_eq_lpSeminorm]
  exact hlt

/-- **Analytic exponential line-metric $L_\infty$ ratio (`main.tex:689-694`)**:
For the exponential line metric with left point `-1`, origin `0`, and right points
`b^1 - 1, ..., b^n - 1` (`b > 1`, `n ≥ 1`), the right-first route has $L_\infty$ cost `2 * b^n - 1`
while the left-first route has $L_\infty$ cost `b^n + 1`, giving approximation ratio
`(2 * b^n - 1) / (b^n + 1)`. -/
theorem expLine_linf_ratio {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 1 < b) :
    let x : Fin (n + 2) → ℝ := fun i ↦
      if i.val = 0 then -1 else if i.val = 1 then 0 else b ^ (i.val - 1) - 1
    pathTspCost (canonicalLineRoute x ⟨n, by omega⟩) = 2 * b ^ n - 1 ∧
      pathTspCost (canonicalLineRoute x ⟨0, by omega⟩) = b ^ n + 1 := by
  intro x
  have hcard : Fintype.card (LinePt x) = n + 2 := card_linePt x
  have hleft : x ⟨0, by omega⟩ ≤ x ⟨1, by omega⟩ := by simp [x]
  have hright : ∀ i : Fin n, x ⟨1, by omega⟩ ≤ x ⟨i.val + 2, by omega⟩ := fun i ↦ by
    have hx1 : x ⟨1, by omega⟩ = 0 := by simp [x]
    have hxi : x ⟨i.val + 2, by omega⟩ = b ^ (i.val + 1) - 1 := by
      simp only [x, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show i.val + 2 ≠ 1 by omega]
      congr 2
    rw [hx1, hxi]
    have : (1 : ℝ) ≤ b ^ (i.val + 1) := one_le_pow₀ hb.le
    linarith
  have hmono : ∀ i j : Fin n, i ≤ j →
      x ⟨i.val + 2, by omega⟩ ≤ x ⟨j.val + 2, by omega⟩ := fun i j hij ↦ by
    have hxi : x ⟨i.val + 2, by omega⟩ = b ^ (i.val + 1) - 1 := by
      simp only [x, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show i.val + 2 ≠ 1 by omega]
      congr 2
    have hxj : x ⟨j.val + 2, by omega⟩ = b ^ (j.val + 1) - 1 := by
      simp only [x, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show j.val + 2 ≠ 1 by omega]
      congr 2
    rw [hxi, hxj]
    have hpow : b ^ (i.val + 1) ≤ b ^ (j.val + 1) :=
      pow_le_pow_right₀ hb.le (Nat.add_le_add_right hij 1)
    linarith
  have hc_n := visitTime_canonicalLineRoute hleft hright hmono ⟨n, by omega⟩
  have hc_0 := visitTime_canonicalLineRoute hleft hright hmono ⟨0, by omega⟩
  have hx0 : x ⟨0, by omega⟩ = -1 := by simp [x]
  have hx1 : x ⟨1, by omega⟩ = 0 := by simp [x]
  have hxn : x ⟨n + 1, by omega⟩ = b ^ n - 1 := by
    have ha : ¬ n + 1 = 0 := by omega
    have hb1 : ¬ n + 1 = 1 := by omega
    simp only [x, ha, hb1, ↓reduceIte]
    congr 2
  constructor
  · rw [pathTspCost_eq_last_stepTime]
    have hlast_eq : (⟨Fintype.card (LinePt x) - 1, by omega⟩ : Fin (Fintype.card (LinePt x))) =
        ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hord : (canonicalLineRoute x ⟨n, by omega⟩).order ⟨n + 1, by omega⟩ =
        ⟨⟨0, by omega⟩⟩ := by
      apply LinePt.ext
      rw [canonicalLineRoute_order_val]
      apply Fin.ext
      simp [canonicalPerm]
    rw [hlast_eq, ← visitTime_order, hord, hc_n.2.1]
    simp only [show n ≠ 0 by omega, ↓reduceDIte, hx0, hx1, hxn]
    ring
  · rw [pathTspCost_eq_last_stepTime]
    have hlast_eq : (⟨Fintype.card (LinePt x) - 1, by omega⟩ : Fin (Fintype.card (LinePt x))) =
        ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hord : (canonicalLineRoute x ⟨0, by omega⟩).order ⟨n + 1, by omega⟩ =
        ⟨⟨n + 1, by omega⟩⟩ := by
      apply LinePt.ext
      rw [canonicalLineRoute_order_val]
      apply Fin.ext
      have ha : ¬ n + 1 = 0 := by omega
      have hb1 : ¬ n + 1 = 1 := by omega
      simp only [canonicalPerm, Equiv.coe_fn_mk, ha, hb1, Nat.le_zero, ↓reduceDIte]
    rw [hlast_eq, ← visitTime_order, hord]
    have h2 := hc_0.2.2.2 ⟨n - 1, by omega⟩ (Nat.zero_le _)
    have hidx : (⟨n - 1 + 2, by omega⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [show (⟨⟨n - 1 + 2, by omega⟩⟩ : LinePt x) = ⟨⟨n + 1, by omega⟩⟩ from
      LinePt.ext hidx] at h2
    rw [h2, hidx]
    simp only [↓reduceDIte, hx0, hx1, hxn]
    ring

end Inapproximability

end Papers.arxiv_2107_10454

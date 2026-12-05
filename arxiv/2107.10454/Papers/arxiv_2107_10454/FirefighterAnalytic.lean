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

public import Papers.arxiv_2107_10454.AllNorm
public import Papers.arxiv_2107_10454.AllNormLowerBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytic Bounds and Reversal Helpers for Traveling Firefighter (`main.tex:714-778`)

This module collects the walk-reversal identities, the 3-vertex star counterexample to the
intermediate order-statistic bound in `main.tex:750-752`, and the closed-form continuous integral
and 4-grid averaging constants used in `Papers.«arxiv-2107.10454».Firefighter`:

* `walkLen_reverse`, `sq_reversal_bound`, `firstVisit_reverse_sum_le`: exact per-vertex quadratic
  convexity under subtour reversal.
* `star3_order_statistic_counterexample`: concrete 3-vertex star counterexample showing `9 > 8`
  for the order-statistic bound in `main.tex:750-752`.
* `tfp_shift_integral`, `tfp_continuous_const_lt`: continuous log-uniform shift integral and
  numerical bound $\frac{(1+e^2)(e+1)}{e-1} < 18.16 < 4.262^2$.
* `tfp_shift_grid4_avg`, `tfp_grid4_const_lt`: deterministic 4-grid averaging bound and numerical
  bound $\frac{q(1+e^2)(e+1)}{2(q-1)(e-1)} < 23.1 < 4.81^2$ ($q = e^{1/2}$).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Reversal Identities and 3-Vertex Star Counterexample -/

section ReversalHelpers

variable {V : Type*} [PseudoMetricSpace V]

/-- Elementary quadratic convexity for reversing a subtour of length `L` after prefix length `S`:
for `0 ≤ p ≤ L`, `((S + p)^2 + (S + (L - p))^2) / 2 ≤ (S^2 + (S + L)^2) / 2`. -/
theorem sq_reversal_bound {S L p : ℝ} (hp0 : 0 ≤ p) (hpL : p ≤ L) :
    ((S + p) ^ 2 + (S + (L - p)) ^ 2) / 2 ≤ (S ^ 2 + (S + L) ^ 2) / 2 := by
  nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hpL)]

/-- For any walk `w` containing `v`, if `p₁` and `p₂` are the prefixes strictly before the first
occurrences of `v` in `w` and `w.reverse` respectively, then
`walkLen (p₁ ++ [v]) + walkLen (p₂ ++ [v]) ≤ walkLen w`. -/
theorem firstVisit_reverse_sum_le {w p₁ q₁ p₂ q₂ : List V} {v : V}
    (hw1 : w = p₁ ++ v :: q₁) (hw2 : w.reverse = p₂ ++ v :: q₂) (hv2 : v ∉ p₂) :
    walkLen (p₁ ++ [v]) + walkLen (p₂ ++ [v]) ≤ walkLen w := by
  have hrev_eq : p₂ ++ v :: q₂ = q₁.reverse ++ v :: p₁.reverse := by
    rw [← hw2, hw1, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  have hlen_le : p₂.length ≤ q₁.reverse.length := by
    by_contra hgt
    push Not at hgt
    have hget := List.getElem_of_eq hrev_eq (i := q₁.reverse.length)
      (by rw [List.length_append]; omega)
    rw [List.getElem_append_left hgt, List.getElem_append_right le_rfl] at hget
    simp only [Nat.sub_self, List.getElem_cons_zero] at hget
    exact hv2 (hget ▸ List.getElem_mem hgt)
  have hsub : (p₂ ++ [v]).Sublist (q₁.reverse ++ [v]) := by
    rcases hlen_le.eq_or_lt with heq | hlt
    · have hp2 : p₂ = q₁.reverse := by
        have htake := congrArg (List.take p₂.length) hrev_eq
        rw [List.take_left, heq, List.take_left] at htake
        exact htake
      rw [hp2]
    · have hp2v : p₂ ++ [v] = q₁.reverse.take (p₂.length + 1) := by
        have htake := congrArg (List.take (p₂.length + 1)) hrev_eq
        have hlhs : (p₂ ++ v :: q₂).take (p₂.length + 1) = p₂ ++ [v] := by
          rw [List.take_append, List.take_of_length_le (by omega)]
          have : p₂.length + 1 - p₂.length = 1 := by omega
          rw [this]; rfl
        have hrhs : (q₁.reverse ++ v :: p₁.reverse).take (p₂.length + 1) =
            q₁.reverse.take (p₂.length + 1) :=
          List.take_append_of_le_length (by omega)
        rw [hlhs, hrhs] at htake
        exact htake
      rw [hp2v]
      exact (List.take_sublist _ _).trans (List.sublist_append_left _ _)
  have hle2 : walkLen (p₂ ++ [v]) ≤ walkLen (v :: q₁) := by
    calc walkLen (p₂ ++ [v])
        ≤ walkLen (q₁.reverse ++ [v]) := walkLen_sublist_le hsub
      _ = walkLen (v :: q₁).reverse := by rw [List.reverse_cons]
      _ = walkLen (v :: q₁) := walkLen_reverse (v :: q₁)
  have hsum : walkLen (p₁ ++ [v]) + walkLen (v :: q₁) = walkLen w := by
    rw [hw1, walkLen_append_cons p₁ v q₁]
  linarith

end ReversalHelpers

/-- **Counterexample to the intermediate order-statistic inequality (`main.tex:750-752`)**:
On the 3-vertex star (`0` at `0`, `1` at `-1`, `2` at `+1`), the DFS closed walk
`w = [0, 1, 0, 2, 0]` has total length `L = 4` (prefix `S = 0`), yet BOTH `shortcutWalk w` and
`shortcutWalk w.reverse` visit their 3rd vertex at time `3`, giving
`((T_3^fwd)^2 + (T_3^rev)^2) / 2 = 9 > 8 = (0^2 + 4^2) / 2`.
(The theorem itself holds and is sharpened below by applying convexity per vertex and sorting
vertices by first-appearance subtour.) -/
theorem star3_order_statistic_counterexample :
    let x : Fin 3 → ℝ := ![0, -1, 1]
    let p0 : LinePt x := ⟨⟨0, by omega⟩⟩
    let p1 : LinePt x := ⟨⟨1, by omega⟩⟩
    let p2 : LinePt x := ⟨⟨2, by omega⟩⟩
    let w : List (LinePt x) := [p0, p1, p0, p2, p0]
    let σFwd := shortcutWalk w rfl
    let σRev := shortcutWalk w.reverse rfl
    walkLen w = 4 ∧
    stepTime σFwd ⟨2, by rw [card_linePt]; omega⟩ = 3 ∧
    stepTime σRev ⟨2, by rw [card_linePt]; omega⟩ = 3 ∧
    ((0 : ℝ) ^ 2 + (0 + walkLen w) ^ 2) / 2 <
      ((stepTime σFwd ⟨2, by rw [card_linePt]; omega⟩) ^ 2 +
        (stepTime σRev ⟨2, by rw [card_linePt]; omega⟩) ^ 2) / 2 := by
  intro x p0 p1 p2 w σFwd σRev
  have hd01 : dist p0 p1 = 1 := by simp [dist_linePt, p0, p1, x]
  have hd10 : dist p1 p0 = 1 := by rw [dist_comm]; exact hd01
  have hd02 : dist p0 p2 = 1 := by simp [dist_linePt, p0, p2, x]
  have hd20 : dist p2 p0 = 1 := by rw [dist_comm]; exact hd02
  have hd12 : dist p1 p2 = 2 := by simp [dist_linePt, p1, p2, x]; norm_num
  have hd21 : dist p2 p1 = 2 := by rw [dist_comm]; exact hd12
  have hlen : walkLen w = 4 := by
    simp only [w, walkLen_cons_cons, walkLen_singleton, add_zero, hd01, hd10, hd02, hd20]
    norm_num
  have hall_route3 : ∀ σ : Route (LinePt x) p0,
      stepTime σ ⟨2, by rw [card_linePt]; omega⟩ = 3 := by
    intro σ
    have h0 : σ.order ⟨0, by rw [card_linePt]; omega⟩ = p0 := σ.start_eq
    have hne10 : σ.order ⟨1, by rw [card_linePt]; omega⟩ ≠ p0 := by
      intro h; have := congrArg Fin.val (σ.order.injective (h.trans h0.symm)); simp at this
    have hne20 : σ.order ⟨2, by rw [card_linePt]; omega⟩ ≠ p0 := by
      intro h; have := congrArg Fin.val (σ.order.injective (h.trans h0.symm)); simp at this
    have hne21 : σ.order ⟨2, by rw [card_linePt]; omega⟩ ≠
        σ.order ⟨1, by rw [card_linePt]; omega⟩ := by
      intro h; have := congrArg Fin.val (σ.order.injective h); simp at this
    rw [stepTime_eq_sum, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, h0]
    have hcases : ∀ p : LinePt x, p = p0 ∨ p = p1 ∨ p = p2 := fun ⟨⟨k, hk⟩⟩ ↦ by
      interval_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hcases (σ.order ⟨1, by rw [card_linePt]; omega⟩) with h1 | h1 | h1
    · exact absurd h1 hne10
    · rcases hcases (σ.order ⟨2, by rw [card_linePt]; omega⟩) with h2 | h2 | h2
      · exact absurd h2 hne20
      · exact absurd (h2.trans h1.symm) hne21
      · rw [h1, h2, hd01, hd12]; norm_num
    · rcases hcases (σ.order ⟨2, by rw [card_linePt]; omega⟩) with h2 | h2 | h2
      · exact absurd h2 hne20
      · rw [h1, h2, hd02, hd21]; norm_num
      · exact absurd (h2.trans h1.symm) hne21
  have hst_fwd := hall_route3 σFwd
  have hst_rev := hall_route3 σRev
  refine ⟨hlen, hst_fwd, hst_rev, ?_⟩
  rw [hlen, hst_fwd, hst_rev]
  norm_num

/-! ### Elementary Exponential, Integral, and 4-Grid Averaging Bounds -/

section AnalyticConstants

/-- Closed-form continuous shift integral at base $c = e$:
for any $\alpha \in [0, 1]$,
$\int_0^1 e^{2 (u - \alpha + \mathbbm{1}[u < \alpha])} \, du = \frac{e^2 - 1}{2}$. -/
theorem tfp_shift_integral {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫ u in (0 : ℝ)..1,
      (if u < α then Real.exp (2 * (1 + u - α)) else Real.exp (2 * (u - α))) =
      (Real.exp 1 ^ 2 - 1) / 2 := by
  let f : ℝ → ℝ := fun u ↦
    if u < α then Real.exp (2 * (1 + u - α)) else Real.exp (2 * (u - α))
  let g1 : ℝ → ℝ := fun u ↦ Real.exp (2 * (1 + u - α))
  let g2 : ℝ → ℝ := fun u ↦ Real.exp (2 * (u - α))
  have hg1_int : IntervalIntegrable g1 MeasureTheory.volume 0 α :=
    Continuous.intervalIntegrable (by fun_prop) 0 α
  have hg2_int : IntervalIntegrable g2 MeasureTheory.volume α 1 :=
    Continuous.intervalIntegrable (by fun_prop) α 1
  have hcongr1 : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 α → f u = g1 u := by
    have hne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ α :=
      MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
    filter_upwards [hne] with u hne hu
    rw [Set.uIoc_of_le h0] at hu
    have hlt : u < α := lt_of_le_of_ne hu.2 hne
    simp [f, g1, hlt]
  have hcongr2 : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc α 1 → f u = g2 u := by
    filter_upwards with u hu
    rw [Set.uIoc_of_le h1] at hu
    have hge : ¬ u < α := not_lt.mpr hu.1.le
    simp [f, g2, hge]
  have hf1_int : IntervalIntegrable f MeasureTheory.volume 0 α :=
    hg1_int.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hcongr1.mono fun _ h hu ↦ (h hu).symm))
  have hf2_int : IntervalIntegrable f MeasureTheory.volume α 1 :=
    hg2_int.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hcongr2.mono fun _ h hu ↦ (h hu).symm))
  have hsplit : ∫ u in (0 : ℝ)..1, f u =
      (∫ u in (0 : ℝ)..α, g1 u) + (∫ u in α..1, g2 u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hf1_int hf2_int,
      intervalIntegral.integral_congr_ae hcongr1,
      intervalIntegral.integral_congr_ae hcongr2]
  have hI1 : ∫ u in (0 : ℝ)..α, g1 u = (Real.exp 2 - Real.exp (2 * (1 - α))) / 2 := by
    have hderiv : ∀ u ∈ Set.uIcc 0 α,
        HasDerivAt (fun x : ℝ ↦ Real.exp (2 * (1 + x - α)) / 2) (g1 u) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x - α)) 2 u := by
        simpa using (((hasDerivAt_id u).const_add 1).sub_const α).const_mul 2
      have hexp := hlin.exp
      simpa [g1, mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hexp.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg1_int]
    have h2 : 2 * (1 + α - α) = 2 := by ring
    have h0' : 2 * (1 + 0 - α) = 2 * (1 - α) := by ring
    rw [h2, h0']
    ring
  have hI2 : ∫ u in α..1, g2 u = (Real.exp (2 * (1 - α)) - 1) / 2 := by
    have hderiv : ∀ u ∈ Set.uIcc α 1,
        HasDerivAt (fun x : ℝ ↦ Real.exp (2 * (x - α)) / 2) (g2 u) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (x - α)) 2 u := by
        simpa using ((hasDerivAt_id u).sub_const α).const_mul 2
      have hexp := hlin.exp
      simpa [g2, mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hexp.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg2_int]
    have h0' : 2 * (α - α) = 0 := by ring
    rw [h0', Real.exp_zero]
    ring
  rw [hsplit, hI1, hI2]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 from by norm_num, Real.exp_add, sq]
  rw [hexp2]
  ring

/-- Numerical bound on the continuous TFP constant at $c = e$:
$\frac{(1 + e^2)(e + 1)}{e - 1} < 18.16 < 4.262^2 < 31.82 < 5.641^2$. -/
theorem tfp_continuous_const_lt :
    let e := Real.exp 1
    (1 + e ^ 2) * (e + 1) / (e - 1) < 18.16 := by
  intro e
  have hgt : (2.7182818283 : ℝ) < e := Real.exp_one_gt_d9
  have hlt : e < 2.7182818286 := Real.exp_one_lt_d9
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Exact 4-grid averaging bound at base $c = e$: for any $\alpha \in [0, 1]$, averaging
$e^{2(u_r - \alpha + \mathbbm{1}[u_r < \alpha])}$ over shifts $u_r = r/4$ ($r : \mathrm{Fin}\, 4$)
is at most $\frac{q(e^2 - 1)}{4(q - 1)}$ where $q = e^{1/2}$. -/
theorem tfp_shift_grid4_avg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    let q := Real.exp (1 / 2)
    let e := Real.exp 1
    (∑ r : Fin 4,
      if ((r.val : ℝ) / 4) < α then Real.exp (2 * (1 + (r.val : ℝ) / 4 - α))
      else Real.exp (2 * ((r.val : ℝ) / 4 - α))) / 4 ≤
      q * (e ^ 2 - 1) / (4 * (q - 1)) := by
  intro q e
  have hq_sq : q ^ 2 = e := by
    dsimp only [q, e]
    rw [sq, ← Real.exp_add]
    norm_num
  have hq3 : q ^ 3 = Real.exp (3 / 2) := by
    dsimp only [q]
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, ← Real.exp_add, ← Real.exp_add]
    norm_num
  have hq4 : q ^ 4 = e ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hq_sq]
  have hq_gt : 1 < q := by
    dsimp only [q]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hgeom : q + q ^ 2 + q ^ 3 + q ^ 4 = q * (e ^ 2 - 1) / (q - 1) := by
    rw [eq_div_iff (by linarith), ← hq4]
    ring
  have hsum4 : (∑ r : Fin 4,
      if ((r.val : ℝ) / 4) < α then Real.exp (2 * (1 + (r.val : ℝ) / 4 - α))
      else Real.exp (2 * ((r.val : ℝ) / 4 - α))) ≤ q + q ^ 2 + q ^ 3 + q ^ 4 := by
    rw [Fin.sum_univ_four]
    have h3v : ((3 : Fin 4).val : ℝ) = 3 := by norm_num
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3v, Nat.cast_zero, zero_div, Nat.cast_one,
      Nat.cast_ofNat]
    have hq1 : Real.exp (1 / 2) = q := rfl
    have hq2' : Real.exp 1 = q ^ 2 := hq_sq.symm
    have hq3' : Real.exp (3 / 2) = q ^ 3 := hq3.symm
    have hq4' : Real.exp 2 = q ^ 4 := by
      rw [hq4, show (2 : ℝ) = 1 + 1 from by norm_num, Real.exp_add, sq]
    by_cases ha0 : α = 0
    · subst ha0
      norm_num
      have h00 : (1 : ℝ) ≤ q := hq_gt.le
      have h11 : Real.exp (1 / 2) ≤ q ^ 2 := by
        rw [← hq2']; exact Real.exp_le_exp.mpr (by norm_num)
      have h22 : Real.exp 1 ≤ q ^ 3 := by
        rw [← hq3']; exact Real.exp_le_exp.mpr (by norm_num)
      have h33 : Real.exp (3 / 2) ≤ q ^ 4 := by
        rw [← hq4']; exact Real.exp_le_exp.mpr (by norm_num)
      linarith
    · have ha_pos : 0 < α := lt_of_le_of_ne h0 (Ne.symm ha0)
      by_cases h14 : α ≤ 1 / 4
      · have h0lt : (0 : ℝ) < α := ha_pos
        have h1ge : ¬ (1 / 4 : ℝ) < α := not_lt.mpr h14
        have h2ge : ¬ (2 / 4 : ℝ) < α := by linarith
        have h3ge : ¬ (3 / 4 : ℝ) < α := by linarith
        simp only [h0lt, h1ge, h2ge, h3ge, ↓reduceIte]
        have e0 : Real.exp (2 * (1 + 0 - α)) ≤ q ^ 4 := by
          rw [← hq4']; exact Real.exp_le_exp.mpr (by linarith)
        have e1 : Real.exp (2 * (1 / 4 - α)) ≤ q := by
          rw [← hq1]; exact Real.exp_le_exp.mpr (by linarith)
        have e2 : Real.exp (2 * (2 / 4 - α)) ≤ q ^ 2 := by
          rw [← hq2']; exact Real.exp_le_exp.mpr (by linarith)
        have e3 : Real.exp (2 * (3 / 4 - α)) ≤ q ^ 3 := by
          rw [← hq3']; exact Real.exp_le_exp.mpr (by linarith)
        exact (add_le_add (add_le_add (add_le_add e0 e1) e2) e3).trans_eq (by ring)
      · push Not at h14
        by_cases h24 : α ≤ 2 / 4
        · have h0lt : (0 : ℝ) < α := ha_pos
          have h1lt : (1 / 4 : ℝ) < α := h14
          have h2ge : ¬ (2 / 4 : ℝ) < α := not_lt.mpr h24
          have h3ge : ¬ (3 / 4 : ℝ) < α := by linarith
          simp only [h0lt, h1lt, h2ge, h3ge, ↓reduceIte]
          have e0 : Real.exp (2 * (1 + 0 - α)) ≤ q ^ 3 := by
            rw [← hq3']; exact Real.exp_le_exp.mpr (by linarith)
          have e1 : Real.exp (2 * (1 + 1 / 4 - α)) ≤ q ^ 4 := by
            rw [← hq4']; exact Real.exp_le_exp.mpr (by linarith)
          have e2 : Real.exp (2 * (2 / 4 - α)) ≤ q := by
            rw [← hq1]; exact Real.exp_le_exp.mpr (by linarith)
          have e3 : Real.exp (2 * (3 / 4 - α)) ≤ q ^ 2 := by
            rw [← hq2']; exact Real.exp_le_exp.mpr (by linarith)
          exact (add_le_add (add_le_add (add_le_add e0 e1) e2) e3).trans_eq (by ring)
        · push Not at h24
          by_cases h34 : α ≤ 3 / 4
          · have h0lt : (0 : ℝ) < α := ha_pos
            have h1lt : (1 / 4 : ℝ) < α := by linarith
            have h2lt : (2 / 4 : ℝ) < α := h24
            have h3ge : ¬ (3 / 4 : ℝ) < α := not_lt.mpr h34
            simp only [h0lt, h1lt, h2lt, h3ge, ↓reduceIte]
            have e0 : Real.exp (2 * (1 + 0 - α)) ≤ q ^ 2 := by
              rw [← hq2']; exact Real.exp_le_exp.mpr (by linarith)
            have e1 : Real.exp (2 * (1 + 1 / 4 - α)) ≤ q ^ 3 := by
              rw [← hq3']; exact Real.exp_le_exp.mpr (by linarith)
            have e2 : Real.exp (2 * (1 + 2 / 4 - α)) ≤ q ^ 4 := by
              rw [← hq4']; exact Real.exp_le_exp.mpr (by linarith)
            have e3 : Real.exp (2 * (3 / 4 - α)) ≤ q := by
              rw [← hq1]; exact Real.exp_le_exp.mpr (by linarith)
            exact (add_le_add (add_le_add (add_le_add e0 e1) e2) e3).trans_eq (by ring)
          · push Not at h34
            have h0lt : (0 : ℝ) < α := ha_pos
            have h1lt : (1 / 4 : ℝ) < α := by linarith
            have h2lt : (2 / 4 : ℝ) < α := by linarith
            have h3lt : (3 / 4 : ℝ) < α := h34
            simp only [h0lt, h1lt, h2lt, h3lt, ↓reduceIte]
            have e0 : Real.exp (2 * (1 + 0 - α)) ≤ q := by
              rw [← hq1]; exact Real.exp_le_exp.mpr (by linarith)
            have e1 : Real.exp (2 * (1 + 1 / 4 - α)) ≤ q ^ 2 := by
              rw [← hq2']; exact Real.exp_le_exp.mpr (by linarith)
            have e2 : Real.exp (2 * (1 + 2 / 4 - α)) ≤ q ^ 3 := by
              rw [← hq3']; exact Real.exp_le_exp.mpr (by linarith)
            have e3 : Real.exp (2 * (1 + 3 / 4 - α)) ≤ q ^ 4 := by
              rw [← hq4']; exact Real.exp_le_exp.mpr (by linarith)
            exact (add_le_add (add_le_add (add_le_add e0 e1) e2) e3).trans_eq (by ring)
  calc _ ≤ (q + q ^ 2 + q ^ 3 + q ^ 4) / 4 := div_le_div_of_nonneg_right hsum4 (by norm_num)
    _ = q * (e ^ 2 - 1) / (4 * (q - 1)) := by rw [hgeom, div_div]; ring

/-- Numerical bound on the 4-grid derandomized TFP constant at $c = e$:
$\frac{q(1 + e^2)(e + 1)}{2(q - 1)(e - 1)} < 23.1 < 4.81^2 < 31.82 < 5.641^2$. -/
theorem tfp_grid4_const_lt :
    let q := Real.exp (1 / 2)
    let e := Real.exp 1
    q * (1 + e ^ 2) * (e + 1) / (2 * (q - 1) * (e - 1)) < 23.1 := by
  intro q e
  have he_gt : (2.7182818283 : ℝ) < e := Real.exp_one_gt_d9
  have he_lt : e < 2.7182818286 := Real.exp_one_lt_d9
  have hq_sq : q ^ 2 = e := by
    dsimp only [q, e]; rw [sq, ← Real.exp_add]; norm_num
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_gt : (1.6487 : ℝ) < q := by nlinarith
  have hq_lt : q < 1.6488 := by nlinarith
  have hden : (1.1146 : ℝ) < (q - 1) * (e - 1) := by nlinarith
  have hnum1 : 1 + e ^ 2 < 8.39 := by nlinarith
  have hnum2 : (1 + e ^ 2) * (e + 1) < 31.2 := by nlinarith
  have hnum3 : q * (1 + e ^ 2) * (e + 1) < 51.45 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

end AnalyticConstants

end Papers.arxiv_2107_10454

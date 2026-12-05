module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 1 (`lem4`): Right-Triangle Convex Chain Inequality and Literal Counterexamples

This module formalizes **Lemma 1** (`\label{lem4}`, `main.tex` lines 306–312, restated from
Abam–Adeli–Homapour–Asadollahpoor, SoCG 2015):

1. **Counterexamples to the literal statement (`literal_lem4_counterexample`,
   `literal_lem4_inside_triangle_counterexample`)**: the literal restatement in `main.tex` omits
   the containment of `H` inside the right trapezoid `ABED` (equivalently, `H ⊆ △ABC` together
   with `x`-monotonicity along `AC`). We exhibit explicit 2-segment strictly `y`-monotone polygonal
   paths bounding strictly convex quadrilaterals (both unconstrained and fully contained in
   `△ABC`) for which `3 · length(H) + dist D C > √10 · dist B C`.
2. **Sharp repaired Lemma 1 (`rightTriangle_polygonalChain_bound_coords`,
   `rightTriangle_polygonalChain_bound`, `rightTriangle_curve_bound`)**: whenever `H` is a concave
   `(x, y)`-monotone chain (or continuous rectifiable curve) from `B` to `D ∈ segment ℝ A C`
   contained in `△ABC` (so every segment has downward slope at least as steep as `BC`), we prove
   unconditionally that `3 · length(H) + dist D C ≤ √10 · dist B C`.
-/

public section

open scoped BigOperators ENNReal unitInterval

namespace Papers.arxiv_2103_05931

/-! ### 1. Algebraic Core of the Right-Triangle Inequality -/

section AlgebraicCore

/-- For `Δx ≥ 0`, `Δy ≥ 0`, `b ≥ 0`, `c > 0` with `c * Δy ≥ b * Δx`, the Euclidean segment length
`√(Δx² + Δy²)` is bounded by `(Δx / c) * √(b² + c²) + (Δy - (b / c) * Δx)`. -/
theorem norm_step_le_trapezoid_bound {b c dx dy : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hdx : 0 ≤ dx) (hslope : b * dx ≤ c * dy) :
    Real.sqrt (dx ^ 2 + dy ^ 2) ≤
      (dx / c) * Real.sqrt (b ^ 2 + c ^ 2) + (dy - (b / c) * dx) := by
  have hr : 0 ≤ dy - (b / c) * dx := by
    have : (b / c) * dx ≤ dy := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      linarith
    linarith
  have h1 : 0 ≤ (dx / c) * Real.sqrt (b ^ 2 + c ^ 2) := by positivity
  have hrhs : 0 ≤ (dx / c) * Real.sqrt (b ^ 2 + c ^ 2) + (dy - (b / c) * dx) := add_nonneg h1 hr
  rw [← Real.sqrt_sq hrhs]
  apply Real.sqrt_le_sqrt
  have hsq : Real.sqrt (b ^ 2 + c ^ 2) ^ 2 = b ^ 2 + c ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hge_b : b ≤ Real.sqrt (b ^ 2 + c ^ 2) :=
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hdiff :
      ((dx / c) * Real.sqrt (b ^ 2 + c ^ 2) + (dy - (b / c) * dx)) ^ 2 - (dx ^ 2 + dy ^ 2) =
      2 * (dx / c) * (dy - (b / c) * dx) * (Real.sqrt (b ^ 2 + c ^ 2) - b) := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
    nlinarith [hsq]
  have hnonneg : 0 ≤ 2 * (dx / c) * (dy - (b / c) * dx) * (Real.sqrt (b ^ 2 + c ^ 2) - b) := by
    have hsub : 0 ≤ Real.sqrt (b ^ 2 + c ^ 2) - b := sub_nonneg.mpr hge_b
    positivity
  linarith

/-- Cauchy–Schwarz bound `3 * b + c ≤ √10 * √(b² + c²)` for `b, c : ℝ`. -/
theorem three_mul_add_le_sqrt_ten (b c : ℝ) :
    3 * b + c ≤ Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) := by
  have hsq : (3 * b + c) ^ 2 ≤ 10 * (b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (b - 3 * c)]
  have hprod : Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) = Real.sqrt (10 * (b ^ 2 + c ^ 2)) :=
    (Real.sqrt_mul (by norm_num) _).symm
  rw [hprod]
  exact Real.le_sqrt_of_sq_le hsq

/-- Main trapezoid inequality: for `c > 0`, `0 ≤ d ≤ c`,
`3 * ((d / c) * √(b² + c²) + (b - (b / c) * d)) + (c - d) ≤ √10 * √(b² + c²)`. -/
theorem trapezoid_perimeter_bound {b c d : ℝ} (hc : 0 < c)
    (hd0 : 0 ≤ d) (hdc : d ≤ c) :
    3 * ((d / c) * Real.sqrt (b ^ 2 + c ^ 2) + (b - (b / c) * d)) + (c - d) ≤
      Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) := by
  have h3le : (3 : ℝ) ≤ Real.sqrt 10 := by
    have : (3 : ℝ) ^ 2 ≤ 10 := by norm_num
    exact Real.le_sqrt_of_sq_le this
  have hcs := three_mul_add_le_sqrt_ten b c
  have hratio0 : 0 ≤ d / c := div_nonneg hd0 hc.le
  have hratio1 : 0 ≤ 1 - d / c := by
    rw [sub_nonneg, div_le_one hc]; exact hdc
  have hrewrite :
      3 * ((d / c) * Real.sqrt (b ^ 2 + c ^ 2) + (b - (b / c) * d)) + (c - d) =
      (d / c) * (3 * Real.sqrt (b ^ 2 + c ^ 2)) + (1 - d / c) * (3 * b + c) := by
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
    ring
  rw [hrewrite]
  have hterm1 : (d / c) * (3 * Real.sqrt (b ^ 2 + c ^ 2)) ≤
      (d / c) * (Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2)) := by
    gcongr
  have hterm2 : (1 - d / c) * (3 * b + c) ≤
      (1 - d / c) * (Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2)) := by
    gcongr
  linarith

/-- Telescoping sum over `Fin m`. -/
private lemma fin_sum_sub_telescope : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope (m := m) (fun j ↦ f j.castSucc)
    have hsucc : ∀ i : Fin m, (i.castSucc : Fin (m + 1)).succ = i.succ.castSucc := fun _ ↦ rfl
    simp only [hsucc]
    rw [ih]
    have hlast : (Fin.last m : Fin (m + 1)).castSucc = (Fin.last m : Fin (m + 1)).castSucc := rfl
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hend : (Fin.last m : Fin (m + 1)).succ = Fin.last (m + 1) := rfl
    rw [h0, hend]
    ring

end AlgebraicCore

/-! ### 2. Repaired Lemma 1 (`lem4`) for Polygonal Chains and Continuous Curves -/

section RepairedLemma1

/-- Sum of Euclidean lengths of a polygonal chain `q : Fin (m + 1) → ℂ`. -/
noncomputable def polyChainLength {m : ℕ} (q : Fin (m + 1) → ℂ) : ℝ :=
  ∑ i : Fin m, dist (q i.castSucc) (q i.succ)

/-- Length of a polygonal chain is at most the right-trapezoid perimeter bound whenever the steps
are `x`-monotone and satisfy the slope lower bound `b * Δx ≤ c * Δy`. -/
theorem polyChainLength_le_trapezoid {m : ℕ} {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c)
    (q : Fin (m + 1) → ℂ)
    (hstart : q 0 = (b : ℂ) * Complex.I)
    (hend : q (Fin.last m) = (d : ℂ))
    (hx_mono : ∀ i : Fin m, (q i.castSucc).re ≤ (q i.succ).re)
    (hslope : ∀ i : Fin m,
      b * ((q i.succ).re - (q i.castSucc).re) ≤ c * ((q i.castSucc).im - (q i.succ).im)) :
    polyChainLength q ≤ (d / c) * Real.sqrt (b ^ 2 + c ^ 2) + (b - (b / c) * d) := by
  have hstep : ∀ i : Fin m, dist (q i.castSucc) (q i.succ) ≤
      (((q i.succ).re - (q i.castSucc).re) / c) * Real.sqrt (b ^ 2 + c ^ 2) +
      (((q i.castSucc).im - (q i.succ).im) -
        (b / c) * ((q i.succ).re - (q i.castSucc).re)) := by
    intro i
    have hdx : 0 ≤ (q i.succ).re - (q i.castSucc).re := sub_nonneg.mpr (hx_mono i)
    have hdist : dist (q i.castSucc) (q i.succ) =
        Real.sqrt (((q i.succ).re - (q i.castSucc).re) ^ 2 +
          ((q i.castSucc).im - (q i.succ).im) ^ 2) := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    rw [hdist]
    exact norm_step_le_trapezoid_bound hb hc hdx (hslope i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
  have htele_x : ∑ i : Fin m, ((q i.succ).re - (q i.castSucc).re) = d := by
    rw [fin_sum_sub_telescope (fun j ↦ (q j).re), hend, hstart]
    simp
  have htele_y : ∑ i : Fin m, ((q i.castSucc).im - (q i.succ).im) = b := by
    have h1 : ∑ i : Fin m, ((q i.succ).im - (q i.castSucc).im) = -b := by
      rw [fin_sum_sub_telescope (fun j ↦ (q j).im), hend, hstart]
      simp
    have h2 : ∑ i : Fin m, ((q i.castSucc).im - (q i.succ).im) =
        -(∑ i : Fin m, ((q i.succ).im - (q i.castSucc).im)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hsum_eq :
      ∑ i : Fin m,
        ((((q i.succ).re - (q i.castSucc).re) / c) * Real.sqrt (b ^ 2 + c ^ 2) +
          (((q i.castSucc).im - (q i.succ).im) -
            (b / c) * ((q i.succ).re - (q i.castSucc).re))) =
      (d / c) * Real.sqrt (b ^ 2 + c ^ 2) + (b - (b / c) * d) := by
    rw [Finset.sum_add_distrib]
    have hleft :
        ∑ i : Fin m, (((q i.succ).re - (q i.castSucc).re) / c) * Real.sqrt (b ^ 2 + c ^ 2) =
        (d / c) * Real.sqrt (b ^ 2 + c ^ 2) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, htele_x]
    have hright :
        ∑ i : Fin m, (((q i.castSucc).im - (q i.succ).im) -
          (b / c) * ((q i.succ).re - (q i.castSucc).re)) = b - (b / c) * d := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele_y, htele_x]
    rw [hleft, hright]
  exact hsum.trans_eq hsum_eq

/-- **Repaired Lemma 1 (`lem4`, polygonal chain form in right-angle coordinates)**:
given `b ≥ 0`, `c > 0`, `0 ≤ d ≤ c`, and a polygonal chain `q : Fin (m + 1) → ℂ` from
`B = b * I` to `D = d` whose steps are `x`-monotone and satisfy `b * Δx ≤ c * Δy`, we have
`3 * polyChainLength q + (c - d) ≤ √10 * √(b² + c²)`. -/
theorem rightTriangle_polygonalChain_bound_coords {m : ℕ} {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (q : Fin (m + 1) → ℂ)
    (hstart : q 0 = (b : ℂ) * Complex.I)
    (hend : q (Fin.last m) = (d : ℂ))
    (hx_mono : ∀ i : Fin m, (q i.castSucc).re ≤ (q i.succ).re)
    (hslope : ∀ i : Fin m,
      b * ((q i.succ).re - (q i.castSucc).re) ≤ c * ((q i.castSucc).im - (q i.succ).im)) :
    3 * polyChainLength q + (c - d) ≤ Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) := by
  have hlen := polyChainLength_le_trapezoid hb hc q hstart hend hx_mono hslope
  calc 3 * polyChainLength q + (c - d)
      ≤ 3 * ((d / c) * Real.sqrt (b ^ 2 + c ^ 2) + (b - (b / c) * d)) + (c - d) := by linarith
    _ ≤ Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) := trapezoid_perimeter_bound hc hd0 hdc

/-- Concave `(x, y)`-monotone polygonal chains inside `△(0, b*I, c)` automatically satisfy the
slope bound `b * (x_{i+1} - x_i) ≤ c * (y_i - y_{i+1})` on every segment. -/
theorem slope_bound_of_concave_in_triangle {m : ℕ} {b c : ℝ}
    (hc : 0 < c) (q : Fin (m + 1) → ℂ)
    (hstart : q 0 = (b : ℂ) * Complex.I)
    (hx_mono : ∀ i : Fin m, (q i.castSucc).re ≤ (q i.succ).re)
    (hy_anti : ∀ i : Fin m, (q i.succ).im ≤ (q i.castSucc).im)
    (hin_tri : ∀ j : Fin (m + 1), c * (q j).im + b * (q j).re ≤ b * c)
    (hconcave : ∀ i j : Fin m, i ≤ j →
      ((q i.castSucc).im - (q i.succ).im) * ((q j.succ).re - (q j.castSucc).re) ≤
      ((q j.castSucc).im - (q j.succ).im) * ((q i.succ).re - (q i.castSucc).re)) :
    ∀ k : Fin m,
      b * ((q k.succ).re - (q k.castSucc).re) ≤ c * ((q k.castSucc).im - (q k.succ).im) := by
  intro k
  set dxk : ℝ := (q k.succ).re - (q k.castSucc).re
  set dyk : ℝ := (q k.castSucc).im - (q k.succ).im
  have hdxk_nn : 0 ≤ dxk := sub_nonneg.mpr (hx_mono k)
  have hdyk_nn : 0 ≤ dyk := sub_nonneg.mpr (hy_anti k)
  rcases eq_or_lt_of_le hdxk_nn with hdx0 | hdx_pos
  · rw [← hdx0, mul_zero]
    exact mul_nonneg hc.le hdyk_nn
  · -- Sum `hconcave i k` over `i : Fin (k.val + 1)` via prefix chain `qPrefix`.
    let qPrefix : Fin (k.val + 1 + 1) → ℂ := fun j ↦ q ⟨j.val, by omega⟩
    have hsum_le :
        (∑ i : Fin (k.val + 1), ((qPrefix i.castSucc).im - (qPrefix i.succ).im)) * dxk ≤
        dyk * (∑ i : Fin (k.val + 1), ((qPrefix i.succ).re - (qPrefix i.castSucc).re)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : (⟨i.val, by omega⟩ : Fin m) ≤ k := by
        change i.val ≤ k.val
        omega
      exact hconcave ⟨i.val, by omega⟩ k hi_le
    have htele_x :
        ∑ i : Fin (k.val + 1), ((qPrefix i.succ).re - (qPrefix i.castSucc).re) =
        (q k.succ).re := by
      rw [fin_sum_sub_telescope (fun j ↦ (qPrefix j).re)]
      have h0 : qPrefix 0 = q 0 := rfl
      have hl : qPrefix (Fin.last (k.val + 1)) = q k.succ := rfl
      rw [h0, hl, hstart]
      simp
    have htele_y :
        ∑ i : Fin (k.val + 1), ((qPrefix i.castSucc).im - (qPrefix i.succ).im) =
        b - (q k.succ).im := by
      have h1 :
          ∑ i : Fin (k.val + 1), ((qPrefix i.succ).im - (qPrefix i.castSucc).im) =
          (q k.succ).im - b := by
        rw [fin_sum_sub_telescope (fun j ↦ (qPrefix j).im)]
        have h0 : qPrefix 0 = q 0 := rfl
        have hl : qPrefix (Fin.last (k.val + 1)) = q k.succ := rfl
        rw [h0, hl, hstart]
        simp
      have h2 :
          ∑ i : Fin (k.val + 1), ((qPrefix i.castSucc).im - (qPrefix i.succ).im) =
          -(∑ i : Fin (k.val + 1), ((qPrefix i.succ).im - (qPrefix i.castSucc).im)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      linarith
    rw [htele_x, htele_y] at hsum_le
    have htri := hin_tri k.succ
    have hx_nonneg : ∀ j : Fin (m + 1), 0 ≤ (q j).re := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        have : (⟨0, hj⟩ : Fin (m + 1)) = 0 := rfl
        rw [this, hstart]; simp
      | succ j ih =>
        have hprev := ih (by omega)
        have hstep := hx_mono ⟨j, by omega⟩
        exact hprev.trans hstep
    have hxk_pos : 0 < (q k.succ).re := by
      have h1 : 0 ≤ (q k.castSucc).re := hx_nonneg k.castSucc
      linarith
    have hkey : b * (q k.succ).re * dxk ≤ c * dyk * (q k.succ).re := by
      have h1 : b * (q k.succ).re ≤ c * (b - (q k.succ).im) := by linarith
      have h2 : b * (q k.succ).re * dxk ≤ c * (b - (q k.succ).im) * dxk :=
        mul_le_mul_of_nonneg_right h1 hdx_pos.le
      have h3 : c * ((b - (q k.succ).im) * dxk) ≤ c * (dyk * (q k.succ).re) :=
        mul_le_mul_of_nonneg_left hsum_le hc.le
      linarith
    nlinarith

/-- Adjacent concavity on a non-degenerate chain (`q i.castSucc ≠ q i.succ`) implies global
monotonicity of downward slopes. -/
theorem global_concave_of_adj_concave {m : ℕ} (q : Fin (m + 1) → ℂ)
    (hx_mono : ∀ i : Fin m, (q i.castSucc).re ≤ (q i.succ).re)
    (hy_anti : ∀ i : Fin m, (q i.succ).im ≤ (q i.castSucc).im)
    (hne : ∀ i : Fin m, q i.castSucc ≠ q i.succ)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < m),
      ((q ⟨i, by omega⟩).im - (q ⟨i + 1, by omega⟩).im) *
        ((q ⟨i + 2, by omega⟩).re - (q ⟨i + 1, by omega⟩).re) ≤
      ((q ⟨i + 1, by omega⟩).im - (q ⟨i + 2, by omega⟩).im) *
        ((q ⟨i + 1, by omega⟩).re - (q ⟨i, by omega⟩).re)) :
    ∀ i j : Fin m, i ≤ j →
      ((q i.castSucc).im - (q i.succ).im) * ((q j.succ).re - (q j.castSucc).re) ≤
      ((q j.castSucc).im - (q j.succ).im) * ((q i.succ).re - (q i.castSucc).re) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hab' : a ≤ b := hab
  clear hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab'
  clear hab'
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    have hstep := hadj (a + d) (by omega)
    set dxa := (q ⟨a + 1, by omega⟩).re - (q ⟨a, by omega⟩).re
    set dya := (q ⟨a, by omega⟩).im - (q ⟨a + 1, by omega⟩).im
    set dxm := (q ⟨a + d + 1, by omega⟩).re - (q ⟨a + d, by omega⟩).re
    set dym := (q ⟨a + d, by omega⟩).im - (q ⟨a + d + 1, by omega⟩).im
    set dxb := (q ⟨a + d + 2, by omega⟩).re - (q ⟨a + d + 1, by omega⟩).re
    set dyb := (q ⟨a + d + 1, by omega⟩).im - (q ⟨a + d + 2, by omega⟩).im
    have hdxa : 0 ≤ dxa := sub_nonneg.mpr (hx_mono ⟨a, ha⟩)
    have hdya : 0 ≤ dya := sub_nonneg.mpr (hy_anti ⟨a, ha⟩)
    have hdxm : 0 ≤ dxm := sub_nonneg.mpr (hx_mono ⟨a + d, by omega⟩)
    have hdym : 0 ≤ dym := sub_nonneg.mpr (hy_anti ⟨a + d, by omega⟩)
    have hdxb : 0 ≤ dxb := sub_nonneg.mpr (hx_mono ⟨a + d + 1, by omega⟩)
    have hdyb : 0 ≤ dyb := sub_nonneg.mpr (hy_anti ⟨a + d + 1, by omega⟩)
    rcases eq_or_lt_of_le hdxm with hdxm0 | hdxm_pos
    · have hdym_pos : 0 < dym := by
        rcases eq_or_lt_of_le hdym with h0 | hpos
        · exfalso
          apply hne ⟨a + d, by omega⟩
          apply Complex.ext
          · simp only [Fin.castSucc_mk, Fin.succ_mk]; linarith
          · simp only [Fin.castSucc_mk, Fin.succ_mk]; linarith
        · exact hpos
      have hdxb0 : dxb = 0 := by nlinarith
      simp only [Fin.castSucc_mk, Fin.succ_mk]
      change dya * dxb ≤ dyb * dxa
      rw [hdxb0, mul_zero]
      exact mul_nonneg hdyb hdxa
    · simp only [Fin.castSucc_mk, Fin.succ_mk] at hprev ⊢
      change dya * dxm ≤ dym * dxa at hprev
      change dym * dxb ≤ dyb * dxm at hstep
      change dya * dxb ≤ dyb * dxa
      have hmul : (dya * dxb) * dxm ≤ (dyb * dxa) * dxm := by nlinarith
      nlinarith

/-- Any orthonormal pair `(u, v)` in `ℂ` satisfies `v = I * u ∨ v = -(I * u)`. -/
private lemma eq_I_mul_or_neg_I_mul {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : u.re * v.re + u.im * v.im = 0) :
    v = Complex.I * u ∨ v = -(Complex.I * u) := by
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hv
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  have hdet : (u.re * v.im - u.im * v.re) ^ 2 = 1 := by
    nlinarith [sq_nonneg (u.re * v.re + u.im * v.im)]
  have hsign : u.re * v.im - u.im * v.re = 1 ∨ u.re * v.im - u.im * v.re = -1 := by
    rcases sq_eq_one_iff.mp hdet with h | h <;> simp [h]
  rcases hsign with hpos | hneg
  · left
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
  · right
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, neg_neg]
      nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]
    · simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_add]
      nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]

/-- **Coordinate-free Repaired Lemma 1 (`lem4`)** for any right triangle `△(A, B, C)` in `ℂ`
with right angle at `A`, `D ∈ segment ℝ A C`, and a concave monotone polygonal chain `q` from `B`
to `D` inside `△(A, B, C)`. -/
theorem rightTriangle_polygonalChain_bound {m : ℕ} {A B C D : ℂ}
    (hAC : C ≠ A) (horth : (B - A).re * (C - A).re + (B - A).im * (C - A).im = 0)
    {tD : ℝ} (htD0 : 0 ≤ tD) (htD1 : tD ≤ 1) (hD : D = A + (tD : ℂ) * (C - A))
    (q : Fin (m + 1) → ℂ) (hstart : q 0 = B) (hend : q (Fin.last m) = D)
    (u v : ℂ) (hu_eq : u = (C - A) / (‖C - A‖ : ℂ)) (hv_norm : ‖v‖ = 1)
    (hv_orth : u.re * v.re + u.im * v.im = 0)
    (hB_eq : B - A = (‖B - A‖ : ℂ) * v)
    (hx_mono : ∀ i : Fin m,
      ((q i.castSucc - A).re * u.re + (q i.castSucc - A).im * u.im) ≤
      ((q i.succ - A).re * u.re + (q i.succ - A).im * u.im))
    (hslope : ∀ i : Fin m,
      ‖B - A‖ * (((q i.succ - A).re * u.re + (q i.succ - A).im * u.im) -
        ((q i.castSucc - A).re * u.re + (q i.castSucc - A).im * u.im)) ≤
      ‖C - A‖ * (((q i.castSucc - A).re * v.re + (q i.castSucc - A).im * v.im) -
        ((q i.succ - A).re * v.re + (q i.succ - A).im * v.im))) :
    3 * polyChainLength q + dist D C ≤ Real.sqrt 10 * dist B C := by
  set b : ℝ := ‖B - A‖
  set c : ℝ := ‖C - A‖
  set d : ℝ := tD * c
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hAC)
  have hb : 0 ≤ b := norm_nonneg _
  have hd0 : 0 ≤ d := mul_nonneg htD0 hc.le
  have hdc : d ≤ c := by nlinarith
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_self (ne_of_gt hc)]
  let Φ : ℂ → ℂ := fun z ↦
    ⟨(z - A).re * u.re + (z - A).im * u.im, (z - A).re * v.re + (z - A).im * v.im⟩
  have hΦ_dist : ∀ z₁ z₂ : ℂ, dist (Φ z₁) (Φ z₂) = dist z₁ z₂ := by
    intro z₁ z₂
    rcases eq_I_mul_or_neg_I_mul hu_norm hv_norm hv_orth with rfl | rfl
    · have hΦ_eq : ∀ z : ℂ, Φ z = (z - A) * star u := fun z ↦ by
        apply Complex.ext <;> simp [Φ]
      rw [hΦ_eq z₁, hΦ_eq z₂, Complex.dist_eq, Complex.dist_eq]
      have hsub : (z₁ - A) * star u - (z₂ - A) * star u = (z₁ - z₂) * star u := by ring
      rw [hsub, norm_mul, norm_star, hu_norm, mul_one]
    · have hΦ_eq : ∀ z : ℂ, Φ z = star ((z - A) * star u) := fun z ↦ by
        apply Complex.ext <;> simp [Φ] <;> ring
      rw [hΦ_eq z₁, hΦ_eq z₂, Complex.dist_eq, Complex.dist_eq, ← star_sub, norm_star]
      have hsub : (z₁ - A) * star u - (z₂ - A) * star u = (z₁ - z₂) * star u := by ring
      rw [hsub, norm_mul, norm_star, hu_norm, mul_one]
  have hq_len : polyChainLength (Φ ∘ q) = polyChainLength q := by
    unfold polyChainLength
    refine Finset.sum_congr rfl fun i _ ↦ hΦ_dist (q i.castSucc) (q i.succ)
  have hΦB : Φ B = (b : ℂ) * Complex.I := by
    have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    apply Complex.ext
    · simp only [Φ, hB_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, Complex.I_re, Complex.I_im, mul_zero]
      nlinarith [hv_orth]
    · simp only [Φ, hB_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, Complex.I_re, Complex.I_im, mul_one]
      nlinarith [hv2]
  have hΦD : Φ D = (d : ℂ) := by
    have hCA_eq : C - A = (c : ℂ) * u := by
      rw [hu_eq, mul_div_cancel₀]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
    have hDA : D - A = (d : ℂ) * u := by
      rw [hD, add_sub_cancel_left, hCA_eq]
      simp only [d, Complex.ofReal_mul]
      ring
    have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    apply Complex.ext
    · simp only [Φ, hDA, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_im, add_zero]
      nlinarith [hu2]
    · simp only [Φ, hDA, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_im, add_zero]
      nlinarith [hv_orth]
  have hDC : dist D C = c - d := by
    have hsub : D - C = -(((1 - tD : ℝ) : ℂ) * (C - A)) := by
      rw [hD]; push_cast; ring
    rw [Complex.dist_eq, hsub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr htD1)]
    dsimp only [c, d]; ring
  have hBC : dist B C = Real.sqrt (b ^ 2 + c ^ 2) := by
    have hsub : B - C = (B - A) - (C - A) := by ring
    rw [Complex.dist_eq, hsub, Complex.norm_def, Complex.normSq_apply]
    congr 1
    have hb2 : b ^ 2 = (B - A).re ^ 2 + (B - A).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hc2 : c ^ 2 = (C - A).re ^ 2 + (C - A).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Complex.sub_re, Complex.sub_im] at horth hb2 hc2 ⊢
    nlinarith [horth, hb2, hc2]
  rw [← hq_len, hDC, hBC]
  exact rightTriangle_polygonalChain_bound_coords hb hc hd0 hdc (Φ ∘ q)
    (by simp [hstart, hΦB]) (by simp [hend, hΦD]) hx_mono hslope

/-- **Repaired Lemma 1 (`lem4`, continuous rectifiable curve form)**: for any curve
`γ : ℝ → ℂ` on `[0, 1]` from `B = b * I` to `D = d` (`b ≥ 0, c > 0, 0 ≤ d ≤ c`) that is
`x`-monotone, `y`-antitone, contained in `△(0, b*I, c)`, and concave on `[0, 1]`, the total
Euclidean arc length `eVariationOn γ (Set.Icc 0 1)` is finite and satisfies
`3 * (eVariationOn γ (Set.Icc 0 1)).toReal + (c - d) ≤ √10 * √(b² + c²)`. -/
theorem rightTriangle_curve_bound {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 < c) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (γ : ℝ → ℂ)
    (hstart : γ 0 = (b : ℂ) * Complex.I)
    (hend : γ 1 = (d : ℂ))
    (hx_mono : MonotoneOn (fun t ↦ (γ t).re) (Set.Icc 0 1))
    (hy_anti : AntitoneOn (fun t ↦ (γ t).im) (Set.Icc 0 1))
    (hin_tri : ∀ t ∈ Set.Icc (0 : ℝ) 1, c * (γ t).im + b * (γ t).re ≤ b * c)
    (hconcave : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s ≤ t → t ≤ u →
      ((γ s).im - (γ t).im) * ((γ u).re - (γ t).re) ≤
      ((γ t).im - (γ u).im) * ((γ t).re - (γ s).re)) :
    eVariationOn γ (Set.Icc 0 1) ≠ ⊤ ∧
      3 * (eVariationOn γ (Set.Icc 0 1)).toReal + (c - d) ≤
        Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) := by
  set L : ℝ := (d / c) * Real.sqrt (b ^ 2 + c ^ 2) + (b - (b / c) * d)
  have hL_nn : 0 ≤ L := by
    have h1 : 0 ≤ (d / c) * Real.sqrt (b ^ 2 + c ^ 2) := by positivity
    have h2 : 0 ≤ b - (b / c) * d := by
      have : (b / c) * d ≤ b := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc]
        nlinarith
      linarith
    linarith
  have hev_le : eVariationOn γ (Set.Icc 0 1) ≤ ENNReal.ofReal L := by
    unfold eVariationOn
    refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
    -- Extend the partition `u : ℕ → ℝ` (on `0, ..., m`) with endpoints `0` and `1`.
    let t : Fin (m + 3) → ℝ := fun j ↦
      if j.val = 0 then 0
      else if j.val = m + 2 then 1
      else u (j.val - 1)
    have ht_mem : ∀ j : Fin (m + 3), t j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j
      dsimp only [t]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hu_mem _
    have ht_mono : Monotone t := by
      intro j₁ j₂ hle
      have hval : j₁.val ≤ j₂.val := hle
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact le_rfl
      · exact zero_le_one
      · exact (hu_mem _).1
      · omega
      · exact le_rfl
      · omega
      · omega
      · exact (hu_mem _).2
      · exact hu_mono (by omega)
    let q : Fin (m + 3) → ℂ := fun j ↦ γ (t j)
    have hq_start : q 0 = (b : ℂ) * Complex.I := by simp [q, t, hstart]
    have hq_end : q (Fin.last (m + 2)) = (d : ℂ) := by simp [q, t, hend]
    have hq_x : ∀ i : Fin (m + 2), (q i.castSucc).re ≤ (q i.succ).re := fun i ↦
      hx_mono (ht_mem _) (ht_mem _) (ht_mono (Fin.castSucc_le_succ i))
    have hq_y : ∀ i : Fin (m + 2), (q i.succ).im ≤ (q i.castSucc).im := fun i ↦
      hy_anti (ht_mem _) (ht_mem _) (ht_mono (Fin.castSucc_le_succ i))
    have hq_tri : ∀ j : Fin (m + 3), c * (q j).im + b * (q j).re ≤ b * c := fun j ↦
      hin_tri (t j) (ht_mem j)
    have hq_conc : ∀ i j : Fin (m + 2), i ≤ j →
        ((q i.castSucc).im - (q i.succ).im) * ((q j.succ).re - (q j.castSucc).re) ≤
        ((q j.castSucc).im - (q j.succ).im) * ((q i.succ).re - (q i.castSucc).re) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have h1 := hconcave (t i.castSucc) (ht_mem _) (t i.succ) (ht_mem _)
          (t j.castSucc) (ht_mem _) (ht_mono (Fin.castSucc_le_succ i))
          (ht_mono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
        have h2 := hconcave (t i.succ) (ht_mem _) (t j.castSucc) (ht_mem _)
          (t j.succ) (ht_mem _)
          (ht_mono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
          (ht_mono (Fin.castSucc_le_succ j))
        have h3 := hconcave (t i.castSucc) (ht_mem _) (t i.succ) (ht_mem _)
          (t j.succ) (ht_mem _) (ht_mono (Fin.castSucc_le_succ i))
          (ht_mono (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)))
        have hdx_i : 0 ≤ (q i.succ).re - (q i.castSucc).re := sub_nonneg.mpr (hq_x i)
        have hdy_i : 0 ≤ (q i.castSucc).im - (q i.succ).im := sub_nonneg.mpr (hq_y i)
        have hdx_m : 0 ≤ (q j.castSucc).re - (q i.succ).re :=
          sub_nonneg.mpr (hx_mono (ht_mem _) (ht_mem _)
            (ht_mono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))))
        have hdy_m : 0 ≤ (q i.succ).im - (q j.castSucc).im :=
          sub_nonneg.mpr (hy_anti (ht_mem _) (ht_mem _)
            (ht_mono (Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))))
        have hdx_j : 0 ≤ (q j.succ).re - (q j.castSucc).re := sub_nonneg.mpr (hq_x j)
        have hdy_j : 0 ≤ (q j.castSucc).im - (q j.succ).im := sub_nonneg.mpr (hq_y j)
        dsimp only [q] at hdx_i hdy_i hdx_m hdy_m hdx_j hdy_j ⊢
        rcases eq_or_lt_of_le hdx_m with hdxm0 | hdxm_pos
        · rcases eq_or_lt_of_le hdy_m with hdym0 | hdym_pos
          · nlinarith [h3]
          · have hdxj0 : (γ (t j.succ)).re - (γ (t j.castSucc)).re = 0 := by nlinarith [h2]
            rw [hdxj0, mul_zero]
            exact mul_nonneg hdy_j hdx_i
        · have hmul :
              (((γ (t i.castSucc)).im - (γ (t i.succ)).im) *
                ((γ (t j.succ)).re - (γ (t j.castSucc)).re)) *
              ((γ (t j.castSucc)).re - (γ (t i.succ)).re) ≤
              (((γ (t j.castSucc)).im - (γ (t j.succ)).im) *
                ((γ (t i.succ)).re - (γ (t i.castSucc)).re)) *
              ((γ (t j.castSucc)).re - (γ (t i.succ)).re) := by
            nlinarith [h1, h2]
          nlinarith
    have hq_slope := slope_bound_of_concave_in_triangle hc q hq_start hq_x hq_y hq_tri hq_conc
    have hq_len := polyChainLength_le_trapezoid hb hc q hq_start hq_end hq_x hq_slope
    have hpart_le :
        ∑ i ∈ Finset.range m, dist (γ (u i)) (γ (u (i + 1))) ≤ polyChainLength q := by
      unfold polyChainLength
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ dist (γ (u i)) (γ (u (i + 1)))) m]
      let emb : Fin m ↪ Fin (m + 2) :=
        ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by
          have h1 : a.val + 1 = b.val + 1 := congrArg Fin.val h
          omega)⟩
      have hterm : ∀ i : Fin m,
          dist (γ (u i.val)) (γ (u (i.val + 1))) =
          dist (q (emb i).castSucc) (q (emb i).succ) := by
        intro i
        have h1 : t (emb i).castSucc = u i.val := by
          have hv : ((emb i).castSucc).val = i.val + 1 := rfl
          have hne0 : i.val + 1 ≠ 0 := by omega
          have hne2 : i.val + 1 ≠ m + 2 := by omega
          simp only [t, hv, hne0, hne2, ↓reduceIte, Nat.add_sub_cancel]
        have h2 : t (emb i).succ = u (i.val + 1) := by
          have hv : ((emb i).succ).val = i.val + 2 := rfl
          have hne0 : i.val + 2 ≠ 0 := by omega
          have hne2 : i.val + 2 ≠ m + 2 := by omega
          simp only [t, hv, hne0, hne2, ↓reduceIte]
          congr 1
        simp only [q, h1, h2]
      calc ∑ i : Fin m, dist (γ (u i.val)) (γ (u (i.val + 1)))
          = ∑ i : Fin m, dist (q (emb i).castSucc) (q (emb i).succ) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ j ∈ Finset.univ.map emb, dist (q j.castSucc) (q j.succ) :=
            (Finset.sum_map Finset.univ emb (fun j ↦ dist (q j.castSucc) (q j.succ))).symm
        _ ≤ ∑ j : Fin (m + 2), dist (q j.castSucc) (q j.succ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ dist_nonneg
    have hreal_le : ∑ i ∈ Finset.range m, dist (γ (u i)) (γ (u (i + 1))) ≤ L :=
      hpart_le.trans hq_len
    calc ∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i))
        = ∑ i ∈ Finset.range m, ENNReal.ofReal (dist (γ (u i)) (γ (u (i + 1)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edist_dist, dist_comm]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range m, dist (γ (u i)) (γ (u (i + 1)))) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
      _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal hreal_le
  have hfin : eVariationOn γ (Set.Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hev_le
  refine ⟨hfin, ?_⟩
  have htoReal : (eVariationOn γ (Set.Icc 0 1)).toReal ≤ L := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hev_le
    rwa [ENNReal.toReal_ofReal hL_nn] at this
  calc 3 * (eVariationOn γ (Set.Icc 0 1)).toReal + (c - d)
      ≤ 3 * L + (c - d) := by linarith
    _ ≤ Real.sqrt 10 * Real.sqrt (b ^ 2 + c ^ 2) := trapezoid_perimeter_bound hc hd0 hdc

end RepairedLemma1

/-! ### 3. Counterexamples to the Literal Statement of Lemma 1 (`lem4`) -/

section LiteralCounterexamples

/-- **Counterexample 1 to the literal statement of Lemma 1 (`lem4`, `main.tex` lines 306–312)**:
in the right triangle `A = 0, B = I, C = 1` with `D = 9/10 ∈ segment ℝ A C`, the 2-segment strictly
`y`-monotone polygonal chain `H : B → 9/10 + (99/100)*I → D` bounds a strictly convex quadrilateral
`A–D–M–B` (`H` together with `AB` and `AD`), yet satisfies
`3 * polyChainLength H + dist D C > √10 * dist B C`. -/
theorem literal_lem4_counterexample :
    ∃ (A B C D : ℂ) (q : Fin 3 → ℂ),
      (B - A).re * (C - A).re + (B - A).im * (C - A).im = 0 ∧
      D ∈ segment ℝ A C ∧
      q 0 = B ∧ q 2 = D ∧
      (q 2).im < (q 1).im ∧ (q 1).im < (q 0).im ∧
      -- `A, D, q 1, B` is a strictly convex quad (positive CCW cross products at 4 corners)
      0 < (D - A).re * (q 1 - D).im - (D - A).im * (q 1 - D).re ∧
      0 < (q 1 - D).re * (B - q 1).im - (q 1 - D).im * (B - q 1).re ∧
      0 < (B - q 1).re * (A - B).im - (B - q 1).im * (A - B).re ∧
      0 < (A - B).re * (D - A).im - (A - B).im * (D - A).re ∧
      Real.sqrt 10 * dist B C < 3 * polyChainLength q + dist D C := by
  let A : ℂ := 0
  let B : ℂ := Complex.I
  let C : ℂ := 1
  let D : ℂ := (9 / 10 : ℝ)
  let M : ℂ := ⟨9 / 10, 99 / 100⟩
  let q : Fin 3 → ℂ := ![B, M, D]
  refine ⟨A, B, C, D, q, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A, B, C]
  · refine ⟨1 / 10, 9 / 10, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [A, C, D, smul_zero, zero_add, Complex.real_smul, mul_one]
  · simp [q, M, D]
  · simp [q, M, B]; norm_num
  · simp [q, A, D, M]
  · simp [q, D, M, B]
  · simp [q, M, B, A]
  · simp [B, A, D]
  · have hlen : polyChainLength q = dist B M + dist M D := by
      simp [polyChainLength, Fin.sum_univ_two, q]
    have hBM : (9 / 10 : ℝ) ≤ dist B M := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hsq : (9 / 10 : ℝ) ^ 2 ≤ (B - M).re * (B - M).re + (B - M).im * (B - M).im := by
        simp [B, M]; norm_num
      exact Real.le_sqrt_of_sq_le hsq
    have hMD : (99 / 100 : ℝ) ≤ dist M D := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hsq : (99 / 100 : ℝ) ^ 2 ≤ (M - D).re * (M - D).re + (M - D).im * (M - D).im := by
        simp [M, D]; norm_num
      exact Real.le_sqrt_of_sq_le hsq
    have hDC : dist D C = 1 / 10 := by
      rw [Complex.dist_eq]
      have hsub : D - C = ((-1 / 10 : ℝ) : ℂ) := by simp [D, C]; norm_num
      rw [hsub, Complex.norm_real]
      norm_num
    have hBC : dist B C = Real.sqrt 2 := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [B, C]; norm_num
    have hprod : Real.sqrt 10 * dist B C = Real.sqrt 20 := by
      rw [hBC, ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [hlen, hDC, hprod]
    have h20 : Real.sqrt 20 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- **Counterexample 2 to the literal statement of Lemma 1 (`lem4`), even with `H ⊆ △ABC`**:
in `△(0, I, 1)` with `D = 1/10 ∈ segment ℝ A C`, the 2-segment strictly `y`-monotone polygonal
chain `H : B = I → M = 9/10 + (1/20)*I → D = 1/10` lies **entirely inside** `convexHull ℝ {A, B, C}`
and bounds the strictly convex quadrilateral `A–D–M–B`, yet still satisfies
`3 * polyChainLength H + dist D C > √10 * dist B C`. This proves that `x`-monotonicity (i.e.,
containment in the right trapezoid `ABED`) is genuinely necessary. -/
theorem literal_lem4_inside_triangle_counterexample :
    ∃ (A B C D : ℂ) (q : Fin 3 → ℂ),
      (B - A).re * (C - A).re + (B - A).im * (C - A).im = 0 ∧
      D ∈ segment ℝ A C ∧
      (∀ i : Fin 3, q i ∈ convexHull ℝ ({A, B, C} : Set ℂ)) ∧
      q 0 = B ∧ q 2 = D ∧
      (q 2).im < (q 1).im ∧ (q 1).im < (q 0).im ∧
      0 < (D - A).re * (q 1 - D).im - (D - A).im * (q 1 - D).re ∧
      0 < (q 1 - D).re * (B - q 1).im - (q 1 - D).im * (B - q 1).re ∧
      0 < (B - q 1).re * (A - B).im - (B - q 1).im * (A - B).re ∧
      0 < (A - B).re * (D - A).im - (A - B).im * (D - A).re ∧
      Real.sqrt 10 * dist B C < 3 * polyChainLength q + dist D C := by
  let A : ℂ := 0
  let B : ℂ := Complex.I
  let C : ℂ := 1
  let D : ℂ := (1 / 10 : ℝ)
  let M : ℂ := ⟨9 / 10, 1 / 20⟩
  let q : Fin 3 → ℂ := ![B, M, D]
  have hA_mem : A ∈ convexHull ℝ ({A, B, C} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hB_mem : B ∈ convexHull ℝ ({A, B, C} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hC_mem : C ∈ convexHull ℝ ({A, B, C} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hconv : Convex ℝ (convexHull ℝ ({A, B, C} : Set ℂ)) := convex_convexHull ℝ _
  have hD_mem : D ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
    have hcomb : (9 / 10 : ℝ) • A + (1 / 10 : ℝ) • C = D := by
      apply Complex.ext <;> simp [A, C, D]
    rw [← hcomb]
    exact hconv hA_mem hC_mem (by norm_num) (by norm_num) (by norm_num)
  have hM_mem : M ∈ convexHull ℝ ({A, B, C} : Set ℂ) := by
    have hAB : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B ∈ convexHull ℝ ({A, B, C} : Set ℂ) :=
      hconv hA_mem hB_mem (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (1 / 10 : ℝ) • ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) + (9 / 10 : ℝ) • C = M := by
      apply Complex.ext
      · simp [A, B, C, M]
      · simp [A, B, C, M]; norm_num
    rw [← hcomb]
    exact hconv hAB hC_mem (by norm_num) (by norm_num) (by norm_num)
  refine ⟨A, B, C, D, q, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A, B, C]
  · refine ⟨9 / 10, 1 / 10, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [A, C, D, smul_zero, zero_add, Complex.real_smul, mul_one]
  · intro i
    fin_cases i
    · exact hB_mem
    · exact hM_mem
    · exact hD_mem
  · simp [q, M, D]
  · simp [q, M, B]; norm_num
  · simp [q, A, D, M]
  · simp [q, D, M, B]; norm_num
  · simp [q, M, B, A]
  · simp [B, A, D]
  · have hlen : polyChainLength q = dist B M + dist M D := by
      simp [polyChainLength, Fin.sum_univ_two, q]
    have hBM : (13 / 10 : ℝ) ≤ dist B M := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hsq : (13 / 10 : ℝ) ^ 2 ≤ (B - M).re * (B - M).re + (B - M).im * (B - M).im := by
        simp [B, M]; norm_num
      exact Real.le_sqrt_of_sq_le hsq
    have hMD : (8 / 10 : ℝ) ≤ dist M D := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hsq : (8 / 10 : ℝ) ^ 2 ≤ (M - D).re * (M - D).re + (M - D).im * (M - D).im := by
        simp [M, D]; norm_num
      exact Real.le_sqrt_of_sq_le hsq
    have hDC : dist D C = 9 / 10 := by
      rw [Complex.dist_eq]
      have hsub : D - C = ((-9 / 10 : ℝ) : ℂ) := by simp [D, C]; norm_num
      rw [hsub, Complex.norm_real]
      norm_num
    have hBC : dist B C = Real.sqrt 2 := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      congr 1; simp [B, C]; norm_num
    have hprod : Real.sqrt 10 * dist B C = Real.sqrt 20 := by
      rw [hBC, ← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [hlen, hDC, hprod]
    have h20 : Real.sqrt 20 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

end LiteralCounterexamples

end Papers.arxiv_2103_05931

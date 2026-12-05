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

public import Papers.arxiv_2103_05931.RightTriangleLemma

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-Dimensional Sleeve Funnel Right-Triangle Bound

This module establishes the finite-dimensional optimization core (`sleeve_funnel_bound`) underlying
the geodesic funnel right-triangle inequality (used in Lemma 2 / Theorem 1 for simple polygons and
trapezoid-tree subregions):

Given non-negative slab widths `w : Fin (m + 1) → ℝ`, a source y-coordinate `y0`, closed vertical
portal intervals `[lo i, hi i]` (`i : Fin m`), and a target vertical chord `[yL, yR]`:
- If `(z_star, y_star)` minimizes `sleeveLen w y0 z' y'` jointly over `z' ∈ ∏ [lo i, hi i]` and
  `y' ∈ [yL, yR]`, and
- `z` minimizes `sleeveLen w y0 z' y` over `z' ∈ ∏ [lo i, hi i]` for any target `y ∈ [yL, yR]`,

then:
`3 * sleeveLen w y0 z_star y_star + |y_star - y| ≤ √10 * sleeveLen w y0 z y`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. Sleeve Chains, Continuity, and Minimizer Existence -/

section SleeveDefs

/-- The `(m + 2)` y-coordinates along a sleeve with `m` intermediate portals:
`y0` at index `0`, `z i` at index `i + 1`, and `y` at index `m + 1`. -/
def sleeveY (y0 : ℝ) {m : ℕ} (z : Fin m → ℝ) (y : ℝ) (k : Fin (m + 2)) : ℝ :=
  if h0 : k.1 = 0 then y0
  else if hm : k.1 = m + 1 then y
  else z ⟨k.1 - 1, by omega⟩

@[simp]
theorem sleeveY_zero (y0 : ℝ) {m : ℕ} (z : Fin m → ℝ) (y : ℝ) :
    sleeveY y0 z y 0 = y0 := by
  simp [sleeveY]

@[simp]
theorem sleeveY_last (y0 : ℝ) {m : ℕ} (z : Fin m → ℝ) (y : ℝ) :
    sleeveY y0 z y (Fin.last (m + 1)) = y := by
  simp [sleeveY]

theorem sleeveY_succ_castSucc (y0 : ℝ) {m : ℕ} (z : Fin m → ℝ) (y : ℝ) (i : Fin m) :
    sleeveY y0 z y i.succ.castSucc = z i := by
  have h1 : (i.succ.castSucc : Fin (m + 2)).1 ≠ 0 := by simp
  have h2 : (i.succ.castSucc : Fin (m + 2)).1 ≠ m + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  simp only [sleeveY, h1, h2, ↓reduceDIte]
  rfl

/-- Polygonal chain length across `m + 1` steps of widths `w j ≥ 0` and y-values `sleeveY`. -/
noncomputable def sleeveLen {m : ℕ} (w : Fin (m + 1) → ℝ) (y0 : ℝ)
    (z : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin (m + 1),
    Real.sqrt ((w j) ^ 2 + (sleeveY y0 z y j.succ - sleeveY y0 z y j.castSucc) ^ 2)

theorem sleeveLen_eq_sum {m : ℕ} (w : Fin (m + 1) → ℝ) (y0 : ℝ) (z : Fin m → ℝ) (y : ℝ) :
    sleeveLen w y0 z y =
      ∑ j : Fin (m + 1),
        Real.sqrt ((w j) ^ 2 + (sleeveY y0 z y j.succ - sleeveY y0 z y j.castSucc) ^ 2) := by rfl

theorem sleeveLen_nonneg {m : ℕ} (w : Fin (m + 1) → ℝ) (y0 : ℝ) (z : Fin m → ℝ) (y : ℝ) :
    0 ≤ sleeveLen w y0 z y :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma continuous_eval_fin {m : ℕ} (i : Fin m) :
    Continuous (fun z : Fin m → ℝ ↦ z i) :=
  Metric.continuous_iff.mpr fun z ε hε ↦
    ⟨ε, hε, fun z' hz' ↦ (dist_le_pi_dist z' z i).trans_lt hz'⟩

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (f : ι → α → ℝ) (hf : ∀ j ∈ S, Continuous (f j)) :
    Continuous (fun x ↦ ∑ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_box {m : ℕ} (lo hi : Fin m → ℝ) :
    IsCompact {z : Fin m → ℝ | ∀ i, z i ∈ Set.Icc (lo i) (hi i)} := by
  have hcl : IsClosed {z : Fin m → ℝ | ∀ i, z i ∈ Set.Icc (lo i) (hi i)} := by
    have heq : {z : Fin m → ℝ | ∀ i, z i ∈ Set.Icc (lo i) (hi i)} =
        ⋂ i : Fin m, (fun z : Fin m → ℝ ↦ z i) ⁻¹' Set.Icc (lo i) (hi i) := by
      ext z; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_eval_fin i)
  have hbdd : Bornology.IsBounded {z : Fin m → ℝ | ∀ i, z i ∈ Set.Icc (lo i) (hi i)} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let M : ℝ := ∑ i : Fin m, (|lo i| + |hi i|)
    refine ⟨M, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ by positivity)]
    intro i
    have hzi : ‖z i‖ ≤ |lo i| + |hi i| := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hz i).1, neg_abs_le (lo i), abs_nonneg (hi i)],
        by linarith [(hz i).2, le_abs_self (hi i), abs_nonneg (lo i)]⟩
    exact hzi.trans (Finset.single_le_sum (f := fun j : Fin m ↦ |lo j| + |hi j|)
      (fun j _ ↦ by positivity) (Finset.mem_univ i))
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

/-- Existence of a minimizer `z ∈ ∏ [lo i, hi i]` of `sleeveLen w y0 z y` for fixed `y`. -/
theorem exists_sleeve_min {m : ℕ} (w : Fin (m + 1) → ℝ) (y0 : ℝ)
    {lo hi : Fin m → ℝ} (hlohi : ∀ i, lo i ≤ hi i) (y : ℝ) :
    ∃ z : Fin m → ℝ, (∀ i, z i ∈ Set.Icc (lo i) (hi i)) ∧
      ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
        sleeveLen w y0 z y ≤ sleeveLen w y0 z' y := by
  let B : Set (Fin m → ℝ) := {z | ∀ i, z i ∈ Set.Icc (lo i) (hi i)}
  have hB_comp : IsCompact B := isCompact_box lo hi
  have hB_ne : B.Nonempty := ⟨lo, fun i ↦ ⟨le_rfl, hlohi i⟩⟩
  have hcontY : ∀ k : Fin (m + 2), Continuous (fun z : Fin m → ℝ ↦ sleeveY y0 z y k) := fun k ↦ by
    unfold sleeveY; split_ifs
    · exact continuous_const
    · exact continuous_const
    · exact continuous_eval_fin _
  have hcont : Continuous (fun z : Fin m → ℝ ↦ sleeveLen w y0 z y) :=
    continuous_finset_sum_real Finset.univ _ fun j _ ↦
      Real.continuous_sqrt.comp
        (continuous_const.add (((hcontY j.succ).sub (hcontY j.castSucc)).pow 2))
  obtain ⟨z, hzB, hzmin⟩ := hB_comp.exists_isMinOn hB_ne hcont.continuousOn
  exact ⟨z, hzB, fun z' hz' ↦ hzmin hz'⟩

/-- Existence of a joint minimizer `(z_star, y_star)` over `∏ [lo i, hi i] × [yL, yR]`. -/
theorem exists_sleeve_joint_min {m : ℕ} (w : Fin (m + 1) → ℝ) (y0 : ℝ)
    {lo hi : Fin m → ℝ} (hlohi : ∀ i, lo i ≤ hi i) {yL yR : ℝ} (hyLR : yL ≤ yR) :
    ∃ (z_star : Fin m → ℝ) (y_star : ℝ),
      (∀ i, z_star i ∈ Set.Icc (lo i) (hi i)) ∧ y_star ∈ Set.Icc yL yR ∧
      ∀ (z' : Fin m → ℝ), (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
        ∀ y' ∈ Set.Icc yL yR, sleeveLen w y0 z_star y_star ≤ sleeveLen w y0 z' y' := by
  let lo' : Fin (m + 1) → ℝ := Fin.snoc lo yL
  let hi' : Fin (m + 1) → ℝ := Fin.snoc hi yR
  let B : Set (Fin (m + 1) → ℝ) := {u | ∀ i, u i ∈ Set.Icc (lo' i) (hi' i)}
  have hB_comp : IsCompact B := isCompact_box lo' hi'
  have hB_ne : B.Nonempty := ⟨lo', fun i ↦ by
    refine ⟨le_rfl, ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [lo', hi'] using hyLR
    · simpa [lo', hi'] using hlohi j⟩
  have hcontY : ∀ k : Fin (m + 2),
      Continuous (fun u : Fin (m + 1) → ℝ ↦
        sleeveY y0 (fun i : Fin m ↦ u i.castSucc) (u (Fin.last m)) k) := fun k ↦ by
    unfold sleeveY; split_ifs
    · exact continuous_const
    · exact continuous_eval_fin (Fin.last m)
    · exact continuous_eval_fin _
  have hcont : Continuous (fun u : Fin (m + 1) → ℝ ↦
      sleeveLen w y0 (fun i : Fin m ↦ u i.castSucc) (u (Fin.last m))) :=
    continuous_finset_sum_real Finset.univ _ fun j _ ↦
      Real.continuous_sqrt.comp
        (continuous_const.add (((hcontY j.succ).sub (hcontY j.castSucc)).pow 2))
  obtain ⟨u, huB, humin⟩ := hB_comp.exists_isMinOn hB_ne hcont.continuousOn
  refine ⟨fun i ↦ u i.castSucc, u (Fin.last m), fun i ↦ ?_, ?_, fun z' hz' y' hy' ↦ ?_⟩
  · simpa [lo', hi'] using huB i.castSucc
  · simpa [lo', hi'] using huB (Fin.last m)
  · let u' : Fin (m + 1) → ℝ := Fin.snoc z' y'
    have hu'B : u' ∈ B := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [u', lo', hi'] using hy'
      · simpa [u', lo', hi'] using hz' j
    have hle : sleeveLen w y0 (fun i : Fin m ↦ u i.castSucc) (u (Fin.last m)) ≤
        sleeveLen w y0 (fun i : Fin m ↦ u' i.castSucc) (u' (Fin.last m)) := humin hu'B
    have heq : (fun i : Fin m ↦ u' i.castSucc) = z' := funext fun i ↦ by simp [u']
    have hlast : u' (Fin.last m) = y' := by simp [u']
    rwa [heq, hlast] at hle

end SleeveDefs

/-! ### 2. Elementary Submodularity and Quadratic Perturbation Lemmas -/

section ElementaryBounds

/-- Exact 1-step submodularity of `√(W² + (b - a)²)` via crossing segments in `ℂ`. -/
private lemma sqrt_step_submodular (W a₁ a₂ b₁ b₂ : ℝ) :
    Real.sqrt (W ^ 2 + (min b₁ b₂ - min a₁ a₂) ^ 2) +
      Real.sqrt (W ^ 2 + (max b₁ b₂ - max a₁ a₂) ^ 2) ≤
    Real.sqrt (W ^ 2 + (b₁ - a₁) ^ 2) + Real.sqrt (W ^ 2 + (b₂ - a₂) ^ 2) := by
  have hnorm : ∀ u v : ℝ, Real.sqrt (u ^ 2 + v ^ 2) = ‖(⟨u, v⟩ : ℂ)‖ := fun u v ↦ by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; ring
  have hcross : ∀ x₁ x₂ y₁ y₂ : ℝ, x₁ ≤ x₂ → y₂ < y₁ →
      Real.sqrt (W ^ 2 + (y₂ - x₁) ^ 2) + Real.sqrt (W ^ 2 + (y₁ - x₂) ^ 2) ≤
      Real.sqrt (W ^ 2 + (y₁ - x₁) ^ 2) + Real.sqrt (W ^ 2 + (y₂ - x₂) ^ 2) := by
    intro x₁ x₂ y₁ y₂ hx hy
    set d₁ : ℝ := x₂ - x₁
    set d₂ : ℝ := y₁ - y₂
    have hd1 : 0 ≤ d₁ := sub_nonneg.mpr hx
    have hd2 : 0 < d₂ := sub_pos.mpr hy
    have hden : 0 < d₁ + d₂ := by linarith
    set t : ℝ := d₁ / (d₁ + d₂)
    have ht0 : 0 ≤ t := div_nonneg hd1 hden.le
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg]; exact (div_le_one hden).mpr (by linarith)
    let p₁ : ℂ := ⟨t * W, t * (y₁ - x₁)⟩
    let q₁ : ℂ := ⟨(1 - t) * W, (1 - t) * (y₁ - x₁)⟩
    let p₂ : ℂ := ⟨t * W, t * (y₂ - x₂)⟩
    let q₂ : ℂ := ⟨(1 - t) * W, (1 - t) * (y₂ - x₂)⟩
    have hsum1 : p₁ + q₂ = ⟨W, y₂ - x₁⟩ := by
      apply Complex.ext
      · simp only [Complex.add_re, p₁, q₂]; ring
      · simp only [Complex.add_im, p₁, q₂]
        have h1 : t * (y₁ - x₁) + (1 - t) * (y₂ - x₂) = y₂ - x₁ := by
          dsimp only [t, d₁, d₂]; field_simp [hden.ne']; ring
        exact h1
    have hsum2 : p₂ + q₁ = ⟨W, y₁ - x₂⟩ := by
      apply Complex.ext
      · simp only [Complex.add_re, p₂, q₁]; ring
      · simp only [Complex.add_im, p₂, q₁]
        have h2 : t * (y₂ - x₂) + (1 - t) * (y₁ - x₁) = y₁ - x₂ := by
          dsimp only [t, d₁, d₂]; field_simp [hden.ne']; ring
        exact h2
    have hp1 : ‖p₁‖ = t * ‖(⟨W, y₁ - x₁⟩ : ℂ)‖ := by
      have : p₁ = (t : ℂ) * ⟨W, y₁ - x₁⟩ := by apply Complex.ext <;> simp [p₁]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hq1 : ‖q₁‖ = (1 - t) * ‖(⟨W, y₁ - x₁⟩ : ℂ)‖ := by
      have : q₁ = ((1 - t : ℝ) : ℂ) * ⟨W, y₁ - x₁⟩ := by apply Complex.ext <;> simp [q₁]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1]
    have hp2 : ‖p₂‖ = t * ‖(⟨W, y₂ - x₂⟩ : ℂ)‖ := by
      have : p₂ = (t : ℂ) * ⟨W, y₂ - x₂⟩ := by apply Complex.ext <;> simp [p₂]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hq2 : ‖q₂‖ = (1 - t) * ‖(⟨W, y₂ - x₂⟩ : ℂ)‖ := by
      have : q₂ = ((1 - t : ℝ) : ℂ) * ⟨W, y₂ - x₂⟩ := by apply Complex.ext <;> simp [q₂]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht1]
    rw [hnorm, hnorm, hnorm, hnorm, ← hsum1, ← hsum2]
    have h1 := norm_add_le p₁ q₂
    have h2 := norm_add_le p₂ q₁
    linarith
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [min_eq_left ha, max_eq_right ha, min_eq_left hb, max_eq_right hb]
  · rcases eq_or_lt_of_le hb with rfl | hlt
    · rw [min_self, max_self, min_eq_left ha, max_eq_right ha]
    · rw [min_eq_left ha, max_eq_right ha, min_eq_right hlt.le, max_eq_left hlt.le]
      exact hcross a₁ a₂ b₁ b₂ ha hlt
  · rcases eq_or_lt_of_le hb with rfl | hlt
    · rw [min_self, max_self, min_eq_right ha, max_eq_left ha, add_comm]
    · rw [min_eq_right ha, max_eq_left ha, min_eq_left hlt.le, max_eq_right hlt.le]
      have := hcross a₂ a₁ b₂ b₁ ha hlt
      linarith
  · rw [min_eq_right ha, max_eq_left ha, min_eq_right hb, max_eq_left hb, add_comm]

/-- Global calculus-free quadratic upper bound on `√(W² + (dy + δ)²)`: whenever
`r = √(W² + dy²) > 0`, `√(W² + (dy + δ)²) ≤ r + (dy / r) * δ + δ² / (2 * r)` for all `δ : ℝ`. -/
private lemma sqrt_step_quad_upper {W dy : ℝ} (hr : 0 < Real.sqrt (W ^ 2 + dy ^ 2)) (δ : ℝ) :
    Real.sqrt (W ^ 2 + (dy + δ) ^ 2) ≤
      Real.sqrt (W ^ 2 + dy ^ 2) + (dy / Real.sqrt (W ^ 2 + dy ^ 2)) * δ +
        δ ^ 2 / (2 * Real.sqrt (W ^ 2 + dy ^ 2)) := by
  set r : ℝ := Real.sqrt (W ^ 2 + dy ^ 2)
  have hr2 : r ^ 2 = W ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
  have hdy_le : |dy| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg W])
  have hdy_abs : -r * |δ| ≤ dy * δ := by
    have h1 : |dy * δ| ≤ r * |δ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdy_le (abs_nonneg δ)
    linarith [neg_abs_le (dy * δ)]
  have hrhs_nonneg : 0 ≤ r + (dy / r) * δ + δ ^ 2 / (2 * r) := by
    have hrew :
        r + (dy / r) * δ + δ ^ 2 / (2 * r) = (2 * r ^ 2 + 2 * dy * δ + δ ^ 2) / (2 * r) := by
      field_simp [hr.ne']
    rw [hrew]
    apply div_nonneg _ (by positivity)
    have hsq_abs : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    nlinarith [sq_nonneg (r - |δ|), sq_nonneg r, hdy_abs, hsq_abs]
  rw [← Real.sqrt_sq hrhs_nonneg]
  apply Real.sqrt_le_sqrt
  have hid : (r + (dy / r) * δ + δ ^ 2 / (2 * r)) ^ 2 - (W ^ 2 + (dy + δ) ^ 2) =
      ((dy / r) * δ + δ ^ 2 / (2 * r)) ^ 2 := by
    have hsub : W ^ 2 + dy ^ 2 = r ^ 2 := hr2.symm
    field_simp [hr.ne']
    nlinarith [hsub]
  linarith [sq_nonneg ((dy / r) * δ + δ ^ 2 / (2 * r))]

/-- If `a * δ + C * δ² ≥ 0` for all sufficiently small `δ > 0`, then `0 ≤ a`. -/
private lemma nonneg_of_linear_quad {a C ε : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ ε → 0 ≤ a * δ + C * δ ^ 2) : 0 ≤ a := by
  by_contra hneg
  push Not at hneg
  have hna : 0 < -a := neg_pos.mpr hneg
  let δ : ℝ := min ε ((-a) / (2 * (C + 1)))
  have hδ_pos : 0 < δ := lt_min hε (by positivity)
  have hδ_le : δ ≤ ε := min_le_left _ _
  have hδ_le2 : δ ≤ (-a) / (2 * (C + 1)) := min_le_right _ _
  have hval := h δ hδ_pos hδ_le
  have hCδ : C * δ < -a / 2 := by
    have h1 : C * δ ≤ C * ((-a) / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hδ_le2 hC
    have h2 : C * ((-a) / (2 * (C + 1))) < (-a) / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1.trans_lt h2
  nlinarith

/-- Normalized vertical sine `dy / √(W² + dy²)` of a step `(W, dy)`. -/
private noncomputable def stepSin (W dy : ℝ) : ℝ :=
  dy / Real.sqrt (W ^ 2 + dy ^ 2)

private lemma stepSin_lt_one_of_pos {W dy : ℝ} (hW : 0 < W) : stepSin W dy < 1 := by
  dsimp only [stepSin]
  have hr : 0 < Real.sqrt (W ^ 2 + dy ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hr]
  have h1 : dy ≤ |dy| := le_abs_self dy
  have h2 : |dy| < Real.sqrt (W ^ 2 + dy ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg dy) (by nlinarith)
  exact h1.trans_lt h2

private lemma stepSin_strictMono_of_pos {W dy₁ dy₂ : ℝ} (hW : 0 < W) (hlt : dy₁ < dy₂) :
    stepSin W dy₁ < stepSin W dy₂ := by
  dsimp only [stepSin]
  have hr1 : 0 < Real.sqrt (W ^ 2 + dy₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr2 : 0 < Real.sqrt (W ^ 2 + dy₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hr1 hr2]
  have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  by_cases h1 : dy₁ ≤ 0
  · by_cases h2 : 0 ≤ dy₂
    · rcases eq_or_lt_of_le h1 with rfl | h1lt
      · have h2pos : 0 < dy₂ := by linarith
        nlinarith
      · nlinarith
    · push Not at h2
      have hsq : dy₂ ^ 2 * (W ^ 2 + dy₁ ^ 2) < dy₁ ^ 2 * (W ^ 2 + dy₂ ^ 2) := by
        have hdiff : dy₁ ^ 2 - dy₂ ^ 2 = (dy₁ - dy₂) * (dy₁ + dy₂) := by ring
        have hpos : 0 < (dy₁ - dy₂) * (dy₁ + dy₂) :=
          mul_pos_of_neg_of_neg (by linarith) (by linarith)
        nlinarith
      have hlhs : (-dy₂ * Real.sqrt (W ^ 2 + dy₁ ^ 2)) ^ 2 <
          (-dy₁ * Real.sqrt (W ^ 2 + dy₂ ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, neg_sq, neg_sq, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        exact hsq
      have hpos1 : 0 ≤ -dy₂ * Real.sqrt (W ^ 2 + dy₁ ^ 2) := by nlinarith
      have hpos2 : 0 ≤ -dy₁ * Real.sqrt (W ^ 2 + dy₂ ^ 2) := by nlinarith
      nlinarith
  · push Not at h1
    have h2 : 0 < dy₂ := h1.trans hlt
    have hsq : dy₁ ^ 2 * (W ^ 2 + dy₂ ^ 2) < dy₂ ^ 2 * (W ^ 2 + dy₁ ^ 2) := by
      have hdiff : dy₂ ^ 2 - dy₁ ^ 2 = (dy₂ - dy₁) * (dy₂ + dy₁) := by ring
      have hpos : 0 < (dy₂ - dy₁) * (dy₂ + dy₁) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hlhs : (dy₁ * Real.sqrt (W ^ 2 + dy₂ ^ 2)) ^ 2 <
        (dy₂ * Real.sqrt (W ^ 2 + dy₁ ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact hsq
    have hpos1 : 0 ≤ dy₁ * Real.sqrt (W ^ 2 + dy₂ ^ 2) := by positivity
    have hpos2 : 0 ≤ dy₂ * Real.sqrt (W ^ 2 + dy₁ ^ 2) := by positivity
    nlinarith

private lemma slope_le_of_stepSin_le {W₁ W₂ dy₁ dy₂ : ℝ} (hW1 : 0 < W₁) (hW2 : 0 < W₂)
    (hsin : stepSin W₁ dy₁ ≤ stepSin W₂ dy₂) : dy₁ / W₁ ≤ dy₂ / W₂ := by
  by_contra hgt
  push Not at hgt
  have heq : stepSin W₁ dy₁ = stepSin W₂ (dy₁ * (W₂ / W₁)) := by
    dsimp only [stepSin]
    have hratio : 0 < W₂ / W₁ := div_pos hW2 hW1
    have hscale : Real.sqrt (W₂ ^ 2 + (dy₁ * (W₂ / W₁)) ^ 2) =
        (W₂ / W₁) * Real.sqrt (W₁ ^ 2 + dy₁ ^ 2) := by
      conv_rhs => rw [← Real.sqrt_sq hratio.le, ← Real.sqrt_mul (sq_nonneg (W₂ / W₁))]
      congr 1
      field_simp [hW1.ne']
    rw [hscale]
    have hr1 : Real.sqrt (W₁ ^ 2 + dy₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hr1, hratio.ne']
  have hlt_dy : dy₂ < dy₁ * (W₂ / W₁) := by
    rw [div_lt_div_iff₀ hW2 hW1] at hgt
    rw [mul_div_assoc', lt_div_iff₀ hW1]; linarith
  have hlt_sin := stepSin_strictMono_of_pos hW2 hlt_dy
  linarith

private lemma stepSin_eq_one_of_zero {dy : ℝ} (hdy : 0 < dy) : stepSin 0 dy = 1 := by
  dsimp only [stepSin]
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hdy.le, div_self hdy.ne']

end ElementaryBounds

/-! ### 3. Block-Shift Optimality Helpers -/

section BlockShift

/-- Upward block shift on `[p + 1, q]` for a minimizer `z_star`: if `z_star i < hi i` on
`p ≤ i < q`, then `stepSin q ≤ stepSin p`. -/
private lemma sleeve_sin_block_up {m : ℕ} {w : Fin (m + 1) → ℝ} {y0 : ℝ}
    {lo hi : Fin m → ℝ} {y_star : ℝ} {z_star : Fin m → ℝ}
    (hz_box : ∀ i, z_star i ∈ Set.Icc (lo i) (hi i))
    (hmin : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      sleeveLen w y0 z_star y_star ≤ sleeveLen w y0 z' y_star)
    {p q : Fin (m + 1)} (hpq : p.1 < q.1)
    (hslack : ∀ i : Fin m, p.1 ≤ i.1 → i.1 < q.1 → z_star i < hi i)
    (hrp : 0 < Real.sqrt ((w p) ^ 2 +
      (sleeveY y0 z_star y_star p.succ - sleeveY y0 z_star y_star p.castSucc) ^ 2))
    (hrq : 0 < Real.sqrt ((w q) ^ 2 +
      (sleeveY y0 z_star y_star q.succ - sleeveY y0 z_star y_star q.castSucc) ^ 2)) :
    stepSin (w q) (sleeveY y0 z_star y_star q.succ - sleeveY y0 z_star y_star q.castSucc) ≤
      stepSin (w p) (sleeveY y0 z_star y_star p.succ - sleeveY y0 z_star y_star p.castSucc) := by
  classical
  let a := sleeveY y0 z_star y_star
  let stepA (j : Fin (m + 1)) := Real.sqrt ((w j) ^ 2 + (a j.succ - a j.castSucc) ^ 2)
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ p.1 ≤ i.1 ∧ i.1 < q.1
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ S, ε ≤ hi i - z_star i := by
    by_cases hne : S.Nonempty
    · let M := S.image fun i ↦ hi i - z_star i
      have hM_ne : M.Nonempty := hne.image _
      refine ⟨M.min' hM_ne, ?_, fun i hi ↦ Finset.min'_le M _ (Finset.mem_image_of_mem _ hi)⟩
      obtain ⟨i, hiS, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem M hM_ne)
      rw [← hi_eq]
      have h' := (Finset.mem_filter.mp hiS).2
      exact sub_pos.mpr (hslack i h'.1 h'.2)
    · exact ⟨1, zero_lt_one, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩
  obtain ⟨ε, hε_pos, hε_le⟩ := hε_ex
  have hquad : ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      0 ≤ (stepSin (w p) (a p.succ - a p.castSucc) -
           stepSin (w q) (a q.succ - a q.castSucc)) * δ +
          (1 / (2 * stepA p) + 1 / (2 * stepA q)) * δ ^ 2 := by
    intro δ hδ0 hδε
    let z' : Fin m → ℝ := fun i ↦ if i ∈ S then z_star i + δ else z_star i
    have hz'_box : ∀ i, z' i ∈ Set.Icc (lo i) (hi i) := fun i ↦ by
      dsimp only [z']; split_ifs with hiS
      · exact ⟨(hz_box i).1.trans (by linarith), by linarith [hε_le i hiS]⟩
      · exact hz_box i
    have ha'_eq : ∀ k : Fin (m + 2),
        sleeveY y0 z' y_star k = if p.1 + 1 ≤ k.1 ∧ k.1 ≤ q.1 then a k + δ else a k := by
      intro k; dsimp only [a, sleeveY, z']
      split_ifs <;>
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at * <;>
        (have := q.2; omega)
    have hdiff : ∀ j : Fin (m + 1),
        sleeveY y0 z' y_star j.succ - sleeveY y0 z' y_star j.castSucc =
          if j = p then (a p.succ - a p.castSucc) + δ
          else if j = q then (a q.succ - a q.castSucc) - δ
          else a j.succ - a j.castSucc := by
      intro j; rw [ha'_eq j.succ, ha'_eq j.castSucc]
      by_cases hjp : j = p
      · subst j; simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | ring
      · by_cases hjq : j = q
        · subst j; simp only [hjp, Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
          split_ifs <;> first | (exfalso; omega) | ring
        · have hjp' : j.1 ≠ p.1 := Fin.val_ne_of_ne hjp
          have hjq' : j.1 ≠ q.1 := Fin.val_ne_of_ne hjq
          simp only [hjp, hjq, Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
          split_ifs <;> first | (exfalso; omega) | rfl | ring
    have hopt := hmin z' hz'_box
    have hne_pq : q ≠ p := (Fin.ne_of_lt hpq).symm
    have hterm : ∀ j : Fin (m + 1),
        Real.sqrt ((w j) ^ 2 +
          (sleeveY y0 z' y_star j.succ - sleeveY y0 z' y_star j.castSucc) ^ 2) - stepA j =
        if j = p then
          Real.sqrt ((w p) ^ 2 + ((a p.succ - a p.castSucc) + δ) ^ 2) - stepA p
        else if j = q then
          Real.sqrt ((w q) ^ 2 + ((a q.succ - a q.castSucc) + (-δ)) ^ 2) - stepA q
        else 0 := by
      intro j; rw [hdiff j]
      by_cases hjp : j = p
      · subst j; simp only [↓reduceIte]
      · by_cases hjq : j = q
        · subst j; simp only [hjp, ↓reduceIte, sub_eq_add_neg]
        · simp only [hjp, hjq, ↓reduceIte]; exact sub_self _
    have hsum_pq : sleeveLen w y0 z' y_star - sleeveLen w y0 z_star y_star =
        (Real.sqrt ((w p) ^ 2 + ((a p.succ - a p.castSucc) + δ) ^ 2) - stepA p) +
        (Real.sqrt ((w q) ^ 2 + ((a q.succ - a q.castSucc) + (-δ)) ^ 2) - stepA q) := by
      rw [sleeveLen_eq_sum, sleeveLen_eq_sum, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_pq, Finset.mem_univ q⟩)]
      have h0 : ∑ j ∈ (Finset.univ.erase p).erase q,
          (Real.sqrt ((w j) ^ 2 +
            (sleeveY y0 z' y_star j.succ - sleeveY y0 z' y_star j.castSucc) ^ 2) -
            stepA j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
        rw [hterm j]; simp only [hjp, hjq, ↓reduceIte]
      rw [h0, add_zero, hterm p, hterm q]
      simp only [hne_pq, ↓reduceIte]
    have hp_bound := sqrt_step_quad_upper hrp δ
    have hq_bound := sqrt_step_quad_upper hrq (-δ)
    rw [mul_neg, neg_sq] at hq_bound
    dsimp only [stepSin, stepA, a] at hp_bound hq_bound hsum_pq ⊢
    have hcoef : (1 / (2 * stepA p) + 1 / (2 * stepA q)) * δ ^ 2 =
        δ ^ 2 / (2 * stepA p) + δ ^ 2 / (2 * stepA q) := by ring
    dsimp only [stepA, a] at hcoef
    linarith
  have hnonneg := nonneg_of_linear_quad hε_pos (by positivity) hquad
  linarith

/-- Right-boundary upward shift on `[p + 1, m + 1]` (including `y_star ↦ y_star + δ`): yields
`0 ≤ stepSin p`. -/
private lemma sleeve_sin_last_nonneg {m : ℕ} {w : Fin (m + 1) → ℝ} {y0 : ℝ}
    {lo hi : Fin m → ℝ} {yL yR y_star : ℝ} {z_star : Fin m → ℝ}
    (hz_box : ∀ i, z_star i ∈ Set.Icc (lo i) (hi i))
    (hy_mem : y_star ∈ Set.Icc yL yR) (hy_lt : y_star < yR)
    (hmin : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      ∀ y' ∈ Set.Icc yL yR, sleeveLen w y0 z_star y_star ≤ sleeveLen w y0 z' y')
    {p : Fin (m + 1)} (hslack : ∀ i : Fin m, p.1 ≤ i.1 → z_star i < hi i)
    (hrp : 0 < Real.sqrt ((w p) ^ 2 +
      (sleeveY y0 z_star y_star p.succ - sleeveY y0 z_star y_star p.castSucc) ^ 2)) :
    0 ≤ stepSin (w p) (sleeveY y0 z_star y_star p.succ - sleeveY y0 z_star y_star p.castSucc) := by
  classical
  let a := sleeveY y0 z_star y_star
  let stepA (j : Fin (m + 1)) := Real.sqrt ((w j) ^ 2 + (a j.succ - a j.castSucc) ^ 2)
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ p.1 ≤ i.1
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ yR - y_star ∧ ∀ i ∈ S, ε ≤ hi i - z_star i := by
    by_cases hne : S.Nonempty
    · let M := S.image fun i ↦ hi i - z_star i
      have hM_ne : M.Nonempty := hne.image _
      have hmin_pos : 0 < M.min' hM_ne := by
        obtain ⟨i, hiS, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem M hM_ne)
        rw [← hi_eq]
        exact sub_pos.mpr (hslack i (Finset.mem_filter.mp hiS).2)
      refine ⟨min (yR - y_star) (M.min' hM_ne), lt_min (sub_pos.mpr hy_lt) hmin_pos,
        min_le_left _ _, fun i hi ↦
          (min_le_right _ _).trans (Finset.min'_le M _ (Finset.mem_image_of_mem _ hi))⟩
    · exact ⟨yR - y_star, sub_pos.mpr hy_lt, le_rfl, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩
  obtain ⟨ε, hε_pos, hε_y, hε_S⟩ := hε_ex
  have hquad : ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      0 ≤ stepSin (w p) (a p.succ - a p.castSucc) * δ + (1 / (2 * stepA p)) * δ ^ 2 := by
    intro δ hδ0 hδε
    let z' : Fin m → ℝ := fun i ↦ if i ∈ S then z_star i + δ else z_star i
    have hz'_box : ∀ i, z' i ∈ Set.Icc (lo i) (hi i) := fun i ↦ by
      dsimp only [z']; split_ifs with hiS
      · exact ⟨(hz_box i).1.trans (by linarith), by linarith [hε_S i hiS]⟩
      · exact hz_box i
    have hy'_mem : y_star + δ ∈ Set.Icc yL yR := ⟨hy_mem.1.trans (by linarith), by linarith⟩
    have ha'_eq : ∀ k : Fin (m + 2),
        sleeveY y0 z' (y_star + δ) k = if p.1 + 1 ≤ k.1 then a k + δ else a k := by
      intro k; dsimp only [a, sleeveY, z']
      split_ifs <;>
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at * <;>
        (have := p.2; omega)
    have hdiff : ∀ j : Fin (m + 1),
        sleeveY y0 z' (y_star + δ) j.succ - sleeveY y0 z' (y_star + δ) j.castSucc =
          if j = p then (a p.succ - a p.castSucc) + δ
          else a j.succ - a j.castSucc := by
      intro j; rw [ha'_eq j.succ, ha'_eq j.castSucc]
      by_cases hjp : j = p
      · subst j; simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | ring
      · have hjp' : j.1 ≠ p.1 := Fin.val_ne_of_ne hjp
        simp only [hjp, Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
        split_ifs <;> first | (exfalso; omega) | rfl | ring
    have hopt := hmin z' hz'_box (y_star + δ) hy'_mem
    have hsum_p : sleeveLen w y0 z' (y_star + δ) - sleeveLen w y0 z_star y_star =
        Real.sqrt ((w p) ^ 2 + ((a p.succ - a p.castSucc) + δ) ^ 2) - stepA p := by
      rw [sleeveLen_eq_sum, sleeveLen_eq_sum, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have h0 : ∑ j ∈ Finset.univ.erase p,
          (Real.sqrt ((w j) ^ 2 +
            (sleeveY y0 z' (y_star + δ) j.succ -
              sleeveY y0 z' (y_star + δ) j.castSucc) ^ 2) - stepA j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
        rw [hdiff j]; simp only [hjp, ↓reduceIte]; exact sub_self _
      rw [h0, add_zero, hdiff p]; simp only [↓reduceIte]; rfl
    have hp_bound := sqrt_step_quad_upper hrp δ
    dsimp only [stepSin, stepA, a] at hp_bound hsum_p ⊢
    have hcoef : (1 / (2 * stepA p)) * δ ^ 2 = δ ^ 2 / (2 * stepA p) := by ring
    dsimp only [stepA, a] at hcoef
    linarith
  exact nonneg_of_linear_quad hε_pos (by positivity) hquad

/-- Downward block shift on `[p + 1, q]` for a minimizer `z`: derived by negating
`sleeve_sin_block_up`! -/
private lemma sleeve_sin_block_down {m : ℕ} {w : Fin (m + 1) → ℝ} {y0 : ℝ}
    {lo hi : Fin m → ℝ} {y : ℝ} {z : Fin m → ℝ}
    (hz_box : ∀ i, z i ∈ Set.Icc (lo i) (hi i))
    (hmin : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      sleeveLen w y0 z y ≤ sleeveLen w y0 z' y)
    {p q : Fin (m + 1)} (hpq : p.1 < q.1)
    (hslack : ∀ i : Fin m, p.1 ≤ i.1 → i.1 < q.1 → lo i < z i)
    (hrp : 0 < Real.sqrt ((w p) ^ 2 +
      (sleeveY y0 z y p.succ - sleeveY y0 z y p.castSucc) ^ 2))
    (hrq : 0 < Real.sqrt ((w q) ^ 2 +
      (sleeveY y0 z y q.succ - sleeveY y0 z y q.castSucc) ^ 2)) :
    stepSin (w p) (sleeveY y0 z y p.succ - sleeveY y0 z y p.castSucc) ≤
      stepSin (w q) (sleeveY y0 z y q.succ - sleeveY y0 z y q.castSucc) := by
  have hy_neg : ∀ (u : Fin m → ℝ) (k : Fin (m + 2)),
      sleeveY (-y0) (-u) (-y) k = -sleeveY y0 u y k := by
    intro u k; dsimp only [sleeveY]; split_ifs <;> simp
  have hlen_neg : ∀ u : Fin m → ℝ, sleeveLen w (-y0) (-u) (-y) = sleeveLen w y0 u y := fun u ↦ by
    rw [sleeveLen_eq_sum, sleeveLen_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hy_neg u j.succ, hy_neg u j.castSucc]; congr 1; ring
  have hres := sleeve_sin_block_up (w := w) (y0 := -y0)
    (lo := fun i ↦ -hi i) (hi := fun i ↦ -lo i) (y_star := -y) (z_star := -z)
    (fun i ↦ ⟨neg_le_neg (hz_box i).2, neg_le_neg (hz_box i).1⟩)
    (fun u hu ↦ by
      rw [hlen_neg z]
      have h1 : sleeveLen w y0 (-u) y = sleeveLen w (-y0) u (-y) := by
        have := hlen_neg (-u); simpa using this.symm
      rw [← h1]
      exact hmin (-u) fun i ↦ ⟨by change lo i ≤ -u i; linarith [(hu i).2],
        by change -u i ≤ hi i; linarith [(hu i).1]⟩)
    hpq
    (fun i h1 h2 ↦ by change -z i < -lo i; exact neg_lt_neg (hslack i h1 h2))
    (by rw [hy_neg z p.succ, hy_neg z p.castSucc]; convert hrp using 2; ring)
    (by rw [hy_neg z q.succ, hy_neg z q.castSucc]; convert hrq using 2; ring)
  rw [hy_neg z q.succ, hy_neg z q.castSucc, hy_neg z p.succ, hy_neg z p.castSucc] at hres
  have hsin_neg : ∀ W dy : ℝ, stepSin W (-dy) = -stepSin W dy := fun W dy ↦ by
    dsimp only [stepSin]; rw [neg_sq, neg_div]
  have hq_rew : -sleeveY y0 z y q.succ - -sleeveY y0 z y q.castSucc =
      -(sleeveY y0 z y q.succ - sleeveY y0 z y q.castSucc) := by ring
  have hp_rew : -sleeveY y0 z y p.succ - -sleeveY y0 z y p.castSucc =
      -(sleeveY y0 z y p.succ - sleeveY y0 z y p.castSucc) := by ring
  rw [hq_rew, hp_rew, hsin_neg, hsin_neg] at hres
  linarith

/-- Telescoping sum of differences over `k₁ ≤ j < k₂`. -/
private lemma fin_filter_telescope {m : ℕ} (f : Fin (m + 2) → ℝ) (k₁ k₂ : Fin (m + 2))
    (h12 : k₁.1 ≤ k₂.1) :
    (∑ j ∈ Finset.univ.filter fun j : Fin (m + 1) ↦ k₁.1 ≤ j.1 ∧ j.1 < k₂.1,
      (f j.succ - f j.castSucc)) = f k₂ - f k₁ := by
  classical
  suffices ∀ d : ℕ, ∀ k : Fin (m + 2), k.1 = k₁.1 + d →
      (∑ j ∈ Finset.univ.filter fun j : Fin (m + 1) ↦ k₁.1 ≤ j.1 ∧ j.1 < k.1,
        (f j.succ - f j.castSucc)) = f k - f k₁ from
    this (k₂.1 - k₁.1) k₂ (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkeq : k = k₁ := Fin.ext hk
    rw [hkeq]
    have hemp : (Finset.univ.filter fun j : Fin (m + 1) ↦ k₁.1 ≤ j.1 ∧ j.1 < k₁.1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp, Finset.sum_empty, sub_self]
  | succ d ih =>
    intro k hk
    have hk_prev_lt : k₁.1 + d < m + 2 := by have := k.2; omega
    have hj_lt : k₁.1 + d < m + 1 := by have := k.2; omega
    let kprev : Fin (m + 2) := ⟨k₁.1 + d, hk_prev_lt⟩
    let jlast : Fin (m + 1) := ⟨k₁.1 + d, hj_lt⟩
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ k₁.1 ≤ j.1 ∧ j.1 < k.1) =
        insert jlast (Finset.univ.filter fun j : Fin (m + 1) ↦ k₁.1 ≤ j.1 ∧ j.1 < kprev.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jlast, kprev]; omega
    have hnotmem : jlast ∉ Finset.univ.filter fun j : Fin (m + 1) ↦
        k₁.1 ≤ j.1 ∧ j.1 < kprev.1 := by
      simp [jlast, kprev]
    rw [hfilt, Finset.sum_insert hnotmem, ih kprev rfl]
    have h1 : jlast.succ = k := Fin.ext (by simp [jlast, hk]; omega)
    have h2 : jlast.castSucc = kprev := Fin.ext (by simp [jlast, kprev])
    rw [h1, h2]; ring

end BlockShift

/-! ### 4. Main Sleeve Funnel Right-Triangle Theorem -/

section SleeveMain

/-- Core ordered case (`y_star < y` and `∀ i, z_star i ≤ z i`) of `sleeve_funnel_bound`. -/
private lemma sleeve_funnel_bound_ordered {m : ℕ} {w : Fin (m + 1) → ℝ} (hw : ∀ j, 0 ≤ w j)
    {y0 : ℝ} {lo hi : Fin m → ℝ}
    {yL yR : ℝ} {y_star y : ℝ} (hy_star_lt : y_star < y) (hy_mem : y ∈ Set.Icc yL yR)
    (hy_star_mem : y_star ∈ Set.Icc yL yR)
    {z_star z : Fin m → ℝ}
    (hz_star_box : ∀ i, z_star i ∈ Set.Icc (lo i) (hi i))
    (hz_box : ∀ i, z i ∈ Set.Icc (lo i) (hi i))
    (hle : ∀ i, z_star i ≤ z i)
    (hmin_star : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      ∀ y' ∈ Set.Icc yL yR, sleeveLen w y0 z_star y_star ≤ sleeveLen w y0 z' y')
    (hmin_z : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      sleeveLen w y0 z y ≤ sleeveLen w y0 z' y) :
    3 * sleeveLen w y0 z_star y_star + (y - y_star) ≤ Real.sqrt 10 * sleeveLen w y0 z y := by
  classical
  let a : Fin (m + 2) → ℝ := sleeveY y0 z_star y_star
  let b : Fin (m + 2) → ℝ := sleeveY y0 z y
  have hab_le : ∀ k : Fin (m + 2), a k ≤ b k := by
    intro k; dsimp only [a, b, sleeveY]; split_ifs
    · exact le_rfl
    · exact hy_star_lt.le
    · exact hle ⟨k.1 - 1, by omega⟩
  let E : Finset (Fin (m + 2)) := Finset.univ.filter fun k ↦ a k = b k
  have hE_ne : E.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a, b]⟩⟩
  let i₀ : Fin (m + 2) := E.max' hE_ne
  have hi₀_eq : a i₀ = b i₀ := (Finset.mem_filter.mp (Finset.max'_mem E hE_ne)).2
  have hi₀_le_m : i₀.1 ≤ m := by
    by_contra hgt
    have hi₀_last : i₀ = Fin.last (m + 1) :=
      Fin.ext (by have := i₀.2; dsimp only [Fin.last]; omega)
    rw [hi₀_last] at hi₀_eq
    have hlt : a (Fin.last (m + 1)) < b (Fin.last (m + 1)) := by simpa [a, b] using hy_star_lt
    exact hlt.ne hi₀_eq
  have hstrict : ∀ k : Fin (m + 2), i₀.1 < k.1 → a k < b k := fun k hk ↦
    lt_of_le_of_ne (hab_le k) fun heq ↦ by
      have hle_max := Finset.le_max' E k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have : k.1 ≤ i₀.1 := hle_max
      omega
  have hslack_up : ∀ i : Fin m, i₀.1 ≤ i.1 → z_star i < hi i := fun i hi ↦ by
    have hlt := hstrict i.succ.castSucc (by simp; omega)
    rw [show a i.succ.castSucc = z_star i from sleeveY_succ_castSucc _ _ _ i,
      show b i.succ.castSucc = z i from sleeveY_succ_castSucc _ _ _ i] at hlt
    exact hlt.trans_le (hz_box i).2
  have hslack_dn : ∀ i : Fin m, i₀.1 ≤ i.1 → lo i < z i := fun i hi ↦ by
    have hlt := hstrict i.succ.castSucc (by simp; omega)
    rw [show a i.succ.castSucc = z_star i from sleeveY_succ_castSucc _ _ _ i,
      show b i.succ.castSucc = z i from sleeveY_succ_castSucc _ _ _ i] at hlt
    exact (hz_star_box i).1.trans_lt hlt
  let pref : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ j.1 < i₀.1
  let suff : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ i₀.1 ≤ j.1
  let stepA (j : Fin (m + 1)) : ℝ := Real.sqrt ((w j) ^ 2 + (a j.succ - a j.castSucc) ^ 2)
  let stepB (j : Fin (m + 1)) : ℝ := Real.sqrt ((w j) ^ 2 + (b j.succ - b j.castSucc) ^ 2)
  have hsplit_A : sleeveLen w y0 z_star y_star = (∑ j ∈ pref, stepA j) + ∑ j ∈ suff, stepA j := by
    rw [sleeveLen_eq_sum]
    simpa [pref, suff, not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (m + 1) ↦ j.1 < i₀.1) stepA).symm
  have hsplit_B : sleeveLen w y0 z y = (∑ j ∈ pref, stepB j) + ∑ j ∈ suff, stepB j := by
    rw [sleeveLen_eq_sum]
    simpa [pref, suff, not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (m + 1) ↦ j.1 < i₀.1) stepB).symm
  -- Prefix comparison by splicing `z` into `z_star` up to `i₀`.
  have hpref_le : (∑ j ∈ pref, stepA j) ≤ ∑ j ∈ pref, stepB j := by
    let z_sp : Fin m → ℝ := fun i ↦ if i.1 + 1 ≤ i₀.1 then z i else z_star i
    have hz_sp_box : ∀ i, z_sp i ∈ Set.Icc (lo i) (hi i) := fun i ↦ by
      dsimp only [z_sp]
      split_ifs
      · exact hz_box i
      · exact hz_star_box i
    have hsp_eq : ∀ k : Fin (m + 2),
        sleeveY y0 z_sp y_star k = if k.1 ≤ i₀.1 then b k else a k := by
      intro k; dsimp only [a, b, sleeveY, z_sp]
      split_ifs <;> first | rfl | omega
    have hsp_len : sleeveLen w y0 z_sp y_star = (∑ j ∈ pref, stepB j) + ∑ j ∈ suff, stepA j := by
      rw [sleeveLen_eq_sum]
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (m + 1) ↦ j.1 < i₀.1) (fun j ↦ Real.sqrt ((w j) ^ 2 +
          (sleeveY y0 z_sp y_star j.succ - sleeveY y0 z_sp y_star j.castSucc) ^ 2))).symm
      rw [hsp]; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j.1 < i₀.1 := (Finset.mem_filter.mp hj).2
        rw [hsp_eq j.succ, hsp_eq j.castSucc]
        simp [Fin.val_succ, Fin.val_castSucc, show j.1 + 1 ≤ i₀.1 by omega,
          show j.1 ≤ i₀.1 by omega, stepB]
      · refine Finset.sum_congr (by ext j; simp [suff]) fun j hj ↦ ?_
        have hjge : i₀.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        rw [hsp_eq j.succ, hsp_eq j.castSucc]
        have hsucc_not : ¬ (j.succ : Fin (m + 2)).1 ≤ i₀.1 := by simp; omega
        simp only [hsucc_not, ↓reduceIte]
        by_cases hjeq : j.1 = i₀.1
        · have hcast_eq : j.castSucc = i₀ := Fin.ext hjeq
          simp [hcast_eq, ← hi₀_eq, stepA]
        · have hcast_not : ¬ (j.castSucc : Fin (m + 2)).1 ≤ i₀.1 := by simp; omega
          simp only [hcast_not, ↓reduceIte, stepA]
    have hopt := hmin_star z_sp hz_sp_box y_star hy_star_mem
    rw [hsplit_A, hsp_len] at hopt; linarith
  -- Sine monotonicity on `a` (non-increasing & `≥ 0`) and `b` (non-decreasing) on `suff`!
  have hsinA_all_le : ∀ p q : Fin (m + 1), i₀.1 ≤ p.1 → p.1 ≤ q.1 →
      0 < stepA p → 0 < stepA q →
      stepSin (w q) (a q.succ - a q.castSucc) ≤ stepSin (w p) (a p.succ - a p.castSucc) := by
    intro p q hp0 hpq hrp hrq
    rcases eq_or_lt_of_le hpq with hpeq | hplt
    · have : p = q := Fin.ext hpeq; subst p; exact le_rfl
    · exact sleeve_sin_block_up hz_star_box (fun z' hz' ↦ hmin_star z' hz' y_star hy_star_mem)
        hplt (fun i h1 _ ↦ hslack_up i (by omega)) hrp hrq
  have hsinA_nonneg : ∀ p : Fin (m + 1), i₀.1 ≤ p.1 → 0 < stepA p →
      0 ≤ stepSin (w p) (a p.succ - a p.castSucc) := fun p hp0 hrp ↦
    sleeve_sin_last_nonneg hz_star_box hy_star_mem (hy_star_lt.trans_le hy_mem.2) hmin_star
      (fun i hi ↦ hslack_up i (by omega)) hrp
  have ha_step_nonneg : ∀ j : Fin (m + 1), i₀.1 ≤ j.1 → 0 ≤ a j.succ - a j.castSucc := by
    intro j hj
    rcases eq_or_lt_of_le (Real.sqrt_nonneg ((w j) ^ 2 + (a j.succ - a j.castSucc) ^ 2)) with
      h0 | hpos
    · have hsum0 : (w j) ^ 2 + (a j.succ - a j.castSucc) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp h0.symm
      nlinarith [sq_nonneg (w j), sq_nonneg (a j.succ - a j.castSucc)]
    · have hsin := hsinA_nonneg j hj hpos
      dsimp only [stepSin] at hsin
      exact (div_nonneg_iff.mp hsin).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hsinB_all_le : ∀ p q : Fin (m + 1), i₀.1 ≤ p.1 → p.1 ≤ q.1 →
      0 < stepB p → 0 < stepB q →
      stepSin (w p) (b p.succ - b p.castSucc) ≤ stepSin (w q) (b q.succ - b q.castSucc) := by
    intro p q hp0 hpq hrp hrq
    rcases eq_or_lt_of_le hpq with hpeq | hplt
    · have : p = q := Fin.ext hpeq; subst p; exact le_rfl
    · exact sleeve_sin_block_down hz_box hmin_z hplt (fun i h1 _ ↦ hslack_dn i (by omega)) hrp hrq
  have hsuff_eq_filter : suff =
      Finset.univ.filter fun j : Fin (m + 1) ↦ i₀.1 ≤ j.1 ∧ j.1 < (Fin.last (m + 1)).1 := by
    ext j; simp only [suff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.last]
    exact ⟨fun h ↦ ⟨h, j.2⟩, fun h ↦ h.1⟩
  set d : ℝ := y_star - a i₀
  set c : ℝ := y - b i₀
  have hsum_da : (∑ j ∈ suff, (a j.succ - a j.castSucc)) = d := by
    rw [hsuff_eq_filter, fin_filter_telescope a i₀ (Fin.last (m + 1)) (by simp [Fin.last]; omega)]
    simp [a, d]
  have hsum_db : (∑ j ∈ suff, (b j.succ - b j.castSucc)) = c := by
    rw [hsuff_eq_filter, fin_filter_telescope b i₀ (Fin.last (m + 1)) (by simp [Fin.last]; omega)]
    simp [b, c]
  have hd0 : 0 ≤ d := by
    rw [← hsum_da]
    exact Finset.sum_nonneg fun j hj ↦ ha_step_nonneg j (Finset.mem_filter.mp hj).2
  have hdc : d < c := by dsimp only [c, d]; linarith [hi₀_eq, hy_star_lt]
  have hc_pos : 0 < c := by linarith
  have h3_le_s10 : (3 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
  -- Suffix inequality:
  have hsuff_bound :
      3 * (∑ j ∈ suff, stepA j) + (y - y_star) ≤ Real.sqrt 10 * ∑ j ∈ suff, stepB j := by
    set Bw : ℝ := ∑ j ∈ suff, w j
    have hBw_nonneg : 0 ≤ Bw := Finset.sum_nonneg fun j _ ↦ hw j
    rcases eq_or_lt_of_le hBw_nonneg with hBw0 | hBw_pos
    · have hw0 : ∀ j ∈ suff, w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp hBw0.symm
      have hLA : (∑ j ∈ suff, stepA j) = d := by
        rw [← hsum_da]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [stepA]
        rw [hw0 j hj, zero_pow two_ne_zero, zero_add,
          Real.sqrt_sq (ha_step_nonneg j (Finset.mem_filter.mp hj).2)]
      have hLB : c ≤ ∑ j ∈ suff, stepB j := by
        rw [← hsum_db]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        dsimp only [stepB]
        rw [hw0 j hj, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
        exact le_abs_self _
      have hy_diff : y - y_star = c - d := by dsimp only [c, d]; linarith [hi₀_eq]
      rw [hLA, hy_diff]
      have h1 : 3 * d + (c - d) ≤ 3 * c := by linarith
      have h2 : 3 * c ≤ Real.sqrt 10 * c := mul_le_mul_of_nonneg_right h3_le_s10 hc_pos.le
      have h3 : Real.sqrt 10 * c ≤ Real.sqrt 10 * ∑ j ∈ suff, stepB j :=
        mul_le_mul_of_nonneg_left hLB (Real.sqrt_nonneg 10)
      linarith
    · let j₀ : Fin (m + 1) := ⟨i₀.1, by omega⟩
      have hw_j₀_pos : 0 < w j₀ := by
        by_contra hle0
        have hwj0 : w j₀ = 0 := le_antisymm (not_lt.mp hle0) (hw j₀)
        let PosW : Finset (Fin (m + 1)) := suff.filter fun j ↦ 0 < w j
        have hPosW_ne : PosW.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hBw_z : Bw = 0 := Finset.sum_eq_zero fun j hj ↦ by
            refine le_antisymm ?_ (hw j)
            by_contra hpos; push Not at hpos
            have : j ∈ PosW := Finset.mem_filter.mpr ⟨hj, hpos⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          linarith
        let k₁ := PosW.min' hPosW_ne
        have hk₁_mem : k₁ ∈ suff ∧ 0 < w k₁ := Finset.mem_filter.mp (Finset.min'_mem PosW hPosW_ne)
        have hi₀_lt_k₁ : i₀.1 < k₁.1 := by
          refine lt_of_le_of_ne (Finset.mem_filter.mp hk₁_mem.1).2 fun heq ↦ ?_
          have : k₁ = j₀ := Fin.ext heq.symm
          rw [this, hwj0] at hk₁_mem; exact lt_irrefl 0 hk₁_mem.2
        have hw_before : ∀ j : Fin (m + 1), i₀.1 ≤ j.1 → j.1 < k₁.1 → w j = 0 := by
          intro j hj1 hj2; refine le_antisymm ?_ (hw j)
          by_contra hpos; push Not at hpos
          have hle := Finset.min'_le PosW j
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, hpos⟩)
          have : k₁.1 ≤ j.1 := hle; omega
        have ha_mono_k1 : a i₀ ≤ a k₁.castSucc := by
          have htel := fin_filter_telescope a i₀ k₁.castSucc (by simp; omega)
          have hnn : 0 ≤ a k₁.castSucc - a i₀ := by
            rw [← htel]
            exact Finset.sum_nonneg fun j hj ↦ ha_step_nonneg j (Finset.mem_filter.mp hj).2.1
          linarith
        have hb_pos_diff : 0 < b k₁.castSucc - b i₀ := by
          have hlt := hstrict k₁.castSucc (by simp; omega)
          linarith [hi₀_eq, ha_mono_k1]
        have htel_b := fin_filter_telescope b i₀ k₁.castSucc (by simp; omega)
        have hex_pos_step : ∃ p' : Fin (m + 1),
            i₀.1 ≤ p'.1 ∧ p'.1 < k₁.1 ∧ 0 < b p'.succ - b p'.castSucc := by
          by_contra hnone; push Not at hnone
          have hsum_le0 : b k₁.castSucc - b i₀ ≤ 0 := by
            rw [← htel_b]
            refine Finset.sum_nonpos fun j hj ↦ ?_
            have hj' := (Finset.mem_filter.mp hj).2
            exact hnone j hj'.1 (by simpa using hj'.2)
          linarith
        obtain ⟨p', hp'1, hp'2, hp'pos⟩ := hex_pos_step
        have hwp'0 : w p' = 0 := hw_before p' hp'1 hp'2
        have hstep_p' : 0 < stepB p' := Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp'pos))
        have hstep_k1 : 0 < stepB k₁ := Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hk₁_mem.2) (sq_nonneg _))
        have hsin_le := hsinB_all_le p' k₁ hp'1 hp'2.le hstep_p' hstep_k1
        rw [hwp'0, stepSin_eq_one_of_zero hp'pos] at hsin_le
        have hsin_lt := stepSin_lt_one_of_pos (dy := b k₁.succ - b k₁.castSucc) hk₁_mem.2
        linarith
      have hstepA_j₀ : 0 < stepA j₀ := Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw_j₀_pos) (sq_nonneg _))
      have hstepB_j₀ : 0 < stepB j₀ := Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw_j₀_pos) (sq_nonneg _))
      have hdy_lt : a j₀.succ - a j₀.castSucc < b j₀.succ - b j₀.castSucc := by
        have hcast : j₀.castSucc = i₀ := Fin.ext rfl
        rw [hcast, hi₀_eq]
        have hlt := hstrict j₀.succ (by simp [j₀])
        linarith
      have hsin_AB : stepSin (w j₀) (a j₀.succ - a j₀.castSucc) <
          stepSin (w j₀) (b j₀.succ - b j₀.castSucc) :=
        stepSin_strictMono_of_pos hw_j₀_pos hdy_lt
      have hsin_B0_pos : 0 < stepSin (w j₀) (b j₀.succ - b j₀.castSucc) :=
        (hsinA_nonneg j₀ le_rfl hstepA_j₀).trans_lt hsin_AB
      let m₀ : ℝ := (b j₀.succ - b j₀.castSucc) / w j₀
      have hdyB_ge : ∀ j ∈ suff, m₀ * w j ≤ b j.succ - b j.castSucc := by
        intro j hj
        have hjge : i₀.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        rcases eq_or_lt_of_le (hw j) with hw0 | hwpos
        · rw [← hw0, mul_zero]
          by_contra hneg; push Not at hneg
          have hstepB_j : 0 < stepB j := Real.sqrt_pos.mpr
            (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hneg))
          have hsin_ge := hsinB_all_le j₀ j le_rfl hjge hstepB_j₀ hstepB_j
          have hsin_neg : stepSin (w j) (b j.succ - b j.castSucc) < 0 :=
            div_neg_of_neg_of_pos hneg hstepB_j
          linarith
        · have hstepB_j : 0 < stepB j := Real.sqrt_pos.mpr
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos hwpos) (sq_nonneg _))
          have hsin_ge := hsinB_all_le j₀ j le_rfl hjge hstepB_j₀ hstepB_j
          exact (le_div_iff₀ hwpos).mp (slope_le_of_stepSin_le hw_j₀_pos hwpos hsin_ge)
      have hm₀_Bw_le_c : m₀ * Bw ≤ c := by
        rw [← hsum_db, Finset.mul_sum]; exact Finset.sum_le_sum hdyB_ge
      have hslope_A : ∀ j ∈ suff, Bw * (a j.succ - a j.castSucc) ≤ c * w j := by
        intro j hj
        have hjge : i₀.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hdy_nonneg := ha_step_nonneg j hjge
        rcases eq_or_lt_of_le (hw j) with hw0 | hwpos
        · rw [← hw0, mul_zero]
          have hdy0 : a j.succ - a j.castSucc = 0 := by
            by_contra hne0
            have hdypos : 0 < a j.succ - a j.castSucc := lt_of_le_of_ne hdy_nonneg (Ne.symm hne0)
            have hstepA_j : 0 < stepA j := Real.sqrt_pos.mpr
              (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hdypos))
            have hsin_le := hsinA_all_le j₀ j le_rfl hjge hstepA_j₀ hstepA_j
            rw [← hw0, stepSin_eq_one_of_zero hdypos] at hsin_le
            have hlt1 := stepSin_lt_one_of_pos (dy := a j₀.succ - a j₀.castSucc) hw_j₀_pos
            linarith
          rw [hdy0, mul_zero]
        · have hstepA_j : 0 < stepA j := Real.sqrt_pos.mpr
            (add_pos_of_pos_of_nonneg (sq_pos_of_pos hwpos) (sq_nonneg _))
          have hsin_le := (hsinA_all_le j₀ j le_rfl hjge hstepA_j₀ hstepA_j).trans hsin_AB.le
          have hdy_le : a j.succ - a j.castSucc ≤ m₀ * w j :=
            (div_le_iff₀ hwpos).mp (slope_le_of_stepSin_le hwpos hw_j₀_pos hsin_le)
          have h1 : Bw * (a j.succ - a j.castSucc) ≤ (m₀ * Bw) * w j := by
            calc Bw * (a j.succ - a j.castSucc) ≤ Bw * (m₀ * w j) :=
                  mul_le_mul_of_nonneg_left hdy_le hBw_nonneg
              _ = (m₀ * Bw) * w j := by ring
          exact h1.trans (mul_le_mul_of_nonneg_right hm₀_Bw_le_c (hw j))
      have hLA_bound :
          (∑ j ∈ suff, stepA j) ≤
            (d / c) * Real.sqrt (Bw ^ 2 + c ^ 2) + (Bw - (Bw / c) * d) := by
        have hstep_le : ∀ j ∈ suff,
            stepA j ≤
              ((a j.succ - a j.castSucc) / c) * Real.sqrt (Bw ^ 2 + c ^ 2) +
                (w j - (Bw / c) * (a j.succ - a j.castSucc)) := fun j hj ↦ by
          have h1 := norm_step_le_trapezoid_bound (b := Bw) (c := c)
            (dx := a j.succ - a j.castSucc) (dy := w j)
            hBw_nonneg hc_pos (ha_step_nonneg j (Finset.mem_filter.mp hj).2) (hslope_A j hj)
          dsimp only [stepA]; rwa [add_comm ((w j) ^ 2)]
        calc ∑ j ∈ suff, stepA j
            ≤ ∑ j ∈ suff, (((a j.succ - a j.castSucc) / c) * Real.sqrt (Bw ^ 2 + c ^ 2) +
                (w j - (Bw / c) * (a j.succ - a j.castSucc))) := Finset.sum_le_sum hstep_le
          _ = ((∑ j ∈ suff, (a j.succ - a j.castSucc)) / c) * Real.sqrt (Bw ^ 2 + c ^ 2) +
                ((∑ j ∈ suff, w j) - (Bw / c) * (∑ j ∈ suff, (a j.succ - a j.castSucc))) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                ← Finset.sum_div, ← Finset.mul_sum]
          _ = (d / c) * Real.sqrt (Bw ^ 2 + c ^ 2) + (Bw - (Bw / c) * d) := by rw [hsum_da]
      have hLB_ge : Real.sqrt (Bw ^ 2 + c ^ 2) ≤ ∑ j ∈ suff, stepB j := by
        have hsum_vec : (∑ j ∈ suff, (⟨w j, b j.succ - b j.castSucc⟩ : ℂ)) = ⟨Bw, c⟩ := by
          apply Complex.ext
          · simp only [Complex.re_sum, Bw]
          · simp only [Complex.im_sum, hsum_db]
        have hnorm_sum :=
          norm_sum_le suff (fun j : Fin (m + 1) ↦ (⟨w j, b j.succ - b j.castSucc⟩ : ℂ))
        rw [hsum_vec] at hnorm_sum
        have hnorm_eq : ∀ u v : ℝ, ‖(⟨u, v⟩ : ℂ)‖ = Real.sqrt (u ^ 2 + v ^ 2) := fun u v ↦ by
          rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring
        rw [hnorm_eq] at hnorm_sum
        exact hnorm_sum.trans_eq (Finset.sum_congr rfl fun j _ ↦ hnorm_eq _ _)
      have htrap := trapezoid_perimeter_bound hc_pos hd0 hdc.le (b := Bw)
      have hy_diff : y - y_star = c - d := by dsimp only [c, d]; linarith [hi₀_eq]
      rw [hy_diff]
      have hstep1 : 3 * (∑ j ∈ suff, stepA j) + (c - d) ≤
          3 * ((d / c) * Real.sqrt (Bw ^ 2 + c ^ 2) + (Bw - (Bw / c) * d)) + (c - d) := by
        linarith
      have hstep2 : Real.sqrt 10 * Real.sqrt (Bw ^ 2 + c ^ 2) ≤
          Real.sqrt 10 * ∑ j ∈ suff, stepB j :=
        mul_le_mul_of_nonneg_left hLB_ge (Real.sqrt_nonneg 10)
      exact (hstep1.trans htrap).trans hstep2
  have hpref_nonneg : 0 ≤ ∑ j ∈ pref, stepB j := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hpref_scaled : 3 * (∑ j ∈ pref, stepA j) ≤ Real.sqrt 10 * ∑ j ∈ pref, stepB j :=
    (mul_le_mul_of_nonneg_left hpref_le (by norm_num)).trans
      (mul_le_mul_of_nonneg_right h3_le_s10 hpref_nonneg)
  rw [hsplit_A, hsplit_B]
  linarith

/-- **Finite-Dimensional Sleeve Funnel Right-Triangle Inequality**: for any nonnegative slab widths
`w : Fin (m + 1) → ℝ`, vertical portal intervals `[lo i, hi i]`, and target chord `[yL, yR]`, if
`(z_star, y_star)` minimizes `sleeveLen` jointly over `∏ [lo i, hi i] × [yL, yR]` and `z`
minimizes `sleeveLen w y0 · y` over `∏ [lo i, hi i]`, then
`3 * sleeveLen w y0 z_star y_star + |y_star - y| ≤ √10 * sleeveLen w y0 z y`. -/
theorem sleeve_funnel_bound {m : ℕ} {w : Fin (m + 1) → ℝ} (hw : ∀ j, 0 ≤ w j)
    {y0 : ℝ} {lo hi : Fin m → ℝ}
    {yL yR : ℝ}
    {y_star y : ℝ} (hy_star_mem : y_star ∈ Set.Icc yL yR) (hy_mem : y ∈ Set.Icc yL yR)
    {z_star z : Fin m → ℝ}
    (hz_star_box : ∀ i, z_star i ∈ Set.Icc (lo i) (hi i))
    (hz_box : ∀ i, z i ∈ Set.Icc (lo i) (hi i))
    (hmin_star : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      ∀ y' ∈ Set.Icc yL yR, sleeveLen w y0 z_star y_star ≤ sleeveLen w y0 z' y')
    (hmin_z : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      sleeveLen w y0 z y ≤ sleeveLen w y0 z' y) :
    3 * sleeveLen w y0 z_star y_star + |y_star - y| ≤ Real.sqrt 10 * sleeveLen w y0 z y := by
  have hlt_case : ∀ {y0' : ℝ} {lo' hi' : Fin m → ℝ} {yL' yR' y_s' y' : ℝ}
      {z_s' z' : Fin m → ℝ},
      y_s' < y' → y_s' ∈ Set.Icc yL' yR' → y' ∈ Set.Icc yL' yR' →
      (∀ i, z_s' i ∈ Set.Icc (lo' i) (hi' i)) → (∀ i, z' i ∈ Set.Icc (lo' i) (hi' i)) →
      (∀ u : Fin m → ℝ, (∀ i, u i ∈ Set.Icc (lo' i) (hi' i)) →
        ∀ v ∈ Set.Icc yL' yR', sleeveLen w y0' z_s' y_s' ≤ sleeveLen w y0' u v) →
      (∀ u : Fin m → ℝ, (∀ i, u i ∈ Set.Icc (lo' i) (hi' i)) →
        sleeveLen w y0' z' y' ≤ sleeveLen w y0' u y') →
      3 * sleeveLen w y0' z_s' y_s' + (y' - y_s') ≤ Real.sqrt 10 * sleeveLen w y0' z' y' := by
    intro y0' lo' hi' yL' yR' y_s' y' z_s' z' hlt hys hy hz_s hz hms hmz
    let u_min : Fin m → ℝ := fun i ↦ min (z_s' i) (z' i)
    let u_max : Fin m → ℝ := fun i ↦ max (z_s' i) (z' i)
    have humin_box : ∀ i, u_min i ∈ Set.Icc (lo' i) (hi' i) := fun i ↦
      ⟨le_min (hz_s i).1 (hz i).1, (min_le_left _ _).trans (hz_s i).2⟩
    have humax_box : ∀ i, u_max i ∈ Set.Icc (lo' i) (hi' i) := fun i ↦
      ⟨(hz_s i).1.trans (le_max_left _ _), max_le (hz_s i).2 (hz i).2⟩
    have hmin_y : ∀ k : Fin (m + 2),
        sleeveY y0' u_min y_s' k = min (sleeveY y0' z_s' y_s' k) (sleeveY y0' z' y' k) := by
      intro k; dsimp only [sleeveY, u_min]; split_ifs
      · exact (min_self _).symm
      · exact (min_eq_left hlt.le).symm
      · rfl
    have hmax_y : ∀ k : Fin (m + 2),
        sleeveY y0' u_max y' k = max (sleeveY y0' z_s' y_s' k) (sleeveY y0' z' y' k) := by
      intro k; dsimp only [sleeveY, u_max]; split_ifs
      · exact (max_self _).symm
      · exact (max_eq_right hlt.le).symm
      · rfl
    have hsubmod : sleeveLen w y0' u_min y_s' + sleeveLen w y0' u_max y' ≤
        sleeveLen w y0' z_s' y_s' + sleeveLen w y0' z' y' := by
      rw [sleeveLen_eq_sum, sleeveLen_eq_sum, sleeveLen_eq_sum, sleeveLen_eq_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hmin_y j.succ, hmin_y j.castSucc, hmax_y j.succ, hmax_y j.castSucc]
      exact sqrt_step_submodular (w j) _ _ _ _
    have hle1 := hms u_min humin_box y_s' hys
    have hle2 := hmz u_max humax_box
    have heq1 : sleeveLen w y0' u_min y_s' = sleeveLen w y0' z_s' y_s' := by linarith
    have heq2 : sleeveLen w y0' u_max y' = sleeveLen w y0' z' y' := by linarith
    have hres := sleeve_funnel_bound_ordered hw hlt hy hys humin_box humax_box
      (fun i ↦ min_le_max)
      (fun u hu v hv ↦ heq1.le.trans (hms u hu v hv))
      (fun u hu ↦ heq2.le.trans (hmz u hu))
    rwa [heq1, heq2] at hres
  rcases lt_trichotomy y_star y with hlt | rfl | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact hlt_case hlt hy_star_mem hy_mem hz_star_box hz_box hmin_star hmin_z
  · rw [sub_self, abs_zero, add_zero]
    have hle := hmin_star z hz_box y_star hy_star_mem
    have h3 : (3 : ℝ) ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
    have hnn := sleeveLen_nonneg w y0 z y_star
    nlinarith
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    have hneg_len : ∀ (z' : Fin m → ℝ) (y' : ℝ),
        sleeveLen w (-y0) (-z') (-y') = sleeveLen w y0 z' y' := fun z' y' ↦ by
      rw [sleeveLen_eq_sum, sleeveLen_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hy_neg : ∀ k : Fin (m + 2), sleeveY (-y0) (-z') (-y') k = -sleeveY y0 z' y' k := by
        intro k; dsimp only [sleeveY]; split_ifs <;> simp
      rw [hy_neg j.succ, hy_neg j.castSucc]
      congr 1; ring
    have hres := hlt_case (y0' := -y0) (lo' := fun i ↦ -hi i) (hi' := fun i ↦ -lo i)
      (yL' := -yR) (yR' := -yL) (y_s' := -y_star) (y' := -y) (z_s' := -z_star) (z' := -z)
      (neg_lt_neg hgt)
      ⟨neg_le_neg hy_star_mem.2, neg_le_neg hy_star_mem.1⟩
      ⟨neg_le_neg hy_mem.2, neg_le_neg hy_mem.1⟩
      (fun i ↦ ⟨neg_le_neg (hz_star_box i).2, neg_le_neg (hz_star_box i).1⟩)
      (fun i ↦ ⟨neg_le_neg (hz_box i).2, neg_le_neg (hz_box i).1⟩)
      (fun u hu v hv ↦ by
        rw [hneg_len z_star y_star]
        have h1 : sleeveLen w y0 (-u) (-v) = sleeveLen w (-y0) u v := by
          have := hneg_len (-u) (-v); simpa using this.symm
        rw [← h1]
        exact hmin_star (-u)
          (fun i ↦ ⟨by change lo i ≤ -u i; linarith [(hu i).2],
                    by change -u i ≤ hi i; linarith [(hu i).1]⟩)
          (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
      (fun u hu ↦ by
        rw [hneg_len z y]
        have h1 : sleeveLen w y0 (-u) y = sleeveLen w (-y0) u (-y) := by
          have := hneg_len (-u) y; simpa using this.symm
        rw [← h1]
        exact hmin_z (-u)
          (fun i ↦ ⟨by change lo i ≤ -u i; linarith [(hu i).2],
                    by change -u i ≤ hi i; linarith [(hu i).1]⟩))
    rw [hneg_len z_star y_star, hneg_len z y] at hres
    linarith

/-- **Sleeve Projection 1-Lipschitz Bound**: if `(z_star, y_star)` minimizes `sleeveLen` jointly
over `∏ [lo i, hi i] × [yL, yR]`, then for every box-feasible path `(z, y)` with `y ∈ [yL, yR]`,
`|y_star - y| ≤ sleeveLen w y0 z y`. -/
theorem sleeve_proj_dist_le {m : ℕ} {w : Fin (m + 1) → ℝ}
    {y0 : ℝ} {lo hi : Fin m → ℝ} {yL yR : ℝ}
    {y_star y : ℝ} (hy_star_mem : y_star ∈ Set.Icc yL yR) (hy_mem : y ∈ Set.Icc yL yR)
    {z_star z : Fin m → ℝ}
    (hz_star_box : ∀ i, z_star i ∈ Set.Icc (lo i) (hi i))
    (hz_box : ∀ i, z i ∈ Set.Icc (lo i) (hi i))
    (hmin_star : ∀ z' : Fin m → ℝ, (∀ i, z' i ∈ Set.Icc (lo i) (hi i)) →
      ∀ y' ∈ Set.Icc yL yR, sleeveLen w y0 z_star y_star ≤ sleeveLen w y0 z' y') :
    |y_star - y| ≤ sleeveLen w y0 z y := by
  have hlt_case : ∀ {y0' : ℝ} {lo' hi' : Fin m → ℝ} {yL' yR' y_s' y' : ℝ}
      {z_s' z' : Fin m → ℝ},
      y_s' < y' → y_s' ∈ Set.Icc yL' yR' → y' ∈ Set.Icc yL' yR' →
      (∀ i, z_s' i ∈ Set.Icc (lo' i) (hi' i)) → (∀ i, z' i ∈ Set.Icc (lo' i) (hi' i)) →
      (∀ u : Fin m → ℝ, (∀ i, u i ∈ Set.Icc (lo' i) (hi' i)) →
        ∀ v ∈ Set.Icc yL' yR', sleeveLen w y0' z_s' y_s' ≤ sleeveLen w y0' u v) →
      y' - y_s' ≤ sleeveLen w y0' z' y' := by
    intro y0' lo' hi' yL' yR' y_s' y' z_s' z' hlt hys hy hz_s hz hms
    let a : Fin (m + 2) → ℝ := sleeveY y0' z_s' y_s'
    let b : Fin (m + 2) → ℝ := sleeveY y0' z' y'
    have hex_le : ∃ k : Fin (m + 2), b k ≤ y_s' := by
      by_contra hnone
      push Not at hnone
      let M : ℝ := Finset.univ.inf' Finset.univ_nonempty b
      have hM_gt : y_s' < M := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hnone k
      have hM_le : ∀ k : Fin (m + 2), M ≤ b k := fun k ↦ Finset.inf'_le b (Finset.mem_univ k)
      have hM_y0 : M ≤ y0' := by simpa [b] using hM_le 0
      have hM_y : M ≤ y' := by simpa [b] using hM_le (Fin.last (m + 1))
      have hM_z : ∀ i : Fin m, M ≤ z' i := fun i ↦ by
        have h := hM_le i.succ.castSucc
        dsimp only [b] at h
        rwa [sleeveY_succ_castSucc] at h
      let u : Fin m → ℝ := fun i ↦ max (z_s' i) M
      have hu_box : ∀ i, u i ∈ Set.Icc (lo' i) (hi' i) := fun i ↦
        ⟨(hz_s i).1.trans (le_max_left _ _), max_le (hz_s i).2 ((hM_z i).trans (hz i).2)⟩
      have hM_mem : M ∈ Set.Icc yL' yR' := ⟨hys.1.trans hM_gt.le, hM_y.trans hy.2⟩
      have hu_eq : ∀ k : Fin (m + 2), sleeveY y0' u M k = max (a k) M := by
        intro k; dsimp only [sleeveY, a, u]; split_ifs
        · exact (max_eq_left hM_y0).symm
        · exact (max_eq_right hM_gt.le).symm
        · rfl
      have hstep_le : ∀ j : Fin (m + 1),
          Real.sqrt ((w j) ^ 2 + (sleeveY y0' u M j.succ - sleeveY y0' u M j.castSucc) ^ 2) ≤
          Real.sqrt ((w j) ^ 2 + (a j.succ - a j.castSucc) ^ 2) := fun j ↦ by
        rw [hu_eq j.succ, hu_eq j.castSucc]
        refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
        have habs : |max (a j.succ) M - max (a j.castSucc) M| ≤ |a j.succ - a j.castSucc| :=
          abs_max_sub_max_le_abs (a j.succ) (a j.castSucc) M
        nlinarith [sq_abs (max (a j.succ) M - max (a j.castSucc) M),
          sq_abs (a j.succ - a j.castSucc), abs_nonneg (max (a j.succ) M - max (a j.castSucc) M),
          abs_nonneg (a j.succ - a j.castSucc)]
      let Sge : Finset (Fin (m + 2)) := Finset.univ.filter fun k ↦ M ≤ a k
      have h0_mem : (0 : Fin (m + 2)) ∈ Sge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [a] using hM_y0⟩
      let k₀ : Fin (m + 2) := Sge.max' ⟨0, h0_mem⟩
      have hk₀_mem : M ≤ a k₀ := (Finset.mem_filter.mp (Sge.max'_mem ⟨0, h0_mem⟩)).2
      have hk₀_lt : k₀.1 < m + 1 := by
        have hle := Nat.le_of_lt_succ k₀.2
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hkl : k₀ = Fin.last (m + 1) := Fin.ext heq
        have hlast : a (Fin.last (m + 1)) = y_s' := by simp [a]
        linarith [hkl ▸ hk₀_mem]
      let j₀ : Fin (m + 1) := ⟨k₀.1, hk₀_lt⟩
      have hj₀_cast : j₀.castSucc = k₀ := Fin.ext rfl
      have hj₀_succ_lt : a j₀.succ < M := by
        by_contra hge; push Not at hge
        have hmem : j₀.succ ∈ Sge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hle := Sge.le_max' j₀.succ hmem
        have : j₀.succ.1 ≤ k₀.1 := hle
        simp only [j₀, Fin.val_succ] at this; omega
      have hstep_lt :
          Real.sqrt ((w j₀) ^ 2 + (sleeveY y0' u M j₀.succ - sleeveY y0' u M j₀.castSucc) ^ 2) <
          Real.sqrt ((w j₀) ^ 2 + (a j₀.succ - a j₀.castSucc) ^ 2) := by
        rw [hu_eq j₀.succ, hu_eq j₀.castSucc, max_eq_right hj₀_succ_lt.le,
          max_eq_left (hj₀_cast ▸ hk₀_mem)]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        have ha_ge : M ≤ a j₀.castSucc := hj₀_cast ▸ hk₀_mem
        nlinarith
      have hlen_lt : sleeveLen w y0' u M < sleeveLen w y0' z_s' y_s' := by
        rw [sleeveLen_eq_sum, sleeveLen_eq_sum]
        exact Finset.sum_lt_sum (fun j _ ↦ hstep_le j) ⟨j₀, Finset.mem_univ _, hstep_lt⟩
      linarith [hms u hu_box M hM_mem]
    obtain ⟨k, hk⟩ := hex_le
    let suff : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun j : Fin (m + 1) ↦ k.1 ≤ j.1 ∧ j.1 < (Fin.last (m + 1)).1
    have htel := fin_filter_telescope b k (Fin.last (m + 1)) (Nat.le_of_lt_succ k.2)
    have hbl : b (Fin.last (m + 1)) = y' := by simp [b]
    rw [hbl] at htel
    have hsum_le : ∑ j ∈ suff, (b j.succ - b j.castSucc) ≤
        ∑ j ∈ suff, Real.sqrt ((w j) ^ 2 + (b j.succ - b j.castSucc) ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : b j.succ - b j.castSucc ≤ |b j.succ - b j.castSucc| := le_abs_self _
      have h2 : |b j.succ - b j.castSucc| = Real.sqrt ((b j.succ - b j.castSucc) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      have h3 : Real.sqrt ((b j.succ - b j.castSucc) ^ 2) ≤
          Real.sqrt ((w j) ^ 2 + (b j.succ - b j.castSucc) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w j)])
      linarith
    have huniv_le : ∑ j ∈ suff, Real.sqrt ((w j) ^ 2 + (b j.succ - b j.castSucc) ^ 2) ≤
        sleeveLen w y0' z' y' := by
      rw [sleeveLen_eq_sum]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _
    linarith
  rcases lt_trichotomy y_star y with hlt | rfl | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact hlt_case hlt hy_star_mem hy_mem hz_star_box hz_box hmin_star
  · rw [sub_self, abs_zero]
    exact sleeveLen_nonneg w y0 z y_star
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    have hneg_len : ∀ (z' : Fin m → ℝ) (y' : ℝ),
        sleeveLen w (-y0) (-z') (-y') = sleeveLen w y0 z' y' := fun z' y' ↦ by
      rw [sleeveLen_eq_sum, sleeveLen_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hy_neg : ∀ k : Fin (m + 2), sleeveY (-y0) (-z') (-y') k = -sleeveY y0 z' y' k := by
        intro k; dsimp only [sleeveY]; split_ifs <;> simp
      rw [hy_neg j.succ, hy_neg j.castSucc]
      congr 1; ring
    have hres := hlt_case (y0' := -y0) (lo' := fun i ↦ -hi i) (hi' := fun i ↦ -lo i)
      (yL' := -yR) (yR' := -yL) (y_s' := -y_star) (y' := -y) (z_s' := -z_star) (z' := -z)
      (neg_lt_neg hgt)
      ⟨neg_le_neg hy_star_mem.2, neg_le_neg hy_star_mem.1⟩
      ⟨neg_le_neg hy_mem.2, neg_le_neg hy_mem.1⟩
      (fun i ↦ ⟨neg_le_neg (hz_star_box i).2, neg_le_neg (hz_star_box i).1⟩)
      (fun i ↦ ⟨neg_le_neg (hz_box i).2, neg_le_neg (hz_box i).1⟩)
      (fun u hu v hv ↦ by
        rw [hneg_len z_star y_star]
        have h1 : sleeveLen w y0 (-u) (-v) = sleeveLen w (-y0) u v := by
          have := hneg_len (-u) (-v); simpa using this.symm
        rw [← h1]
        exact hmin_star (-u)
          (fun i ↦ ⟨by change lo i ≤ -u i; linarith [(hu i).2],
                    by change -u i ≤ hi i; linarith [(hu i).1]⟩)
          (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    rw [hneg_len z y] at hres
    linarith

end SleeveMain

end Papers.arxiv_2103_05931

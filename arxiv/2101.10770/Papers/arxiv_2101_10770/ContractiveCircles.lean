module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabil Mlaiki, Nihal Özgür, and Nihal Taş,
   "New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on
   metric spaces", arXiv:2101.10770 (v1), https://arxiv.org/abs/2101.10770. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_10770.Defs
public import PaperLib.Topology.FixedPoint.FixedCircle

/-!
# Contractive Fixed-Circle Theorems and Examples (`arXiv:2101.10770`, Section 2)

Formalization of the first half of Section 2 (lines 270–650) of Mlaiki, Özgür,
and Taş (`arXiv:2101.10770v1`), covering the auxiliary radius bound `le_thetaRadius`, the two
contractive fixed-circle theorems (Theorem 2.1 and Theorem 2.6) using `thetaRadius` from
`Papers.arxiv_2101_10770.Defs`, their algebraic remark consequences (Remarks 2.2 and 2.7), and
Examples 2.3–2.5 and 2.8–2.9 on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2101_10770.le_thetaRadius`,
  `Papers.arxiv_2101_10770.isFixedCircle_of_thetaRadius_le`,
  `Papers.arxiv_2101_10770.neg_mul_dist_le_sub_of_thetaRadius_le`,
  `Papers.arxiv_2101_10770.dist_le_sub_div_neg_of_thetaRadius_le`,
  `Papers.arxiv_2101_10770.dist_le_sub_of_thetaRadius_neg_one_le`: Theorem 2.1 and its Remark 2.2
  inequalities.
- `Papers.arxiv_2101_10770.exampleF1`,
  `Papers.arxiv_2101_10770.exampleF1_satisfies_thm21`,
  `Papers.arxiv_2101_10770.isFixedCircle_exampleF1`: Example 2.3 on $\mathbb{R}$ fixing
  $C_{0, 1} = \{-1, 1\}$.
- `Papers.arxiv_2101_10770.exampleF2`,
  `Papers.arxiv_2101_10770.not_cond1_exampleF2`,
  `Papers.arxiv_2101_10770.exampleF2_satisfies_cond1_cond2_cond3_zero`,
  `Papers.arxiv_2101_10770.not_cond4_exampleF2`,
  `Papers.arxiv_2101_10770.not_thm21_hyps_exampleF2`,
  `Papers.arxiv_2101_10770.not_isFixedCircle_exampleF2`: Example 2.4 on $\mathbb{R}$ showing
  necessity of the strict pairwise separation condition on $C_{0, 2} = \{-2, 2\}$.
- `Papers.arxiv_2101_10770.exampleF3`,
  `Papers.arxiv_2101_10770.exampleF3_satisfies_thm21_zero_one`,
  `Papers.arxiv_2101_10770.exampleF3_satisfies_thm21_zero_two`,
  `Papers.arxiv_2101_10770.isFixedCircle_exampleF3`: Example 2.5 on $\mathbb{R}$ with two
  concentric fixed circles $C_{0, 1}$ and $C_{0, 2}$.
- `Papers.arxiv_2101_10770.isFixedCircle_of_two_mul_sub_le_thetaRadius`,
  `Papers.arxiv_2101_10770.dist_le_add_sub_two_mul_of_two_mul_sub_le_thetaRadius`: Theorem 2.6
  and its $L = -1$ specialization (Remark 2.7).
- `Papers.arxiv_2101_10770.exampleF4`,
  `Papers.arxiv_2101_10770.exampleF4_satisfies_thm22`,
  `Papers.arxiv_2101_10770.isFixedCircle_exampleF4`,
  `Papers.arxiv_2101_10770.exampleF4_not_thm21_cond1`: Example 2.8 on $\mathbb{R}$ satisfying
  Theorem 2.6 while violating condition (1) of Theorem 2.1.
- `Papers.arxiv_2101_10770.exampleF5`,
  `Papers.arxiv_2101_10770.exampleF5_satisfies_thm22_zero_one`,
  `Papers.arxiv_2101_10770.exampleF5_satisfies_thm22_one_two`,
  `Papers.arxiv_2101_10770.isFixedCircle_exampleF5`,
  `Papers.arxiv_2101_10770.exampleF5_fixedCircles_nonDisjoint`: Example 2.9 on $\mathbb{R}$
  fixing two non-disjoint circles $C_{0, 1}$ and $C_{1, 2}$.

## Source correspondence

- Source: `Fixed_disc_first.tex` (`arXiv:2101.10770v1`).
- Theorem 2.1 and Remark 2.2 (lines 275–383): `le_thetaRadius`,
  `isFixedCircle_of_thetaRadius_le`, `neg_mul_dist_le_sub_of_thetaRadius_le`,
  `dist_le_sub_div_neg_of_thetaRadius_le`, `dist_le_sub_of_thetaRadius_neg_one_le`.
- Example 2.3 (lines 387–422): `exampleF1`, `exampleF1_def`, `exampleF1_neg_one`,
  `exampleF1_one`, `exampleF1_of_ne`, `exampleF1_satisfies_thm21`, `isFixedCircle_exampleF1`.
- Example 2.4 (lines 424–462): `exampleF2`, `exampleF2_def`, `exampleF2_neg_two`,
  `exampleF2_two`, `exampleF2_of_ne`, `not_cond1_exampleF2`,
  `exampleF2_satisfies_cond1_cond2_cond3_zero`, `not_cond4_exampleF2`,
  `not_thm21_hyps_exampleF2`, `not_isFixedCircle_exampleF2`.
- Example 2.5 (lines 464–498): `exampleF3`, `exampleF3_def`, `exampleF3_of_mem`,
  `exampleF3_of_notMem`, `exampleF3_satisfies_thm21_zero_one`,
  `exampleF3_satisfies_thm21_zero_two`, `isFixedCircle_exampleF3`.
- Theorem 2.6 and Remark 2.7 (lines 502–574): `isFixedCircle_of_two_mul_sub_le_thetaRadius`,
  `dist_le_add_sub_two_mul_of_two_mul_sub_le_thetaRadius`.
- Example 2.8 (lines 578–613): `exampleF4`, `exampleF4_def`, `exampleF4_neg_one`,
  `exampleF4_one`, `exampleF4_of_ne`, `exampleF4_satisfies_thm22`, `isFixedCircle_exampleF4`,
  `exampleF4_not_thm21_cond1`.
- Example 2.9 (lines 615–650): `exampleF5`, `exampleF5_def`, `exampleF5_of_mem`,
  `exampleF5_of_notMem`, `exampleF5_satisfies_thm22_zero_one`,
  `exampleF5_satisfies_thm22_one_two`, `isFixedCircle_exampleF5`,
  `exampleF5_fixedCircles_nonDisjoint`.
-/

namespace Papers.arxiv_2101_10770

public section

private lemma real_mem_sphere_iff {c r x : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.sphere c r ↔ x = c - r ∨ x = c + r := by
  rw [Metric.mem_sphere, Real.dist_eq, abs_eq hr]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith))⟩

private lemma real_mem_sphere_zero_iff {r x : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.sphere (0 : ℝ) r ↔ x = -r ∨ x = r := by
  rw [real_mem_sphere_iff hr, zero_sub, zero_add]

private lemma sphere_self_sep {f : ℝ → ℝ} {c ρ : ℝ} (hρ : 0 < ρ)
    (hfix : ∀ u ∈ Metric.sphere c ρ, f u = u) :
    (∀ u ∈ Metric.sphere c ρ, ∀ v ∈ Metric.sphere c ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v)) ∧
    (∀ u ∈ Metric.sphere c ρ, ∀ v ∈ Metric.sphere c ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u)) := by
  refine ⟨fun u hu v hv huv ↦ ?_, fun u hu v hv _ ↦ ?_⟩
  · rw [hfix u hu, hfix v hv]
    rw [real_mem_sphere_iff hρ.le] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rw [Real.dist_eq, show c - ρ - (c + ρ) = -(2 * ρ) by ring, abs_neg,
        abs_of_pos (by linarith)]
    · rw [Real.dist_eq, show c + ρ - (c - ρ) = 2 * ρ by ring, abs_of_pos (by linarith)]
    · exact absurd rfl huv
  · rw [hfix u hu, hfix v hv, dist_comm v u]; linarith [hρ]

private lemma isFixedCircle_of_zero_le_mul_dist {X : Type*} [MetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : L ≤ 0)
    (hmul : ∀ u ∈ Metric.sphere u₀ ρ, 0 ≤ L * dist u (f u))
    (hzero : L = 0 → ∀ u ∈ Metric.sphere u₀ ρ, f u ∈ Metric.sphere u₀ ρ)
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    (h4 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u)) :
    Function.IsFixedCircle f u₀ ρ := by
  rw [Function.isFixedCircle_iff]
  intro u hu
  rcases eq_or_lt_of_le hL with rfl | hL_lt
  · have hfu : f u ∈ Metric.sphere u₀ ρ := hzero rfl u hu
    by_contra hne
    have hune : u ≠ f u := fun h ↦ hne h.symm
    have h3' := h3 u hu (f u) hfu hune
    have h4' := h4 u hu (f u) hfu hune
    rw [dist_self, add_zero] at h4'
    linarith only [hρ, h3', h4']
  · have hdist_eq : dist u (f u) = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right (hmul u hu) hL_lt) dist_nonneg
    exact (dist_eq_zero.mp hdist_eq).symm

/-- Lower bound $x \le \theta_\rho(x)$ whenever $\rho \ge 0$. -/
lemma le_thetaRadius {ρ x : ℝ} (hρ : 0 ≤ ρ) : x ≤ thetaRadius ρ x := by
  by_cases hx : x = ρ
  · subst hx; rw [thetaRadius_self]
  · rw [thetaRadius_of_ne hx]; linarith [hρ]

/-- Fixed-circle theorem for mappings satisfying `dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) +
L * dist u (f u)` with `L ≤ 0`, `ρ ≤ dist (f u) u₀` on `Metric.sphere u₀ ρ`, and the pairwise
separation bounds `2 * ρ ≤ dist (f u) (f v)` and `dist (f u) (f v) < ρ + dist v (f u)` for
distinct points on the sphere. -/
theorem isFixedCircle_of_thetaRadius_le {X : Type*} [MetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : L ≤ 0)
    (h1 : ∀ u : X, dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u))
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, ρ ≤ dist (f u) u₀)
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    (h4 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u)) :
    Function.IsFixedCircle f u₀ ρ := by
  refine isFixedCircle_of_zero_le_mul_dist hρ hL (fun u hu ↦ ?_) (fun hL0 u hu ↦ ?_) h3 h4
  · have h1u := h1 u; have h2u := h2 u hu
    rw [Metric.mem_sphere.mp hu, thetaRadius_self] at h1u
    linarith only [h1u, h2u]
  · have h1u := h1 u; have h2u := h2 u hu
    rw [Metric.mem_sphere.mp hu, thetaRadius_self, hL0, zero_mul, add_zero] at h1u
    rw [Metric.mem_sphere]; exact le_antisymm h1u h2u

/-- Rearrangement on `Metric.sphere u₀ ρ` of the contractive bound
`dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u)`. -/
lemma neg_mul_dist_le_sub_of_thetaRadius_le {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ}
    (h1 : ∀ u : X, dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u))
    {u : X} (hu : u ∈ Metric.sphere u₀ ρ) :
    (-L) * dist u (f u) ≤ dist u u₀ - dist (f u) u₀ := by
  have h1u := h1 u
  rw [Metric.mem_sphere.mp hu, thetaRadius_self] at h1u
  rw [Metric.mem_sphere.mp hu]; linarith only [h1u]

/-- Division form on `Metric.sphere u₀ ρ` when `L < 0`. -/
lemma dist_le_sub_div_neg_of_thetaRadius_le {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hL : L < 0)
    (h1 : ∀ u : X, dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u))
    {u : X} (hu : u ∈ Metric.sphere u₀ ρ) :
    dist u (f u) ≤ (dist u u₀ - dist (f u) u₀) / (-L) := by
  rw [le_div_iff₀ (neg_pos.mpr hL), mul_comm]
  exact neg_mul_dist_le_sub_of_thetaRadius_le h1 hu

/-- Specialization to `L = -1` on `Metric.sphere u₀ ρ`. -/
lemma dist_le_sub_of_thetaRadius_neg_one_le {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {u₀ : X} {ρ : ℝ}
    (h1 : ∀ u : X, dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + (-1) * dist u (f u))
    {u : X} (hu : u ∈ Metric.sphere u₀ ρ) :
    dist u (f u) ≤ dist u u₀ - dist (f u) u₀ := by
  have h := neg_mul_dist_le_sub_of_thetaRadius_le h1 hu
  rwa [neg_neg, one_mul] at h

/-- Self-map on $\mathbb{R}$ sending $\pm 1$ to $3x^2 + x - 3$ and all other points to $0$. -/
@[expose] noncomputable def exampleF1 (x : ℝ) : ℝ :=
  if x = -1 ∨ x = 1 then 3 * x ^ 2 + x - 3 else 0

/-- Defining equation for `exampleF1`. -/
lemma exampleF1_def (x : ℝ) :
    exampleF1 x = if x = -1 ∨ x = 1 then 3 * x ^ 2 + x - 3 else 0 := rfl

@[simp] lemma exampleF1_neg_one : exampleF1 (-1) = -1 := by
  rw [exampleF1_def]; norm_num

@[simp] lemma exampleF1_one : exampleF1 1 = 1 := by
  rw [exampleF1_def]; norm_num

@[simp]
lemma exampleF1_of_ne {x : ℝ} (hx1 : x ≠ -1) (hx2 : x ≠ 1) : exampleF1 x = 0 := by
  rw [exampleF1_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hx1, hx2⟩)

private lemma exampleF1_fix_sphere : ∀ u ∈ Metric.sphere (0 : ℝ) 1, exampleF1 u = u := by
  intro u hu; rw [real_mem_sphere_zero_iff zero_le_one] at hu
  rcases hu with rfl | rfl <;> simp

/-- Verification of the four contractive fixed-circle hypotheses for `exampleF1` at center `0`,
radius `1`, and `L = -1 / 2`. -/
theorem exampleF1_satisfies_thm21 :
    (∀ u : ℝ, dist (exampleF1 u) 0 ≤
      thetaRadius 1 (dist u 0) + (-1 / 2 : ℝ) * dist u (exampleF1 u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, (1 : ℝ) ≤ dist (exampleF1 u) 0) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → 2 * (1 : ℝ) ≤ dist (exampleF1 u) (exampleF1 v)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → dist (exampleF1 u) (exampleF1 v) < 1 + dist v (exampleF1 u)) := by
  obtain ⟨h3, h4⟩ := sphere_self_sep zero_lt_one exampleF1_fix_sphere
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, h3, h4⟩
  · by_cases h1 : u = -1
    · subst h1; norm_num [Real.dist_eq]
    · by_cases h2 : u = 1
      · subst h2; norm_num [Real.dist_eq]
      · have hne1 : dist u (0 : ℝ) ≠ 1 := by
          rw [Real.dist_eq, sub_zero, ne_eq, abs_eq zero_le_one]
          rintro (rfl | rfl)
          · exact h2 rfl
          · exact h1 rfl
        rw [exampleF1_of_ne h1 h2, dist_self, thetaRadius_of_ne hne1]
        simp only [Real.dist_eq, sub_zero]; linarith [abs_nonneg u]
  · rw [exampleF1_fix_sphere u hu, Metric.mem_sphere.mp hu]

/-- `exampleF1` fixes the sphere `Metric.sphere (0 : ℝ) 1`. -/
theorem isFixedCircle_exampleF1 : Function.IsFixedCircle exampleF1 0 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := exampleF1_satisfies_thm21
  exact isFixedCircle_of_thetaRadius_le zero_le_one (by norm_num) h1 h2 h3 h4

/-- Self-map on $\mathbb{R}$ swapping $-2$ and $2$ and sending all other points to $0$. -/
@[expose] noncomputable def exampleF2 (x : ℝ) : ℝ :=
  if x = -2 then 2 else if x = 2 then -2 else 0

/-- Defining equation for `exampleF2`. -/
lemma exampleF2_def (x : ℝ) :
    exampleF2 x = if x = -2 then 2 else if x = 2 then -2 else 0 := rfl

@[simp] lemma exampleF2_neg_two : exampleF2 (-2) = 2 := by
  rw [exampleF2_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp] lemma exampleF2_two : exampleF2 2 = -2 := by
  rw [exampleF2_def, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
lemma exampleF2_of_ne {x : ℝ} (hx1 : x ≠ -2) (hx2 : x ≠ 2) : exampleF2 x = 0 := by
  rw [exampleF2_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx1)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx2

/-- At every point of `Metric.sphere (0 : ℝ) 2` and every `L < 0`, `exampleF2` violates the
upper bound `dist (f x) 0 ≤ thetaRadius 2 (dist x 0) + L * dist x (f x)`. -/
theorem not_cond1_exampleF2 :
    ∀ x ∈ Metric.sphere (0 : ℝ) 2, ∀ L < (0 : ℝ),
      ¬ (dist (exampleF2 x) 0 ≤ thetaRadius 2 (dist x 0) + L * dist x (exampleF2 x)) := by
  intro x hx L hL hle
  rw [real_mem_sphere_zero_iff (by norm_num)] at hx
  rcases hx with rfl | rfl <;> norm_num [Real.dist_eq] at hle <;> linarith

/-- At `L = 0`, `exampleF2` satisfies the first three hypotheses on `Metric.sphere (0 : ℝ) 2`. -/
theorem exampleF2_satisfies_cond1_cond2_cond3_zero :
    (∀ u : ℝ, dist (exampleF2 u) 0 ≤ thetaRadius 2 (dist u 0) + (0 : ℝ) * dist u (exampleF2 u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 2, (2 : ℝ) ≤ dist (exampleF2 u) 0) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 2, ∀ v ∈ Metric.sphere (0 : ℝ) 2,
      u ≠ v → 2 * (2 : ℝ) ≤ dist (exampleF2 u) (exampleF2 v)) := by
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · rw [zero_mul, add_zero]
    by_cases h1 : u = -2
    · subst h1; norm_num [Real.dist_eq]
    · by_cases h2 : u = 2
      · subst h2; norm_num [Real.dist_eq]
      · have hne2 : dist u (0 : ℝ) ≠ 2 := by
          rw [Real.dist_eq, sub_zero, ne_eq, abs_eq (by norm_num)]
          rintro (rfl | rfl)
          · exact h2 rfl
          · exact h1 rfl
        rw [exampleF2_of_ne h1 h2, dist_self, thetaRadius_of_ne hne2, Real.dist_eq, sub_zero]
        linarith [abs_nonneg u]
  · rw [real_mem_sphere_zero_iff (by norm_num)] at hu
    rcases hu with rfl | rfl <;> norm_num [Real.dist_eq]
  · rw [real_mem_sphere_zero_iff (by norm_num)] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | exact absurd rfl huv | norm_num [Real.dist_eq]

/-- At every point of `Metric.sphere (0 : ℝ) 2`, `exampleF2` violates the strict separation
hypothesis `dist (f u) (f v) < 2 + dist v (f u)`. -/
theorem not_cond4_exampleF2 :
    ∀ u ∈ Metric.sphere (0 : ℝ) 2,
      ¬ (∀ v ∈ Metric.sphere (0 : ℝ) 2,
        u ≠ v → dist (exampleF2 u) (exampleF2 v) < 2 + dist v (exampleF2 u)) := by
  intro u hu h4
  rw [real_mem_sphere_zero_iff (by norm_num)] at hu
  rcases hu with rfl | rfl
  · have h4' := h4 2 (by rw [real_mem_sphere_zero_iff (by norm_num)]; right; rfl) (by norm_num)
    norm_num [Real.dist_eq] at h4'
  · have h4' := h4 (-2) (by rw [real_mem_sphere_zero_iff (by norm_num)]; left; rfl) (by norm_num)
    norm_num [Real.dist_eq] at h4'

/-- For every `L ≤ 0`, `exampleF2` fails the combined hypotheses of the first fixed-circle
criterion on `Metric.sphere (0 : ℝ) 2`. -/
theorem not_thm21_hyps_exampleF2 :
    ∀ L ≤ (0 : ℝ),
      ¬ ((∀ u : ℝ, dist (exampleF2 u) 0 ≤ thetaRadius 2 (dist u 0) + L * dist u (exampleF2 u)) ∧
        (∀ u ∈ Metric.sphere (0 : ℝ) 2, (2 : ℝ) ≤ dist (exampleF2 u) 0) ∧
        (∀ u ∈ Metric.sphere (0 : ℝ) 2, ∀ v ∈ Metric.sphere (0 : ℝ) 2,
          u ≠ v → 2 * (2 : ℝ) ≤ dist (exampleF2 u) (exampleF2 v)) ∧
        (∀ u ∈ Metric.sphere (0 : ℝ) 2, ∀ v ∈ Metric.sphere (0 : ℝ) 2,
          u ≠ v → dist (exampleF2 u) (exampleF2 v) < 2 + dist v (exampleF2 u))) := by
  intro L hL ⟨h1, _, _, h4⟩
  have hmem : (2 : ℝ) ∈ Metric.sphere (0 : ℝ) 2 := by
    rw [real_mem_sphere_zero_iff (by norm_num)]; right; rfl
  rcases eq_or_lt_of_le hL with rfl | hL_lt
  · exact not_cond4_exampleF2 2 hmem (h4 2 hmem)
  · exact not_cond1_exampleF2 2 hmem L hL_lt (h1 2)

/-- `exampleF2` does not fix `Metric.sphere (0 : ℝ) 2`. -/
theorem not_isFixedCircle_exampleF2 : ¬ Function.IsFixedCircle exampleF2 0 2 := by
  rw [Function.isFixedCircle_iff]
  intro h
  have hmem : (2 : ℝ) ∈ Metric.sphere (0 : ℝ) 2 := by
    rw [real_mem_sphere_zero_iff (by norm_num)]; right; rfl
  have heq := h 2 hmem
  rw [exampleF2_two] at heq; norm_num at heq

/-- Self-map on $\mathbb{R}$ fixing `Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2` and
sending all other points to $0$. -/
@[expose] noncomputable def exampleF3 (x : ℝ) : ℝ :=
  @ite _ (x ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2)
    (Classical.propDecidable _) x 0

/-- Defining equation for `exampleF3`. -/
lemma exampleF3_def (x : ℝ) :
    exampleF3 x =
      @ite _ (x ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2)
        (Classical.propDecidable _) x 0 := rfl

/-- Evaluation of `exampleF3` on `Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2`. -/
lemma exampleF3_of_mem {x : ℝ} (hx : x ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2) :
    exampleF3 x = x := by
  rw [exampleF3_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) x 0).mpr fun h ↦ absurd hx h

/-- Evaluation of `exampleF3` outside `Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2`. -/
lemma exampleF3_of_notMem {x : ℝ}
    (hx : x ∉ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2) :
    exampleF3 x = 0 := by
  rw [exampleF3_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) x 0).mpr fun h ↦ absurd h hx

private lemma exampleF3_satisfies_thm21_aux {ρ L : ℝ} (hρ : ρ = 1 ∨ ρ = 2)
    (hL : L ∈ Set.Icc (-1 : ℝ) 0) :
    (∀ u : ℝ, dist (exampleF3 u) 0 ≤ thetaRadius ρ (dist u 0) + L * dist u (exampleF3 u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) ρ, ρ ≤ dist (exampleF3 u) 0) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) ρ, ∀ v ∈ Metric.sphere (0 : ℝ) ρ,
      u ≠ v → 2 * ρ ≤ dist (exampleF3 u) (exampleF3 v)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) ρ, ∀ v ∈ Metric.sphere (0 : ℝ) ρ,
      u ≠ v → dist (exampleF3 u) (exampleF3 v) < ρ + dist v (exampleF3 u)) := by
  have hρ_pos : 0 < ρ := by rcases hρ with rfl | rfl <;> norm_num
  have hsub : Metric.sphere (0 : ℝ) ρ ⊆ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2 := by
    rcases hρ with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  have hfix : ∀ u ∈ Metric.sphere (0 : ℝ) ρ, exampleF3 u = u :=
    fun u hu ↦ exampleF3_of_mem (hsub hu)
  obtain ⟨h3, h4⟩ := sphere_self_sep hρ_pos hfix
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, h3, h4⟩
  · by_cases hu : u ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (0 : ℝ) 2
    · rw [exampleF3_of_mem hu, dist_self, mul_zero, add_zero]; exact le_thetaRadius hρ_pos.le
    · have hne_dist : dist u (0 : ℝ) ≠ ρ := fun h ↦ hu (hsub (Metric.mem_sphere.mpr h))
      rw [exampleF3_of_notMem hu, dist_self, thetaRadius_of_ne hne_dist]
      simp only [Real.dist_eq, sub_zero]
      have hnonneg : 0 ≤ (1 + L) * |u| := mul_nonneg (by linarith [hL.1]) (abs_nonneg u)
      linarith [hρ_pos]
  · rw [hfix u hu, Metric.mem_sphere.mp hu]

/-- `exampleF3` satisfies the hypotheses of the first fixed-circle theorem on
`Metric.sphere (0 : ℝ) 1` for every `L ∈ [-1, 0]`. -/
theorem exampleF3_satisfies_thm21_zero_one {L : ℝ} (hL : L ∈ Set.Icc (-1 : ℝ) 0) :
    (∀ u : ℝ, dist (exampleF3 u) 0 ≤ thetaRadius 1 (dist u 0) + L * dist u (exampleF3 u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, (1 : ℝ) ≤ dist (exampleF3 u) 0) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → 2 * (1 : ℝ) ≤ dist (exampleF3 u) (exampleF3 v)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → dist (exampleF3 u) (exampleF3 v) < 1 + dist v (exampleF3 u)) :=
  exampleF3_satisfies_thm21_aux (Or.inl rfl) hL

/-- `exampleF3` satisfies the hypotheses of the first fixed-circle theorem on
`Metric.sphere (0 : ℝ) 2` for every `L ∈ [-1, 0]`. -/
theorem exampleF3_satisfies_thm21_zero_two {L : ℝ} (hL : L ∈ Set.Icc (-1 : ℝ) 0) :
    (∀ u : ℝ, dist (exampleF3 u) 0 ≤ thetaRadius 2 (dist u 0) + L * dist u (exampleF3 u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 2, (2 : ℝ) ≤ dist (exampleF3 u) 0) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 2, ∀ v ∈ Metric.sphere (0 : ℝ) 2,
      u ≠ v → 2 * (2 : ℝ) ≤ dist (exampleF3 u) (exampleF3 v)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 2, ∀ v ∈ Metric.sphere (0 : ℝ) 2,
      u ≠ v → dist (exampleF3 u) (exampleF3 v) < 2 + dist v (exampleF3 u)) :=
  exampleF3_satisfies_thm21_aux (Or.inr rfl) hL

/-- `exampleF3` fixes both `Metric.sphere (0 : ℝ) 1` and `Metric.sphere (0 : ℝ) 2`. -/
theorem isFixedCircle_exampleF3 :
    Function.IsFixedCircle exampleF3 0 1 ∧ Function.IsFixedCircle exampleF3 0 2 := by
  have hL : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  obtain ⟨h11, h12, h13, h14⟩ := exampleF3_satisfies_thm21_zero_one hL
  obtain ⟨h21, h22, h23, h24⟩ := exampleF3_satisfies_thm21_zero_two hL
  exact ⟨isFixedCircle_of_thetaRadius_le zero_le_one le_rfl h11 h12 h13 h14,
    isFixedCircle_of_thetaRadius_le (by norm_num) le_rfl h21 h22 h23 h24⟩

/-- Second fixed-circle theorem for mappings satisfying `2 * dist u u₀ - dist (f u) u₀ ≤
thetaRadius ρ (dist u u₀) + L * dist u (f u)` with `L ≤ 0`, `dist (f u) u₀ ≤ ρ` on
`Metric.sphere u₀ ρ`, and the pairwise separation bounds `2 * ρ ≤ dist (f u) (f v)` and
`dist (f u) (f v) < ρ + dist v (f u)` for distinct points on the sphere. -/
theorem isFixedCircle_of_two_mul_sub_le_thetaRadius {X : Type*} [MetricSpace X] {f : X → X}
    {u₀ : X} {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : L ≤ 0)
    (h1 : ∀ u : X,
      2 * dist u u₀ - dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + L * dist u (f u))
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, dist (f u) u₀ ≤ ρ)
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → 2 * ρ ≤ dist (f u) (f v))
    (h4 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      u ≠ v → dist (f u) (f v) < ρ + dist v (f u)) :
    Function.IsFixedCircle f u₀ ρ := by
  refine isFixedCircle_of_zero_le_mul_dist hρ hL (fun u hu ↦ ?_) (fun hL0 u hu ↦ ?_) h3 h4
  · have h1u := h1 u; have h2u := h2 u hu
    rw [Metric.mem_sphere.mp hu, thetaRadius_self] at h1u
    linarith only [h1u, h2u]
  · have h1u := h1 u; have h2u := h2 u hu
    rw [Metric.mem_sphere.mp hu, thetaRadius_self, hL0, zero_mul, add_zero] at h1u
    rw [Metric.mem_sphere]; linarith only [h1u, h2u]

/-- At `L = -1`, the contractive bound of the second fixed-circle theorem reduces on
`Metric.sphere u₀ ρ` to `dist u (f u) ≤ dist u u₀ + dist (f u) u₀ - 2 * ρ`. -/
lemma dist_le_add_sub_two_mul_of_two_mul_sub_le_thetaRadius {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {u₀ : X} {ρ : ℝ}
    (h1 : ∀ u : X,
      2 * dist u u₀ - dist (f u) u₀ ≤ thetaRadius ρ (dist u u₀) + (-1) * dist u (f u))
    {u : X} (hu : u ∈ Metric.sphere u₀ ρ) :
    dist u (f u) ≤ dist u u₀ + dist (f u) u₀ - 2 * ρ := by
  have h1u := h1 u
  rw [Metric.mem_sphere.mp hu, thetaRadius_self] at h1u
  rw [Metric.mem_sphere.mp hu]; linarith only [h1u]

/-- Self-map on $\mathbb{R}$ sending $\pm 1$ to $x^{-1}$ and all other points to $2x$. -/
@[expose] noncomputable def exampleF4 (x : ℝ) : ℝ :=
  if x = -1 ∨ x = 1 then x⁻¹ else 2 * x

/-- Defining equation for `exampleF4`. -/
lemma exampleF4_def (x : ℝ) :
    exampleF4 x = if x = -1 ∨ x = 1 then x⁻¹ else 2 * x := rfl

@[simp] lemma exampleF4_neg_one : exampleF4 (-1) = -1 := by
  rw [exampleF4_def]; norm_num

@[simp] lemma exampleF4_one : exampleF4 1 = 1 := by
  rw [exampleF4_def]; norm_num

@[simp]
lemma exampleF4_of_ne {x : ℝ} (hx1 : x ≠ -1) (hx2 : x ≠ 1) : exampleF4 x = 2 * x := by
  rw [exampleF4_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hx1, hx2⟩)

private lemma exampleF4_fix_sphere : ∀ u ∈ Metric.sphere (0 : ℝ) 1, exampleF4 u = u := by
  intro u hu; rw [real_mem_sphere_zero_iff zero_le_one] at hu
  rcases hu with rfl | rfl <;> simp

/-- `exampleF4` satisfies the hypotheses of the second fixed-circle theorem at center `0`,
radius `1`, and `L = -1 / 2`. -/
theorem exampleF4_satisfies_thm22 :
    (∀ u : ℝ, 2 * dist u 0 - dist (exampleF4 u) 0 ≤
      thetaRadius 1 (dist u 0) + (-1 / 2 : ℝ) * dist u (exampleF4 u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, dist (exampleF4 u) 0 ≤ 1) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → 2 * (1 : ℝ) ≤ dist (exampleF4 u) (exampleF4 v)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → dist (exampleF4 u) (exampleF4 v) < 1 + dist v (exampleF4 u)) := by
  obtain ⟨h3, h4⟩ := sphere_self_sep zero_lt_one exampleF4_fix_sphere
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, h3, h4⟩
  · by_cases h1 : u = -1
    · subst h1; norm_num [Real.dist_eq]
    · by_cases h2 : u = 1
      · subst h2; norm_num [Real.dist_eq]
      · have hne1 : dist u (0 : ℝ) ≠ 1 := by
          rw [Real.dist_eq, sub_zero, ne_eq, abs_eq zero_le_one]
          rintro (rfl | rfl)
          · exact h2 rfl
          · exact h1 rfl
        rw [exampleF4_of_ne h1 h2, thetaRadius_of_ne hne1]
        simp only [Real.dist_eq, sub_zero, abs_mul, abs_two,
          show u - 2 * u = -u by ring, abs_neg]
        linarith [abs_nonneg u]
  · rw [exampleF4_fix_sphere u hu, Metric.mem_sphere.mp hu]

/-- `exampleF4` fixes `Metric.sphere (0 : ℝ) 1`. -/
theorem isFixedCircle_exampleF4 : Function.IsFixedCircle exampleF4 0 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := exampleF4_satisfies_thm22
  exact isFixedCircle_of_two_mul_sub_le_thetaRadius zero_le_one (by norm_num) h1 h2 h3 h4

/-- `exampleF4` fails condition `(1)` of the first fixed-circle theorem for every `L ≤ 0`. -/
theorem exampleF4_not_thm21_cond1 {L : ℝ} (hL : L ≤ 0) :
    ¬ (∀ u : ℝ, dist (exampleF4 u) 0 ≤ thetaRadius 1 (dist u 0) + L * dist u (exampleF4 u)) := by
  intro h
  have h2 := h 2
  rw [exampleF4_of_ne (by norm_num) (by norm_num)] at h2
  have hne1 : dist (2 : ℝ) 0 ≠ 1 := by rw [Real.dist_eq]; norm_num
  rw [thetaRadius_of_ne hne1] at h2
  norm_num [Real.dist_eq] at h2; linarith

/-- Self-map on $\mathbb{R}$ fixing `Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2` and
scaling all other points by $\alpha$. -/
@[expose] noncomputable def exampleF5 (α x : ℝ) : ℝ :=
  @ite _ (x ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2)
    (Classical.propDecidable _) x (α * x)

/-- Defining equation for `exampleF5`. -/
lemma exampleF5_def (α x : ℝ) :
    exampleF5 α x =
      @ite _ (x ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2)
        (Classical.propDecidable _) x (α * x) := rfl

/-- Evaluation of `exampleF5 α` on `Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2`. -/
lemma exampleF5_of_mem {α x : ℝ}
    (hx : x ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2) : exampleF5 α x = x := by
  rw [exampleF5_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) x (α * x)).mpr fun h ↦ absurd hx h

/-- Evaluation of `exampleF5 α` outside `Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2`. -/
lemma exampleF5_of_notMem {α x : ℝ}
    (hx : x ∉ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2) :
    exampleF5 α x = α * x := by
  rw [exampleF5_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) x (α * x)).mpr fun h ↦ absurd h hx

/-- For `2 ≤ α`, `exampleF5 α` satisfies the hypotheses of the second fixed-circle theorem on
`Metric.sphere (0 : ℝ) 1` at `L = 0`. -/
theorem exampleF5_satisfies_thm22_zero_one {α : ℝ} (hα : 2 ≤ α) :
    (∀ u : ℝ, 2 * dist u 0 - dist (exampleF5 α u) 0 ≤
      thetaRadius 1 (dist u 0) + (0 : ℝ) * dist u (exampleF5 α u)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, dist (exampleF5 α u) 0 ≤ 1) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → 2 * (1 : ℝ) ≤ dist (exampleF5 α u) (exampleF5 α v)) ∧
    (∀ u ∈ Metric.sphere (0 : ℝ) 1, ∀ v ∈ Metric.sphere (0 : ℝ) 1,
      u ≠ v → dist (exampleF5 α u) (exampleF5 α v) < 1 + dist v (exampleF5 α u)) := by
  have hfix : ∀ u ∈ Metric.sphere (0 : ℝ) 1, exampleF5 α u = u :=
    fun u hu ↦ exampleF5_of_mem (Set.mem_union_left _ hu)
  obtain ⟨h3, h4⟩ := sphere_self_sep zero_lt_one hfix
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, h3, h4⟩
  · rw [zero_mul, add_zero]
    by_cases hu : u ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2
    · rw [exampleF5_of_mem hu]; linarith [le_thetaRadius zero_le_one (x := dist u 0)]
    · have hne : dist u (0 : ℝ) ≠ 1 :=
        fun h ↦ hu (Set.mem_union_left _ (Metric.mem_sphere.mpr h))
      rw [exampleF5_of_notMem hu, thetaRadius_of_ne hne]
      simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by linarith [hα] : 0 ≤ α)]
      have hmul : 2 * |u| ≤ α * |u| := mul_le_mul_of_nonneg_right hα (abs_nonneg u)
      linarith [abs_nonneg u]
  · rw [hfix u hu, Metric.mem_sphere.mp hu]

/-- For `2 ≤ α`, `exampleF5 α` satisfies the hypotheses of the second fixed-circle theorem on
`Metric.sphere (1 : ℝ) 2` at `L = 0`. -/
theorem exampleF5_satisfies_thm22_one_two {α : ℝ} (hα : 2 ≤ α) :
    (∀ u : ℝ, 2 * dist u 1 - dist (exampleF5 α u) 1 ≤
      thetaRadius 2 (dist u 1) + (0 : ℝ) * dist u (exampleF5 α u)) ∧
    (∀ u ∈ Metric.sphere (1 : ℝ) 2, dist (exampleF5 α u) 1 ≤ 2) ∧
    (∀ u ∈ Metric.sphere (1 : ℝ) 2, ∀ v ∈ Metric.sphere (1 : ℝ) 2,
      u ≠ v → 2 * (2 : ℝ) ≤ dist (exampleF5 α u) (exampleF5 α v)) ∧
    (∀ u ∈ Metric.sphere (1 : ℝ) 2, ∀ v ∈ Metric.sphere (1 : ℝ) 2,
      u ≠ v → dist (exampleF5 α u) (exampleF5 α v) < 2 + dist v (exampleF5 α u)) := by
  have hfix : ∀ u ∈ Metric.sphere (1 : ℝ) 2, exampleF5 α u = u :=
    fun u hu ↦ exampleF5_of_mem (Set.mem_union_right _ hu)
  obtain ⟨h3, h4⟩ := sphere_self_sep (by norm_num) hfix
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_, h3, h4⟩
  · rw [zero_mul, add_zero]
    by_cases hu : u ∈ Metric.sphere (0 : ℝ) 1 ∪ Metric.sphere (1 : ℝ) 2
    · rw [exampleF5_of_mem hu]
      linarith [le_thetaRadius (by norm_num : (0 : ℝ) ≤ 2) (x := dist u 1)]
    · have hnot : u ∉ Metric.sphere (1 : ℝ) 2 := fun h ↦ hu (Set.mem_union_right _ h)
      have hne : dist u (1 : ℝ) ≠ 2 := by rw [Metric.mem_sphere] at hnot; exact hnot
      rw [exampleF5_of_notMem hu, thetaRadius_of_ne hne, Real.dist_eq, Real.dist_eq]
      have hbound : |u - 1| ≤ |α * u - 1| + 2 := by
        rcases le_or_gt u 0 with hu0 | hu0
        · have hαu : α * u ≤ 2 * u := by nlinarith
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rcases le_or_gt u 1 with hu1 | hu1
          · rw [abs_of_nonpos (by linarith)]; linarith [abs_nonneg (α * u - 1)]
          · have hαu : 2 * u ≤ α * u := by nlinarith
            rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      linarith
  · rw [hfix u hu, Metric.mem_sphere.mp hu]

/-- `exampleF5 α` fixes both `Metric.sphere (0 : ℝ) 1` and `Metric.sphere (1 : ℝ) 2`. -/
theorem isFixedCircle_exampleF5 (α : ℝ) :
    Function.IsFixedCircle (exampleF5 α) 0 1 ∧ Function.IsFixedCircle (exampleF5 α) 1 2 := by
  refine ⟨?_, ?_⟩ <;> rw [Function.isFixedCircle_iff] <;> intro x hx
  · exact exampleF5_of_mem (Set.mem_union_left _ hx)
  · exact exampleF5_of_mem (Set.mem_union_right _ hx)

/-- The two fixed circles `Metric.sphere (0 : ℝ) 1` and `Metric.sphere (1 : ℝ) 2` of
`exampleF5` are not disjoint, sharing the point `-1`. -/
theorem exampleF5_fixedCircles_nonDisjoint :
    (Metric.sphere (0 : ℝ) 1 ∩ Metric.sphere (1 : ℝ) 2).Nonempty := by
  refine ⟨-1, ?_, ?_⟩
  · rw [Metric.mem_sphere, Real.dist_eq]; norm_num
  · rw [Metric.mem_sphere, Real.dist_eq]; norm_num

end

end Papers.arxiv_2101_10770

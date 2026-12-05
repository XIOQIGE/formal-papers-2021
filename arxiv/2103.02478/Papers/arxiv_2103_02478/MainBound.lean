module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Shchepin, Evgeny Mychka, "On lower
   estimations of square-linear ratio for plane Peano curves", arXiv:2103.02478,
   https://arxiv.org/abs/2103.02478. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2103_02478.Circulate

/-!
# Strict $29 / 8$ Square-Linear Ratio Lower Bound for Unit-Square Peano Curves

This module proves, under standard Lean axioms, the main unconditional lower bound of Evgeny
Shchepin and Evgeny Mychka, *"On lower estimations of square-linear ratio for plane Peano curves"*
(`arXiv:2103.02478v1`): every continuous mapping of the unit interval onto the unit square has
square-linear ratio strictly greater than $3\frac{5}{8} = 29 / 8$, and therefore admits a pair of
parameters $x, y \in [0, 1]$ satisfying
$$\|f(x) - f(y)\|^2 > \frac{29}{8}\,|x - y|.$$

## Main declarations

* `Papers.«arxiv-2103.02478».twenty_nine_eighths_lt_squareLinearRatio`: for any continuous map
  `f : ℝ → Plane` on `[0, 1]` with `f '' Set.Icc 0 1 = unitSquare`,
  `ENNReal.ofReal (29 / 8) < squareLinearRatio f`.
* `Papers.«arxiv-2103.02478».exists_gt_three_five_eighths_pair`: explicit pair-witness form on
  `Set.Icc (0 : ℝ) 1` yielding `x, y ∈ [0, 1]` with `(29 / 8 : ℝ) * |x - y| < ‖f x - f y‖ ^ 2`.
* `Papers.«arxiv-2103.02478».exists_gt_three_five_eighths_unitInterval`: pair-witness form for
  continuous surjections `f : unitInterval → Plane` with `Set.range f = unitSquare`.
* `Papers.«arxiv-2103.02478».exists_unitInterval_peano_curve`: non-vacuity witness providing a
  continuous surjection `unitInterval → Plane` onto `unitSquare`.

## Source correspondence

* Theorem 2 (`Inequalitis-eng.tex` lines 234–295 and `fig3.tex`):
  `twenty_nine_eighths_lt_squareLinearRatio`, `exists_gt_three_five_eighths_pair`,
  `exists_gt_three_five_eighths_unitInterval`. After dihedral normalization to standard corner
  circulation $(0,0) \to (0,1) \to (1,1) \to (1,0)$ with a doubly visited point $E$ on the bottom
  side (`exists_standard_peano_reduction`), chain estimates force $E_g < A_g$ and $D_g < E^g$,
  connectedness of the vertical midline $\{1/2\} \times [0, 1]$ yields an interior midline point
  $G = (1/2, y)$ visited both inside $[A_g, D_g]$ and outside $(A_g, D_g)$, quadratic minimization
  across the twelve resulting chain orderings bounds the squared link sum below by $29 / 8$, and the
  unique $29 / 8$ equality configurations at $(x, y) = (\mp 1/4, 1/4)$ are eliminated by
  diameter-disk covering (`image_Icc_subset_closedBall_of_max_endpoints`,
  `eq_endpoint_slr_of_mem_sphere`).

## Formalization notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2103_02478

/-! ### Private chain-sum, diameter-disk, and reflection helpers -/

private theorem mem_image_of_mem_vertices {f : ℝ → Plane}
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) {V : Plane} (hV : V ∈ unitSquareVertices) :
    V ∈ f '' Set.Icc (0 : ℝ) 1 := by
  rw [hsurj]
  exact mem_unitSquare_of_mem_unitSquareVertices hV

private theorem link_sq_le_bound {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    ‖f v - f u‖ ^ 2 ≤ (29 / 8 : ℝ) * (v - u) :=
  (squareLinearRatio_le_ofReal_iff (by norm_num)).mp hslr
    ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv

private theorem chain6_le_sub {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h5 : t₅ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 +
      ‖f t₅ - f t₄‖ ^ 2 ≤ (29 / 8 : ℝ) * (t₅ - t₀) := by
  have l1 := link_sq_le_bound hslr h0 (by linarith) h01
  have l2 := link_sq_le_bound hslr (by linarith) (by linarith) h12
  have l3 := link_sq_le_bound hslr (by linarith) (by linarith) h23
  have l4 := link_sq_le_bound hslr (by linarith) (by linarith) h34
  have l5 := link_sq_le_bound hslr (by linarith) h5 h45
  linarith

private theorem chain6_le {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h5 : t₅ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 +
      ‖f t₅ - f t₄‖ ^ 2 ≤ 29 / 8 :=
  (chain6_le_sub hslr h0 h01 h12 h23 h34 h45 h5).trans (by linarith)

private theorem chain7_le_sub {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) (h6 : t₆ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 +
      ‖f t₅ - f t₄‖ ^ 2 + ‖f t₆ - f t₅‖ ^ 2 ≤ (29 / 8 : ℝ) * (t₆ - t₀) := by
  have lprev := chain6_le_sub hslr h0 h01 h12 h23 h34 h45 (by linarith)
  have l6 := link_sq_le_bound hslr (by linarith) h6 h56
  linarith

private theorem chain7_le {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) (h6 : t₆ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 +
      ‖f t₅ - f t₄‖ ^ 2 + ‖f t₆ - f t₅‖ ^ 2 ≤ 29 / 8 :=
  (chain7_le_sub hslr h0 h01 h12 h23 h34 h45 h56 h6).trans (by linarith)

private theorem chain8_le {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) (h67 : t₆ < t₇)
    (h7 : t₇ ≤ 1) :
    ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 + ‖f t₄ - f t₃‖ ^ 2 +
      ‖f t₅ - f t₄‖ ^ 2 + ‖f t₆ - f t₅‖ ^ 2 + ‖f t₇ - f t₆‖ ^ 2 ≤ 29 / 8 := by
  have lprev := chain7_le_sub hslr h0 h01 h12 h23 h34 h45 h56 (by linarith)
  have l7 := link_sq_le_bound hslr (by linarith) h7 h67
  linarith

private theorem chain8_eq_links {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℝ} (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) (h67 : t₆ < t₇)
    (h7 : t₇ ≤ 1)
    (hsum : ‖f t₁ - f t₀‖ ^ 2 + ‖f t₂ - f t₁‖ ^ 2 + ‖f t₃ - f t₂‖ ^ 2 +
      ‖f t₄ - f t₃‖ ^ 2 + ‖f t₅ - f t₄‖ ^ 2 + ‖f t₆ - f t₅‖ ^ 2 +
      ‖f t₇ - f t₆‖ ^ 2 = 29 / 8) :
    t₀ = 0 ∧ t₇ = 1 ∧
      ‖f t₁ - f t₀‖ ^ 2 = (29 / 8 : ℝ) * (t₁ - t₀) ∧
      ‖f t₂ - f t₁‖ ^ 2 = (29 / 8 : ℝ) * (t₂ - t₁) ∧
      ‖f t₃ - f t₂‖ ^ 2 = (29 / 8 : ℝ) * (t₃ - t₂) ∧
      ‖f t₄ - f t₃‖ ^ 2 = (29 / 8 : ℝ) * (t₄ - t₃) ∧
      ‖f t₅ - f t₄‖ ^ 2 = (29 / 8 : ℝ) * (t₅ - t₄) ∧
      ‖f t₆ - f t₅‖ ^ 2 = (29 / 8 : ℝ) * (t₆ - t₅) ∧
      ‖f t₇ - f t₆‖ ^ 2 = (29 / 8 : ℝ) * (t₇ - t₆) := by
  have l1 := link_sq_le_bound hslr h0 (by linarith) h01
  have l2 := link_sq_le_bound hslr (by linarith) (by linarith) h12
  have l3 := link_sq_le_bound hslr (by linarith) (by linarith) h23
  have l4 := link_sq_le_bound hslr (by linarith) (by linarith) h34
  have l5 := link_sq_le_bound hslr (by linarith) (by linarith) h45
  have l6 := link_sq_le_bound hslr (by linarith) (by linarith) h56
  have l7 := link_sq_le_bound hslr (by linarith) h7 h67
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem max_endpoints_of_eq_bound_mul {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (heq : ‖f b - f a‖ ^ 2 = (29 / 8 : ℝ) * (b - a)) :
    ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ < t₂ →
      ‖f t₂ - f t₁‖ ^ 2 / (t₂ - t₁) ≤ ‖f b - f a‖ ^ 2 / (b - a) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 := link_sq_le_bound hslr (ha.trans ht₁.1) (ht₂.2.trans hb) hlt
  rw [heq, mul_div_cancel_right₀ (29 / 8 : ℝ) (sub_pos.mpr hab).ne',
    div_le_iff₀ (sub_pos.mpr hlt)]
  exact h1

private theorem closedBall_of_eq_bound_mul {f : ℝ → Plane}
    (hslr : squareLinearRatio f ≤ ENNReal.ofReal (29 / 8))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (heq : ‖f b - f a‖ ^ 2 = (29 / 8 : ℝ) * (b - a)) :
    f '' Set.Icc a b ⊆ Metric.closedBall (midpoint ℝ (f a) (f b)) (‖f b - f a‖ / 2) :=
  image_Icc_subset_closedBall_of_max_endpoints (max_endpoints_of_eq_bound_mul hslr ha hb hab heq)

private theorem mem_image_of_compl_subset {f : ℝ → Plane} {S T : Set ℝ} {B : Set Plane}
    {p : Plane} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) (hS_closed : IsClosed S)
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) 1) (hcov : Set.Icc (0 : ℝ) 1 ⊆ S ∪ T) (hTB : f '' T ⊆ B)
    (happrox : ∀ ε > 0, ∃ q ∈ unitSquare, q ∉ B ∧ dist p q < ε) :
    p ∈ f '' S := by
  have hK : IsCompact (f '' S) :=
    (isCompact_Icc.of_isClosed_subset hS_closed hS_sub).image_of_continuousOn (hf.mono hS_sub)
  rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq_sq, hq_notB, hdist⟩ := happrox ε hε
  rw [← hsurj] at hq_sq
  rcases hq_sq with ⟨s, hs, rfl⟩
  rcases hcov hs with hsS | hsT
  · exact ⟨f s, ⟨s, hsS, rfl⟩, hdist⟩
  · exact False.elim (hq_notB (hTB ⟨s, hsT, rfl⟩))

private theorem continuous_midline : Continuous (fun y : ℝ ↦ pt (1 / 2) y) := by
  have heq : (fun y : ℝ ↦ pt (1 / 2) y) = fun y : ℝ ↦ pt (1 / 2) 0 + y • pt 0 1 := by
    ext y i
    fin_cases i <;> simp
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

private def horizReflect (p : Plane) : Plane :=
  pt (1 - p 0) (p 1)

private theorem continuous_horizReflect : Continuous horizReflect := by
  have heq : horizReflect = fun p : Plane ↦ pt 1 0 - (p 0) • pt 1 0 + (p 1) • pt 0 1 := by
    ext p i
    fin_cases i <;> simp [horizReflect]
  rw [heq]
  exact (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).smul continuous_const)).add
    ((PiLp.continuous_apply 2 _ 1).smul continuous_const)

private def revReflect (g : ℝ → Plane) (u : ℝ) : Plane :=
  horizReflect (g (1 - u))

private theorem continuousOn_revReflect {g : ℝ → Plane}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (revReflect g) (Set.Icc (0 : ℝ) 1) :=
  continuous_horizReflect.comp_continuousOn <|
    hg.comp (continuous_const.sub continuous_id).continuousOn
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩

private theorem image_revReflect_unitSquare {g : ℝ → Plane}
    (hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare) :
    revReflect g '' Set.Icc (0 : ℝ) 1 = unitSquare := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hgu : g (1 - u) ∈ unitSquare := by
      rw [← hg_surj]
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
    rw [mem_unitSquare_iff] at hgu ⊢
    simp only [revReflect, horizReflect, pt_apply_zero, pt_apply_one, Set.mem_Icc]
    exact ⟨⟨by linarith [hgu.1.2], by linarith [hgu.1.1]⟩, hgu.2⟩
  · intro p hp
    rw [mem_unitSquare_iff] at hp
    have hq : pt (1 - p 0) (p 1) ∈ g '' Set.Icc (0 : ℝ) 1 := by
      rw [hg_surj, mem_unitSquare_iff]
      simp only [pt_apply_zero, pt_apply_one, Set.mem_Icc]
      exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    rcases hq with ⟨t, ht, hgt⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    apply plane_ext <;> simp [revReflect, horizReflect, sub_sub_cancel, hgt]

private theorem squareLinearRatio_revReflect_le {g : ℝ → Plane}
    (hg_slr : squareLinearRatio g ≤ ENNReal.ofReal (29 / 8)) :
    squareLinearRatio (revReflect g) ≤ ENNReal.ofReal (29 / 8) := by
  rw [squareLinearRatio_le_ofReal_iff (by norm_num)]
  intro u₁ hu₁ u₂ hu₂ hlt
  have h12 : 1 - u₂ < 1 - u₁ := by linarith
  have hbound := link_sq_le_bound hg_slr (by linarith [hu₂.2]) (by linarith [hu₁.1]) h12
  have hnorm : ‖revReflect g u₂ - revReflect g u₁‖ ^ 2 = ‖g (1 - u₁) - g (1 - u₂)‖ ^ 2 := by
    simp only [revReflect, horizReflect, norm_sq_eq_coords, pt_apply_zero, pt_apply_one]
    ring
  linarith

/-! ### Diameter-disk refutations of the `29 / 8` equality configurations -/

private theorem refute_equality_2a {h : ℝ → Plane}
    (hh_surj : h '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hh_slr : squareLinearRatio h ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℝ}
    (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) (h67 : t₆ < t₇) (h7 : t₇ ≤ 1)
    (ht0 : h t₀ = pt (3 / 4) 0) (ht1 : h t₁ = pt (1 / 2) (1 / 4))
    (ht2 : h t₂ = corner00) (ht3 : h t₃ = pt (1 / 2) (1 / 4))
    (ht4 : h t₄ = corner01) (ht5 : h t₅ = corner11)
    (ht6 : h t₆ = corner10) (ht7 : h t₇ = pt (3 / 4) 0) :
    False := by
  have hsum : ‖h t₁ - h t₀‖ ^ 2 + ‖h t₂ - h t₁‖ ^ 2 + ‖h t₃ - h t₂‖ ^ 2 +
      ‖h t₄ - h t₃‖ ^ 2 + ‖h t₅ - h t₄‖ ^ 2 + ‖h t₆ - h t₅‖ ^ 2 +
      ‖h t₇ - h t₆‖ ^ 2 = 29 / 8 := by
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    norm_num [norm_sq_eq_coords]
  obtain ⟨rfl, rfl, e1, e2, e3, e4, e5, e6, e7⟩ :=
    chain8_eq_links hh_slr h0 h01 h12 h23 h34 h45 h56 h67 h7 hsum
  have b1 := closedBall_of_eq_bound_mul hh_slr le_rfl (by linarith) h01 e1
  have b2 := closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h12 e2
  have b3 := closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h23 e3
  have b4 := closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h34 e4
  have b5 := closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h45 e5
  have b6 := closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h56 e6
  have b7 := closedBall_of_eq_bound_mul hh_slr (by linarith) le_rfl h67 e7
  rw [ht0, ht1] at b1; rw [ht1, ht2] at b2; rw [ht2, ht3] at b3; rw [ht3, ht4] at b4
  rw [ht4, ht5] at b5; rw [ht5, ht6] at b6; rw [ht6, ht7] at b7
  let p : Plane := pt (109 / 200) (71 / 250)
  have hp_mem : p ∈ h '' Set.Icc (0 : ℝ) 1 := by
    rw [hh_surj, mem_unitSquare_iff]
    dsimp [p]
    norm_num
  rcases hp_mem with ⟨t, ht, hht⟩
  let out (u v : Plane) : Prop := p ∉ Metric.closedBall (midpoint ℝ u v) (‖v - u‖ / 2)
  have m := @mem_closedBall_midpoint_iff
  have hn1 : out (pt (3 / 4) 0) (pt (1 / 2) (1 / 4)) := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn2 : out (pt (1 / 2) (1 / 4)) corner00 := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn3 : out corner00 (pt (1 / 2) (1 / 4)) := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn4 : out (pt (1 / 2) (1 / 4)) corner01 := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn5 : out corner01 corner11 := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn6 : out corner11 corner10 := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn7 : out corner10 (pt (3 / 4) 0) := by
    dsimp [out, p]; rw [m]; norm_num [norm_sq_eq_coords]
  rcases le_total t t₁ with ht_1 | ht_1
  · exact hn1 (b1 ⟨t, ⟨ht.1, ht_1⟩, hht⟩)
  · rcases le_total t t₂ with ht_2 | ht_2
    · exact hn2 (b2 ⟨t, ⟨ht_1, ht_2⟩, hht⟩)
    · rcases le_total t t₃ with ht_3 | ht_3
      · exact hn3 (b3 ⟨t, ⟨ht_2, ht_3⟩, hht⟩)
      · rcases le_total t t₄ with ht_4 | ht_4
        · exact hn4 (b4 ⟨t, ⟨ht_3, ht_4⟩, hht⟩)
        · rcases le_total t t₅ with ht_5 | ht_5
          · exact hn5 (b5 ⟨t, ⟨ht_4, ht_5⟩, hht⟩)
          · rcases le_total t t₆ with ht_6 | ht_6
            · exact hn6 (b6 ⟨t, ⟨ht_5, ht_6⟩, hht⟩)
            · exact hn7 (b7 ⟨t, ⟨ht_6, ht.2⟩, hht⟩)

private theorem refute_equality_2c {h : ℝ → Plane}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh_surj : h '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hh_slr : squareLinearRatio h ≤ ENNReal.ofReal (29 / 8))
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ℝ}
    (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) (h67 : t₆ < t₇) (h7 : t₇ ≤ 1)
    (ht0 : h t₀ = pt (3 / 4) 0) (ht1 : h t₁ = pt (1 / 2) (1 / 4))
    (ht2 : h t₂ = corner00) (ht3 : h t₃ = corner01)
    (ht4 : h t₄ = corner11) (ht5 : h t₅ = pt (1 / 2) (1 / 4))
    (ht6 : h t₆ = corner10) (ht7 : h t₇ = pt (3 / 4) 0) :
    False := by
  have hsum : ‖h t₁ - h t₀‖ ^ 2 + ‖h t₂ - h t₁‖ ^ 2 + ‖h t₃ - h t₂‖ ^ 2 +
      ‖h t₄ - h t₃‖ ^ 2 + ‖h t₅ - h t₄‖ ^ 2 + ‖h t₆ - h t₅‖ ^ 2 +
      ‖h t₇ - h t₆‖ ^ 2 = 29 / 8 := by
    rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    norm_num [norm_sq_eq_coords]
  obtain ⟨rfl, rfl, e1, e2, e3, e4, e5, e6, e7⟩ :=
    chain8_eq_links hh_slr h0 h01 h12 h23 h34 h45 h56 h67 h7 hsum
  let disk (u v : Plane) : Set Plane := Metric.closedBall (midpoint ℝ u v) (‖v - u‖ / 2)
  let E₀ : Plane := pt (3 / 4) 0
  let G₀ : Plane := pt (1 / 2) (1 / 4)
  let M₀ : Plane := pt (1 / 2) 0
  have b1 : h '' Set.Icc 0 t₁ ⊆ disk E₀ G₀ := by
    simpa [disk, E₀, G₀, ht0, ht1] using
      closedBall_of_eq_bound_mul hh_slr le_rfl (by linarith) h01 e1
  have b3 : h '' Set.Icc t₂ t₃ ⊆ disk corner00 corner01 := by
    simpa [disk, ht2, ht3] using
      closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h23 e3
  have b4 : h '' Set.Icc t₃ t₄ ⊆ disk corner01 corner11 := by
    simpa [disk, ht3, ht4] using
      closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h34 e4
  have b5 : h '' Set.Icc t₄ t₅ ⊆ disk corner11 G₀ := by
    simpa [disk, G₀, ht4, ht5] using
      closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h45 e5
  have b6 : h '' Set.Icc t₅ t₆ ⊆ disk G₀ corner10 := by
    simpa [disk, G₀, ht5, ht6] using
      closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) h56 e6
  have b7 : h '' Set.Icc t₆ 1 ⊆ disk corner10 E₀ := by
    simpa [disk, E₀, ht6, ht7] using closedBall_of_eq_bound_mul hh_slr (by linarith) le_rfl h67 e7
  let T : Set ℝ := Set.Icc 0 t₁ ∪ Set.Icc t₂ 1
  let B : Set Plane :=
    disk E₀ G₀ ∪ disk corner00 corner01 ∪ disk corner01 corner11 ∪
      disk corner11 G₀ ∪ disk G₀ corner10 ∪ disk corner10 E₀
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc t₁ t₂ ∪ T := by
    intro s hs
    rcases le_total s t₁ with hs1 | hs1
    · exact Or.inr (Or.inl ⟨hs.1, hs1⟩)
    · rcases le_total s t₂ with hs2 | hs2
      · exact Or.inl ⟨hs1, hs2⟩
      · exact Or.inr (Or.inr ⟨hs2, hs.2⟩)
  have hTB : h '' T ⊆ B := by
    rintro _ ⟨s, hs | hs, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (b1 ⟨s, hs, rfl⟩)))))
    · rcases le_total s t₃ with hs3 | hs3
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (b3 ⟨s, ⟨hs.1, hs3⟩, rfl⟩)))))
      · rcases le_total s t₄ with hs4 | hs4
        · exact Or.inl (Or.inl (Or.inl (Or.inr (b4 ⟨s, ⟨hs3, hs4⟩, rfl⟩))))
        · rcases le_total s t₅ with hs5 | hs5
          · exact Or.inl (Or.inl (Or.inr (b5 ⟨s, ⟨hs4, hs5⟩, rfl⟩)))
          · rcases le_total s t₆ with hs6 | hs6
            · exact Or.inl (Or.inr (b6 ⟨s, ⟨hs5, hs6⟩, rfl⟩))
            · exact Or.inr (b7 ⟨s, ⟨hs6, hs.2⟩, rfl⟩)
  have hM₀_mem : M₀ ∈ h '' Set.Icc t₁ t₂ := by
    refine mem_image_of_compl_subset hh_cont hh_surj isClosed_Icc
      (fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) hcov hTB fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨pt (1 / 2 - δ) 0, ?_, ?_, ?_⟩
    · rw [mem_unitSquare_iff]
      simp only [pt_apply_zero, pt_apply_one, Set.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
    · rintro (((((h_in | h_in) | h_in) | h_in) | h_in) | h_in) <;>
      · dsimp [disk, E₀, G₀] at h_in
        rw [mem_closedBall_midpoint_iff] at h_in
        norm_num [norm_sq_eq_coords] at h_in
        nlinarith only [h_in, hδ_pos, hδ_le]
    · rw [← sq_lt_sq₀ dist_nonneg hε.le]
      dsimp [M₀]
      rw [dist_sq_pt]
      nlinarith only [hδ_pos, hδ_lt, hε]
  rcases hM₀_mem with ⟨α, hα, hhα⟩
  have ht₁_lt_α : t₁ < α := lt_of_le_of_ne hα.1 fun hEq ↦ by
    have h1 := congr_arg (fun q : Plane ↦ q 1) (ht1.symm.trans (hEq ▸ hhα))
    dsimp [M₀] at h1
    norm_num at h1
  have hα_lt_t₂ : α < t₂ := lt_of_le_of_ne hα.2 fun hEq ↦ by
    have h0' := congr_arg (fun q : Plane ↦ q 0) ((hEq ▸ hhα).symm.trans ht2)
    dsimp [M₀] at h0'
    norm_num at h0'
  have hmax_12 := max_endpoints_of_eq_bound_mul hh_slr (by linarith) (by linarith) h12 e2
  have hsph : h α ∈ Metric.sphere (midpoint ℝ (h t₁) (h t₂)) (‖h t₂ - h t₁‖ / 2) := by
    rw [mem_sphere_midpoint_iff, hhα, ht1, ht2]
    dsimp [M₀]
    norm_num [norm_sq_eq_coords]
  obtain ⟨hslr_1α, hslr_α2⟩ := eq_endpoint_slr_of_mem_sphere hmax_12 ⟨ht₁_lt_α, hα_lt_t₂⟩ hsph
  have heq_12 : ‖h t₂ - h t₁‖ ^ 2 / (t₂ - t₁) = 29 / 8 :=
    (div_eq_iff (sub_pos.mpr h12).ne').mpr e2
  have b2a : h '' Set.Icc t₁ α ⊆ disk G₀ M₀ := by
    have he2a := (div_eq_iff (sub_pos.mpr ht₁_lt_α).ne').mp (hslr_1α.trans heq_12)
    simpa [disk, G₀, M₀, ht1, hhα] using
      closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) ht₁_lt_α he2a
  have b2b : h '' Set.Icc α t₂ ⊆ disk M₀ corner00 := by
    have he2b := (div_eq_iff (sub_pos.mpr hα_lt_t₂).ne').mp (hslr_α2.trans heq_12)
    simpa [disk, M₀, hhα, ht2] using
      closedBall_of_eq_bound_mul hh_slr (by linarith) (by linarith) hα_lt_t₂ he2b
  let p : Plane := pt (9 / 20) (1 / 4)
  have hp_mem : p ∈ h '' Set.Icc (0 : ℝ) 1 := by
    rw [hh_surj, mem_unitSquare_iff]
    dsimp [p]
    norm_num
  rcases hp_mem with ⟨t, ht, hht⟩
  have m := @mem_closedBall_midpoint_iff
  have hn1 : p ∉ disk E₀ G₀ := by
    dsimp [disk, p, E₀, G₀]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn2a : p ∉ disk G₀ M₀ := by
    dsimp [disk, p, G₀, M₀]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn2b : p ∉ disk M₀ corner00 := by
    dsimp [disk, p, M₀]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn3 : p ∉ disk corner00 corner01 := by
    dsimp [disk, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn4 : p ∉ disk corner01 corner11 := by
    dsimp [disk, p]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn5 : p ∉ disk corner11 G₀ := by
    dsimp [disk, p, G₀]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn6 : p ∉ disk G₀ corner10 := by
    dsimp [disk, p, G₀]; rw [m]; norm_num [norm_sq_eq_coords]
  have hn7 : p ∉ disk corner10 E₀ := by
    dsimp [disk, p, E₀]; rw [m]; norm_num [norm_sq_eq_coords]
  rcases le_total t t₁ with ht_1 | ht_1
  · exact hn1 (b1 ⟨t, ⟨ht.1, ht_1⟩, hht⟩)
  · rcases le_total t α with ht_α | ht_α
    · exact hn2a (b2a ⟨t, ⟨ht_1, ht_α⟩, hht⟩)
    · rcases le_total t t₂ with ht_2 | ht_2
      · exact hn2b (b2b ⟨t, ⟨ht_α, ht_2⟩, hht⟩)
      · rcases le_total t t₃ with ht_3 | ht_3
        · exact hn3 (b3 ⟨t, ⟨ht_2, ht_3⟩, hht⟩)
        · rcases le_total t t₄ with ht_4 | ht_4
          · exact hn4 (b4 ⟨t, ⟨ht_3, ht_4⟩, hht⟩)
          · rcases le_total t t₅ with ht_5 | ht_5
            · exact hn5 (b5 ⟨t, ⟨ht_4, ht_5⟩, hht⟩)
            · rcases le_total t t₆ with ht_6 | ht_6
              · exact hn6 (b6 ⟨t, ⟨ht_5, ht_6⟩, hht⟩)
              · exact hn7 (b7 ⟨t, ⟨ht_6, ht.2⟩, hht⟩)

/-! ### Passage-moment localization, midline intersection, and 12-case elimination -/

private theorem outer_moments_of_bottomSide {g : ℝ → Plane} {E : Plane}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hg_slr : squareLinearRatio g ≤ ENNReal.ofReal (29 / 8))
    (hAB : firstMoment g corner00 < firstMoment g corner01)
    (hBC : firstMoment g corner01 < firstMoment g corner11)
    (hCD : firstMoment g corner11 < firstMoment g corner10)
    (hE_bot : E ∈ bottomSide) (hE_ne_A : E ≠ corner00) (hE_ne_D : E ≠ corner10)
    (hEB : firstMoment g E < firstMoment g corner01)
    (hCE : firstMoment g corner11 < lastMoment g E) :
    firstMoment g E < firstMoment g corner00 ∧ firstMoment g corner10 < lastMoment g E := by
  have hA_im := mem_image_of_mem_vertices hg_surj (by simp : corner00 ∈ unitSquareVertices)
  have hB_im := mem_image_of_mem_vertices hg_surj (by simp : corner01 ∈ unitSquareVertices)
  have hC_im := mem_image_of_mem_vertices hg_surj (by simp : corner11 ∈ unitSquareVertices)
  have hD_im := mem_image_of_mem_vertices hg_surj (by simp : corner10 ∈ unitSquareVertices)
  rw [mem_bottomSide_iff] at hE_bot
  have hE_im : E ∈ g '' Set.Icc (0 : ℝ) 1 := by rw [hg_surj]; exact hE_bot.1
  let x : ℝ := 1 / 2 - E 0
  have hE_pt : E = pt (1 / 2 - x) 0 := plane_ext (by simp [x]) (by simp [hE_bot.2])
  have h0A := (firstMoment_mem_Icc hg hA_im).1
  have h0E := (firstMoment_mem_Icc hg hE_im).1
  have hD1 := (firstMoment_mem_Icc hg hD_im).2
  have hEl1 := (lastMoment_mem_Icc hg hE_im).2
  have hAg := apply_firstMoment hg hA_im; have hBg := apply_firstMoment hg hB_im
  have hCg := apply_firstMoment hg hC_im; have hDg := apply_firstMoment hg hD_im
  have hEg := apply_firstMoment hg hE_im; have hEl := apply_lastMoment hg hE_im
  have hne_EA := firstMoment_ne_of_ne hg hE_im hA_im hE_ne_A
  have hne_DE := firstMoment_ne_lastMoment_of_ne hg hD_im hE_im hE_ne_D.symm
  rcases lt_or_gt_of_ne hne_EA with hEA | hAE
  · rcases lt_or_gt_of_ne hne_DE with hDE | hED
    · exact ⟨hEA, hDE⟩
    · exfalso
      have hc := chain6_le hg_slr h0E hEA hAB hBC hCE hED hD1
      rw [hEg, hAg, hBg, hCg, hEl, hDg, hE_pt] at hc
      norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, sq_nonneg (x + 1 / 6)]
  · exfalso
    rcases lt_or_gt_of_ne hne_DE with hDE | hED
    · have hc := chain6_le hg_slr h0A hAE hEB hBC hCD hDE hEl1
      rw [hAg, hEg, hBg, hCg, hDg, hEl, hE_pt] at hc
      norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, sq_nonneg (x - 1 / 6)]
    · have hc := chain6_le hg_slr h0A hAE hEB hBC hCE hED hD1
      rw [hAg, hEg, hBg, hCg, hEl, hDg, hE_pt] at hc
      norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, sq_nonneg x]

private theorem exists_midline_intersection {g : ℝ → Plane}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hg_slr : squareLinearRatio g ≤ ENNReal.ofReal (29 / 8))
    {x t_E1 t_A t_B t_C t_D t_E2 : ℝ}
    (h0 : 0 ≤ t_E1) (hEA : t_E1 < t_A) (hAB : t_A < t_B) (hBC : t_B < t_C)
    (hCD : t_C < t_D) (hDE : t_D < t_E2) (h1 : t_E2 ≤ 1)
    (hgE1 : g t_E1 = pt (1 / 2 - x) 0)
    (hgA : g t_A = corner00) (hgB : g t_B = corner01)
    (hgC : g t_C = corner11) (hgD : g t_D = corner10)
    (hgE2 : g t_E2 = pt (1 / 2 - x) 0) :
    ∃ y ∈ Set.Ioo (0 : ℝ) 1,
      pt (1 / 2) y ∈ g '' Set.Icc t_A t_D ∧
        (pt (1 / 2) y ∈ g '' Set.Icc 0 t_A ∨ pt (1 / 2) y ∈ g '' Set.Icc t_D 1) := by
  let K₁ : Set Plane := g '' Set.Icc t_A t_D
  let K₂ : Set Plane := g '' Set.Icc 0 t_A ∪ g '' Set.Icc t_D 1
  have hK₁_closed : IsClosed K₁ :=
    (isCompact_Icc.image_of_continuousOn
      (hg.mono fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isClosed
  have hK₂_closed : IsClosed K₂ :=
    (isCompact_Icc.image_of_continuousOn
      (hg.mono fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩)).isClosed.union
    (isCompact_Icc.image_of_continuousOn
      (hg.mono fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩)).isClosed
  have hM₀_not_K₁ : pt (1 / 2) 0 ∉ K₁ := by
    rintro ⟨t, ht, hgt⟩
    have hne_0 : ∀ {s : ℝ} {V : Plane}, g s = V → V 0 ≠ 1 / 2 → t ≠ s := by
      intro s V hgs hV0 hts
      have hEq : V = pt (1 / 2) 0 := hgs.symm.trans (hts ▸ hgt)
      rw [hEq, pt_apply_zero] at hV0
      exact hV0 rfl
    have ht_ne_A : t ≠ t_A := hne_0 hgA (by rw [corner00_apply_zero]; norm_num)
    have ht_ne_B : t ≠ t_B := hne_0 hgB (by rw [corner01_apply_zero]; norm_num)
    have ht_ne_C : t ≠ t_C := hne_0 hgC (by rw [corner11_apply_zero]; norm_num)
    have ht_ne_D : t ≠ t_D := hne_0 hgD (by rw [corner10_apply_zero]; norm_num)
    have htA : t_A < t := lt_of_le_of_ne ht.1 ht_ne_A.symm
    have htD : t < t_D := lt_of_le_of_ne ht.2 ht_ne_D
    rcases lt_or_gt_of_ne ht_ne_B with htB | hBt
    · have hc := chain7_le hg_slr h0 hEA htA htB hBC hCD hDE h1
      rw [hgE1, hgA, hgt, hgB, hgC, hgD, hgE2] at hc
      norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, sq_nonneg x]
    · rcases lt_or_gt_of_ne ht_ne_C with htC | hCt
      · have hc := chain7_le hg_slr h0 hEA hAB hBt htC hCD hDE h1
        rw [hgE1, hgA, hgB, hgt, hgC, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x]
      · have hc := chain7_le hg_slr h0 hEA hAB hBC hCt htD hDE h1
        rw [hgE1, hgA, hgB, hgC, hgt, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x]
  have hM₁_not_K₂ : pt (1 / 2) 1 ∉ K₂ := by
    have hne_1 : ∀ {t s : ℝ} {V : Plane}, g t = pt (1 / 2) 1 → g s = V → V 1 = 0 → t ≠ s := by
      intro t s V hgt hgs hV1 hts
      have hEq : V = pt (1 / 2) 1 := hgs.symm.trans (hts ▸ hgt)
      rw [hEq, pt_apply_one] at hV1
      norm_num at hV1
    rintro (⟨t, ht, hgt⟩ | ⟨t, ht, hgt⟩)
    · have htA : t < t_A := lt_of_le_of_ne ht.2 (hne_1 hgt hgA corner00_apply_one)
      rcases lt_or_gt_of_ne (hne_1 hgt hgE1 (pt_apply_one _ _)) with htE | hEt
      · have hc := chain7_le hg_slr ht.1 htE hEA hAB hBC hCD hDE h1
        rw [hgt, hgE1, hgA, hgB, hgC, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x]
      · have hc := chain7_le hg_slr h0 hEt htA hAB hBC hCD hDE h1
        rw [hgE1, hgt, hgA, hgB, hgC, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x, sq_nonneg (1 / 2 + x)]
    · have hDt : t_D < t := lt_of_le_of_ne ht.1 (hne_1 hgt hgD corner10_apply_one).symm
      rcases lt_or_gt_of_ne (hne_1 hgt hgE2 (pt_apply_one _ _)) with htE | hEt
      · have hc := chain7_le hg_slr h0 hEA hAB hBC hCD hDt htE h1
        rw [hgE1, hgA, hgB, hgC, hgD, hgt, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x, sq_nonneg (1 / 2 - x)]
      · have hc := chain7_le hg_slr h0 hEA hAB hBC hCD hDE hEt ht.2
        rw [hgE1, hgA, hgB, hgC, hgD, hgE2, hgt] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x]
  let μ : ℝ → Plane := fun y ↦ pt (1 / 2) y
  have hmid_cov : ∀ y ∈ Set.Icc (0 : ℝ) 1, μ y ∈ K₁ ∪ K₂ := by
    intro y hy
    have hmem : μ y ∈ g '' Set.Icc (0 : ℝ) 1 := by
      rw [hg_surj, mem_unitSquare_iff]
      dsimp [μ]
      rw [pt_apply_zero, pt_apply_one]
      exact ⟨by norm_num, hy⟩
    rcases hmem with ⟨s, hs, hgs⟩
    rcases le_total s t_A with hsA | hsA
    · exact Or.inr (Or.inl ⟨s, ⟨hs.1, hsA⟩, hgs⟩)
    · rcases le_total s t_D with hsD | hsD
      · exact Or.inl ⟨s, ⟨hsA, hsD⟩, hgs⟩
      · exact Or.inr (Or.inr ⟨s, ⟨hsD, hs.2⟩, hgs⟩)
  have hex : ∃ y ∈ Set.Icc (0 : ℝ) 1, μ y ∈ K₁ ∧ μ y ∈ K₂ := by
    by_contra! hdisj
    let U₁ : Set ℝ := (μ ⁻¹' K₁)ᶜ
    let U₂ : Set ℝ := (μ ⁻¹' K₂)ᶜ
    have hU₁ : IsOpen U₁ := (hK₁_closed.preimage continuous_midline).isOpen_compl
    have hU₂ : IsOpen U₂ := (hK₂_closed.preimage continuous_midline).isOpen_compl
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun y hy ↦
      by_cases (fun h1 : μ y ∈ K₁ ↦ Or.inr (hdisj y hy h1)) Or.inl
    have hne₁ : (Set.Icc (0 : ℝ) 1 ∩ U₁).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, hM₀_not_K₁⟩
    have hne₂ : (Set.Icc (0 : ℝ) 1 ∩ U₂).Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hM₁_not_K₂⟩
    obtain ⟨y, hy, hy₁, hy₂⟩ := isPreconnected_Icc U₁ U₂ hU₁ hU₂ hsub hne₁ hne₂
    exact (hmid_cov y hy).elim hy₁ hy₂
  obtain ⟨y, hy, hy₁, hy₂⟩ := hex
  have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun hEq ↦ by
    have h0' : μ 0 ∉ K₁ := hM₀_not_K₁
    rw [hEq] at h0'
    exact h0' hy₁
  have hy1 : y < 1 := lt_of_le_of_ne hy.2 fun hEq ↦ by
    have h1' : μ 1 ∉ K₂ := hM₁_not_K₂
    rw [← hEq] at h1'
    exact h1' hy₂
  exact ⟨y, ⟨hy0, hy1⟩, hy₁, hy₂⟩

private theorem refute_branch_left {g : ℝ → Plane}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hg_slr : squareLinearRatio g ≤ ENNReal.ofReal (29 / 8))
    {x y t_E1 t_A t_B t_C t_D t_E2 : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1)
    (h0 : 0 ≤ t_E1) (hEA : t_E1 < t_A) (hAB : t_A < t_B) (hBC : t_B < t_C)
    (hCD : t_C < t_D) (hDE : t_D < t_E2) (h1 : t_E2 ≤ 1)
    (hgE1 : g t_E1 = pt (1 / 2 - x) 0)
    (hgA : g t_A = corner00) (hgB : g t_B = corner01)
    (hgC : g t_C = corner11) (hgD : g t_D = corner10)
    (hgE2 : g t_E2 = pt (1 / 2 - x) 0)
    (hG_mid : pt (1 / 2) y ∈ g '' Set.Icc t_A t_D)
    (hG_left : pt (1 / 2) y ∈ g '' Set.Icc 0 t_A) :
    False := by
  let G : Plane := pt (1 / 2) y
  rcases hG_left with ⟨t₁, ht₁, hgt₁⟩
  rcases hG_mid with ⟨t₂, ht₂, hgt₂⟩
  have hne_y : ∀ {u s : ℝ} {V : Plane}, g u = G → g s = V → (V 1 = 0 ∨ V 1 = 1) → u ≠ s := by
    intro u s V hgu hgs hV1 hus
    have hEq : V = pt (1 / 2) y := hgs.symm.trans (hus ▸ hgu)
    have h1' : V 1 = y := by rw [hEq, pt_apply_one]
    rcases hV1 with h0' | h1'' <;> linarith
  have ht₁_lt_A : t₁ < t_A := lt_of_le_of_ne ht₁.2 (hne_y hgt₁ hgA (Or.inl corner00_apply_one))
  have ht₁_ne_E1 : t₁ ≠ t_E1 := hne_y hgt₁ hgE1 (Or.inl (pt_apply_one _ _))
  have ht₂_gt_A : t_A < t₂ :=
    lt_of_le_of_ne ht₂.1 (hne_y hgt₂ hgA (Or.inl corner00_apply_one)).symm
  have ht₂_lt_D : t₂ < t_D := lt_of_le_of_ne ht₂.2 (hne_y hgt₂ hgD (Or.inl corner10_apply_one))
  have ht₂_ne_B : t₂ ≠ t_B := hne_y hgt₂ hgB (Or.inr corner01_apply_one)
  have ht₂_ne_C : t₂ ≠ t_C := hne_y hgt₂ hgC (Or.inr corner11_apply_one)
  rcases lt_or_gt_of_ne ht₁_ne_E1 with ht₁E | hEt₁
  · -- Case 1: `t₁ < t_E1` (subcases 1a, 1b, 1c)
    rcases lt_or_gt_of_ne ht₂_ne_B with ht₂B | hBt₂
    · have hc := chain8_le hg_slr ht₁.1 ht₁E hEA ht₂_gt_A ht₂B hBC hCD hDE h1
      rw [hgt₁, hgE1, hgA, hgt₂, hgB, hgC, hgD, hgE2] at hc
      norm_num [norm_sq_eq_coords] at hc
      nlinarith only [hc, sq_nonneg x, sq_nonneg (y - 1 / 3)]
    · rcases lt_or_gt_of_ne ht₂_ne_C with ht₂C | hCt₂
      · have hc := chain8_le hg_slr ht₁.1 ht₁E hEA hAB hBt₂ ht₂C hCD hDE h1
        rw [hgt₁, hgE1, hgA, hgB, hgt₂, hgC, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x, sq_nonneg (y - 2 / 3)]
      · have hc := chain8_le hg_slr ht₁.1 ht₁E hEA hAB hBC hCt₂ ht₂_lt_D hDE h1
        rw [hgt₁, hgE1, hgA, hgB, hgC, hgt₂, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg x, sq_nonneg (y - 1 / 3)]
  · -- Case 2: `t_E1 < t₁ < t_A` (subcases 2a, 2b, 2c)
    rcases lt_or_gt_of_ne ht₂_ne_B with ht₂B | hBt₂
    · -- Subcase 2a (`t_A < t₂ < t_B`): forces `x = -1/4, y = 1/4`, refuted by `refute_equality_2a`
      have hc := chain8_le hg_slr h0 hEt₁ ht₁_lt_A ht₂_gt_A ht₂B hBC hCD hDE h1
      rw [hgE1, hgt₁, hgA, hgt₂, hgB, hgC, hgD, hgE2] at hc
      norm_num [norm_sq_eq_coords] at hc
      have hx_eq : x = -1 / 4 := by
        nlinarith only [hc, sq_nonneg (x + 1 / 4), sq_nonneg (y - 1 / 4)]
      have hy_eq : y = 1 / 4 := by
        nlinarith only [hc, sq_nonneg (x + 1 / 4), sq_nonneg (y - 1 / 4)]
      have hE_val : pt (1 / 2 - x) 0 = pt (3 / 4) 0 := by rw [hx_eq]; norm_num
      have hG_val : pt (1 / 2) y = pt (1 / 2) (1 / 4) := by rw [hy_eq]
      exact refute_equality_2a hg_surj hg_slr h0 hEt₁ ht₁_lt_A ht₂_gt_A ht₂B hBC hCD hDE h1
        (hgE1.trans hE_val) (hgt₁.trans hG_val) hgA (hgt₂.trans hG_val) hgB hgC hgD
        (hgE2.trans hE_val)
    · rcases lt_or_gt_of_ne ht₂_ne_C with ht₂C | hCt₂
      · -- Subcase 2b (`t_B < t₂ < t_C`): minimum `31 / 8 > 29 / 8`
        have hc := chain8_le hg_slr h0 hEt₁ ht₁_lt_A hAB hBt₂ ht₂C hCD hDE h1
        rw [hgE1, hgt₁, hgA, hgB, hgt₂, hgC, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        nlinarith only [hc, sq_nonneg (x + 1 / 4), sq_nonneg (y - 1 / 2)]
      · -- Subcase 2c (`t_C < t₂ < t_D`): forces `x = -1/4, y = 1/4`, refuted by 2c disk helper
        have hc := chain8_le hg_slr h0 hEt₁ ht₁_lt_A hAB hBC hCt₂ ht₂_lt_D hDE h1
        rw [hgE1, hgt₁, hgA, hgB, hgC, hgt₂, hgD, hgE2] at hc
        norm_num [norm_sq_eq_coords] at hc
        have hx_eq : x = -1 / 4 := by
          nlinarith only [hc, sq_nonneg (x + 1 / 4), sq_nonneg (y - 1 / 4)]
        have hy_eq : y = 1 / 4 := by
          nlinarith only [hc, sq_nonneg (x + 1 / 4), sq_nonneg (y - 1 / 4)]
        have hE_val : pt (1 / 2 - x) 0 = pt (3 / 4) 0 := by rw [hx_eq]; norm_num
        have hG_val : pt (1 / 2) y = pt (1 / 2) (1 / 4) := by rw [hy_eq]
        exact refute_equality_2c hg hg_surj hg_slr h0 hEt₁ ht₁_lt_A hAB hBC hCt₂ ht₂_lt_D hDE h1
          (hgE1.trans hE_val) (hgt₁.trans hG_val) hgA hgB hgC (hgt₂.trans hG_val) hgD
          (hgE2.trans hE_val)

private theorem refute_branch_right {g : ℝ → Plane}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_surj : g '' Set.Icc (0 : ℝ) 1 = unitSquare)
    (hg_slr : squareLinearRatio g ≤ ENNReal.ofReal (29 / 8))
    {x y t_E1 t_A t_B t_C t_D t_E2 : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1)
    (h0 : 0 ≤ t_E1) (hEA : t_E1 < t_A) (hAB : t_A < t_B) (hBC : t_B < t_C)
    (hCD : t_C < t_D) (hDE : t_D < t_E2) (h1 : t_E2 ≤ 1)
    (hgE1 : g t_E1 = pt (1 / 2 - x) 0)
    (hgA : g t_A = corner00) (hgB : g t_B = corner01)
    (hgC : g t_C = corner11) (hgD : g t_D = corner10)
    (hgE2 : g t_E2 = pt (1 / 2 - x) 0)
    (hG_mid : pt (1 / 2) y ∈ g '' Set.Icc t_A t_D)
    (hG_right : pt (1 / 2) y ∈ g '' Set.Icc t_D 1) :
    False := by
  let h := revReflect g
  have hh_E1 : h (1 - t_E2) = pt (1 / 2 - -x) 0 := by
    apply plane_ext
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgE2, pt_apply_zero]
      ring
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgE2, pt_apply_one]
  have hh_A : h (1 - t_D) = corner00 := by
    apply plane_ext <;> simp [h, revReflect, horizReflect, sub_sub_cancel, hgD]
  have hh_B : h (1 - t_C) = corner01 := by
    apply plane_ext <;> simp [h, revReflect, horizReflect, sub_sub_cancel, hgC]
  have hh_C : h (1 - t_B) = corner11 := by
    apply plane_ext <;> simp [h, revReflect, horizReflect, sub_sub_cancel, hgB]
  have hh_D : h (1 - t_A) = corner10 := by
    apply plane_ext <;> simp [h, revReflect, horizReflect, sub_sub_cancel, hgA]
  have hh_E2 : h (1 - t_E1) = pt (1 / 2 - -x) 0 := by
    apply plane_ext
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgE1, pt_apply_zero]
      ring
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgE1, pt_apply_one]
  have hh_mid : pt (1 / 2) y ∈ h '' Set.Icc (1 - t_D) (1 - t_A) := by
    rcases hG_mid with ⟨t₂, ht₂, hgt₂⟩
    refine ⟨1 - t₂, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩, ?_⟩
    apply plane_ext
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgt₂, pt_apply_zero]
      norm_num
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgt₂, pt_apply_one]
  have hh_left : pt (1 / 2) y ∈ h '' Set.Icc 0 (1 - t_D) := by
    rcases hG_right with ⟨t₃, ht₃, hgt₃⟩
    refine ⟨1 - t₃, ⟨by linarith [ht₃.2], by linarith [ht₃.1]⟩, ?_⟩
    apply plane_ext
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgt₃, pt_apply_zero]
      norm_num
    · simp only [h, revReflect, horizReflect, sub_sub_cancel, hgt₃, pt_apply_one]
  exact refute_branch_left (continuousOn_revReflect hg) (image_revReflect_unitSquare hg_surj)
    (squareLinearRatio_revReflect_le hg_slr) hy0 hy1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hh_E1 hh_A hh_B hh_C hh_D hh_E2
    hh_mid hh_left

/-! ### Main `29 / 8` lower-bound theorems -/

/-- Every continuous mapping of `[0, 1]` onto the unit square `[0, 1]^2` has square-linear ratio
strictly greater than `29 / 8 = 3 + 5 / 8`. -/
theorem twenty_nine_eighths_lt_squareLinearRatio {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) :
    ENNReal.ofReal (29 / 8) < squareLinearRatio f := by
  by_contra! hslr
  have hlt4 : squareLinearRatio f < 4 := by
    refine hslr.trans_lt ?_
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4, ENNReal.ofReal_lt_ofReal_iff] <;> norm_num
  obtain ⟨g, E, hg_cont, hg_surj, hg_slr_eq, hAf_Al, hAl_Bf, hBf_Bl, hBl_Cf, hCf_Cl, hCl_Df,
    hE_bot, hE_ne_A, hE_ne_D, hEB, hCl_El⟩ := exists_standard_peano_reduction hf hsurj hlt4
  have hg_slr : squareLinearRatio g ≤ ENNReal.ofReal (29 / 8) := hg_slr_eq.trans_le hslr
  have hAB : firstMoment g corner00 < firstMoment g corner01 := by linarith
  have hBC : firstMoment g corner01 < firstMoment g corner11 := by linarith
  have hCD : firstMoment g corner11 < firstMoment g corner10 := by linarith
  have hCE : firstMoment g corner11 < lastMoment g E := by linarith
  obtain ⟨hEA, hDE⟩ :=
    outer_moments_of_bottomSide hg_cont hg_surj hg_slr hAB hBC hCD hE_bot hE_ne_A hE_ne_D hEB hCE
  have hA_im := mem_image_of_mem_vertices hg_surj (by simp : corner00 ∈ unitSquareVertices)
  have hB_im := mem_image_of_mem_vertices hg_surj (by simp : corner01 ∈ unitSquareVertices)
  have hC_im := mem_image_of_mem_vertices hg_surj (by simp : corner11 ∈ unitSquareVertices)
  have hD_im := mem_image_of_mem_vertices hg_surj (by simp : corner10 ∈ unitSquareVertices)
  rw [mem_bottomSide_iff] at hE_bot
  have hE_im : E ∈ g '' Set.Icc (0 : ℝ) 1 := by rw [hg_surj]; exact hE_bot.1
  let x : ℝ := 1 / 2 - E 0
  have hE_pt : E = pt (1 / 2 - x) 0 := plane_ext (by simp [x]) (by simp [hE_bot.2])
  have h0E := (firstMoment_mem_Icc hg_cont hE_im).1
  have hEl1 := (lastMoment_mem_Icc hg_cont hE_im).2
  have hgE1 : g (firstMoment g E) = pt (1 / 2 - x) 0 :=
    (apply_firstMoment hg_cont hE_im).trans hE_pt
  have hgE2 : g (lastMoment g E) = pt (1 / 2 - x) 0 :=
    (apply_lastMoment hg_cont hE_im).trans hE_pt
  have hgA := apply_firstMoment hg_cont hA_im
  have hgB := apply_firstMoment hg_cont hB_im
  have hgC := apply_firstMoment hg_cont hC_im
  have hgD := apply_firstMoment hg_cont hD_im
  obtain ⟨y, ⟨hy0, hy1⟩, hG_mid, hG_left | hG_right⟩ :=
    exists_midline_intersection hg_cont hg_surj hg_slr h0E hEA hAB hBC hCD hDE hEl1
      hgE1 hgA hgB hgC hgD hgE2
  · exact refute_branch_left hg_cont hg_surj hg_slr hy0 hy1 h0E hEA hAB hBC hCD hDE hEl1
      hgE1 hgA hgB hgC hgD hgE2 hG_mid hG_left
  · exact refute_branch_right hg_cont hg_surj hg_slr hy0 hy1 h0E hEA hAB hBC hCD hDE hEl1
      hgE1 hgA hgB hgC hgD hgE2 hG_mid hG_right

/-- For every continuous mapping `f : ℝ → Plane` of `[0, 1]` onto `unitSquare`, there exist
parameters `x, y ∈ [0, 1]` such that `(29 / 8 : ℝ) * |x - y| < ‖f x - f y‖ ^ 2`. -/
theorem exists_gt_three_five_eighths_pair {f : ℝ → Plane}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hsurj : f '' Set.Icc (0 : ℝ) 1 = unitSquare) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      (29 / 8 : ℝ) * |x - y| < ‖f x - f y‖ ^ 2 :=
  (ofReal_lt_squareLinearRatio_iff_exists_pair (by norm_num : (0 : ℝ) ≤ 29 / 8)).mp
    (twenty_nine_eighths_lt_squareLinearRatio hf hsurj)

/-- For every continuous surjective mapping `f : unitInterval → Plane` onto `unitSquare`, there
exist `x, y : unitInterval` such that `(29 / 8 : ℝ) * |(x : ℝ) - (y : ℝ)| < ‖f x - f y‖ ^ 2`. -/
theorem exists_gt_three_five_eighths_unitInterval {f : unitInterval → Plane}
    (hf : Continuous f) (hsurj : Set.range f = unitSquare) :
    ∃ x y : unitInterval, (29 / 8 : ℝ) * |(x : ℝ) - (y : ℝ)| < ‖f x - f y‖ ^ 2 := by
  let F : ℝ → Plane := fun t ↦ f (Set.projIcc 0 1 zero_le_one t)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    (hf.comp continuous_projIcc).continuousOn
  have hF_surj : F '' Set.Icc (0 : ℝ) 1 = unitSquare := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      rw [← hsurj]
      exact ⟨Set.projIcc 0 1 zero_le_one t, rfl⟩
    · intro p hp
      rw [← hsurj] at hp
      rcases hp with ⟨u, rfl⟩
      refine ⟨(u : ℝ), u.2, ?_⟩
      dsimp [F]
      rw [Set.projIcc_val]
  obtain ⟨x, hx, y, hy, hlt⟩ := exists_gt_three_five_eighths_pair hF_cont hF_surj
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
  have hFx : F x = f ⟨x, hx⟩ := by dsimp [F]; rw [Set.projIcc_of_mem zero_le_one hx]
  have hFy : F y = f ⟨y, hy⟩ := by dsimp [F]; rw [Set.projIcc_of_mem zero_le_one hy]
  rwa [← hFx, ← hFy]

/-- Non-vacuity witness on `unitInterval`: there exists a continuous surjective Peano curve
`unitInterval → Plane` with range `unitSquare`. -/
theorem exists_unitInterval_peano_curve :
    ∃ f : unitInterval → Plane, Continuous f ∧ Set.range f = unitSquare := by
  obtain ⟨g, hg_cont, hg_surj, _, _⟩ := exists_closed_peano_curve_slr_le_four
  exact ⟨(Set.Icc (0 : ℝ) 1).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg_cont,
    (Set.range_domRestrict g (Set.Icc (0 : ℝ) 1)).trans hg_surj⟩

end Papers.arxiv_2103_02478

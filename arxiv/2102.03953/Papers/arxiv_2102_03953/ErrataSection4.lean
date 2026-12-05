module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryaman Gupta, Simon Rubinstein-Salzedo,
   "Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$", arXiv:2102.03953,
   https://arxiv.org/abs/2102.03953. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_03953.FrameHomotopy
public import TauCeti.Topology.JordanCurve.Interval

/-!
# Section 4 Counterexample for Lemma `` (`arXiv:2102.03953v1`)

Formalization of the obtuse-angle counterexample to Section 4, Lemma 4.13 (``,
`main.tex` lines 356–362) of Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, `CC0 1.0`),
proved under standard Lean axioms.

Lemma `` asserts that $a_2 \circ P \circ \gamma'_{t_2}(\varepsilon) > 0$ for any
target triangle $\triangle$, and its proof claims that
$a_2 \circ P \circ \gamma'_{t_2}(\varepsilon) \le 0$ implies
$\|\gamma(\varepsilon) - o\| < d_{\min}$. Both assertions fail for obtuse angles
$\theta \in (\pi / 2, \pi)$. The explicit 4-segment planar Jordan curve `obtuseCornerParam` with
vertices $(0, 0)$, $(1, 0)$, $(-1, 10)$, $(-1, -1)$ at parameters $0, 1/8, 1/4, 3/4, 1$ and
parameters $\theta = 2\pi / 3$, $r = 1$, $\varepsilon = 1/4$, $d_{\min} = 1/2$, $t_2 = 1/16$
satisfies every Section 4 local hypothesis, yet for every aligned frame $A \in SO(2)$ we have
$P(I_{t_2}(\gamma(1/4))) = (40 / \sqrt{3}, -\sqrt{3})$, giving $a_2 = -\sqrt{3} < 0$,
$a_1 = 40 / \sqrt{3} > 1$, and $\|\gamma(1/4) - \gamma(0)\| = \sqrt{101} > 1/2 = d_{\min}$.

## Main declarations

* `Papers.arxiv_2102_03953.obtuseCornerParam`,
  `Papers.arxiv_2102_03953.continuous_obtuseCornerParam`,
  `Papers.arxiv_2102_03953.injOn_obtuseCornerParam`,
  `Papers.arxiv_2102_03953.isJordanCurve_obtuseCornerParam`.
* `Papers.arxiv_2102_03953.thetaLimsup_obtuseCornerParam`,
  `Papers.arxiv_2102_03953.thetaPrimeLiminf_obtuseCornerParam`,
  `Papers.arxiv_2102_03953.thetaSup_obtuseCornerParam_lt`,
  `Papers.arxiv_2102_03953.lt_thetaPrimeInf_obtuseCornerParam`,
  `Papers.arxiv_2102_03953.obtuseCornerParam_closedBall_inter_subset`,
  `Papers.arxiv_2102_03953.infDist_obtuseCornerParam_compl`,
  `Papers.arxiv_2102_03953.obtuseCornerParam_t2_sphere`,
  `Papers.arxiv_2102_03953.obtuseCornerParam_disjoint_triSphere_t2`.
* `Papers.arxiv_2102_03953.obtuseCornerParam_compressMap_eq`,
  `Papers.arxiv_2102_03953.obtuseCornerParam_compressMap_second_neg`,
  `Papers.arxiv_2102_03953.lemma_above_obtuse_counterexample`.

## Source correspondence

* Section 4, Lemma 4.13 (``, `main.tex` lines 356–362): refuted for obtuse angles
  by `obtuseCornerParam_compressMap_second_neg` and `lemma_above_obtuse_counterexample`.

## Formalization Notes

Documents the obtuse-angle failure of Lemma 4.13 (``, `main.tex` lines 356–362) in
`arXiv:2102.03953v1`.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_03953

/-! ### Four-segment planar Jordan curve `obtuseCornerParam` -/

section CurveConstruction

/-- Unit-interval parametrization of the 4-vertex planar polygon with vertices `(0, 0)`,
`(1, 0)`, `(-1, 10)`, and `(-1, -1)` at parameters `0`, `1 / 8`, `1 / 4`, `3 / 4`, and `1`. -/
noncomputable def obtuseCornerParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 8 then !₂[8 * t, 0]
  else if t ≤ 1 / 4 then !₂[3 - 16 * t, 80 * t - 10]
  else if t ≤ 3 / 4 then !₂[-1, 31 / 2 - 22 * t]
  else !₂[4 * t - 4, 4 * t - 4]

/-- Definitional unfolding of `obtuseCornerParam`. -/
theorem obtuseCornerParam_def (t : ℝ) :
    obtuseCornerParam t =
      if t ≤ 1 / 8 then !₂[8 * t, 0]
      else if t ≤ 1 / 4 then !₂[3 - 16 * t, 80 * t - 10]
      else if t ≤ 3 / 4 then !₂[-1, 31 / 2 - 22 * t]
      else !₂[4 * t - 4, 4 * t - 4] := by
  rfl

/-- Evaluation of `obtuseCornerParam` on `(-∞, 1 / 8]`. -/
theorem obtuseCornerParam_of_le_one_eighth {t : ℝ} (ht : t ≤ 1 / 8) :
    obtuseCornerParam t = !₂[8 * t, 0] := by
  rw [obtuseCornerParam, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Evaluation of `obtuseCornerParam` on `(1 / 8, 1 / 4]`. -/
theorem obtuseCornerParam_of_one_eighth_lt_le_one_fourth {t : ℝ} (ht1 : 1 / 8 < t)
    (ht2 : t ≤ 1 / 4) : obtuseCornerParam t = !₂[3 - 16 * t, 80 * t - 10] := by
  rw [obtuseCornerParam, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
    ite_eq_left_iff.mpr fun h ↦ (h ht2).elim]

/-- Evaluation of `obtuseCornerParam` on `(1 / 4, 3 / 4]`. -/
theorem obtuseCornerParam_of_one_fourth_lt_le_three_fourths {t : ℝ} (ht1 : 1 / 4 < t)
    (ht2 : t ≤ 3 / 4) : obtuseCornerParam t = !₂[-1, 31 / 2 - 22 * t] := by
  rw [obtuseCornerParam, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
    ite_eq_left_iff.mpr fun h ↦ (h ht2).elim]

/-- Evaluation of `obtuseCornerParam` on `(3 / 4, ∞)`. -/
theorem obtuseCornerParam_of_three_fourths_lt {t : ℝ} (ht : 3 / 4 < t) :
    obtuseCornerParam t = !₂[4 * t - 4, 4 * t - 4] := by
  rw [obtuseCornerParam, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- Basepoint evaluation `obtuseCornerParam 0 = 0`. -/
@[simp]
theorem obtuseCornerParam_zero : obtuseCornerParam 0 = 0 := by
  rw [obtuseCornerParam_of_le_one_eighth (by norm_num)]
  ext i; fin_cases i <;> simp

/-- Closing endpoint evaluation `obtuseCornerParam 1 = 0`. -/
@[simp]
theorem obtuseCornerParam_one : obtuseCornerParam 1 = 0 := by
  rw [obtuseCornerParam_of_three_fourths_lt (by norm_num)]
  ext i; fin_cases i <;> simp

/-- Evaluation at `t = 1 / 16` gives `(1 / 2, 0)`. -/
theorem obtuseCornerParam_one_sixteenth : obtuseCornerParam (1 / 16) = !₂[1 / 2, 0] := by
  rw [obtuseCornerParam_of_le_one_eighth (by norm_num)]
  ext i; fin_cases i <;> norm_num

/-- Evaluation at `t = 1 / 4` gives `(-1, 10)`. -/
theorem obtuseCornerParam_one_fourth : obtuseCornerParam (1 / 4) = !₂[-1, 10] := by
  rw [obtuseCornerParam_of_one_eighth_lt_le_one_fourth (by norm_num) le_rfl]
  ext i; fin_cases i <;> norm_num

/-- Evaluation at `t = 3 / 4` gives `(-1, -1)`. -/
theorem obtuseCornerParam_three_fourths : obtuseCornerParam (3 / 4) = !₂[-1, -1] := by
  rw [obtuseCornerParam_of_one_fourth_lt_le_three_fourths (by norm_num) le_rfl]
  ext i; fin_cases i <;> norm_num

private lemma continuous_vec2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- `obtuseCornerParam` is continuous on `ℝ`. -/
theorem continuous_obtuseCornerParam : Continuous obtuseCornerParam := by
  have h1 : Continuous (fun t : ℝ ↦ (!₂[8 * t, 0] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 (continuous_const.mul continuous_id) continuous_const
  have h2 : Continuous (fun t : ℝ ↦ (!₂[3 - 16 * t, 80 * t - 10] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 (continuous_const.sub (continuous_const.mul continuous_id))
      ((continuous_const.mul continuous_id).sub continuous_const)
  have h3 : Continuous (fun t : ℝ ↦ (!₂[-1, 31 / 2 - 22 * t] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
  have h4 : Continuous (fun t : ℝ ↦ (!₂[4 * t - 4, 4 * t - 4] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 ((continuous_const.mul continuous_id).sub continuous_const)
      ((continuous_const.mul continuous_id).sub continuous_const)
  have h34 : Continuous (fun t : ℝ ↦
      if t ≤ 3 / 4 then (!₂[-1, 31 / 2 - 22 * t] : EuclideanSpace ℝ (Fin 2))
      else !₂[4 * t - 4, 4 * t - 4]) :=
    Continuous.if_le h3 h4 continuous_id continuous_const fun t ht ↦ by
      ext i; fin_cases i <;> simp <;> linarith
  have h234 : Continuous (fun t : ℝ ↦
      if t ≤ 1 / 4 then (!₂[3 - 16 * t, 80 * t - 10] : EuclideanSpace ℝ (Fin 2))
      else if t ≤ 3 / 4 then !₂[-1, 31 / 2 - 22 * t]
      else !₂[4 * t - 4, 4 * t - 4]) :=
    Continuous.if_le h2 h34 continuous_id continuous_const fun t ht ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith : t ≤ 3 / 4)).elim]
      ext i; fin_cases i <;> simp <;> linarith
  refine Continuous.if_le h1 h234 continuous_id continuous_const fun t ht ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith : t ≤ 1 / 4)).elim]
  ext i; fin_cases i <;> simp <;> linarith

/-- `obtuseCornerParam` is injective on `[0, 1)`. -/
theorem injOn_obtuseCornerParam : Set.InjOn obtuseCornerParam (Set.Ico 0 1) := by
  intro s hs t ht hst
  have hs0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
  have hs1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
  dsimp only [obtuseCornerParam] at hs0 hs1
  split_ifs at hs0 hs1 with h1s h2s h3s h1t h2t h3t h1t' h2t' h3t' h1t'' h2t'' h3t''
    h1t''' h2t''' h3t''' <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs0 hs1 <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

/-- The image `obtuseCornerParam '' [0, 1]` is a planar Jordan curve. -/
theorem isJordanCurve_obtuseCornerParam :
    TauCeti.IsJordanCurve (obtuseCornerParam '' Set.Icc 0 1) :=
  TauCeti.isJordanCurve_image_Icc zero_lt_one continuous_obtuseCornerParam.continuousOn
    (by simp) injOn_obtuseCornerParam

end CurveConstruction

/-! ### Coordinate and angle helpers -/

section AngleHelpers

private lemma inner_vec2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_vec2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma coord_le_norm (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : u i ≤ ‖u‖ :=
  (le_abs_self (u i)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i)

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma arccos_neg_half : Real.arccos (-(1 / 2)) = 2 * Real.pi / 3 := by
  rw [← cos_two_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma angle_neg_one_neg_one_e1 :
    InnerProductGeometry.angle (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] =
      3 * Real.pi / 4 := by
  have hcos : Real.cos (InnerProductGeometry.angle (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2))
      !₂[1, 0]) = Real.cos (3 * Real.pi / 4) := by
    rw [InnerProductGeometry.cos_angle, inner_vec2]
    have hn1 : ‖(!₂[-1, -1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num
    have hn2 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num
    rw [hn1, hn2, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

private lemma obtuseCornerParam_pos_ray_left {t : ℝ} (ht : t ≤ 1 / 8) :
    obtuseCornerParam t = (8 * t) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [obtuseCornerParam_of_le_one_eighth ht]; ext i; fin_cases i <;> simp

private lemma obtuseCornerParam_pos_ray_right {t : ℝ} (ht : 3 / 4 < t) :
    obtuseCornerParam t = (4 - 4 * t) • (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) := by
  rw [obtuseCornerParam_of_three_fourths_lt ht]; ext i; fin_cases i <;> simp

private lemma obtuseCornerParam_cone_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    obtuseCornerParam t ≠ 0 ∧ 0 ≤ obtuseCornerParam t 1 ∧
      0 ≤ 10 * obtuseCornerParam t 0 + obtuseCornerParam t 1 := by
  by_cases hle : t ≤ 1 / 8
  · rw [obtuseCornerParam_of_le_one_eighth hle]
    refine ⟨fun h ↦ ?_, by simp, by simp; linarith [ht.1]⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0; linarith [ht.1]
  · rw [obtuseCornerParam_of_one_eighth_lt_le_one_fourth (lt_of_not_ge hle) ht.2.le]
    refine ⟨fun h ↦ ?_, by simp; linarith [lt_of_not_ge hle], by simp; linarith [ht.2]⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at h1
    linarith [lt_of_not_ge hle]

end AngleHelpers

/-! ### Local angle, ball, and triangle-sphere hypotheses -/

section LocalHypotheses

/-- For every `δ ∈ (0, 1 / 8]`, the upper local angle `thetaSup obtuseCornerParam δ` vanishes. -/
theorem thetaSup_obtuseCornerParam_eq_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    thetaSup obtuseCornerParam δ = 0 := by
  have heq : ∀ x ∈ thetaSet obtuseCornerParam δ, x = 0 := by
    rw [thetaSet_def]
    rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
    dsimp only at hs hs' ⊢
    rw [obtuseCornerParam_zero, obtuseCornerParam_pos_ray_left (hs.2.le.trans hδ),
      obtuseCornerParam_pos_ray_left (hs'.2.le.trans hδ)]
    change InnerProductGeometry.angle
      ((8 * s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0)
      ((8 * s') • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0) = 0
    rw [sub_zero, sub_zero, InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith [hs.1]),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith [hs'.1]),
      InnerProductGeometry.angle_self]
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  rw [thetaSup_def]
  exact le_antisymm (csSup_le (thetaSet_nonempty obtuseCornerParam hδ0) fun x hx ↦ (heq x hx).le)
    (by obtain ⟨x, hx⟩ := thetaSet_nonempty obtuseCornerParam hδ0
        exact (heq x hx).symm.le.trans (le_csSup (thetaSet_bddAbove obtuseCornerParam δ) hx))

/-- The limiting upper angle `thetaLimsup obtuseCornerParam` equals `0`. -/
theorem thetaLimsup_obtuseCornerParam : thetaLimsup obtuseCornerParam = 0 := by
  rw [thetaLimsup_eq_sInf]
  have hne : (thetaSup obtuseCornerParam '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaSup obtuseCornerParam (1 / 8), ⟨1 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddBelow (thetaSup obtuseCornerParam '' Set.Ioo 0 (1 / 2)) :=
    ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; exact thetaSup_nonneg obtuseCornerParam hδ.1⟩
  exact le_antisymm
    ((csInf_le hbdd ⟨1 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩).trans_eq
      (thetaSup_obtuseCornerParam_eq_zero (by norm_num) le_rfl))
    (le_csInf hne fun _ ⟨δ, hδ, h⟩ ↦ h ▸ thetaSup_nonneg obtuseCornerParam hδ.1)

/-- For every `δ ∈ (0, 1 / 8]`, `thetaPrimeInf obtuseCornerParam δ` equals `3 * π / 4`. -/
theorem thetaPrimeInf_obtuseCornerParam_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    thetaPrimeInf obtuseCornerParam δ = 3 * Real.pi / 4 := by
  have heq : ∀ x ∈ thetaPrimeSet obtuseCornerParam δ, x = 3 * Real.pi / 4 := by
    rw [thetaPrimeSet_def]
    rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
    dsimp only at hs hs' ⊢
    rw [obtuseCornerParam_zero,
      obtuseCornerParam_pos_ray_right (by linarith [hs.1] : 3 / 4 < s),
      obtuseCornerParam_pos_ray_left (hs'.2.le.trans hδ)]
    change InnerProductGeometry.angle
      ((4 - 4 * s) • (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) - 0)
      ((8 * s') • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0) = 3 * Real.pi / 4
    rw [sub_zero, sub_zero, InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith [hs.2]),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by linarith [hs'.1]),
      angle_neg_one_neg_one_e1]
  rw [thetaPrimeInf_def]
  exact le_antisymm
    (by obtain ⟨x, hx⟩ := thetaPrimeSet_nonempty obtuseCornerParam hδ0
        exact (csInf_le (thetaPrimeSet_bddBelow obtuseCornerParam δ) hx).trans (heq x hx).le)
    (le_csInf (thetaPrimeSet_nonempty obtuseCornerParam hδ0) fun x hx ↦ (heq x hx).symm.le)

/-- The limiting lower cross-angle `thetaPrimeLiminf obtuseCornerParam` equals `3 * π / 4`. -/
theorem thetaPrimeLiminf_obtuseCornerParam :
    thetaPrimeLiminf obtuseCornerParam = 3 * Real.pi / 4 := by
  rw [thetaPrimeLiminf_eq_sSup]
  have hne : (thetaPrimeInf obtuseCornerParam '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaPrimeInf obtuseCornerParam (1 / 8), ⟨1 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddAbove (thetaPrimeInf obtuseCornerParam '' Set.Ioo 0 (1 / 2)) :=
    ⟨Real.pi, by rintro _ ⟨δ, hδ, rfl⟩; exact thetaPrimeInf_le_pi obtuseCornerParam hδ.1⟩
  refine le_antisymm (csSup_le hne ?_)
    ((thetaPrimeInf_obtuseCornerParam_eq (by norm_num) le_rfl).symm.trans_le
      (le_csSup hbdd ⟨1 / 8, ⟨by norm_num, by norm_num⟩, rfl⟩))
  rintro _ ⟨δ, hδ, rfl⟩
  have hδ'0 : 0 < min δ (1 / 8) := lt_min hδ.1 (by norm_num)
  exact (thetaPrimeInf_anti obtuseCornerParam hδ'0 (min_le_left _ _)).trans_eq
    (thetaPrimeInf_obtuseCornerParam_eq hδ'0 (min_le_right _ _))

/-- Upper local angle strict bound `thetaSup obtuseCornerParam (1 / 4) < 2 * π / 3`. -/
theorem thetaSup_obtuseCornerParam_lt :
    thetaSup obtuseCornerParam (1 / 4) < 2 * Real.pi / 3 := by
  have hle : thetaSup obtuseCornerParam (1 / 4) ≤ Real.arccos (-(1 / 10)) := by
    rw [thetaSup_def]
    refine csSup_le (thetaSet_nonempty obtuseCornerParam (by norm_num)) ?_
    rw [thetaSet_def]
    rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
    dsimp only at hs hs' ⊢
    obtain ⟨hu0, hu1, hu_cone⟩ := obtuseCornerParam_cone_of_mem_Ioo hs
    obtain ⟨hv0, hv1, hv_cone⟩ := obtuseCornerParam_cone_of_mem_Ioo hs'
    set u := obtuseCornerParam s; set v := obtuseCornerParam s'
    have hcos_ge : -(1 / 10 : ℝ) ≤ Real.cos (InnerProductGeometry.angle u v) := by
      rw [InnerProductGeometry.cos_angle, inner_vec2,
        le_div_iff₀ (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0))]
      have hu0_le := coord_le_norm u 0; have hu1_le := coord_le_norm u 1
      have hv0_le := coord_le_norm v 0; have hv1_le := coord_le_norm v 1
      rcases le_total 0 (u 0) with hu_p | hu_n <;> rcases le_total 0 (v 0) with hv_p | hv_n
      · nlinarith [mul_nonneg hu_p hv_p, mul_nonneg hu1 hv1]
      · nlinarith [mul_nonneg hu_p (sub_nonneg.mpr hv1_le),
          mul_nonneg (sub_nonneg.mpr hu0_le) (norm_nonneg v), mul_nonneg hu_p hv_cone,
          mul_nonneg hu1 hv1]
      · nlinarith [mul_nonneg hv_p (sub_nonneg.mpr hu1_le),
          mul_nonneg (sub_nonneg.mpr hv0_le) (norm_nonneg u), mul_nonneg hv_p hu_cone,
          mul_nonneg hu1 hv1]
      · nlinarith [mul_nonneg (neg_nonneg.mpr hu_n) (neg_nonneg.mpr hv_n), mul_nonneg hu1 hv1]
    have hang_eq : ∠ u (obtuseCornerParam 0) v =
        Real.arccos (Real.cos (InnerProductGeometry.angle u v)) := by
      rw [obtuseCornerParam_zero]
      change InnerProductGeometry.angle (u - 0) (v - 0) = _
      rw [sub_zero, sub_zero, Real.arccos_cos (InnerProductGeometry.angle_nonneg u v)
        (InnerProductGeometry.angle_le_pi u v)]
    rw [hang_eq]; exact Real.arccos_le_arccos hcos_ge
  refine hle.trans_lt (by
    rw [← arccos_neg_half]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : -(1 / 2 : ℝ) < -(1 / 10)))

/-- Lower cross-angle strict bound `2 * π / 3 < thetaPrimeInf obtuseCornerParam (1 / 4)`. -/
theorem lt_thetaPrimeInf_obtuseCornerParam :
    2 * Real.pi / 3 < thetaPrimeInf obtuseCornerParam (1 / 4) := by
  have hge : Real.arccos (-(3 / 5)) ≤ thetaPrimeInf obtuseCornerParam (1 / 4) := by
    rw [thetaPrimeInf_def]
    refine le_csInf (thetaPrimeSet_nonempty obtuseCornerParam (by norm_num)) ?_
    rw [thetaPrimeSet_def]
    rintro _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
    dsimp only at hs hs' ⊢
    obtain ⟨hu0, hu1, hu_cone⟩ := obtuseCornerParam_cone_of_mem_Ioo hs'
    set u := obtuseCornerParam s'
    have hang_eq : ∠ (obtuseCornerParam s) (obtuseCornerParam 0) u =
        InnerProductGeometry.angle (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) u := by
      rw [obtuseCornerParam_zero,
        obtuseCornerParam_pos_ray_right (by linarith [hs.1] : 3 / 4 < s)]
      change InnerProductGeometry.angle
        ((4 - 4 * s) • (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) - 0) (u - 0) = _
      rw [sub_zero, sub_zero,
        InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith [hs.2])]
    have hcos_le :
        Real.cos (InnerProductGeometry.angle (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) u) ≤
          -(3 / 5) := by
      rw [InnerProductGeometry.cos_angle, inner_vec2]
      have hn1 : ‖(!₂[-1, -1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num
      rw [hn1, div_le_iff₀ (mul_pos (by positivity) (norm_pos_iff.mpr hu0))]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (3 * Real.sqrt 2 * ‖u‖) ^ 2 ≤ (5 * (u 0 + u 1)) ^ 2 := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hnu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_vec2 u
        nlinarith [mul_nonneg hu1 hu_cone, sq_nonneg (u 0), sq_nonneg (u 1)]
      have hlin : 3 * Real.sqrt 2 * ‖u‖ ≤ 5 * (u 0 + u 1) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2) (norm_nonneg u)]
      linarith
    rw [hang_eq, ← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _)]
    exact Real.arccos_le_arccos hcos_le
  refine lt_of_lt_of_le (by
    rw [← arccos_neg_half]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : -(3 / 5 : ℝ) < -(1 / 2))) hge

/-- Every point on the complement arc `[1 / 4, 3 / 4]` lies at distance at least `1` from the
basepoint `obtuseCornerParam 0`. -/
theorem one_le_norm_obtuseCornerParam_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    1 ≤ ‖obtuseCornerParam s - obtuseCornerParam 0‖ := by
  rw [obtuseCornerParam_zero, sub_zero]
  have hx : obtuseCornerParam s 0 = -1 := by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · rw [obtuseCornerParam_one_fourth]; rfl
    · rw [obtuseCornerParam_of_one_fourth_lt_le_three_fourths hlt hs.2]; rfl
  have hle := PiLp.norm_apply_le (obtuseCornerParam s) (0 : Fin 2)
  rw [hx, Real.norm_eq_abs] at hle; norm_num at hle; exact hle

/-- The closed ball of radius `1 / 2` centered at `obtuseCornerParam 0` meets the curve strictly
inside the cyclic neighborhood `cyclicArc obtuseCornerParam '' (-1 / 4, 1 / 4)`. -/
theorem obtuseCornerParam_closedBall_inter_subset :
    (obtuseCornerParam '' Set.Icc 0 1) ∩ Metric.closedBall (obtuseCornerParam 0) (1 / 2) ⊆
      cyclicArc obtuseCornerParam '' Set.Ioo (-(1 / 4)) (1 / 4) := by
  intro x ⟨hxJ, hxB⟩
  by_contra hnot
  have hdiff : x ∈ (obtuseCornerParam '' Set.Icc 0 1) \
      (cyclicArc obtuseCornerParam '' Set.Ioo (-(1 / 4)) (1 / 4)) := ⟨hxJ, hnot⟩
  rw [image_Icc_diff_cyclicArc_image_Ioo (by norm_num) (by norm_num) (by simp)
    injOn_obtuseCornerParam] at hdiff
  obtain ⟨s, hs, rfl⟩ := hdiff
  have hge := one_le_norm_obtuseCornerParam_of_mem_Icc (by norm_num at hs; exact hs)
  rw [Metric.mem_closedBall, dist_eq_norm] at hxB; linarith

/-- The infimum distance from `obtuseCornerParam 0` to the complement arc `J \ N` equals `1`,
confirming that `dmin = 1 / 2` is the exact half-infimum `(1 / 2) * infDist o (J \ N)`. -/
theorem infDist_obtuseCornerParam_compl :
    Metric.infDist (obtuseCornerParam 0)
      ((obtuseCornerParam '' Set.Icc 0 1) \
        (cyclicArc obtuseCornerParam '' Set.Ioo (-(1 / 4)) (1 / 4))) = 1 := by
  rw [image_Icc_diff_cyclicArc_image_Ioo (by norm_num) (by norm_num) (by simp)
    injOn_obtuseCornerParam]
  have hmem : obtuseCornerParam (31 / 44) ∈
      obtuseCornerParam '' Set.Icc (1 / 4 : ℝ) (1 - 1 / 4) :=
    ⟨31 / 44, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hval : obtuseCornerParam (31 / 44) = !₂[-1, 0] := by
    rw [obtuseCornerParam_of_one_fourth_lt_le_three_fourths (by norm_num) (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have hdist1 : dist (obtuseCornerParam 0) (obtuseCornerParam (31 / 44)) = 1 := by
    rw [dist_eq_norm, obtuseCornerParam_zero, zero_sub, norm_neg, hval]
    have hsq : ‖(!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_vec2]; norm_num
    nlinarith [norm_nonneg (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hmem).trans_eq hdist1) ?_
  refine (Metric.le_infDist ⟨_, hmem⟩).mpr ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [dist_comm, dist_eq_norm]
  exact one_le_norm_obtuseCornerParam_of_mem_Icc (by norm_num at hs; exact hs)

private lemma norm_obtuseCornerParam_one_sixteenth :
    ‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖ = 1 / 2 := by
  rw [obtuseCornerParam_zero, sub_zero, obtuseCornerParam_one_sixteenth]
  have hsq : ‖(!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2) ^ 2 := by
    rw [norm_sq_vec2]; norm_num
  nlinarith [norm_nonneg (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))]

private lemma obtuseCornerParam_one_sixteenth_ne_zero :
    obtuseCornerParam (1 / 16) ≠ obtuseCornerParam 0 := fun h ↦ by
  have hn := norm_obtuseCornerParam_one_sixteenth
  rw [h, sub_self, norm_zero] at hn; norm_num at hn

/-- At `t₂ = 1 / 16`, `‖γ(t₂) - γ(0)‖ = (1 / 2) / 1` and the triangle sphere
`triSphere (γ 0) (γ (1 / 16)) 1 (2 * π / 3)` lies on the sphere of radius `1 / 2` about `γ 0`. -/
theorem obtuseCornerParam_t2_sphere :
    ‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖ = (1 / 2) / 1 ∧
      triSphere (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3) ⊆
        Metric.sphere (obtuseCornerParam 0) (1 / 2) := by
  refine ⟨by rw [norm_obtuseCornerParam_one_sixteenth, div_one], fun q hq ↦ ?_⟩
  rw [triSphere_def, mem_triLocus_iff] at hq
  rw [Metric.mem_sphere, dist_eq_norm, hq.1, norm_obtuseCornerParam_one_sixteenth, one_mul]

/-- The entire curve `obtuseCornerParam '' [0, 1]` is disjoint from the triangle sphere
`triSphere (γ 0) (γ (1 / 16)) 1 (2 * π / 3)`. -/
theorem obtuseCornerParam_disjoint_triSphere_t2 :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      obtuseCornerParam s ∉
        triSphere (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3) := by
  intro s hs hmem
  have hnorm : ‖obtuseCornerParam s‖ = 1 / 2 := by
    have h := obtuseCornerParam_t2_sphere.2 hmem
    rw [Metric.mem_sphere, dist_eq_norm, obtuseCornerParam_zero, sub_zero] at h; exact h
  have hhyp : obtuseCornerParam s ∈
      triHyperplane (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3) :=
    ((mem_triSphere_iff_hyperplane_norm obtuseCornerParam_one_sixteenth_ne_zero zero_lt_one
      (by positivity) (by linarith [Real.pi_pos])).mp hmem).1
  rw [mem_triHyperplane_iff, triCenter_def, obtuseCornerParam_zero,
    obtuseCornerParam_one_sixteenth, cos_two_pi_div_three, zero_add, sub_zero, inner_vec2] at hhyp
  have hq0 : obtuseCornerParam s 0 = -(1 / 4) := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hhyp; linarith
  have hqsq : obtuseCornerParam s 0 ^ 2 + obtuseCornerParam s 1 ^ 2 = 1 / 4 := by
    rw [← norm_sq_vec2, hnorm]; norm_num
  by_cases h1 : s ≤ 1 / 8
  · rw [obtuseCornerParam_of_le_one_eighth h1] at hq0
    simp only [Matrix.cons_val_zero] at hq0; linarith [hs.1]
  · by_cases h2 : s ≤ 1 / 4
    · rw [obtuseCornerParam_of_one_eighth_lt_le_one_fourth (lt_of_not_ge h1) h2] at hq0 hqsq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq0 hqsq
      nlinarith
    · by_cases h3 : s ≤ 3 / 4
      · rw [obtuseCornerParam_of_one_fourth_lt_le_three_fourths (lt_of_not_ge h2) h3] at hq0
        simp only [Matrix.cons_val_zero] at hq0; linarith
      · rw [obtuseCornerParam_of_three_fourths_lt (lt_of_not_ge h3)] at hq0 hqsq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq0 hqsq
        nlinarith

end LocalHypotheses

/-! ### Exact compressed endpoint and counterexample summary -/

section Counterexample

/-- Exact evaluation of the compressed image `P(I_{t₂}(γ(1 / 4))) = (40 / √3, -√3)` for every
`A ∈ SO(2)` aligning `γ(1 / 16) - γ(0)` with `e₂`. -/
theorem obtuseCornerParam_compressMap_eq {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hAu : A.toEuclideanLin
        (‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖⁻¹ •
          (obtuseCornerParam (1 / 16) - obtuseCornerParam 0)) =
      lastBasisVec (le_refl 2)) :
    compressMap (le_refl 2)
      (scaledIsometry A (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3)
        (obtuseCornerParam (1 / 4))) =
      !₂[40 / Real.sqrt 3, -Real.sqrt 3] := by
  have hx_norm : ‖obtuseCornerParam (1 / 4) - obtuseCornerParam 0‖ = Real.sqrt 101 := by
    rw [obtuseCornerParam_zero, sub_zero, obtuseCornerParam_one_fourth,
      ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num
  have hrad : triRadius (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3) =
      Real.sqrt 3 / 4 := by
    rw [triRadius_def, sin_two_pi_div_three, norm_obtuseCornerParam_one_sixteenth]; ring
  have h101 : Real.sqrt 101 ≠ 0 := by positivity
  have hcos_ang : Real.cos (∠ (obtuseCornerParam (1 / 16)) (obtuseCornerParam 0)
      (obtuseCornerParam (1 / 4))) = -(1 / Real.sqrt 101) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub,
      norm_obtuseCornerParam_one_sixteenth, hx_norm, obtuseCornerParam_zero, sub_zero, sub_zero,
      obtuseCornerParam_one_sixteenth, obtuseCornerParam_one_fourth, inner_vec2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [h101]; ring
  have hsin_ang : Real.sin (∠ (obtuseCornerParam (1 / 16)) (obtuseCornerParam 0)
      (obtuseCornerParam (1 / 4))) = 10 / Real.sqrt 101 := by
    have hsin_nonneg : 0 ≤ Real.sin (∠ (obtuseCornerParam (1 / 16)) (obtuseCornerParam 0)
        (obtuseCornerParam (1 / 4))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
        (EuclideanGeometry.angle_le_pi _ _ _)
    have hsq : Real.sin (∠ (obtuseCornerParam (1 / 16)) (obtuseCornerParam 0)
        (obtuseCornerParam (1 / 4))) ^ 2 = (10 / Real.sqrt 101) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq
        (∠ (obtuseCornerParam (1 / 16)) (obtuseCornerParam 0) (obtuseCornerParam (1 / 4)))
      have h101sq : Real.sqrt 101 ^ 2 = 101 := Real.sq_sqrt (by norm_num)
      rw [hcos_ang, neg_sq, div_pow, one_pow, h101sq] at hsc
      rw [div_pow, h101sq]; linarith
    nlinarith [show (0 : ℝ) ≤ 10 / Real.sqrt 101 by positivity]
  rw [compressMap_scaledIsometry_eq (le_refl 2) obtuseCornerParam_one_sixteenth_ne_zero
    zero_lt_one (by positivity) (by linarith [Real.pi_pos]) hA hAu (obtuseCornerParam (1 / 4)),
    hx_norm, hrad, hsin_ang, hcos_ang, cos_two_pi_div_three, sin_two_pi_div_three]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  ext i; fin_cases i
  · change (Real.sqrt 101 / (Real.sqrt 3 / 4)) * (10 / Real.sqrt 101) = 40 / Real.sqrt 3
    field_simp [h3, h101]; ring
  · change (Real.sqrt 101 / (Real.sqrt 3 / 4)) * -(1 / Real.sqrt 101) -
      -(1 / 2) / (Real.sqrt 3 / 2) = -Real.sqrt 3
    field_simp [h3, h101]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The second coordinate of `P(I_{t₂}(γ(1 / 4)))` is strictly negative for every aligned frame
`A ∈ SO(2)`. -/
theorem obtuseCornerParam_compressMap_second_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hAu : A.toEuclideanLin
        (‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖⁻¹ •
          (obtuseCornerParam (1 / 16) - obtuseCornerParam 0)) =
      lastBasisVec (le_refl 2)) :
    compressMap (le_refl 2)
      (scaledIsometry A (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3)
        (obtuseCornerParam (1 / 4))) 1 < 0 := by
  rw [obtuseCornerParam_compressMap_eq hA hAu]
  change -Real.sqrt 3 < 0
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Summary obtuse-angle counterexample with `θ = 2 * π / 3`, `r = 1`, `ε = 1 / 4`,
`dmin = 1 / 2`, and `t₂ = 1 / 16`: `obtuseCornerParam` is a planar Jordan curve satisfying all
local hypotheses, there exists an aligned `SO(2)` frame, and for every aligned frame `A ∈ SO(2)`
the compressed endpoint satisfies `a₂ < 0`, `1 < a₁`, and `1 / 2 < ‖γ(1 / 4) - γ(0)‖`. -/
theorem lemma_above_obtuse_counterexample :
    TauCeti.IsJordanCurve (obtuseCornerParam '' Set.Icc 0 1) ∧
    thetaLimsup obtuseCornerParam < 2 * Real.pi / 3 ∧
    2 * Real.pi / 3 < thetaPrimeLiminf obtuseCornerParam ∧
    thetaSup obtuseCornerParam (1 / 4) < 2 * Real.pi / 3 ∧
    2 * Real.pi / 3 < thetaPrimeInf obtuseCornerParam (1 / 4) ∧
    (obtuseCornerParam '' Set.Icc 0 1) ∩ Metric.closedBall (obtuseCornerParam 0) (1 / 2) ⊆
      cyclicArc obtuseCornerParam '' Set.Ioo (-(1 / 4)) (1 / 4) ∧
    ‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖ = (1 / 2) / 1 ∧
    triSphere (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3) ⊆
      Metric.sphere (obtuseCornerParam 0) (1 / 2) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, obtuseCornerParam s ∉
      triSphere (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3)) ∧
    (∃ A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      A.toEuclideanLin
        (‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖⁻¹ •
          (obtuseCornerParam (1 / 16) - obtuseCornerParam 0)) =
      lastBasisVec (le_refl 2)) ∧
    (∀ A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      A.toEuclideanLin
        (‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖⁻¹ •
          (obtuseCornerParam (1 / 16) - obtuseCornerParam 0)) =
        lastBasisVec (le_refl 2) →
      compressMap (le_refl 2)
        (scaledIsometry A (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3)
          (obtuseCornerParam (1 / 4))) 1 < 0 ∧
      1 < compressMap (le_refl 2)
        (scaledIsometry A (obtuseCornerParam 0) (obtuseCornerParam (1 / 16)) 1 (2 * Real.pi / 3)
          (obtuseCornerParam (1 / 4))) 0 ∧
      1 / 2 < ‖obtuseCornerParam (1 / 4) - obtuseCornerParam 0‖) := by
  have hu_unit :
      ‖‖obtuseCornerParam (1 / 16) - obtuseCornerParam 0‖⁻¹ •
        (obtuseCornerParam (1 / 16) - obtuseCornerParam 0)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, norm_obtuseCornerParam_one_sixteenth]; norm_num
  have hdist : 1 / 2 < ‖obtuseCornerParam (1 / 4) - obtuseCornerParam 0‖ := by
    have hsq : ‖obtuseCornerParam (1 / 4) - obtuseCornerParam 0‖ ^ 2 = 101 := by
      rw [obtuseCornerParam_zero, sub_zero, obtuseCornerParam_one_fourth, norm_sq_vec2]; norm_num
    nlinarith [norm_nonneg (obtuseCornerParam (1 / 4) - obtuseCornerParam 0)]
  refine ⟨isJordanCurve_obtuseCornerParam,
    by rw [thetaLimsup_obtuseCornerParam]; positivity,
    by rw [thetaPrimeLiminf_obtuseCornerParam]; linarith [Real.pi_pos],
    thetaSup_obtuseCornerParam_lt,
    lt_thetaPrimeInf_obtuseCornerParam,
    obtuseCornerParam_closedBall_inter_subset,
    obtuseCornerParam_t2_sphere.1,
    obtuseCornerParam_t2_sphere.2,
    obtuseCornerParam_disjoint_triSphere_t2,
    exists_mem_SO_toEuclideanLin_eq_lastBasisVec (le_refl 2) hu_unit,
    fun A hA hAu ↦ ⟨obtuseCornerParam_compressMap_second_neg hA hAu, ?_, hdist⟩⟩
  rw [obtuseCornerParam_compressMap_eq hA hAu]
  change 1 < 40 / Real.sqrt 3
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

end Counterexample

end Papers.arxiv_2102_03953

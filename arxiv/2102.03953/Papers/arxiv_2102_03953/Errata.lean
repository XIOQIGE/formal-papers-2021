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

public import Papers.arxiv_2102_03953.Equilateral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Statement and Proof-Branch Discrepancies for Section 5 of `arXiv:2102.03953v1`

Formalization of two Section 5 discrepancies in Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, public domain
`CC0 1.0`), backed by genuine-carrier counterexamples under standard Lean axioms:

1. **Definition 5.1 literal normalization (`main.tex`, lines 407–411)**: Definition 5.1 literally
   writes $a_p(t) = \langle \frac{\overrightarrow{o\gamma(t)}}{\|o\gamma(t)\|},
   \overrightarrow{op} \rangle$ (`Papers.arxiv_2102_03953.literalAxisProj`), normalizing the
   moving vector $\gamma(t) - o$ instead of the fixed vector $p - o$
   (`Papers.arxiv_2102_03953.axisProj`).
   * *Refutation of Theorem 5.2 under the literal formula*: Under the literal
     punctured-neighborhood predicate `IsLiterallyStronglyLocallyMonotoneAt` on
     $(-\varepsilon, \varepsilon) \setminus \{0\}$, the planar triangular Jordan curve
     `coneTriangleParam` with vertices $(0, 0)$, $(1, 0)$, $(1, 1/2)$ satisfies strong local
     monotonicity (piecewise constant unit direction), yet inscribes no equilateral triangle with
     vertex $(0, 0)$ since its wedge angle at $(0, 0)$ is $\arctan(1/2) < \pi / 3$. Under the
     repaired condition `IsStronglyLocallyMonotoneAt`, `coneTriangleParam` is rightly excluded
     (`not_isStronglyLocallyMonotoneAt_coneTriangleParam`).
   * *Failure of the literal formula on smooth curves*: For the smooth unit circle
     `unitCircleParam` and every $\varepsilon \in (0, 1/2)$, taking $p = \gamma(\varepsilon / 2)$
     makes $u \mapsto \mathrm{literalAxisProj}(o, p, \gamma(u))$ attain its strict unique maximum
     $\|p - o\|$ at $u = \varepsilon / 2$ on $(0, \varepsilon)$, so it is neither monotone nor
     antitone on $(0, \varepsilon)$ (`not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam`),
     whereas the repaired condition holds (`isStronglyLocallyMonotoneAt_unitCircleParam`).
2. **Lemma 5.9 (``) proof branch $s_2 \in (0, \varepsilon)$ (`main.tex`,
   lines 484–501)**: The proof chooses $s_2 \in (0, \varepsilon)$ with $\|\gamma(s_2) - o\| = d$
   and asserts $J \setminus U \subset \gamma([0, s_2])$ and $R_{s_2} \cap (\mathbb{R}_{<0} \times
   \mathbb{R}_{<0}) = \varnothing$. On the smooth planar unit circle `unitCircleParam` (which
   satisfies `isStronglyLocallyMonotoneAt_unitCircleParam`), for every $s_2 \in (0, 1/2)$ the
   midpoint $t = 1/2$ satisfies $R_{s_2}(1/2) \in \mathbb{R}_{<0} \times \mathbb{R}_{<0}$
   (`unitCircleParam_ratioPath_mem_negQuadrant_of_mem_Ioo_half`), for every $\varepsilon \in
   (0, 1/2)$ and $s_2 \in (0, \varepsilon)$ the complement $J \setminus U$ is not contained in
   $\gamma([0, s_2])$ (`unitCircleParam_not_subset_image_Icc_of_lt`), and an explicit $s_2 \in
   (0, \varepsilon)$ with $\|\gamma(s_2) - o\| = d$ witnesses both failures simultaneously
   (`exists_s2_in_Ioo_eps_refuting_lemma_positivequads_branch`). Choosing
   $s_2 \in (1 - \varepsilon, 1)$ repairs the proof (`exists_ratioPath_disjoint_negQuadrant`).

## Main declarations

* `Papers.arxiv_2102_03953.literalAxisProj`,
  `Papers.arxiv_2102_03953.IsLiterallyStronglyLocallyMonotoneAt`,
  `Papers.arxiv_2102_03953.IsLiterallyStronglyLocallyMonotoneCurveAt`: literal Definition 5.1 on
  the punctured neighborhood $(-\varepsilon, \varepsilon) \setminus \{0\}$.
* `Papers.arxiv_2102_03953.coneTriangleParam`,
  `Papers.arxiv_2102_03953.isJordanCurve_coneTriangleParam`,
  `Papers.arxiv_2102_03953.isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam`,
  `Papers.arxiv_2102_03953.not_exists_inscribed_equilateral_points_coneTriangleParam`,
  `Papers.arxiv_2102_03953.not_exists_inscribed_equilateral_coneTriangleParam`,
  `Papers.arxiv_2102_03953.not_isStronglyLocallyMonotoneAt_coneTriangleParam`: Counterexample 1
  refuting the inscribed equilateral triangle theorem under the literal Definition 5.1.
* `Papers.arxiv_2102_03953.exists_not_isMonotoneOrAntitoneOn_literalAxisProj_unitCircleParam`,
  `Papers.arxiv_2102_03953.not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam`,
  `Papers.arxiv_2102_03953.unitCircleParam_repaired_vs_literal`: Counterexample 2 showing that
  the smooth unit circle fails literal Definition 5.1 on every $(0, \varepsilon)$.
* `Papers.arxiv_2102_03953.unitCircleParam_ratioPath_mem_negQuadrant_of_mem_Ioo_half`,
  `Papers.arxiv_2102_03953.unitCircleParam_not_subset_image_Icc_of_lt`,
  `Papers.arxiv_2102_03953.exists_s2_in_Ioo_eps_refuting_lemma_positivequads_branch`:
  Counterexample 3 refuting the $s_2 \in (0, \varepsilon)$ proof branch of Lemma 5.9 on the unit
  circle.

## Source correspondence

* Section 5 (``), Definition 5.1 (`main.tex` lines 407–411):
  `literalAxisProj`, `IsLiterallyStronglyLocallyMonotoneAt`,
  `IsLiterallyStronglyLocallyMonotoneCurveAt`.
* Refutation of Theorem 5.2 (``) under literal Definition 5.1:
  `isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam`,
  `not_exists_inscribed_equilateral_coneTriangleParam`.
* Smoothness contrast on the unit circle:
  `not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam`,
  `unitCircleParam_repaired_vs_literal`.
* Refutation of the $s_2 \in (0, \varepsilon)$ branch in the proof of Lemma 5.9
  (``, `main.tex` lines 484–501):
  `unitCircleParam_ratioPath_mem_negQuadrant_of_mem_Ioo_half`,
  `unitCircleParam_not_subset_image_Icc_of_lt`,
  `exists_s2_in_Ioo_eps_refuting_lemma_positivequads_branch`.

## Formalization Notes

Documents two Section 5 discrepancies in `main.tex`
(`arXiv:2102.03953v1`): (1) the Definition 5.1 normalization typo
($\overrightarrow{o\gamma(t)}/\|o\gamma(t)\|$ in place of $\overrightarrow{op}/\|op\|$, lines
407–411), and (2) the Lemma 5.9 proof branch choosing $s_2 \in (0, \varepsilon)$ instead of
$s_2 \in (1 - \varepsilon, 1)$ (lines 484–501). The sharp repaired statements and proofs are
formalized in `Papers.arxiv_2102_03953.LocallyMonotone` and
`Papers.arxiv_2102_03953.Equilateral`.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_03953

/-! ### Literal Definition 5.1 (`main.tex` line 409) -/

section LiteralDef

/-- Inner product of the normalized moving vector `‖x - o‖⁻¹ • (x - o)` with the fixed vector
`p - o`. -/
noncomputable def literalAxisProj {n : ℕ} (o p x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪(‖x - o‖⁻¹) • (x - o), p - o⟫_ℝ

/-- Definitional unfolding of `literalAxisProj`. -/
theorem literalAxisProj_def {n : ℕ} (o p x : EuclideanSpace ℝ (Fin n)) :
    literalAxisProj o p x = ⟪(‖x - o‖⁻¹) • (x - o), p - o⟫_ℝ := by
  rfl

@[simp, grind =]
theorem literalAxisProj_self_right {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) :
    literalAxisProj o p p = ‖p - o‖ := by
  rw [literalAxisProj_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖p - o‖ 0 with h | h
  · simp [h]
  · field_simp [h]

/-- Literal punctured-neighborhood strong local monotonicity predicate using `literalAxisProj` on
`(-ε, ε) \ {0}`, avoiding `x = o` so `0⁻¹` is never evaluated. -/
def IsLiterallyStronglyLocallyMonotoneAt {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
    ∀ p ∈ (cyclicArc γ '' Set.Ioo (-ε) ε) \ {γ 0},
      IsMonotoneOrAntitoneOn
        (fun u ↦ literalAxisProj (γ 0) p (cyclicArc γ u)) (Set.Ioo (-ε) ε \ {0})

/-- Definitional unfolding of `IsLiterallyStronglyLocallyMonotoneAt`. -/
theorem isLiterallyStronglyLocallyMonotoneAt_def {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLiterallyStronglyLocallyMonotoneAt γ =
      (∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ p ∈ (cyclicArc γ '' Set.Ioo (-ε) ε) \ {γ 0},
          IsMonotoneOrAntitoneOn
            (fun u ↦ literalAxisProj (γ 0) p (cyclicArc γ u)) (Set.Ioo (-ε) ε \ {0})) := by
  rfl

@[simp, grind =]
theorem isLiterallyStronglyLocallyMonotoneAt_iff {n : ℕ}
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLiterallyStronglyLocallyMonotoneAt γ ↔
      ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ p ∈ (cyclicArc γ '' Set.Ioo (-ε) ε) \ {γ 0},
          IsMonotoneOrAntitoneOn
            (fun u ↦ literalAxisProj (γ 0) p (cyclicArc γ u)) (Set.Ioo (-ε) ε \ {0}) := by
  rfl

/-- Set-level literal strong local monotonicity for a Jordan curve `J` at `o`. -/
def IsLiterallyStronglyLocallyMonotoneCurveAt {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
      γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ IsLiterallyStronglyLocallyMonotoneAt γ

/-- Definitional unfolding of `IsLiterallyStronglyLocallyMonotoneCurveAt`. -/
theorem isLiterallyStronglyLocallyMonotoneCurveAt_def {n : ℕ}
    (J : Set (EuclideanSpace ℝ (Fin n))) (o : EuclideanSpace ℝ (Fin n)) :
    IsLiterallyStronglyLocallyMonotoneCurveAt J o =
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
          γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ IsLiterallyStronglyLocallyMonotoneAt γ) := by
  rfl

@[simp, grind =]
theorem isLiterallyStronglyLocallyMonotoneCurveAt_iff {n : ℕ}
    (J : Set (EuclideanSpace ℝ (Fin n))) (o : EuclideanSpace ℝ (Fin n)) :
    IsLiterallyStronglyLocallyMonotoneCurveAt J o ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
          γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ IsLiterallyStronglyLocallyMonotoneAt γ := by
  rfl

end LiteralDef

/-! ### Counterexample 1: Wedge triangle refuting Theorem 5.2 under literal Definition 5.1 -/

section ConeTriangleCounterexample

/-- Unit-interval parametrization of the planar triangle with vertices `(0, 0)`, `(1, 0)`, and
`(1, 1 / 2)`, traversed piecewise affinely on `[0, 1/3]`, `[1/3, 2/3]`, and `[2/3, 1]`. -/
noncomputable def coneTriangleParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 / 3 then !₂[3 * t, 0]
  else if t ≤ 2 / 3 then !₂[1, (3 * t - 1) / 2]
  else !₂[3 - 3 * t, (3 - 3 * t) / 2]

/-- Definitional unfolding of `coneTriangleParam`. -/
theorem coneTriangleParam_def (t : ℝ) :
    coneTriangleParam t =
      if t ≤ 1 / 3 then !₂[3 * t, 0]
      else if t ≤ 2 / 3 then !₂[1, (3 * t - 1) / 2]
      else !₂[3 - 3 * t, (3 - 3 * t) / 2] := by
  rfl

@[simp]
theorem coneTriangleParam_zero : coneTriangleParam 0 = 0 := by
  ext i
  fin_cases i <;> simp [coneTriangleParam_def]

@[simp]
theorem coneTriangleParam_one : coneTriangleParam 1 = 0 := by
  ext i
  fin_cases i <;> simp [coneTriangleParam_def] <;> norm_num

/-- Formula for `coneTriangleParam` on the first edge `t ≤ 1 / 3`. -/
theorem coneTriangleParam_of_le_one_third {t : ℝ} (ht : t ≤ 1 / 3) :
    coneTriangleParam t = !₂[3 * t, 0] := by
  rw [coneTriangleParam_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Formula for `coneTriangleParam` on the second edge `1 / 3 < t ≤ 2 / 3`. -/
theorem coneTriangleParam_of_one_third_lt_le_two_thirds {t : ℝ} (ht1 : 1 / 3 < t)
    (ht2 : t ≤ 2 / 3) : coneTriangleParam t = !₂[1, (3 * t - 1) / 2] := by
  rw [coneTriangleParam_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
    ite_eq_left_iff.mpr fun h ↦ (h ht2).elim]

/-- Formula for `coneTriangleParam` on the third edge `2 / 3 < t`. -/
theorem coneTriangleParam_of_two_thirds_lt {t : ℝ} (ht : 2 / 3 < t) :
    coneTriangleParam t = !₂[3 - 3 * t, (3 - 3 * t) / 2] := by
  rw [coneTriangleParam_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith)]

private lemma continuous_vec2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- `coneTriangleParam` is continuous on `ℝ`. -/
theorem continuous_coneTriangleParam : Continuous coneTriangleParam := by
  have h1 : Continuous (fun t : ℝ ↦ (!₂[3 * t, 0] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 (continuous_const.mul continuous_id) continuous_const
  have h2 : Continuous (fun t : ℝ ↦ (!₂[1, (3 * t - 1) / 2] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 continuous_const
      (((continuous_const.mul continuous_id).sub continuous_const).div_const 2)
  have h3 : Continuous
      (fun t : ℝ ↦ (!₂[3 - 3 * t, (3 - 3 * t) / 2] : EuclideanSpace ℝ (Fin 2))) :=
    continuous_vec2 (continuous_const.sub (continuous_const.mul continuous_id))
      ((continuous_const.sub (continuous_const.mul continuous_id)).div_const 2)
  have h23 : Continuous (fun t : ℝ ↦
      if t ≤ 2 / 3 then (!₂[1, (3 * t - 1) / 2] : EuclideanSpace ℝ (Fin 2))
      else !₂[3 - 3 * t, (3 - 3 * t) / 2]) := by
    refine Continuous.if_le h2 h3 continuous_id continuous_const fun t ht ↦ ?_
    ext i
    fin_cases i <;> simp <;> linarith
  refine Continuous.if_le h1 h23 continuous_id continuous_const fun t ht ↦ ?_
  have ht2 : t ≤ 2 / 3 := by linarith
  rw [ite_eq_left_iff.mpr (fun h ↦ (h ht2).elim)]
  ext i
  fin_cases i <;> simp <;> linarith

/-- `coneTriangleParam` is injective on `[0, 1)`. -/
theorem injOn_coneTriangleParam : Set.InjOn coneTriangleParam (Set.Ico 0 1) := by
  intro s hs t ht hst
  have hs0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
  have hs1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
  simp only [coneTriangleParam_def] at hs0 hs1
  split_ifs at hs0 hs1 with h1s h2s h1t h2t h1t' h2t'
  · simp only [Matrix.cons_val_zero] at hs0; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs1; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs1; linarith [ht.2]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs1; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs1; linarith
  · simp only [Matrix.cons_val_zero] at hs0; linarith
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs1; linarith [hs.2]
  · simp only [Matrix.cons_val_zero] at hs0; linarith
  · simp only [Matrix.cons_val_zero] at hs0; linarith

/-- The trace `coneTriangleParam '' [0, 1]` is a planar Jordan curve. -/
theorem isJordanCurve_coneTriangleParam :
    TauCeti.IsJordanCurve (coneTriangleParam '' Set.Icc 0 1) :=
  TauCeti.isJordanCurve_image_Icc zero_lt_one continuous_coneTriangleParam.continuousOn
    (by simp) injOn_coneTriangleParam

/-- `coneTriangleParam` satisfies the literal punctured-neighborhood strong local monotonicity
predicate with radius `ε = 1 / 3`. -/
theorem isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam :
    IsLiterallyStronglyLocallyMonotoneAt coneTriangleParam := by
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
  rintro p ⟨⟨u_p, -, rfl⟩, -⟩
  rw [isMonotoneOrAntitoneOn_iff]
  set eNeg : EuclideanSpace ℝ (Fin 2) :=
    ‖(!₂[1, 1 / 2] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • !₂[1, 1 / 2]
  set ePos : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hval : ∀ u ∈ Set.Ioo (-(1 / 3) : ℝ) (1 / 3) \ {0},
      literalAxisProj (coneTriangleParam 0) (cyclicArc coneTriangleParam u_p)
          (cyclicArc coneTriangleParam u) =
        if u < 0 then ⟪eNeg, cyclicArc coneTriangleParam u_p - 0⟫_ℝ
        else ⟪ePos, cyclicArc coneTriangleParam u_p - 0⟫_ℝ := by
    intro u ⟨hu, hu_ne⟩
    rw [literalAxisProj_def, coneTriangleParam_zero, sub_zero, sub_zero]
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu_neg).elim, cyclicArc_of_neg _ hu_neg]
      have hu_gt : 2 / 3 < u + 1 := by linarith [hu.1]
      rw [coneTriangleParam_of_two_thirds_lt hu_gt]
      have hc_pos : 0 < -3 * u := by linarith
      have hvec : (!₂[3 - 3 * (u + 1), (3 - 3 * (u + 1)) / 2] : EuclideanSpace ℝ (Fin 2)) =
          (-3 * u) • !₂[1, 1 / 2] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hvec, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_inv, smul_smul]
      congr 2
      have hne_c : -3 * u ≠ 0 := hc_pos.ne'
      field_simp [hne_c]
      exact div_self hu_neg.ne
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu_pos.le),
        cyclicArc_of_nonneg _ hu_pos.le, coneTriangleParam_of_le_one_third hu.2.le]
      have hc_pos : 0 < 3 * u := by linarith
      have hvec : (!₂[3 * u, 0] : EuclideanSpace ℝ (Fin 2)) = (3 * u) • !₂[1, 0] := by
        ext i; fin_cases i <;> simp
      have hePos_norm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
      rw [hvec, norm_smul, Real.norm_of_nonneg hc_pos.le, hePos_norm, mul_one, smul_smul,
        inv_mul_cancel₀ hc_pos.ne', one_smul]
  set cNeg : ℝ := ⟪eNeg, cyclicArc coneTriangleParam u_p - 0⟫_ℝ
  set cPos : ℝ := ⟪ePos, cyclicArc coneTriangleParam u_p - 0⟫_ℝ
  rcases le_total cNeg cPos with hle | hge
  · left
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    dsimp only
    rw [hval u₁ hu₁, hval u₂ hu₂]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hle
    · linarith
    · exact le_rfl
  · right
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    dsimp only
    rw [hval u₁ hu₁, hval u₂ hu₂]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · exact hge
    · exact le_rfl

/-- Set-level form of `isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam`. -/
theorem isLiterallyStronglyLocallyMonotoneCurveAt_coneTriangleParam :
    IsLiterallyStronglyLocallyMonotoneCurveAt (coneTriangleParam '' Set.Icc 0 1) 0 :=
  ⟨coneTriangleParam, continuous_coneTriangleParam.continuousOn, by simp, injOn_coneTriangleParam,
    rfl, coneTriangleParam_zero, isLiterallyStronglyLocallyMonotoneAt_coneTriangleParam⟩

private lemma coneTriangleParam_wedge_bounds {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ (coneTriangleParam '' Set.Icc 0 1) \ {0}) :
    0 < q 0 ∧ 0 ≤ q 1 ∧ 2 * q 1 ≤ q 0 := by
  rcases hq with ⟨⟨t, ht, rfl⟩, hne⟩
  rcases le_or_gt t (1 / 3) with h1 | h1
  · rw [coneTriangleParam_of_le_one_third h1]
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun h ↦ hne ?_
      rw [← h, coneTriangleParam_of_le_one_third (by norm_num)]
      ext i
      fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by linarith, le_rfl, by linarith⟩
  · rcases le_or_gt t (2 / 3) with h2 | h2
    · rw [coneTriangleParam_of_one_third_lt_le_two_thirds h1 h2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨zero_lt_one, by linarith, by linarith⟩
    · rw [coneTriangleParam_of_two_thirds_lt h2]
      have ht1 : t < 1 := by
        refine lt_of_le_of_ne ht.2 fun h ↦ hne ?_
        rw [h, coneTriangleParam_one]; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by linarith, by linarith, by linarith⟩

/-- The Jordan curve `coneTriangleParam '' [0, 1]` inscribes no equilateral triangle with vertex
at `0 = coneTriangleParam 0`. -/
theorem not_exists_inscribed_equilateral_points_coneTriangleParam :
    ¬ ∃ p ∈ (coneTriangleParam '' Set.Icc 0 1) \ {0},
      ∃ q ∈ (coneTriangleParam '' Set.Icc 0 1) \ {0},
        dist 0 p = dist 0 q ∧ dist 0 p = dist p q := by
  rintro ⟨p, hp, q, hq, hd1, hd2⟩
  obtain ⟨hp0, hp1, hp_wedge⟩ := coneTriangleParam_wedge_bounds hp
  obtain ⟨hq0, hq1, hq_wedge⟩ := coneTriangleParam_wedge_bounds hq
  have hnorm_eq : ‖p‖ = ‖q‖ := by simpa [dist_eq_norm] using hd1
  have hnorm_sub : ‖p - q‖ = ‖p‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using hd2.symm
  have hsq : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 := congrArg (· ^ 2) hnorm_sub
  rw [norm_sub_sq_real, ← hnorm_eq] at hsq
  have h2in : 2 * ⟪p, q⟫_ℝ = ‖p‖ ^ 2 := by linarith
  have hsq_in : 4 * ⟪p, q⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    have heq := congrArg (· ^ 2) h2in
    nlinarith [congrArg (· ^ 2) hnorm_eq]
  have hin_eq : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hp_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hq_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hin_ge : p 0 * q 0 ≤ ⟪p, q⟫_ℝ := by
    rw [hin_eq]; linarith [mul_nonneg hp1 hq1]
  have hp_le : ‖p‖ ^ 2 ≤ (5 / 4 : ℝ) * p 0 ^ 2 := by rw [hp_sq]; nlinarith
  have hq_le : ‖q‖ ^ 2 ≤ (5 / 4 : ℝ) * q 0 ^ 2 := by rw [hq_sq]; nlinarith
  have hprod_pos : 0 < (p 0 * q 0) ^ 2 := by positivity
  have hlt : ‖p‖ ^ 2 * ‖q‖ ^ 2 < 4 * ⟪p, q⟫_ℝ ^ 2 := by
    have h1 : ‖p‖ ^ 2 * ‖q‖ ^ 2 ≤ (25 / 16 : ℝ) * (p 0 * q 0) ^ 2 := by
      calc
        ‖p‖ ^ 2 * ‖q‖ ^ 2 ≤ ((5 / 4 : ℝ) * p 0 ^ 2) * ((5 / 4 : ℝ) * q 0 ^ 2) :=
          mul_le_mul hp_le hq_le (sq_nonneg ‖q‖) (by positivity)
        _ = (25 / 16 : ℝ) * (p 0 * q 0) ^ 2 := by ring
    have h2 : (p 0 * q 0) ^ 2 ≤ ⟪p, q⟫_ℝ ^ 2 :=
      sq_le_sq' (by linarith [mul_pos hp0 hq0]) hin_ge
    linarith
  linarith

/-- Bundled-triangle form of `not_exists_inscribed_equilateral_points_coneTriangleParam`: no
equilateral `Affine.Triangle` has vertex `0` at `(0, 0)` and all three vertices on
`coneTriangleParam '' [0, 1]`. -/
theorem not_exists_inscribed_equilateral_coneTriangleParam :
    ¬ ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.Equilateral ∧ T.points 0 = 0 ∧
        ∀ i : Fin 3, T.points i ∈ coneTriangleParam '' Set.Icc 0 1 := by
  rintro ⟨T, hTeq, hT0, hTmem⟩
  refine not_exists_inscribed_equilateral_points_coneTriangleParam ?_
  have h10 : T.points 1 ≠ 0 := hT0 ▸ T.independent.injective.ne (by decide)
  have h20 : T.points 2 ≠ 0 := hT0 ▸ T.independent.injective.ne (by decide)
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12] at hTeq
  rw [hT0] at hTeq
  exact ⟨T.points 1, ⟨hTmem 1, h10⟩, T.points 2, ⟨hTmem 2, h20⟩, hTeq.1, hTeq.2⟩

/-- Under the repaired condition `IsStronglyLocallyMonotoneAt`, `coneTriangleParam` is rightly
excluded. -/
theorem not_isStronglyLocallyMonotoneAt_coneTriangleParam :
    ¬ IsStronglyLocallyMonotoneAt coneTriangleParam := by
  intro h
  rcases (isStronglyLocallyMonotoneAt_iff _).mp h with ⟨ε, ⟨hε0, hεhalf⟩, hmono⟩
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ13 : δ ≤ 1 / 3 := le_trans (min_le_right _ _) (by norm_num)
  have hδ_ioo : δ ∈ Set.Ioo (-ε) ε := ⟨by linarith, hδε⟩
  have hnegδ_ioo : -δ ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε0, hε0⟩
  set p := cyclicArc coneTriangleParam δ
  have hp_eq : p = !₂[3 * δ, 0] := by
    simp [p, cyclicArc_of_nonneg _ hδpos.le, coneTriangleParam_of_le_one_third hδ13]
  have hp_ne : p ≠ coneTriangleParam 0 := by
    rw [hp_eq, coneTriangleParam_zero]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0
    linarith
  have hp_mem : p ∈ (cyclicArc coneTriangleParam '' Set.Ioo (-ε) ε) \ {coneTriangleParam 0} :=
    ⟨⟨δ, hδ_ioo, rfl⟩, hp_ne⟩
  have hf_neg : axisProj (coneTriangleParam 0) p (cyclicArc coneTriangleParam (-δ)) > 0 := by
    have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
    have hneg_lt : 2 / 3 < -δ + 1 := by linarith
    have hc_neg : cyclicArc coneTriangleParam (-δ) = !₂[3 * δ, 3 * δ / 2] := by
      rw [cyclicArc_of_neg _ (neg_lt_zero.mpr hδpos), coneTriangleParam_of_two_thirds_lt hneg_lt]
      ext i; fin_cases i <;> simp <;> ring
    rw [axisProj_def, coneTriangleParam_zero, sub_zero, sub_zero, hc_neg, hp_eq,
      real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnorm_pos : 0 < ‖(!₂[3 * δ, 0] : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [norm_pos_iff]
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at h0; linarith
    have h1 : 0 < 3 * δ * (3 * δ) + 0 * (3 * δ / 2) := by positivity
    exact mul_pos (inv_pos.mpr hnorm_pos) h1
  have hf_0 : axisProj (coneTriangleParam 0) p (cyclicArc coneTriangleParam 0) = 0 := by
    rw [cyclicArc_zero, axisProj_self_right]
  have hf_pos : axisProj (coneTriangleParam 0) p (cyclicArc coneTriangleParam δ) > 0 := by
    change 0 < axisProj (coneTriangleParam 0) p p
    rw [axisProj_self, coneTriangleParam_zero, sub_zero, norm_pos_iff]
    exact fun h ↦ hp_ne (h.trans coneTriangleParam_zero.symm)
  rcases (isMonotoneOrAntitoneOn_iff _ _).mp (hmono p hp_mem) with hinc | hdec
  · have h1 := hinc hnegδ_ioo h0_ioo (neg_nonpos.mpr hδpos.le)
    linarith
  · have h1 := hdec h0_ioo hδ_ioo hδpos.le
    linarith

end ConeTriangleCounterexample

/-! ### Counterexample 2: Smooth unit circle fails literal Definition 5.1 on `(0, ε)` -/

section UnitCircleCounterexample

private lemma unitCircleParam_ray_eq_forces_eq {ε u : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hu0 : 0 < u) (huε : u < ε)
    (hray : ‖unitCircleParam (ε / 2) - unitCircleParam 0‖ •
      (‖unitCircleParam u - unitCircleParam 0‖⁻¹ • (unitCircleParam u - unitCircleParam 0)) =
      unitCircleParam (ε / 2) - unitCircleParam 0) :
    u = ε / 2 := by
  set α : ℝ := 2 * Real.pi * u
  set β : ℝ := Real.pi * ε
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < Real.pi := by
    have : 2 * Real.pi * u < 2 * Real.pi * (1 / 2) :=
      mul_lt_mul_of_pos_left (huε.trans hεhalf) (by positivity)
    linarith
  have hβ_pos : 0 < β := by positivity
  have hβ_lt : β < Real.pi / 2 := by
    have : Real.pi * ε < Real.pi * (1 / 2) := mul_lt_mul_of_pos_left hεhalf Real.pi_pos
    linarith
  set c : ℝ := ‖unitCircleParam (ε / 2) - unitCircleParam 0‖ *
    ‖unitCircleParam u - unitCircleParam 0‖⁻¹
  have hvec : c • (unitCircleParam u - unitCircleParam 0) =
      unitCircleParam (ε / 2) - unitCircleParam 0 := by
    simpa [c, smul_smul] using hray
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
  simp only [PiLp.smul_apply, PiLp.sub_apply, unitCircleParam_apply_zero,
    unitCircleParam_apply_one, unitCircleParam_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, sub_zero] at h0 h1
  have hβ_eq : 2 * Real.pi * (ε / 2) = β := by simp [β]; ring
  rw [hβ_eq] at h0 h1
  have hcross : (Real.cos α - 1) * Real.sin β = Real.sin α * (Real.cos β - 1) := by
    have h0' : c * (Real.cos α - 1) = Real.cos β - 1 := h0
    have h1' : c * Real.sin α = Real.sin β := h1
    linear_combination Real.sin α * h0' - (Real.cos α - 1) * h1'
  have hcosα : Real.cos α - 1 = -(2 * Real.sin (α / 2) ^ 2) := by
    have h := Real.cos_two_mul' (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h
    have hs := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hcosβ : Real.cos β - 1 = -(2 * Real.sin (β / 2) ^ 2) := by
    have h := Real.cos_two_mul' (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    have hs := Real.sin_sq_add_cos_sq (β / 2)
    linarith
  have hsinα : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have h := Real.sin_two_mul (α / 2)
    rwa [show 2 * (α / 2) = α by ring] at h
  have hsinβ : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
    have h := Real.sin_two_mul (β / 2)
    rwa [show 2 * (β / 2) = β by ring] at h
  rw [hcosα, hcosβ, hsinα, hsinβ] at hcross
  have hsα_pos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsβ_pos : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hfac : -4 * Real.sin (α / 2) * Real.sin (β / 2) *
      (Real.sin (α / 2) * Real.cos (β / 2) - Real.cos (α / 2) * Real.sin (β / 2)) = 0 := by
    linarith
  have hne : -4 * Real.sin (α / 2) * Real.sin (β / 2) ≠ 0 := by positivity
  have hdiff : Real.sin (α / 2 - β / 2) = 0 := by
    rw [Real.sin_sub]
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have hzero : α / 2 - β / 2 = 0 := by
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · have hneg := Real.sin_pos_of_pos_of_lt_pi (x := -(α / 2 - β / 2))
        (by linarith) (by linarith)
      rw [Real.sin_neg, hdiff, neg_zero] at hneg
      exact lt_irrefl 0 hneg
    · have hpos := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith)
      rw [hdiff] at hpos
      exact lt_irrefl 0 hpos
  have hαβ : α = β := by linarith
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2pi (by linarith)

private lemma literalAxisProj_unitCircleParam_strict_lt {ε u : ℝ} (hε0 : 0 < ε)
    (hεhalf : ε < 1 / 2) (hu0 : 0 < u) (huε : u < ε) (hne : u ≠ ε / 2) :
    literalAxisProj (unitCircleParam 0) (unitCircleParam (ε / 2))
        (cyclicArc unitCircleParam u) <
      literalAxisProj (unitCircleParam 0) (unitCircleParam (ε / 2))
        (cyclicArc unitCircleParam (ε / 2)) := by
  have hu_pos : 0 ≤ u := hu0.le
  have hhalf_pos : 0 ≤ ε / 2 := by positivity
  rw [cyclicArc_of_nonneg _ hu_pos, cyclicArc_of_nonneg _ hhalf_pos,
    literalAxisProj_self_right, literalAxisProj_def]
  set e : EuclideanSpace ℝ (Fin 2) :=
    ‖unitCircleParam u - unitCircleParam 0‖⁻¹ • (unitCircleParam u - unitCircleParam 0)
  set w : EuclideanSpace ℝ (Fin 2) := unitCircleParam (ε / 2) - unitCircleParam 0
  have hu_ne0 : unitCircleParam u - unitCircleParam 0 ≠ 0 := by
    intro h
    have hmem_u : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu0.le, by linarith⟩
    have hmem_0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have heq := injOn_unitCircleParam hmem_u hmem_0 (sub_eq_zero.mp h)
    linarith
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne0)]
  have hle : ⟪e, w⟫_ℝ ≤ ‖w‖ := by
    calc
      ⟪e, w⟫_ℝ ≤ ‖e‖ * ‖w‖ := real_inner_le_norm e w
      _ = ‖w‖ := by rw [he_norm, one_mul]
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsq_zero : ‖‖w‖ • e - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg w), he_norm, mul_one,
      real_inner_smul_left, heq]
    ring
  have hvec_zero : ‖w‖ • e - w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  exact unitCircleParam_ray_eq_forces_eq hε0 hεhalf hu0 huε (sub_eq_zero.mp hvec_zero)

/-- For every `ε ∈ (0, 1 / 2)`, the smooth unit circle fails monotonicity of `literalAxisProj`
even on the one-sided open interval `(0, ε)` at `p = unitCircleParam (ε / 2)`. -/
theorem exists_not_isMonotoneOrAntitoneOn_literalAxisProj_unitCircleParam :
    ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ p ∈ (cyclicArc unitCircleParam '' Set.Ioo (-ε) ε) \ {unitCircleParam 0},
        ¬ IsMonotoneOrAntitoneOn
          (fun u ↦ literalAxisProj (unitCircleParam 0) p (cyclicArc unitCircleParam u))
          (Set.Ioo 0 ε) := by
  rintro ε ⟨hε0, hεhalf⟩
  set p := unitCircleParam (ε / 2)
  have hp_mem_ioo : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hp_ne : p ≠ unitCircleParam 0 := by
    intro h
    have heq := injOn_unitCircleParam ⟨by positivity, by linarith⟩ ⟨le_rfl, zero_lt_one⟩ h
    linarith
  refine ⟨p, ⟨⟨ε / 2, hp_mem_ioo, by simp [p, cyclicArc_of_nonneg _ (by positivity : 0 ≤ ε / 2)]⟩,
    hp_ne⟩, ?_⟩
  rw [isMonotoneOrAntitoneOn_iff]
  have hlt1 := literalAxisProj_unitCircleParam_strict_lt hε0 hεhalf (u := ε / 4)
    (by positivity) (by linarith) (by linarith)
  have hlt2 := literalAxisProj_unitCircleParam_strict_lt hε0 hεhalf (u := 3 * ε / 4)
    (by positivity) (by linarith) (by linarith)
  rintro (hinc | hdec)
  · have hcmp := hinc ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith : ε / 2 ≤ 3 * ε / 4)
    linarith
  · have hcmp := hdec ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith : ε / 4 ≤ ε / 2)
    linarith

/-- The smooth unit circle fails `IsLiterallyStronglyLocallyMonotoneAt`. -/
theorem not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam :
    ¬ IsLiterallyStronglyLocallyMonotoneAt unitCircleParam := by
  rintro ⟨ε, hε, hmono⟩
  obtain ⟨p, hp, hnot⟩ := exists_not_isMonotoneOrAntitoneOn_literalAxisProj_unitCircleParam ε hε
  apply hnot
  rw [isMonotoneOrAntitoneOn_iff]
  have hsub : Set.Ioo (0 : ℝ) ε ⊆ Set.Ioo (-ε) ε \ {0} := fun u hu ↦
    ⟨⟨by linarith [hε.1, hu.1], hu.2⟩, hu.1.ne'⟩
  rcases (isMonotoneOrAntitoneOn_iff _ _).mp (hmono p hp) with hinc | hdec
  · exact Or.inl (hinc.mono hsub)
  · exact Or.inr (hdec.mono hsub)

/-- Direct contrast on the smooth planar unit circle: it satisfies the repaired condition
`IsStronglyLocallyMonotoneAt` and fails the literal condition
`IsLiterallyStronglyLocallyMonotoneAt`. -/
theorem unitCircleParam_repaired_vs_literal :
    IsStronglyLocallyMonotoneAt unitCircleParam ∧
      ¬ IsLiterallyStronglyLocallyMonotoneAt unitCircleParam :=
  ⟨isStronglyLocallyMonotoneAt_unitCircleParam,
    not_isLiterallyStronglyLocallyMonotoneAt_unitCircleParam⟩

end UnitCircleCounterexample

/-! ### Counterexample 3: Lemma 5.9 proof branch `s₂ ∈ (0, ε)` on the unit circle -/

section LemmaPositiveQuadsCounterexample

private lemma norm_sq_unitCircleParam_sub (a b : ℝ) :
    ‖unitCircleParam a - unitCircleParam b‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (a - b)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, unitCircleParam_apply_zero, unitCircleParam_apply_one]
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * a)
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * b)
  have hcos := Real.cos_sub (2 * Real.pi * a) (2 * Real.pi * b)
  rw [show 2 * Real.pi * a - 2 * Real.pi * b = 2 * Real.pi * (a - b) by ring] at hcos
  linarith

/-- For every `s₂ ∈ (0, 1 / 2)`, the midpoint `t = 1 / 2` of `ratioPath unitCircleParam s₂` lies
strictly in the negative quadrant `ℝ_{< 0} × ℝ_{< 0}`. -/
theorem unitCircleParam_ratioPath_mem_negQuadrant_of_mem_Ioo_half {s₂ : ℝ}
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ratioPath unitCircleParam s₂ (1 / 2) 0 < 0 ∧
      ratioPath unitCircleParam s₂ (1 / 2) 1 < 0 := by
  have hs₂_ne0 : unitCircleParam s₂ ≠ unitCircleParam 0 := fun h ↦ by
    have heq := injOn_unitCircleParam ⟨hs₂.1.le, by linarith [hs₂.2]⟩ ⟨le_rfl, zero_lt_one⟩ h
    linarith [hs₂.1]
  have hnorm_pos : 0 < ‖unitCircleParam s₂ - unitCircleParam 0‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hs₂_ne0)
  have hpi_s_pos : 0 < Real.pi * s₂ := mul_pos Real.pi_pos hs₂.1
  have h2pi_s_lt : 2 * Real.pi * s₂ < Real.pi := by
    have hlt : 2 * Real.pi * s₂ < 2 * Real.pi * (1 / 2) :=
      mul_lt_mul_of_pos_left hs₂.2 (by positivity)
    linarith
  have hcos_lt : Real.cos (2 * Real.pi * s₂) < Real.cos (Real.pi * s₂) :=
    Real.strictAntiOn_cos ⟨hpi_s_pos.le, by linarith⟩ ⟨by linarith, h2pi_s_lt.le⟩ (by linarith)
  have hsq_s₂ : ‖unitCircleParam s₂ - unitCircleParam 0‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * s₂) := by
    simpa [sub_zero] using norm_sq_unitCircleParam_sub s₂ 0
  have hsq_mid0 : ‖unitCircleParam (s₂ / 2) - unitCircleParam 0‖ ^ 2 =
      2 - 2 * Real.cos (Real.pi * s₂) := by
    have h := norm_sq_unitCircleParam_sub (s₂ / 2) 0
    rwa [show 2 * Real.pi * (s₂ / 2 - 0) = Real.pi * s₂ by ring] at h
  have hsq_mids₂ : ‖unitCircleParam (s₂ / 2) - unitCircleParam s₂‖ ^ 2 =
      2 - 2 * Real.cos (Real.pi * s₂) := by
    have h := norm_sq_unitCircleParam_sub (s₂ / 2) s₂
    rw [show 2 * Real.pi * (s₂ / 2 - s₂) = -(Real.pi * s₂) by ring, Real.cos_neg] at h
    exact h
  have hlt0 : ‖unitCircleParam (s₂ / 2) - unitCircleParam 0‖ <
      ‖unitCircleParam s₂ - unitCircleParam 0‖ := by
    by_contra! hle
    nlinarith [norm_nonneg (unitCircleParam (s₂ / 2) - unitCircleParam 0),
      norm_nonneg (unitCircleParam s₂ - unitCircleParam 0)]
  have hlts₂ : ‖unitCircleParam (s₂ / 2) - unitCircleParam s₂‖ <
      ‖unitCircleParam s₂ - unitCircleParam 0‖ := by
    by_contra! hle
    nlinarith [norm_nonneg (unitCircleParam (s₂ / 2) - unitCircleParam s₂),
      norm_nonneg (unitCircleParam s₂ - unitCircleParam 0)]
  have hphi : phiScale s₂ (1 / 2) = s₂ / 2 := by
    rw [phiScale_def]
    ring
  simp only [ratioPath_apply_zero, ratioPath_apply_one, ratioCoordOne_def, ratioCoordTwo_def,
    hphi]
  exact ⟨sub_neg.mpr ((div_lt_one hnorm_pos).mpr hlt0),
    sub_neg.mpr ((div_lt_one hnorm_pos).mpr hlts₂)⟩

/-- For every `ε ∈ (0, 1 / 2)` and `s₂ ∈ (0, ε)`, the complement of the open cyclic `ε`-arc along
`unitCircleParam` is not contained in `unitCircleParam '' [0, s₂]` (witnessed by
`unitCircleParam ε`). -/
theorem unitCircleParam_not_subset_image_Icc_of_lt {ε s₂ : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) ε) :
    ¬ ((unitCircleParam '' Set.Icc 0 1) \ (cyclicArc unitCircleParam '' Set.Ioo (-ε) ε) ⊆
        unitCircleParam '' Set.Icc 0 s₂) := by
  intro hsub
  have hmem : unitCircleParam ε ∈
      (unitCircleParam '' Set.Icc 0 1) \ (cyclicArc unitCircleParam '' Set.Ioo (-ε) ε) :=
    ⟨⟨ε, ⟨hε.1.le, by linarith [hε.2]⟩, rfl⟩,
      notMem_cyclicArc_image_Ioo_of_mem_Icc hε.1 hε.2.le injOn_unitCircleParam
        ⟨le_rfl, by linarith [hε.2]⟩⟩
  rcases hsub hmem with ⟨t, ht, ht_eq⟩
  have hteq : t = ε :=
    injOn_unitCircleParam ⟨ht.1, by linarith [ht.2, hs₂.2, hε.2]⟩
      ⟨hε.1.le, by linarith [hε.2]⟩ ht_eq
  linarith [ht.2, hs₂.2]

/-- For every `ε ∈ (0, 1 / 2)`, setting `d` to one third of the distance from `unitCircleParam 0`
to `unitCircleParam '' [ε, 1 - ε]`, there exists `s₂ ∈ (0, ε)` with
`‖unitCircleParam s₂ - unitCircleParam 0‖ = d`, yet for this `s₂` the midpoint `t = 1 / 2` of
`ratioPath unitCircleParam s₂` lies strictly in `ℝ_{< 0} × ℝ_{< 0}` and the complement of the
cyclic `ε`-neighborhood is not contained in `unitCircleParam '' [0, s₂]`. -/
theorem exists_s2_in_Ioo_eps_refuting_lemma_positivequads_branch {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ s₂ ∈ Set.Ioo (0 : ℝ) ε,
      ‖unitCircleParam s₂ - unitCircleParam 0‖ =
        sInf ((fun t ↦ ‖unitCircleParam t - unitCircleParam 0‖) '' Set.Icc ε (1 - ε)) / 3 ∧
      ratioPath unitCircleParam s₂ (1 / 2) 0 < 0 ∧
      ratioPath unitCircleParam s₂ (1 / 2) 1 < 0 ∧
      ¬ ((unitCircleParam '' Set.Icc 0 1) \ (cyclicArc unitCircleParam '' Set.Ioo (-ε) ε) ⊆
          unitCircleParam '' Set.Icc 0 s₂) := by
  set K : Set ℝ := Set.Icc ε (1 - ε)
  have hε_K : ε ∈ K := ⟨le_rfl, by linarith [hε.2]⟩
  have hcont : Continuous (fun t : ℝ ↦ ‖unitCircleParam t - unitCircleParam 0‖) :=
    (continuous_unitCircleParam.sub continuous_const).norm
  have hK_comp : IsCompact ((fun t ↦ ‖unitCircleParam t - unitCircleParam 0‖) '' K) :=
    isCompact_Icc.image hcont
  obtain ⟨t_m, ht_m, hm_eq⟩ := hK_comp.sInf_mem (Set.Nonempty.image _ ⟨ε, hε_K⟩)
  set m : ℝ := sInf ((fun t ↦ ‖unitCircleParam t - unitCircleParam 0‖) '' K)
  have hm_pos : 0 < m := by
    rw [← hm_eq]
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    have heq := injOn_unitCircleParam ⟨by linarith [hε.1, ht_m.1], by linarith [hε.1, ht_m.2]⟩
      ⟨le_rfl, zero_lt_one⟩ h
    linarith [hε.1, ht_m.1]
  set d : ℝ := m / 3
  have hd_pos : 0 < d := by positivity
  have hd_lt : d < m := by
    dsimp only [d]
    linarith
  have hm_le_ε : m ≤ ‖unitCircleParam ε - unitCircleParam 0‖ :=
    csInf_le hK_comp.bddBelow (Set.mem_image_of_mem _ hε_K)
  have hmem_ivt :
      d ∈ Set.Icc ‖unitCircleParam 0 - unitCircleParam 0‖
        ‖unitCircleParam ε - unitCircleParam 0‖ := by
    rw [sub_self, norm_zero]
    exact ⟨hd_pos.le, by linarith⟩
  obtain ⟨s₂, hs₂_icc, hs₂_eq⟩ :=
    intermediate_value_Icc hε.1.le hcont.continuousOn hmem_ivt
  dsimp only at hs₂_eq
  have hs₂_ne0 : s₂ ≠ 0 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hs₂_eq
    linarith
  have hs₂_neε : s₂ ≠ ε := fun h ↦ by
    rw [h] at hs₂_eq
    linarith
  have hs₂_ioo : s₂ ∈ Set.Ioo (0 : ℝ) ε :=
    ⟨lt_of_le_of_ne hs₂_icc.1 hs₂_ne0.symm, lt_of_le_of_ne hs₂_icc.2 hs₂_neε⟩
  have hneg := unitCircleParam_ratioPath_mem_negQuadrant_of_mem_Ioo_half
    ⟨hs₂_ioo.1, hs₂_ioo.2.trans hε.2⟩
  exact ⟨s₂, hs₂_ioo, hs₂_eq, hneg.1, hneg.2,
    unitCircleParam_not_subset_image_Icc_of_lt hε hs₂_ioo⟩

end LemmaPositiveQuadsCounterexample

end Papers.arxiv_2102_03953

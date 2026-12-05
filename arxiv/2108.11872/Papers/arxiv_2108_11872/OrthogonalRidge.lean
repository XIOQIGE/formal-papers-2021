module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.OrthogonalMinimax
public import Papers.arxiv_2108_11872.Setup

/-!
# Max-Min Excess Risk of Uniform Ridge Regression under Orthogonal Designs

Formalization of the exact worst-case excess risk of uniform-grid ridge regression under orthogonal
designs (Section 3.1, Appendix C.2), together with genuine-carrier counterexamples and the sharp
boundary-guarded formulation.

## Main declarations

- `Papers.arxiv_2108_11872.orthoRidgeQ`,
  `Papers.arxiv_2108_11872.orthoRidgeGrid`,
  `Papers.arxiv_2108_11872.orthoRidgeStatedRisk`: objective function $Q_{\star}(j, \tau)$,
  uniform ridge grid $\{1/k, \dots, 1\}$, and stated expression.
- `Papers.arxiv_2108_11872.ortho_ridge_maxmin_excessRisk`,
  `Papers.arxiv_2108_11872.orthoRidgeGrid_classExcessRisk_eq`,
  `Papers.arxiv_2108_11872.ortho_ridge_classExcessRisk_maxmin`: exact repaired max-min excess
  risk characterization under $1 \le \psi_- \le \psi_+ \le k$ and
  $\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$, together with its `classExcessRisk` bridge on
  `orthogonalGaussianModel`.
- `Papers.arxiv_2108_11872.ortho_ridge_counterexample_psiMin_lt_one`,
  `Papers.arxiv_2108_11872.ortho_ridge_counterexample_psiMax_gt_k`,
  `Papers.arxiv_2108_11872.ortho_ridge_counterexample_phi_neg`: counterexamples on orthogonal
  Gaussian models when any of the three boundary conditions is omitted.

## Source correspondence

- Max-min excess risk of uniform-grid ridge regression: Section 3.1 and Appendix C.2.

## Formalization Notes

See `Papers/arxiv_2108_11872/README.md` (`## Formalization Notes`) for formal counterexamples
and repaired boundary conditions for the orthogonal-design ridge max-min excess risk formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_11872

/-! ### Max-Min Excess Risk of Uniform Ridge Regression Grids -/

section RidgeMaxMin

/-- Objective function $Q_{\star}(j, \tau)$ appearing in the worst-case excess risk analysis of
uniform-grid ridge regression under orthogonal designs:
$$Q_{\star}(j, \tau) =
  \frac{a / (j + \tau)}{\sqrt{1 + a / (j + \tau)}}
  \min\left(\frac{\tau}{j + a}, \frac{1 - \tau}{j + 1 + a}\right), \qquad a = k s.$$ -/
def orthoRidgeQ (s : ℝ) (k j : ℕ) (τ : ℝ) : ℝ :=
  let a := k * s; let ratio := a / (j + τ)
  (ratio / Real.sqrt (1 + ratio)) * min (τ / (j + a)) ((1 - τ) / (j + 1 + a))

theorem orthoRidgeQ_def (s : ℝ) (k j : ℕ) (τ : ℝ) :
    orthoRidgeQ s k j τ =
      let a := k * s; let ratio := a / (j + τ)
      (ratio / Real.sqrt (1 + ratio)) * min (τ / (j + a)) ((1 - τ) / (j + 1 + a)) := rfl

@[simp, grind =]
theorem orthoRidgeQ_apply (s : ℝ) (k j : ℕ) (τ : ℝ) :
    orthoRidgeQ s k j τ =
      let a := k * s; let ratio := a / (j + τ)
      (ratio / Real.sqrt (1 + ratio)) * min (τ / (j + a)) ((1 - τ) / (j + 1 + a)) := rfl

/-- Uniform ridge regression grid $\{\lambda_m\}_{m=0}^{k-1}$ with $\lambda_m = (m + 1) / k$. -/
def orthoRidgeGrid (k : ℕ) : Finset (ℝ → ℝ) :=
  @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
    (fun m : ℕ => ridgeShrinker (((m + 1 : ℕ) : ℝ) / (k : ℝ))) (Finset.range k)

/-- Unrepaired max-min excess risk expression stated in Proposition `err` without the boundary
guards $1 \le \psi_-$, $\psi_+ \le k$, and $\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$. -/
def orthoRidgeStatedRisk (s : ℝ) (k : ℕ) (ψMin ψMax : ℝ) : ℝ :=
  let j := Nat.floor ((k : ℝ) / ψMax); let a := (k : ℝ) * s
  let φ := (k : ℝ) / ψMin - ((j : ℝ) + 1)
  let τ₁ := max ((k : ℝ) / ψMax - (j : ℝ)) ((j + a) / (2 * (j + a) + 1))
  let τ₂ := min φ (((j : ℝ) + 1 + a) / (2 * ((j : ℝ) + 1 + a) + 1))
  s⁻¹ * max (orthoRidgeQ s k j τ₁ ^ 2) (orthoRidgeQ s k (j + 1) τ₂ ^ 2)

private lemma orthoRidgeQ_pref_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a / b) / Real.sqrt (1 + a / b) = a / Real.sqrt (b * (b + a)) := by
  have hsqrt : Real.sqrt (1 + a / b) = Real.sqrt (b * (b + a)) / b := by
    rw [show 1 + a / b = b * (b + a) / b ^ 2 from by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  rw [hsqrt]; field_simp

private lemma orthoRidgeQ_sq_of_pos {s : ℝ} {k j : ℕ} {τ : ℝ}
    (ha : 0 < (k : ℝ) * s) (hjt : 0 < (j : ℝ) + τ) (hja : 0 < (j : ℝ) + (k : ℝ) * s)
    (hj1a : 0 < (j : ℝ) + 1 + (k : ℝ) * s) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    orthoRidgeQ s k j τ ^ 2 =
      min (((k : ℝ) * s) ^ 2 * τ ^ 2 /
            (((j : ℝ) + τ) * ((j : ℝ) + τ + (k : ℝ) * s) * ((j : ℝ) + (k : ℝ) * s) ^ 2))
          (((k : ℝ) * s) ^ 2 * (1 - τ) ^ 2 /
            (((j : ℝ) + τ) * ((j : ℝ) + τ + (k : ℝ) * s) *
              ((j : ℝ) + 1 + (k : ℝ) * s) ^ 2)) := by
  set a := (k : ℝ) * s
  have hpref_sq : ((a / ((j : ℝ) + τ)) / Real.sqrt (1 + a / ((j : ℝ) + τ))) ^ 2 =
      a ^ 2 / (((j : ℝ) + τ) * ((j : ℝ) + τ + a)) := by
    rw [orthoRidgeQ_pref_eq ha.le hjt, div_pow, Real.sq_sqrt (by positivity)]
  rw [orthoRidgeQ_apply, mul_pow, hpref_sq]
  have heq1 : a ^ 2 / (((j : ℝ) + τ) * ((j : ℝ) + τ + a)) * (τ / ((j : ℝ) + a)) ^ 2 =
      a ^ 2 * τ ^ 2 / (((j : ℝ) + τ) * ((j : ℝ) + τ + a) * ((j : ℝ) + a) ^ 2) := by field_simp
  have heq2 : a ^ 2 / (((j : ℝ) + τ) * ((j : ℝ) + τ + a)) *
      ((1 - τ) / ((j : ℝ) + 1 + a)) ^ 2 =
      a ^ 2 * (1 - τ) ^ 2 /
        (((j : ℝ) + τ) * ((j : ℝ) + τ + a) * ((j : ℝ) + 1 + a) ^ 2) := by field_simp
  rw [← heq1, ← heq2]
  rcases le_total (τ / ((j : ℝ) + a)) ((1 - τ) / ((j : ℝ) + 1 + a)) with hmin | hmin
  · rw [min_eq_left hmin, min_eq_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hτ0 hja.le) hmin 2)
      (div_nonneg (sq_nonneg a) (mul_pos hjt (add_pos hjt ha)).le))]
  · rw [min_eq_right hmin, min_eq_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hτ1) hj1a.le) hmin 2)
      (div_nonneg (sq_nonneg a) (mul_pos hjt (add_pos hjt ha)).le))]

private lemma orthoRidgeQ_nonneg {s : ℝ} {k j : ℕ} {τ : ℝ}
    (hs : 0 < s) (hk : 1 ≤ k) (hj : 1 ≤ j) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ orthoRidgeQ s k j τ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have ha_pos : 0 < (k : ℝ) * s := mul_pos hk_pos hs
  have hjt_pos : 0 < (j : ℝ) + τ := by linarith
  have hja_pos : 0 < (j : ℝ) + (k : ℝ) * s := by linarith
  have hj1a_pos : 0 < (j : ℝ) + 1 + (k : ℝ) * s := by linarith
  rw [orthoRidgeQ_apply]
  exact mul_nonneg (by positivity)
    (le_min (div_nonneg hτ0 hja_pos.le) (div_nonneg (sub_nonneg.mpr hτ1) hj1a_pos.le))

private lemma orthoRidgeQ_antitone_j {s : ℝ} {k j₁ j₂ : ℕ} {τ : ℝ}
    (hs : 0 < s) (hk : 1 ≤ k) (hj₁ : 1 ≤ j₁) (hj : j₁ ≤ j₂) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    orthoRidgeQ s k j₂ τ ≤ orthoRidgeQ s k j₁ τ := by
  have hj₂ : 1 ≤ j₂ := hj₁.trans hj
  have ha_pos : 0 < (k : ℝ) * s := mul_pos (Nat.cast_pos.mpr hk) hs
  have hj1_pos : (0 : ℝ) < j₁ := Nat.cast_pos.mpr hj₁
  have hj2_pos : (0 : ℝ) < j₂ := Nat.cast_pos.mpr hj₂
  have hsq : orthoRidgeQ s k j₂ τ ^ 2 ≤ orthoRidgeQ s k j₁ τ ^ 2 := by
    rw [orthoRidgeQ_sq_of_pos ha_pos (by linarith) (by linarith) (by linarith) hτ0 hτ1,
      orthoRidgeQ_sq_of_pos ha_pos (by linarith) (by linarith) (by linarith) hτ0 hτ1]
    have hj_le : (j₁ : ℝ) ≤ j₂ := Nat.cast_le.mpr hj
    exact min_le_min
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  exact (abs_le_of_sq_le_sq' hsq (orthoRidgeQ_nonneg hs hk hj₁ hτ0 hτ1)).2

private lemma orthoRidgeQ_mono_on_left {s : ℝ} {k j : ℕ} {τ₁ τ₂ : ℝ}
    (hs : 0 < s) (hk : 1 ≤ k) (hj : 1 ≤ j) (h0 : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂)
    (hstar : τ₂ ≤ ((j : ℝ) + (k : ℝ) * s) / (2 * ((j : ℝ) + (k : ℝ) * s) + 1)) :
    orthoRidgeQ s k j τ₁ ≤ orthoRidgeQ s k j τ₂ := by
  set a := (k : ℝ) * s; have ha_pos : 0 < a := mul_pos (Nat.cast_pos.mpr hk) hs
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hja_pos : 0 < (j : ℝ) + a := by linarith
  have hj1a_pos : 0 < (j : ℝ) + 1 + a := by linarith
  have hden_star : 0 < 2 * ((j : ℝ) + a) + 1 := by linarith
  have hmin_eq : ∀ τ : ℝ, 0 ≤ τ → τ ≤ ((j : ℝ) + a) / (2 * ((j : ℝ) + a) + 1) →
      orthoRidgeQ s k j τ =
        (a / ((j : ℝ) + a)) * (τ / Real.sqrt (((j : ℝ) + τ) * ((j : ℝ) + τ + a))) := by
    intro τ hτ0 hτs
    have hmin : τ / ((j : ℝ) + a) ≤ (1 - τ) / ((j : ℝ) + 1 + a) := by
      rw [div_le_div_iff₀ hja_pos hj1a_pos]; linarith [(le_div_iff₀ hden_star).mp hτs]
    dsimp only [orthoRidgeQ]
    rw [min_eq_left hmin, orthoRidgeQ_pref_eq ha_pos.le (by linarith)]; ring
  have h0₂ : 0 ≤ τ₂ := h0.trans hle
  rw [hmin_eq τ₁ h0 (hle.trans hstar), hmin_eq τ₂ h0₂ hstar]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1_pos : 0 < ((j : ℝ) + τ₁) * ((j : ℝ) + τ₁ + a) := by positivity
  have h2_pos : 0 < ((j : ℝ) + τ₂) * ((j : ℝ) + τ₂ + a) := by positivity
  have hsq : (τ₁ / Real.sqrt (((j : ℝ) + τ₁) * ((j : ℝ) + τ₁ + a))) ^ 2 ≤
      (τ₂ / Real.sqrt (((j : ℝ) + τ₂) * ((j : ℝ) + τ₂ + a))) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt h1_pos.le, Real.sq_sqrt h2_pos.le,
      div_le_div_iff₀ h1_pos h2_pos]
    have hid : τ₂ ^ 2 * (((j : ℝ) + τ₁) * ((j : ℝ) + τ₁ + a)) -
        τ₁ ^ 2 * (((j : ℝ) + τ₂) * ((j : ℝ) + τ₂ + a)) =
        (τ₂ - τ₁) * ((j : ℝ) * ((j : ℝ) + a) * (τ₁ + τ₂) + (2 * (j : ℝ) + a) * τ₁ * τ₂) := by
      ring
    linarith [mul_nonneg (sub_nonneg.mpr hle)
      (by positivity : 0 ≤ (j : ℝ) * ((j : ℝ) + a) * (τ₁ + τ₂) + (2 * (j : ℝ) + a) * τ₁ * τ₂)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma orthoRidgeQ_anti_on_right {s : ℝ} {k j : ℕ} {τ₁ τ₂ : ℝ}
    (hs : 0 < s) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hstar : ((j : ℝ) + (k : ℝ) * s) / (2 * ((j : ℝ) + (k : ℝ) * s) + 1) ≤ τ₁)
    (hle : τ₁ ≤ τ₂) (h1 : τ₂ ≤ 1) :
    orthoRidgeQ s k j τ₂ ≤ orthoRidgeQ s k j τ₁ := by
  set a := (k : ℝ) * s; have ha_pos : 0 < a := mul_pos (Nat.cast_pos.mpr hk) hs
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hja_pos : 0 < (j : ℝ) + a := by linarith
  have hj1a_pos : 0 < (j : ℝ) + 1 + a := by linarith
  have hden_star : 0 < 2 * ((j : ℝ) + a) + 1 := by linarith
  have h0 : 0 ≤ τ₁ := le_trans (by positivity) hstar; have h0₂ : 0 ≤ τ₂ := h0.trans hle
  have hmin_eq : ∀ τ : ℝ, 0 ≤ τ → ((j : ℝ) + a) / (2 * ((j : ℝ) + a) + 1) ≤ τ →
      orthoRidgeQ s k j τ =
        (a / ((j : ℝ) + 1 + a)) * ((1 - τ) / Real.sqrt (((j : ℝ) + τ) * ((j : ℝ) + τ + a))) := by
    intro τ hτ0 hτs
    have hmin : (1 - τ) / ((j : ℝ) + 1 + a) ≤ τ / ((j : ℝ) + a) := by
      rw [div_le_div_iff₀ hj1a_pos hja_pos]; linarith [(div_le_iff₀ hden_star).mp hτs]
    dsimp only [orthoRidgeQ]
    rw [min_eq_right hmin, orthoRidgeQ_pref_eq ha_pos.le (by linarith)]; ring
  rw [hmin_eq τ₂ h0₂ (hstar.trans hle), hmin_eq τ₁ h0 hstar]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp1 : 0 < ((j : ℝ) + τ₁) * ((j : ℝ) + τ₁ + a) := by positivity
  exact div_le_div₀ (sub_nonneg.mpr (hle.trans h1)) (sub_le_sub_left hle 1)
    (Real.sqrt_pos.mpr hp1) (Real.sqrt_le_sqrt (by gcongr))

private lemma orthoRidgeQ_le_clamped {s : ℝ} {k j : ℕ} {lo τ hi : ℝ}
    (hs : 0 < s) (hk : 1 ≤ k) (hj : 1 ≤ j) (hlo0 : 0 ≤ lo) (hlo : lo ≤ τ)
    (hhi : τ ≤ hi) (hhi1 : hi ≤ 1) :
    orthoRidgeQ s k j τ ≤ orthoRidgeQ s k j
      (max lo (min (((j : ℝ) + (k : ℝ) * s) / (2 * ((j : ℝ) + (k : ℝ) * s) + 1)) hi)) := by
  set τStar := ((j : ℝ) + (k : ℝ) * s) / (2 * ((j : ℝ) + (k : ℝ) * s) + 1)
  have hτ0 : 0 ≤ τ := hlo0.trans hlo; have hτ1 : τ ≤ 1 := hhi.trans hhi1
  rcases le_total τStar hi with hsi | his
  · rw [min_eq_left hsi]
    rcases le_total lo τStar with hls | hsl
    · rw [max_eq_right hls]
      rcases le_total τ τStar with hts | hst
      · exact orthoRidgeQ_mono_on_left hs hk hj hτ0 hts le_rfl
      · exact orthoRidgeQ_anti_on_right hs hk hj le_rfl hst hτ1
    · rw [max_eq_left hsl]; exact orthoRidgeQ_anti_on_right hs hk hj hsl hlo hτ1
  · rw [min_eq_right his, max_eq_right (hlo.trans hhi)]
    exact orthoRidgeQ_mono_on_left hs hk hj hτ0 hhi his

private lemma orthoRidge_filter_eq {s ψ : ℝ} {k m : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hψ : 0 < ψ) (hm : 1 ≤ m) :
    let a := (k : ℝ) * s; let b := (k : ℝ) / ψ
    orthoFilterExcessRisk ψ s ((((m : ℝ) / k) / ((m : ℝ) / k + s))) =
      s⁻¹ * (a ^ 2 * ((m : ℝ) - b) ^ 2 / (b * (b + a) * ((m : ℝ) + a) ^ 2)) := by
  intro a b; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb_pos : 0 < b := div_pos hk_pos hψ; have ha_pos : 0 < a := mul_pos hk_pos hs
  rw [orthoFilterExcessRisk_apply, show ψ = (k : ℝ) / b from by dsimp [b]; field_simp,
    show 1 + (k : ℝ) / b * s = (b + a) / b from by dsimp [a]; field_simp,
    show ((m : ℝ) / k) / ((m : ℝ) / k + s) = (m : ℝ) / ((m : ℝ) + a) from by
      dsimp [a]; field_simp]
  field_simp; ring

private lemma orthoRidge_min_eq_Q_sq {s ψ : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hψ : 0 < ψ)
    (hlo : 1 ≤ Nat.floor ((k : ℝ) / ψ)) (hhi : Nat.floor ((k : ℝ) / ψ) < k) :
    let b := (k : ℝ) / ψ; let jb := Nat.floor b; let τb := b - (jb : ℝ)
    Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s
          ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) =
      s⁻¹ * orthoRidgeQ s k jb τb ^ 2 := by
  intro b jb τb; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb_pos : 0 < b := div_pos hk_pos hψ
  have hτ0 : 0 ≤ τb := sub_nonneg.mpr (Nat.floor_le hb_pos.le)
  have hτ1 : τb < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one b)
  set a := (k : ℝ) * s; have ha_pos : 0 < a := mul_pos hk_pos hs
  have hjb_pos : (0 : ℝ) < jb := Nat.cast_pos.mpr hlo
  have hjb1_pos : (0 : ℝ) < (jb + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hb_eq : b = (jb : ℝ) + τb := by dsimp [τb]; ring
  have hsq_eq : orthoRidgeQ s k jb τb ^ 2 =
      min (a ^ 2 * ((jb : ℝ) - b) ^ 2 / (b * (b + a) * ((jb : ℝ) + a) ^ 2))
          (a ^ 2 * (((jb + 1 : ℕ) : ℝ) - b) ^ 2 /
            (b * (b + a) * (((jb + 1 : ℕ) : ℝ) + a) ^ 2)) := by
    rw [orthoRidgeQ_sq_of_pos ha_pos (by linarith) (by linarith) (by linarith) hτ0 hτ1.le,
      hb_eq.symm, show τb ^ 2 = ((jb : ℝ) - b) ^ 2 from by dsimp [τb]; ring,
      show (1 - τb) ^ 2 = (((jb + 1 : ℕ) : ℝ) - b) ^ 2 from by dsimp [τb]; push_cast; ring,
      show (jb : ℝ) + 1 + a = ((jb + 1 : ℕ) : ℝ) + a from by push_cast; ring]
  let i0 : Fin k := ⟨jb - 1, Nat.lt_of_le_of_lt (Nat.sub_le jb 1) hhi⟩; let i1 : Fin k := ⟨jb, hhi⟩
  have hi0_eq : orthoFilterExcessRisk ψ s
      ((((i0 + 1 : ℕ) : ℝ) / (k : ℝ)) / (((i0 + 1 : ℕ) : ℝ) / (k : ℝ) + s)) =
      s⁻¹ * (a ^ 2 * ((jb : ℝ) - b) ^ 2 / (b * (b + a) * ((jb : ℝ) + a) ^ 2)) := by
    have hcast : ((i0.1 : ℝ) + 1) = (jb : ℝ) := by exact_mod_cast Nat.sub_add_cancel hlo
    simp only [Nat.cast_add, Nat.cast_one, hcast]; exact orthoRidge_filter_eq hs hk hψ hlo
  have hi1_eq := orthoRidge_filter_eq hs hk hψ (m := i1.1 + 1) (Nat.succ_pos i1.1)
  refine le_antisymm ?_ ?_
  · rw [hsq_eq, mul_min_of_nonneg _ _ (inv_nonneg.mpr hs.le), ← hi0_eq, ← hi1_eq]
    exact le_min (Finset.inf'_le _ (Finset.mem_univ i0)) (Finset.inf'_le _ (Finset.mem_univ i1))
  · refine Finset.le_inf' _ _ fun m _ => ?_
    rw [orthoRidge_filter_eq hs hk hψ (Nat.succ_pos m.1), hsq_eq,
      mul_min_of_nonneg _ _ (inv_nonneg.mpr hs.le)]
    have hden_pos : 0 < b * (b + a) := mul_pos hb_pos (by linarith)
    have hmul_div : ∀ u v w z : ℝ, 0 < v → 0 < z → u / v ≤ w / z →
        a ^ 2 * u / (b * (b + a) * v) ≤ a ^ 2 * w / (b * (b + a) * z) := by
      intro u v w z hv hz huv
      rw [div_le_div_iff₀ (mul_pos hden_pos hv) (mul_pos hden_pos hz)]
      have hmul := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hv hz).mp huv)
        (mul_nonneg (sq_nonneg a) hden_pos.le)
      calc a ^ 2 * u * (b * (b + a) * z) = (a ^ 2 * (b * (b + a))) * (u * z) := by ring
        _ ≤ (a ^ 2 * (b * (b + a))) * (w * v) := hmul
        _ = a ^ 2 * w * (b * (b + a) * v) := by ring
    rcases le_or_gt (m.1 + 1) jb with hmj | hjm
    · refine min_le_of_left_le (mul_le_mul_of_nonneg_left (hmul_div _ _ _ _ (by positivity)
        (by positivity) ?_) (inv_nonneg.mpr hs.le))
      have hm_le : ((m.1 + 1 : ℕ) : ℝ) ≤ jb := Nat.cast_le.mpr hmj
      have hjb_le : (jb : ℝ) ≤ b := Nat.floor_le hb_pos.le
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (b - (jb : ℝ)) / ((jb : ℝ) + a))
        (div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith) :
          (b - (jb : ℝ)) / ((jb : ℝ) + a) ≤
            (b - ((m.1 + 1 : ℕ) : ℝ)) / (((m.1 + 1 : ℕ) : ℝ) + a)) 2
      rwa [div_pow, div_pow, show (b - (jb : ℝ)) ^ 2 = ((jb : ℝ) - b) ^ 2 from by ring,
        show (b - ((m.1 + 1 : ℕ) : ℝ)) ^ 2 = (((m.1 + 1 : ℕ) : ℝ) - b) ^ 2 from by ring] at hsq
    · refine min_le_of_right_le (mul_le_mul_of_nonneg_left (hmul_div _ _ _ _ (by positivity)
        (by positivity) ?_) (inv_nonneg.mpr hs.le))
      have hjm_le : ((jb + 1 : ℕ) : ℝ) ≤ (m.1 + 1 : ℕ) := Nat.cast_le.mpr hjm
      have hb_lt : b < ((jb + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one b
      have hid : (((m.1 + 1 : ℕ) : ℝ) - b) / (((m.1 + 1 : ℕ) : ℝ) + a) -
          (((jb + 1 : ℕ) : ℝ) - b) / (((jb + 1 : ℕ) : ℝ) + a) =
          ((((m.1 + 1 : ℕ) : ℝ) - ((jb + 1 : ℕ) : ℝ)) * (b + a)) /
            ((((m.1 + 1 : ℕ) : ℝ) + a) * (((jb + 1 : ℕ) : ℝ) + a)) := by field_simp; ring
      have h2 : (((jb + 1 : ℕ) : ℝ) - b) / (((jb + 1 : ℕ) : ℝ) + a) ≤
          (((m.1 + 1 : ℕ) : ℝ) - b) / (((m.1 + 1 : ℕ) : ℝ) + a) := by
        rw [← sub_nonneg, hid]; positivity
      have hsq := pow_le_pow_left₀
        (by positivity : 0 ≤ (((jb + 1 : ℕ) : ℝ) - b) / (((jb + 1 : ℕ) : ℝ) + a)) h2 2
      rwa [div_pow, div_pow] at hsq

/-- Exact repaired max-min excess risk theorem for uniform-grid ridge regression under orthogonal
designs: under $0 < s$, $1 \le k$, $1 \le \psi_- \le \psi_+ \le k$, and
$\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$, the worst-case best-in-class excess risk over
$\psi \in [\psi_-, \psi_+]$ equals
$$s^{-1}\max\left\{Q_{\star}(j, \tau_1^{\star})^2, Q_{\star}(j + 1, \tau_2^{\star})^2\right\},$$
and is attained at some $\psi \in [\psi_-, \psi_+]$. -/
theorem ortho_ridge_maxmin_excessRisk {s ψMin ψMax : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hψ1 : 1 ≤ ψMin) (hψ : ψMin ≤ ψMax) (hψk : ψMax ≤ k)
    (hgap : (Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1 ≤ (k : ℝ) / ψMin) :
    let j := Nat.floor ((k : ℝ) / ψMax)
    let a := (k : ℝ) * s
    let φ := (k : ℝ) / ψMin - ((j : ℝ) + 1)
    let τ₁ := max ((k : ℝ) / ψMax - (j : ℝ)) ((j + a) / (2 * (j + a) + 1))
    let τ₂ := min φ (((j : ℝ) + 1 + a) / (2 * ((j : ℝ) + 1 + a) + 1))
    (∀ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s
          ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) ≤
        s⁻¹ * max (orthoRidgeQ s k j τ₁ ^ 2) (orthoRidgeQ s k (j + 1) τ₂ ^ 2)) ∧
    (∃ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s
          ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) =
        s⁻¹ * max (orthoRidgeQ s k j τ₁ ^ 2) (orthoRidgeQ s k (j + 1) τ₂ ^ 2)) := by
  intro j a φ τ₁ τ₂; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hψMin_pos : 0 < ψMin := lt_of_lt_of_le one_pos hψ1
  have hψMax_pos : 0 < ψMax := lt_of_lt_of_le hψMin_pos hψ
  have hj_ge1 : 1 ≤ j := Nat.le_floor (by norm_num; exact (one_le_div hψMax_pos).mpr hψk)
  have hbMin_le_k : (k : ℝ) / ψMin ≤ k := div_le_self hk_pos.le hψ1
  have hj1_le_k : j + 1 ≤ k := by
    have : ((j + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact Nat.cast_le.mp this
  have ha_pos : 0 < a := mul_pos hk_pos hs
  have hstar1_lt : ((j : ℝ) + a) / (2 * ((j : ℝ) + a) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hstar2_lt : (((j : ℝ) + 1 + a) / (2 * ((j : ℝ) + 1 + a) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hτ₁_ge0 : 0 ≤ τ₁ :=
    le_trans (sub_nonneg.mpr (Nat.floor_le (by positivity))) (le_max_left _ _)
  have hτ₁_lt1 : τ₁ < 1 := max_lt (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)) hstar1_lt
  have hφ_nonneg : 0 ≤ φ := sub_nonneg.mpr hgap
  have hτ₂_ge0 : 0 ≤ τ₂ := le_min hφ_nonneg (by positivity)
  have hτ₂_lt1 : τ₂ < 1 := lt_of_le_of_lt (min_le_right _ _) hstar2_lt
  have hattain : ∀ {m : ℕ} {τ : ℝ}, 1 ≤ m → m < k → 0 ≤ τ → τ < 1 →
      (k : ℝ) / ψMax ≤ (m : ℝ) + τ → (m : ℝ) + τ ≤ (k : ℝ) / ψMin →
      ∃ ψ ∈ Set.Icc ψMin ψMax,
        Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i : Fin k => orthoFilterExcessRisk ψ s
            ((((i + 1 : ℕ) : ℝ) / (k : ℝ)) / (((i + 1 : ℕ) : ℝ) / (k : ℝ) + s))) =
          s⁻¹ * orthoRidgeQ s k m τ ^ 2 := by
    intro m τ hm1 hmk hτ0 hτ1 hlo hhi
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; have hb_pos : 0 < (m : ℝ) + τ := by linarith
    set ψ := (k : ℝ) / ((m : ℝ) + τ)
    have hψ_mem : ψ ∈ Set.Icc ψMin ψMax :=
      ⟨(le_div_iff₀ hb_pos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hψMin_pos).mp hhi),
       (div_le_iff₀ hb_pos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hψMax_pos).mp hlo)⟩
    refine ⟨ψ, hψ_mem, ?_⟩
    have hb_eq : (k : ℝ) / ψ = (m : ℝ) + τ := by dsimp [ψ]; field_simp
    have hfl : Nat.floor ((k : ℝ) / ψ) = m :=
      hb_eq ▸ (Nat.floor_eq_iff hb_pos.le).mpr ⟨by linarith, by linarith⟩
    rw [orthoRidge_min_eq_Q_sq hs hk (lt_of_lt_of_le hψMin_pos hψ_mem.1)
      (by rw [hfl]; exact hm1) (by rw [hfl]; exact hmk), hfl]; simp [hb_eq]
  refine ⟨fun ψ ⟨hψ_lo, hψ_hi⟩ => ?_, ?_⟩
  · have hψ_pos : 0 < ψ := lt_of_lt_of_le hψMin_pos hψ_lo; set b := (k : ℝ) / ψ
    have hb_ge : (k : ℝ) / ψMax ≤ b := div_le_div_of_nonneg_left hk_pos.le hψ_pos hψ_hi
    have hb_le : b ≤ (k : ℝ) / ψMin := div_le_div_of_nonneg_left hk_pos.le hψMin_pos hψ_lo
    by_cases hbk : b = k
    · have hinf_le := Finset.inf'_le (fun m : Fin k => orthoFilterExcessRisk ψ s
        ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s)))
        (Finset.mem_univ (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k))
      have hψ_one : ψ = 1 := by have hk_eq : (k : ℝ) / ψ = k := hbk; field_simp at hk_eq; linarith
      have hk1 : (((⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).1 + 1 : ℕ) : ℝ) = k := by
        exact_mod_cast Nat.sub_add_cancel hk
      rw [hk1, div_self hk_pos.ne', hψ_one, orthoFilterExcessRisk_apply,
        show (1 : ℝ) / (1 + s) - (1 + 1 * s)⁻¹ = 0 from by field_simp; ring,
        sq, mul_zero, mul_zero] at hinf_le
      rw [hψ_one]; exact hinf_le.trans (mul_nonneg (inv_nonneg.mpr hs.le)
        (le_max_of_le_left (sq_nonneg (orthoRidgeQ s k j τ₁))))
    · have hb_lt_k : b < k := lt_of_le_of_ne (hb_le.trans hbMin_le_k) hbk
      set jb := Nat.floor b; set τb := b - (jb : ℝ)
      have hj_le_jb : j ≤ jb := Nat.floor_mono hb_ge
      have hjb_ge1 : 1 ≤ jb := hj_ge1.trans hj_le_jb
      rw [orthoRidge_min_eq_Q_sq hs hk hψ_pos hjb_ge1 ((Nat.floor_lt (by positivity)).mpr hb_lt_k)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs.le)
      have hτb0 : 0 ≤ τb := sub_nonneg.mpr (Nat.floor_le (by positivity))
      have hτb1 : τb < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one b)
      rcases eq_or_lt_of_le hj_le_jb with hjb | hj_lt
      · refine le_max_of_le_left (pow_le_pow_left₀
          (orthoRidgeQ_nonneg hs hk hjb_ge1 hτb0 hτb1.le) ?_ 2)
        change orthoRidgeQ s k jb τb ≤ orthoRidgeQ s k j τ₁; rw [← hjb]
        have hlo_τ : (k : ℝ) / ψMax - (j : ℝ) ≤ τb := by
          dsimp [τb]; rw [← hjb]; exact sub_le_sub_right hb_ge _
        have hcl := orthoRidgeQ_le_clamped hs hk hj_ge1
          (sub_nonneg.mpr (Nat.floor_le (by positivity))) hlo_τ hτb1.le le_rfl
        have hmin1 : min (((j : ℝ) + (k : ℝ) * s) / (2 * ((j : ℝ) + (k : ℝ) * s) + 1)) 1 =
            ((j : ℝ) + (k : ℝ) * s) / (2 * ((j : ℝ) + (k : ℝ) * s) + 1) := min_eq_left hstar1_lt.le
        simpa only [a, τ₁, hmin1] using hcl
      · refine le_max_of_le_right (pow_le_pow_left₀
          (orthoRidgeQ_nonneg hs hk hjb_ge1 hτb0 hτb1.le) ?_ 2)
        have hj1_le_jb : j + 1 ≤ jb := hj_lt
        have hanti := orthoRidgeQ_antitone_j hs hk (by omega) hj1_le_jb hτb0 hτb1.le
        rcases eq_or_lt_of_le hj1_le_jb with hjb_eq | hj1_lt
        · have hτb_le_φ : τb ≤ φ := by
            have hb_eq : (jb : ℝ) + τb = b := by dsimp [τb]; ring
            have hcast : (jb : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hjb_eq.symm
            dsimp [φ]; linarith
          have hcl := orthoRidgeQ_le_clamped hs hk (by omega : 1 ≤ j + 1)
            le_rfl hτb0 (le_min hτb_le_φ hτb1.le) (min_le_right _ _)
          have hmin_eq : min ((((j + 1 : ℕ) : ℝ) + a) /
              (2 * (((j + 1 : ℕ) : ℝ) + a) + 1)) (min φ 1) = τ₂ := by
            dsimp [τ₂]; push_cast
            rw [min_comm φ 1, ← min_assoc, min_comm φ (((j : ℝ) + 1 + a) / _),
              min_eq_left hstar2_lt.le, min_comm]
          have hmax0 : max 0 (min ((((j + 1 : ℕ) : ℝ) + a) /
              (2 * (((j + 1 : ℕ) : ℝ) + a) + 1)) (min φ 1)) = τ₂ := by
            rw [hmin_eq, max_eq_right hτ₂_ge0]
          simpa only [a, hmax0] using hanti.trans hcl
        · have h1_le_φ : 1 ≤ φ := by
            have : ((j + 2 : ℕ) : ℝ) ≤ jb := Nat.cast_le.mpr hj1_lt
            have := Nat.floor_le (by positivity : 0 ≤ b); push_cast at *; dsimp [φ]; linarith
          have hτ₂_eq : τ₂ = (((j : ℝ) + 1 + a) / (2 * ((j : ℝ) + 1 + a) + 1)) :=
            min_eq_right (hstar2_lt.le.trans h1_le_φ)
          have hcl := orthoRidgeQ_le_clamped hs hk (by omega : 1 ≤ j + 1)
            le_rfl hτb0 hτb1.le le_rfl
          have hmax0 : max 0 (min ((((j + 1 : ℕ) : ℝ) + a) /
              (2 * (((j + 1 : ℕ) : ℝ) + a) + 1)) 1) = τ₂ := by
            rw [hτ₂_eq]; push_cast; rw [min_eq_left hstar2_lt.le, max_eq_right (by positivity)]
          simpa only [a, hmax0] using hanti.trans hcl
  · rcases le_total (orthoRidgeQ s k (j + 1) τ₂ ^ 2) (orthoRidgeQ s k j τ₁ ^ 2) with hmax | hmax
    · rw [max_eq_left hmax]; exact hattain hj_ge1 (by omega) hτ₁_ge0 hτ₁_lt1
        (by have := le_max_left ((k : ℝ) / ψMax - j) ((j + a) / (2 * (j + a) + 1)); linarith)
        (by linarith)
    · rw [max_eq_right hmax]
      rcases eq_or_lt_of_le hj1_le_k with hj1_eq | hj1_lt
      · have hk_eq : ((j + 1 : ℕ) : ℝ) = k := by exact_mod_cast hj1_eq
        push_cast at hk_eq
        have hτ₂0 : τ₂ = 0 := le_antisymm
          ((min_le_left _ _).trans_eq (by dsimp [φ]; linarith)) hτ₂_ge0
        have hq20 : orthoRidgeQ s k (j + 1) τ₂ = 0 := by
          dsimp only [orthoRidgeQ]; rw [hτ₂0, zero_div, min_eq_left (by positivity), mul_zero]
        refine ⟨ψMin, ⟨le_rfl, hψ⟩, ?_⟩; rw [hq20, sq, mul_zero, mul_zero]
        have hψMin1 : ψMin = 1 := by
          have hmul : (k : ℝ) * ψMin ≤ k := (le_div_iff₀ hψMin_pos).mp (by linarith)
          exact le_antisymm (by nlinarith) hψ1
        have hle0 : Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
            (fun m : Fin k => orthoFilterExcessRisk ψMin s
              ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) ≤ 0 := by
          rw [hψMin1]
          have hinf := Finset.inf'_le (fun m : Fin k => orthoFilterExcessRisk 1 s
            ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s)))
            (Finset.mem_univ (⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k))
          have hk1 : (((⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).1 + 1 : ℕ) : ℝ) = k := by
            exact_mod_cast Nat.sub_add_cancel hk
          rw [hk1, div_self hk_pos.ne', orthoFilterExcessRisk_apply,
            show (1 : ℝ) / (1 + s) - (1 + 1 * s)⁻¹ = 0 from by field_simp; ring] at hinf
          linarith
        exact le_antisymm hle0 (Finset.le_inf' _ _ fun m _ =>
          orthoFilterExcessRisk_nonneg hψMin_pos.le hs _)
      · have hcast : ((j + 1 : ℕ) : ℝ) + τ₂ = (j : ℝ) + 1 + τ₂ := by push_cast; ring
        exact hattain (by omega) hj1_lt hτ₂_ge0 hτ₂_lt1
          (by have := Nat.lt_floor_add_one ((k : ℝ) / ψMax); linarith)
          (by have := min_le_left φ (((j : ℝ) + 1 + a) / (2 * ((j : ℝ) + 1 + a) + 1))
              dsimp [φ] at this; linarith)

/-- Exact reduction of the best-in-class excess risk of `orthoRidgeGrid k` on
`orthogonalGaussianModel d s ψ hs hψ` to the minimum of `orthoFilterExcessRisk` over the
$k$ grid points $(m + 1) / k$. -/
theorem orthoRidgeGrid_classExcessRisk_eq (d : ℕ) [NeZero d] {s ψ : ℝ} {k : ℕ}
    (hs : 0 < s) (hψ : 0 < ψ) (hk : 1 ≤ k) :
    (orthogonalGaussianModel d s ψ hs hψ).classExcessRisk (orthoRidgeGrid k) =
      Finset.inf' Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s
          ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) := by
  classical
  set M := orthogonalGaussianModel d s ψ hs hψ
  have hM := isOrthogonalDesign_orthogonalGaussianModel d s ψ hs hψ
  have hgrid_ne : (orthoRidgeGrid k).Nonempty :=
    @Finset.Nonempty.image ℕ (ℝ → ℝ) (Classical.decEq _) (Finset.range k)
      (Finset.nonempty_range_iff.mpr (by omega)) _
  have hterm : ∀ m : ℕ, M.excessRisk (M.spectralShrinker
      (ridgeShrinker (((m + 1 : ℕ) : ℝ) / (k : ℝ)))) =
      orthoFilterExcessRisk ψ s
        ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s)) := by
    intro m; rw [excessRisk_of_isOrthogonalDesign_eq_orthoFilterExcessRisk M hM hs rfl]
    have hψM : M.ψ = ψ := rfl; rw [hψM, ridgeShrinker_apply]; congr 1; field_simp; ring
  rw [M.classExcessRisk_eq_min' (orthoRidgeGrid k) hgrid_ne]
  refine le_antisymm (Finset.le_inf' _ _ fun m _ => ?_) ?_
  · have hmem : ridgeShrinker (((m.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ∈ orthoRidgeGrid k :=
      Finset.mem_image.mpr ⟨m.1, Finset.mem_range.mpr m.2, rfl⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)).trans_eq (hterm m.1)
  · rw [Finset.le_min'_iff]; intro y hy
    obtain ⟨Φ, hΦ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hΦ
    exact (Finset.inf'_le _ (Finset.mem_univ (⟨m, Finset.mem_range.mp hm⟩ : Fin k))).trans_eq
      (hterm m).symm

/-- Exact repaired max-min best-in-class excess risk characterization for `orthoRidgeGrid k` on
`orthogonalGaussianModel`: under $0 < s$, $1 \le k$, $1 \le \psi_- \le \psi_+ \le k$, and
$\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$, the worst-case `classExcessRisk` over
$\psi \in [\psi_-, \psi_+]$ equals
$$s^{-1}\max\left\{Q_{\star}(j, \tau_1^{\star})^2, Q_{\star}(j + 1, \tau_2^{\star})^2\right\},$$
and is attained at some $\psi \in [\psi_-, \psi_+]$. -/
theorem ortho_ridge_classExcessRisk_maxmin (d : ℕ) [NeZero d] {s ψMin ψMax : ℝ} {k : ℕ}
    (hs : 0 < s) (hk : 1 ≤ k) (hψ1 : 1 ≤ ψMin) (hψ : ψMin ≤ ψMax) (hψk : ψMax ≤ k)
    (hgap : (Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1 ≤ (k : ℝ) / ψMin) :
    let j := Nat.floor ((k : ℝ) / ψMax)
    let a := (k : ℝ) * s
    let φ := (k : ℝ) / ψMin - ((j : ℝ) + 1)
    let τ₁ := max ((k : ℝ) / ψMax - (j : ℝ)) ((j + a) / (2 * (j + a) + 1))
    let τ₂ := min φ (((j : ℝ) + 1 + a) / (2 * ((j : ℝ) + 1 + a) + 1))
    (∀ (ψ : ℝ) (hψ_pos : 0 < ψ), ψ ∈ Set.Icc ψMin ψMax →
      (orthogonalGaussianModel d s ψ hs hψ_pos).classExcessRisk (orthoRidgeGrid k) ≤
        s⁻¹ * max (orthoRidgeQ s k j τ₁ ^ 2) (orthoRidgeQ s k (j + 1) τ₂ ^ 2)) ∧
    (∃ (ψ : ℝ) (hψ_pos : 0 < ψ), ψ ∈ Set.Icc ψMin ψMax ∧
      (orthogonalGaussianModel d s ψ hs hψ_pos).classExcessRisk (orthoRidgeGrid k) =
        s⁻¹ * max (orthoRidgeQ s k j τ₁ ^ 2) (orthoRidgeQ s k (j + 1) τ₂ ^ 2)) := by
  intro j a φ τ₁ τ₂
  obtain ⟨hub, ψ, hψ_mem, hex⟩ := ortho_ridge_maxmin_excessRisk hs hk hψ1 hψ hψk hgap
  have hψ_pos : 0 < ψ := lt_of_lt_of_le (lt_of_lt_of_le one_pos hψ1) hψ_mem.1
  refine ⟨fun ψ' hψ'_pos hψ'_mem => ?_, ψ, hψ_pos, hψ_mem, ?_⟩
  · rw [orthoRidgeGrid_classExcessRisk_eq d hs hψ'_pos hk]
    exact hub ψ' hψ'_mem
  · rw [orthoRidgeGrid_classExcessRisk_eq d hs hψ_pos hk]
    exact hex

private lemma orthoRidgeGrid_classExcessRisk_of_min (d : ℕ) [NeZero d]
    {s ψ val : ℝ} {k : ℕ} (hs : 0 < s) (hψ : 0 < ψ) (hk : 1 ≤ k) (m₀ : Fin k)
    (hm₀ : orthoFilterExcessRisk ψ s
      ((((m₀ + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m₀ + 1 : ℕ) : ℝ) / (k : ℝ) + s)) = val)
    (hle : ∀ m : Fin k, val ≤ orthoFilterExcessRisk ψ s
      ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) :
    (orthogonalGaussianModel d s ψ hs hψ).classExcessRisk (orthoRidgeGrid k) = val := by
  rw [orthoRidgeGrid_classExcessRisk_eq d hs hψ hk]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ m₀)).trans_eq hm₀)
    (Finset.le_inf' _ _ fun m _ => hle m)

/-- Counterexample showing that Proposition `err` fails if $1 \le \psi_-$ is weakened to
$\psi_- > k / (k + 1)$: for $k = 6$, $\psi_- = 9/10 \in (6/7, 1)$, $\psi_+ = 19/18$, and
$s = 2$, the stated formula evaluates to $1 / 2280$ while the true best-in-class excess risk at
$\psi = \psi_-$ equals $1 / 1260 > 1 / 2280$. -/
theorem ortho_ridge_counterexample_psiMin_lt_one (d : ℕ) [NeZero d] :
    let k : ℕ := 6; let ψMin : ℝ := 9 / 10; let ψMax : ℝ := 19 / 18; let s : ℝ := 2
    (k : ℝ) / (k + 1) < ψMin ∧ ψMax ≤ k ∧
      (Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1 ≤ (k : ℝ) / ψMin ∧
      orthoRidgeStatedRisk s k ψMin ψMax = 1 / 2280 ∧
      (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
        (orthoRidgeGrid k) = 1 / 1260 ∧
      orthoRidgeStatedRisk s k ψMin ψMax ≠
        (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
          (orthoRidgeGrid k) := by
  intro k ψMin ψMax s
  have hfl : Nat.floor ((k : ℝ) / ψMax) = 5 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hstated : orthoRidgeStatedRisk s k ψMin ψMax = 1 / 2280 := by
    dsimp only [orthoRidgeStatedRisk]; rw [hfl]
    rw [show max ((k : ℝ) / ψMax - ((5 : ℕ) : ℝ))
          (((5 : ℕ) + (k : ℝ) * s) / (2 * ((5 : ℕ) + (k : ℝ) * s) + 1)) = 13 / 19 from by
          norm_num [k, ψMax, s],
      show min ((k : ℝ) / ψMin - (((5 : ℕ) : ℝ) + 1))
          ((((5 : ℕ) : ℝ) + 1 + (k : ℝ) * s) / (2 * (((5 : ℕ) : ℝ) + 1 + (k : ℝ) * s) + 1)) =
          18 / 37 from by norm_num [k, ψMin, s],
      orthoRidgeQ_sq_of_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      orthoRidgeQ_sq_of_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num [k, s]
  have hclass_eq : (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
      (orthoRidgeGrid k) = 1 / 1260 :=
    orthoRidgeGrid_classExcessRisk_of_min d (by norm_num) (by norm_num) (by omega) ⟨5, by omega⟩
      (by norm_num) (fun m => by fin_cases m <;> norm_num)
  exact ⟨by norm_num, by norm_num, by rw [hfl]; norm_num, hstated, hclass_eq,
    by rw [hstated, hclass_eq]; norm_num⟩

/-- Counterexample showing that Proposition `err` fails if $\psi_+ \le k$ is omitted: for
$k = 2$, $s = 1$, $\psi_- = 1$, and $\psi_+ = 10$, the stated formula evaluates to $1 / 6$ while
the true best-in-class excess risk at $\psi = \psi_+$ equals $64 / 99 > 1 / 6$. -/
theorem ortho_ridge_counterexample_psiMax_gt_k (d : ℕ) [NeZero d] :
    let k : ℕ := 2; let s : ℝ := 1; let ψMin : ℝ := 1; let ψMax : ℝ := 10
    1 ≤ ψMin ∧ (k : ℝ) / (k + 1) < ψMin ∧
      (Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1 ≤ (k : ℝ) / ψMin ∧
      orthoRidgeStatedRisk s k ψMin ψMax = 1 / 6 ∧
      (orthogonalGaussianModel d s ψMax (by norm_num) (by norm_num)).classExcessRisk
        (orthoRidgeGrid k) = 64 / 99 ∧
      orthoRidgeStatedRisk s k ψMin ψMax ≠
        (orthogonalGaussianModel d s ψMax (by norm_num) (by norm_num)).classExcessRisk
          (orthoRidgeGrid k) := by
  intro k s ψMin ψMax
  have hfl : Nat.floor ((k : ℝ) / ψMax) = 0 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hstated : orthoRidgeStatedRisk s k ψMin ψMax = 1 / 6 := by
    dsimp only [orthoRidgeStatedRisk]; rw [hfl]
    rw [show max ((k : ℝ) / ψMax - ((0 : ℕ) : ℝ))
          (((0 : ℕ) + (k : ℝ) * s) / (2 * ((0 : ℕ) + (k : ℝ) * s) + 1)) = 2 / 5 from by
          norm_num [k, ψMax, s],
      show min ((k : ℝ) / ψMin - (((0 : ℕ) : ℝ) + 1))
          ((((0 : ℕ) : ℝ) + 1 + (k : ℝ) * s) / (2 * (((0 : ℕ) : ℝ) + 1 + (k : ℝ) * s) + 1)) =
          3 / 7 from by norm_num [k, ψMin, s],
      orthoRidgeQ_sq_of_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      orthoRidgeQ_sq_of_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num [k, s]
  have hclass_eq : (orthogonalGaussianModel d s ψMax (by norm_num) (by norm_num)).classExcessRisk
      (orthoRidgeGrid k) = 64 / 99 :=
    orthoRidgeGrid_classExcessRisk_of_min d (by norm_num) (by norm_num) (by omega) ⟨0, by omega⟩
      (by norm_num) (fun m => by fin_cases m <;> norm_num)
  exact ⟨by norm_num, by norm_num, by rw [hfl]; norm_num, hstated, hclass_eq,
    by rw [hstated, hclass_eq]; norm_num⟩

/-- Counterexample showing that Proposition `err` fails if $\lfloor k / \psi_+ \rfloor + 1 \le
k / \psi_-$ ($\phi \ge 0$) is omitted: for $k = 2$, $s = 1$, $\psi_- = 3/2$, and $\psi_+ = 8/5$,
we have $\phi = -2/3 < 0$ and the stated formula evaluates to $1 / 40$, whereas the true
best-in-class excess risk is at most $1 / 90$ for all $\psi \in [\psi_-, \psi_+]$ and equals
$1 / 90$ at $\psi = \psi_-$. -/
theorem ortho_ridge_counterexample_phi_neg (d : ℕ) [NeZero d] :
    let k : ℕ := 2; let s : ℝ := 1; let ψMin : ℝ := 3 / 2; let ψMax : ℝ := 8 / 5
    1 ≤ ψMin ∧ (k : ℝ) / (k + 1) < ψMin ∧ ψMax ≤ k ∧
      (k : ℝ) / ψMin - ((Nat.floor ((k : ℝ) / ψMax) : ℝ) + 1) = -2 / 3 ∧
      orthoRidgeStatedRisk s k ψMin ψMax = 1 / 40 ∧
      (∀ ψ ∈ Set.Icc ψMin ψMax,
        Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun m : Fin k => orthoFilterExcessRisk ψ s
            ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) ≤ 1 / 90) ∧
      (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
        (orthoRidgeGrid k) = 1 / 90 := by
  intro k s ψMin ψMax
  have hfl : Nat.floor ((k : ℝ) / ψMax) = 1 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have hstated : orthoRidgeStatedRisk s k ψMin ψMax = 1 / 40 := by
    dsimp only [orthoRidgeStatedRisk]; rw [hfl]
    have hq2 : orthoRidgeQ s k 2 (-2 / 3) ^ 2 = 1 / 40 := by
      dsimp only [orthoRidgeQ, s, k]
      rw [min_eq_left (by norm_num), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show max ((k : ℝ) / ψMax - ((1 : ℕ) : ℝ))
          (((1 : ℕ) + (k : ℝ) * s) / (2 * ((1 : ℕ) + (k : ℝ) * s) + 1)) = 3 / 7 from by
          norm_num [k, ψMax, s],
      show min ((k : ℝ) / ψMin - (((1 : ℕ) : ℝ) + 1))
          ((((1 : ℕ) : ℝ) + 1 + (k : ℝ) * s) / (2 * (((1 : ℕ) : ℝ) + 1 + (k : ℝ) * s) + 1)) =
          -2 / 3 from by norm_num [k, ψMin, s],
      orthoRidgeQ_sq_of_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), hq2]
    norm_num [k, s]
  have hbound : ∀ ψ ∈ Set.Icc ψMin ψMax,
      Finset.inf' Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun m : Fin k => orthoFilterExcessRisk ψ s
          ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s))) ≤ 1 / 90 := by
    intro ψ ⟨hψ1, hψ2⟩
    have hle := Finset.inf'_le (fun m : Fin k => orthoFilterExcessRisk ψ s
      ((((m + 1 : ℕ) : ℝ) / (k : ℝ)) / (((m + 1 : ℕ) : ℝ) / (k : ℝ) + s)))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
    have hpos : 0 < 1 + ψ := by norm_num [ψMin] at hψ1; linarith
    have hid : orthoFilterExcessRisk ψ s
        (((((0 : Fin k).1 + 1 : ℕ) : ℝ) / (k : ℝ)) /
          ((((0 : Fin k).1 + 1 : ℕ) : ℝ) / (k : ℝ) + s)) = (ψ - 2) ^ 2 / (9 * (1 + ψ)) := by
      rw [orthoFilterExcessRisk_apply, Fin.val_zero]; simp only [s, k]; field_simp; ring
    have hval : (ψ - 2) ^ 2 / (9 * (1 + ψ)) ≤ 1 / 90 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num [ψMin, ψMax] at hψ1 hψ2
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * ψ - 3)
        (by linarith : 5 * ψ - 13 ≤ 0)]
    exact hle.trans (hid ▸ hval)
  have hclass_eq : (orthogonalGaussianModel d s ψMin (by norm_num) (by norm_num)).classExcessRisk
      (orthoRidgeGrid k) = 1 / 90 :=
    orthoRidgeGrid_classExcessRisk_of_min d (by norm_num) (by norm_num) (by omega) ⟨0, by omega⟩
      (by norm_num) (fun m => by fin_cases m <;> norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by rw [hfl]; norm_num, hstated, hbound, hclass_eq⟩

end RidgeMaxMin

end Papers.arxiv_2108_11872

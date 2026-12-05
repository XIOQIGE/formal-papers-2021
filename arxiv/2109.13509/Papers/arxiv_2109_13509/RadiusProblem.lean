module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Ahuja, Asena Çetinkaya, Naveen Kumar
   Jain, "Mittag-Leffler Operator Connected with Certain Subclasses of Bazilevi\u{c} functions",
   arXiv:2109.13509 (v1), https://arxiv.org/abs/2109.13509. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.PinchukPadmanabhan
public import PaperLib.Analysis.UnivalentFunctions.PrincipalPower
public import Papers.arxiv_2109_13509.Classes

/-!
# Radius Problem for the Generalized Mittag-Leffler Bazilevič Class

Formalizes Section 3 of `arXiv:2109.13509v1` (lines 281–340): the paper's radius $r_1$
(`paperRadius`), the sharp radius $r_*$ (`sharpRadius`), rescaling commutation for
$f_R(z) = R^{-1} f(Rz)$, Theorem 3.1 for $r_*$ and $r_1$, sharpness of $r_*$
at $k = 2$, Corollary 3.2, Remark 3.3, Errata #3/#4 counterexamples, and a quadratic witness
under standard Lean axioms.

## Main declarations

- `paperRadius`, `sharpRadius`, `paperRadius_lt_sharpRadius`: radius constants and bounds.
- `mittagLefflerOp_comp_mul`, `dslope_mittagLefflerOp_comp_mul`,
  `mittagLefflerBazilevicExpr_comp_mul`: rescaling identities.
- `theorem_3_1_sharp`, `theorem_3_1`, `corollary_3_2`, `corollary_3_2_noor`, `remark_3_3`:
  Theorem 3.1 and specializations.
- `errata_4_corollary_3_2_counterexample`: Errata #4 counterexample showing `noorClass` requires
  nonvanishing $f(z)/z \neq 0$ even inside Corollary 3.2 for $k > 2$ (`k = 6`).
- `caratheodoryKernelOfOrder_add_mul_deriv_re_lt`, `theorem_3_1_sharpness_k_two`: sharpness at
  $k = 2$.
- `errata_3_one_sub_sq_ne`, `errata_3_paperRadius_not_sharp`, `nonvacuity_witness_theorem_3_1`:
  Errata #3 proofs and quadratic witness (`Papers.arxiv_2109_13509`).

## Source correspondence & errata

- `main.tex` (`arXiv:2109.13509v1`, Section 3, lines 281–340):
  Theorem 3.1 (`\label{teo3}`, `\eqref{eq:radius}`, lines 283–334), Corollary 3.2 (lines
  335–338), Remark 3.3 (lines 339–340).
- Errata #3 (lines 313–316): replacing $1 - r^2$ by $(1 - r)^2$ (`errata_3_one_sub_sq_ne`)
  yields $r_1 < r_*$, and `\eqref{eq:sharp2}` solves the Hallenbeck–Ruscheweyh ODE on all of
  $\mathbb{D}$ rather than witnessing sharpness at $r_1$ (`errata_3_paperRadius_not_sharp`).
- Errata #4 (lines 160–163, 335–338): `errata_4_corollary_3_2_counterexample` constructs
  $f \in \mathcal{A}$ with $f(z)/z \in \mathcal{P}_6(0)$ whose rescaling at $r_2 = 2 - \sqrt{3}$
  still vanishes at $w_0 \in \mathbb{D} \setminus \{0\}$ (`noorClass` fails).
-/

public section

namespace Papers.arxiv_2109_13509

open Complex Filter Metric Set Topology

/-! ### Radius Constants and Quadratic Bounds -/

/-- Radius constant $r_1$ in Theorem 3.1 (`\eqref{eq:radius}`):
$(\lambda\gamma + \vartheta - \sqrt{\lambda^2\gamma^2 + 2\lambda\gamma\vartheta}) / \vartheta$. -/
noncomputable def paperRadius (lam γ ϑ : ℝ) : ℝ :=
  (lam * γ + ϑ - Real.sqrt (lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ)) / ϑ
/-- Unapplied definitional equation for `paperRadius`. -/
theorem paperRadius_def (lam γ ϑ : ℝ) : paperRadius lam γ ϑ =
    (lam * γ + ϑ - Real.sqrt (lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ)) / ϑ := by rfl
/-- Pointwise evaluation formula for `paperRadius`. -/
@[simp, grind =] theorem paperRadius_apply (lam γ ϑ : ℝ) : paperRadius lam γ ϑ =
    (lam * γ + ϑ - Real.sqrt (lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ)) / ϑ := by rfl
/-- Sharp radius $r_*$ for Theorem 3.1, positive root of $\vartheta(1 - r^2) - 2\lambda\gamma r
= 0$: $(\sqrt{\lambda^2\gamma^2 + \vartheta^2} - \lambda\gamma) / \vartheta$. -/
noncomputable def sharpRadius (lam γ ϑ : ℝ) : ℝ :=
  (Real.sqrt (lam ^ 2 * γ ^ 2 + ϑ ^ 2) - lam * γ) / ϑ
/-- Unapplied definitional equation for `sharpRadius`. -/
theorem sharpRadius_def (lam γ ϑ : ℝ) :
    sharpRadius lam γ ϑ = (Real.sqrt (lam ^ 2 * γ ^ 2 + ϑ ^ 2) - lam * γ) / ϑ := by rfl
/-- Pointwise evaluation formula for `sharpRadius`. -/
@[simp, grind =] theorem sharpRadius_apply (lam γ ϑ : ℝ) :
    sharpRadius lam γ ϑ = (Real.sqrt (lam ^ 2 * γ ^ 2 + ϑ ^ 2) - lam * γ) / ϑ := by rfl
/-- Positivity `0 < paperRadius lam γ ϑ` when `0 ≤ lam * γ` and `0 < ϑ`. -/
theorem paperRadius_pos {lam γ ϑ : ℝ} (hlg : 0 ≤ lam * γ) (hϑ : 0 < ϑ) :
    0 < paperRadius lam γ ϑ := by
  rw [paperRadius_apply, lt_div_iff₀ hϑ, zero_mul, sub_pos]
  exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith [sq_pos_of_pos hϑ])
/-- Upper bound `paperRadius lam γ ϑ ≤ 1` when `0 ≤ lam * γ` and `0 < ϑ`. -/
theorem paperRadius_le_one {lam γ ϑ : ℝ} (hlg : 0 ≤ lam * γ) (hϑ : 0 < ϑ) :
    paperRadius lam γ ϑ ≤ 1 := by
  rw [paperRadius_apply, div_le_one hϑ]
  have := (Real.sqrt_sq hlg).symm.trans_le (Real.sqrt_le_sqrt
    (by nlinarith [mul_nonneg hlg hϑ.le] : (lam * γ) ^ 2 ≤ lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ))
  linarith
/-- Strict upper bound `paperRadius lam γ ϑ < 1` when `0 < lam * γ` and `0 < ϑ`. -/
theorem paperRadius_lt_one {lam γ ϑ : ℝ} (hlg : 0 < lam * γ) (hϑ : 0 < ϑ) :
    paperRadius lam γ ϑ < 1 := by
  rw [paperRadius_apply, div_lt_one hϑ]
  have := (Real.sqrt_sq hlg.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _)
    (by nlinarith [mul_pos hlg hϑ] : (lam * γ) ^ 2 < lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ))
  linarith
/-- Positivity `0 < sharpRadius lam γ ϑ` when `0 ≤ lam * γ` and `0 < ϑ`. -/
theorem sharpRadius_pos {lam γ ϑ : ℝ} (hlg : 0 ≤ lam * γ) (hϑ : 0 < ϑ) :
    0 < sharpRadius lam γ ϑ := by
  rw [sharpRadius_apply, lt_div_iff₀ hϑ, zero_mul, sub_pos]
  exact (Real.sqrt_sq hlg).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hϑ]))
/-- Upper bound `sharpRadius lam γ ϑ ≤ 1` when `0 ≤ lam * γ` and `0 < ϑ`. -/
theorem sharpRadius_le_one {lam γ ϑ : ℝ} (hlg : 0 ≤ lam * γ) (hϑ : 0 < ϑ) :
    sharpRadius lam γ ϑ ≤ 1 := by
  rw [sharpRadius_apply, div_le_one hϑ]
  have := (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hlg hϑ.le] :
    lam ^ 2 * γ ^ 2 + ϑ ^ 2 ≤ (lam * γ + ϑ) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
  linarith
private lemma sharpRadius_mul_add_sq {lam γ ϑ : ℝ} (hϑ : 0 < ϑ) :
    (ϑ * sharpRadius lam γ ϑ + lam * γ) ^ 2 = lam ^ 2 * γ ^ 2 + ϑ ^ 2 := by
  rw [sharpRadius_apply, mul_div_cancel₀ _ hϑ.ne', sub_add_cancel]
  exact Real.sq_sqrt (by positivity)
private lemma mul_sub_sq_eq_diff_sq {lam γ ϑ r : ℝ} :
    ϑ * (ϑ * (1 - r ^ 2) - 2 * (lam * γ) * r) =
      (lam ^ 2 * γ ^ 2 + ϑ ^ 2) - (ϑ * r + lam * γ) ^ 2 := by ring
/-- Quadratic characterization of `sharpRadius` on `Set.Ico 0 1`:
`0 < 1 - 2 * lam * γ * r / (ϑ * (1 - r ^ 2)) ↔ r < sharpRadius lam γ ϑ`. -/
theorem one_sub_two_mul_div_pos_iff_lt_sharpRadius {lam γ ϑ r : ℝ} (hlg : 0 ≤ lam * γ)
    (hϑ : 0 < ϑ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < 1 - 2 * lam * γ * r / (ϑ * (1 - r ^ 2)) ↔ r < sharpRadius lam γ ϑ := by
  have hden : 0 < ϑ * (1 - r ^ 2) := mul_pos hϑ (by nlinarith [hr.1, hr.2])
  have hnn₁ : 0 ≤ ϑ * r + lam * γ := by nlinarith [hr.1]
  have hnn₂ : 0 ≤ ϑ * sharpRadius lam γ ϑ + lam * γ := by nlinarith [(sharpRadius_pos hlg hϑ).le]
  rw [sub_pos, div_lt_one hden, ← sub_pos, show 2 * lam * γ * r = 2 * (lam * γ) * r by ring]
  calc 0 < ϑ * (1 - r ^ 2) - 2 * (lam * γ) * r
      ↔ 0 < ϑ * (ϑ * (1 - r ^ 2) - 2 * (lam * γ) * r) :=
          ⟨fun h ↦ mul_pos hϑ h, fun h ↦ pos_of_mul_pos_right h hϑ.le⟩
    _ ↔ (ϑ * r + lam * γ) ^ 2 < (ϑ * sharpRadius lam γ ϑ + lam * γ) ^ 2 := by
          rw [mul_sub_sq_eq_diff_sq, sharpRadius_mul_add_sq hϑ, sub_pos]
    _ ↔ ϑ * r + lam * γ < ϑ * sharpRadius lam γ ϑ + lam * γ :=
          ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hnn₂ h, fun h ↦ pow_lt_pow_left₀ h hnn₁ (by norm_num)⟩
    _ ↔ r < sharpRadius lam γ ϑ := ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
private lemma sharpRadius_lt_iff_sub_lt_zero {lam γ ϑ r : ℝ} (hlg : 0 ≤ lam * γ)
    (hϑ : 0 < ϑ) (hr : 0 ≤ r) :
    sharpRadius lam γ ϑ < r ↔ 1 - r ^ 2 - 2 * (lam * γ / ϑ) * r < 0 := by
  have hnn₁ : 0 ≤ ϑ * sharpRadius lam γ ϑ + lam * γ := by nlinarith [(sharpRadius_pos hlg hϑ).le]
  have hnn₂ : 0 ≤ ϑ * r + lam * γ := by nlinarith
  have h1 : sharpRadius lam γ ϑ < r ↔
      (ϑ * sharpRadius lam γ ϑ + lam * γ) ^ 2 < (ϑ * r + lam * γ) ^ 2 :=
    ⟨fun h ↦ pow_lt_pow_left₀ (by nlinarith) hnn₁ (by norm_num),
     fun h ↦ by nlinarith [lt_of_pow_lt_pow_left₀ 2 hnn₂ h]⟩
  rw [h1, sharpRadius_mul_add_sq hϑ, ← sub_neg, ← mul_sub_sq_eq_diff_sq,
    show ϑ * (ϑ * (1 - r ^ 2) - 2 * (lam * γ) * r) =
      ϑ * ϑ * (1 - r ^ 2 - 2 * (lam * γ / ϑ) * r) by field_simp [hϑ.ne']]
  exact ⟨fun h ↦ neg_of_mul_neg_right h (mul_pos hϑ hϑ).le,
    fun h ↦ mul_neg_of_pos_of_neg (mul_pos hϑ hϑ) h⟩
/-- Strict comparison `paperRadius lam γ ϑ < sharpRadius lam γ ϑ` when `0 < lam * γ` and
`0 < ϑ`. -/
theorem paperRadius_lt_sharpRadius {lam γ ϑ : ℝ} (hlg : 0 < lam * γ) (hϑ : 0 < ϑ) :
    paperRadius lam γ ϑ < sharpRadius lam γ ϑ := by
  set r₁ := paperRadius lam γ ϑ
  have hr₁_pos := paperRadius_pos hlg.le hϑ; have hr₁_lt := paperRadius_lt_one hlg hϑ
  have hsqrt : Real.sqrt (lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ) = lam * γ + ϑ * (1 - r₁) := by
    rw [show r₁ = paperRadius lam γ ϑ from rfl, paperRadius_apply, mul_sub, mul_one,
      mul_div_cancel₀ _ hϑ.ne']; ring
  have hsq : lam ^ 2 * γ ^ 2 + 2 * lam * γ * ϑ = (lam * γ + ϑ * (1 - r₁)) ^ 2 := by
    rw [← hsqrt, Real.sq_sqrt (by nlinarith [mul_pos hlg hϑ])]
  have hquad₁ : 2 * lam * γ * r₁ = ϑ * (1 - r₁) ^ 2 := by
    linarith [(mul_eq_zero.mp (by linarith :
      ϑ * (ϑ * (1 - r₁) ^ 2 - 2 * lam * γ * r₁) = 0)).resolve_left hϑ.ne']
  have hpos : 0 < 1 - 2 * lam * γ * r₁ / (ϑ * (1 - r₁ ^ 2)) := by
    rw [sub_pos, div_lt_one (mul_pos hϑ (by nlinarith)), hquad₁]
    nlinarith [mul_pos hr₁_pos (sub_pos.mpr hr₁_lt)]
  exact (one_sub_two_mul_div_pos_iff_lt_sharpRadius hlg.le hϑ ⟨hr₁_pos.le, hr₁_lt⟩).mp hpos
/-- Non-strict comparison `paperRadius lam γ ϑ ≤ sharpRadius lam γ ϑ` for `0 ≤ lam * γ` and
`0 < ϑ`. -/
theorem paperRadius_le_sharpRadius {lam γ ϑ : ℝ} (hlg : 0 ≤ lam * γ) (hϑ : 0 < ϑ) :
    paperRadius lam γ ϑ ≤ sharpRadius lam γ ϑ := by
  rcases hlg.eq_or_lt with h0 | hpos
  · rw [paperRadius_apply, sharpRadius_apply, show lam ^ 2 * γ ^ 2 = (lam * γ) ^ 2 by ring,
      show 2 * lam * γ * ϑ = 2 * (lam * γ) * ϑ by ring, ← h0]; simp [Real.sqrt_sq hϑ.le]
  · exact (paperRadius_lt_sharpRadius hpos hϑ).le

/-! ### Rescaling Commutation Lemmas -/

private lemma isNormalizedAnalytic_comp_mul {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * z)) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hmaps : MapsTo (fun z : ℂ ↦ (R : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hR1).trans_lt (mem_ball_zero_iff.mp hz)
  have hf0 : HasDerivAt f 1 ((R : ℂ) * 0) := by
    simpa [hf.deriv_zero] using (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hd0 := ((hf0.comp (0 : ℂ) (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ))
    ).const_mul (R : ℂ)⁻¹).congr_deriv (by rw [one_mul, inv_mul_cancel₀ hR_ne])
  exact Complex.isNormalizedAnalytic_iff.mpr
    ⟨(hf.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps
      ).const_mul _, by simp [hf.map_zero], hd0.deriv⟩
private lemma dslope_mittagLefflerOp_zero_zero_one_eqOn (lam : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    Set.EqOn (dslope (mittagLefflerOp 0 lam 0 1 f) 0) (dslope f 0) (Metric.ball 0 1) :=
  fun z hz ↦ by
    have heq := mittagLefflerOp_zero_zero_one_eqOn lam hf
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        heq hz, heq (mem_ball_self one_pos)]
private lemma isPinchukPadmanabhan_dslope_zero_one {lam k ϑ ρ : ℝ} {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hp : Complex.IsPinchukPadmanabhan k ρ (fun z ↦ dslope f 0 z ^ (ϑ : ℂ))) :
    Complex.IsPinchukPadmanabhan k ρ
      (fun z ↦ dslope (mittagLefflerOp 0 lam 0 1 f) 0 z ^ (ϑ : ℂ)) :=
  hp.congr fun z hz ↦ by dsimp only; rw [dslope_mittagLefflerOp_zero_zero_one_eqOn lam hf hz]
private lemma isNormalizedAnalytic_mul_dslope {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1) :
    IsNormalizedAnalytic (fun z ↦ z * q z) ∧
      Set.EqOn (dslope (fun z ↦ z * q z) 0) q (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ z * q z
  have hq_at := (hq.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hd0 : deriv f 0 = 1 := by simpa [f, hq0] using ((hasDerivAt_id' (0 : ℂ)).fun_mul hq_at).deriv
  have hf : IsNormalizedAnalytic f :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hq, by simp [f], hd0⟩
  refine ⟨hf, fun z _ ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, hd0, hq0]
  · rw [hf.dslope_eq_div hz0]; dsimp only [f]; field_simp [hz0]
/-- Commutation of `mittagLefflerOp` with concentric-disc rescaling
$f_R(z) = R^{-1} f(Rz)$ ($0 < R \le 1$). -/
theorem mittagLefflerOp_comp_mul (m : ℕ) (lam : ℝ) (α β : ℂ) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R ≤ 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (z : ℂ) :
    mittagLefflerOp m lam α β (fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w)) z =
      (R : ℂ)⁻¹ * mittagLefflerOp m lam α β f ((R : ℂ) * z) := by
  have hcoeff : ∀ n : ℕ, taylorCoeffZero (fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w)) n =
      (R : ℂ)⁻¹ * taylorCoeffZero f n * (R : ℂ) ^ n :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball fun w hw ↦ by
      have hRw : (R : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
        exact (mul_le_of_le_one_left (norm_nonneg w) hR1).trans_lt (mem_ball_zero_iff.mp hw)
      exact ((hasSum_taylorCoeffZero_mul_pow hf hRw).mul_left (R : ℂ)⁻¹).congr_fun fun n ↦ by
        rw [mul_pow]; ring
  rw [mittagLefflerOp_apply, mittagLefflerOp_apply, ← tsum_mul_left]
  congr 1 with n; rw [hcoeff n, mul_pow]; ring
/-- Commutation of `dslope (mittagLefflerOp m lam α β ·) 0` with concentric-disc rescaling
$f_R(z) = R^{-1} f(Rz)$ ($0 < R \le 1$). -/
theorem dslope_mittagLefflerOp_comp_mul (m : ℕ) (lam : ℝ) {α : ℂ} (hα : 0 < α.re ∨ α = 0)
    {β : ℂ} (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (z : ℂ) :
    dslope (mittagLefflerOp m lam α β (fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w))) 0 z =
      dslope (mittagLefflerOp m lam α β f) 0 ((R : ℂ) * z) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  by_cases hz : z = 0
  · subst hz; simp only [mul_zero, dslope_same]
    have heq : Set.EqOn (mittagLefflerOp m lam α β (fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w)))
        (fun w ↦ (R : ℂ)⁻¹ * mittagLefflerOp m lam α β f ((R : ℂ) * w)) (Metric.ball 0 1) :=
      fun w _ ↦ mittagLefflerOp_comp_mul m lam α β hR0 hR1 hf w
    rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
    have hE0 : HasDerivAt (mittagLefflerOp m lam α β f)
        (deriv (mittagLefflerOp m lam α β f) 0) ((R : ℂ) * 0) := by
      simpa using ((differentiableOn_mittagLefflerOp m lam hα hβ hf).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    exact (((hE0.comp (0 : ℂ) (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ))
      ).const_mul (R : ℂ)⁻¹).congr_deriv (by rw [mul_left_comm, inv_mul_cancel₀ hR_ne, mul_one])
      ).deriv
  · have hRz : (R : ℂ) * z ≠ 0 := mul_ne_zero hR_ne hz
    rw [dslope_of_ne _ hz, dslope_of_ne _ hRz, slope_def_field, slope_def_field,
      mittagLefflerOp_zero_arg, mittagLefflerOp_zero_arg]
    simp only [sub_zero, mittagLefflerOp_comp_mul m lam α β hR0 hR1 hf z]; field_simp [hR_ne, hz]
/-- Commutation of `mittagLefflerBazilevicExpr` with concentric-disc rescaling
$f_R(z) = R^{-1} f(Rz)$ ($0 < R \le 1$). -/
theorem mittagLefflerBazilevicExpr_comp_mul (m : ℕ) (lam : ℝ) {α : ℂ} (hα : 0 < α.re ∨ α = 0)
    {β : ℂ} (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (γ : ℂ) (ϑ : ℝ) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R ≤ 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (z : ℂ) :
    mittagLefflerBazilevicExpr m lam α β γ ϑ (fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w)) z =
      mittagLefflerBazilevicExpr m lam α β γ ϑ f ((R : ℂ) * z) := by
  rw [mittagLefflerBazilevicExpr_apply, mittagLefflerBazilevicExpr_apply,
    dslope_mittagLefflerOp_comp_mul m lam hα hβ hR0 hR1 hf z,
    dslope_mittagLefflerOp_comp_mul (m + 1) lam hα hβ hR0 hR1 hf z]

/-! ### Theorem 3.1 (Sharp Radius and Paper Radius) -/

private lemma isCaratheodoryOfOrderOnBall_add_mul_deriv {ρ c R : ℝ} (hρ : ρ < 1) (hc : 0 ≤ c)
    (hR1 : R ≤ 1) (hquad : ∀ r ∈ Set.Ico (0 : ℝ) R, 0 < 1 - 2 * c * r / (1 - r ^ 2))
    {q : ℂ → ℂ} (hq : Complex.IsCaratheodoryOfOrder ρ q) :
    Complex.IsCaratheodoryOfOrderOnBall ρ R (fun z ↦ q z + (c : ℂ) * (z * deriv q z)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hdiff1 : DifferentiableOn ℂ (fun z ↦ q z + (c : ℂ) * (z * deriv q z)) (Metric.ball 0 1) :=
    hq.differentiableOn.add
      ((differentiableOn_id.mul (hq.differentiableOn.deriv isOpen_ball)).const_mul _)
  refine Complex.isCaratheodoryOfOrderOnBall_iff.mpr
    ⟨hdiff1.mono (Metric.ball_subset_ball hR1), by simp [hq.map_zero], fun z hz ↦ ?_⟩
  have hz₁ := Metric.ball_subset_ball hR1 hz
  let p : ℂ → ℂ := fun w ↦ (q w - (ρ : ℂ)) / ((1 - ρ : ℝ) : ℂ)
  have hp := (Complex.isCaratheodoryOfOrder_iff_isNormalizedCaratheodory hρ).mp hq
  have hp_deriv := (Complex.isNormalizedCaratheodory_iff.mp hp).1
    |>.norm_deriv_le_two_mul_re_div_one_sub_norm_sq hz₁
  have hp_at := ((hq.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₁)
    ).hasDerivAt.sub_const (ρ : ℂ)).div_const ((1 - ρ : ℝ) : ℂ)
  have h1ρ_ne : ((1 - ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ρ.ne'
  have hre_comb : (q z + (c : ℂ) * (z * deriv q z)).re =
      ρ + (1 - ρ) * (p z + (c : ℂ) * (z * deriv p z)).re := by
    rw [show q z + (c : ℂ) * (z * deriv q z) =
      (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * (p z + (c : ℂ) * (z * deriv p z)) by
        rw [show deriv q z = ((1 - ρ : ℝ) : ℂ) * deriv p z by
          rw [hp_at.deriv, mul_div_cancel₀ _ h1ρ_ne],
          show q z = (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) * p z by
          dsimp [p]; rw [mul_div_cancel₀ _ h1ρ_ne, add_sub_cancel]]; ring,
      add_re, ofReal_re, re_ofReal_mul]
  have hzd_re : -(‖z‖ * (2 * (p z).re / (1 - ‖z‖ ^ 2))) ≤ (z * deriv p z).re := by
    have h2 := (norm_mul z (deriv p z)).trans_le
      (mul_le_mul_of_nonneg_left hp_deriv (norm_nonneg z))
    linarith [neg_abs_le (z * deriv p z).re, Complex.abs_re_le_norm (z * deriv p z)]
  have hpos_p : 0 < (p z + (c : ℂ) * (z * deriv p z)).re := by
    rw [add_re, re_ofReal_mul]
    have hmul_ge := mul_le_mul_of_nonneg_left hzd_re hc
    have hfac : (p z).re - c * (‖z‖ * (2 * (p z).re / (1 - ‖z‖ ^ 2))) =
        (p z).re * (1 - 2 * c * ‖z‖ / (1 - ‖z‖ ^ 2)) := by ring
    linarith [mul_pos (hp.re_pos hz₁) (hquad ‖z‖ ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩)]
  rw [hre_comb]; nlinarith [mul_pos h1ρ hpos_p]
private lemma inMittagLefflerBazilevic_comp_mul_of_onBall (m : ℕ) (lam : ℝ) {α : ℂ}
    (hα : 0 < α.re ∨ α = 0) {β : ℂ} (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) (γ : ℂ)
    {k ϑ ρ R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hball : Complex.IsPinchukPadmanabhanOnBall k ρ R
      (mittagLefflerBazilevicExpr m lam α β γ ϑ f)) :
    InMittagLefflerBazilevic m lam α β γ k ϑ ρ (fun z ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * z)) :=
  (inMittagLefflerBazilevic_iff m lam α β γ k ϑ ρ _).mpr
    ⟨isNormalizedAnalytic_comp_mul hR0 hR1 hf,
      ((Complex.isPinchukPadmanabhanOnBall_iff_comp_mul hR0).mp hball).congr fun z _ ↦
        (mittagLefflerBazilevicExpr_comp_mul m lam hα hβ γ ϑ hR0 hR1 hf.differentiableOn z).symm⟩
/-- **Sharp radius version of Theorem 3.1**: if $f \in \mathcal{A}$ satisfies
$(\mathcal{E}^m_{\lambda,\alpha,\beta} f(z) / z)^\vartheta \in \mathcal{P}_k(\rho)$ with
$\alpha n + \beta \notin -\mathbb{N}$, then $f$ satisfies the
$\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$ condition on
$|z| < r_* = \mathrm{sharpRadius}\ \lambda\ \gamma\ \vartheta$. -/
theorem theorem_3_1_sharp (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {α : ℂ} (hα : 0 < α.re ∨ α = 0)
    {β : ℂ} (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {k ϑ ρ γ : ℝ} (hk : 2 ≤ k)
    (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ : 0 ≤ γ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hp : Complex.IsPinchukPadmanabhan k ρ
      (fun z ↦ dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ))) :
    let R := sharpRadius lam γ ϑ
    Complex.IsPinchukPadmanabhanOnBall k ρ R
        (mittagLefflerBazilevicExpr m lam α β (γ : ℂ) ϑ f) ∧
      InMittagLefflerBazilevic m lam α β (γ : ℂ) k ϑ ρ
        (fun z ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * z)) := by
  intro R
  have hlg : 0 ≤ lam * γ := mul_nonneg hlam hγ
  have hR0 := sharpRadius_pos hlg hϑ; have hR1 := sharpRadius_le_one hlg hϑ
  let g : ℂ → ℂ := dslope (mittagLefflerOp m lam α β f) 0
  let q : ℂ → ℂ := fun z ↦ g z ^ (ϑ : ℂ)
  have hE := isNormalizedAnalytic_mittagLefflerOp m lam hα hβ hf
  have hdich := Complex.cpow_dichotomy_of_continuousOn_cpow one_pos hϑ hE.differentiableOn_dslope
    hE.dslope_zero hp.differentiableOn.continuousOn
  let c : ℝ := lam * γ / ϑ
  have hquad : ∀ r ∈ Set.Ico (0 : ℝ) R, 0 < 1 - 2 * c * r / (1 - r ^ 2) := fun r hr ↦ by
    rw [show 2 * c * r / (1 - r ^ 2) = 2 * lam * γ * r / (ϑ * (1 - r ^ 2)) by
      dsimp only [c]; field_simp [hϑ.ne']]
    exact (one_sub_two_mul_div_pos_iff_lt_sharpRadius hlg hϑ ⟨hr.1, hr.2.trans_le hR1⟩).mpr hr.2
  obtain ⟨q₁, q₂, hq₁, hq₂, hrep⟩ :=
    (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder hk hρ).mp hp
  let H₁ : ℂ → ℂ := fun z ↦ q₁ z + (c : ℂ) * (z * deriv q₁ z)
  let H₂ : ℂ → ℂ := fun z ↦ q₂ z + (c : ℂ) * (z * deriv q₂ z)
  have hball : Complex.IsPinchukPadmanabhanOnBall k ρ R
      (mittagLefflerBazilevicExpr m lam α β (γ : ℂ) ϑ f) := by
    refine (Complex.isPinchukPadmanabhanOnBall_iff_exists_isCaratheodoryOfOrderOnBall hk hρ hR0
      ).mpr ⟨H₁, H₂,
        isCaratheodoryOfOrderOnBall_add_mul_deriv hρ (div_nonneg hlg hϑ.le) hR1 hquad hq₁,
        isCaratheodoryOfOrderOnBall_add_mul_deriv hρ (div_nonneg hlg hϑ.le) hR1 hquad hq₂,
        fun z hz ↦ ?_⟩
    have hz₁ := Metric.ball_subset_ball hR1 hz
    have hderiv_q : deriv q z =
        ((k / 4 + 1 / 2 : ℝ) : ℂ) * deriv q₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * deriv q₂ z := by
      rw [((show Set.EqOn q (fun w ↦ ((k / 4 + 1 / 2 : ℝ) : ℂ) * q₁ w -
        ((k / 4 - 1 / 2 : ℝ) : ℂ) * q₂ w) (Metric.ball 0 1) from hrep).eventuallyEq_of_mem
        (isOpen_ball.mem_nhds hz₁)).deriv_eq]
      exact (((hq₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₁)).hasDerivAt
        |>.const_mul _).sub ((hq₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz₁)
        ).hasDerivAt.const_mul _)).deriv
    change mittagLefflerBazilevicExpr m lam α β (γ : ℂ) ϑ f z =
      ((k / 4 + 1 / 2 : ℝ) : ℂ) * H₁ z - ((k / 4 - 1 / 2 : ℝ) : ℂ) * H₂ z
    rw [mittagLefflerBazilevicExpr_eq_dslope_recurrence m lam hα hβ (γ : ℂ) ϑ
      hf.differentiableOn hz₁]
    change (1 - (γ : ℂ)) * g z ^ (ϑ : ℂ) +
        (γ : ℂ) * (g z + (lam : ℂ) * z * deriv g z) * g z ^ ((ϑ - 1 : ℝ) : ℂ) = _
    rw [Complex.bazilevicExpr_eq_add_mul_deriv (lam := (lam : ℂ)) (γ := (γ : ℂ)) hϑ
      hE.differentiableOn_dslope hdich hz₁,
      show (lam : ℂ) * (γ : ℂ) / (ϑ : ℂ) = (c : ℂ) by dsimp [c]; push_cast; rfl, hderiv_q]
    change g z ^ (ϑ : ℂ) + (c : ℂ) * (z * (((k / 4 + 1 / 2 : ℝ) : ℂ) * deriv q₁ z -
      ((k / 4 - 1 / 2 : ℝ) : ℂ) * deriv q₂ z)) = _
    rw [hrep z hz₁]; dsimp only [H₁, H₂]; ring
  exact ⟨hball, inMittagLefflerBazilevic_comp_mul_of_onBall m lam hα hβ (γ : ℂ) hR0 hR1 hf hball⟩
/-- **Theorem 3.1**: if $f \in \mathcal{A}$ satisfies
$(\mathcal{E}^m_{\lambda,\alpha,\beta} f(z) / z)^\vartheta \in \mathcal{P}_k(\rho)$ with
$\alpha n + \beta \notin -\mathbb{N}$, then $f$ satisfies
$\mathcal{M}^{m,\gamma}_{\lambda,\alpha,\beta}(k,\vartheta,\rho)$ for
$|z| < r_1 = \mathrm{paperRadius}\ \lambda\ \gamma\ \vartheta$. -/
theorem theorem_3_1 (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {α : ℂ} (hα : 0 < α.re ∨ α = 0)
    {β : ℂ} (hβ : ∀ n k : ℕ, α * (n : ℂ) + β ≠ -(k : ℂ)) {k ϑ ρ γ : ℝ} (hk : 2 ≤ k)
    (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ : 0 ≤ γ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hp : Complex.IsPinchukPadmanabhan k ρ
      (fun z ↦ dslope (mittagLefflerOp m lam α β f) 0 z ^ (ϑ : ℂ))) :
    let R := paperRadius lam γ ϑ
    Complex.IsPinchukPadmanabhanOnBall k ρ R
        (mittagLefflerBazilevicExpr m lam α β (γ : ℂ) ϑ f) ∧
      InMittagLefflerBazilevic m lam α β (γ : ℂ) k ϑ ρ
        (fun z ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * z)) := by
  intro R; have hlg : 0 ≤ lam * γ := mul_nonneg hlam hγ
  have hball := (theorem_3_1_sharp m hlam hα hβ hk hϑ hρ hγ hf hp).1.mono_radius
    (paperRadius_le_sharpRadius hlg hϑ)
  exact ⟨hball, inMittagLefflerBazilevic_comp_mul_of_onBall m lam hα hβ (γ : ℂ)
    (paperRadius_pos hlg hϑ) (paperRadius_le_one hlg hϑ) hf hball⟩
/-- **Corollary 3.2**: specialization of Theorem 3.1 to $m = 0$, $\lambda = 1$, $\alpha = 0$, and
$\beta = 1$ with radius $r_2 = (\gamma + \vartheta - \sqrt{\gamma^2 + 2\gamma\vartheta}) /
\vartheta$. -/
theorem corollary_3_2 {k ϑ ρ γ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ : 0 ≤ γ)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hp : Complex.IsPinchukPadmanabhan k ρ (fun z ↦ dslope f 0 z ^ (ϑ : ℂ))) :
    let R : ℝ := (γ + ϑ - Real.sqrt (γ ^ 2 + 2 * γ * ϑ)) / ϑ
    R = paperRadius 1 γ ϑ ∧
      Complex.IsPinchukPadmanabhanOnBall k ρ R (mittagLefflerBazilevicExpr 0 1 0 1 (γ : ℂ) ϑ f) ∧
      InMittagLefflerBazilevic 0 1 0 1 (γ : ℂ) k ϑ ρ
        (fun z ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * z)) := by
  intro R; have hR : R = paperRadius 1 γ ϑ := by simp [R, paperRadius_apply]
  have hthm := theorem_3_1 0 zero_le_one (Or.inr rfl)
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
    hk hϑ hρ hγ hf (isPinchukPadmanabhan_dslope_zero_one hf hp)
  rw [← hR] at hthm; exact ⟨hR, hthm.1, hthm.2⟩
/-- Noor-class form of Corollary 3.2 when $f(z)/z \ne 0$ on $|z| < r_2$. -/
theorem corollary_3_2_noor {k ϑ ρ γ : ℝ} (hk : 2 ≤ k) (hϑ : 0 < ϑ) (hρ : ρ < 1) (hγ : 0 ≤ γ)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hp : Complex.IsPinchukPadmanabhan k ρ (fun z ↦ dslope f 0 z ^ (ϑ : ℂ)))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) (paperRadius 1 γ ϑ), dslope f 0 z ≠ 0) :
    let R := paperRadius 1 γ ϑ
    noorClass (γ : ℂ) k ϑ ρ (fun z ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * z)) := by
  intro R
  have hR0 := paperRadius_pos (by linarith : 0 ≤ 1 * γ) hϑ
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hcor := corollary_3_2 hk hϑ hρ hγ hf hp
  have hfR := isNormalizedAnalytic_comp_mul hR0 (paperRadius_le_one (by linarith) hϑ) hf
  have hne_R : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w)) 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfR.dslope_zero]; exact one_ne_zero
    · rw [hfR.dslope_eq_div hz0]
      have hRz : (R : ℂ) * z ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
        exact mul_lt_of_lt_one_right hR0 (mem_ball_zero_iff.mp hz)
      have hne_z := hne ((R : ℂ) * z) hRz
      rwa [hf.dslope_eq_div (mul_ne_zero hR_ne hz0), show f ((R : ℂ) * z) / ((R : ℂ) * z) =
        ((R : ℂ)⁻¹ * f ((R : ℂ) * z)) / z by field_simp [hR_ne, hz0]] at hne_z
  have hin := hcor.2.2; rw [hcor.1] at hin; exact (example_1_4 (γ : ℂ) k ϑ ρ hne_R).mp hin
/-- **Remark 3.3**: specialization to $m = \alpha = 0$, $\gamma = \beta = \lambda = \vartheta = 1$,
and $k = 2$, matching Noor et al. (2009) at $r_1 = 2 - \sqrt{3}$ while extending to
$r_* = \sqrt{2} - 1$. -/
theorem remark_3_3 {ρ : ℝ} (hρ : ρ < 1) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hp : Complex.IsPinchukPadmanabhan 2 ρ (dslope f 0)) :
    paperRadius 1 1 1 = 2 - Real.sqrt 3 ∧
      sharpRadius 1 1 1 = Real.sqrt 2 - 1 ∧
      Complex.IsPinchukPadmanabhanOnBall 2 ρ (2 - Real.sqrt 3)
        (mittagLefflerBazilevicExpr 0 1 0 1 1 1 f) ∧
      InMittagLefflerBazilevic 0 1 0 1 1 2 1 ρ
        (fun z ↦ ((2 - Real.sqrt 3 : ℝ) : ℂ)⁻¹ * f (((2 - Real.sqrt 3 : ℝ) : ℂ) * z)) ∧
      Complex.IsPinchukPadmanabhanOnBall 2 ρ (Real.sqrt 2 - 1)
        (mittagLefflerBazilevicExpr 0 1 0 1 1 1 f) ∧
      InMittagLefflerBazilevic 0 1 0 1 1 2 1 ρ
        (fun z ↦ ((Real.sqrt 2 - 1 : ℝ) : ℂ)⁻¹ * f (((Real.sqrt 2 - 1 : ℝ) : ℂ) * z)) := by
  have hp1 : Complex.IsPinchukPadmanabhan 2 ρ (fun z ↦ dslope f 0 z ^ ((1 : ℝ) : ℂ)) :=
    hp.congr fun z _ ↦ by simp only [Complex.ofReal_one, Complex.cpow_one]
  have hpE := isPinchukPadmanabhan_dslope_zero_one (lam := 1) hf hp1
  have hr1 : paperRadius 1 1 1 = 2 - Real.sqrt 3 := by rw [paperRadius_apply]; norm_num
  have hrs : sharpRadius 1 1 1 = Real.sqrt 2 - 1 := by rw [sharpRadius_apply]; norm_num
  have hβ01 : ∀ n k : ℕ, (0 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ) :=
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
  have h1 := theorem_3_1 0 zero_le_one (Or.inr rfl) hβ01 le_rfl one_pos hρ zero_le_one hf hpE
  have hs := theorem_3_1_sharp 0 zero_le_one (Or.inr rfl) hβ01 le_rfl one_pos hρ zero_le_one
    hf hpE
  rw [hr1] at h1; rw [hrs] at hs; exact ⟨hr1, hrs, h1.1, h1.2, hs.1, hs.2⟩

/-- Four-decimal numerical approximation for Remark 3.3: `0.2679 < 2 - √3 < 0.2680`. -/
theorem remark_3_3_approx :
    (0.2679 : ℝ) < paperRadius 1 1 1 ∧ paperRadius 1 1 1 < 0.2680 := by
  rw [show paperRadius 1 1 1 = 2 - Real.sqrt 3 by rw [paperRadius_apply]; norm_num]
  have hlo : (1.7320 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3 < (1.7321 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

/-- **Errata #4 counterexample (Example 1.4 & Corollary 3.2, `k = 6`)**:
`f(z) = z * (2 * (1 + z)/(1 - z) - (1 - z)/(1 + z))` satisfies `IsNormalizedAnalytic f` and
`dslope f 0 ^ (1 : ℂ) ∈ IsPinchukPadmanabhan 6 0`, so by `corollary_3_2` its rescaling
`f_R(w) = R⁻¹ * f(R * w)` at $R = r_2 = 2 - \sqrt{3}$ lies in
$\mathcal{M}^{0,1}_{1,0,1}(6, 1, 0)$; yet $f$ has a simple zero
$x_0 \in [-1/5, -1/6] \subset \{|z| < R\}$, giving $w_0 = x_0 / R \in \mathbb{D} \setminus \{0\}$
with $f_R(w_0) = 0$, $f_R'(w_0) \neq 0$, `¬ noorClass 1 6 1 0 f_R`, and discontinuity of the raw
logarithmic-derivative formula at $w_0$. -/
theorem errata_4_corollary_3_2_counterexample :
    let R := paperRadius 1 1 1
    let p₆ : ℂ → ℂ := fun z ↦
      2 * Complex.cayleyCaratheodoryKernel z - Complex.cayleyCaratheodoryKernel (-z)
    let f : ℂ → ℂ := fun z ↦ z * p₆ z
    let f_R : ℂ → ℂ := fun w ↦ (R : ℂ)⁻¹ * f ((R : ℂ) * w)
    IsNormalizedAnalytic f ∧
      Complex.IsPinchukPadmanabhan 6 0 (fun z ↦ dslope f 0 z ^ ((1 : ℝ) : ℂ)) ∧
      InMittagLefflerBazilevic 0 1 0 1 1 6 1 0 f_R ∧
      (∃ w₀ : ℝ, (w₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ (w₀ : ℂ) ≠ 0 ∧
        f_R (w₀ : ℂ) = 0 ∧ deriv f_R (w₀ : ℂ) ≠ 0 ∧ dslope f_R 0 (w₀ : ℂ) = 0) ∧
      ¬ noorClass 1 6 1 0 f_R ∧
      ¬ DifferentiableOn ℂ (fun z ↦ (1 - (1 : ℂ)) * (f_R z / z) ^ (1 : ℂ) +
          (1 : ℂ) * (z * deriv f_R z / f_R z) * (f_R z / z) ^ (1 : ℂ)) (Metric.ball 0 1) := by
  intro R p₆ f f_R
  have hR_pos : 0 < R := paperRadius_pos (by norm_num) one_pos
  have hR_le : R ≤ 1 := paperRadius_le_one (by norm_num) one_pos
  have hR_gt : (0.2679 : ℝ) < R := remark_3_3_approx.1
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hK := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hK_diff : DifferentiableOn ℂ Complex.cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hK).1).1
  have hp₁ : Complex.IsCaratheodoryOfOrder 0 Complex.cayleyCaratheodoryKernel :=
    Complex.isCaratheodoryOfOrder_zero_iff.mpr hK
  have hp₂ : Complex.IsCaratheodoryOfOrder 0 (fun z ↦ Complex.cayleyCaratheodoryKernel (-z)) :=
    Complex.isCaratheodoryOfOrder_iff.mpr
      ⟨hK_diff.comp differentiableOn_id.neg fun z hz ↦ by simpa [mem_ball_zero_iff] using hz,
       by simp,
       fun z hz ↦ hK.re_pos (by simpa [mem_ball_zero_iff] using hz)⟩
  have hp₆ : Complex.IsPinchukPadmanabhan 6 0 p₆ :=
    (Complex.isPinchukPadmanabhan_iff_exists_isCaratheodoryOfOrder (by norm_num : (2 : ℝ) ≤ 6)
      one_pos).mpr ⟨_, _, hp₁, hp₂, fun z _ ↦ by dsimp only [p₆]; push_cast; norm_num⟩
  have hp₆0 : p₆ 0 = 1 := by simp [p₆]; norm_num
  obtain ⟨hf, hd_f⟩ := isNormalizedAnalytic_mul_dslope hp₆.differentiableOn hp₆0
  have hp_dslope : Complex.IsPinchukPadmanabhan 6 0 (fun z ↦ dslope f 0 z ^ ((1 : ℝ) : ℂ)) :=
    hp₆.congr fun z hz ↦ by simp only [Complex.ofReal_one, Complex.cpow_one]; exact (hd_f hz).symm
  have hfR_in : InMittagLefflerBazilevic 0 1 0 1 1 6 1 0 f_R := by
    have hcor := corollary_3_2 (k := 6) (ϑ := 1) (ρ := 0) (γ := 1) (by norm_num) one_pos one_pos
      zero_le_one hf hp_dslope
    rw [hcor.1] at hcor
    exact hcor.2.2
  have hfR_norm : IsNormalizedAnalytic f_R := isNormalizedAnalytic_comp_mul hR_pos hR_le hf
  let q : ℝ → ℝ := fun x ↦ 2 * ((1 + x) / (1 - x)) - (1 - x) / (1 + x)
  have hp₆_real : ∀ x ∈ Set.Icc (-1 / 5 : ℝ) (-1 / 6), p₆ (x : ℂ) = (q x : ℂ) := by
    intro x _
    dsimp only [p₆, q]
    rw [Complex.cayleyCaratheodoryKernel_apply, Complex.cayleyCaratheodoryKernel_apply]
    push_cast
    rw [show (1 : ℂ) - -(x : ℂ) = 1 + (x : ℂ) by ring,
      show (1 : ℂ) + -(x : ℂ) = 1 - (x : ℂ) by ring]
  have hq_cont : ContinuousOn q (Set.Icc (-1 / 5 : ℝ) (-1 / 6)) := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ (1 + x) / (1 - x)) (Set.Icc (-1 / 5 : ℝ) (-1 / 6)) :=
      (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ ne_of_gt (by change 0 < 1 - x; linarith [hx.2])
    have hc2 : ContinuousOn (fun x : ℝ ↦ (1 - x) / (1 + x)) (Set.Icc (-1 / 5 : ℝ) (-1 / 6)) :=
      (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
        fun x hx ↦ ne_of_gt (by change 0 < 1 + x; linarith [hx.1])
    exact (hc1.const_mul 2).sub hc2
  have hq_lo : q (-1 / 5) < 0 := by dsimp only [q]; norm_num
  have hq_hi : 0 < q (-1 / 6) := by dsimp only [q]; norm_num
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
    intermediate_value_Icc (by norm_num : (-1 / 5 : ℝ) ≤ -1 / 6) hq_cont ⟨hq_lo.le, hq_hi.le⟩
  have hx₀_lt : x₀ < -1 / 6 := lt_of_le_of_ne hx₀_mem.2 fun heq ↦ by
    rw [heq] at hx₀_eq; linarith
  let w₀ : ℝ := x₀ / R
  have hw₀_abs : |w₀| < 1 := by
    have hx₀_abs : |x₀| ≤ 1 / 5 := abs_le.mpr ⟨by linarith [hx₀_mem.1], by linarith [hx₀_mem.2]⟩
    rw [show w₀ = x₀ / R from rfl, abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]
    linarith
  have hw₀_ball : (w₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hw₀_neg : w₀ < 0 := div_neg_of_neg_of_pos (by linarith [hx₀_mem.2]) hR_pos
  have hw₀_ne : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₀_neg.ne
  have hRw₀ : (R : ℂ) * (w₀ : ℂ) = (x₀ : ℂ) := by
    dsimp only [w₀]; push_cast; field_simp [hR_ne]
  have hp₆_x₀ : p₆ (x₀ : ℂ) = 0 := by rw [hp₆_real x₀ hx₀_mem, hx₀_eq, Complex.ofReal_zero]
  have hf_x₀ : f (x₀ : ℂ) = 0 := by simp [f, hp₆_x₀]
  have hfR_w₀ : f_R (w₀ : ℂ) = 0 := by dsimp only [f_R]; rw [hRw₀, hf_x₀, mul_zero]
  have hdslope_w₀ : dslope f_R 0 (w₀ : ℂ) = 0 := by
    rw [hfR_norm.dslope_eq_div hw₀_ne, hfR_w₀, zero_div]
  have h1x₀ : (1 : ℂ) - (x₀ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith [hx₀_mem.2] : 0 < 1 - x₀))
  have h2x₀ : (1 : ℂ) + (x₀ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith [hx₀_mem.1] : 0 < 1 + x₀))
  have hd_cay1 : HasDerivAt Complex.cayleyCaratheodoryKernel
      (2 / (1 - (x₀ : ℂ)) ^ 2) (x₀ : ℂ) :=
    ((((hasDerivAt_id (x₀ : ℂ)).const_add 1).div ((hasDerivAt_id (x₀ : ℂ)).const_sub 1) h1x₀
      ).congr_of_eventuallyEq (Eventually.of_forall Complex.cayleyCaratheodoryKernel_apply)
      ).congr_deriv (by dsimp only [id]; ring)
  have hd_cay2 : HasDerivAt (fun z : ℂ ↦ Complex.cayleyCaratheodoryKernel (-z))
      (-2 / (1 + (x₀ : ℂ)) ^ 2) (x₀ : ℂ) := by
    have hne_neg : (1 : ℂ) - -(x₀ : ℂ) ≠ 0 := by rw [sub_neg_eq_add]; exact h2x₀
    have hbase : HasDerivAt Complex.cayleyCaratheodoryKernel
        (2 / (1 - -(x₀ : ℂ)) ^ 2) (-(x₀ : ℂ)) :=
      ((((hasDerivAt_id (-(x₀ : ℂ))).const_add 1).div
        ((hasDerivAt_id (-(x₀ : ℂ))).const_sub 1) hne_neg
        ).congr_of_eventuallyEq (Eventually.of_forall Complex.cayleyCaratheodoryKernel_apply)
        ).congr_deriv (by dsimp only [id]; ring)
    have hcomp := hbase.comp (x₀ : ℂ) (hasDerivAt_id (x₀ : ℂ)).neg
    refine hcomp.congr_deriv ?_
    rw [show (1 : ℂ) - -(x₀ : ℂ) = 1 + (x₀ : ℂ) by ring]; ring
  have hd_p₆ : HasDerivAt p₆ (4 / (1 - (x₀ : ℂ)) ^ 2 + 2 / (1 + (x₀ : ℂ)) ^ 2) (x₀ : ℂ) :=
    ((hd_cay1.const_mul 2).sub hd_cay2).congr_deriv (by ring)
  have hd_f_x₀ : HasDerivAt f ((x₀ : ℂ) * (4 / (1 - (x₀ : ℂ)) ^ 2 + 2 / (1 + (x₀ : ℂ)) ^ 2))
      (x₀ : ℂ) := by
    have hm := (hasDerivAt_id' (x₀ : ℂ)).fun_mul hd_p₆
    simpa [f, hp₆_x₀] using hm
  have hfR_deriv_w₀ : deriv f_R (w₀ : ℂ) =
      (x₀ : ℂ) * (4 / (1 - (x₀ : ℂ)) ^ 2 + 2 / (1 + (x₀ : ℂ)) ^ 2) := by
    have hm : HasDerivAt (fun w : ℂ ↦ (R : ℂ) * w) (R : ℂ) (w₀ : ℂ) := by
      simpa using (hasDerivAt_id' (w₀ : ℂ)).const_mul (R : ℂ)
    rw [← hRw₀] at hd_f_x₀
    have hc := ((hd_f_x₀.comp (w₀ : ℂ) hm).const_mul (R : ℂ)⁻¹).congr_deriv
      (by rw [mul_left_comm, inv_mul_cancel₀ hR_ne, mul_one])
    have hres := hc.deriv
    dsimp only [Function.comp_def] at hres
    rw [hRw₀] at hres
    exact hres
  have hfR_deriv_w₀_ne : deriv f_R (w₀ : ℂ) ≠ 0 := fun h0 ↦ by
    have hre : (deriv f_R (w₀ : ℂ)).re =
        x₀ * (4 / (1 - x₀) ^ 2 + 2 / (1 + x₀) ^ 2) := by
      rw [hfR_deriv_w₀, show (x₀ : ℂ) * (4 / (1 - (x₀ : ℂ)) ^ 2 + 2 / (1 + (x₀ : ℂ)) ^ 2) =
        ((x₀ * (4 / (1 - x₀) ^ 2 + 2 / (1 + x₀) ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hpos : 0 < 4 / (1 - x₀) ^ 2 + 2 / (1 + x₀) ^ 2 := by
      have hp1 : 0 < 4 / (1 - x₀) ^ 2 :=
        div_pos (by norm_num) (sq_pos_of_pos (by linarith [hx₀_mem.2]))
      have hp2 : 0 < 2 / (1 + x₀) ^ 2 :=
        div_pos (by norm_num) (sq_pos_of_pos (by linarith [hx₀_mem.1]))
      linarith
    have hneg : x₀ * (4 / (1 - x₀) ^ 2 + 2 / (1 + x₀) ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hx₀_mem.2]) hpos
    rw [h0, Complex.zero_re] at hre
    linarith
  have hnot_noor : ¬ noorClass 1 6 1 0 f_R := fun hnoor ↦
    ((noorClass_iff 1 6 1 0 f_R).mp hnoor).2.1 (w₀ : ℂ) hw₀_ball hdslope_w₀
  have hq_mono : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc (-1 / 5 : ℝ) (-1 / 6) →
      y ∈ Set.Icc (-1 / 5 : ℝ) (-1 / 6) → x < y → q x < q y := fun x y hx hy hxy ↦ by
    have hdiff_eq : q y - q x =
        4 * (y - x) / ((1 - y) * (1 - x)) + 2 * (y - x) / ((1 + x) * (1 + y)) := by
      dsimp only [q]
      have h1x : 1 - x ≠ 0 := ne_of_gt (by linarith [hx.2])
      have h1y : 1 - y ≠ 0 := ne_of_gt (by linarith [hy.2])
      have h2x : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
      have h2y : 1 + y ≠ 0 := ne_of_gt (by linarith [hy.1])
      field_simp; ring
    have hpos : 0 < q y - q x := by
      rw [hdiff_eq]
      have h1 : 0 < 4 * (y - x) / ((1 - y) * (1 - x)) :=
        div_pos (by linarith) (mul_pos (by linarith [hy.2]) (by linarith [hx.2]))
      have h2 : 0 < 2 * (y - x) / ((1 + x) * (1 + y)) :=
        div_pos (by linarith) (mul_pos (by linarith [hx.1]) (by linarith [hy.1]))
      linarith
    linarith
  have hnot_raw : ¬ DifferentiableOn ℂ (fun z ↦ (1 - (1 : ℂ)) * (f_R z / z) ^ (1 : ℂ) +
      (1 : ℂ) * (z * deriv f_R z / f_R z) * (f_R z / z) ^ (1 : ℂ)) (Metric.ball 0 1) := by
    intro hdiff_raw
    let Raw : ℂ → ℂ := fun z ↦ (1 - (1 : ℂ)) * (f_R z / z) ^ (1 : ℂ) +
      (1 : ℂ) * (z * deriv f_R z / f_R z) * (f_R z / z) ^ (1 : ℂ)
    have hRaw_cont : ContinuousAt Raw (w₀ : ℂ) :=
      (hdiff_raw.continuousOn.continuousWithinAt hw₀_ball).continuousAt
        (isOpen_ball.mem_nhds hw₀_ball)
    have htend₁ : Tendsto (fun y : ℝ ↦ Raw (y : ℂ)) (𝓝[>] w₀) (𝓝 0) := by
      have hRw : Raw (w₀ : ℂ) = 0 := by simp [Raw, hfR_w₀]
      rw [← hRw]
      exact (hRaw_cont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have htend₂ : Tendsto (fun y : ℝ ↦ Raw (y : ℂ)) (𝓝[>] w₀) (𝓝 (deriv f_R (w₀ : ℂ))) := by
      have hderiv_cont : ContinuousAt (deriv f_R) (w₀ : ℂ) :=
        ((hfR_norm.differentiableOn.deriv isOpen_ball).continuousOn.continuousWithinAt
          hw₀_ball).continuousAt (isOpen_ball.mem_nhds hw₀_ball)
      have hlim : Tendsto (fun y : ℝ ↦ deriv f_R (y : ℂ)) (𝓝[>] w₀)
          (𝓝 (deriv f_R (w₀ : ℂ))) :=
        (hderiv_cont.comp Complex.continuous_ofReal.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      refine hlim.congr' ?_
      have hw₀_lt : w₀ < (-1 / 6 : ℝ) / R := div_lt_div_of_pos_right hx₀_lt hR_pos
      filter_upwards [Ioo_mem_nhdsGT hw₀_lt] with y hy
      have hu_gt : x₀ < R * y := by
        simpa [w₀, mul_div_cancel₀ _ hR_pos.ne'] using mul_lt_mul_of_pos_left hy.1 hR_pos
      have hu_lt : R * y < -1 / 6 := by
        simpa [mul_div_cancel₀ _ hR_pos.ne'] using mul_lt_mul_of_pos_left hy.2 hR_pos
      have hu_mem : R * y ∈ Set.Icc (-1 / 5 : ℝ) (-1 / 6) :=
        ⟨hx₀_mem.1.trans hu_gt.le, hu_lt.le⟩
      have hy_neg : y < 0 := by
        have hlt : y < (-1 / 6 : ℝ) / R := hy.2
        have hneg : (-1 / 6 : ℝ) / R < 0 := div_neg_of_neg_of_pos (by norm_num) hR_pos
        linarith
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_neg.ne
      have hu_ne : ((R * y : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [hu_mem.2])
      have hqu_ne : q (R * y) ≠ 0 := ne_of_gt (by rw [← hx₀_eq]; exact hq_mono hx₀_mem hu_mem hu_gt)
      have hp₆u_ne : p₆ ((R * y : ℝ) : ℂ) ≠ 0 := by
        rw [hp₆_real (R * y) hu_mem]; exact Complex.ofReal_ne_zero.mpr hqu_ne
      have hfRy_ne : f_R (y : ℂ) ≠ 0 := by
        dsimp only [f_R, f]
        rw [show (R : ℂ) * (y : ℂ) = ((R * y : ℝ) : ℂ) by push_cast; rfl]
        exact mul_ne_zero (inv_ne_zero hR_ne) (mul_ne_zero hu_ne hp₆u_ne)
      dsimp only [Raw]
      rw [sub_self, zero_mul, zero_add, one_mul, Complex.cpow_one]
      field_simp [hy_ne, hfRy_ne]
    exact hfR_deriv_w₀_ne (tendsto_nhds_unique htend₁ htend₂).symm
  exact ⟨hf, hp_dslope, hfR_in, ⟨w₀, hw₀_ball, hw₀_ne, hfR_w₀, hfR_deriv_w₀_ne, hdslope_w₀⟩,
    hnot_noor, hnot_raw⟩

/-! ### Sharpness of the True Radius $r_*$ at $k = 2$ -/

private lemma caratheodoryKernelOfOrder_add_mul_deriv_eval (ρ c s : ℝ) (hs : s ∈ Set.Ioo 0 1) :
    let q := Complex.caratheodoryKernelOfOrder ρ
    q (-(s : ℂ)) + (c : ℂ) * (-(s : ℂ) * deriv q (-(s : ℂ))) =
      ((ρ + (1 - ρ) * ((1 - s ^ 2 - 2 * c * s) / (1 + s) ^ 2) : ℝ) : ℂ) := by
  intro q
  have hs_ball : -(s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2
  have hne : 1 - -(s : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith [hs.1]
  have hd_cay : HasDerivAt Complex.cayleyCaratheodoryKernel (2 / (1 - -(s : ℂ)) ^ 2) (-(s : ℂ)) :=
    ((((hasDerivAt_id (-(s : ℂ))).const_add 1).div ((hasDerivAt_id (-(s : ℂ))).const_sub 1) hne
      ).congr_of_eventuallyEq (Eventually.of_forall Complex.cayleyCaratheodoryKernel_apply)
      ).congr_deriv (by dsimp only [id]; ring)
  have hev : Set.EqOn q (fun z ↦ (ρ : ℂ) + ((1 - ρ : ℝ) : ℂ) *
      Complex.cayleyCaratheodoryKernel z) (Metric.ball 0 1) := fun z hz ↦
    Complex.caratheodoryKernelOfOrder_eq_affine ρ (fun h1 ↦ by simp [h1] at hz)
  have hd_q : deriv q (-(s : ℂ)) = ((1 - ρ : ℝ) : ℂ) * (2 / (1 - -(s : ℂ)) ^ 2) := by
    rw [(hev.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs_ball)).deriv_eq]
    exact ((hd_cay.const_mul ((1 - ρ : ℝ) : ℂ)).const_add (ρ : ℂ)).deriv
  dsimp only [q]
  rw [hd_q, Complex.caratheodoryKernelOfOrder_eq_affine ρ (fun h1 ↦ by simp [h1] at hs_ball),
    Complex.cayleyCaratheodoryKernel_apply]
  push_cast
  have hne' : (1 : ℂ) + (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hs.1] : 1 + s ≠ 0)
  rw [show (1 : ℂ) - -(s : ℂ) = 1 + (s : ℂ) by ring]; field_simp [hne']; ring
/-- Extremal radial failure of the Carathéodory kernel $p_\rho$ beyond `sharpRadius lam γ ϑ`:
for every $s \in (\mathrm{sharpRadius}\ \lambda\ \gamma\ \vartheta, 1)$,
$\mathrm{Re}\big(p_\rho(-s) + \frac{\lambda\gamma}{\vartheta}(-s) p_\rho'(-s)\big) < \rho$. -/
theorem caratheodoryKernelOfOrder_add_mul_deriv_re_lt {lam γ ϑ ρ s : ℝ} (hlam : 0 < lam)
    (hγ : 0 < γ) (hϑ : 0 < ϑ) (hρ : ρ < 1) (hs : s ∈ Set.Ioo (sharpRadius lam γ ϑ) 1) :
    let q := Complex.caratheodoryKernelOfOrder ρ
    (q (-(s : ℂ)) + ((lam * γ / ϑ : ℝ) : ℂ) * (-(s : ℂ) * deriv q (-(s : ℂ)))).re < ρ := by
  intro q
  have hs_pos := (sharpRadius_pos (mul_nonneg hlam.le hγ.le) hϑ).trans hs.1
  have hnum := (sharpRadius_lt_iff_sub_lt_zero (mul_nonneg hlam.le hγ.le) hϑ hs_pos.le).mp hs.1
  dsimp only [q]
  rw [caratheodoryKernelOfOrder_add_mul_deriv_eval ρ (lam * γ / ϑ) s ⟨hs_pos, hs.2⟩,
    Complex.ofReal_re]
  have hfrac := div_neg_of_neg_of_pos hnum (by positivity : 0 < (1 + s) ^ 2)
  nlinarith [sub_pos.mpr hρ]
/-- **Sharpness of `sharpRadius` at $k = 2$**: for $m = 0$, $\alpha = 0$, $\beta = 1$,
$\vartheta = 1$, and any $0 < \lambda$, $0 < \gamma$, $\rho < 1$, $f(z) = z \cdot p_\rho(z)$
satisfies $(E^0 f / z) \in \mathcal{P}_2(\rho)$, while `IsPinchukPadmanabhanOnBall 2 ρ r'` and
`InMittagLefflerBazilevic ... f_{r'}` fail for all $r' \in (\mathrm{sharpRadius}\ \lambda\ \gamma\
1, 1]$. -/
theorem theorem_3_1_sharpness_k_two {lam γ ρ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hρ : ρ < 1) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      Complex.IsPinchukPadmanabhan 2 ρ
        (fun z ↦ dslope (mittagLefflerOp 0 lam 0 1 f) 0 z ^ ((1 : ℝ) : ℂ)) ∧
      ∀ r' : ℝ, sharpRadius lam γ 1 < r' → r' ≤ 1 →
        ¬ Complex.IsPinchukPadmanabhanOnBall 2 ρ r'
            (mittagLefflerBazilevicExpr 0 lam 0 1 (γ : ℂ) 1 f) ∧
          ¬ InMittagLefflerBazilevic 0 lam 0 1 (γ : ℂ) 2 1 ρ
            (fun z ↦ (r' : ℂ)⁻¹ * f ((r' : ℂ) * z)) := by
  let q : ℂ → ℂ := Complex.caratheodoryKernelOfOrder ρ
  let f : ℂ → ℂ := fun z ↦ z * q z
  have hq := Complex.isCaratheodoryOfOrder_caratheodoryKernelOfOrder hρ
  obtain ⟨hf, hd_f⟩ := isNormalizedAnalytic_mul_dslope hq.differentiableOn hq.map_zero
  have hd_E0 : Set.EqOn (dslope (mittagLefflerOp 0 lam 0 1 f) 0) q (Metric.ball 0 1) :=
    fun z hz ↦ (dslope_mittagLefflerOp_zero_zero_one_eqOn lam hf hz).trans (hd_f hz)
  have hp_q : Complex.IsPinchukPadmanabhan 2 ρ
      (fun z ↦ dslope (mittagLefflerOp 0 lam 0 1 f) 0 z ^ ((1 : ℝ) : ℂ)) :=
    ((Complex.isPinchukPadmanabhan_two_iff hρ).mpr hq).congr fun z hz ↦ by
      simp only [Complex.ofReal_one, Complex.cpow_one]; exact (hd_E0 hz).symm
  refine ⟨f, hf, hp_q, fun r' hr'_gt hr'_le ↦ ?_⟩
  have hr'_pos := (sharpRadius_pos (mul_nonneg hlam.le hγ.le) one_pos).trans hr'_gt
  let s : ℝ := (sharpRadius lam γ 1 + r') / 2
  have hs_gt : sharpRadius lam γ 1 < s := by dsimp only [s]; linarith
  have hs_lt_r' : s < r' := by dsimp only [s]; linarith
  have hs_lt : s < 1 := hs_lt_r'.trans_le hr'_le
  have hs_pos := (sharpRadius_pos (mul_nonneg hlam.le hγ.le) one_pos).trans hs_gt
  let w : ℂ := -((s / r' : ℝ) : ℂ)
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hs_pos.le hr'_pos.le), div_lt_one hr'_pos]; exact hs_lt_r'
  have hRw : (r' : ℂ) * w = -(s : ℂ) := by
    dsimp only [w]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr'_pos.ne']
  have hβ01 : ∀ n k : ℕ, (0 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ) :=
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
  have hexpr_neg_s : mittagLefflerBazilevicExpr 0 lam 0 1 (γ : ℂ) 1 f (-(s : ℂ)) =
      q (-(s : ℂ)) + ((lam * γ / 1 : ℝ) : ℂ) * (-(s : ℂ) * deriv q (-(s : ℂ))) := by
    have hs_ball : -(s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact hs_lt
    rw [mittagLefflerBazilevicExpr_eq_dslope_recurrence 0 lam (Or.inr rfl) hβ01 (γ : ℂ) 1
      hf.differentiableOn hs_ball]
    dsimp only
    rw [hd_E0 hs_ball, (hd_E0.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs_ball)).deriv_eq]
    simp only [Complex.ofReal_one, sub_self, Complex.ofReal_zero, Complex.cpow_one,
      Complex.cpow_zero, mul_one, div_one, Complex.ofReal_mul]; ring
  have hre_lt : (mittagLefflerBazilevicExpr 0 lam 0 1 (γ : ℂ) 1 f (-(s : ℂ))).re < ρ := by
    rw [hexpr_neg_s]
    exact caratheodoryKernelOfOrder_add_mul_deriv_re_lt hlam hγ one_pos hρ ⟨hs_gt, hs_lt⟩
  have hnot_ball : ¬ Complex.IsPinchukPadmanabhanOnBall 2 ρ r'
      (mittagLefflerBazilevicExpr 0 lam 0 1 (γ : ℂ) 1 f) := fun hball ↦ by
    have hgt := ((Complex.isPinchukPadmanabhan_two_iff hρ).mp
      ((Complex.isPinchukPadmanabhanOnBall_iff_comp_mul hr'_pos).mp hball)).re_gt hw_ball
    rw [hRw] at hgt; linarith
  exact ⟨hnot_ball, fun hin ↦ hnot_ball ((Complex.isPinchukPadmanabhanOnBall_iff_comp_mul hr'_pos
    ).mpr (hin.isPinchukPadmanabhan.congr fun z _ ↦ mittagLefflerBazilevicExpr_comp_mul 0 lam
      (Or.inr rfl) hβ01 (γ : ℂ) 1 hr'_pos hr'_le hf.differentiableOn z))⟩

/-! ### Formal Verification of Errata #3 -/

/-- **Errata #3 algebraic discrepancy**: for every $r \in (0, 1)$, $1 - r^2 \ne (1 - r)^2$
(the paper replaces $1 - r^2$ by $(1 - r)^2$ on line 314). -/
theorem errata_3_one_sub_sq_ne : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 1 - r ^ 2 ≠ (1 - r) ^ 2 :=
  fun _ hr hEq ↦ by nlinarith [hr.1, hr.2]
/-- **Errata #3 sharpness counterexample**: at $m = 0, \lambda = 1, \alpha = 0, \beta = 1, k = 2,
\vartheta = 1, \gamma = 1, \rho = 0$, we have `paperRadius 1 1 1 = 2 - √3 < 1 / 3 <
sharpRadius 1 1 1 = √2 - 1`, every $f \in \mathcal{A}$ with $(f(z)/z) \in \mathcal{P}_2(0)$ still
lies in the target class on $|z| < 1 / 3$, and the `\eqref{eq:sharp2}` Hallenbeck–Ruscheweyh
function `p_ext = eulerDifferentialInverse 1 cayleyCaratheodoryKernel` solves
$p_{\mathrm{ext}}(z) + z p_{\mathrm{ext}}'(z) = \frac{1+z}{1-z} \in \mathcal{P}_2(0)$ on
$\mathbb{D}$. -/
theorem errata_3_paperRadius_not_sharp :
    let p_ext := Complex.eulerDifferentialInverse 1 Complex.cayleyCaratheodoryKernel
    paperRadius 1 1 1 = 2 - Real.sqrt 3 ∧
      sharpRadius 1 1 1 = Real.sqrt 2 - 1 ∧
      paperRadius 1 1 1 < 1 / 3 ∧
      1 / 3 < sharpRadius 1 1 1 ∧
      (∀ f : ℂ → ℂ, IsNormalizedAnalytic f →
        Complex.IsPinchukPadmanabhan 2 0 (fun z ↦ dslope f 0 z ^ ((1 : ℝ) : ℂ)) →
        Complex.IsPinchukPadmanabhanOnBall 2 0 (1 / 3)
          (mittagLefflerBazilevicExpr 0 1 0 1 1 1 f) ∧
          InMittagLefflerBazilevic 0 1 0 1 1 2 1 0
            (fun z ↦ ((1 / 3 : ℝ) : ℂ)⁻¹ * f (((1 / 3 : ℝ) : ℂ) * z))) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        p_ext z = ∫ u in (0 : ℝ)..1, (1 + (u : ℂ) * z) / (1 - (u : ℂ) * z) ∧
          p_ext z + z * deriv p_ext z = Complex.cayleyCaratheodoryKernel z) ∧
      Complex.IsPinchukPadmanabhan 2 0 (fun z ↦ p_ext z + z * deriv p_ext z) ∧
      InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 (fun z ↦ z * p_ext z) := by
  intro p_ext
  have hr1 : paperRadius 1 1 1 = 2 - Real.sqrt 3 := by rw [paperRadius_apply]; norm_num
  have hrs : sharpRadius 1 1 1 = Real.sqrt 2 - 1 := by rw [sharpRadius_apply]; norm_num
  have hsqrt3 : (5 / 3 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2 : (4 / 3 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hβ01 : ∀ n k : ℕ, (0 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ) :=
    (gamma_arg_ne_neg_nat_of_re_pos (α := 0) (β := 1) (Or.inr rfl) (by simp)).1
  have hbeyond : ∀ f : ℂ → ℂ, IsNormalizedAnalytic f →
      Complex.IsPinchukPadmanabhan 2 0 (fun z ↦ dslope f 0 z ^ ((1 : ℝ) : ℂ)) →
      Complex.IsPinchukPadmanabhanOnBall 2 0 (1 / 3)
        (mittagLefflerBazilevicExpr 0 1 0 1 1 1 f) ∧
        InMittagLefflerBazilevic 0 1 0 1 1 2 1 0
          (fun z ↦ ((1 / 3 : ℝ) : ℂ)⁻¹ * f (((1 / 3 : ℝ) : ℂ) * z)) := fun f hf hp ↦ by
    have hball := (theorem_3_1_sharp 0 zero_le_one (Or.inr rfl) hβ01 le_rfl one_pos zero_lt_one
      zero_le_one hf (isPinchukPadmanabhan_dslope_zero_one hf hp)).1.mono_radius
      (by linarith : (1 / 3 : ℝ) ≤ sharpRadius 1 1 1)
    exact ⟨hball, inMittagLefflerBazilevic_comp_mul_of_onBall 0 1 (Or.inr rfl) hβ01 1
      (by norm_num) (by norm_num) hf hball⟩
  have hK_cara := Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hK_diff := (Complex.isCaratheodoryOnDisc_iff.mp
    (Complex.isNormalizedCaratheodory_iff.mp hK_cara).1).1
  have hode_int : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      p_ext z = ∫ u in (0 : ℝ)..1, (1 + (u : ℂ) * z) / (1 - (u : ℂ) * z) ∧
        p_ext z + z * deriv p_ext z = Complex.cayleyCaratheodoryKernel z := fun z hz ↦ by
    have hint := Complex.eulerDifferentialInverse_ofReal_eq_integral (c := 1) one_pos hK_diff hz
    have hode := Complex.eulerDifferentialInverse_add_mul_deriv (ζ := (1 : ℂ)) (by simp)
      hK_diff hz
    simp only [Complex.ofReal_one, inv_one, sub_self, Real.rpow_zero, one_mul,
      Complex.cayleyCaratheodoryKernel_apply] at hint
    simp only [one_mul] at hode; exact ⟨hint, hode⟩
  have hpp_ode : Complex.IsPinchukPadmanabhan 2 0 (fun z ↦ p_ext z + z * deriv p_ext z) :=
    (Complex.isPinchukPadmanabhan_two_zero_iff.mpr hK_cara).congr fun z hz ↦ (hode_int z hz).2.symm
  have hp_ext0 : p_ext 0 = 1 := by
    dsimp only [p_ext]
    rw [Complex.eulerDifferentialInverse_zero, Complex.cayleyCaratheodoryKernel_zero]
  obtain ⟨hf_ext, hd_ext0⟩ := isNormalizedAnalytic_mul_dslope
    (Complex.differentiableOn_eulerDifferentialInverse (ζ := (1 : ℂ)) (by simp) hK_diff) hp_ext0
  have hd_ext : Set.EqOn (dslope (mittagLefflerOp 0 1 0 1 (fun z ↦ z * p_ext z)) 0) p_ext
      (Metric.ball 0 1) := fun z hz ↦
    (dslope_mittagLefflerOp_zero_zero_one_eqOn 1 hf_ext hz).trans (hd_ext0 hz)
  have hin_ext : InMittagLefflerBazilevic 0 1 0 1 1 2 1 0 (fun z ↦ z * p_ext z) :=
    (inMittagLefflerBazilevic_iff 0 1 0 1 1 2 1 0 _).mpr ⟨hf_ext, hpp_ode.congr fun z hz ↦ by
      rw [mittagLefflerBazilevicExpr_eq_dslope_recurrence 0 1 (Or.inr rfl) hβ01 1 1
        hf_ext.differentiableOn hz]
      dsimp only
      rw [hd_ext hz, (hd_ext.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      simp only [sub_self, Complex.ofReal_one, Complex.ofReal_zero, Complex.cpow_one,
        Complex.cpow_zero, zero_mul, zero_add, one_mul]; ring⟩
  exact ⟨hr1, hrs, by linarith, by linarith, hbeyond, hode_int, hpp_ode, hin_ext⟩

/-! ### Joint Non-Vacuity Witness for Theorem 3.1 -/

/-- Joint non-vacuity witness for `theorem_3_1_sharp` and `theorem_3_1` on
`f(z) = z + (1 / 4) * z ^ 2` with `m = 1`, `lam = 1`, `α = 1`, `β = 1`, `k = 4`, `ϑ = 2`,
`ρ = 0`, and `γ = 1`. -/
theorem nonvacuity_witness_theorem_3_1 :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
    f ≠ id ∧ IsNormalizedAnalytic f ∧ (0 : ℝ) ≤ 1 ∧ (0 < (1 : ℂ).re ∨ (1 : ℂ) = 0) ∧
      (∀ n k : ℕ, (1 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ)) ∧ (2 : ℝ) ≤ 4 ∧ (0 : ℝ) < 2 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧
      Complex.IsPinchukPadmanabhan 4 0
        (fun z ↦ dslope (mittagLefflerOp 1 1 1 1 f) 0 z ^ ((2 : ℝ) : ℂ)) ∧
      Complex.IsPinchukPadmanabhanOnBall 4 0 (sharpRadius 1 1 2)
        (mittagLefflerBazilevicExpr 1 1 1 1 (1 : ℂ) 2 f) ∧
      InMittagLefflerBazilevic 1 1 1 1 (1 : ℂ) 4 2 0
        (fun z ↦ (sharpRadius 1 1 2 : ℂ)⁻¹ * f ((sharpRadius 1 1 2 : ℂ) * z)) ∧
      Complex.IsPinchukPadmanabhanOnBall 4 0 (paperRadius 1 1 2)
        (mittagLefflerBazilevicExpr 1 1 1 1 (1 : ℂ) 2 f) ∧
      InMittagLefflerBazilevic 1 1 1 1 (1 : ℂ) 4 2 0
        (fun z ↦ (paperRadius 1 1 2 : ℂ)⁻¹ * f ((paperRadius 1 1 2 : ℂ) * z)) := by
  intro f
  have hne : f ≠ id := fun h ↦ by have h1 := congrFun h 1; norm_num [f] at h1
  have hf : IsNormalizedAnalytic f := Complex.isNormalizedAnalytic_iff.mpr
    ⟨(differentiable_id.add ((differentiable_id.pow 2).const_mul (1 / 4 : ℂ))).differentiableOn,
      by simp [f], ((hasDerivAt_id' 0).add
        ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 4 : ℂ))).congr_deriv (by norm_num) |>.deriv⟩
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => 1 / 4 | _ + 3 => 0
  have hcoeff : ∀ n : ℕ, taylorCoeffZero f n = a n := Complex.taylorCoeffZero_eq_of_hasSum_on_ball
    fun z _ ↦ by
      simpa [a, Finset.sum_range_succ, f] using hasSum_sum_of_ne_finset_zero (f := fun n ↦
        a n * z ^ n) (s := Finset.range 3) fun n hn ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range.not.mp hn |> not_lt.mp)
          simp [a]
  have hE_eq : mittagLefflerOp 1 1 1 1 f = fun z ↦ z + (1 / 2 : ℂ) * z ^ 2 := by
    ext z; rw [mittagLefflerOp_apply, (hasSum_sum_of_ne_finset_zero (f := fun n ↦
        mittagLefflerMultiplier 1 1 1 1 n * taylorCoeffZero f n * z ^ n) (s := Finset.range 3)
      fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range.not.mp hn |> not_lt.mp)
        simp [hcoeff (k + 3), a]).tsum_eq,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hcoeff 0, hcoeff 1, hcoeff 2, mittagLefflerMultiplier_zero, mittagLefflerMultiplier_one,
      mittagLefflerMultiplier_add_two, show (1 : ℂ) * ((0 + 1 : ℕ) : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1
        by norm_num, Complex.Gamma_nat_eq_factorial, Complex.Gamma_one]
    simp only [a]; norm_num
  have hdE_eq : ∀ z : ℂ, dslope (mittagLefflerOp 1 1 1 1 f) 0 z = 1 + (1 / 2 : ℂ) * z := by
    intro z; rw [hE_eq]; by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same]
      exact ((hasDerivAt_id' 0).add
        ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 2 : ℂ))).congr_deriv (by norm_num) |>.deriv
    · rw [dslope_of_ne _ hz0, slope_def_field]; simp only [ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]; field_simp [hz0]
  have hcara : Complex.IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + (1 / 2 : ℂ) * z) ^ 2) := by
    refine Complex.isNormalizedCaratheodory_iff.mpr ⟨Complex.isCaratheodoryOnDisc_iff.mpr
      ⟨((differentiableOn_const 1).add (differentiableOn_id.const_mul _)).pow 2, fun z hz ↦ ?_⟩,
      by simp⟩
    have hz_sq : z.re * z.re + z.im * z.im < 1 := by
      simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using
        pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hre_eq : ((1 + (1 / 2 : ℂ) * z) ^ 2).re = (1 + z.re / 2) ^ 2 - (z.im / 2) ^ 2 := by
      rw [pow_two, Complex.mul_re]; simp [div_eq_mul_inv]; ring
    rw [hre_eq]; nlinarith [sq_nonneg (z.re + 1)]
  have hp4 : Complex.IsPinchukPadmanabhan 4 0
      (fun z ↦ dslope (mittagLefflerOp 1 1 1 1 f) 0 z ^ ((2 : ℝ) : ℂ)) :=
    ((Complex.isPinchukPadmanabhan_two_zero_iff.mpr hcara).congr fun z _ ↦ by
      rw [hdE_eq z, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]).mono
      le_rfl (by norm_num) le_rfl one_pos
  have hβ11 : ∀ n k : ℕ, (1 : ℂ) * (n : ℂ) + 1 ≠ -(k : ℂ) :=
    (gamma_arg_ne_neg_nat_of_re_pos (α := 1) (β := 1) (Or.inl (by simp)) (by simp)).1
  have hsharp := theorem_3_1_sharp 1 zero_le_one (Or.inl one_pos) hβ11 (by norm_num) (by norm_num)
    one_pos zero_le_one hf hp4
  have hpaper := theorem_3_1 1 zero_le_one (Or.inl one_pos) hβ11 (by norm_num) (by norm_num)
    one_pos zero_le_one hf hp4
  exact ⟨hne, hf, zero_le_one, Or.inl one_pos, hβ11, by norm_num, by norm_num, one_pos,
    zero_le_one, hp4, hsharp.1, hsharp.2, hpaper.1, hpaper.2⟩

end Papers.arxiv_2109_13509

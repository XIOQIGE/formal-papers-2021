module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Nirupam Ghosh, "Bohr type
   inequality for {C}es\'{a}ro and {B}ernardi integral operator on simply connected domain",
   arXiv:2106.10735, https://arxiv.org/abs/2106.10735. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrRadius.Cesaro
public import PaperLib.Analysis.Complex.BohrRadius.ShiftedDisc

/-!
# Introductory Preliminaries and Governing Cesàro--Bohr Radius on Shifted Discs

Formalization of the introductory background results (Theorem A, the Cesàro integral and radial
modulus bound, and Lemma 1.1) together with the governing function $\Phi_{\mathcal{C}, \gamma}$
and unique shifted-disc Cesàro--Bohr radius $R_{\gamma} \in (0, 1)$ from Vasudevarao Allu and
Nirupam Ghosh, *Bohr type inequality for Cesáro and Bernardi integral operator on simply connected
domain* (`arXiv:2106.10735`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10735.majorantSeries_unitDisc_le_one_and_bohrRadius`:
  classical unit-disc Bohr radius theorem (Theorem A).
- `Papers.arxiv_2106_10735.norm_cesaroOp_le_cesaroMajorant`,
  `Papers.arxiv_2106_10735.cesaroOp_integral_and_norm_le_inv_mul_log`:
  Cesàro majorant comparison, integral representation, and radial modulus bound.
- `Papers.arxiv_2106_10735.IsBoundedAnalyticOn.norm_coeff_le_div_one_add_of_hasSum`:
  Evdoridis--Ponnusamy--Rasila coefficient estimate on shifted discs (Lemma 1.1).
- `Papers.arxiv_2106_10735.cesaroShiftedBohrFn`,
  `Papers.arxiv_2106_10735.existsUnique_cesaroShiftedBohrRadius`,
  `Papers.arxiv_2106_10735.cesaroShiftedBohrRadius`,
  `Papers.arxiv_2106_10735.cesaroShiftedBohrFn_cesaroShiftedBohrRadius`,
  `Papers.arxiv_2106_10735.cesaroShiftedBohrRadius_strictMonoOn`:
  governing function $(3 + \gamma)(1 - x)\ln\frac{1}{1 - x} - 2 x$, unique root
  $R_{\gamma} \in (0, 1)$, sign profile, specialization $R_0 = R_{\mathcal{C}}$, and strict
  monotonicity on $[0, 1)$.

## Source correspondence

In `main.tex`:

- `` (Theorem A):
  `majorantSeries_unitDisc_le_one_and_bohrRadius`.
- `` (Cesàro integral and radial modulus bound):
  `norm_cesaroOp_le_cesaroMajorant`, `cesaroOp_integral_and_norm_le_inv_mul_log`.
- `` (Lemma 1.1):
  `IsBoundedAnalyticOn.norm_coeff_le_div_one_add_of_hasSum`.
- `` and `` (governing root of
  Theorem 2.1 and eq. (2.1)): `cesaroShiftedBohrFn`, `cesaroShiftedBohrFn_eq_mul_sub_tsum`,
  `existsUnique_cesaroShiftedBohrRadius`, `cesaroShiftedBohrRadius`,
  `cesaroShiftedBohrRadius_mem_Ioo`, `cesaroShiftedBohrRadius_spec`,
  `cesaroShiftedBohrRadius_eq_iff`, `cesaroShiftedBohrFn_cesaroShiftedBohrRadius`,
  `cesaroShiftedBohrFn_pos_of_mem_Ioo`, `cesaroShiftedBohrFn_neg_of_mem_Ioo`,
  `cesaroShiftedBohrRadius_zero`, `cesaroShiftedBohrRadius_strictMonoOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10735

open Complex PaperLib.Complex Filter MeasureTheory Metric Set Topology

/-! ### Introductory unit-disc and shifted-disc preliminaries -/

/-- The classical Bohr--Riesz--Schur--Wiener sharp majorant theorem on the open unit disc:
`majorantSeries f r ≤ 1` holds for all `f ∈ ℬ(Metric.ball 0 1)` and `r ∈ [0, 1 / 3]`, fails for
every `r > 1 / 3` along `unitDiscMoebiusReal a`, and `bohrRadius (Metric.ball 0 1) = 1 / 3`. -/
theorem majorantSeries_unitDisc_le_one_and_bohrRadius :
    (∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f →
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3), majorantSeries f r ≤ 1) ∧
    (∀ r : ℝ, 1 / 3 < r →
      ∃ a ∈ Set.Ioo (0 : ℝ) 1,
        IsBoundedAnalyticOn (Metric.ball 0 1) (unitDiscMoebiusReal a) ∧
          Summable (fun n : ℕ ↦ ‖taylorCoeffZero (unitDiscMoebiusReal a) n‖ * r ^ n) ∧
          1 < majorantSeries (unitDiscMoebiusReal a) r) ∧
    bohrRadius (Metric.ball 0 1) = 1 / 3 :=
  ⟨fun _ hf _ hr ↦ hf.majorantSeries_le_one hr.1 hr.2,
    fun _ hr ↦ exists_isBoundedAnalyticOn_unitDisc_one_lt_majorantSeries hr, bohrRadius_unitDisc⟩

/-- Triangle-inequality comparison `‖cesaroOp f z‖ ≤ cesaroMajorant f r` for `f` holomorphic on
`Metric.ball (0 : ℂ) 1` and `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`. -/
theorem norm_cesaroOp_le_cesaroMajorant {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : ‖z‖ = r) :
    ‖cesaroOp f z‖ ≤ cesaroMajorant f r := by
  subst hr
  have hsum := hasSum_cesaroOp hf hz
  have hmaj := summable_cesaroMajorant hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  rw [← hsum.tsum_eq, cesaroMajorant_def]
  refine (norm_tsum_le_tsum_norm hsum.summable.norm).trans
    (hsum.summable.norm.tsum_le_tsum (fun n ↦ ?_) hmaj)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]; gcongr; exact norm_sum_le _ _

/-- Integral representation and sharp radial modulus bound for the analytic Cesàro operator on
`ℬ(Metric.ball 0 1)` at any nonzero `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r`:
`cesaroOp f z = ∫ t in 0..1, f (t * z) / (1 - t * z)` and
`‖cesaroOp f z‖ ≤ r⁻¹ * Real.log (1 / (1 - r))`. -/
theorem cesaroOp_integral_and_norm_le_inv_mul_log {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) {r : ℝ} (hr : ‖z‖ = r) :
    cesaroOp f z = (∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z)) ∧
      ‖cesaroOp f z‖ ≤ r⁻¹ * Real.log (1 / (1 - r)) := by
  refine ⟨cesaroOp_eq_integral hf.differentiableOn hz, ?_⟩
  subst hr; exact hf.norm_cesaroOp_le_inv_mul_log hz hz0

/-- Evdoridis--Ponnusamy--Rasila coefficient estimate for power series representations: if
`γ ∈ [0, 1)`, `f ∈ ℬ(shiftedDisc γ)`, and `f` has power series `∑' n, a n * z ^ n` on
`Metric.ball (0 : ℂ) 1`, then `‖a n‖ ≤ (1 - ‖a 0‖ ^ 2) / (1 + γ)` for every `n ≥ 1`. -/
theorem IsBoundedAnalyticOn.norm_coeff_le_div_one_add_of_hasSum {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {a : ℕ → ℂ} (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ (1 - ‖a 0‖ ^ 2) / (1 + γ) := by
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have ha0 : a 0 = f 0 := by have h0 := hcoeff 0; rwa [taylorCoeffZero_zero, eq_comm] at h0
  rw [← hcoeff n, ha0]; exact hf.norm_taylorCoeffZero_le_div_one_add hγ hn

/-! ### Governing root $R_{\gamma} \in (0, 1)$ for the shifted-disc Cesàro--Bohr radius -/

/-- The shifted-disc Cesàro--Bohr governing function
$\Phi_{\mathcal{C}, \gamma}(x) = (3 + \gamma)(1 - x)\ln\frac{1}{1 - x} - 2 x$. -/
noncomputable def cesaroShiftedBohrFn (γ x : ℝ) : ℝ :=
  (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) - 2 * x

/-- Definitional formula for `cesaroShiftedBohrFn`. -/
theorem cesaroShiftedBohrFn_def (γ : ℝ) :
    cesaroShiftedBohrFn γ = fun x ↦ (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) - 2 * x := by rfl

@[simp, grind =] theorem cesaroShiftedBohrFn_apply (γ x : ℝ) :
    cesaroShiftedBohrFn γ x = (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) - 2 * x := by rfl

/-- At `x = 0`, `cesaroShiftedBohrFn γ 0 = 0` for every `γ : ℝ`. -/
theorem cesaroShiftedBohrFn_zero (γ : ℝ) : cesaroShiftedBohrFn γ 0 = 0 := by
  simp [cesaroShiftedBohrFn_apply]

/-- At `γ = 0`, `cesaroShiftedBohrFn 0 x` coincides with `Complex.cesaroBohrFn x`. -/
theorem cesaroShiftedBohrFn_zero_left (x : ℝ) : cesaroShiftedBohrFn 0 x = cesaroBohrFn x := by
  rw [cesaroShiftedBohrFn_apply, cesaroBohrFn_apply]; ring

private lemma hasSum_cesaroShiftedBohr_tail {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (1 - (1 - x) * ∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ)) := by
  have hsum := (summable_pow_div_nat_add_one_real hx).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  rw [Finset.sum_range_one] at hshift
  simp only [pow_zero, zero_add, Nat.cast_one, div_one] at hshift
  have hsub := (hsum.mul_left x).sub hshift
  rw [show x * (∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ)) -
      ((∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ)) - 1) =
      1 - (1 - x) * ∑' n : ℕ, x ^ n / ((n + 1 : ℕ) : ℝ) by ring] at hsub
  exact hsub.congr_fun fun n ↦ by
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ']; push_cast; field_simp; ring

/-- Power-series factorization of `cesaroShiftedBohrFn` on `[0, 1)`:
$\Phi_{\mathcal{C}, \gamma}(x) =
x ((1 + \gamma) - (3 + \gamma) \sum_{n=0}^{\infty} x^{n+1} / ((n + 2)(n + 1)))$. -/
theorem cesaroShiftedBohrFn_eq_mul_sub_tsum {γ x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    cesaroShiftedBohrFn γ x = x * ((1 + γ) - (3 + γ) *
      ∑' n : ℕ, x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx₀
  · simp [cesaroShiftedBohrFn_apply]
  · rw [(hasSum_cesaroShiftedBohr_tail hx).tsum_eq,
      (hasSum_pow_div_nat_add_one_real hx₀ hx.2).tsum_eq, cesaroShiftedBohrFn_apply]
    field_simp [hx₀.ne']; ring

private noncomputable def cesaroShiftedPsi (γ x : ℝ) : ℝ :=
  (1 + γ) - (3 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))

private lemma strictAntiOn_cesaroShiftedPsi {γ : ℝ} (hγ : 0 ≤ γ) :
    StrictAntiOn (cesaroShiftedPsi γ) (Set.Ico 0 1) := by
  intro x hx y hy hxy; dsimp only [cesaroShiftedPsi]
  have hsum_x := (hasSum_cesaroShiftedBohr_tail hx).summable
  have hsum_y := (hasSum_cesaroShiftedBohr_tail hy).summable
  have hlt : ∑' n : ℕ, x ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) <
      ∑' n : ℕ, y ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    refine hsum_x.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hsum_y
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (n + 1)) (by positivity)
    · simp only [zero_add, pow_one, Nat.cast_ofNat, Nat.cast_one, mul_one]; linarith
  nlinarith

private lemma continuousOn_cesaroShiftedBohrFn (γ : ℝ) :
    ContinuousOn (cesaroShiftedBohrFn γ) (Set.Ico 0 1) := fun x hx ↦ by
  have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hcont : ContinuousAt (cesaroShiftedBohrFn γ) x := by
    rw [cesaroShiftedBohrFn_def]
    have h1 : ContinuousAt (fun y : ℝ ↦ 1 - y) x := continuousAt_const.sub continuousAt_id
    exact ((continuousAt_const.mul h1).mul
      ((continuousAt_const.div h1 h1mx).log (div_ne_zero one_ne_zero h1mx))).sub
      (continuousAt_const.mul continuousAt_id)
  exact hcont.continuousWithinAt

private lemma cesaroShiftedBohrFn_half_pos {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < cesaroShiftedBohrFn γ (1 / 2) := by
  have h0 : 0 < cesaroBohrFn (1 / 2) :=
    cesaroBohrFn_pos_of_mem_Ioo ⟨by norm_num, one_half_lt_cesaroBohrRadius⟩
  have hlog_pos : 0 ≤ Real.log (1 / (1 - (1 / 2 : ℝ))) := Real.log_nonneg (by norm_num)
  rw [cesaroBohrFn_apply] at h0; rw [cesaroShiftedBohrFn_apply]; nlinarith

private lemma cesaroShiftedBohrFn_four_fifths_neg {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    cesaroShiftedBohrFn γ (4 / 5) < 0 := by
  rw [cesaroShiftedBohrFn_apply]
  have hexp : (5 : ℝ) < Real.exp 2 := by
    have hle := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 4
    have hsum : ∑ i ∈ Finset.range 4, (2 : ℝ) ^ i / (i.factorial : ℝ) = 19 / 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    linarith
  have hlog_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 5 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  rw [show (1 : ℝ) / (1 - 4 / 5) = 5 by norm_num]; nlinarith [hγ.1, hγ.2]

/-- For every `γ ∈ [0, 1)`, there is a unique `x ∈ (0, 1)` solving
`(3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x`. -/
theorem existsUnique_cesaroShiftedBohrRadius {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x := by
  have hcont : ContinuousOn (cesaroShiftedBohrFn γ) (Set.Icc (1 / 2 : ℝ) (4 / 5)) :=
    (continuousOn_cesaroShiftedBohrFn γ).mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (cesaroShiftedBohrFn γ (4 / 5)) (cesaroShiftedBohrFn γ (1 / 2)) :=
    ⟨(cesaroShiftedBohrFn_four_fifths_neg hγ).le, (cesaroShiftedBohrFn_half_pos hγ.1).le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5) hcont h0_mem
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  refine ⟨r, ⟨hr_Ioo, by rw [cesaroShiftedBohrFn_apply] at hr_eq; linarith⟩,
    fun y ⟨hy_Ioo, hy⟩ ↦ ?_⟩
  have hy0 : cesaroShiftedBohrFn γ y = 0 := by rw [cesaroShiftedBohrFn_apply]; linarith
  have hpsi_zero : ∀ z ∈ Set.Ioo (0 : ℝ) 1, cesaroShiftedBohrFn γ z = 0 →
      cesaroShiftedPsi γ z = 0 := fun z hz hz0 ↦ by
    have h : cesaroShiftedBohrFn γ z = z * cesaroShiftedPsi γ z :=
      cesaroShiftedBohrFn_eq_mul_sub_tsum ⟨hz.1.le, hz.2⟩
    exact (mul_eq_zero.mp (hz0 ▸ h).symm).resolve_left hz.1.ne'
  exact (strictAntiOn_cesaroShiftedPsi hγ.1).injOn ⟨hy_Ioo.1.le, hy_Ioo.2⟩ ⟨hr_Ioo.1.le, hr_Ioo.2⟩
    ((hpsi_zero y hy_Ioo hy0).trans (hpsi_zero r hr_Ioo hr_eq).symm)

/-- The shifted-disc Cesàro--Bohr radius $R_{\gamma}$, defined for $\gamma \in [0, 1)$ as the
unique root in `(0, 1)` of `(3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x`. -/
noncomputable def cesaroShiftedBohrRadius (γ : ℝ) : ℝ :=
  sSup {x ∈ Set.Ioo (0 : ℝ) 1 | (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x}

/-- Definitional formula for `cesaroShiftedBohrRadius`. -/
theorem cesaroShiftedBohrRadius_def (γ : ℝ) :
    cesaroShiftedBohrRadius γ =
      sSup {x ∈ Set.Ioo (0 : ℝ) 1 | (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x} := by rfl

private lemma cesaroShiftedBohrRadius_eq_choose {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    cesaroShiftedBohrRadius γ = (existsUnique_cesaroShiftedBohrRadius hγ).choose := by
  have huniq := existsUnique_cesaroShiftedBohrRadius hγ
  have hset : {x ∈ Set.Ioo (0 : ℝ) 1 | (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x} =
      {huniq.choose} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨huniq.choose_spec.1, fun y hy ↦ huniq.choose_spec.2 y hy⟩
  rw [cesaroShiftedBohrRadius_def, hset, csSup_singleton]

/-- For `γ ∈ [0, 1)`, `cesaroShiftedBohrRadius γ` lies in `(0, 1)`. -/
theorem cesaroShiftedBohrRadius_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    cesaroShiftedBohrRadius γ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [cesaroShiftedBohrRadius_eq_choose hγ]
  exact (existsUnique_cesaroShiftedBohrRadius hγ).choose_spec.1.1

/-- Defining transcendental equation for `cesaroShiftedBohrRadius γ` when `γ ∈ [0, 1)`. -/
theorem cesaroShiftedBohrRadius_spec {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    (3 + γ) * (1 - cesaroShiftedBohrRadius γ) *
        Real.log (1 / (1 - cesaroShiftedBohrRadius γ)) = 2 * cesaroShiftedBohrRadius γ := by
  rw [cesaroShiftedBohrRadius_eq_choose hγ]
  exact (existsUnique_cesaroShiftedBohrRadius hγ).choose_spec.1.2

/-- For `γ ∈ [0, 1)` and `x ∈ (0, 1)`, `x` equals `cesaroShiftedBohrRadius γ` if and only if
`(3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x`. -/
theorem cesaroShiftedBohrRadius_eq_iff {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x = cesaroShiftedBohrRadius γ ↔ (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) = 2 * x := by
  refine ⟨fun h ↦ h ▸ cesaroShiftedBohrRadius_spec hγ, fun heq ↦ ?_⟩
  rw [cesaroShiftedBohrRadius_eq_choose hγ]
  exact (existsUnique_cesaroShiftedBohrRadius hγ).choose_spec.2 x ⟨hx, heq⟩

/-- For `γ ∈ [0, 1)`, `cesaroShiftedBohrFn γ` vanishes at `cesaroShiftedBohrRadius γ`. -/
theorem cesaroShiftedBohrFn_cesaroShiftedBohrRadius {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    cesaroShiftedBohrFn γ (cesaroShiftedBohrRadius γ) = 0 := by
  rw [cesaroShiftedBohrFn_apply, cesaroShiftedBohrRadius_spec hγ, sub_self]

private lemma cesaroShiftedPsi_cesaroShiftedBohrRadius {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    cesaroShiftedPsi γ (cesaroShiftedBohrRadius γ) = 0 := by
  have hR := cesaroShiftedBohrRadius_mem_Ioo hγ
  have h : cesaroShiftedBohrFn γ (cesaroShiftedBohrRadius γ) =
      cesaroShiftedBohrRadius γ * cesaroShiftedPsi γ (cesaroShiftedBohrRadius γ) :=
    cesaroShiftedBohrFn_eq_mul_sub_tsum ⟨hR.1.le, hR.2⟩
  exact (mul_eq_zero.mp (cesaroShiftedBohrFn_cesaroShiftedBohrRadius hγ ▸ h).symm).resolve_left
    hR.1.ne'

/-- On `(0, cesaroShiftedBohrRadius γ)` with `γ ∈ [0, 1)`, `cesaroShiftedBohrFn γ` is
strictly positive. -/
theorem cesaroShiftedBohrFn_pos_of_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) (cesaroShiftedBohrRadius γ)) :
    0 < cesaroShiftedBohrFn γ x := by
  have hR := cesaroShiftedBohrRadius_mem_Ioo hγ
  have hx1 : x < 1 := hx.2.trans hR.2
  have h : cesaroShiftedBohrFn γ x = x * cesaroShiftedPsi γ x :=
    cesaroShiftedBohrFn_eq_mul_sub_tsum ⟨hx.1.le, hx1⟩
  have hpsi : 0 < cesaroShiftedPsi γ x := by
    rw [← cesaroShiftedPsi_cesaroShiftedBohrRadius hγ]
    exact strictAntiOn_cesaroShiftedPsi hγ.1 ⟨hx.1.le, hx1⟩ ⟨hR.1.le, hR.2⟩ hx.2
  rw [h]; exact mul_pos hx.1 hpsi

/-- On `(cesaroShiftedBohrRadius γ, 1)` with `γ ∈ [0, 1)`, `cesaroShiftedBohrFn γ` is
strictly negative. -/
theorem cesaroShiftedBohrFn_neg_of_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (cesaroShiftedBohrRadius γ) 1) :
    cesaroShiftedBohrFn γ x < 0 := by
  have hR := cesaroShiftedBohrRadius_mem_Ioo hγ
  have hx0 : 0 < x := hR.1.trans hx.1
  have h : cesaroShiftedBohrFn γ x = x * cesaroShiftedPsi γ x :=
    cesaroShiftedBohrFn_eq_mul_sub_tsum ⟨hx0.le, hx.2⟩
  have hpsi : cesaroShiftedPsi γ x < 0 := by
    rw [← cesaroShiftedPsi_cesaroShiftedBohrRadius hγ]
    exact strictAntiOn_cesaroShiftedPsi hγ.1 ⟨hR.1.le, hR.2⟩ ⟨hx0.le, hx.2⟩ hx.1
  rw [h]; exact mul_neg_of_pos_of_neg hx0 hpsi

/-- At `γ = 0`, `cesaroShiftedBohrRadius 0` equals `Complex.cesaroBohrRadius`. -/
@[simp] theorem cesaroShiftedBohrRadius_zero : cesaroShiftedBohrRadius 0 = cesaroBohrRadius := by
  symm; rw [cesaroShiftedBohrRadius_eq_iff ⟨le_rfl, zero_lt_one⟩ cesaroBohrRadius_mem_Ioo, add_zero]
  exact cesaroBohrRadius_spec.symm

/-- `cesaroShiftedBohrRadius` is strictly increasing on `[0, 1)`. -/
theorem cesaroShiftedBohrRadius_strictMonoOn :
    StrictMonoOn cesaroShiftedBohrRadius (Set.Ico (0 : ℝ) 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hR₁ := cesaroShiftedBohrRadius_mem_Ioo hγ₁
  have h1mR₁ : 0 < 1 - cesaroShiftedBohrRadius γ₁ := sub_pos.mpr hR₁.2
  have hlog_pos : 0 < Real.log (1 / (1 - cesaroShiftedBohrRadius γ₁)) :=
    Real.log_pos ((one_lt_div h1mR₁).mpr (by linarith [hR₁.1]))
  have hfn_pos : 0 < cesaroShiftedBohrFn γ₂ (cesaroShiftedBohrRadius γ₁) := by
    have hdiff : cesaroShiftedBohrFn γ₂ (cesaroShiftedBohrRadius γ₁) =
        (γ₂ - γ₁) * (1 - cesaroShiftedBohrRadius γ₁) *
          Real.log (1 / (1 - cesaroShiftedBohrRadius γ₁)) := by
      rw [cesaroShiftedBohrFn_apply, ← cesaroShiftedBohrRadius_spec hγ₁]; ring
    rw [hdiff]; exact mul_pos (mul_pos (sub_pos.mpr hlt) h1mR₁) hlog_pos
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · rw [← heq, cesaroShiftedBohrFn_cesaroShiftedBohrRadius hγ₂] at hfn_pos
    exact lt_irrefl 0 hfn_pos
  · exact (hfn_pos.trans (cesaroShiftedBohrFn_neg_of_mem_Ioo hγ₂ ⟨hgt, hR₁.2⟩)).false

end Papers.arxiv_2106_10735

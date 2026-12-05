module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léonard Dekens, Florian Lavigne, "Front
   propagation of a sexual population with evolution of dispersion: a formal analysis",
   arXiv:2105.02523, https://arxiv.org/abs/2105.02523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02523.FrontConjecture

/-!
# Self-Similar Front ODE System, Explicit Profiles, and Uniqueness (`arXiv:2105.02523`)

Formalization of the self-similar front ODE system, explicit piecewise asymptotic mean-trait and
prefactor profiles, bridges to the rescaled asymptotic formulas of `FrontConjecture.lean`, and
exact refutations and sharp repairs of Proposition 1 and Remark 1 in Léonard Dekens and Florian
Lavigne, *Front propagation of a sexual population with evolution of dispersion: a formal analysis*
(`main.tex`, Section 4.3, lines 599–637).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_02523`:

* **Coupled front ODE system**: `SatisfiesFrontODESystemAt`, `satisfiesFrontODESystemAt_def`,
  `satisfiesFrontODESystemAt_iff`, `satisfiesFrontODESystemAt_of_hasDerivAt`,
  `satisfiesFrontODESystemAt_iff_exists_hasDerivAt`, and
  `satisfiesFrontODESystemAt_congr_of_eventuallyEq`.
* **Explicit asymptotic profiles and `FrontConjecture` bridges**: `asymptoticMeanTrait`,
  `asymptoticPrefactor`, zero/front evaluations, strict positivity, zero-set characterization
  (`setOf_asymptoticPrefactor_eq_zero`, `sSup_setOf_asymptoticPrefactor_eq_zero`), local symmetry
  on `[-frontConst lam, frontConst lam]` (`asymptoticMeanTrait_neg_of_abs_le`), global asymmetry
  witness (`not_even_asymptoticMeanTrait`), and exact bridges to `meanTraitBehind`,
  `meanTraitAhead`, `prefactorRate`, `frontPrefactor`, and `leadingFrontApprox`.
* **Sharp regularity and ODE verification (repaired Proposition 1)**: global continuity
  (`continuous_asymptoticMeanTrait`, `continuous_asymptoticPrefactor`), `ContDiffOn ℝ 1` regularity
  (`contDiffOn_asymptoticPrefactor`, `contDiffOn_asymptoticMeanTrait`), explicit `HasDerivAt`
  formulas, and pointwise ODE verification `satisfiesFrontODESystemAt_asymptotic` on
  `({0, frontConst lam}ᶜ)`.
* **Proposition 1 failure witnesses (Erratum 1)**: vertical-cusp blow-up at `0`
  (`tendsto_abs_div_asymptoticMeanTrait_nhdsNE_zero`), non-differentiability and failure of
  `ContDiffOn ℝ 1` and `SatisfiesFrontODESystemAt` at `0 ∈ ({frontConst lam}ᶜ)`, plus exact left
  and right derivatives proving non-differentiability of both `asymptoticMeanTrait` and
  `asymptoticPrefactor` at `frontConst lam`.
* **Remark 1 obstructions and sharp uniqueness repairs (Erratum 2)**: impossibility of a global
  single power-law solution across `y_c` (`not_satisfiesFrontODESystemAt_powerLaw`), `(-∞, 0)`
  singular Euler branch non-uniqueness (`asymptoticNegBranch`), sharp ahead-of-front power-law
  uniqueness (`eq_frontConst_of_powerLaw_ahead`), uniqueness of the full profile on `[0, ∞)`
  (`eqOn_Ici_asymptotic_of_powerLaw_ahead`), and global classification on `ℝ`
  (`eq_asymptotic_classification_of_powerLaw_ahead`).

## Source correspondence

* `main.tex` (Section 4.3, lines 599–637):
  - Coupled ODE system `` (eq. (27), lines 601–609):
    `SatisfiesFrontODESystemAt`.
  - Front ansatz zero set `{b(y) = 0} = {y ≤ y_c}` and `y_c = sup {y | b(y) = 0}` (lines 455, 550):
    `setOf_asymptoticPrefactor_eq_zero`, `sSup_setOf_asymptoticPrefactor_eq_zero`.
  - Proposition `` (lines 612–632): `asymptoticMeanTrait`, `asymptoticPrefactor`,
    `continuous_asymptoticMeanTrait`, `continuous_asymptoticPrefactor`,
    `contDiffOn_asymptoticPrefactor`, `contDiffOn_asymptoticMeanTrait`,
    `satisfiesFrontODESystemAt_asymptotic`.
  - Remark 1 (lines 634–636): `eq_frontConst_of_powerLaw_ahead`,
    `eqOn_Ici_asymptotic_of_powerLaw_ahead`, `eq_asymptotic_classification_of_powerLaw_ahead`.

## Formalization Notes

* **Erratum 1 (Proposition ``, `main.tex:612–632`)**: Proposition 1 claims
  `a, b ∈ C^0(ℝ) ∩ C^1(ℝ \ {y_c})` and asserts that they solve eq. (27) for all `y ≠ y_c`. In
  fact `a(y) = λ^{4/5} 6^{1/5} (y^2)^{1/5}` (using `(y^2)^{1/5}` rather than the complex principal
  branch `y^{2/5}` for `y < 0`) has an infinite vertical cusp at `y = 0 ∈ ℝ \ {y_c}`
  (`¬ DifferentiableAt ℝ a 0`, `¬ ContDiffOn ℝ 1 a ({frontConst lam}ᶜ)`, and
  `¬ SatisfiesFrontODESystemAt ... 0`), while `b` genuinely lies in `C^1(ℝ \ {y_c})`. The repaired
  regularity and ODE solution theorem holds on `ℝ \ {0, y_c}`.
* **Erratum 2 (Remark 1, `main.tex:634–636`)**: Remark 1 literally claims uniqueness among global
  single power-law solutions `a(y) = C y^m`, `b(y) = K y^n - 1` of eq. (27) for `y ≠ y_c`. No
  global single power law can solve eq. (27) across the indicator jump at `y_c`, and on
  `(-∞, 0)` the singular Euler equation `-(5/4) y a'(y) + (1/2) a(y) = 0` admits a 1-parameter
  family of continuous `C^1(ℝ \ {0, y_c})` branches `Q_{\mathrm{neg}} (-y)^{2/5}`. Uniqueness
  holds ahead of `y_c` for power-law tails with `b(y_c^+) = 0`, on `[0, ∞)` when matched
  continuously with `b = 0` on `[0, y_c]`, and globally on `ℝ` iff `a` is locally symmetric around
  `0` on `(-y_c, y_c)`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2105_02523

/-! ### Private Algebraic & Calculus Helpers -/

private lemma rpow_pow_eq_pow {x p : ℝ} (m : ℕ) {n : ℕ} (hx : 0 ≤ x) (h : p * n = m) :
    (x ^ p) ^ n = x ^ m := by
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hx, h, Real.rpow_natCast]

private lemma rpow_pow_eq_self {x p : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : p * n = 1) :
    (x ^ p) ^ n = x := by
  simpa using rpow_pow_eq_pow 1 hx (by simpa using h)

private lemma sq_rpow_eq_rpow_of_nonneg {y p : ℝ} (hy : 0 ≤ y) :
    (y ^ 2) ^ p = y ^ (2 * p) := by
  rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy]; norm_num

private lemma mul_rpow_sub_one {y p : ℝ} (hy : 0 < y) : y * y ^ (p - 1) = y ^ p := by
  nth_rw 1 [← Real.rpow_one y]
  rw [← Real.rpow_add hy, add_sub_cancel]

private lemma rpow_sub_one_eq_div {y p : ℝ} (hy : 0 < y) : y ^ (p - 1) = y ^ p / y := by
  rw [Real.rpow_sub hy, Real.rpow_one]

private lemma hasDerivAt_sq_rpow_inv {y p : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2) ^ p) (2 * p / y * (y ^ 2) ^ p) y := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  refine (hsq.rpow_const (Or.inl (pow_ne_zero 2 hy)) (p := p)).congr_deriv ?_
  rw [rpow_sub_one_eq_div (sq_pos_of_ne_zero hy)]
  field_simp

private lemma eq_zero_of_rpow_eq_of_lt {x y p : ℝ} (hx : 0 < x) (hxy : x < y)
    (heq : x ^ p = y ^ p) : p = 0 := by
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow hx, Real.log_rpow (hx.trans hxy)] at hlog
  have hlt : Real.log x < Real.log y := Real.log_lt_log hx hxy
  exact (mul_eq_zero.mp (by linarith : p * (Real.log y - Real.log x) = 0)).resolve_right
    (sub_ne_zero.mpr hlt.ne')

private lemma isConstOn_Ioo_of_hasDerivAt_zero {f : ℝ → ℝ} {l r : ℝ}
    (hf : ∀ y ∈ Set.Ioo l r, HasDerivAt f 0 y) :
    ∀ ⦃x y : ℝ⦄, x ∈ Set.Ioo l r → y ∈ Set.Ioo l r → f x = f y := by
  intro x y hx hy
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hxlt
  · rfl
  · have hsub : Set.Icc x y ⊆ Set.Ioo l r := Set.Icc_subset_Ioo hx.1 hy.2
    have hcont : ContinuousOn f (Set.Icc x y) := fun z hz ↦
      (hf z (hsub hz)).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hxlt hcont
      fun z hz ↦ hf z (hsub ⟨hz.1.le, hz.2.le⟩)
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxlt.ne'
    have hdiv : (f y - f x) / (y - x) = 0 := hc.symm
    rw [div_eq_zero_iff] at hdiv
    exact (sub_eq_zero.mp (hdiv.resolve_right hne)).symm

private lemma not_differentiableAt_of_hasDerivWithinAt_ne {f : ℝ → ℝ} {c d₁ d₂ : ℝ}
    (h₁ : HasDerivWithinAt f d₁ (Set.Iic c) c) (h₂ : HasDerivWithinAt f d₂ (Set.Ici c) c)
    (hne : d₁ ≠ d₂) : ¬ DifferentiableAt ℝ f c := by
  intro hdiff
  have hd1 := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Iic c)).symm.trans (h₁.derivWithin (uniqueDiffWithinAt_Iic c))
  have hd2 := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ici c)).symm.trans (h₂.derivWithin (uniqueDiffWithinAt_Ici c))
  exact hne (hd1.symm.trans hd2)

/-! ### 1. Coupled Front ODE System -/

/-- Pointwise satisfaction of the coupled self-similar front ODE system at `y : ℝ` for
parameters `lam`, `y_c` and profile functions `a, b : ℝ → ℝ`. -/
def SatisfiesFrontODESystemAt (lam y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) : Prop :=
  DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
    -b y + (5 / 4 : ℝ) * y * deriv b y - a y * (deriv b y) ^ 2 +
      (if y < y_c then 1 else 0) = 1 ∧
    -(5 / 4 : ℝ) * y * deriv a y + (1 / 2 : ℝ) * a y - 2 * lam ^ 2 * (deriv b y) ^ 2 +
      2 * a y * deriv b y * deriv a y = 0

/-- Definitional equality for `SatisfiesFrontODESystemAt`. -/
theorem satisfiesFrontODESystemAt_def (lam y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    SatisfiesFrontODESystemAt lam y_c a b y =
      (DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
        -b y + (5 / 4 : ℝ) * y * deriv b y - a y * (deriv b y) ^ 2 +
          (if y < y_c then 1 else 0) = 1 ∧
        -(5 / 4 : ℝ) * y * deriv a y + (1 / 2 : ℝ) * a y - 2 * lam ^ 2 * (deriv b y) ^ 2 +
          2 * a y * deriv b y * deriv a y = 0) := by rfl

/-- Characterization of `SatisfiesFrontODESystemAt`. -/
@[simp, grind =]
theorem satisfiesFrontODESystemAt_iff (lam y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    SatisfiesFrontODESystemAt lam y_c a b y ↔
      DifferentiableAt ℝ a y ∧ DifferentiableAt ℝ b y ∧
        -b y + (5 / 4 : ℝ) * y * deriv b y - a y * (deriv b y) ^ 2 +
          (if y < y_c then 1 else 0) = 1 ∧
        -(5 / 4 : ℝ) * y * deriv a y + (1 / 2 : ℝ) * a y - 2 * lam ^ 2 * (deriv b y) ^ 2 +
          2 * a y * deriv b y * deriv a y = 0 := by rfl

/-- Constructor for `SatisfiesFrontODESystemAt` from explicit `HasDerivAt` certificates. -/
theorem satisfiesFrontODESystemAt_of_hasDerivAt {lam y_c : ℝ} {a b : ℝ → ℝ} {y da db : ℝ}
    (ha : HasDerivAt a da y) (hb : HasDerivAt b db y)
    (heq1 : -b y + (5 / 4 : ℝ) * y * db - a y * db ^ 2 + (if y < y_c then 1 else 0) = 1)
    (heq2 : -(5 / 4 : ℝ) * y * da + (1 / 2 : ℝ) * a y - 2 * lam ^ 2 * db ^ 2 +
      2 * a y * db * da = 0) :
    SatisfiesFrontODESystemAt lam y_c a b y := by
  rw [satisfiesFrontODESystemAt_iff, ha.deriv, hb.deriv]
  exact ⟨ha.differentiableAt, hb.differentiableAt, heq1, heq2⟩

/-- Equivalence between `SatisfiesFrontODESystemAt` and existence of `HasDerivAt` witnesses
satisfying the two algebraic ODE relations. -/
theorem satisfiesFrontODESystemAt_iff_exists_hasDerivAt {lam y_c : ℝ} {a b : ℝ → ℝ} {y : ℝ} :
    SatisfiesFrontODESystemAt lam y_c a b y ↔
      ∃ da db : ℝ, HasDerivAt a da y ∧ HasDerivAt b db y ∧
        -b y + (5 / 4 : ℝ) * y * db - a y * db ^ 2 + (if y < y_c then 1 else 0) = 1 ∧
        -(5 / 4 : ℝ) * y * da + (1 / 2 : ℝ) * a y - 2 * lam ^ 2 * db ^ 2 +
          2 * a y * db * da = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, ha, hb, he1, he2⟩ ↦
    satisfiesFrontODESystemAt_of_hasDerivAt ha hb he1 he2⟩
  rw [satisfiesFrontODESystemAt_iff] at h
  exact ⟨deriv a y, deriv b y, h.1.hasDerivAt, h.2.1.hasDerivAt, h.2.2.1, h.2.2.2⟩

/-- Local congruence of `SatisfiesFrontODESystemAt` under neighborhood equality of `a` and `b`. -/
theorem satisfiesFrontODESystemAt_congr_of_eventuallyEq {lam y_c : ℝ} {a a' b b' : ℝ → ℝ}
    {y : ℝ} (ha : a =ᶠ[𝓝 y] a') (hb : b =ᶠ[𝓝 y] b') :
    SatisfiesFrontODESystemAt lam y_c a b y ↔ SatisfiesFrontODESystemAt lam y_c a' b' y := by
  rw [satisfiesFrontODESystemAt_iff, satisfiesFrontODESystemAt_iff,
    ha.differentiableAt_iff, hb.differentiableAt_iff, ha.deriv_eq, hb.deriv_eq,
    ha.eq_of_nhds, hb.eq_of_nhds]

/-! ### 2. Explicit Asymptotic Profiles and Bridges to `FrontConjecture` -/

/-- Explicit piecewise asymptotic mean trait profile $a(y)$ of the self-similar front ODE system,
using $(y^2)^{1/5}$ behind $y_c$ so that $a(y) > 0$ for all $y \neq 0$. -/
noncomputable def asymptoticMeanTrait (lam y : ℝ) : ℝ :=
  if y ≤ frontConst lam then
    lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (y ^ 2) ^ ((1 : ℝ) / 5)
  else
    (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (y ^ 2) ^ ((1 : ℝ) / 3)

/-- Definitional equality for `asymptoticMeanTrait`. -/
theorem asymptoticMeanTrait_def (lam y : ℝ) :
    asymptoticMeanTrait lam y =
      if y ≤ frontConst lam then
        lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (y ^ 2) ^ ((1 : ℝ) / 5)
      else
        (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (y ^ 2) ^ ((1 : ℝ) / 3) := by rfl

/-- Evaluation of `asymptoticMeanTrait` behind and at `frontConst lam`. -/
theorem asymptoticMeanTrait_of_le {lam y : ℝ} (hy : y ≤ frontConst lam) :
    asymptoticMeanTrait lam y =
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (y ^ 2) ^ ((1 : ℝ) / 5) := by
  simp [asymptoticMeanTrait_def, hy]

/-- Evaluation of `asymptoticMeanTrait` ahead of `frontConst lam`. -/
theorem asymptoticMeanTrait_of_gt {lam y : ℝ} (hy : frontConst lam < y) :
    asymptoticMeanTrait lam y =
      (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (y ^ 2) ^ ((1 : ℝ) / 3) := by
  simp [asymptoticMeanTrait_def, not_le.mpr hy]

/-- Explicit `y ^ (2/5)` formula for `asymptoticMeanTrait` on `[0, frontConst lam]`. -/
theorem asymptoticMeanTrait_eq_rpow_of_nonneg_of_le {lam y : ℝ}
    (hy0 : 0 ≤ y) (hyc : y ≤ frontConst lam) :
    asymptoticMeanTrait lam y = lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * y ^ ((2 : ℝ) / 5) := by
  rw [asymptoticMeanTrait_of_le hyc, sq_rpow_eq_rpow_of_nonneg hy0]; norm_num

/-- Explicit `(-y) ^ (2/5)` formula for `asymptoticMeanTrait` on `(-∞, 0]`. -/
theorem asymptoticMeanTrait_eq_rpow_of_nonpos {lam y : ℝ} (hy0 : y ≤ 0) :
    asymptoticMeanTrait lam y =
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (-y) ^ ((2 : ℝ) / 5) := by
  rw [asymptoticMeanTrait_of_le (hy0.trans (frontConst_nonneg lam)), ← neg_sq,
    sq_rpow_eq_rpow_of_nonneg (neg_nonneg.mpr hy0)]
  norm_num

/-- Explicit `y ^ (2/3)` formula for `asymptoticMeanTrait` on `(frontConst lam, ∞)`. -/
theorem asymptoticMeanTrait_eq_rpow_of_gt {lam y : ℝ} (hy : frontConst lam < y) :
    asymptoticMeanTrait lam y = (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3) := by
  rw [asymptoticMeanTrait_of_gt hy,
    sq_rpow_eq_rpow_of_nonneg ((frontConst_nonneg lam).trans hy.le)]
  norm_num

/-- Value of `asymptoticMeanTrait` at `y = 0`. -/
@[simp, grind =]
theorem asymptoticMeanTrait_zero_right (lam : ℝ) : asymptoticMeanTrait lam 0 = 0 := by
  simp [asymptoticMeanTrait_of_le (frontConst_nonneg lam)]

/-- Value of `asymptoticMeanTrait` at `lam = 0`. -/
@[simp, grind =]
theorem asymptoticMeanTrait_zero_left (y : ℝ) : asymptoticMeanTrait 0 y = 0 := by
  rw [asymptoticMeanTrait_def]; split_ifs <;> simp

/-- Nonnegativity of `asymptoticMeanTrait` for `0 ≤ lam`. -/
theorem asymptoticMeanTrait_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (y : ℝ) :
    0 ≤ asymptoticMeanTrait lam y := by
  rw [asymptoticMeanTrait_def]; split_ifs <;> positivity

/-- Strict positivity of `asymptoticMeanTrait` away from `y = 0` for `0 < lam`. -/
theorem asymptoticMeanTrait_pos {lam y : ℝ} (hlam : 0 < lam) (hy : y ≠ 0) :
    0 < asymptoticMeanTrait lam y := by
  rw [asymptoticMeanTrait_def]
  split_ifs
  · exact mul_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (by positivity))
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hy) _)
  · exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hy) _)

/-- Exact matching value `2 * lam` of `asymptoticMeanTrait` at `frontConst lam` for `0 ≤ lam`. -/
theorem asymptoticMeanTrait_frontConst {lam : ℝ} (hlam : 0 ≤ lam) :
    asymptoticMeanTrait lam (frontConst lam) = 2 * lam := by
  rw [asymptoticMeanTrait_of_le le_rfl]
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, rpow_pow_eq_pow 4 hlam (by norm_num),
    rpow_pow_eq_self (by norm_num) (by norm_num),
    rpow_pow_eq_self (sq_nonneg _) (by norm_num), sq_frontConst hlam]
  ring

/-- Right-hand branch value of `asymptoticMeanTrait` at `frontConst lam` equals `2 * lam`. -/
theorem asymptoticMeanTrait_right_frontConst {lam : ℝ} (hlam : 0 ≤ lam) :
    (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (frontConst lam) ^ ((2 : ℝ) / 3) = 2 * lam := by
  refine (pow_left_inj₀ (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (frontConst_nonneg lam) _)) (by positivity) (by decide : 3 ≠ 0)).mp ?_
  rw [mul_pow, rpow_pow_eq_self (by positivity) (by norm_num),
    rpow_pow_eq_pow 2 (frontConst_nonneg lam) (by norm_num), sq_frontConst hlam]
  ring

/-- Local even symmetry of `asymptoticMeanTrait` on `[-frontConst lam, frontConst lam]`. -/
theorem asymptoticMeanTrait_neg_of_abs_le {lam y : ℝ} (hy : |y| ≤ frontConst lam) :
    asymptoticMeanTrait lam (-y) = asymptoticMeanTrait lam y := by
  rw [asymptoticMeanTrait_of_le ((le_abs_self y).trans hy),
    asymptoticMeanTrait_of_le ((neg_le_abs y).trans hy), neg_sq]

/-- `asymptoticMeanTrait lam` is not globally even on `ℝ` for `0 < lam`, because for
`y > frontConst lam` the ahead-of-front `y^(2/3)` branch outgrows the behind-front `(-y)^(2/5)`
branch. -/
theorem not_even_asymptoticMeanTrait {lam : ℝ} (hlam : 0 < lam) :
    ¬ Function.Even (asymptoticMeanTrait lam) := by
  intro heven
  have hfc : 0 < frontConst lam := frontConst_pos hlam
  have hval := heven (2 * frontConst lam)
  rw [asymptoticMeanTrait_eq_rpow_of_nonpos (by linarith),
    asymptoticMeanTrait_eq_rpow_of_gt (by linarith : frontConst lam < 2 * frontConst lam),
    neg_neg, Real.mul_rpow zero_le_two hfc.le, Real.mul_rpow zero_le_two hfc.le] at hval
  have hfront :
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (frontConst lam) ^ ((2 : ℝ) / 5) = 2 * lam := by
    rw [← asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hfc.le le_rfl]
    exact asymptoticMeanTrait_frontConst hlam.le
  have hlt :
      (2 * lam) * (2 : ℝ) ^ ((2 : ℝ) / 5) < (2 * lam) * (2 : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)) (by positivity)
  have hlhs :
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * ((2 : ℝ) ^ ((2 : ℝ) / 5) *
        frontConst lam ^ ((2 : ℝ) / 5)) = (2 * lam) * (2 : ℝ) ^ ((2 : ℝ) / 5) := by
    linear_combination (2 : ℝ) ^ ((2 : ℝ) / 5) * hfront
  have hrhs :
      (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ ((2 : ℝ) / 3) *
        frontConst lam ^ ((2 : ℝ) / 3)) = (2 * lam) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    linear_combination (2 : ℝ) ^ ((2 : ℝ) / 3) * asymptoticMeanTrait_right_frontConst hlam.le
  linarith

/-- Explicit piecewise asymptotic prefactor profile $b(y)$ of the self-similar front ODE system,
vanishing identically for $y \le y_c$ and growing like $(y / y_c)^{4/3} - 1$ for $y > y_c$. -/
noncomputable def asymptoticPrefactor (lam y : ℝ) : ℝ :=
  if y ≤ frontConst lam then 0
  else (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) - 1

/-- Definitional equality for `asymptoticPrefactor`. -/
theorem asymptoticPrefactor_def (lam y : ℝ) :
    asymptoticPrefactor lam y =
      if y ≤ frontConst lam then 0
      else (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) - 1 := by rfl

/-- `asymptoticPrefactor` vanishes for `y ≤ frontConst lam`. -/
theorem asymptoticPrefactor_of_le {lam y : ℝ} (hy : y ≤ frontConst lam) :
    asymptoticPrefactor lam y = 0 := by simp [asymptoticPrefactor_def, hy]

/-- Evaluation of `asymptoticPrefactor` for `frontConst lam < y`. -/
theorem asymptoticPrefactor_of_gt {lam y : ℝ} (hy : frontConst lam < y) :
    asymptoticPrefactor lam y =
      (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) - 1 := by
  simp [asymptoticPrefactor_def, not_le.mpr hy]

/-- Value of `asymptoticPrefactor` at `y = 0`. -/
@[simp, grind =]
theorem asymptoticPrefactor_zero_right (lam : ℝ) : asymptoticPrefactor lam 0 = 0 :=
  asymptoticPrefactor_of_le (frontConst_nonneg lam)

/-- Value of `asymptoticPrefactor` at `y = frontConst lam`. -/
@[simp, grind =]
theorem asymptoticPrefactor_frontConst (lam : ℝ) :
    asymptoticPrefactor lam (frontConst lam) = 0 :=
  asymptoticPrefactor_of_le le_rfl

/-- Right-hand prefactor formula equals `1` at `frontConst lam` for `0 < lam`. -/
theorem asymptoticPrefactor_right_frontConst {lam : ℝ} (hlam : 0 < lam) :
    (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * (frontConst lam) ^ ((4 : ℝ) / 3) = 1 := by
  refine (pow_left_inj₀ (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (frontConst_nonneg lam) _)) zero_le_one (by decide : 3 ≠ 0)).mp ?_
  rw [mul_pow, rpow_pow_eq_pow 2 (by positivity) (by norm_num),
    rpow_pow_eq_pow 4 (frontConst_nonneg lam) (by norm_num), one_pow,
    show frontConst lam ^ 4 = (frontConst lam ^ 2) ^ 2 by ring, sq_frontConst hlam.le]
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp

/-- Strict positivity of `asymptoticPrefactor lam y` iff `frontConst lam < y` (for `0 < lam`). -/
theorem asymptoticPrefactor_pos_iff {lam y : ℝ} (hlam : 0 < lam) :
    0 < asymptoticPrefactor lam y ↔ frontConst lam < y := by
  refine ⟨fun hpos ↦ by_contra fun hle ↦ ?_, fun hy ↦ ?_⟩
  · rw [asymptoticPrefactor_of_le (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  · rw [asymptoticPrefactor_of_gt hy, sub_pos, ← asymptoticPrefactor_right_frontConst hlam]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (frontConst_nonneg lam) hy (by norm_num)) (by positivity)

/-- Nonnegativity of `asymptoticPrefactor` on `ℝ` for `0 < lam`. -/
theorem asymptoticPrefactor_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    0 ≤ asymptoticPrefactor lam y := by
  by_cases hy : y ≤ frontConst lam
  · rw [asymptoticPrefactor_of_le hy]
  · exact ((asymptoticPrefactor_pos_iff hlam).mpr (not_le.mp hy)).le

/-- Zero-set characterization of `asymptoticPrefactor` for `0 < lam`. -/
theorem asymptoticPrefactor_eq_zero_iff {lam y : ℝ} (hlam : 0 < lam) :
    asymptoticPrefactor lam y = 0 ↔ y ≤ frontConst lam := by
  refine ⟨fun hz ↦ by_contra fun hgt ↦ ?_, asymptoticPrefactor_of_le⟩
  linarith [(asymptoticPrefactor_pos_iff hlam).mpr (not_le.mp hgt)]

/-- Exact zero set `{y | asymptoticPrefactor lam y = 0} = Set.Iic (frontConst lam)`. -/
theorem setOf_asymptoticPrefactor_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    {y : ℝ | asymptoticPrefactor lam y = 0} = Set.Iic (frontConst lam) := by
  ext y; simp [asymptoticPrefactor_eq_zero_iff hlam]

/-- Supremum characterization `sSup {y | asymptoticPrefactor lam y = 0} = frontConst lam`. -/
theorem sSup_setOf_asymptoticPrefactor_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    sSup {y : ℝ | asymptoticPrefactor lam y = 0} = frontConst lam := by
  rw [setOf_asymptoticPrefactor_eq_zero hlam, csSup_Iic]

/-! #### Bridges to `FrontConjecture` -/

/-- Behind and at `frontConst lam`, `asymptoticMeanTrait lam y` equals `meanTraitBehind lam y`. -/
theorem asymptoticMeanTrait_eq_meanTraitBehind {lam y : ℝ} (hy : y ≤ frontConst lam) :
    asymptoticMeanTrait lam y = meanTraitBehind lam y := by
  rw [asymptoticMeanTrait_of_le hy, meanTraitBehind_def,
    Real.mul_rpow (by positivity) (sq_nonneg y), mul_assoc]

/-- Ahead of `frontConst lam`, `asymptoticMeanTrait lam y` equals `meanTraitAhead lam 1 y`. -/
theorem asymptoticMeanTrait_eq_meanTraitAhead_one {lam y : ℝ} (hy : frontConst lam < y) :
    asymptoticMeanTrait lam y = meanTraitAhead lam 1 y := by
  rw [asymptoticMeanTrait_of_gt hy, meanTraitAhead_def, mul_one,
    show 3 * lam ^ 2 * y ^ 2 / 2 = (3 * lam ^ 2 / 2) * y ^ 2 by ring,
    Real.mul_rpow (by positivity) (sq_nonneg y)]

/-- For `frontConst lam ≤ y` and `0 < lam`, `asymptoticPrefactor lam y` equals
`prefactorRate (y / frontConst lam)`. -/
theorem asymptoticPrefactor_eq_prefactorRate {lam y : ℝ} (hlam : 0 < lam)
    (hy : frontConst lam ≤ y) :
    asymptoticPrefactor lam y = prefactorRate (y / frontConst lam) := by
  rcases eq_or_lt_of_le hy with rfl | hgt
  · rw [asymptoticPrefactor_frontConst, div_self (frontConst_pos hlam).ne', prefactorRate_one]
  · have hfc : 0 < frontConst lam := frontConst_pos hlam
    have hcoeff : (3 / (16 * lam)) ^ ((2 : ℝ) / 3) =
        ((frontConst lam) ^ ((4 : ℝ) / 3))⁻¹ := by
      have h1 := asymptoticPrefactor_right_frontConst hlam
      exact eq_inv_of_mul_eq_one_left h1
    rw [asymptoticPrefactor_of_gt hgt, prefactorRate_def,
      Real.div_rpow (hfc.le.trans hy) hfc.le, hcoeff]
    ring

private lemma rpow_neg_five_fourths_mul_le_iff {lam t x : ℝ} (ht : 0 < t) :
    t ^ (-(5 : ℝ) / 4) * x ≤ frontConst lam ↔ x ≤ frontPos lam t := by
  have ht54 : 0 < t ^ ((5 : ℝ) / 4) := Real.rpow_pos_of_pos ht _
  have hinv : t ^ ((5 : ℝ) / 4) * t ^ (-(5 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  rw [← mul_le_mul_iff_right₀ ht54, frontPos_def, ← mul_assoc, hinv, one_mul, mul_comm]

private lemma rpow_neg_five_fourths_mul_frontPos {lam t : ℝ} (ht : 0 < t) :
    t ^ (-(5 : ℝ) / 4) * frontPos lam t = frontConst lam := by
  have hinv : t ^ (-(5 : ℝ) / 4) * t ^ ((5 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  rw [frontPos_def, mul_left_comm, hinv, mul_one]

/-- Self-similar scaling bridge behind the front (`x ≤ frontPos lam t`):
`t ^ (1/2) * asymptoticMeanTrait lam (t ^ (-5/4) * x) = meanTraitBehind lam x`. -/
theorem rpow_mul_asymptoticMeanTrait_of_le_frontPos {lam t x : ℝ} (ht : 0 < t)
    (hx : x ≤ frontPos lam t) :
    t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x) =
      meanTraitBehind lam x := by
  rw [asymptoticMeanTrait_eq_meanTraitBehind ((rpow_neg_five_fourths_mul_le_iff ht).mpr hx),
    meanTraitBehind_def, meanTraitBehind_def]
  have hsq : 6 * (t ^ (-(5 : ℝ) / 4) * x) ^ 2 = t ^ (-(5 : ℝ) / 2) * (6 * x ^ 2) := by
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
    norm_num; ring
  have htpow : t ^ ((1 : ℝ) / 2) * (t ^ (-(5 : ℝ) / 2)) ^ ((1 : ℝ) / 5) = 1 := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]; norm_num
  rw [hsq, Real.mul_rpow (by positivity) (by positivity)]
  calc
    t ^ ((1 : ℝ) / 2) * (lam ^ ((4 : ℝ) / 5) * ((t ^ (-(5 : ℝ) / 2)) ^ ((1 : ℝ) / 5) *
        (6 * x ^ 2) ^ ((1 : ℝ) / 5)))
      = lam ^ ((4 : ℝ) / 5) * ((t ^ ((1 : ℝ) / 2) * (t ^ (-(5 : ℝ) / 2)) ^ ((1 : ℝ) / 5)) *
          (6 * x ^ 2) ^ ((1 : ℝ) / 5)) := by ring
    _ = lam ^ ((4 : ℝ) / 5) * (6 * x ^ 2) ^ ((1 : ℝ) / 5) := by rw [htpow, one_mul]

/-- Self-similar scaling bridge ahead of the front (`frontPos lam t ≤ x`):
`t ^ (1/2) * asymptoticMeanTrait lam (t ^ (-5/4) * x) = meanTraitAhead lam t x`. -/
theorem rpow_mul_asymptoticMeanTrait_of_frontPos_le {lam t x : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (hx : frontPos lam t ≤ x) :
    t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x) =
      meanTraitAhead lam t x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [rpow_neg_five_fourths_mul_frontPos ht, asymptoticMeanTrait_frontConst hlam.le,
      ← Real.sqrt_eq_rpow, meanTraitAhead_frontPos hlam ht]
    ring
  · have hy : frontConst lam < t ^ (-(5 : ℝ) / 4) * x :=
      not_le.mp (mt (rpow_neg_five_fourths_mul_le_iff ht).mp (not_le.mpr hgt))
    have hx0 : 0 ≤ x := ((frontPos_pos hlam ht).trans hgt).le
    rw [asymptoticMeanTrait_eq_rpow_of_gt hy, meanTraitAhead_def,
      Real.mul_rpow (by positivity) hx0, ← Real.rpow_mul ht.le]
    have hright : (3 * lam ^ 2 * x ^ 2 / (2 * t)) ^ ((1 : ℝ) / 3) =
        (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (t ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by
      rw [show 3 * lam ^ 2 * x ^ 2 / (2 * t) = (3 * lam ^ 2 / 2) * (t⁻¹ * x ^ 2) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (inv_nonneg.mpr ht.le) (sq_nonneg x),
        ← Real.rpow_neg_one, ← Real.rpow_mul ht.le, sq_rpow_eq_rpow_of_nonneg hx0]
      norm_num
    have htexp : t ^ ((1 : ℝ) / 2) * t ^ (-(5 : ℝ) / 4 * ((2 : ℝ) / 3)) = t ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_add ht]; norm_num
    rw [hright]
    calc
      t ^ ((1 : ℝ) / 2) * ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) *
          (t ^ (-(5 : ℝ) / 4 * ((2 : ℝ) / 3)) * x ^ ((2 : ℝ) / 3)))
        = (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) *
            ((t ^ ((1 : ℝ) / 2) * t ^ (-(5 : ℝ) / 4 * ((2 : ℝ) / 3))) * x ^ ((2 : ℝ) / 3)) := by
          ring
      _ = (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (t ^ (-(1 : ℝ) / 3) * x ^ ((2 : ℝ) / 3)) := by
          rw [htexp]

/-- Combined piecewise self-similar mean-trait bridge to `FrontConjecture`. -/
theorem rpow_mul_asymptoticMeanTrait_eq {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x : ℝ) :
    t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x) =
      if x ≤ frontPos lam t then meanTraitBehind lam x else meanTraitAhead lam t x := by
  split_ifs with hx
  · exact rpow_mul_asymptoticMeanTrait_of_le_frontPos ht hx
  · exact rpow_mul_asymptoticMeanTrait_of_frontPos_le hlam ht (not_le.mp hx).le

/-- Self-similar prefactor bridge ahead of the front:
`Real.exp (-t * asymptoticPrefactor lam (t ^ (-5/4) * x)) = frontPrefactor lam t x`. -/
theorem exp_neg_mul_asymptoticPrefactor_of_frontPos_le {lam t x : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (hx : frontPos lam t ≤ x) :
    Real.exp (-t * asymptoticPrefactor lam (t ^ (-(5 : ℝ) / 4) * x)) =
      frontPrefactor lam t x := by
  have hy : frontConst lam ≤ t ^ (-(5 : ℝ) / 4) * x := by
    rw [← rpow_neg_five_fourths_mul_frontPos (lam := lam) ht]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hinv : t ^ (-(5 : ℝ) / 4) * t ^ ((5 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  have hdiv : (t ^ (-(5 : ℝ) / 4) * x) / frontConst lam = x / frontPos lam t := by
    rw [frontPos_def, div_eq_div_iff (frontConst_pos hlam).ne'
      (mul_pos (frontConst_pos hlam) (Real.rpow_pos_of_pos ht _)).ne']
    calc
      t ^ (-(5 : ℝ) / 4) * x * (frontConst lam * t ^ ((5 : ℝ) / 4))
        = x * frontConst lam * (t ^ (-(5 : ℝ) / 4) * t ^ ((5 : ℝ) / 4)) := by ring
      _ = x * frontConst lam := by rw [hinv, mul_one]
  rw [asymptoticPrefactor_eq_prefactorRate hlam hy, hdiv,
    frontPrefactor_eq_exp_neg_prefactorRate]
  congr 1; ring

/-- Combined piecewise self-similar prefactor bridge to `FrontConjecture`. -/
theorem exp_neg_mul_asymptoticPrefactor_eq {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x : ℝ) :
    Real.exp (-t * asymptoticPrefactor lam (t ^ (-(5 : ℝ) / 4) * x)) =
      if x ≤ frontPos lam t then 1 else frontPrefactor lam t x := by
  split_ifs with hx
  · simp [asymptoticPrefactor_of_le ((rpow_neg_five_fourths_mul_le_iff ht).mpr hx)]
  · exact exp_neg_mul_asymptoticPrefactor_of_frontPos_le hlam ht (not_le.mp hx).le

/-- Exact factorization of `leadingFrontApprox` in terms of `asymptoticPrefactor` and
`asymptoticMeanTrait`. -/
theorem leadingFrontApprox_eq_asymptotic {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (x θ : ℝ) :
    leadingFrontApprox lam t x θ =
      Real.exp (-t * asymptoticPrefactor lam (t ^ (-(5 : ℝ) / 4) * x)) *
        Real.exp (-(θ - t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x)) ^ 2 /
          (4 * lam ^ 2)) := by
  rw [leadingFrontApprox_def, exp_neg_mul_asymptoticPrefactor_eq hlam ht x,
    rpow_mul_asymptoticMeanTrait_eq hlam ht x]
  split_ifs <;> simp

/-! ### 3. Regularity, Derivatives, and Repaired ODE Verification -/

/-- Global continuity of `asymptoticMeanTrait lam` on `ℝ` for `0 ≤ lam`. -/
theorem continuous_asymptoticMeanTrait {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (asymptoticMeanTrait lam) := by
  have hfun : asymptoticMeanTrait lam = fun y ↦ if y ≤ frontConst lam then
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (y ^ 2) ^ ((1 : ℝ) / 5)
    else (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (y ^ 2) ^ ((1 : ℝ) / 3) :=
    funext (asymptoticMeanTrait_def lam)
  rw [hfun]
  refine Continuous.if_le
    (continuous_const.mul ((continuous_pow 2).rpow_const fun _ ↦ Or.inr (by norm_num)))
    (continuous_const.mul ((continuous_pow 2).rpow_const fun _ ↦ Or.inr (by norm_num)))
    continuous_id continuous_const fun y hy ↦ ?_
  change y = frontConst lam at hy
  rw [← asymptoticMeanTrait_of_le hy.le, hy, asymptoticMeanTrait_frontConst hlam,
    sq_rpow_eq_rpow_of_nonneg (frontConst_nonneg lam)]
  norm_num; exact (asymptoticMeanTrait_right_frontConst hlam).symm

/-- Global continuity of `asymptoticPrefactor lam` on `ℝ` for `0 < lam`. -/
theorem continuous_asymptoticPrefactor {lam : ℝ} (hlam : 0 < lam) :
    Continuous (asymptoticPrefactor lam) := by
  have hfun : asymptoticPrefactor lam = fun y ↦ if y ≤ frontConst lam then 0
    else (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) - 1 :=
    funext (asymptoticPrefactor_def lam)
  rw [hfun]
  refine Continuous.if_le continuous_const
    ((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).sub
      continuous_const)
    continuous_id continuous_const fun y hy ↦ ?_
  change y = frontConst lam at hy
  rw [hy, asymptoticPrefactor_right_frontConst hlam, sub_self]

/-- `asymptoticPrefactor lam` is `C^1` on `ℝ \ {frontConst lam}` (including at `y = 0`). -/
theorem contDiffOn_asymptoticPrefactor (lam : ℝ) :
    ContDiffOn ℝ 1 (asymptoticPrefactor lam) ({frontConst lam}ᶜ) := by
  intro y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : asymptoticPrefactor lam =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      exact asymptoticPrefactor_of_le ht.le
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : asymptoticPrefactor lam =ᶠ[𝓝 y]
        fun t ↦ (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * t ^ ((4 : ℝ) / 3) - 1 := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      exact asymptoticPrefactor_of_gt ht
    have hcd : ContDiffAt ℝ 1
        (fun t ↦ (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * t ^ ((4 : ℝ) / 3) - 1) y :=
      (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne
        ((frontConst_nonneg lam).trans_lt hgt).ne')).sub contDiffAt_const
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- `asymptoticMeanTrait lam` is `C^1` on `ℝ \ {0, frontConst lam}`. -/
theorem contDiffOn_asymptoticMeanTrait (lam : ℝ) :
    ContDiffOn ℝ 1 (asymptoticMeanTrait lam) ({0, frontConst lam}ᶜ) := by
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.1
  rcases lt_or_gt_of_ne hy.2 with hlt | hgt
  · have hev : asymptoticMeanTrait lam =ᶠ[𝓝 y]
        fun t ↦ lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (t ^ 2) ^ ((1 : ℝ) / 5) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      exact asymptoticMeanTrait_of_le ht.le
    exact ((contDiffAt_const.mul ((contDiffAt_id.pow 2).rpow_const_of_ne hy2)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  · have hev : asymptoticMeanTrait lam =ᶠ[𝓝 y]
        fun t ↦ (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (t ^ 2) ^ ((1 : ℝ) / 3) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      exact asymptoticMeanTrait_of_gt ht
    exact ((contDiffAt_const.mul ((contDiffAt_id.pow 2).rpow_const_of_ne hy2)).congr_of_eventuallyEq
      hev).contDiffWithinAt

/-- Explicit derivative of `asymptoticMeanTrait lam` for `y < frontConst lam`, `y ≠ 0`
(valid both on `(-∞, 0)` and on `(0, frontConst lam)`). -/
theorem hasDerivAt_asymptoticMeanTrait_of_lt {lam y : ℝ}
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) :
    HasDerivAt (asymptoticMeanTrait lam) (2 / (5 * y) * asymptoticMeanTrait lam y) y := by
  have hev : asymptoticMeanTrait lam =ᶠ[𝓝 y]
      fun t ↦ lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (t ^ 2) ^ ((1 : ℝ) / 5) := by
    filter_upwards [eventually_lt_nhds hy_lt] with t ht
    exact asymptoticMeanTrait_of_le ht.le
  refine (((hasDerivAt_sq_rpow_inv (p := (1 : ℝ) / 5) hy0).const_mul _).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [asymptoticMeanTrait_of_le hy_lt.le]; ring

/-- Explicit derivative of `asymptoticMeanTrait lam` for `frontConst lam < y`. -/
theorem hasDerivAt_asymptoticMeanTrait_of_gt {lam y : ℝ} (hy_gt : frontConst lam < y) :
    HasDerivAt (asymptoticMeanTrait lam) (2 / (3 * y) * asymptoticMeanTrait lam y) y := by
  have hy0 : y ≠ 0 := ((frontConst_nonneg lam).trans_lt hy_gt).ne'
  have hev : asymptoticMeanTrait lam =ᶠ[𝓝 y]
      fun t ↦ (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * (t ^ 2) ^ ((1 : ℝ) / 3) := by
    filter_upwards [eventually_gt_nhds hy_gt] with t ht
    exact asymptoticMeanTrait_of_gt ht
  refine (((hasDerivAt_sq_rpow_inv (p := (1 : ℝ) / 3) hy0).const_mul _).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [asymptoticMeanTrait_of_gt hy_gt]; ring

/-- Explicit derivative of `asymptoticPrefactor lam` for `y < frontConst lam`. -/
theorem hasDerivAt_asymptoticPrefactor_of_lt {lam y : ℝ} (hy_lt : y < frontConst lam) :
    HasDerivAt (asymptoticPrefactor lam) 0 y := by
  have hev : asymptoticPrefactor lam =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_lt_nhds hy_lt] with t ht
    exact asymptoticPrefactor_of_le ht.le
  exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev

/-- Explicit derivative of `asymptoticPrefactor lam` for `frontConst lam < y`. -/
theorem hasDerivAt_asymptoticPrefactor_of_gt {lam y : ℝ} (hy_gt : frontConst lam < y) :
    HasDerivAt (asymptoticPrefactor lam)
      (4 / (3 * y) * (asymptoticPrefactor lam y + 1)) y := by
  have hypos : 0 < y := (frontConst_nonneg lam).trans_lt hy_gt
  have hev : asymptoticPrefactor lam =ᶠ[𝓝 y]
      fun t ↦ (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * t ^ ((4 : ℝ) / 3) - 1 := by
    filter_upwards [eventually_gt_nhds hy_gt] with t ht
    exact asymptoticPrefactor_of_gt ht
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ ((4 : ℝ) / 3))
      (((4 : ℝ) / 3) * y ^ ((4 : ℝ) / 3 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hypos.ne') (p := (4 : ℝ) / 3)
  refine (((hpow.const_mul _).sub_const 1).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [asymptoticPrefactor_of_gt hy_gt, rpow_sub_one_eq_div hypos]
  have hyne : y ≠ 0 := hypos.ne'
  field_simp; ring

private lemma asymptotic_prod_ahead {lam y : ℝ} (hlam : 0 < lam) (hy_gt : frontConst lam < y) :
    asymptoticMeanTrait lam y * (asymptoticPrefactor lam y + 1) = (3 / 8 : ℝ) * y ^ 2 := by
  have hy0 : 0 ≤ y := (frontConst_nonneg lam).trans hy_gt.le
  rw [asymptoticMeanTrait_eq_rpow_of_gt hy_gt, asymptoticPrefactor_of_gt hy_gt, sub_add_cancel]
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, mul_pow,
    rpow_pow_eq_self (by positivity) (by norm_num),
    rpow_pow_eq_pow 2 hy0 (by norm_num),
    rpow_pow_eq_pow 2 (by positivity) (by norm_num),
    rpow_pow_eq_pow 4 hy0 (by norm_num)]
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp; ring

private lemma asymptotic_sq_ahead {lam y : ℝ} (hlam : 0 < lam) (hy_gt : frontConst lam < y) :
    32 * lam ^ 2 * (asymptoticPrefactor lam y + 1) ^ 2 =
      3 * y ^ 2 * asymptoticMeanTrait lam y := by
  have hy0 : 0 ≤ y := (frontConst_nonneg lam).trans hy_gt.le
  rw [asymptoticMeanTrait_eq_rpow_of_gt hy_gt, asymptoticPrefactor_of_gt hy_gt, sub_add_cancel]
  have hb3 : ((3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3)) ^ 3 =
      (3 / (16 * lam)) ^ 2 * y ^ 4 := by
    rw [mul_pow, rpow_pow_eq_pow 2 (by positivity) (by norm_num),
      rpow_pow_eq_pow 4 hy0 (by norm_num)]
  have ha3 : ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3)) ^ 3 =
      (3 * lam ^ 2 / 2) * y ^ 2 := by
    rw [mul_pow, rpow_pow_eq_self (by positivity) (by norm_num),
      rpow_pow_eq_pow 2 hy0 (by norm_num)]
  refine (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp ?_
  have hlam0 : lam ≠ 0 := hlam.ne'
  calc
    (32 * lam ^ 2 * ((3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3)) ^ 2) ^ 3
      = 32 ^ 3 * lam ^ 6 * (((3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3)) ^ 3) ^ 2 := by
        ring
    _ = 32 ^ 3 * lam ^ 6 * ((3 / (16 * lam)) ^ 2 * y ^ 4) ^ 2 := by rw [hb3]
    _ = 27 * y ^ 6 * ((3 * lam ^ 2 / 2) * y ^ 2) := by field_simp; ring
    _ = 27 * y ^ 6 * ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3)) ^ 3 := by rw [ha3]
    _ = (3 * y ^ 2 * ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3))) ^ 3 := by ring

/-- For `0 < lam`, `asymptoticMeanTrait lam` and `asymptoticPrefactor lam` satisfy the
coupled front ODE system at every `y ∈ ℝ \ {0, frontConst lam}`. -/
theorem satisfiesFrontODESystemAt_asymptotic {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    SatisfiesFrontODESystemAt lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  rcases hy with ⟨hy0, hyc⟩
  rcases lt_or_gt_of_ne hyc with hlt | hgt
  · refine satisfiesFrontODESystemAt_of_hasDerivAt
      (hasDerivAt_asymptoticMeanTrait_of_lt hlt hy0)
      (hasDerivAt_asymptoticPrefactor_of_lt hlt) ?_ ?_
    · simp only [hlt, ↓reduceIte, asymptoticPrefactor_of_le hlt.le]; ring
    · simp only [mul_zero, zero_pow two_ne_zero, sub_zero]
      field_simp; ring
  · have hypos : y ≠ 0 := ((frontConst_nonneg lam).trans_lt hgt).ne'
    have hnot : ¬ y < frontConst lam := not_lt.mpr hgt.le
    refine satisfiesFrontODESystemAt_of_hasDerivAt
      (hasDerivAt_asymptoticMeanTrait_of_gt hgt)
      (hasDerivAt_asymptoticPrefactor_of_gt hgt) ?_ ?_
    · simp only [hnot, ↓reduceIte, add_zero]
      have hprod := asymptotic_prod_ahead hlam hgt
      have hlhs : -asymptoticPrefactor lam y +
          (5 / 4 : ℝ) * y * (4 / (3 * y) * (asymptoticPrefactor lam y + 1)) -
          asymptoticMeanTrait lam y * (4 / (3 * y) * (asymptoticPrefactor lam y + 1)) ^ 2 =
          -(asymptoticPrefactor lam y) + 5 / 3 * (asymptoticPrefactor lam y + 1) -
            16 / (9 * y ^ 2) * (asymptoticMeanTrait lam y * (asymptoticPrefactor lam y + 1)) *
              (asymptoticPrefactor lam y + 1) := by
        field_simp; ring
      rw [hlhs, hprod]
      field_simp; ring
    · have hprod := asymptotic_prod_ahead hlam hgt
      have hsq := asymptotic_sq_ahead hlam hgt
      have hlhs : -(5 / 4 : ℝ) * y * (2 / (3 * y) * asymptoticMeanTrait lam y) +
          (1 / 2 : ℝ) * asymptoticMeanTrait lam y -
          2 * lam ^ 2 * (4 / (3 * y) * (asymptoticPrefactor lam y + 1)) ^ 2 +
          2 * asymptoticMeanTrait lam y * (4 / (3 * y) * (asymptoticPrefactor lam y + 1)) *
            (2 / (3 * y) * asymptoticMeanTrait lam y) =
          -(1 / 3 : ℝ) * asymptoticMeanTrait lam y -
            (32 * lam ^ 2 * (asymptoticPrefactor lam y + 1) ^ 2) / (9 * y ^ 2) +
            16 / (9 * y ^ 2) * asymptoticMeanTrait lam y *
              (asymptoticMeanTrait lam y * (asymptoticPrefactor lam y + 1)) := by
        field_simp; ring
      rw [hlhs, hprod, hsq]
      field_simp; ring

/-! ### 4. Proposition 1 Failure Witnesses (Erratum 1) -/

/-- For `0 < lam`, `0` belongs to `({frontConst lam}ᶜ)`. -/
theorem zero_mem_compl_frontConst {lam : ℝ} (hlam : 0 < lam) :
    (0 : ℝ) ∈ ({frontConst lam}ᶜ : Set ℝ) := by
  simp [(frontConst_pos hlam).ne]

/-- Infinite vertical-cusp difference-quotient blow-up of `asymptoticMeanTrait lam` at `0` for
`0 < lam`. -/
theorem tendsto_abs_div_asymptoticMeanTrait_nhdsNE_zero {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto
      (fun y : ℝ ↦ |(asymptoticMeanTrait lam y - asymptoticMeanTrait lam 0) / y|)
      (𝓝[≠] 0) Filter.atTop := by
  have hcoeff : 0 < lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) :=
    mul_pos (Real.rpow_pos_of_pos hlam _) (by positivity)
  have htend : Filter.Tendsto
      (fun y : ℝ ↦ (lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5)) * |y| ^ (-(3 : ℝ) / 5))
      (𝓝[≠] 0) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hcoeff
      ((tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(3 : ℝ) / 5 < 0)).comp
        tendsto_abs_nhdsNE_zero)
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (frontConst_pos hlam)),
    eventually_mem_nhdsWithin] with y hy_lt hy0
  rw [asymptoticMeanTrait_zero_right, sub_zero, asymptoticMeanTrait_of_le hy_lt.le, abs_div]
  have hsq : (y ^ 2) ^ ((1 : ℝ) / 5) = |y| ^ ((2 : ℝ) / 5) := by
    rw [← sq_abs, sq_rpow_eq_rpow_of_nonneg (abs_nonneg y)]; norm_num
  have hc_abs : |lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * |y| ^ ((2 : ℝ) / 5)| =
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * |y| ^ ((2 : ℝ) / 5) :=
    abs_of_nonneg (by positivity)
  rw [hsq, hc_abs, mul_div_assoc]
  congr 1
  calc
    |y| ^ (-(3 : ℝ) / 5) = |y| ^ ((2 : ℝ) / 5 + (-1 : ℝ)) := by norm_num
    _ = |y| ^ ((2 : ℝ) / 5) * |y| ^ (-1 : ℝ) := Real.rpow_add (abs_pos.mpr hy0) _ _
    _ = |y| ^ ((2 : ℝ) / 5) / |y| := by rw [Real.rpow_neg_one, ← div_eq_mul_inv]

/-- `asymptoticMeanTrait lam` is not differentiable at `0 ∈ ({frontConst lam}ᶜ)` for
`0 < lam`. -/
theorem not_differentiableAt_asymptoticMeanTrait_zero {lam : ℝ} (hlam : 0 < lam) :
    ¬ DifferentiableAt ℝ (asymptoticMeanTrait lam) 0 := by
  intro hdiff
  have hlim : Filter.Tendsto
      (fun y : ℝ ↦ |(asymptoticMeanTrait lam y - asymptoticMeanTrait lam 0) / y|)
      (𝓝[≠] 0) (𝓝 |deriv (asymptoticMeanTrait lam) 0|) := by
    refine hdiff.hasDerivAt.tendsto_slope_zero.abs.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with y _
    dsimp [slope]
    rw [zero_add, inv_mul_eq_div]
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_abs_div_asymptoticMeanTrait_nhdsNE_zero hlam) _ hlim

/-- `asymptoticMeanTrait lam` is not `C^1` on `({frontConst lam}ᶜ)` for `0 < lam`. -/
theorem not_contDiffOn_asymptoticMeanTrait_compl {lam : ℝ} (hlam : 0 < lam) :
    ¬ ContDiffOn ℝ 1 (asymptoticMeanTrait lam) ({frontConst lam}ᶜ) := by
  intro hcd
  have h0 := zero_mem_compl_frontConst hlam
  exact not_differentiableAt_asymptoticMeanTrait_zero hlam
    ((hcd 0 h0).contDiffAt (isOpen_compl_singleton.mem_nhds h0) |>.differentiableAt_one)

/-- `asymptoticMeanTrait lam` and `asymptoticPrefactor lam` fail `SatisfiesFrontODESystemAt`
at `0 ∈ ({frontConst lam}ᶜ)` for `0 < lam`. -/
theorem not_satisfiesFrontODESystemAt_asymptotic_zero {lam : ℝ} (hlam : 0 < lam) :
    ¬ SatisfiesFrontODESystemAt lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) 0 := by
  intro hode
  rw [satisfiesFrontODESystemAt_iff] at hode
  exact not_differentiableAt_asymptoticMeanTrait_zero hlam hode.1

/-- Exact left-hand derivative `4 / 5 * lam / frontConst lam` of `asymptoticMeanTrait lam` at
`frontConst lam` for `0 < lam`. -/
theorem hasDerivWithinAt_asymptoticMeanTrait_Iic_frontConst {lam : ℝ} (hlam : 0 < lam) :
    HasDerivWithinAt (asymptoticMeanTrait lam) (4 / 5 * lam / frontConst lam)
      (Set.Iic (frontConst lam)) (frontConst lam) := by
  have hfc : 0 < frontConst lam := frontConst_pos hlam
  let g : ℝ → ℝ := fun y ↦ lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * y ^ ((2 : ℝ) / 5)
  have hg : HasDerivAt g (4 / 5 * lam / frontConst lam) (frontConst lam) := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hfc.ne') (p := (2 : ℝ) / 5)).const_mul
      _).congr_deriv ?_
    have hfront : lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (frontConst lam) ^ ((2 : ℝ) / 5) =
        2 * lam := by
      rw [← asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hfc.le le_rfl]
      exact asymptoticMeanTrait_frontConst hlam.le
    rw [rpow_sub_one_eq_div hfc]
    calc
      lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * ((2 : ℝ) / 5 * (frontConst lam ^ ((2 : ℝ) / 5) /
          frontConst lam))
        = (2 / 5 : ℝ) / frontConst lam *
            (lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * frontConst lam ^ ((2 : ℝ) / 5)) := by ring
      _ = 4 / 5 * lam / frontConst lam := by rw [hfront]; ring
  have hev : asymptoticMeanTrait lam =ᶠ[𝓝[Set.Iic (frontConst lam)] (frontConst lam)] g := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds hfc)] with y hyc hy0
    exact asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hy0 hyc
  exact hg.hasDerivWithinAt.congr_of_eventuallyEq hev
    (asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hfc.le le_rfl)

/-- Exact right-hand derivative `4 / 3 * lam / frontConst lam` of `asymptoticMeanTrait lam` at
`frontConst lam` for `0 < lam`. -/
theorem hasDerivWithinAt_asymptoticMeanTrait_Ici_frontConst {lam : ℝ} (hlam : 0 < lam) :
    HasDerivWithinAt (asymptoticMeanTrait lam) (4 / 3 * lam / frontConst lam)
      (Set.Ici (frontConst lam)) (frontConst lam) := by
  have hfc : 0 < frontConst lam := frontConst_pos hlam
  let g : ℝ → ℝ := fun y ↦ (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * y ^ ((2 : ℝ) / 3)
  have hg : HasDerivAt g (4 / 3 * lam / frontConst lam) (frontConst lam) := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hfc.ne') (p := (2 : ℝ) / 3)).const_mul
      _).congr_deriv ?_
    rw [rpow_sub_one_eq_div hfc]
    calc
      (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * ((2 : ℝ) / 3 * (frontConst lam ^ ((2 : ℝ) / 3) /
          frontConst lam))
        = (2 / 3 : ℝ) / frontConst lam *
            ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) * frontConst lam ^ ((2 : ℝ) / 3)) := by ring
      _ = 4 / 3 * lam / frontConst lam := by
          rw [asymptoticMeanTrait_right_frontConst hlam.le]; ring
  have heq : ∀ y ∈ Set.Ici (frontConst lam), asymptoticMeanTrait lam y = g y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hgt
    · dsimp [g]
      rw [asymptoticMeanTrait_frontConst hlam.le, asymptoticMeanTrait_right_frontConst hlam.le]
    · exact asymptoticMeanTrait_eq_rpow_of_gt hgt
  exact hg.hasDerivWithinAt.congr heq (heq _ le_rfl)

/-- Sharpness at the front: `asymptoticMeanTrait lam` is not differentiable at `frontConst lam`
for `0 < lam`. -/
theorem not_differentiableAt_asymptoticMeanTrait_frontConst {lam : ℝ} (hlam : 0 < lam) :
    ¬ DifferentiableAt ℝ (asymptoticMeanTrait lam) (frontConst lam) := by
  have hfc0 : frontConst lam ≠ 0 := (frontConst_pos hlam).ne'
  refine not_differentiableAt_of_hasDerivWithinAt_ne
    (hasDerivWithinAt_asymptoticMeanTrait_Iic_frontConst hlam)
    (hasDerivWithinAt_asymptoticMeanTrait_Ici_frontConst hlam) fun heq ↦ ?_
  have hmul : 4 / 5 * lam = 4 / 3 * lam := by
    calc
      4 / 5 * lam = (4 / 5 * lam / frontConst lam) * frontConst lam := by field_simp
      _ = (4 / 3 * lam / frontConst lam) * frontConst lam := by rw [heq]
      _ = 4 / 3 * lam := by field_simp
  linarith

/-- Exact left-hand derivative `0` of `asymptoticPrefactor lam` at `frontConst lam`. -/
theorem hasDerivWithinAt_asymptoticPrefactor_Iic_frontConst (lam : ℝ) :
    HasDerivWithinAt (asymptoticPrefactor lam) 0 (Set.Iic (frontConst lam)) (frontConst lam) :=
  (hasDerivWithinAt_const (frontConst lam) (Set.Iic (frontConst lam)) (0 : ℝ)).congr
    (fun _ hy ↦ asymptoticPrefactor_of_le hy) (asymptoticPrefactor_frontConst lam)

/-- Exact right-hand derivative `4 / (3 * frontConst lam)` of `asymptoticPrefactor lam` at
`frontConst lam` for `0 < lam`. -/
theorem hasDerivWithinAt_asymptoticPrefactor_Ici_frontConst {lam : ℝ} (hlam : 0 < lam) :
    HasDerivWithinAt (asymptoticPrefactor lam) (4 / (3 * frontConst lam))
      (Set.Ici (frontConst lam)) (frontConst lam) := by
  have hfc : 0 < frontConst lam := frontConst_pos hlam
  let g : ℝ → ℝ := fun y ↦ (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) - 1
  have hg : HasDerivAt g (4 / (3 * frontConst lam)) (frontConst lam) := by
    refine (((Real.hasDerivAt_rpow_const (Or.inl hfc.ne') (p := (4 : ℝ) / 3)).const_mul
      _).sub_const 1).congr_deriv ?_
    rw [rpow_sub_one_eq_div hfc]
    calc
      (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * ((4 : ℝ) / 3 * (frontConst lam ^ ((4 : ℝ) / 3) /
          frontConst lam))
        = (4 / 3 : ℝ) / frontConst lam *
            ((3 / (16 * lam)) ^ ((2 : ℝ) / 3) * frontConst lam ^ ((4 : ℝ) / 3)) := by ring
      _ = 4 / (3 * frontConst lam) := by
          rw [asymptoticPrefactor_right_frontConst hlam]; ring
  have heq : ∀ y ∈ Set.Ici (frontConst lam), asymptoticPrefactor lam y = g y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hgt
    · dsimp [g]
      rw [asymptoticPrefactor_frontConst, asymptoticPrefactor_right_frontConst hlam, sub_self]
    · exact asymptoticPrefactor_of_gt hgt
  exact hg.hasDerivWithinAt.congr heq (heq _ le_rfl)

/-- Sharpness at the front: `asymptoticPrefactor lam` is not differentiable at `frontConst lam`
for `0 < lam`. -/
theorem not_differentiableAt_asymptoticPrefactor_frontConst {lam : ℝ} (hlam : 0 < lam) :
    ¬ DifferentiableAt ℝ (asymptoticPrefactor lam) (frontConst lam) := by
  have hfc : 0 < frontConst lam := frontConst_pos hlam
  refine not_differentiableAt_of_hasDerivWithinAt_ne
    (hasDerivWithinAt_asymptoticPrefactor_Iic_frontConst lam)
    (hasDerivWithinAt_asymptoticPrefactor_Ici_frontConst hlam) ?_
  exact ((by positivity : (0 : ℝ) < 4 / (3 * frontConst lam)).ne)

/-! ### 5. Remark 1 Obstructions and Sharp Uniqueness Repairs (Erratum 2) -/

/-- No single global power-law pair `a(y) = C * y ^ m`, `b(y) = K * y ^ n - 1` can satisfy the
coupled front ODE system on `(0, y_c) ∪ (y_c, ∞)` for `0 < y_c`, because continuity at `y_c`
contradicts the indicator jump. -/
theorem not_satisfiesFrontODESystemAt_powerLaw {lam y_c C K m n : ℝ} (hyc : 0 < y_c) :
    ¬ (∀ y > 0, y ≠ y_c →
      SatisfiesFrontODESystemAt lam y_c (fun t ↦ C * t ^ m) (fun t ↦ K * t ^ n - 1) y) := by
  intro hode
  let a : ℝ → ℝ := fun t ↦ C * t ^ m
  let b : ℝ → ℝ := fun t ↦ K * t ^ n - 1
  have hb_deriv : ∀ t > 0, HasDerivAt b (K * n * t ^ (n - 1)) t := fun t ht ↦ by
    simpa [b, mul_assoc] using
      ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := n)).const_mul K).sub_const (1 : ℝ)
  let phi : ℝ → ℝ := fun t ↦
    -b t + (5 / 4 : ℝ) * t * (K * n * t ^ (n - 1)) - a t * (K * n * t ^ (n - 1)) ^ 2
  have hphi_cont : ContinuousAt phi y_c :=
    ((hb_deriv y_c hyc).continuousAt.neg.add ((continuousAt_const.mul continuousAt_id).mul
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hyc.ne'))))).sub
      ((continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hyc.ne'))).mul
        ((continuousAt_const.mul
          (continuousAt_id.rpow continuousAt_const (Or.inl hyc.ne'))).pow 2))
  have hleft : Filter.Tendsto phi (𝓝[<] y_c) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hyc)] with y hlt hpos
    have hys := hode y hpos hlt.ne
    rw [satisfiesFrontODESystemAt_iff, (hb_deriv y hpos).deriv] at hys
    have he1 := hys.2.2.1
    have hlt' : y < y_c := hlt
    simp only [hlt', ↓reduceIte] at he1
    dsimp [phi]; linarith
  have hright : Filter.Tendsto phi (𝓝[>] y_c) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hgt
    have hys := hode y (hyc.trans hgt) hgt.ne'
    rw [satisfiesFrontODESystemAt_iff, (hb_deriv y (hyc.trans hgt)).deriv] at hys
    have he1 := hys.2.2.1
    simp only [not_lt.mpr hgt.le, ↓reduceIte] at he1
    dsimp [phi]; linarith
  linarith [tendsto_nhds_unique hphi_cont.continuousWithinAt.tendsto hleft,
    tendsto_nhds_unique hphi_cont.continuousWithinAt.tendsto hright]

/-- Symmetric `(y ^ 2) ^ (m / 2)` variant: no single global power law with
`a(y) = C * (y ^ 2) ^ (m / 2)` and `b(y) = K * y ^ n - 1` satisfies the coupled front ODE
system on `(0, y_c) ∪ (y_c, ∞)` for `0 < y_c`. -/
theorem not_satisfiesFrontODESystemAt_powerLaw_sq {lam y_c C K m n : ℝ} (hyc : 0 < y_c) :
    ¬ (∀ y > 0, y ≠ y_c →
      SatisfiesFrontODESystemAt lam y_c
        (fun t ↦ C * (t ^ 2) ^ (m / 2)) (fun t ↦ K * t ^ n - 1) y) := by
  intro hode
  refine not_satisfiesFrontODESystemAt_powerLaw (lam := lam) (C := C) (K := K) (m := m) (n := n)
    hyc fun y hy_pos hy_ne ↦ ?_
  have hev : (fun t : ℝ ↦ C * t ^ m) =ᶠ[𝓝 y] (fun t : ℝ ↦ C * (t ^ 2) ^ (m / 2)) := by
    filter_upwards [eventually_gt_nhds hy_pos] with t ht
    rw [sq_rpow_eq_rpow_of_nonneg ht.le]; congr 2; ring
  exact (satisfiesFrontODESystemAt_congr_of_eventuallyEq hev Filter.EventuallyEq.rfl).mpr
    (hode y hy_pos hy_ne)

/-- 1-parameter family of continuous `(-∞, 0)` singular Euler branches for the mean trait profile,
agreeing with `asymptoticMeanTrait lam` on `[0, ∞)` and taking `Q_neg * (-y) ^ (2/5)` on
`(-∞, 0)`. -/
noncomputable def asymptoticNegBranch (lam Q_neg y : ℝ) : ℝ :=
  if y < 0 then Q_neg * (-y) ^ ((2 : ℝ) / 5) else asymptoticMeanTrait lam y

/-- Definitional equality for `asymptoticNegBranch`. -/
theorem asymptoticNegBranch_def (lam Q_neg y : ℝ) :
    asymptoticNegBranch lam Q_neg y =
      if y < 0 then Q_neg * (-y) ^ ((2 : ℝ) / 5) else asymptoticMeanTrait lam y := by rfl

/-- Evaluation of `asymptoticNegBranch` for `y < 0`. -/
@[simp, grind =]
theorem asymptoticNegBranch_of_lt {lam Q_neg y : ℝ} (hy : y < 0) :
    asymptoticNegBranch lam Q_neg y = Q_neg * (-y) ^ ((2 : ℝ) / 5) := by
  simp [asymptoticNegBranch_def, hy]

/-- Evaluation of `asymptoticNegBranch` for `0 ≤ y`. -/
@[simp, grind =]
theorem asymptoticNegBranch_of_nonneg {lam Q_neg y : ℝ} (hy : 0 ≤ y) :
    asymptoticNegBranch lam Q_neg y = asymptoticMeanTrait lam y := by
  simp [asymptoticNegBranch_def, not_lt.mpr hy]

/-- Continuity of `asymptoticNegBranch lam Q_neg` on `ℝ` for `0 ≤ lam`. -/
theorem continuous_asymptoticNegBranch {lam : ℝ} (hlam : 0 ≤ lam) (Q_neg : ℝ) :
    Continuous (asymptoticNegBranch lam Q_neg) := by
  have hfun : asymptoticNegBranch lam Q_neg =
      fun y ↦ if 0 ≤ y then asymptoticMeanTrait lam y else Q_neg * (-y) ^ ((2 : ℝ) / 5) := by
    ext y; rw [asymptoticNegBranch_def]; split_ifs <;> first | rfl | omega | linarith
  rw [hfun]
  refine Continuous.if_le (continuous_asymptoticMeanTrait hlam)
    (continuous_const.mul (continuous_id.neg.rpow_const fun _ ↦ Or.inr (by norm_num)))
    continuous_const continuous_id fun y hy ↦ ?_
  change (0 : ℝ) = y at hy
  rw [← hy, asymptoticMeanTrait_zero_right, neg_zero, Real.zero_rpow (by norm_num), mul_zero]

/-- `asymptoticNegBranch lam Q_neg` is `C^1` on `ℝ \ {0, frontConst lam}`. -/
theorem contDiffOn_asymptoticNegBranch (lam Q_neg : ℝ) :
    ContDiffOn ℝ 1 (asymptoticNegBranch lam Q_neg) ({0, frontConst lam}ᶜ) := by
  intro y hy_mem
  have hy := hy_mem
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  rcases lt_or_gt_of_ne hy.1 with hy_neg | hy_pos
  · have hev : asymptoticNegBranch lam Q_neg =ᶠ[𝓝 y] fun t ↦ Q_neg * (-t) ^ ((2 : ℝ) / 5) := by
      filter_upwards [eventually_lt_nhds hy_neg] with t ht
      exact asymptoticNegBranch_of_lt ht
    exact ((contDiffAt_const.mul (contDiffAt_id.neg.rpow_const_of_ne
      (neg_ne_zero.mpr hy.1))).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : asymptoticNegBranch lam Q_neg =ᶠ[𝓝 y] asymptoticMeanTrait lam := by
      filter_upwards [eventually_gt_nhds hy_pos] with t ht
      exact asymptoticNegBranch_of_nonneg ht.le
    have hopen : IsOpen ({0, frontConst lam}ᶜ : Set ℝ) :=
      (Set.finite_singleton (frontConst lam)).insert 0 |>.isClosed.isOpen_compl
    exact (((contDiffOn_asymptoticMeanTrait lam).contDiffAt
      (hopen.mem_nhds hy_mem)).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Every `asymptoticNegBranch lam Q_neg` solves the coupled front ODE system on
`ℝ \ {0, frontConst lam}` for `0 < lam`. -/
theorem satisfiesFrontODESystemAt_asymptoticNegBranch {lam Q_neg y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    SatisfiesFrontODESystemAt lam (frontConst lam)
      (asymptoticNegBranch lam Q_neg) (asymptoticPrefactor lam) y := by
  have hy_mem := hy
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  rcases lt_or_gt_of_ne hy.1 with hy_neg | hy_pos
  · have hfc_gt : y < frontConst lam := hy_neg.trans_le (frontConst_nonneg lam)
    have hneg_pos : 0 < -y := neg_pos.mpr hy_neg
    have hev : asymptoticNegBranch lam Q_neg =ᶠ[𝓝 y] fun t ↦ Q_neg * (-t) ^ ((2 : ℝ) / 5) := by
      filter_upwards [eventually_lt_nhds hy_neg] with t ht
      exact asymptoticNegBranch_of_lt ht
    have ha_deriv : HasDerivAt (asymptoticNegBranch lam Q_neg)
        (2 / (5 * y) * asymptoticNegBranch lam Q_neg y) y := by
      have hneg := (hasDerivAt_neg y).rpow_const (Or.inl hneg_pos.ne') (p := (2 : ℝ) / 5)
      refine ((hneg.const_mul Q_neg).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [asymptoticNegBranch_of_lt hy_neg, rpow_sub_one_eq_div hneg_pos]
      have hyne : y ≠ 0 := hy.1
      field_simp
    refine satisfiesFrontODESystemAt_of_hasDerivAt ha_deriv
      (hasDerivAt_asymptoticPrefactor_of_lt hfc_gt) ?_ ?_
    · simp only [hfc_gt, ↓reduceIte, asymptoticPrefactor_of_le hfc_gt.le]; ring
    · simp only [mul_zero, zero_pow two_ne_zero, sub_zero]
      have hyne : y ≠ 0 := hy.1
      field_simp; ring
  · have hev : asymptoticNegBranch lam Q_neg =ᶠ[𝓝 y] asymptoticMeanTrait lam := by
      filter_upwards [eventually_gt_nhds hy_pos] with t ht
      exact asymptoticNegBranch_of_nonneg ht.le
    rw [satisfiesFrontODESystemAt_congr_of_eventuallyEq hev Filter.EventuallyEq.rfl]
    exact satisfiesFrontODESystemAt_asymptotic hlam hy_mem

/-- Distinctness of `asymptoticNegBranch lam Q_neg` from `asymptoticMeanTrait lam` whenever
`Q_neg ≠ lam ^ (4/5) * 6 ^ (1/5)`. -/
theorem asymptoticNegBranch_ne_asymptoticMeanTrait {lam Q_neg : ℝ}
    (hQ : Q_neg ≠ lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5)) :
    asymptoticNegBranch lam Q_neg ≠ asymptoticMeanTrait lam := by
  intro heq
  have h1 := congrFun heq (-1)
  rw [asymptoticNegBranch_of_lt (by norm_num),
    asymptoticMeanTrait_eq_rpow_of_nonpos (by norm_num)] at h1
  norm_num at h1
  exact hQ h1

/-- For `0 < lam`, there exists a distinct continuous, `C^1(ℝ \ {0, frontConst lam})`,
everywhere-positive-away-from-`0` solution of the coupled front ODE system sharing the same
`asymptoticPrefactor lam`. -/
theorem exists_distinct_asymptotic_solution {lam : ℝ} (hlam : 0 < lam) :
    ∃ a : ℝ → ℝ, Continuous a ∧ ContDiffOn ℝ 1 a ({0, frontConst lam}ᶜ) ∧
      (∀ y ≠ 0, 0 < a y) ∧
      (∀ y ∈ ({0, frontConst lam}ᶜ : Set ℝ),
        SatisfiesFrontODESystemAt lam (frontConst lam) a (asymptoticPrefactor lam) y) ∧
      a ≠ asymptoticMeanTrait lam := by
  let Q_neg := 2 * lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5)
  have hQ_pos : 0 < Q_neg := by positivity
  have hQ_ne : Q_neg ≠ lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) := by
    have hpos : 0 < lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) := by positivity
    dsimp [Q_neg]; linarith
  refine ⟨asymptoticNegBranch lam Q_neg, continuous_asymptoticNegBranch hlam.le Q_neg,
    contDiffOn_asymptoticNegBranch lam Q_neg, fun y hy0 ↦ ?_,
    fun _ hy ↦ satisfiesFrontODESystemAt_asymptoticNegBranch hlam hy,
    asymptoticNegBranch_ne_asymptoticMeanTrait hQ_ne⟩
  rcases lt_or_gt_of_ne hy0 with hlt | hgt
  · rw [asymptoticNegBranch_of_lt hlt]
    exact mul_pos hQ_pos (Real.rpow_pos_of_pos (neg_pos.mpr hlt) _)
  · rw [asymptoticNegBranch_of_nonneg hgt.le]
    exact asymptoticMeanTrait_pos hlam hy0

/-- Ahead-of-front power-law uniqueness: any positive power-law pair `a(y) = C * y ^ m`,
`b(y) = K * y ^ n - 1` on `(y_c, ∞)` with `b(y_c^+) = 0` solving the front ODE system on
`(y_c, ∞)` uniquely determines `m = 2/3`, `n = 4/3`, `C = (3 * lam ^ 2 / 2) ^ (1/3)`,
`K = (3 / (16 * lam)) ^ (2/3)`, and `y_c = frontConst lam`. -/
theorem eq_frontConst_of_powerLaw_ahead {lam y_c C K m n : ℝ} {a b : ℝ → ℝ}
    (hlam : 0 < lam) (hyc : 0 < y_c)
    (ha_eq : ∀ y > y_c, a y = C * y ^ m) (ha_pos : ∀ y > y_c, 0 < a y)
    (hb_eq : ∀ y > y_c, b y = K * y ^ n - 1) (hb_pos : ∀ y > y_c, 0 < b y)
    (hb_lim : Filter.Tendsto b (𝓝[>] y_c) (𝓝 0))
    (hode : ∀ y > y_c, SatisfiesFrontODESystemAt lam y_c a b y) :
    m = 2 / 3 ∧ n = 4 / 3 ∧
      C = (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) ∧
      K = (3 / (16 * lam)) ^ ((2 : ℝ) / 3) ∧
      y_c = frontConst lam := by
  have hy1 : y_c < y_c + 1 := by linarith
  have hy2 : y_c < y_c + 2 := by linarith
  have hy1_pos : 0 < y_c + 1 := by linarith
  have hC_pos : 0 < C := by
    have h := ha_pos (y_c + 1) hy1
    rw [ha_eq (y_c + 1) hy1] at h
    exact (mul_pos_iff.mp h).elim And.left fun hc ↦
      False.elim (lt_asymm (Real.rpow_pos_of_pos hy1_pos _) hc.2)
  have hK_pos : 0 < K := by
    have h := hb_pos (y_c + 1) hy1
    rw [hb_eq (y_c + 1) hy1, sub_pos] at h
    exact (mul_pos_iff.mp (zero_lt_one.trans h)).elim And.left fun hc ↦
      False.elim (lt_asymm (Real.rpow_pos_of_pos hy1_pos _) hc.2)
  have hKyc : K * y_c ^ n = 1 := by
    have hcont : ContinuousAt (fun y : ℝ ↦ K * y ^ n - 1) y_c :=
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hyc.ne'))).sub
        continuousAt_const
    have hev : b =ᶠ[𝓝[>] y_c] fun y : ℝ ↦ K * y ^ n - 1 := by
      filter_upwards [self_mem_nhdsWithin] with y hy; exact hb_eq y hy
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((hcont.continuousWithinAt.tendsto (s := Set.Ioi y_c)).congr' hev.symm) hb_lim)
  have hn_ne : n ≠ 0 := by
    rintro rfl
    have h := hb_pos (y_c + 1) hy1
    rw [hb_eq (y_c + 1) hy1] at h
    simp only [Real.rpow_zero, mul_one] at hKyc h
    linarith
  have heq_deriv : ∀ y > y_c,
      deriv a y = C * m * y ^ (m - 1) ∧ deriv b y = K * n * y ^ (n - 1) := fun y hy ↦ by
    have ha_ev : a =ᶠ[𝓝 y] fun t : ℝ ↦ C * t ^ m := by
      filter_upwards [eventually_gt_nhds hy] with t ht; exact ha_eq t ht
    have hb_ev : b =ᶠ[𝓝 y] fun t : ℝ ↦ K * t ^ n - 1 := by
      filter_upwards [eventually_gt_nhds hy] with t ht; exact hb_eq t ht
    exact ⟨by simpa [mul_assoc] using
        (((Real.hasDerivAt_rpow_const (Or.inl (hyc.trans hy).ne') (p := m)).const_mul
          C).congr_of_eventuallyEq ha_ev).deriv,
      by simpa [mul_assoc] using
        ((((Real.hasDerivAt_rpow_const (Or.inl (hyc.trans hy).ne') (p := n)).const_mul
          K).sub_const 1).congr_of_eventuallyEq hb_ev).deriv⟩
  have hode1 : ∀ y > y_c, (5 / 4 : ℝ) * n - 1 = C * K * n ^ 2 * y ^ (m + n - 2) := fun y hy ↦ by
    have hy_pos := hyc.trans hy
    have hys := hode y hy
    rw [satisfiesFrontODESystemAt_iff] at hys
    have he1 := hys.2.2.1
    simp only [not_lt.mpr hy.le, ↓reduceIte] at he1
    rw [ha_eq y hy, hb_eq y hy, (heq_deriv y hy).2] at he1
    have hyn1 : y * y ^ (n - 1) = y ^ n := mul_rpow_sub_one hy_pos
    have hyn2 : (y ^ (n - 1)) ^ 2 = y ^ (2 * n - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy_pos.le]; ring_nf
    have hym2n : y ^ m * y ^ (2 * n - 2) = y ^ (m + n - 2) * y ^ n := by
      rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; ring_nf
    refine mul_right_cancel₀ (mul_pos hK_pos (Real.rpow_pos_of_pos hy_pos n)).ne' ?_
    calc
      ((5 / 4 : ℝ) * n - 1) * (K * y ^ n)
        = -(K * y ^ n - 1) + (5 / 4 : ℝ) * K * n * (y * y ^ (n - 1)) - 1 := by rw [hyn1]; ring
      _ = C * K ^ 2 * n ^ 2 * (y ^ m * (y ^ (n - 1)) ^ 2) := by linarith
      _ = (C * K * n ^ 2 * y ^ (m + n - 2)) * (K * y ^ n) := by rw [hyn2, hym2n]; ring
  have hmn2 : m + n - 2 = 0 := eq_zero_of_rpow_eq_of_lt hy1_pos (by linarith) <|
    mul_left_cancel₀ (mul_pos (mul_pos hC_pos hK_pos) (sq_pos_of_ne_zero hn_ne)).ne'
      ((hode1 (y_c + 1) hy1).symm.trans (hode1 (y_c + 2) hy2))
  have hCK : (5 / 4 : ℝ) * n - 1 = C * K * n ^ 2 := by
    simpa [hmn2] using hode1 (y_c + 1) hy1
  have hode2 : ∀ y > y_c, (-(5 / 4 : ℝ) * m + 1 / 2) * C + 2 * C ^ 2 * K * m * n =
      (2 * lam ^ 2 * K ^ 2 * n ^ 2) * y ^ (2 * n - 2 - m) := fun y hy ↦ by
    have hy_pos := hyc.trans hy
    have hys := hode y hy
    rw [satisfiesFrontODESystemAt_iff] at hys
    have he2 := hys.2.2.2
    rw [ha_eq y hy, (heq_deriv y hy).1, (heq_deriv y hy).2] at he2
    have hym1 : y * y ^ (m - 1) = y ^ m := mul_rpow_sub_one hy_pos
    have hyn2 : (y ^ (n - 1)) ^ 2 = y ^ (2 * n - 2 - m) * y ^ m := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]; ring_nf
    have hymnm : y ^ m * y ^ (n - 1) * y ^ (m - 1) = y ^ m := by
      rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; congr 1; linarith
    refine mul_right_cancel₀ (Real.rpow_pos_of_pos hy_pos m).ne' ?_
    calc
      ((-(5 / 4 : ℝ) * m + 1 / 2) * C + 2 * C ^ 2 * K * m * n) * y ^ m
        = -(5 / 4 : ℝ) * C * m * (y * y ^ (m - 1)) + 1 / 2 * C * y ^ m +
            2 * C ^ 2 * K * m * n * (y ^ m * y ^ (n - 1) * y ^ (m - 1)) := by
              rw [hym1, hymnm]; ring
      _ = 2 * lam ^ 2 * K ^ 2 * n ^ 2 * (y ^ (n - 1)) ^ 2 := by linarith
      _ = (2 * lam ^ 2 * K ^ 2 * n ^ 2 * y ^ (2 * n - 2 - m)) * y ^ m := by rw [hyn2]; ring
  have h2nm : 2 * n - 2 - m = 0 := eq_zero_of_rpow_eq_of_lt hy1_pos (by linarith) <|
    mul_left_cancel₀ (mul_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hlam.ne'))
      (sq_pos_of_ne_zero hK_pos.ne')) (sq_pos_of_ne_zero hn_ne)).ne'
      ((hode2 (y_c + 1) hy1).symm.trans (hode2 (y_c + 2) hy2))
  have hn_val : n = 4 / 3 := by linarith
  have hm_val : m = 2 / 3 := by linarith
  have hCK_val : C * K = 3 / 8 := by rw [hn_val] at hCK; linarith
  have hCK_eq : (-(5 / 4 : ℝ) * m + 1 / 2) * C + 2 * C ^ 2 * K * m * n =
      2 * lam ^ 2 * K ^ 2 * n ^ 2 := by simpa [h2nm] using hode2 (y_c + 1) hy1
  have hC3 : C ^ 3 = 3 * lam ^ 2 / 2 := by
    rw [hm_val, hn_val] at hCK_eq
    have h2 : (1 / 3 : ℝ) * C = (32 / 9 : ℝ) * lam ^ 2 * K ^ 2 := by
      linear_combination hCK_eq - 16 / 9 * C * hCK_val
    calc
      C ^ 3 = 3 * C ^ 2 * ((1 / 3 : ℝ) * C) := by ring
      _ = (32 / 3 : ℝ) * lam ^ 2 * (C * K) ^ 2 := by rw [h2]; ring
      _ = 3 * lam ^ 2 / 2 := by rw [hCK_val]; ring
  have hC_val : C = (3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3) :=
    (pow_left_inj₀ hC_pos.le (by positivity) (by decide : 3 ≠ 0)).mp
      (by rw [hC3, rpow_pow_eq_self (by positivity) (by norm_num)])
  have hK3 : K ^ 3 = (3 / (16 * lam)) ^ 2 := by
    have hC0 : C ≠ 0 := hC_pos.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hK_eq : K = 3 / (8 * C) := eq_div_of_mul_eq (by positivity) (by linarith)
    rw [hK_eq, div_pow, mul_pow, hC3]; field_simp; ring
  have hK_val : K = (3 / (16 * lam)) ^ ((2 : ℝ) / 3) :=
    (pow_left_inj₀ hK_pos.le (by positivity) (by decide : 3 ≠ 0)).mp
      (by rw [hK3, rpow_pow_eq_pow 2 (by positivity) (by norm_num)])
  have hyc_val : y_c = frontConst lam := by
    rw [hn_val] at hKyc
    have hyc4 : (3 / (16 * lam)) ^ 2 * y_c ^ 4 = 1 := by
      have h3 := congrArg (· ^ 3) hKyc
      rw [mul_pow, rpow_pow_eq_pow 4 hyc.le (by norm_num), one_pow, hK3] at h3
      exact h3
    have hpow4 : y_c ^ 4 = frontConst lam ^ 4 := by
      rw [show frontConst lam ^ 4 = (frontConst lam ^ 2) ^ 2 by ring, sq_frontConst hlam.le]
      have hlam0 : lam ≠ 0 := hlam.ne'
      have h3ne : (3 / (16 * lam)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      calc
        y_c ^ 4 = ((3 / (16 * lam)) ^ 2 * y_c ^ 4) / (3 / (16 * lam)) ^ 2 := by field_simp
        _ = 1 / (3 / (16 * lam)) ^ 2 := by rw [hyc4]
        _ = (16 * lam / 3) ^ 2 := by field_simp
    exact (pow_left_inj₀ hyc.le (frontConst_nonneg lam) (by decide : 4 ≠ 0)).mp hpow4
  exact ⟨hm_val, hn_val, hC_val, hK_val, hyc_val⟩

private lemma const_mul_rpow_two_fifths_of_ode {lam y_c : ℝ} {a b : ℝ → ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hb : ∀ y ∈ s, b y = 0)
    (hode : ∀ y ∈ s, SatisfiesFrontODESystemAt lam y_c a b y) :
    ∀ y ∈ s, y ≠ 0 →
      HasDerivAt (fun t ↦ a t * (t ^ 2) ^ (-(1 : ℝ) / 5)) 0 y := by
  intro y hy hy0
  have hys := hode y hy
  rw [satisfiesFrontODESystemAt_iff] at hys
  have hb_ev : b =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hs.mem_nhds hy] with t ht; exact hb t ht
  have hdb : deriv b y = 0 := by rw [hb_ev.deriv_eq, deriv_const']
  have he2 := hys.2.2.2
  rw [hdb] at he2
  have hode_s : -(5 / 4 : ℝ) * y * deriv a y + 1 / 2 * a y = 0 := by linarith
  refine (hys.1.hasDerivAt.mul (hasDerivAt_sq_rpow_inv (p := -(1 : ℝ) / 5) hy0)).congr_deriv ?_
  calc
    deriv a y * (y ^ 2) ^ (-(1 : ℝ) / 5) +
        a y * (2 * (-(1 : ℝ) / 5) / y * (y ^ 2) ^ (-(1 : ℝ) / 5))
      = -(4 / (5 * y)) * (y ^ 2) ^ (-(1 : ℝ) / 5) *
          (-(5 / 4 : ℝ) * y * deriv a y + 1 / 2 * a y) := by
        field_simp; ring
    _ = 0 := by rw [hode_s, mul_zero]

/-- Uniqueness on `[0, ∞)`: any continuous profiles `a, b` on `[0, ∞)` with `b = 0` on
`(0, y_c]`, positive power-law tails `a(y) = C * y ^ m` and `b(y) = K * y ^ n - 1` on
`(y_c, ∞)`, and solving the front ODE system on `(0, y_c) ∪ (y_c, ∞)` must have
`y_c = frontConst lam` and coincide with `asymptoticMeanTrait lam` and
`asymptoticPrefactor lam` on all of `[0, ∞)`. -/
theorem eqOn_Ici_asymptotic_of_powerLaw_ahead {lam y_c C K m n : ℝ} {a b : ℝ → ℝ}
    (hlam : 0 < lam) (hyc : 0 < y_c)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hb_cont : ContinuousOn b (Set.Ici 0))
    (hb_behind : ∀ y ∈ Set.Ioc 0 y_c, b y = 0)
    (ha_eq : ∀ y > y_c, a y = C * y ^ m) (ha_pos : ∀ y > y_c, 0 < a y)
    (hb_eq : ∀ y > y_c, b y = K * y ^ n - 1) (hb_pos : ∀ y > y_c, 0 < b y)
    (hode : ∀ y ∈ Set.Ioo 0 y_c ∪ Set.Ioi y_c, SatisfiesFrontODESystemAt lam y_c a b y) :
    y_c = frontConst lam ∧
      Set.EqOn a (asymptoticMeanTrait lam) (Set.Ici 0) ∧
      Set.EqOn b (asymptoticPrefactor lam) (Set.Ici 0) := by
  have hb_yc : b y_c = 0 := hb_behind y_c ⟨hyc, le_rfl⟩
  have hb_cont_yc : ContinuousAt b y_c := hb_cont.continuousAt (Ici_mem_nhds hyc)
  have hb_lim : Filter.Tendsto b (𝓝[>] y_c) (𝓝 0) := by
    rw [← hb_yc]; exact hb_cont_yc.tendsto.mono_left nhdsWithin_le_nhds
  rcases eq_frontConst_of_powerLaw_ahead hlam hyc ha_eq ha_pos hb_eq hb_pos hb_lim
    (fun y hy ↦ hode y (Or.inr hy)) with ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfc : 0 < frontConst lam := frontConst_pos hlam
  let g : ℝ → ℝ := fun y ↦ a y * (y ^ 2) ^ (-(1 : ℝ) / 5)
  have hg_deriv : ∀ y ∈ Set.Ioo 0 (frontConst lam), HasDerivAt g 0 y := fun y hy ↦
    const_mul_rpow_two_fifths_of_ode isOpen_Ioo (fun t ht ↦ hb_behind t ⟨ht.1, ht.2.le⟩)
      (fun t ht ↦ hode t (Or.inl ht)) y hy hy.1.ne'
  let Q_pos := g (frontConst lam / 2)
  have hQ_pos : ∀ y ∈ Set.Ioo 0 (frontConst lam), a y = Q_pos * y ^ ((2 : ℝ) / 5) := fun y hy ↦ by
    have hconst := isConstOn_Ioo_of_hasDerivAt_zero hg_deriv hy
      (⟨by linarith, by linarith⟩ : frontConst lam / 2 ∈ Set.Ioo 0 (frontConst lam))
    have hpow : (y ^ 2) ^ (-(1 : ℝ) / 5) * y ^ ((2 : ℝ) / 5) = 1 := by
      rw [sq_rpow_eq_rpow_of_nonneg hy.1.le, ← Real.rpow_add hy.1]; norm_num
    calc
      a y = (a y * (y ^ 2) ^ (-(1 : ℝ) / 5)) * y ^ ((2 : ℝ) / 5) := by rw [mul_assoc, hpow, mul_one]
      _ = g (frontConst lam / 2) * y ^ ((2 : ℝ) / 5) := by rw [← hconst]
  have ha_cont_fc : ContinuousAt a (frontConst lam) := ha_cont.continuousAt (Ici_mem_nhds hfc)
  have ha_yc : a (frontConst lam) = 2 * lam := by
    have hright : Filter.Tendsto a (𝓝[>] (frontConst lam)) (𝓝 (2 * lam)) := by
      have hev : a =ᶠ[𝓝[>] (frontConst lam)] asymptoticMeanTrait lam := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [ha_eq y hy, asymptoticMeanTrait_eq_rpow_of_gt hy]
      have hcont := (continuous_asymptoticMeanTrait hlam.le).continuousAt (x := frontConst lam)
      have hcont_t := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (frontConst lam)))
      rw [asymptoticMeanTrait_frontConst hlam.le] at hcont_t
      exact hcont_t.congr' hev.symm
    exact tendsto_nhds_unique (ha_cont_fc.tendsto.mono_left nhdsWithin_le_nhds) hright
  have hQ_val : Q_pos = lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) := by
    have hleft_q : Filter.Tendsto a (𝓝[<] (frontConst lam))
        (𝓝 (Q_pos * (frontConst lam) ^ ((2 : ℝ) / 5))) := by
      have hcont_q : ContinuousAt (fun y : ℝ ↦ Q_pos * y ^ ((2 : ℝ) / 5)) (frontConst lam) :=
        continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hfc.ne'))
      have hev : a =ᶠ[𝓝[<] (frontConst lam)] fun y : ℝ ↦ Q_pos * y ^ ((2 : ℝ) / 5) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hfc)] with y hyc hy0
        exact hQ_pos y ⟨hy0, hyc⟩
      exact (hcont_q.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    have heq := tendsto_nhds_unique hleft_q (ha_cont_fc.tendsto.mono_left nhdsWithin_le_nhds)
    rw [ha_yc, ← asymptoticMeanTrait_frontConst hlam.le,
      asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hfc.le le_rfl] at heq
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos hfc _).ne' heq
  have ha_zero : a 0 = 0 := by
    have hright_a : Filter.Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (a 0)) :=
      (ha_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 fun _ hy ↦ hy.le)
    have hcont_q : ContinuousAt (fun y : ℝ ↦ Q_pos * y ^ ((2 : ℝ) / 5)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))
    have hev : a =ᶠ[𝓝[>] (0 : ℝ)] fun y : ℝ ↦ Q_pos * y ^ ((2 : ℝ) / 5) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hfc)] with y hy0 hyc
      exact hQ_pos y ⟨hy0, hyc⟩
    have hright_q : Filter.Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht := hcont_q.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rw [show Q_pos * (0 : ℝ) ^ ((2 : ℝ) / 5) = 0 by simp] at ht
      exact ht.congr' hev.symm
    exact tendsto_nhds_unique hright_a hright_q
  have hb_zero : b 0 = 0 := by
    have hright_b : Filter.Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 (b 0)) :=
      (hb_cont 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 fun _ hy ↦ hy.le)
    have hev : b =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hfc)] with y hy0 hyc
      exact hb_behind y ⟨hy0, hyc.le⟩
    exact tendsto_nhds_unique hright_b (tendsto_const_nhds.congr' hev.symm)
  refine ⟨rfl, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le hy with rfl | hy0
    · rw [ha_zero, asymptoticMeanTrait_zero_right]
    · rcases lt_trichotomy y (frontConst lam) with hyc | rfl | hyc
      · rw [hQ_pos y ⟨hy0, hyc⟩, hQ_val, asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hy0.le hyc.le]
      · rw [ha_yc, asymptoticMeanTrait_frontConst hlam.le]
      · rw [ha_eq y hyc, asymptoticMeanTrait_eq_rpow_of_gt hyc]
  · rcases eq_or_lt_of_le hy with rfl | hy0
    · rw [hb_zero, asymptoticPrefactor_zero_right]
    · rcases le_or_gt y (frontConst lam) with hyc | hyc
      · rw [hb_behind y ⟨hy0, hyc⟩, asymptoticPrefactor_of_le hyc]
      · rw [hb_eq y hyc, asymptoticPrefactor_of_gt hyc]

/-- Global classification on `ℝ`: under continuity on `ℝ`, `b = 0` on `(-∞, y_c]`, positive
power-law tails ahead of `y_c`, and the front ODE system on `ℝ \ {0, y_c}`, we obtain
`y_c = frontConst lam`, `b = asymptoticPrefactor lam` everywhere, `a = asymptoticMeanTrait lam` on
`[0, ∞)`, `a y = Q_neg * (-y) ^ (2/5)` on `(-∞, 0)`, and `a = asymptoticMeanTrait lam` on all of
`ℝ` iff `a` is locally symmetric on `(-y_c, y_c)`. -/
theorem eq_asymptotic_classification_of_powerLaw_ahead {lam y_c C K m n : ℝ} {a b : ℝ → ℝ}
    (hlam : 0 < lam) (hyc : 0 < y_c)
    (ha_cont : Continuous a) (hb_cont : Continuous b)
    (hb_behind : ∀ y ≤ y_c, b y = 0)
    (ha_eq : ∀ y > y_c, a y = C * y ^ m) (ha_pos : ∀ y > y_c, 0 < a y)
    (hb_eq : ∀ y > y_c, b y = K * y ^ n - 1) (hb_pos : ∀ y > y_c, 0 < b y)
    (hode : ∀ y ∈ ({0, y_c}ᶜ : Set ℝ), SatisfiesFrontODESystemAt lam y_c a b y) :
    y_c = frontConst lam ∧
      b = asymptoticPrefactor lam ∧
      Set.EqOn a (asymptoticMeanTrait lam) (Set.Ici 0) ∧
      (∃ Q_neg : ℝ, ∀ y < 0, a y = Q_neg * (-y) ^ ((2 : ℝ) / 5)) ∧
      (a = asymptoticMeanTrait lam ↔ ∀ y ∈ Set.Ioo 0 y_c, a (-y) = a y) := by
  have hIci := eqOn_Ici_asymptotic_of_powerLaw_ahead hlam hyc ha_cont.continuousOn
    hb_cont.continuousOn (fun y hy ↦ hb_behind y hy.2) ha_eq ha_pos hb_eq hb_pos
    fun y hy ↦ hode y (by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      rcases hy with ⟨hy0, hyc'⟩ | hygt
      · exact ⟨hy0.ne', hyc'.ne⟩
      · exact ⟨(hyc.trans hygt).ne', hygt.ne'⟩)
  rcases hIci with ⟨hyc_eq, ha_Ici, hb_Ici⟩
  have hb_all : b = asymptoticPrefactor lam := by
    ext y
    by_cases hy0 : 0 ≤ y
    · exact hb_Ici hy0
    · rw [hb_behind y ((not_le.mp hy0).le.trans hyc.le),
        asymptoticPrefactor_of_le ((not_le.mp hy0).le.trans (frontConst_nonneg lam))]
  let hfun : ℝ → ℝ := fun y ↦ a y * (y ^ 2) ^ (-(1 : ℝ) / 5)
  have hh_deriv : ∀ y ∈ Set.Iio (0 : ℝ), HasDerivAt hfun 0 y := fun y hy ↦
    const_mul_rpow_two_fifths_of_ode isOpen_Iio (fun t ht ↦ hb_behind t (ht.le.trans hyc.le))
      (fun t ht ↦ hode t (by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ht.ne, (ht.trans hyc).ne⟩)) y hy hy.ne
  have hQ_neg : ∀ y < 0, a y = hfun (-1) * (-y) ^ ((2 : ℝ) / 5) := fun y hy ↦ by
    have hconst := isConstOn_Ioo_of_hasDerivAt_zero
      (fun z hz ↦ hh_deriv z hz.2)
      (⟨by linarith [min_le_left y (-1)], hy⟩ : y ∈ Set.Ioo (min y (-1) - 1) 0)
      (⟨by linarith [min_le_right y (-1)], by norm_num⟩ : (-1 : ℝ) ∈ Set.Ioo (min y (-1) - 1) 0)
    have hpow : (y ^ 2) ^ (-(1 : ℝ) / 5) * (-y) ^ ((2 : ℝ) / 5) = 1 := by
      rw [← neg_sq, sq_rpow_eq_rpow_of_nonneg (neg_pos.mpr hy).le,
        ← Real.rpow_add (neg_pos.mpr hy)]
      norm_num
    calc
      a y = (a y * (y ^ 2) ^ (-(1 : ℝ) / 5)) * (-y) ^ ((2 : ℝ) / 5) := by
          rw [mul_assoc, hpow, mul_one]
      _ = hfun (-1) * (-y) ^ ((2 : ℝ) / 5) := by rw [← hconst]
  refine ⟨hyc_eq, hb_all, ha_Ici, ⟨hfun (-1), hQ_neg⟩, ?_⟩
  refine ⟨fun heq y hy ↦ ?_, fun hsym ↦ ?_⟩
  · rw [heq, asymptoticMeanTrait_neg_of_abs_le]
    rw [abs_of_pos hy.1, ← hyc_eq]; exact hy.2.le
  · have hy₀ : y_c / 2 ∈ Set.Ioo 0 y_c := ⟨by linarith, by linarith⟩
    have hsym₀ := hsym (y_c / 2) hy₀
    have hneg_val : a (-(y_c / 2)) = hfun (-1) * (y_c / 2) ^ ((2 : ℝ) / 5) := by
      simpa using hQ_neg (-(y_c / 2)) (by linarith [hy₀.1])
    have hpos_val : a (y_c / 2) =
        lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) * (y_c / 2) ^ ((2 : ℝ) / 5) := by
      rw [ha_Ici hy₀.1.le]
      exact asymptoticMeanTrait_eq_rpow_of_nonneg_of_le hy₀.1.le (hyc_eq ▸ hy₀.2.le)
    rw [hneg_val, hpos_val] at hsym₀
    have hQ_eq : hfun (-1) = lam ^ ((4 : ℝ) / 5) * 6 ^ ((1 : ℝ) / 5) :=
      mul_right_cancel₀ (Real.rpow_pos_of_pos hy₀.1 _).ne' hsym₀
    ext y
    by_cases hy0 : 0 ≤ y
    · exact ha_Ici hy0
    · have hylt : y < 0 := not_le.mp hy0
      rw [hQ_neg y hylt, hQ_eq, asymptoticMeanTrait_eq_rpow_of_nonpos hylt.le]

end Papers.arxiv_2105_02523

end

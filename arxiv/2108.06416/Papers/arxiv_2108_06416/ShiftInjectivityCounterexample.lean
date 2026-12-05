module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.Injectivity
public import Papers.arxiv_2108_06416.NarrowingChannelField

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2108_06416.DimensionRunawayCounterexample

/-!
# Shift-System Counterexample to Partial Injectivity (`arXiv:2108.06416v8`)

Formalizes an explicit smooth one-dimensional counterexample `shiftInjectivityField` showing that
the shift-system hypotheses `(G1)`, `(G2)`, `(G3*)`, `IsShiftForwardComplete`, and
`∀ c, SatisfiesBNNMYC (shiftDiffField f c)` force only `IsPseudoPartiallyInjective` and do not
imply `IsPartiallyInjective`.

## Main declarations

* `Papers.«arxiv-2108.06416».shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».shiftInjectivityField_def`,
  `Papers.«arxiv-2108.06416».shiftInjectivityField_apply_zero`:
  smooth scalar field `f(t, x) = (-x₀ + 4 η(x₀ - 3 e^t)) e₀` on `Euc 1`.
* `Papers.«arxiv-2108.06416».satisfiesG1_shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».satisfiesG2_shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».satisfiesG3Star_shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».isShiftForwardComplete_shiftInjectivityField`:
  verification of `(G1)`, `(G2)`, `(G3*)`, and global shift forward completeness.
* `Papers.«arxiv-2108.06416».isGNUAS_shiftDiffField_shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».satisfiesBNNMYC_shiftDiffField_shiftInjectivityField`:
  global uniform stability and global attractivity (`IsGNUAS`, hence `SatisfiesBNNMYC`) of every
  spatial shift `shiftDiffField shiftInjectivityField c`.
* `Papers.«arxiv-2108.06416».not_isPartiallyInjective_shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».isPseudoPartiallyInjective_shiftInjectivityField`,
  `Papers.«arxiv-2108.06416».not_isPartiallyInjective_of_satisfiesBNNMYC_shifts_counterexample`:
  refutation of the per-field shift implication to `IsPartiallyInjective`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  Section 3, Theorem 1 (`\label{inyectividad}`, `\label{auxiliar-G}`, lines 832–866).

## Formalization Notes

* Theorem 1 (`\label{inyectividad}`, `main.tex:832–866`) concludes `IsPartiallyInjective`, whereas
  its proof (`main.tex:853–863`) picks a possibly `t`-dependent colliding pair `(x_t, y_t)` for
  each `t ≥ τ` and applies **B-NUMYC** to the shift `z' = F_s(z + x_t) - F_s(x_t)`, which gives a
  constant nonzero solution only when `(x, y)` is fixed independently of `s ≥ τ`.
* Thus the shift-system hypotheses yield `IsPseudoPartiallyInjective`
  (`isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts` in `Injectivity.lean`), and
  `not_isPartiallyInjective_of_satisfiesBNNMYC_shifts_counterexample` exhibits
  `shiftInjectivityField` satisfying `(G1)`, `(G2)`, `(G3*)`, `IsShiftForwardComplete`, and
  `∀ c, SatisfiesBNNMYC (shiftDiffField f c)` (indeed `IsGNUAS (shiftDiffField f c)`) while
  colliding at `(3 e^t) e₀` and `(3 e^t + 4) e₀` for every `t ≥ 0` (`¬ IsPartiallyInjective f`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

section ShiftInjectivityCounterexample

private noncomputable def e0_1 : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma e0_1_apply : e0_1 0 = 1 := by simp [e0_1]

private lemma norm_e0_1 : ‖e0_1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

private lemma eq_smul_e0_1 (x : Euc 1) : x = x 0 • e0_1 := by
  ext i; rw [Subsingleton.elim i 0]; simp [e0_1]

private lemma norm_euc1_eq_abs (x : Euc 1) : ‖x‖ = |x 0| := by
  conv_lhs => rw [eq_smul_e0_1 x]
  rw [norm_smul, norm_e0_1, mul_one, Real.norm_eq_abs]

private lemma sq_norm_euc1 (x : Euc 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [norm_euc1_eq_abs, sq_abs]

private def shiftEtaDeriv (s : ℝ) : ℝ := -bnnmycCutoffDeriv s

private lemma continuous_shiftEtaDeriv : Continuous shiftEtaDeriv :=
  continuous_bnnmycCutoffDeriv.neg

private lemma shiftEtaDeriv_of_le_one {s : ℝ} (hs : s ≤ 1) : shiftEtaDeriv s = 0 := by
  simp [shiftEtaDeriv, bnnmycCutoffDeriv_of_le_one hs]

private lemma abs_shiftEtaDeriv_le (s : ℝ) : |shiftEtaDeriv s| ≤ 3 / 2 := by
  rw [shiftEtaDeriv, abs_neg]; exact abs_bnnmycCutoffDeriv_le s

private lemma hasDerivAt_narrowingChannelEta (s : ℝ) :
    HasDerivAt narrowingChannelEta (shiftEtaDeriv s) s := by
  have heq : narrowingChannelEta = fun u ↦ 1 - bnnmycCutoff u :=
    funext narrowingChannelEta_def
  rw [heq]
  exact ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_bnnmycCutoff s)).congr_deriv
    (by simp [shiftEtaDeriv])

private lemma continuous_narrowingChannelEta : Continuous narrowingChannelEta :=
  Differentiable.continuous fun s ↦ (hasDerivAt_narrowingChannelEta s).differentiableAt

private lemma abs_narrowingChannelEta_sub_le (a b : ℝ) :
    |narrowingChannelEta a - narrowingChannelEta b| ≤ (3 / 2 : ℝ) * |a - b| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hasDerivAt_narrowingChannelEta z).differentiableAt)
      (fun z _ ↦ by
        rw [(hasDerivAt_narrowingChannelEta z).deriv, Real.norm_eq_abs]
        exact abs_shiftEtaDeriv_le z)
      trivial trivial

private lemma abs_narrowingChannelEta_sub_le_one (a b : ℝ) :
    |narrowingChannelEta a - narrowingChannelEta b| ≤ 1 :=
  abs_le.mpr
    ⟨by linarith [narrowingChannelEta_nonneg a, narrowingChannelEta_le_one b],
     by linarith [narrowingChannelEta_le_one a, narrowingChannelEta_nonneg b]⟩

/-- Smooth one-dimensional nonautonomous vector field
`f(t, x) = (-x₀ + 4 narrowingChannelEta (x₀ - 3 e^t)) e₀` on `Euc 1`. -/
noncomputable def shiftInjectivityField (t : ℝ) (x : Euc 1) : Euc 1 :=
  (-x 0 + 4 * narrowingChannelEta (x 0 - 3 * Real.exp t)) •
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional unfolding of `shiftInjectivityField`. -/
theorem shiftInjectivityField_def (t : ℝ) (x : Euc 1) :
    shiftInjectivityField t x =
      (-x 0 + 4 * narrowingChannelEta (x 0 - 3 * Real.exp t)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  unfold shiftInjectivityField; rfl

/-- Coordinate `0` value of `shiftInjectivityField`. -/
@[simp, grind =] theorem shiftInjectivityField_apply_zero (t : ℝ) (x : Euc 1) :
    shiftInjectivityField t x 0 = -x 0 + 4 * narrowingChannelEta (x 0 - 3 * Real.exp t) := by
  simp [shiftInjectivityField]

private lemma hasFDerivAt_shiftInjectivityField (t : ℝ) (x : Euc 1) :
    HasFDerivAt (shiftInjectivityField t)
      ((-1 + 4 * shiftEtaDeriv (x 0 - 3 * Real.exp t)) • ContinuousLinearMap.id ℝ (Euc 1)) x := by
  let c₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have harg : HasFDerivAt (fun y : Euc 1 ↦ y 0 - 3 * Real.exp t) c₀ x :=
    c₀.hasFDerivAt.sub_const _
  have heta : HasFDerivAt (fun y : Euc 1 ↦ narrowingChannelEta (y 0 - 3 * Real.exp t))
      (shiftEtaDeriv (x 0 - 3 * Real.exp t) • c₀) x := by
    refine ((hasDerivAt_narrowingChannelEta _).hasFDerivAt.comp x harg).congr_fderiv ?_
    ext v; simp [c₀, smul_eq_mul, mul_comm]
  have hlin : HasFDerivAt
      (fun y : Euc 1 ↦ -y 0 + 4 * narrowingChannelEta (y 0 - 3 * Real.exp t))
      ((-1 + 4 * shiftEtaDeriv (x 0 - 3 * Real.exp t)) • c₀) x := by
    refine (c₀.hasFDerivAt.neg.add (heta.const_mul 4)).congr_fderiv ?_
    ext v; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  refine (hlin.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
  ext v i; rw [Subsingleton.elim i 0]
  simp [c₀, smul_eq_mul]

private lemma fderiv_shiftInjectivityField (t : ℝ) (x : Euc 1) :
    fderiv ℝ (shiftInjectivityField t) x =
      (-1 + 4 * shiftEtaDeriv (x 0 - 3 * Real.exp t)) • ContinuousLinearMap.id ℝ (Euc 1) :=
  (hasFDerivAt_shiftInjectivityField t x).fderiv

private lemma norm_fderiv_shiftInjectivityField_le (t : ℝ) (x : Euc 1) :
    ‖fderiv ℝ (shiftInjectivityField t) x‖ ≤ 7 := by
  rw [fderiv_shiftInjectivityField, norm_smul, Real.norm_eq_abs]
  have hscal : |-1 + 4 * shiftEtaDeriv (x 0 - 3 * Real.exp t)| ≤ 7 := by
    have h1 := abs_add_le (-1 : ℝ) (4 * shiftEtaDeriv (x 0 - 3 * Real.exp t))
    rw [abs_neg, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    linarith [abs_shiftEtaDeriv_le (x 0 - 3 * Real.exp t)]
  calc |-1 + 4 * shiftEtaDeriv (x 0 - 3 * Real.exp t)| *
        ‖ContinuousLinearMap.id ℝ (Euc 1)‖
    _ ≤ 7 * 1 := mul_le_mul hscal ContinuousLinearMap.norm_id_le (norm_nonneg _) (by norm_num)
    _ = 7 := mul_one 7

private lemma continuous_uncurry_shiftInjectivityField :
    Continuous (uncurry shiftInjectivityField) := by
  change Continuous fun p : ℝ × Euc 1 ↦
    (-p.2 0 + 4 * narrowingChannelEta (p.2 0 - 3 * Real.exp p.1)) • e0_1
  let c₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hx0 : Continuous fun p : ℝ × Euc 1 ↦ p.2 0 := c₀.continuous.comp continuous_snd
  have harg : Continuous fun p : ℝ × Euc 1 ↦ p.2 0 - 3 * Real.exp p.1 :=
    hx0.sub (continuous_const.mul (Real.continuous_exp.comp continuous_fst))
  exact (hx0.neg.add (continuous_const.mul (continuous_narrowingChannelEta.comp harg))).smul
    continuous_const

private lemma lipschitz_shiftInjectivityField (τ : ℝ) (x y : Euc 1) :
    ‖shiftInjectivityField τ x - shiftInjectivityField τ y‖ ≤ 7 * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_shiftInjectivityField τ z).differentiableAt)
    (fun z _ ↦ norm_fderiv_shiftInjectivityField_le τ z) convex_univ trivial trivial

/-- `shiftInjectivityField` satisfies condition `(G1)`. -/
theorem satisfiesG1_shiftInjectivityField : SatisfiesG1 shiftInjectivityField := by
  rw [satisfiesG1_iff]
  let c₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hcont_fd : Continuous fun p : ℝ × Euc 1 ↦
      (-1 + 4 * shiftEtaDeriv (p.2 0 - 3 * Real.exp p.1)) •
        ContinuousLinearMap.id ℝ (Euc 1) := by
    have hx0 : Continuous fun p : ℝ × Euc 1 ↦ p.2 0 := c₀.continuous.comp continuous_snd
    have harg : Continuous fun p : ℝ × Euc 1 ↦ p.2 0 - 3 * Real.exp p.1 :=
      hx0.sub (continuous_const.mul (Real.continuous_exp.comp continuous_fst))
    exact (continuous_const.add (continuous_const.mul (continuous_shiftEtaDeriv.comp harg))).smul
      continuous_const
  refine ⟨continuous_uncurry_shiftInjectivityField.continuousOn, fun t _ ↦ ?_,
    hcont_fd.continuousOn.congr fun p _ ↦ fderiv_shiftInjectivityField p.1 p.2,
    fun t₀ _ x₀ ↦ ⟨ODE.nonautFlowGlobal shiftInjectivityField t₀ x₀,
      isForwardSol_iff.mpr ⟨ODE.nonautFlowGlobal_init _ t₀ x₀, fun t _ ↦
        (ODE.hasDerivAt_nonautFlowGlobal continuous_uncurry_shiftInjectivityField
          lipschitz_shiftInjectivityField t₀ x₀ t).hasDerivWithinAt⟩⟩⟩
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, hcont_fd.comp (continuous_const.prodMk continuous_id), hasFDerivAt_shiftInjectivityField t⟩

/-- `shiftInjectivityField` satisfies condition `(G2)` (`shiftInjectivityField t 0 = 0`). -/
theorem satisfiesG2_shiftInjectivityField : SatisfiesG2 shiftInjectivityField :=
  satisfiesG2_iff.mpr fun t _ ↦ by
    have hle : (0 : ℝ) - 3 * Real.exp t ≤ 1 := by linarith [Real.exp_pos t]
    rw [shiftInjectivityField_def, PiLp.zero_apply, neg_zero, zero_add,
      narrowingChannelEta_of_le_one hle, mul_zero, zero_smul]

/-- `shiftInjectivityField` satisfies condition `(G3*)`: along every bounded piecewise continuous
curve `ω`, `fderiv` equals `-id` for `t ≥ log (max 1 B)`. -/
theorem satisfiesG3Star_shiftInjectivityField : SatisfiesG3Star shiftInjectivityField := by
  rw [satisfiesG3Star_iff]
  intro ω hω
  let A : ℝ → Op 1 := fun t ↦ fderiv ℝ (shiftInjectivityField t) (ω t)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    satisfiesG1_shiftInjectivityField.locallyIntegrableOn_fderiv_comp
      hω.isPiecewiseContinuousOnIci
  obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B' : ℝ := max 1 B
  have hB'1 : 1 ≤ B' := le_max_left 1 B
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'1
  let T : ℝ := Real.log B'
  have hT0 : 0 ≤ T := Real.log_nonneg hB'1
  refine nonuniformSpectrum_subset_Iio_zero_of_eq_neg_id_tail hA_loc hT0
    (by norm_num : (0 : ℝ) ≤ 7)
    (fun τ _ ↦ norm_fderiv_shiftInjectivityField_le τ (ω τ))
    fun τ hτ ↦ ?_
  have hτ0 : 0 ≤ τ := hT0.trans hτ
  have hexp_le : B' ≤ Real.exp τ := by
    rw [← Real.exp_log hB'_pos]; exact Real.exp_le_exp.mpr hτ
  have hω_le : ω τ 0 ≤ B' := by
    calc ω τ 0 ≤ |ω τ 0| := le_abs_self _
      _ = ‖ω τ‖ := (norm_euc1_eq_abs _).symm
      _ ≤ B := hB τ hτ0
      _ ≤ B' := le_max_right 1 B
  have hs_le : ω τ 0 - 3 * Real.exp τ ≤ 1 := by
    linarith [Real.exp_pos τ]
  change fderiv ℝ (shiftInjectivityField τ) (ω τ) = _
  rw [fderiv_shiftInjectivityField, shiftEtaDeriv_of_le_one hs_le, mul_zero, add_zero]

/-- Every shifted-difference system `shiftDiffField shiftInjectivityField c` is globally
`7`-Lipschitz in space and jointly continuous, so `IsShiftForwardComplete shiftInjectivityField`
holds. -/
theorem isShiftForwardComplete_shiftInjectivityField :
    IsShiftForwardComplete shiftInjectivityField := by
  rw [isShiftForwardComplete_iff]
  intro c t₀ _ z₀
  have hcont : Continuous (uncurry (shiftDiffField shiftInjectivityField c)) := by
    have heq : uncurry (shiftDiffField shiftInjectivityField c) = fun p : ℝ × Euc 1 ↦
        uncurry shiftInjectivityField (p.1, p.2 + c) - uncurry shiftInjectivityField (p.1, c) :=
      funext fun p ↦ shiftDiffField_apply shiftInjectivityField c p.1 p.2
    rw [heq]
    exact (continuous_uncurry_shiftInjectivityField.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      (continuous_uncurry_shiftInjectivityField.comp (continuous_fst.prodMk continuous_const))
  have hlip : ∀ τ : ℝ, ∀ x y : Euc 1,
      ‖shiftDiffField shiftInjectivityField c τ x -
        shiftDiffField shiftInjectivityField c τ y‖ ≤ 7 * ‖x - y‖ := fun τ x y ↦ by
    rw [shiftDiffField_apply, shiftDiffField_apply, sub_sub_sub_cancel_right]
    simpa only [add_sub_add_right_eq_sub] using
      lipschitz_shiftInjectivityField τ (x + c) (y + c)
  exact ⟨ODE.nonautFlowGlobal (shiftDiffField shiftInjectivityField c) t₀ z₀,
    isForwardSol_iff.mpr ⟨ODE.nonautFlowGlobal_init _ t₀ z₀, fun t _ ↦
      (ODE.hasDerivAt_nonautFlowGlobal hcont hlip t₀ z₀ t).hasDerivWithinAt⟩⟩

private lemma shiftDiff_apply_zero (c : Euc 1) (t : ℝ) (y : Euc 1) :
    shiftDiffField shiftInjectivityField c t y 0 =
      -y 0 + 4 * (narrowingChannelEta (y 0 + c 0 - 3 * Real.exp t) -
        narrowingChannelEta (c 0 - 3 * Real.exp t)) := by
  rw [shiftDiffField_apply, PiLp.sub_apply, shiftInjectivityField_apply_zero,
    shiftInjectivityField_apply_zero, PiLp.add_apply]
  ring

/-- Every spatial shift `shiftDiffField shiftInjectivityField c` is globally nonuniformly
asymptotically stable (`IsGNUAS`, in fact uniformly stable near `0`). -/
theorem isGNUAS_shiftDiffField_shiftInjectivityField (c : Euc 1) :
    IsGNUAS (shiftDiffField shiftInjectivityField c) := by
  let f := shiftInjectivityField
  let g := shiftDiffField f c
  let p : ℝ → ℝ → ℝ := fun s z ↦
    4 * (narrowingChannelEta (z + c 0 - 3 * Real.exp s) -
      narrowingChannelEta (c 0 - 3 * Real.exp s))
  let c₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hp_lin : ∀ s z : ℝ, |p s z| ≤ 6 * |z| := fun s z ↦ by
    dsimp only [p]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hdiff := abs_narrowingChannelEta_sub_le (z + c 0 - 3 * Real.exp s) (c 0 - 3 * Real.exp s)
    rw [show z + c 0 - 3 * Real.exp s - (c 0 - 3 * Real.exp s) = z by ring] at hdiff
    linarith
  have hp_bdd : ∀ s z : ℝ, |p s z| ≤ 4 := fun s z ↦ by
    dsimp only [p]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_narrowingChannelEta_sub_le_one (z + c 0 - 3 * Real.exp s) (c 0 - 3 * Real.exp s)]
  have hp_tail : ∀ s z M : ℝ, 0 ≤ M → |z| ≤ M → M + |c 0| + 1 ≤ Real.exp s →
      p s z = 0 := fun s z M hM hz hexp ↦ by
    have hz1 : z + c 0 - 3 * Real.exp s ≤ 1 := by
      linarith [(abs_le.mp hz).2, le_abs_self (c 0), Real.exp_pos s]
    have hc1 : c 0 - 3 * Real.exp s ≤ 1 := by
      linarith [hM, le_abs_self (c 0), Real.exp_pos s]
    dsimp only [p]
    rw [narrowingChannelEta_of_le_one hz1, narrowingChannelEta_of_le_one hc1, sub_self, mul_zero]
  have hV_setup : ∀ {t₀ : ℝ} {y₀ : Euc 1} {y : ℝ → Euc 1}, IsForwardSol g t₀ y₀ y →
      ContinuousOn (fun s ↦ (y s 0) ^ 2) (Ici t₀) ∧
        ∀ s ∈ Ici t₀, HasDerivWithinAt (fun r ↦ (y r 0) ^ 2)
          (-2 * (y s 0) ^ 2 + 2 * y s 0 * p s (y s 0)) (Ici s) s := by
    intro t₀ y₀ y hy
    refine ⟨((continuous_pow 2).comp c₀.continuous).comp_continuousOn hy.continuousOn,
      fun s hs ↦ ?_⟩
    have hy0 : HasDerivWithinAt (fun r ↦ y r 0) (g s (y s) 0) (Ici s) s :=
      c₀.hasFDerivAt.comp_hasDerivWithinAt s ((hy.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))
    refine (hy0.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [shiftDiff_apply_zero]
    dsimp only [p]
    ring
  have hV'_lin : ∀ s z : ℝ, -2 * z ^ 2 + 2 * z * p s z ≤ 10 * z ^ 2 := fun s z ↦ by
    have habs : 2 * z * p s z ≤ 12 * z ^ 2 := by
      calc 2 * z * p s z ≤ |2 * z * p s z| := le_abs_self _
        _ = 2 * |z| * |p s z| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |z| * (6 * |z|) := by gcongr; exact hp_lin s z
        _ = 12 * z ^ 2 := by rw [← sq_abs z]; ring
    linarith
  have hV'_bdd : ∀ s z : ℝ, -2 * z ^ 2 + 2 * z * p s z ≤ -1 * z ^ 2 + 16 := fun s z ↦ by
    have hsq : 0 ≤ (|z| - 4) ^ 2 := sq_nonneg _
    have habs : 2 * z * p s z ≤ z ^ 2 + 16 := by
      calc 2 * z * p s z ≤ |2 * z * p s z| := le_abs_self _
        _ = 2 * |z| * |p s z| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |z| * 4 := by gcongr; exact hp_bdd s z
        _ ≤ z ^ 2 + 16 := by rw [← sq_abs z]; linarith
    linarith
  rw [isGNUAS_iff]
  refine ⟨fun t₀ ht₀ η hη ↦ ?_, fun t₀ ht₀ y₀ y hy ↦ ?_⟩
  · let T₁ : ℝ := Real.log (|c 0| + 2)
    have hT₁_nn : 0 ≤ T₁ := Real.log_nonneg (by linarith [abs_nonneg (c 0)])
    let m : ℝ := min (1 / 2) (η / 2)
    have hm_pos : 0 < m := lt_min (by norm_num) (half_pos hη)
    have hm_half : m ≤ 1 / 2 := min_le_left _ _
    have hm_eta : m ≤ η / 2 := min_le_right _ _
    let δ : ℝ := m * Real.exp (-5 * T₁)
    have hδ_pos : 0 < δ := mul_pos hm_pos (Real.exp_pos _)
    refine ⟨δ, hδ_pos, fun y₀ hy₀ y hy t ht ↦ ?_⟩
    obtain ⟨hV_cont, hV_deriv⟩ := hV_setup hy
    let V : ℝ → ℝ := fun r ↦ (y r 0) ^ 2
    let V' : ℝ → ℝ := fun r ↦ -2 * (y r 0) ^ 2 + 2 * y r 0 * p r (y r 0)
    let T : ℝ := max t₀ T₁
    have ht₀_T : t₀ ≤ T := le_max_left t₀ T₁
    have hT₁_T : T₁ ≤ T := le_max_right t₀ T₁
    have hT_sub : T - t₀ ≤ T₁ := by
      dsimp only [T]
      rcases le_total t₀ T₁ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, sub_self]; exact hT₁_nn
    have hV_early : ∀ r ∈ Icc t₀ T, V r < m ^ 2 := fun r hr ↦ by
      have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := -10)
        hV_cont hV_deriv (fun s hs ↦ by
          simpa only [neg_neg] using hV'_lin s (y s 0)) hr.1
      rw [neg_neg] at h1
      have hexp_le : Real.exp (10 * (r - t₀)) ≤ Real.exp (10 * T₁) :=
        Real.exp_le_exp.mpr (by linarith [hr.2])
      have hV₀_lt : V t₀ < δ ^ 2 := by
        dsimp only [V]
        rw [hy.initial, ← sq_norm_euc1 y₀]
        exact pow_lt_pow_left₀ hy₀ (norm_nonneg y₀) (by norm_num)
      have hδ_sq : δ ^ 2 * Real.exp (10 * T₁) = m ^ 2 := by
        dsimp only [δ]
        rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
        rw [show -(2 * (5 * T₁)) + 10 * T₁ = 0 by ring, Real.exp_zero, mul_one]
      calc V r ≤ V t₀ * Real.exp (10 * (r - t₀)) := h1
        _ ≤ V t₀ * Real.exp (10 * T₁) := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        _ < δ ^ 2 * Real.exp (10 * T₁) := mul_lt_mul_of_pos_right hV₀_lt (Real.exp_pos _)
        _ = m ^ 2 := hδ_sq
    have hm_lt_eta : m ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hm_pos.le (by norm_num)
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hη.le (by norm_num : 2 ≠ 0), sq_norm_euc1]
    change V t < η ^ 2
    rcases le_or_gt t T with ht_le | ht_gt
    · exact (hV_early t ⟨ht, ht_le⟩).trans hm_lt_eta
    · have hVT : V T ≤ m ^ 2 := (hV_early T ⟨ht₀_T, le_rfl⟩).le
      have hm_sq_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
      have hm_sq_le_one : m ^ 2 ≤ 1 := by nlinarith
      have hbarrier := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier
        (a := T) (B := m ^ 2) (μ := 2) (by norm_num) hm_sq_pos
        (hV_cont.mono (Ici_subset_Ici.mpr ht₀_T))
        (fun s hs ↦ hV_deriv s (ht₀_T.trans hs))
        hVT
        (fun s hs hVs ↦ by
          have hs_sq1 : (y s 0) ^ 2 ≤ 1 := hVs.trans hm_sq_le_one
          have hys1 : |y s 0| ≤ 1 := by
            rw [← sq_abs] at hs_sq1
            nlinarith [abs_nonneg (y s 0)]
          have hexp_s : 1 + |c 0| + 1 ≤ Real.exp s := by
            have hlog : |c 0| + 2 ≤ Real.exp s := by
              rw [← Real.exp_log (by linarith [abs_nonneg (c 0)] : 0 < |c 0| + 2)]
              exact Real.exp_le_exp.mpr (hT₁_T.trans hs)
            linarith
          dsimp only [V', V]
          rw [hp_tail s (y s 0) 1 zero_le_one hys1 hexp_s, mul_zero, add_zero])
        ht_gt.le
      exact hbarrier.1.trans_lt hm_lt_eta
  · obtain ⟨hV_cont, hV_deriv⟩ := hV_setup hy
    let V : ℝ → ℝ := fun r ↦ (y r 0) ^ 2
    let M : ℝ := |y₀ 0| + 4
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hy_bdd : ∀ s ≥ t₀, |y s 0| ≤ M := fun s hs ↦ by
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le
        (a := t₀) (μ := 1) (c := 16) zero_lt_one hV_cont hV_deriv
        (fun r _ ↦ hV'_bdd r (y r 0)) hs
      have hexp1 : Real.exp (-1 * (s - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [div_one] at haff
      have hV₀_nn : 0 ≤ V t₀ := sq_nonneg _
      have hexp2 : 1 - Real.exp (-1 * (s - t₀)) ≤ 1 := by
        linarith [Real.exp_pos (-1 * (s - t₀))]
      have hV_le : V s ≤ V t₀ + 16 := by
        calc V s ≤ V t₀ * Real.exp (-1 * (s - t₀)) + 16 * (1 - Real.exp (-1 * (s - t₀))) :=
              haff
          _ ≤ V t₀ * 1 + 16 * 1 := by gcongr
          _ = V t₀ + 16 := by ring
      have hsq : (y s 0) ^ 2 ≤ M ^ 2 := by
        have hV₀ : V t₀ = (y₀ 0) ^ 2 := by simp [V, hy.initial]
        rw [hV₀] at hV_le
        dsimp only [M]
        rw [← sq_abs (y₀ 0)] at hV_le
        nlinarith [abs_nonneg (y₀ 0)]
      rw [← sq_abs] at hsq
      exact (sq_le_sq₀ (abs_nonneg _) hM_pos.le).mp hsq
    let T : ℝ := max t₀ (Real.log (M + |c 0| + 1))
    have ht₀_T : t₀ ≤ T := le_max_left _ _
    have hT_exp : M + |c 0| + 1 ≤ Real.exp T := by
      have hpos : 0 < M + |c 0| + 1 := by positivity
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    have hV_tail : ∀ t ≥ T, V t ≤ V T * Real.exp (-2 * (t - T)) := fun t ht ↦
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (hV_cont.mono (Ici_subset_Ici.mpr ht₀_T))
        (fun s hs ↦ hV_deriv s (ht₀_T.trans hs))
        (fun s hs ↦ by
          have hexp_s : M + |c 0| + 1 ≤ Real.exp s := hT_exp.trans (Real.exp_le_exp.mpr hs)
          rw [hp_tail s (y s 0) M hM_pos.le (hy_bdd s (ht₀_T.trans hs)) hexp_s, mul_zero,
            add_zero])
        ht
    have htend_rhs : Tendsto (fun t : ℝ ↦ V T * Real.exp (-2 * (t - T))) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -2 * (t - T)) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)
            (tendsto_id.atTop_add (tendsto_const_nhds (x := -T))))).congr fun t ↦ by
          simp only [Function.comp_apply, id_eq]
          ring
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (V T)
    have htend_V : Tendsto V atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hV_tail t ht
    have htend_norm : Tendsto (fun t ↦ ‖y t - 0‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_V
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun t ↦ ?_
      dsimp only [Function.comp_def, V]
      rw [← sq_norm_euc1 (y t), Real.sqrt_sq (norm_nonneg _), sub_zero]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm

/-- Every spatial shift `shiftDiffField shiftInjectivityField c` satisfies `SatisfiesBNNMYC`. -/
theorem satisfiesBNNMYC_shiftDiffField_shiftInjectivityField (c : Euc 1) :
    SatisfiesBNNMYC (shiftDiffField shiftInjectivityField c) :=
  satisfiesBNNMYC_iff.mpr fun _ _ _ ↦ isGNUAS_shiftDiffField_shiftInjectivityField c

/-- `shiftInjectivityField` is not partially injective: at every `t : ℝ`, the distinct points
`(3 e^t) e₀` and `(3 e^t + 4) e₀` both map to `(-3 e^t) e₀`. -/
theorem not_isPartiallyInjective_shiftInjectivityField :
    ¬ IsPartiallyInjective shiftInjectivityField := by
  rw [isPartiallyInjective_iff]
  intro h
  obtain ⟨t, _, hinj⟩ := h 0 le_rfl
  let x : Euc 1 := (3 * Real.exp t) • e0_1
  let y : Euc 1 := (3 * Real.exp t + 4) • e0_1
  have hx0 : x 0 = 3 * Real.exp t := by simp [x, e0_1]
  have hy0 : y 0 = 3 * Real.exp t + 4 := by simp [y, e0_1]
  have hfx : shiftInjectivityField t x = (-3 * Real.exp t) • e0_1 := by
    ext i; rw [Subsingleton.elim i 0]
    rw [shiftInjectivityField_apply_zero, hx0, sub_self,
      narrowingChannelEta_of_le_one zero_le_one]
    simp [e0_1]
  have hfy : shiftInjectivityField t y = (-3 * Real.exp t) • e0_1 := by
    ext i; rw [Subsingleton.elim i 0]
    rw [shiftInjectivityField_apply_zero, hy0, show 3 * Real.exp t + 4 - 3 * Real.exp t = 4 by ring,
      narrowingChannelEta_of_two_le (by norm_num)]
    simp [e0_1]
  have h0 : x 0 = y 0 := congrArg (fun v : Euc 1 ↦ v 0) (hinj x y (hfx.trans hfy.symm))
  rw [hx0, hy0] at h0
  linarith

/-- `shiftInjectivityField` is pseudo partially injective (via
`isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts`). -/
theorem isPseudoPartiallyInjective_shiftInjectivityField :
    IsPseudoPartiallyInjective shiftInjectivityField :=
  isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts
    satisfiesG1_shiftInjectivityField
    satisfiesG3Star_shiftInjectivityField
    isShiftForwardComplete_shiftInjectivityField
    satisfiesBNNMYC_shiftDiffField_shiftInjectivityField

/-- Counterexample refuting the per-field shift implication to partial injectivity: there exists a
smooth 1D vector field satisfying `(G1)`, `(G2)`, `(G3*)`, `IsShiftForwardComplete`, and
`∀ c, SatisfiesBNNMYC (shiftDiffField f c)`, yet failing `IsPartiallyInjective`. -/
theorem not_isPartiallyInjective_of_satisfiesBNNMYC_shifts_counterexample :
    ∃ f : ℝ → Euc 1 → Euc 1,
      SatisfiesG1 f ∧
      SatisfiesG2 f ∧
      SatisfiesG3Star f ∧
      IsShiftForwardComplete f ∧
      (∀ c : Euc 1, SatisfiesBNNMYC (shiftDiffField f c)) ∧
      ¬ IsPartiallyInjective f :=
  ⟨shiftInjectivityField,
    satisfiesG1_shiftInjectivityField,
    satisfiesG2_shiftInjectivityField,
    satisfiesG3Star_shiftInjectivityField,
    isShiftForwardComplete_shiftInjectivityField,
    satisfiesBNNMYC_shiftDiffField_shiftInjectivityField,
    not_isPartiallyInjective_shiftInjectivityField⟩

end ShiftInjectivityCounterexample

end Papers.arxiv_2108_06416

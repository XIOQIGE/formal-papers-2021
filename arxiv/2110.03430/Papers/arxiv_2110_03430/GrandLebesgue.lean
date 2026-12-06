module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Moment and exponential tail estimations for norms of random variables and random operators
   in mixed (anisotropic) Lebesgue-Riesz spaces", arXiv:2110.03430,
   https://arxiv.org/abs/2110.03430. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.Moments.SubPhiSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Regional Grand Lebesgue Spaces, Young–Fenchel Tail Bounds, and Weibull Moment Equivalences

Formalizes the regional Grand Lebesgue space infrastructure $G\psi_{a, b}$ on an exponent interval
$(a, b)$ with $1 \le a < b \le \infty$, the regional Young–Fenchel transform of
$r \mapsto r \ln \psi(r)$ and its Markov–Chernoff exponential tail estimates, and the equivalence
between polynomial $L^r$ moment growth $O(r^{1/m})$ and stretched-exponential (Weibull) tail decay
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_03430.grandExponentSet`, `Papers.arxiv_2110_03430.eGrandLebesgueNorm`,
  `Papers.arxiv_2110_03430.grandLebesgueNorm`, `Papers.arxiv_2110_03430.MemGrandLebesgue`,
  `Papers.arxiv_2110_03430.grandLebesgueSubmodule`.
* `Papers.arxiv_2110_03430.eGrandLebesgueNormReal`,
  `Papers.arxiv_2110_03430.grandLebesgueNormReal`,
  `Papers.arxiv_2110_03430.MemGrandLebesgueReal`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNorm_le_one_iff`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNorm_le_iff`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNorm_add_le`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNorm_toReal_eq`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_two_top_eq_grandLebesgueENorm`.
* `Papers.arxiv_2110_03430.eRegionalYoungFenchel`,
  `Papers.arxiv_2110_03430.regionalYoungFenchel`,
  `Papers.arxiv_2110_03430.regionalYoungFenchelReal`,
  `Papers.arxiv_2110_03430.measure_ge_le_exp_neg_eRegionalYoungFenchel`,
  `Papers.arxiv_2110_03430.measure_abs_gt_le_exp_neg_regionalYoungFenchel`,
  `Papers.arxiv_2110_03430.measure_abs_gt_le_ofReal_exp_neg_regionalYoungFenchelReal`.
* `Papers.arxiv_2110_03430.hasSubWeibullTail_of_eLpNorm_rpow_le`,
  `Papers.arxiv_2110_03430.exists_threshold_weibull_tail_of_eLpNorm_rpow_le`,
  `Papers.arxiv_2110_03430.exists_eLpNorm_rpow_le_of_weibull_tail`,
  `Papers.arxiv_2110_03430.memGrandLebesgueReal_rpow_iff_weibull_tail`,
  `Papers.arxiv_2110_03430.memGrandLebesgueReal_id_weibullMeasure`.
* `Papers.arxiv_2110_03430.not_measure_abs_gt_le_exp_neg_unlogged_regionalYoungFenchel`,
  `Papers.arxiv_2110_03430.not_prefactor_free_weibull_tail_of_eLpNorm_rpow_le`,
  `Papers.arxiv_2110_03430.not_prefactor_free_weibull_tail_add_const_weibullMeasure`.

## Source correspondence

* `main.tex`, Section 2 (lines 280–335) and Section 3 (line 482):
  * Eqs. (8) and (9) (lines 286, 302):
    `eGrandLebesgueNorm`, `grandLebesgueNorm`, `MemGrandLebesgue`, `grandLebesgueSubmodule`,
    `eGrandLebesgueNorm_le_one_iff`, `eGrandLebesgueNorm_le_iff`.
  * Regional Young–Fenchel transform and exponential tail bound (lines 307–325):
    `eRegionalYoungFenchel`, `regionalYoungFenchel`, `regionalYoungFenchelReal`,
    `measure_ge_le_exp_neg_eRegionalYoungFenchel`,
    `measure_abs_gt_le_exp_neg_regionalYoungFenchel`,
    `measure_abs_gt_le_ofReal_exp_neg_regionalYoungFenchelReal`.
  * Example 2.1 (lines 329–335, polynomial moment growth vs. Weibull tail decay):
    `hasSubWeibullTail_of_eLpNorm_rpow_le`, `exists_threshold_weibull_tail_of_eLpNorm_rpow_le`,
    `weibull_tail_of_small_eLpNorm_rpow_le`, `exists_eLpNorm_rpow_le_of_weibull_tail`,
    `memGrandLebesgueReal_rpow_iff_weibull_tail`.

## Formalization Notes

* In `arXiv:2110.03430v1`, Section 2, lines 310 and 321 define
  $g_p(u) := \sup_{r \in (a, b)} (u r - r \ln \psi[p](r))$ and state
  $\mathbf{P}(|\zeta| > u) \le \exp(-g_p(u))$ for $u \ge 1$, omitting $\ln$ on $u$ (the Markov
  estimate $\|\zeta\|_r \le \psi[p](r)$ yields $\exp(-g_p(\ln u))$). Refuted on every probability
  space by `not_measure_abs_gt_le_exp_neg_unlogged_regionalYoungFenchel` ($\zeta \equiv 2$,
  $\psi \equiv 2$, $u = 3 / 2$).
* In `arXiv:2110.03430v1`, Example 2.1 (lines 329–335), $\mathbf{P}(|\zeta| > u) \le \exp(-C_2 u^m)$
  for all $u \ge 1$ without a prefactor or threshold $u \ge u_0$ fails when $\mathbf{P}(|\zeta| > 1)
  = 1$ (`not_prefactor_free_weibull_tail_of_eLpNorm_rpow_le` and
  `not_prefactor_free_weibull_tail_add_const_weibullMeasure`). Repaired in
  `hasSubWeibullTail_of_eLpNorm_rpow_le` and `exists_threshold_weibull_tail_of_eLpNorm_rpow_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_03430

/-! ### 1. Regional exponent intervals and extended Grand Lebesgue seminorm -/

section RegionalGrandLebesgue

/-- The open exponent interval `{r : ℝ | a < r ∧ (r : EReal) < b}` for $G\psi_{a, b}$. -/
def grandExponentSet (a : ℝ) (b : EReal) : Set ℝ := {r : ℝ | a < r ∧ (r : EReal) < b}
lemma grandExponentSet_def (a : ℝ) (b : EReal) :
    grandExponentSet a b = {r : ℝ | a < r ∧ (r : EReal) < b} := rfl
@[simp, grind =] lemma mem_grandExponentSet_iff {a : ℝ} {b : EReal} {r : ℝ} :
    r ∈ grandExponentSet a b ↔ a < r ∧ (r : EReal) < b := Iff.rfl
@[simp] lemma grandExponentSet_top (a : ℝ) : grandExponentSet a ⊤ = Set.Ioi a := by
  ext r; simp [grandExponentSet]
@[simp] lemma grandExponentSet_coe (a b₀ : ℝ) : grandExponentSet a (b₀ : EReal) = Set.Ioo a b₀ := by
  ext r; simp [grandExponentSet]
@[simp] lemma grandExponentSet_bot (a : ℝ) : grandExponentSet a ⊥ = ∅ := by
  ext r; simp [grandExponentSet]
lemma grandExponentSet_eq_empty_of_le {a : ℝ} {b : EReal} (hab : b ≤ (a : EReal)) :
    grandExponentSet a b = ∅ := by
  ext r; simp only [mem_grandExponentSet_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun har ↦ not_lt_of_ge (hab.trans (EReal.coe_le_coe_iff.mpr har.le))
@[simp] lemma grandExponentSet_nonempty_iff {a : ℝ} {b : EReal} :
    (grandExponentSet a b).Nonempty ↔ (a : EReal) < b := by
  refine ⟨fun ⟨r, har, hrb⟩ ↦ (EReal.coe_lt_coe_iff.mpr har).trans hrb, fun hab ↦ ?_⟩
  induction b with
  | bot => exact (not_lt_bot hab).elim
  | coe b₀ =>
      have hab₀ : a < b₀ := EReal.coe_lt_coe_iff.mp hab
      exact ⟨(a + b₀) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨a + 1, by linarith, EReal.coe_lt_top _⟩

variable {Ω : Type*} [MeasurableSpace Ω]

section ContinuousENormAPI
variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

/-- Extended regional Grand Lebesgue seminorm $\sup_{r \in (a, b)} \|\xi\|_{L^r(P)} / \psi(r)$. -/
def eGrandLebesgueNorm (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : a < r ∧ (r : EReal) < b), eLpNorm ξ (ENNReal.ofReal r) P / ψ r
lemma eGrandLebesgueNorm_def (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a b ξ P =
      ⨆ (r : ℝ) (_ : a < r ∧ (r : EReal) < b), eLpNorm ξ (ENNReal.ofReal r) P / ψ r := rfl
@[simp] lemma eGrandLebesgueNorm_top (ψ : ℝ → ℝ≥0∞) (a : ℝ) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a ⊤ ξ P =
      ⨆ (r : ℝ) (_ : a < r), eLpNorm ξ (ENNReal.ofReal r) P / ψ r := by
  simp [eGrandLebesgueNorm_def]
@[simp] lemma eGrandLebesgueNorm_coe (ψ : ℝ → ℝ≥0∞) (a b₀ : ℝ) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a (b₀ : EReal) ξ P =
      ⨆ (r : ℝ) (_ : r ∈ Set.Ioo a b₀), eLpNorm ξ (ENNReal.ofReal r) P / ψ r := by
  simp [eGrandLebesgueNorm_def, Set.mem_Ioo]
@[simp] lemma eGrandLebesgueNorm_measure_zero (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) :
    eGrandLebesgueNorm ψ a b ξ (0 : Measure Ω) = 0 := by simp [eGrandLebesgueNorm_def]
lemma eGrandLebesgueNorm_of_le (ψ : ℝ → ℝ≥0∞) {a : ℝ} {b : EReal} (hab : b ≤ (a : EReal))
    (ξ : Ω → ε) (P : Measure Ω) : eGrandLebesgueNorm ψ a b ξ P = 0 := by
  rw [eGrandLebesgueNorm_def, ← nonpos_iff_eq_zero]
  exact iSup₂_le fun r ⟨har, hrb⟩ ↦
    (not_lt_of_ge (hab.trans (EReal.coe_le_coe_iff.mpr har.le)) hrb).elim

/-- Almost-everywhere congruence of `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_congr_ae (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) {ξ η : Ω → ε}
    {P : Measure Ω} (h : ξ =ᵐ[P] η) :
    eGrandLebesgueNorm ψ a b ξ P = eGrandLebesgueNorm ψ a b η P := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦ by rw [eLpNorm_congr_ae h]
/-- Almost-everywhere pointwise monotonicity of `eGrandLebesgueNorm` in `eNorm`. -/
theorem eGrandLebesgueNorm_mono_enorm_ae {ε' : Type*} [TopologicalSpace ε'] [ContinuousENorm ε']
    (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) {ξ : Ω → ε} {η : Ω → ε'} {P : Measure Ω}
    (hξ : AEStronglyMeasurable ξ P) (h : ∀ᵐ ω ∂P, ‖ξ ω‖ₑ ≤ ‖η ω‖ₑ) :
    eGrandLebesgueNorm ψ a b ξ P ≤ eGrandLebesgueNorm ψ a b η P := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def]
  exact iSup₂_mono fun r _ ↦ ENNReal.div_le_div_right (eLpNorm_mono_eNorm_ae hξ h) (ψ r)
/-- Antitonicity of `eGrandLebesgueNorm` with respect to the majorant `ψ` on `(a, b)`. -/
theorem eGrandLebesgueNorm_anti_majorant {ψ₁ ψ₂ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → ψ₁ r ≤ ψ₂ r) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ₂ a b ξ P ≤ eGrandLebesgueNorm ψ₁ a b ξ P := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def]
  exact iSup₂_mono fun r ⟨har, hrb⟩ ↦ ENNReal.div_le_div_left (hψ r har hrb) _
/-- Congruence of `eGrandLebesgueNorm` when two majorants agree on `(a, b)`. -/
theorem eGrandLebesgueNorm_congr_majorant {ψ₁ ψ₂ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → ψ₁ r = ψ₂ r) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ₁ a b ξ P = eGrandLebesgueNorm ψ₂ a b ξ P :=
  le_antisymm (eGrandLebesgueNorm_anti_majorant (fun r ha hb ↦ (hψ r ha hb).ge) ξ P)
    (eGrandLebesgueNorm_anti_majorant (fun r ha hb ↦ (hψ r ha hb).le) ξ P)
/-- Monotonicity of `eGrandLebesgueNorm` under enlarging the interval `(a₁, b₁) ⊆ (a₂, b₂)`. -/
theorem eGrandLebesgueNorm_mono_interval (ψ : ℝ → ℝ≥0∞) {a₁ a₂ : ℝ} {b₁ b₂ : EReal}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a₁ b₁ ξ P ≤ eGrandLebesgueNorm ψ a₂ b₂ ξ P := by
  rw [eGrandLebesgueNorm_def]
  exact iSup₂_le fun r ⟨har, hrb⟩ ↦ le_iSup₂_of_le r ⟨ha.trans_lt har, hrb.trans_le hb⟩ le_rfl

/-- Unit-ball characterization: `eGrandLebesgueNorm ψ a b ξ P ≤ 1` iff `eLpNorm ≤ ψ r` on `(a, b)`.
-/
theorem eGrandLebesgueNorm_le_one_iff (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε)
    (P : Measure Ω) : eGrandLebesgueNorm ψ a b ξ P ≤ 1 ↔
      ∀ r : ℝ, a < r → (r : EReal) < b → eLpNorm ξ (ENNReal.ofReal r) P ≤ ψ r := by
  rw [eGrandLebesgueNorm_def]; simp only [iSup_le_iff, and_imp]
  exact forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
    rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero), one_mul]
/-- Characterization of `eGrandLebesgueNorm ψ a b ξ P ≤ C` for positive finite `C`. -/
theorem eGrandLebesgueNorm_le_iff_of_pos_of_ne_top (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal)
    (ξ : Ω → ε) (P : Measure Ω) {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCtop : C ≠ ∞) :
    eGrandLebesgueNorm ψ a b ξ P ≤ C ↔
      ∀ r : ℝ, a < r → (r : EReal) < b → eLpNorm ξ (ENNReal.ofReal r) P ≤ C * ψ r := by
  rw [eGrandLebesgueNorm_def]; simp only [iSup_le_iff, and_imp]
  exact forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ENNReal.div_le_iff_le_mul (Or.inr hCtop) (Or.inr hC0)
/-- General characterization of `eGrandLebesgueNorm ψ a b ξ P ≤ C` when `0 < ψ r < ∞` on `(a, b)`.
-/
theorem eGrandLebesgueNorm_le_iff {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} (ξ : Ω → ε)
    (P : Measure Ω) (C : ℝ≥0∞) (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → ψ r ≠ 0 ∧ ψ r ≠ ∞) :
    eGrandLebesgueNorm ψ a b ξ P ≤ C ↔
      ∀ r : ℝ, a < r → (r : EReal) < b → eLpNorm ξ (ENNReal.ofReal r) P ≤ C * ψ r := by
  rw [eGrandLebesgueNorm_def]; simp only [iSup_le_iff, and_imp]
  exact forall_congr' fun r ↦ imp_congr_right fun har ↦ imp_congr_right fun hrb ↦
    ENNReal.div_le_iff_le_mul (Or.inl (hψ r har hrb).1) (Or.inl (hψ r har hrb).2)
/-- Pointwise $L^r$ moment bound controlled by `eGrandLebesgueNorm`. -/
theorem eLpNorm_le_mul_eGrandLebesgueNorm {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} {ξ : Ω → ε}
    {P : Measure Ω} {r : ℝ} (har : a < r) (hrb : (r : EReal) < b) (hψ0 : ψ r ≠ 0)
    (hψtop : ψ r ≠ ∞) : eLpNorm ξ (ENNReal.ofReal r) P ≤ eGrandLebesgueNorm ψ a b ξ P * ψ r := by
  have hle : eLpNorm ξ (ENNReal.ofReal r) P / ψ r ≤ eGrandLebesgueNorm ψ a b ξ P :=
    le_iSup₂ (f := fun q (_ : a < q ∧ (q : EReal) < b) ↦
      eLpNorm ξ (ENNReal.ofReal q) P / ψ q) r ⟨har, hrb⟩
  rwa [ENNReal.div_le_iff_le_mul (Or.inl hψ0) (Or.inl hψtop)] at hle
private lemma eLpNorm_lt_top_of_eGrandLebesgueNorm_lt_top {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    {ξ : Ω → ε} {P : Measure Ω} (hfin : eGrandLebesgueNorm ψ a b ξ P < ∞) {r : ℝ} (har : a < r)
    (hrb : (r : EReal) < b) (hψtop : ψ r ≠ ∞) : eLpNorm ξ (ENNReal.ofReal r) P < ∞ := by
  have hle : eLpNorm ξ (ENNReal.ofReal r) P / ψ r ≤ eGrandLebesgueNorm ψ a b ξ P :=
    le_iSup₂ (f := fun q (_ : a < q ∧ (q : EReal) < b) ↦
      eLpNorm ξ (ENNReal.ofReal q) P / ψ q) r ⟨har, hrb⟩
  by_cases hψ0 : ψ r = 0
  · by_cases h0 : eLpNorm ξ (ENNReal.ofReal r) P = 0
    · simp [h0]
    · have hdiv := hle.trans_lt hfin; rw [hψ0, ENNReal.div_zero h0] at hdiv
      exact (lt_irrefl ∞ hdiv).elim
  · exact ((ENNReal.div_le_iff_le_mul (Or.inl hψ0) (Or.inl hψtop)).mp hle).trans_lt
      (ENNReal.mul_lt_top hfin (lt_top_iff_ne_top.mpr hψtop))
/-- Real-valued regional Grand Lebesgue seminorm `(eGrandLebesgueNorm ψ a b ξ P).toReal`. -/
def grandLebesgueNorm (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) : ℝ :=
  (eGrandLebesgueNorm ψ a b ξ P).toReal
lemma grandLebesgueNorm_def (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    grandLebesgueNorm ψ a b ξ P = (eGrandLebesgueNorm ψ a b ξ P).toReal := rfl
lemma grandLebesgueNorm_nonneg (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    0 ≤ grandLebesgueNorm ψ a b ξ P := ENNReal.toReal_nonneg
/-- Membership in the regional Grand Lebesgue space $G\psi_{a, b}(P)$. -/
def MemGrandLebesgue (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) : Prop :=
  AEStronglyMeasurable ξ P ∧ eGrandLebesgueNorm ψ a b ξ P < ∞
lemma memGrandLebesgue_def (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    MemGrandLebesgue ψ a b ξ P =
      (AEStronglyMeasurable ξ P ∧ eGrandLebesgueNorm ψ a b ξ P < ∞) := rfl
@[simp, grind =] lemma memGrandLebesgue_iff (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → ε)
    (P : Measure Ω) : MemGrandLebesgue ψ a b ξ P ↔
      AEStronglyMeasurable ξ P ∧ eGrandLebesgueNorm ψ a b ξ P < ∞ := Iff.rfl
/-- Finiteness of `eGrandLebesgueNorm` at some `0 < r ∈ (a, b)` with `ψ r < ∞` forces
`AEStronglyMeasurable`. -/
theorem memGrandLebesgue_iff_eGrandLebesgueNorm_lt_top {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    (ξ : Ω → ε) (P : Measure Ω) (hr : ∃ r : ℝ, 0 < r ∧ a < r ∧ (r : EReal) < b ∧ ψ r ≠ ∞) :
    MemGrandLebesgue ψ a b ξ P ↔ eGrandLebesgueNorm ψ a b ξ P < ∞ := by
  refine ⟨And.right, fun hfin ↦ ⟨?_, hfin⟩⟩; obtain ⟨r, _, har, hrb, hψtop⟩ := hr
  exact aestronglyMeasurable_of_eLpNorm_ne_top
    (eLpNorm_lt_top_of_eGrandLebesgueNorm_lt_top hfin har hrb hψtop).ne
/-- Extended regional Grand Lebesgue seminorm with real-valued majorant `ψ : ℝ → ℝ`. -/
def eGrandLebesgueNormReal (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) : ℝ≥0∞ :=
  eGrandLebesgueNorm (fun r ↦ ENNReal.ofReal (ψ r)) a b ξ P
lemma eGrandLebesgueNormReal_def (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNormReal ψ a b ξ P =
      eGrandLebesgueNorm (fun r ↦ ENNReal.ofReal (ψ r)) a b ξ P := rfl
/-- Real-valued regional Grand Lebesgue seminorm with real-valued majorant `ψ : ℝ → ℝ`. -/
def grandLebesgueNormReal (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) : ℝ :=
  (eGrandLebesgueNormReal ψ a b ξ P).toReal
lemma grandLebesgueNormReal_def (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    grandLebesgueNormReal ψ a b ξ P = (eGrandLebesgueNormReal ψ a b ξ P).toReal := rfl
/-- Membership in the regional Grand Lebesgue space with real-valued majorant `ψ : ℝ → ℝ`. -/
def MemGrandLebesgueReal (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) : Prop :=
  MemGrandLebesgue (fun r ↦ ENNReal.ofReal (ψ r)) a b ξ P
lemma memGrandLebesgueReal_def (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε) (P : Measure Ω) :
    MemGrandLebesgueReal ψ a b ξ P =
      MemGrandLebesgue (fun r ↦ ENNReal.ofReal (ψ r)) a b ξ P := rfl
@[simp, grind =] lemma memGrandLebesgueReal_iff (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε)
    (P : Measure Ω) : MemGrandLebesgueReal ψ a b ξ P ↔
      AEStronglyMeasurable ξ P ∧ eGrandLebesgueNormReal ψ a b ξ P < ∞ := Iff.rfl
theorem eGrandLebesgueNormReal_le_one_iff (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (ξ : Ω → ε)
    (P : Measure Ω) : eGrandLebesgueNormReal ψ a b ξ P ≤ 1 ↔ ∀ r : ℝ, a < r → (r : EReal) < b →
      eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (ψ r) :=
  eGrandLebesgueNorm_le_one_iff (fun r ↦ ENNReal.ofReal (ψ r)) a b ξ P
theorem eGrandLebesgueNormReal_le_iff {ψ : ℝ → ℝ} {a : ℝ} {b : EReal} (ξ : Ω → ε)
    (P : Measure Ω) (C : ℝ≥0∞) (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < ψ r) :
    eGrandLebesgueNormReal ψ a b ξ P ≤ C ↔ ∀ r : ℝ, a < r → (r : EReal) < b →
      eLpNorm ξ (ENNReal.ofReal r) P ≤ C * ENNReal.ofReal (ψ r) :=
  eGrandLebesgueNorm_le_iff ξ P C fun r har hrb ↦
    ⟨(ENNReal.ofReal_pos.mpr (hψ r har hrb)).ne', ENNReal.ofReal_ne_top⟩
/-- When `ψ` is finite on `(a, b)`, `eGrandLebesgueNorm ψ` equals `eGrandLebesgueNormReal` of
`toReal ∘ ψ`. -/
theorem eGrandLebesgueNorm_eq_eGrandLebesgueNormReal_toReal {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → ψ r ≠ ∞) (ξ : Ω → ε) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a b ξ P = eGrandLebesgueNormReal (fun r ↦ (ψ r).toReal) a b ξ P :=
  eGrandLebesgueNorm_congr_majorant
    (fun r har hrb ↦ (ENNReal.ofReal_toReal (hψ r har hrb)).symm) ξ P
end ContinuousENormAPI

@[simp] lemma eGrandLebesgueNorm_zero {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]
    (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a b (0 : Ω → ε) P = 0 := by simp [eGrandLebesgueNorm_def]
@[simp] lemma grandLebesgueNorm_zero {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]
    (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (P : Measure Ω) :
    grandLebesgueNorm ψ a b (0 : Ω → ε) P = 0 := by simp [grandLebesgueNorm_def]
/-- Triangle inequality for `eGrandLebesgueNorm` whenever `1 ≤ a`. -/
theorem eGrandLebesgueNorm_add_le {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    [ContinuousAdd ε] (ψ : ℝ → ℝ≥0∞) {a : ℝ} (ha : 1 ≤ a) (b : EReal) (ξ η : Ω → ε)
    (P : Measure Ω) :
    eGrandLebesgueNorm ψ a b (ξ + η) P ≤
      eGrandLebesgueNorm ψ a b ξ P + eGrandLebesgueNorm ψ a b η P := by
  rw [eGrandLebesgueNorm_def]; refine iSup₂_le fun r hr ↦ ?_
  have hr1 : 1 ≤ ENNReal.ofReal r :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (ha.trans hr.1.le)
  refine ((ENNReal.div_le_div_right (eLpNorm_add_le hr1) _).trans_eq ENNReal.add_div).trans ?_
  exact add_le_add
    (le_iSup₂ (f := fun q (_ : a < q ∧ (q : EReal) < b) ↦
      eLpNorm ξ (ENNReal.ofReal q) P / ψ q) r hr)
    (le_iSup₂ (f := fun q (_ : a < q ∧ (q : EReal) < b) ↦
      eLpNorm η (ENNReal.ofReal q) P / ψ q) r hr)
/-- Positive homogeneity of `eGrandLebesgueNorm` for `ℝ≥0∞`-valued random variables when `0 ≤ a`. -/
theorem eGrandLebesgueNorm_const_mul_ennreal (ψ : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) (b : EReal)
    (c : ℝ≥0∞) (ξ : Ω → ℝ≥0∞) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a b (fun ω ↦ c * ξ ω) P = c * eGrandLebesgueNorm ψ a b ξ P := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun ⟨har, _⟩ ↦ ?_
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr (ha.trans_lt har)),
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
/-- If `eGrandLebesgueNorm ψ a b ξ P < ∞` for `ξ : Ω → ℝ≥0∞` and `ψ r < ∞` at some `0 < r ∈ (a, b)`,
then `ξ` is almost everywhere finite. -/
theorem ae_ne_top_of_eGrandLebesgueNorm_lt_top {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    {ξ : Ω → ℝ≥0∞} {P : Measure Ω} (hfin : eGrandLebesgueNorm ψ a b ξ P < ∞)
    (hr : ∃ r : ℝ, 0 < r ∧ a < r ∧ (r : EReal) < b ∧ ψ r ≠ ∞) : ∀ᵐ ω ∂P, ξ ω ≠ ∞ := by
  obtain ⟨r, hr0, har, hrb, hψtop⟩ := hr
  have hlp := eLpNorm_lt_top_of_eGrandLebesgueNorm_lt_top hfin har hrb hψtop
  have haesm : AEStronglyMeasurable ξ P := aestronglyMeasurable_of_eLpNorm_ne_top hlp.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hr0.le] at hlp
  have hint : ∫⁻ ω, (ξ ω) ^ r ∂P < ∞ := by
    have hpow := ENNReal.rpow_lt_top_of_nonneg hr0.le hlp.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one] at hpow
  filter_upwards [ae_lt_top' (haesm.aemeasurable.pow_const r) hint.ne] with ω hω htop
  rw [htop, ENNReal.top_rpow_of_pos hr0] at hω; exact lt_irrefl ∞ hω
/-- Passing from an a.e.-finite `ξ : Ω → ℝ≥0∞` to `toReal ∘ ξ` preserves `eGrandLebesgueNorm`. -/
theorem eGrandLebesgueNorm_toReal_eq (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal)
    {ξ : Ω → ℝ≥0∞} {P : Measure Ω} (hξ : AEStronglyMeasurable ξ P) (hfin : ∀ᵐ ω ∂P, ξ ω ≠ ∞) :
    eGrandLebesgueNorm ψ a b (fun ω ↦ (ξ ω).toReal) P = eGrandLebesgueNorm ψ a b ξ P := by
  have htr : AEStronglyMeasurable (fun ω ↦ (ξ ω).toReal) P :=
    (ENNReal.measurable_toReal.comp_aemeasurable hξ.aemeasurable).aestronglyMeasurable
  have heq : ∀ p : ℝ≥0∞, eLpNorm (fun ω ↦ (ξ ω).toReal) p P = eLpNorm ξ p P := fun p ↦ by
    have hae : ∀ᵐ ω ∂P, ‖(ξ ω).toReal‖ₑ = ‖ξ ω‖ₑ := by filter_upwards [hfin] with ω hω; rw [
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω,
      eNorm_eq_self]
    exact le_antisymm (eLpNorm_mono_eNorm_ae htr (hae.mono fun _ h ↦ h.le))
      (eLpNorm_mono_eNorm_ae hξ (hae.mono fun _ h ↦ h.ge))
  simp_rw [eGrandLebesgueNorm_def, heq]
section NormedGroupAPI
variable {E : Type*} [NormedAddCommGroup E]
@[simp] lemma eGrandLebesgueNorm_neg (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → E)
    (P : Measure Ω) : eGrandLebesgueNorm ψ a b (-ξ) P = eGrandLebesgueNorm ψ a b ξ P := by
  simp [eGrandLebesgueNorm_def]
@[simp] lemma grandLebesgueNorm_neg (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (ξ : Ω → E)
    (P : Measure Ω) : grandLebesgueNorm ψ a b (-ξ) P = grandLebesgueNorm ψ a b ξ P := by
  simp [grandLebesgueNorm_def]
/-- Positive homogeneity of `eGrandLebesgueNorm` under scalar multiplication. -/
theorem eGrandLebesgueNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (c : 𝕜) (ξ : Ω → E) (P : Measure Ω) :
    eGrandLebesgueNorm ψ a b (c • ξ) P = ‖c‖ₑ * eGrandLebesgueNorm ψ a b ξ P := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [eLpNorm_const_smul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]
theorem grandLebesgueNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (c : 𝕜) (ξ : Ω → E) (P : Measure Ω) :
    grandLebesgueNorm ψ a b (c • ξ) P = ‖c‖ * grandLebesgueNorm ψ a b ξ P := by
  rw [grandLebesgueNorm_def, eGrandLebesgueNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]; rfl
/-- Almost-everywhere pointwise monotonicity of `eGrandLebesgueNorm` for normed-group functions. -/
theorem eGrandLebesgueNorm_mono_ae_real (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) {ξ : Ω → E}
    {η : Ω → ℝ} {P : Measure Ω} (hξ : AEStronglyMeasurable ξ P) (h : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ η ω) :
    eGrandLebesgueNorm ψ a b ξ P ≤ eGrandLebesgueNorm ψ a b η P := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def]
  exact iSup₂_mono fun r _ ↦ ENNReal.div_le_div_right (eLpNorm_mono_ae_real hξ h) (ψ r)
/-- Invariance of `eGrandLebesgueNorm` under identical distribution. -/
theorem eGrandLebesgueNorm_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {P' : Measure Ω'} (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal)
    {ξ : Ω → E} {η : Ω' → E} (hξη : IdentDistrib ξ η P P') :
    eGrandLebesgueNorm ψ a b ξ P = eGrandLebesgueNorm ψ a b η P' := by
  rw [eGrandLebesgueNorm_def, eGrandLebesgueNorm_def]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  have hξ : eLpNorm id (ENNReal.ofReal r) (P.map ξ) = eLpNorm ξ (ENNReal.ofReal r) P := by
    simpa using eLpNorm_map_measure (p := ENNReal.ofReal r) aestronglyMeasurable_id
      hξη.aemeasurable_fst
  have hη : eLpNorm id (ENNReal.ofReal r) (P'.map η) = eLpNorm η (ENNReal.ofReal r) P' := by
    simpa using eLpNorm_map_measure (p := ENNReal.ofReal r) aestronglyMeasurable_id
      hξη.aemeasurable_snd
  rw [← hξ, ← hη, hξη.map_eq]
/-- Real-valued triangle inequality for `grandLebesgueNorm` on `MemGrandLebesgue` when `1 ≤ a`. -/
theorem grandLebesgueNorm_add_le {ψ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 1 ≤ a) {b : EReal} {ξ η : Ω → E}
    {P : Measure Ω} (hξ : MemGrandLebesgue ψ a b ξ P) (hη : MemGrandLebesgue ψ a b η P) :
    grandLebesgueNorm ψ a b (ξ + η) P ≤
      grandLebesgueNorm ψ a b ξ P + grandLebesgueNorm ψ a b η P := by
  rw [grandLebesgueNorm_def, grandLebesgueNorm_def, grandLebesgueNorm_def,
    ← ENNReal.toReal_add hξ.2.ne hη.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hξ.2.ne, hη.2.ne⟩)
    (eGrandLebesgueNorm_add_le ψ ha b ξ η P)
/-- Real-valued $L^r$ moment bound controlled by `grandLebesgueNorm`. -/
theorem lpNorm_le_mul_grandLebesgueNorm {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} {ξ : Ω → E}
    {P : Measure Ω} (hξ : MemGrandLebesgue ψ a b ξ P) {r : ℝ} (har : a < r)
    (hrb : (r : EReal) < b) (hψ0 : ψ r ≠ 0) (hψtop : ψ r ≠ ∞) :
    lpNorm ξ (ENNReal.ofReal r) P ≤ grandLebesgueNorm ψ a b ξ P * (ψ r).toReal := by
  change (eLpNorm ξ (ENNReal.ofReal r) P).toReal ≤ _
  rw [grandLebesgueNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hξ.2.ne hψtop)
    (eLpNorm_le_mul_eGrandLebesgueNorm har hrb hψ0 hψtop)
end NormedGroupAPI
/-- Positive homogeneity of `eGrandLebesgueNorm` for real random variables. -/
theorem eGrandLebesgueNorm_const_mul (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (c : ℝ)
    (ξ : Ω → ℝ) (P : Measure Ω) : eGrandLebesgueNorm ψ a b (fun ω ↦ c * ξ ω) P =
      ENNReal.ofReal |c| * eGrandLebesgueNorm ψ a b ξ P := by
  change eGrandLebesgueNorm ψ a b (c • ξ) P = _
  rw [eGrandLebesgueNorm_const_smul, Real.eNorm_eq_ofReal_abs]
theorem grandLebesgueNorm_const_mul (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (c : ℝ)
    (ξ : Ω → ℝ) (P : Measure Ω) :
    grandLebesgueNorm ψ a b (fun ω ↦ c * ξ ω) P = |c| * grandLebesgueNorm ψ a b ξ P := by
  change grandLebesgueNorm ψ a b (c • ξ) P = _; rw [grandLebesgueNorm_const_smul, Real.norm_eq_abs]
namespace MemGrandLebesgue
section Gen
variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} {ξ η : Ω → ε} {P : Measure Ω}
lemma aestronglyMeasurable (h : MemGrandLebesgue ψ a b ξ P) : AEStronglyMeasurable ξ P := h.1
lemma eGrandLebesgueNorm_lt_top (h : MemGrandLebesgue ψ a b ξ P) :
    eGrandLebesgueNorm ψ a b ξ P < ∞ := h.2
lemma eGrandLebesgueNorm_ne_top (h : MemGrandLebesgue ψ a b ξ P) :
    eGrandLebesgueNorm ψ a b ξ P ≠ ∞ := h.2.ne
lemma congr_ae (hξ : MemGrandLebesgue ψ a b ξ P) (h : ξ =ᵐ[P] η) : MemGrandLebesgue ψ a b η P :=
  ⟨hξ.1.congr h, (eGrandLebesgueNorm_congr_ae ψ a b h.symm).trans_lt hξ.2⟩
lemma memLp (hξ : MemGrandLebesgue ψ a b ξ P) {r : ℝ} (har : a < r) (hrb : (r : EReal) < b)
    (hψtop : ψ r ≠ ∞) : MemLp ξ (ENNReal.ofReal r) P :=
  memLp_iff.mpr (eLpNorm_lt_top_of_eGrandLebesgueNorm_lt_top hξ.2 har hrb hψtop)
end Gen
lemma zero {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]
    (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (P : Measure Ω) :
    MemGrandLebesgue ψ a b (0 : Ω → ε) P := ⟨aestronglyMeasurable_zero, by simp⟩
section Normed
variable {E : Type*} [NormedAddCommGroup E]
  {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} {ξ η : Ω → E} {P : Measure Ω}
lemma neg (h : MemGrandLebesgue ψ a b ξ P) : MemGrandLebesgue ψ a b (-ξ) P :=
  ⟨h.1.neg, by simpa using h.2⟩
lemma const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (h : MemGrandLebesgue ψ a b ξ P) (c : 𝕜) : MemGrandLebesgue ψ a b (c • ξ) P :=
  ⟨h.1.const_smul c,
    (eGrandLebesgueNorm_const_smul ψ a b c ξ P).trans_lt (ENNReal.mul_lt_top eNorm_lt_top h.2)⟩
lemma add (ha : 1 ≤ a) (hξ : MemGrandLebesgue ψ a b ξ P) (hη : MemGrandLebesgue ψ a b η P) :
    MemGrandLebesgue ψ a b (ξ + η) P := ⟨hξ.1.add hη.1,
  (eGrandLebesgueNorm_add_le ψ ha b ξ η P).trans_lt (ENNReal.add_lt_top.mpr ⟨hξ.2, hη.2⟩)⟩
lemma sub (ha : 1 ≤ a) (hξ : MemGrandLebesgue ψ a b ξ P) (hη : MemGrandLebesgue ψ a b η P) :
    MemGrandLebesgue ψ a b (ξ - η) P := by simpa [sub_eq_add_neg] using hξ.add ha hη.neg
end Normed
end MemGrandLebesgue
/-- The vector subspace of functions in `Ω → E` belonging to $G\psi_{a, b}(P)$ when `1 ≤ a`. -/
def grandLebesgueSubmodule (𝕜 E : Type*) [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal)
    (P : Measure Ω) (ha : 1 ≤ a) : Submodule 𝕜 (Ω → E) where
  carrier := {ξ : Ω → E | MemGrandLebesgue ψ a b ξ P}
  zero_mem' := by exact MemGrandLebesgue.zero ψ a b P
  add_mem' hξ hη := by exact hξ.add ha hη
  smul_mem' c _ hξ := by exact hξ.const_smul c
@[simp, grind =] lemma mem_grandLebesgueSubmodule_iff {𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} {P : Measure Ω} {ha : 1 ≤ a} {ξ : Ω → E} :
    ξ ∈ grandLebesgueSubmodule 𝕜 E ψ a b P ha ↔ MemGrandLebesgue ψ a b ξ P := by rfl
/-- Comparison between `eGrandLebesgueNormReal ψ 2 ⊤` and `ProbabilityTheory.grandLebesgueENorm`. -/
theorem eGrandLebesgueNormReal_two_top_le_grandLebesgueENorm (ψ : ℝ → ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) : eGrandLebesgueNormReal ψ 2 ⊤ X μ ≤ grandLebesgueENorm ψ X μ := by
  rw [eGrandLebesgueNormReal_def, eGrandLebesgueNorm_top, grandLebesgueENorm_def]
  exact iSup₂_le fun p hp ↦ le_iSup₂_of_le p hp.le le_rfl
/-- For `a < 2`, `ProbabilityTheory.grandLebesgueENorm ψ` is bounded by `eGrandLebesgueNormReal`. -/
theorem grandLebesgueENorm_le_eGrandLebesgueNormReal_of_lt_two (ψ : ℝ → ℝ) {a : ℝ} (ha : a < 2)
    (X : Ω → ℝ) (μ : Measure Ω) :
    ProbabilityTheory.grandLebesgueENorm ψ X μ ≤ eGrandLebesgueNormReal ψ a ⊤ X μ := by
  rw [eGrandLebesgueNormReal_def, eGrandLebesgueNorm_top, ProbabilityTheory.grandLebesgueENorm_def]
  exact iSup₂_le fun p hp ↦ le_iSup₂_of_le p (ha.trans_le hp) le_rfl
/-- On a probability space, when `ψ` is positive and right-continuous at `2`, the regional norm on
`(2, ∞)` equals `ProbabilityTheory.grandLebesgueENorm` on `[2, ∞)`. -/
theorem eGrandLebesgueNormReal_two_top_eq_grandLebesgueENorm {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ψ : ℝ → ℝ} (hψ2 : 0 < ψ 2)
    (hcont : ContinuousWithinAt ψ (Set.Ici 2) 2) (X : Ω → ℝ) :
    eGrandLebesgueNormReal ψ 2 ⊤ X μ = ProbabilityTheory.grandLebesgueENorm ψ X μ := by
  refine le_antisymm (eGrandLebesgueNormReal_two_top_le_grandLebesgueENorm ψ X μ) ?_
  rw [ProbabilityTheory.grandLebesgueENorm_def]; refine iSup₂_le fun p hp ↦ ?_
  rcases hp.eq_or_lt with rfl | hlt
  · have htend_ψ : Tendsto ψ (𝓝[>] (2 : ℝ)) (𝓝 (ψ 2)) := hcont.mono Set.Ioi_subset_Ici_self
    have htend : Tendsto (fun q : ℝ ↦ eGrandLebesgueNormReal ψ 2 ⊤ X μ * ENNReal.ofReal (ψ q))
        (𝓝[>] (2 : ℝ)) (𝓝 (eGrandLebesgueNormReal ψ 2 ⊤ X μ * ENNReal.ofReal (ψ 2))) :=
      ENNReal.Tendsto.const_mul
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_ψ) (Or.inl (by simp [hψ2]))
    have hle_ev : ∀ᶠ q : ℝ in 𝓝[>] (2 : ℝ), eLpNorm X (ENNReal.ofReal 2) μ ≤
        eGrandLebesgueNormReal ψ 2 ⊤ X μ * ENNReal.ofReal (ψ q) := by
      filter_upwards [self_mem_nhdsWithin, htend_ψ.eventually (Ioi_mem_nhds hψ2)] with q hq hψq
      have hq2 : (2 : ℝ) < q := hq
      exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq2.le)).trans
        (eLpNorm_le_mul_eGrandLebesgueNorm hq2 (EReal.coe_lt_top q)
          (ENNReal.ofReal_pos.mpr hψq).ne' ENNReal.ofReal_ne_top)
    exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hψ2).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr (ge_of_tendsto htend hle_ev)
  · rw [eGrandLebesgueNormReal_def, eGrandLebesgueNorm_top]
    exact le_iSup₂ (f := fun q (_ : 2 < q) ↦
      eLpNorm X (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p hlt
end RegionalGrandLebesgue

/-! ### 2. Regional Young–Fenchel transform and exponential tail bounds -/

section RegionalYoungFenchel

/-- Extended regional Young–Fenchel transform
$g_\psi(v) = \sup_{r \in (a, b)} (v r - r \ln \psi(r)) \in [-\infty, +\infty]$ via `ENNReal.log`. -/
def eRegionalYoungFenchel (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (v : ℝ) : EReal :=
  ⨆ (r : ℝ) (_ : a < r ∧ (r : EReal) < b), ((v * r : ℝ) : EReal) - (r : EReal) * ENNReal.log (ψ r)
lemma eRegionalYoungFenchel_def (ψ : ℝ → ℝ≥0∞) (a : ℝ) (b : EReal) (v : ℝ) :
    eRegionalYoungFenchel ψ a b v =
      ⨆ (r : ℝ) (_ : a < r ∧ (r : EReal) < b),
        ((v * r : ℝ) : EReal) - (r : EReal) * ENNReal.log (ψ r) := rfl
/-- Extended-real regional Young–Fenchel transform for a real-valued majorant `ψ : ℝ → ℝ`. -/
def regionalYoungFenchel (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (v : ℝ) : EReal :=
  ⨆ (r : ℝ) (_ : a < r ∧ (r : EReal) < b), ((v * r - r * Real.log (ψ r) : ℝ) : EReal)
lemma regionalYoungFenchel_def (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (v : ℝ) :
    regionalYoungFenchel ψ a b v =
      ⨆ (r : ℝ) (_ : a < r ∧ (r : EReal) < b), ((v * r - r * Real.log (ψ r) : ℝ) : EReal) := rfl
/-- Real-valued regional Young–Fenchel transform via `sSup` on `grandExponentSet a b`. -/
def regionalYoungFenchelReal (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (v : ℝ) : ℝ :=
  sSup ((fun r : ℝ ↦ v * r - r * Real.log (ψ r)) '' grandExponentSet a b)
lemma regionalYoungFenchelReal_def (ψ : ℝ → ℝ) (a : ℝ) (b : EReal) (v : ℝ) :
    regionalYoungFenchelReal ψ a b v =
      sSup ((fun r : ℝ ↦ v * r - r * Real.log (ψ r)) '' grandExponentSet a b) := rfl
lemma le_eRegionalYoungFenchel {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal} {v r : ℝ}
    (har : a < r) (hrb : (r : EReal) < b) :
    ((v * r : ℝ) : EReal) - (r : EReal) * ENNReal.log (ψ r) ≤ eRegionalYoungFenchel ψ a b v :=
  le_iSup₂ (f := fun q (_ : a < q ∧ (q : EReal) < b) ↦
    ((v * q : ℝ) : EReal) - (q : EReal) * ENNReal.log (ψ q)) r ⟨har, hrb⟩
lemma le_regionalYoungFenchel {ψ : ℝ → ℝ} {a : ℝ} {b : EReal} {v r : ℝ}
    (har : a < r) (hrb : (r : EReal) < b) :
    ((v * r - r * Real.log (ψ r) : ℝ) : EReal) ≤ regionalYoungFenchel ψ a b v :=
  le_iSup₂ (f := fun q (_ : a < q ∧ (q : EReal) < b) ↦
    ((v * q - q * Real.log (ψ q) : ℝ) : EReal)) r ⟨har, hrb⟩
lemma le_regionalYoungFenchelReal {ψ : ℝ → ℝ} {a : ℝ} {b : EReal} {v r : ℝ}
    (har : a < r) (hrb : (r : EReal) < b)
    (hbdd : BddAbove ((fun q : ℝ ↦ v * q - q * Real.log (ψ q)) '' grandExponentSet a b)) :
    v * r - r * Real.log (ψ r) ≤ regionalYoungFenchelReal ψ a b v :=
  le_csSup hbdd (Set.mem_image_of_mem _ ⟨har, hrb⟩)

/-- For `0 < ψ r` on `(a, b)`, `eRegionalYoungFenchel` of `ofReal ∘ ψ` equals
`regionalYoungFenchel`. -/
theorem eRegionalYoungFenchel_ofReal_eq {ψ : ℝ → ℝ} {a : ℝ} {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < ψ r) (v : ℝ) :
    eRegionalYoungFenchel (fun r ↦ ENNReal.ofReal (ψ r)) a b v = regionalYoungFenchel ψ a b v := by
  rw [eRegionalYoungFenchel_def, regionalYoungFenchel_def]
  exact iSup_congr fun r ↦ iSup_congr fun ⟨har, hrb⟩ ↦ by
    rw [ENNReal.log_ofReal_of_pos (hψ r har hrb), ← EReal.coe_mul, ← EReal.coe_sub]
/-- When `0 < ψ r < ∞` on `(a, b)`, `eRegionalYoungFenchel ψ` equals `regionalYoungFenchel` of
`toReal ∘ ψ`. -/
theorem eRegionalYoungFenchel_eq_regionalYoungFenchel_toReal {ψ : ℝ → ℝ≥0∞} {a : ℝ} {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → ψ r ≠ 0 ∧ ψ r ≠ ∞) (v : ℝ) :
    eRegionalYoungFenchel ψ a b v = regionalYoungFenchel (fun r ↦ (ψ r).toReal) a b v := by
  rw [eRegionalYoungFenchel_def, regionalYoungFenchel_def]
  exact iSup_congr fun r ↦ iSup_congr fun ⟨har, hrb⟩ ↦ by
    rw [ENNReal.log_pos_real (hψ r har hrb).1 (hψ r har hrb).2, ← EReal.coe_mul, ← EReal.coe_sub]
/-- On a nonempty `(a, b)` where the objective is `BddAbove`, `regionalYoungFenchel` equals
`(regionalYoungFenchelReal : EReal)`. -/
theorem regionalYoungFenchel_eq_coe_regionalYoungFenchelReal {ψ : ℝ → ℝ} {a : ℝ} {b : EReal}
    {v : ℝ} (hab : (a : EReal) < b)
    (hbdd : BddAbove ((fun r : ℝ ↦ v * r - r * Real.log (ψ r)) '' grandExponentSet a b)) :
    regionalYoungFenchel ψ a b v = (regionalYoungFenchelReal ψ a b v : EReal) := by
  set f : ℝ → ℝ := fun r ↦ v * r - r * Real.log (ψ r)
  have hne : (f '' grandExponentSet a b).Nonempty := (grandExponentSet_nonempty_iff.mpr hab).image f
  refine le_antisymm (by rw [regionalYoungFenchel_def]; exact iSup₂_le fun r hr ↦
    EReal.coe_le_coe_iff.mpr (le_csSup hbdd (mem_image_of_mem f hr))) ?_
  obtain ⟨r₀, hr₀⟩ := grandExponentSet_nonempty_iff.mpr hab; obtain ⟨M, hM⟩ := hbdd
  have hbot : ⊥ < regionalYoungFenchel ψ a b v :=
    (EReal.bot_lt_coe (f r₀)).trans_le (le_regionalYoungFenchel hr₀.1 hr₀.2)
  have htop : regionalYoungFenchel ψ a b v < ⊤ := by
    rw [regionalYoungFenchel_def]
    exact (iSup₂_le fun r (hr : a < r ∧ (r : EReal) < b) ↦
      EReal.coe_le_coe_iff.mpr (hM ⟨r, hr, rfl⟩)).trans_lt (EReal.coe_lt_top M)
  have hy : ((regionalYoungFenchel ψ a b v).toReal : EReal) = regionalYoungFenchel ψ a b v :=
    EReal.coe_toReal htop.ne hbot.ne'
  rw [← hy, EReal.coe_le_coe_iff, regionalYoungFenchelReal_def]; refine csSup_le hne ?_
  rintro _ ⟨r, hr, rfl⟩
  exact EReal.coe_le_coe_iff.mp ((le_regionalYoungFenchel hr.1 hr.2).trans_eq hy.symm)
/-- Under nonemptiness and `BddAbove`, `EReal.exp (- regionalYoungFenchel)` equals
`ENNReal.ofReal (Real.exp (- regionalYoungFenchelReal))`. -/
theorem exp_neg_regionalYoungFenchel_eq_ofReal {ψ : ℝ → ℝ} {a : ℝ} {b : EReal} {v : ℝ}
    (hab : (a : EReal) < b)
    (hbdd : BddAbove ((fun r : ℝ ↦ v * r - r * Real.log (ψ r)) '' grandExponentSet a b)) :
    EReal.exp (- regionalYoungFenchel ψ a b v) =
      ENNReal.ofReal (Real.exp (- regionalYoungFenchelReal ψ a b v)) := by
  rw [regionalYoungFenchel_eq_coe_regionalYoungFenchelReal hab hbdd, ← EReal.coe_neg, EReal.exp_coe]
/-- Monotonicity of `eRegionalYoungFenchel` in `v` when `0 ≤ a`. -/
theorem eRegionalYoungFenchel_mono_arg (ψ : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) (b : EReal)
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    eRegionalYoungFenchel ψ a b v₁ ≤ eRegionalYoungFenchel ψ a b v₂ := by
  rw [eRegionalYoungFenchel_def, eRegionalYoungFenchel_def]; exact iSup₂_mono fun r ⟨har, _⟩ ↦
    EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hv (ha.trans har.le)))
      le_rfl
/-- Antitonicity of `eRegionalYoungFenchel` in `ψ` when `0 ≤ a`. -/
theorem eRegionalYoungFenchel_anti_majorant {ψ₁ ψ₂ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → ψ₁ r ≤ ψ₂ r) (v : ℝ) :
    eRegionalYoungFenchel ψ₂ a b v ≤ eRegionalYoungFenchel ψ₁ a b v := by
  rw [eRegionalYoungFenchel_def, eRegionalYoungFenchel_def]; exact iSup₂_mono fun r ⟨har, hrb⟩ ↦
    EReal.sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (ENNReal.log_le_log (hψ r har hrb))
      (EReal.coe_nonneg.mpr (ha.trans har.le)))
theorem regionalYoungFenchel_mono_arg (ψ : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) (b : EReal)
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) : regionalYoungFenchel ψ a b v₁ ≤ regionalYoungFenchel ψ a b v₂ := by
  rw [regionalYoungFenchel_def, regionalYoungFenchel_def]
  exact iSup₂_mono fun r ⟨har, _⟩ ↦ EReal.coe_le_coe_iff.mpr (by nlinarith [ha.trans har.le])
theorem regionalYoungFenchel_anti_majorant {ψ₁ ψ₂ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) {b : EReal}
    (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < ψ₁ r ∧ ψ₁ r ≤ ψ₂ r) (v : ℝ) :
    regionalYoungFenchel ψ₂ a b v ≤ regionalYoungFenchel ψ₁ a b v := by
  rw [← eRegionalYoungFenchel_ofReal_eq (fun r har hrb ↦
        (hψ r har hrb).1.trans_le (hψ r har hrb).2),
      ← eRegionalYoungFenchel_ofReal_eq (fun r har hrb ↦ (hψ r har hrb).1)]
  exact eRegionalYoungFenchel_anti_majorant ha
    (fun r har hrb ↦ ENNReal.ofReal_le_ofReal (hψ r har hrb).2) v
private lemma le_exp_neg_biSup_iff {M : ℝ≥0∞} {p : ℝ → Prop} {g : ℝ → EReal} :
    M ≤ EReal.exp (- (⨆ (r : ℝ) (_ : p r), g r)) ↔ ∀ r : ℝ, p r → M ≤ EReal.exp (- g r) := by
  refine ⟨fun h r hr ↦ h.trans (EReal.exp_monotone
    (EReal.neg_le_neg_iff.mpr (le_iSup₂ (f := fun q (_ : p q) ↦ g q) r hr))), fun h ↦ ?_⟩
  rw [← ENNReal.log_le_log_iff, EReal.log_exp, ← EReal.neg_le_neg_iff, neg_neg]
  refine iSup₂_le fun r hr ↦ ?_; have hr' := ENNReal.log_le_log (h r hr)
  rwa [EReal.log_exp, ← EReal.neg_le_neg_iff, neg_neg] at hr'

variable {Ω : Type*} [MeasurableSpace Ω]

section EnormTailBounds
variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
/-- Single-exponent Markov–Chernoff bound via `ENNReal.log` and `EReal.exp`. -/
theorem measure_ge_le_exp_of_eLpNorm_le {ξ : Ω → ε} {P : Measure Ω} {r u : ℝ} {y : ℝ≥0∞}
    (hr : 0 < r) (hu : 0 < u) (hlp : eLpNorm ξ (ENNReal.ofReal r) P ≤ y) :
    P {ω | ENNReal.ofReal u ≤ ‖ξ ω‖ₑ} ≤
      EReal.exp (- (((Real.log u * r : ℝ) : EReal) - (r : EReal) * ENNReal.log y)) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hε0 : ENNReal.ofReal u ≠ 0 := (ENNReal.ofReal_pos.mpr hu).ne'
  have hmarkov : P {ω | ENNReal.ofReal u ≤ ‖ξ ω‖ₑ} ≤ (ENNReal.ofReal u)⁻¹ ^ r * y ^ r := by
    have hm := meas_ge_le_mul_pow_eLpNorm_eNorm P hp0 ENNReal.ofReal_ne_top (f := ξ)
      hε0 (fun h ↦ (ENNReal.ofReal_ne_top h).elim); rw [ENNReal.toReal_ofReal hr.le] at hm
    exact hm.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hlp hr.le) _)
  rcases ENNReal.trichotomy y with rfl | rfl | hy_pos
  · rw [ENNReal.zero_rpow_of_pos hr, mul_zero] at hmarkov; exact hmarkov.trans bot_le
  · rw [ENNReal.log_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hr), EReal.sub_top,
      EReal.neg_bot, EReal.exp_top]; exact le_top
  · have hy0 : y ≠ 0 := (ENNReal.toReal_pos_iff.mp hy_pos).1.ne'
    have hytop : y ≠ ∞ := (ENNReal.toReal_pos_iff.mp hy_pos).2.ne
    set z : ℝ := y.toReal; have hy_eq : ENNReal.ofReal z = y := ENNReal.ofReal_toReal hytop
    rw [ENNReal.log_pos_real hy0 hytop, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_neg,
      EReal.exp_coe]; refine hmarkov.trans ?_
    rw [← ENNReal.ofReal_inv_of_pos hu, ← hy_eq,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hu.le) hr.le,
      ENNReal.ofReal_rpow_of_nonneg hy_pos.le hr.le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (inv_pos.mpr hu) r).le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [ENNReal.toReal_ofReal hy_pos.le, ← Real.mul_rpow (inv_nonneg.mpr hu.le) hy_pos.le,
      Real.rpow_def_of_pos (mul_pos (inv_pos.mpr hu) hy_pos),
      Real.log_mul (inv_ne_zero hu.ne') hy_pos.ne', Real.log_inv]; congr 1; ring
/-- Master regional Young–Fenchel exponential tail bound (`≤` threshold) on the unit ball
`eGrandLebesgueNorm ψ a b ξ P ≤ 1`, requiring no positivity or `BddAbove` hypotheses on `ψ`. -/
theorem measure_ge_le_exp_neg_eRegionalYoungFenchel {ψ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    {b : EReal} {ξ : Ω → ε} {P : Measure Ω} (hnorm : eGrandLebesgueNorm ψ a b ξ P ≤ 1)
    {u : ℝ} (hu : 0 < u) : P {ω | ENNReal.ofReal u ≤ ‖ξ ω‖ₑ} ≤
      EReal.exp (- eRegionalYoungFenchel ψ a b (Real.log u)) := by
  rw [eRegionalYoungFenchel_def, le_exp_neg_biSup_iff]
  exact fun r ⟨har, hrb⟩ ↦ measure_ge_le_exp_of_eLpNorm_le (ha.trans_lt har) hu
    ((eGrandLebesgueNorm_le_one_iff ψ a b ξ P).mp hnorm r har hrb)
/-- Strict-inequality regional Young–Fenchel exponential tail bound on the unit ball. -/
theorem measure_gt_le_exp_neg_eRegionalYoungFenchel {ψ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    {b : EReal} {ξ : Ω → ε} {P : Measure Ω} (hnorm : eGrandLebesgueNorm ψ a b ξ P ≤ 1)
    {u : ℝ} (hu : 0 < u) : P {ω | ENNReal.ofReal u < ‖ξ ω‖ₑ} ≤
      EReal.exp (- eRegionalYoungFenchel ψ a b (Real.log u)) :=
  (measure_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (measure_ge_le_exp_neg_eRegionalYoungFenchel ha hnorm hu)
/-- Scaled regional Young–Fenchel tail bound when `eGrandLebesgueNorm ψ a b ξ P ≤ ofReal K`. -/
theorem measure_ge_le_exp_neg_eRegionalYoungFenchel_div {ψ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    {b : EReal} {ξ : Ω → ε} {P : Measure Ω} {K : ℝ} (hK : 0 < K)
    (hnorm : eGrandLebesgueNorm ψ a b ξ P ≤ ENNReal.ofReal K) {u : ℝ} (hu : 0 < u) :
    P {ω | ENNReal.ofReal u ≤ ‖ξ ω‖ₑ} ≤
      EReal.exp (- eRegionalYoungFenchel ψ a b (Real.log (u / K))) := by
  rw [eRegionalYoungFenchel_def, le_exp_neg_biSup_iff]; intro r ⟨har, hrb⟩
  have hr : 0 < r := ha.trans_lt har
  have hlp := (eGrandLebesgueNorm_le_iff_of_pos_of_ne_top ψ a b ξ P
    (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top).mp hnorm r har hrb
  refine (measure_ge_le_exp_of_eLpNorm_le hr hu hlp).trans (EReal.exp_monotone ?_)
  rw [EReal.neg_le_neg_iff]; rcases ENNReal.trichotomy (ψ r) with h0 | htop | hpos
  · rw [h0, mul_zero, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hr),
      EReal.coe_sub_bot, EReal.coe_sub_bot]
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne', ENNReal.log_top,
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hr), EReal.sub_top, EReal.sub_top]
  · have hψ0 : ψ r ≠ 0 := (ENNReal.toReal_pos_iff.mp hpos).1.ne'
    have hψtop : ψ r ≠ ∞ := (ENNReal.toReal_pos_iff.mp hpos).2.ne
    rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hK, ENNReal.log_pos_real hψ0 hψtop,
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, Real.log_div hu.ne' hK.ne']; linarith
end EnormTailBounds

/-- Real-random-variable tail bound `P(|ξ| > u) ≤ EReal.exp (- eRegionalYoungFenchel ψ a b (ln u))`.
-/
theorem measure_abs_gt_le_exp_neg_eRegionalYoungFenchel {ψ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a)
    {b : EReal} {ξ : Ω → ℝ} {P : Measure Ω} (hnorm : eGrandLebesgueNorm ψ a b ξ P ≤ 1)
    {u : ℝ} (hu : 0 < u) :
    P {ω | u < |ξ ω|} ≤ EReal.exp (- eRegionalYoungFenchel ψ a b (Real.log u)) :=
  (measure_mono (ofPred_subset_ofPred.mpr fun ω hω ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hω.le)).trans
    (measure_ge_le_exp_neg_eRegionalYoungFenchel ha hnorm hu)
/-- Real-majorant tail bound `P(|ξ| > u) ≤ EReal.exp (- regionalYoungFenchel ψ a b (Real.log u))`
when `0 < ψ r` on `(a, b)` and `eGrandLebesgueNormReal ψ a b ξ P ≤ 1`. -/
theorem measure_abs_gt_le_exp_neg_regionalYoungFenchel {ψ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {b : EReal} (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < ψ r) {ξ : Ω → ℝ} {P : Measure Ω}
    (hnorm : eGrandLebesgueNormReal ψ a b ξ P ≤ 1) {u : ℝ} (hu : 0 < u) :
    P {ω | u < |ξ ω|} ≤ EReal.exp (- regionalYoungFenchel ψ a b (Real.log u)) := by
  rw [← eRegionalYoungFenchel_ofReal_eq hψ]
  exact measure_abs_gt_le_exp_neg_eRegionalYoungFenchel ha hnorm hu
/-- Real-valued `sSup` tail bound `P(|ξ| > u) ≤ ENNReal.ofReal (exp (- regionalYoungFenchelReal))`
when `(a, b)` is nonempty and `{ln u * r - r * ln (ψ r) | r ∈ (a, b)}` is bounded above. -/
theorem measure_abs_gt_le_ofReal_exp_neg_regionalYoungFenchelReal {ψ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {b : EReal} (hab : (a : EReal) < b) (hψ : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < ψ r)
    {ξ : Ω → ℝ} {P : Measure Ω} (hnorm : eGrandLebesgueNormReal ψ a b ξ P ≤ 1) {u : ℝ} (hu : 0 < u)
    (hbdd : BddAbove ((fun r : ℝ ↦ Real.log u * r - r * Real.log (ψ r)) '' grandExponentSet a b)) :
    P {ω | u < |ξ ω|} ≤
      ENNReal.ofReal (Real.exp (- regionalYoungFenchelReal ψ a b (Real.log u))) := by
  rw [← exp_neg_regionalYoungFenchel_eq_ofReal hab hbdd]
  exact measure_abs_gt_le_exp_neg_regionalYoungFenchel ha hψ hnorm hu
private lemma eLpNorm_const_two_eq (P : Measure Ω) [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun _ : Ω ↦ (2 : ℝ)) (ENNReal.ofReal r) P = ENNReal.ofReal 2 := by
  rw [eLpNorm_const (c := (2 : ℝ)) (ENNReal.ofReal_pos.mpr hr).ne' (IsProbabilityMeasure.ne_zero P),
    measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
/-- On every probability space `(Ω, P)`, `ζ ≡ 2` with `ψ ≡ 2` satisfies
`eGrandLebesgueNormReal ψ 1 b ζ P ≤ 1`, yet at `u = 3 / 2 ≥ 1` the unlogged formula evaluating
`regionalYoungFenchel` at `u` rather than `Real.log u` strictly underestimates `P(|ζ| > u) = 1`. -/
theorem not_measure_abs_gt_le_exp_neg_unlogged_regionalYoungFenchel
    (P : Measure Ω) [IsProbabilityMeasure P] :
    let ζ : Ω → ℝ := fun _ ↦ 2; let ψ : ℝ → ℝ := fun _ ↦ 2; let u : ℝ := 3 / 2
    1 ≤ u ∧ AEStronglyMeasurable ζ P ∧ (∀ r : ℝ, 0 < ψ r) ∧
    eGrandLebesgueNormReal ψ 1 ((3 : ℝ) : EReal) ζ P ≤ 1 ∧ eGrandLebesgueNormReal ψ 1 ⊤ ζ P ≤ 1 ∧
    BddAbove ((fun r : ℝ ↦ u * r - r * Real.log (ψ r)) '' grandExponentSet 1 ((3 : ℝ) : EReal)) ∧
    ¬ (P {ω | u < |ζ ω|} ≤
        ENNReal.ofReal (Real.exp (- regionalYoungFenchelReal ψ 1 ((3 : ℝ) : EReal) u))) ∧
    ¬ (P {ω | u < |ζ ω|} ≤ EReal.exp (- regionalYoungFenchel ψ 1 ⊤ u)) := by
  dsimp only; have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hconst_le : ∀ b : EReal,
      eGrandLebesgueNormReal (fun _ ↦ 2) 1 b (fun _ : Ω ↦ (2 : ℝ)) P ≤ 1 := fun b ↦
    (eGrandLebesgueNormReal_le_one_iff _ _ _ _ _).mpr fun r har _ ↦
      (eLpNorm_const_two_eq P (zero_lt_one.trans har)).le
  have hbdd : BddAbove ((fun r : ℝ ↦ (3 / 2 : ℝ) * r - r * Real.log 2) ''
      grandExponentSet 1 ((3 : ℝ) : EReal)) := ⟨3 * (3 / 2 - Real.log 2), by
    rintro _ ⟨r, hr, rfl⟩; simp only [grandExponentSet_coe, Set.mem_Ioo] at hr; nlinarith [hr.2]⟩
  have hmeas_univ : P {ω : Ω | (3 / 2 : ℝ) < |(2 : ℝ)|} = 1 := by
    rw [show {ω : Ω | (3 / 2 : ℝ) < |(2 : ℝ)|} = Set.univ by ext ω; simp; norm_num, measure_univ]
  refine ⟨by norm_num, aestronglyMeasurable_const, fun _ ↦ two_pos,
    hconst_le _, hconst_le _, hbdd, ?_, ?_⟩
  · rw [hmeas_univ]; apply not_le_of_gt
    have hr2 : (2 : ℝ) ∈ grandExponentSet 1 ((3 : ℝ) : EReal) := by simp; norm_num
    have hpos : 0 < regionalYoungFenchelReal (fun _ ↦ 2) 1 ((3 : ℝ) : EReal) (3 / 2) := by
      linarith [le_regionalYoungFenchelReal (ψ := fun _ ↦ 2) (v := 3 / 2) hr2.1 hr2.2 hbdd]
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos))
  · rw [hmeas_univ]; apply not_le_of_gt
    have hgt : (0 : EReal) < regionalYoungFenchel (fun _ ↦ 2) 1 ⊤ (3 / 2) :=
      lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith))
        (le_regionalYoungFenchel (ψ := fun _ ↦ 2) (a := 1) (b := ⊤) (v := 3 / 2) (r := 2)
          (by norm_num) (EReal.coe_lt_top 2))
    exact EReal.exp_lt_one_iff.mpr (EReal.neg_lt_zero.mpr hgt)
end RegionalYoungFenchel

/-! ### 3. Polynomial moment growth vs. stretched-exponential (Weibull) tail decay -/

section WeibullMomentEquivalence
variable {Ω : Type*} [MeasurableSpace Ω]
private lemma rpow_div_eq_inv_rpow_mul {u eC m : ℝ} (hu : 0 ≤ u) (heC : 0 < eC) :
    (u / eC) ^ m = eC ^ (-m) * u ^ m := by
  rw [div_eq_mul_inv, Real.mul_rpow hu (inv_nonneg.mpr heC.le),
    Real.inv_rpow heC.le, Real.rpow_neg heC.le, mul_comm]
/-- Exact prefactor-free Markov–Weibull tail bound for `u > exp 1 * C₁ * a ^ (1 / m)`. -/
theorem measure_abs_ge_le_exp_of_eLpNorm_rpow_le {ξ : Ω → ℝ} {P : Measure Ω}
    {a m C₁ : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hC₁ : 0 < C₁)
    (hmom : ∀ r : ℝ, a < r → eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m)))
    {u : ℝ} (hu_pos : 0 < u) (hu : Real.exp 1 * C₁ * a ^ (1 / m) < u) :
    P {ω | u ≤ |ξ ω|} ≤ ENNReal.ofReal (Real.exp (- ((Real.exp 1 * C₁) ^ (-m) * u ^ m))) := by
  set eC : ℝ := Real.exp 1 * C₁; have heC : 0 < eC := mul_pos (Real.exp_pos 1) hC₁
  set r : ℝ := (u / eC) ^ m
  have har : a < r := by
    have hdiv : a ^ (1 / m) < u / eC := (lt_div_iff₀' heC).mpr (by simpa [eC, mul_assoc] using hu)
    rcases ha.eq_or_lt with rfl | ha_pos
    · exact Real.rpow_pos_of_pos (div_pos hu_pos heC) m
    · exact (show a = (a ^ (1 / m)) ^ m by
        rw [← Real.rpow_mul ha_pos.le, one_div_mul_cancel hm.ne', Real.rpow_one]).trans_lt
        (Real.rpow_lt_rpow (Real.rpow_nonneg ha_pos.le _) hdiv hm)
  have hrm : C₁ * r ^ (1 / m) = u / Real.exp 1 := by
    dsimp [r, eC]; rw [← Real.rpow_mul (div_nonneg hu_pos.le heC.le), mul_one_div_cancel hm.ne',
      Real.rpow_one]; field_simp [hC₁.ne', (Real.exp_pos 1).ne']; ring
  have hstep := measure_ge_le_exp_of_eLpNorm_le (ha.trans_lt har) hu_pos (hmom r har)
  rw [hrm, ENNReal.log_ofReal_of_pos (div_pos hu_pos (Real.exp_pos 1)),
    Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, ← EReal.coe_mul,
    ← EReal.coe_sub, ← EReal.coe_neg, EReal.exp_coe] at hstep
  rw [show {ω : Ω | u ≤ |ξ ω|} = {ω : Ω | ENNReal.ofReal u ≤ ‖ξ ω‖ₑ} by
    ext ω; simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]]
  refine hstep.trans_eq ?_; congr 2; rw [← rpow_div_eq_inv_rpow_mul hu_pos.le heC]; dsimp [r]; ring
/-- Large-deviation Weibull tail bound without prefactor above a threshold `u₀ ≥ 1`. -/
theorem exists_threshold_weibull_tail_of_eLpNorm_rpow_le {ξ : Ω → ℝ} {P : Measure Ω}
    {a m C₁ : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hC₁ : 0 < C₁)
    (hmom : ∀ r : ℝ, a < r → eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, u₀ ≤ u →
      P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m)) := by
  refine ⟨max 1 (Real.exp 1 * C₁ * a ^ (1 / m) + 1), le_max_left _ _,
    (Real.exp 1 * C₁) ^ (-m), Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hC₁) _,
    fun u hu ↦ (measure_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans ?_⟩
  simpa [neg_mul] using measure_abs_ge_le_exp_of_eLpNorm_rpow_le ha hm hC₁ hmom
    (zero_lt_one.trans_le ((le_max_left _ _).trans hu))
    (by linarith [(le_max_right 1 (Real.exp 1 * C₁ * a ^ (1 / m) + 1)).trans hu])
/-- When `exp 1 * C₁ * a ^ (1 / m) < 1`, the prefactor-free Weibull tail bound holds for `u ≥ 1`. -/
theorem weibull_tail_of_small_eLpNorm_rpow_le {ξ : Ω → ℝ} {P : Measure Ω}
    {a m C₁ : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hC₁ : 0 < C₁)
    (hsmall : Real.exp 1 * C₁ * a ^ (1 / m) < 1)
    (hmom : ∀ r : ℝ, a < r → eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 1 ≤ u →
      P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m)) := by
  refine ⟨(Real.exp 1 * C₁) ^ (-m), Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hC₁) _,
    fun u hu ↦ (measure_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans ?_⟩
  simpa [neg_mul] using measure_abs_ge_le_exp_of_eLpNorm_rpow_le ha hm hC₁ hmom
    (zero_lt_one.trans_le hu) (hsmall.trans_le hu)
/-- Global sub-Weibull tail bound with prefactor `exp a` on a probability space. -/
theorem hasSubWeibullTail_of_eLpNorm_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {a m C₁ : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hC₁ : 0 < C₁)
    (hmom : ∀ r : ℝ, a < r → eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ProbabilityTheory.HasSubWeibullTail ξ P (Real.exp a) (Real.exp 1 * C₁) m := by
  set eC : ℝ := Real.exp 1 * C₁; have heC : 0 < eC := mul_pos (Real.exp_pos 1) hC₁
  rw [ProbabilityTheory.hasSubWeibullTail_iff]; refine ⟨Real.exp_pos a, heC, hm, fun t ht ↦ ?_⟩
  by_cases hle : (t / eC) ^ m ≤ a
  · have h1 : (1 : ℝ) ≤ Real.exp a * Real.exp (-(t / eC) ^ m) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1)
  · push Not at hle; have ht_pos : 0 < t := ht.eq_or_lt.resolve_left fun h0 ↦ by
      rw [← h0, zero_div, Real.zero_rpow hm.ne'] at hle; exact not_lt_of_ge ha hle
    have hdiv : a ^ (1 / m) < t / eC := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · rw [Real.zero_rpow (one_div_pos.mpr hm).ne']; exact div_pos ht_pos heC
      · exact (Real.rpow_lt_rpow ha_pos.le hle (one_div_pos.mpr hm)).trans_eq (by
          rw [← Real.rpow_mul (div_pos ht_pos heC).le, mul_one_div_cancel hm.ne', Real.rpow_one])
    have htail := measure_abs_ge_le_exp_of_eLpNorm_rpow_le ha hm hC₁ hmom ht_pos
      (by simpa [eC, mul_assoc] using (lt_div_iff₀' heC).mp hdiv)
    rw [← rpow_div_eq_inv_rpow_mul ht_pos.le heC] at htail
    exact htail.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp ha)))
/-- Explicit prefactor Weibull tail bound for all `u ≥ 0` on a probability space. -/
theorem exists_prefactor_weibull_tail_of_eLpNorm_rpow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {a m C₁ : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hC₁ : 0 < C₁)
    (hmom : ∀ r : ℝ, a < r → eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u →
      P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (Real.exp a * Real.exp (- C₂ * u ^ m)) := by
  have hsw := hasSubWeibullTail_of_eLpNorm_rpow_le (P := P) ha hm hC₁ hmom
  rw [ProbabilityTheory.hasSubWeibullTail_iff] at hsw
  set eC : ℝ := Real.exp 1 * C₁; have heC : 0 < eC := mul_pos (Real.exp_pos 1) hC₁
  refine ⟨eC ^ (-m), Real.rpow_pos_of_pos heC _, fun u hu ↦ ?_⟩
  refine ((measure_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (hsw.2.2.2 u hu)).trans_eq ?_; rw [rpow_div_eq_inv_rpow_mul hu heC, neg_mul]
/-- Any strict Weibull tail bound holding above `u₀ ≥ 0` on a probability space upgrades to a
global `HasSubWeibullTail` bound. -/
theorem hasSubWeibullTail_of_tail_rpow_le {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    {u₀ K C₂ m : ℝ} (hu₀ : 0 ≤ u₀) (hK : 0 < K) (hC₂ : 0 < C₂) (hm : 0 < m)
    (htail : ∀ u : ℝ, u₀ ≤ u → P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (K * Real.exp (- C₂ * u ^ m))) :
    ProbabilityTheory.HasSubWeibullTail ξ P
      (max 1 K * Real.exp (C₂ * u₀ ^ m)) (C₂ ^ (-(1 / m))) m := by
  set c : ℝ := max 1 K * Real.exp (C₂ * u₀ ^ m); set S : ℝ := C₂ ^ (-(1 / m))
  have hexp0 : 1 ≤ Real.exp (C₂ * u₀ ^ m) :=
    Real.one_le_exp (mul_nonneg hC₂.le (Real.rpow_nonneg hu₀ m))
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le (le_max_left 1 K) hexp0
  have hS_pos : 0 < S := Real.rpow_pos_of_pos hC₂ _
  have hμ : P Set.univ ≤ ENNReal.ofReal c := by
    rw [measure_univ]; exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hc1
  rw [ProbabilityTheory.hasSubWeibullTail_iff_strict hμ]
  refine ⟨zero_lt_one.trans_le hc1, hS_pos, hm, fun t ht ↦ ?_⟩
  have hpow : (t / S) ^ m = C₂ * t ^ m := by
    rw [div_eq_mul_inv, Real.mul_rpow ht (inv_nonneg.mpr hS_pos.le)]; dsimp [S]
    rw [← Real.rpow_neg hC₂.le, neg_neg, ← Real.rpow_mul hC₂.le,
      one_div_mul_cancel hm.ne', Real.rpow_one, mul_comm]
  rw [hpow]; by_cases htu : t < u₀
  · have htm : t ^ m ≤ u₀ ^ m := Real.rpow_le_rpow ht htu.le hm.le
    have h1 : 1 ≤ c * Real.exp (- (C₂ * t ^ m)) := by
      dsimp [c]; rw [mul_assoc, ← Real.exp_add]
      exact one_le_mul_of_one_le_of_one_le (le_max_left 1 K)
        (Real.one_le_exp (by nlinarith [hC₂.le]))
    exact ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h1)
  · push Not at htu; refine (htail t htu).trans (ENNReal.ofReal_le_ofReal ?_); rw [neg_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_right 1 K).trans (le_mul_of_one_le_right
      (lt_of_lt_of_le hK (le_max_right 1 K)).le hexp0)) (Real.exp_nonneg _)
private lemma gamma_rpow_inv_le_mul_rpow {m r : ℝ} (hm : 0 < m) (hr : 1 ≤ r) :
    (Real.Gamma (r / m + 1)) ^ (1 / r) ≤
      ((1 / m + 1) ^ (1 / m) * (1 / m + 1) * Real.exp 1) * r ^ (1 / m) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr; set x : ℝ := r / m; have hx : 0 < x := div_pos hr0 hm
  let n : ℕ := Nat.ceil x; have hn_pos : 1 ≤ n := Nat.ceil_pos.mpr hx
  have h1 : Real.Gamma (x + 1) ≤ Real.Gamma ((n : ℝ) + 1) :=
    ProbabilityTheory.gamma_le_gamma_of_one_le (by linarith) (by linarith [Nat.le_ceil x])
      (by linarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn_pos])
  have h2 : Real.Gamma ((n : ℝ) + 1) ≤ (x + 1) ^ (x + 1) := by
    rw [Real.Gamma_nat_eq_factorial n]; have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.factorial_le_pow n
    have hn_le : (n : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx.le).le
    exact (hfac.trans (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (Nat.cast_nonneg n))).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hn_le)
  have hx1_pos : 0 < x + 1 := by linarith
  have h3 : (Real.Gamma (x + 1)) ^ (1 / r) ≤ (x + 1) ^ (1 / m) * (x + 1) ^ (1 / r) := by
    refine (Real.rpow_le_rpow (Real.Gamma_pos_of_pos hx1_pos).le (h1.trans h2)
      (one_div_pos.mpr hr0).le).trans_eq ?_
    rw [← Real.rpow_mul hx1_pos.le, show (x + 1) * (1 / r) = 1 / m + 1 / r by
      dsimp [x]; field_simp [hr0.ne', hm.ne'], Real.rpow_add hx1_pos]
  set B : ℝ := 1 / m + 1; have hB1 : 1 ≤ B := by dsimp [B]; linarith [one_div_pos.mpr hm]
  have hxB : x + 1 ≤ B * r := by
    dsimp [x, B]; nlinarith [hr, one_div_pos.mpr hm, show r / m = (1 / m) * r by ring]
  have hf1 : (x + 1) ^ (1 / m) ≤ B ^ (1 / m) * r ^ (1 / m) :=
    (Real.rpow_le_rpow hx1_pos.le hxB (one_div_pos.mpr hm).le).trans_eq
      (Real.mul_rpow (zero_le_one.trans hB1) hr0.le)
  have hrr : r ^ (1 / r) ≤ Real.exp 1 :=
    (Real.rpow_le_rpow (y := Real.exp r) hr0.le (by linarith [Real.add_one_le_exp r])
      (one_div_pos.mpr hr0).le).trans_eq (by rw [← Real.exp_mul, mul_one_div_cancel hr0.ne'])
  have hf2 : (x + 1) ^ (1 / r) ≤ B * Real.exp 1 :=
    ((Real.rpow_le_rpow hx1_pos.le hxB (one_div_pos.mpr hr0).le).trans_eq
      (Real.mul_rpow (zero_le_one.trans hB1) hr0.le)).trans
      ((mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB1 (div_le_one_of_le₀ hr hr0.le))
        hrr (Real.rpow_nonneg hr0.le _) (by positivity)).trans_eq (by rw [Real.rpow_one]))
  exact h3.trans ((mul_le_mul hf1 hf2 (Real.rpow_nonneg hx1_pos.le _) (by positivity)).trans_eq
    (by ring))
/-- Inverse direction from `HasSubWeibullTail`: polynomial $O(r^{1/m})$ moment growth for `r ≥ 1`.
-/
theorem exists_eLpNorm_rpow_le_of_hasSubWeibullTail {ξ : Ω → ℝ} {P : Measure Ω}
    {c S m : ℝ} (hξ : AEStronglyMeasurable ξ P)
    (hsw : ProbabilityTheory.HasSubWeibullTail ξ P c S m) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 1 ≤ r →
      eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m)) := by
  have hsw' := hsw; rw [ProbabilityTheory.hasSubWeibullTail_iff] at hsw'
  obtain ⟨hc, hS, hm, _⟩ := hsw'; set G : ℝ := (1 / m + 1) ^ (1 / m) * (1 / m + 1) * Real.exp 1
  refine ⟨max 1 c * S * G, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hlint := hsw.lintegral_abs_rpow_le hξ.aemeasurable hr0
  have heq : (∫⁻ ω, ‖ξ ω‖ₑ ^ r ∂P) = ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ r) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hξ, ENNReal.toReal_ofReal hr0.le, heq]
  refine (ENNReal.rpow_le_rpow hlint (one_div_pos.mpr hr0).le).trans ?_
  have hGpos : 0 < Real.Gamma (r / m + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.ofReal_rpow_of_nonneg
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hS r)) hGpos).le (one_div_pos.mpr hr0).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (mul_pos hc (Real.rpow_pos_of_pos hS r)).le hGpos.le,
    Real.mul_rpow hc.le (Real.rpow_pos_of_pos hS r).le,
    ← Real.rpow_mul hS.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hc_le : c ^ (1 / r) ≤ max 1 c :=
    (Real.rpow_le_rpow hc.le (le_max_right 1 c) (one_div_pos.mpr hr0).le).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 c)
        (div_le_one_of_le₀ hr hr0.le)).trans_eq (Real.rpow_one _))
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc_le hS.le) (gamma_rpow_inv_le_mul_rpow hm hr)
    (Real.rpow_nonneg hGpos.le _) (by positivity)).trans_eq (by ring)
/-- Inverse conclusion for stretched-exponential tails: `P(|ξ| > u) ≤ exp (- C₂ * u ^ m)` for
`u ≥ 1` implies polynomial moment growth `eLpNorm ξ r P ≤ C₁ * r ^ (1 / m)` for `r ≥ 1`. -/
theorem exists_eLpNorm_rpow_le_of_weibull_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {m C₂ : ℝ} (hξ : AEStronglyMeasurable ξ P) (hm : 0 < m) (hC₂ : 0 < C₂)
    (htail : ∀ u : ℝ, 1 ≤ u → P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 1 ≤ r →
      eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m)) :=
  exists_eLpNorm_rpow_le_of_hasSubWeibullTail hξ
    (hasSubWeibullTail_of_tail_rpow_le (P := P) (u₀ := 1) (K := 1)
      zero_le_one zero_lt_one hC₂ hm (fun u hu ↦ by simpa [one_mul, neg_mul] using htail u hu))
/-- Real-valued `lpNorm` form of `exists_eLpNorm_rpow_le_of_weibull_tail`. -/
theorem exists_lpNorm_rpow_le_of_weibull_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {m C₂ : ℝ} (hξ : AEStronglyMeasurable ξ P) (hm : 0 < m) (hC₂ : 0 < C₂)
    (htail : ∀ u : ℝ, 1 ≤ u → P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 1 ≤ r → lpNorm ξ (ENNReal.ofReal r) P ≤ C₁ * r ^ (1 / m) := by
  obtain ⟨C₁, hC₁, hmom⟩ := exists_eLpNorm_rpow_le_of_weibull_tail hξ hm hC₂ htail
  refine ⟨C₁, hC₁, fun r hr ↦ ?_⟩; change (eLpNorm ξ (ENNReal.ofReal r) P).toReal ≤ _
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hC₁.le (Real.rpow_nonneg (zero_le_one.trans hr) _)) (hmom r hr)
private lemma memGrandLebesgueReal_rpow_of_eLpNorm_le {ξ : Ω → ℝ} {P : Measure Ω}
    {a m C₁ : ℝ} (hξ : AEStronglyMeasurable ξ P) (ha : 1 ≤ a) (hC₁ : 0 < C₁)
    (hmom : ∀ r : ℝ, 1 ≤ r → eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤ ξ P := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha; rw [memGrandLebesgueReal_iff]
  refine ⟨hξ, lt_of_le_of_lt (b := ENNReal.ofReal C₁) ?_ ENNReal.ofReal_lt_top⟩
  rw [eGrandLebesgueNormReal_le_iff ξ P (ENNReal.ofReal C₁) fun r har _ ↦
    Real.rpow_pos_of_pos (ha0.trans har) _]
  exact fun r har _ ↦ (ENNReal.ofReal_mul hC₁.le).symm ▸ hmom r (ha.trans har.le)
/-- Complete characterization of `MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤ ξ P` (`1 ≤ a`,
`0 < m`) on a probability space via prefactor and threshold Weibull tails. -/
theorem memGrandLebesgueReal_rpow_iff_weibull_tail {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {a m : ℝ} (hξ : AEStronglyMeasurable ξ P) (ha : 1 ≤ a) (hm : 0 < m) :
    (MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤ ξ P ↔
      ∃ K : ℝ, 0 < K ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u →
        P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (K * Real.exp (- C₂ * u ^ m))) ∧
    (MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤ ξ P ↔
      ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, u₀ ≤ u →
        P {ω | u < |ξ ω|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m))) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h_mom_of_mem : MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤ ξ P →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, a < r →
        eLpNorm ξ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m)) := fun hmem ↦ by
    set C₁ : ℝ := (eGrandLebesgueNormReal (fun r ↦ r ^ (1 / m)) a ⊤ ξ P).toReal + 1
    have hC₁ : 0 < C₁ := by positivity
    refine ⟨C₁, hC₁, fun r har ↦ ?_⟩
    have hrm : 0 < r ^ (1 / m) := Real.rpow_pos_of_pos (ha0.trans har) _
    have hle := eLpNorm_le_mul_eGrandLebesgueNorm (ξ := ξ) (P := P)
      (ψ := fun q ↦ ENNReal.ofReal (q ^ (1 / m))) har (EReal.coe_lt_top r)
      (ENNReal.ofReal_pos.mpr hrm).ne' ENNReal.ofReal_ne_top
    refine hle.trans ?_; rw [ENNReal.ofReal_mul hC₁.le]; refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_toReal hmem.2.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C₁, eGrandLebesgueNormReal]; linarith)
  refine ⟨⟨fun hmem ↦ ?_, fun ⟨K, hK, C₂, hC₂, htail⟩ ↦ ?_⟩,
    ⟨fun hmem ↦ ?_, fun ⟨u₀, hu₀, C₂, hC₂, htail⟩ ↦ ?_⟩⟩
  · obtain ⟨C₁, hC₁, hmom⟩ := h_mom_of_mem hmem; obtain ⟨C₂, hC₂, htail⟩ :=
      exists_prefactor_weibull_tail_of_eLpNorm_rpow_le (P := P) ha0.le hm hC₁ hmom
    exact ⟨Real.exp a, Real.exp_pos a, C₂, hC₂, htail⟩
  · obtain ⟨C₁, hC₁, hmom⟩ := exists_eLpNorm_rpow_le_of_hasSubWeibullTail hξ
      (hasSubWeibullTail_of_tail_rpow_le (P := P) le_rfl hK hC₂ hm htail)
    exact memGrandLebesgueReal_rpow_of_eLpNorm_le hξ ha hC₁ hmom
  · obtain ⟨C₁, hC₁, hmom⟩ := h_mom_of_mem hmem
    exact exists_threshold_weibull_tail_of_eLpNorm_rpow_le ha0.le hm hC₁ hmom
  · obtain ⟨C₁, hC₁, hmom⟩ := exists_eLpNorm_rpow_le_of_hasSubWeibullTail hξ
      (hasSubWeibullTail_of_tail_rpow_le (P := P) (zero_le_one.trans hu₀) zero_lt_one hC₂ hm
        fun u hu ↦ by simpa [one_mul] using htail u hu)
    exact memGrandLebesgueReal_rpow_of_eLpNorm_le hξ ha hC₁ hmom

/-! ### 4. Counterexamples and non-degenerate Weibull witnesses -/

/-- Counterexample on any probability space `(Ω, P)`: `ζ ≡ 2` satisfies
`eLpNorm ζ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (2 * r ^ (1 / m))` for every `r ≥ 1`, yet no
`C₂ > 0` satisfies `P(|ζ| > u) ≤ exp (- C₂ * u ^ m)` for all `u ≥ 1`. -/
theorem not_prefactor_free_weibull_tail_of_eLpNorm_rpow_le
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℝ} (hm : 0 < m) :
    let ζ : Ω → ℝ := fun _ ↦ 2; AEStronglyMeasurable ζ P ∧
    (∀ r : ℝ, 1 ≤ r → eLpNorm ζ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (2 * r ^ (1 / m))) ∧
    ¬ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 1 ≤ u →
      P {ω | u < |ζ ω|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m)) := by
  dsimp only; refine ⟨aestronglyMeasurable_const, fun r hr ↦ ?_, ?_⟩
  · rw [eLpNorm_const_two_eq P (zero_lt_one.trans_le hr)]; exact ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right zero_le_two (Real.one_le_rpow hr (one_div_pos.mpr hm).le))
  · rintro ⟨C₂, hC₂, htail⟩; have h1 := htail 1 le_rfl
    rw [show {ω : Ω | (1 : ℝ) < |(2 : ℝ)|} = Set.univ by ext ω; simp,
      measure_univ, Real.one_rpow, mul_one] at h1
    exact not_le_of_gt
      (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC₂))) h1
/-- Non-degenerate continuous witness: on `(ℝ, weibullMeasure m K)` (`0 < m`, `0 < K`), `id`
belongs to `MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤` for every `a ≥ 1`. -/
theorem memGrandLebesgueReal_id_weibullMeasure {a m K : ℝ} (ha : 1 ≤ a) (hm : 0 < m) (hK : 0 < K) :
    MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) a ⊤ (id : ℝ → ℝ)
      (TauCeti.Probability.weibullMeasure m K) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure m K) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hm hK
  obtain ⟨C₁, hC₁, hmom⟩ := exists_eLpNorm_rpow_le_of_hasSubWeibullTail
    measurable_id.aestronglyMeasurable
    (ProbabilityTheory.hasSubWeibullTail_id_weibullMeasure hm hK).1
  exact memGrandLebesgueReal_rpow_of_eLpNorm_le measurable_id.aestronglyMeasurable ha hC₁ hmom
/-- Non-constant continuous counterexample on `(ℝ, weibullMeasure m 1)`: the unbounded shifted
Weibull variable `ζ(y) = 2 + |y|` belongs to `G(r ↦ r^{1/m})_{1, ∞}`, yet fails the prefactor-free
bound `P(|ζ| > u) ≤ exp (- C₂ * u ^ m)` at `u = 3 / 2 ≥ 1`. -/
theorem not_prefactor_free_weibull_tail_add_const_weibullMeasure {m : ℝ} (hm : 0 < m) :
    let P := TauCeti.Probability.weibullMeasure m 1; let ζ : ℝ → ℝ := fun y ↦ 2 + |y|
    IsProbabilityMeasure P ∧ Set.InjOn ζ (Set.Ici (0 : ℝ)) ∧
    MemGrandLebesgueReal (fun r ↦ r ^ (1 / m)) 1 ⊤ ζ P ∧
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 1 ≤ r →
      eLpNorm ζ (ENNReal.ofReal r) P ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) ∧
    ¬ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 1 ≤ u →
      P {y | u < |ζ y|} ≤ ENNReal.ofReal (Real.exp (- C₂ * u ^ m)) := by
  dsimp only; let P := TauCeti.Probability.weibullMeasure m 1
  have hprob : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hm zero_lt_one
  have hinj : Set.InjOn (fun y : ℝ ↦ 2 + |y|) (Set.Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
    simp only [Set.mem_Ici] at hx hy; dsimp only at hxy
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at hxy; linarith
  obtain ⟨C₁, hC₁, hmom_id⟩ := exists_eLpNorm_rpow_le_of_hasSubWeibullTail
    measurable_id.aestronglyMeasurable
    (ProbabilityTheory.hasSubWeibullTail_id_weibullMeasure hm zero_lt_one).1
  have hmeas_ζ : AEStronglyMeasurable (fun y : ℝ ↦ 2 + |y|) P :=
    (continuous_const.add continuous_abs).measurable.aestronglyMeasurable
  have hmom_ζ : ∀ r : ℝ, 1 ≤ r → eLpNorm (fun y : ℝ ↦ 2 + |y|) (ENNReal.ofReal r) P ≤
      ENNReal.ofReal ((2 + C₁) * r ^ (1 / m)) := fun r hr ↦ by
    have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr
    have hadd := eLpNorm_add_le (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun y : ℝ ↦ |y|) (μ := P) hr1
    have h2 := (not_prefactor_free_weibull_tail_of_eLpNorm_rpow_le P hm).2.1 r hr
    have hae : ∀ᵐ y ∂P, ‖|y|‖ₑ = ‖(id : ℝ → ℝ) y‖ₑ :=
      ae_of_all P fun y ↦ by simp [Real.eNorm_eq_ofReal_abs]
    have hid := (eLpNorm_mono_eNorm_ae continuous_abs.measurable.aestronglyMeasurable
      (hae.mono fun _ h ↦ h.le)).trans (hmom_id r hr)
    refine hadd.trans ((add_le_add h2 hid).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  refine ⟨hprob, hinj, memGrandLebesgueReal_rpow_of_eLpNorm_le hmeas_ζ le_rfl (by positivity)
    hmom_ζ, ⟨2 + C₁, by positivity, hmom_ζ⟩, ?_⟩
  rintro ⟨C₂, hC₂, htail⟩; have h32 := htail (3 / 2) (by norm_num)
  have heq : {y : ℝ | (3 / 2 : ℝ) < |(2 : ℝ) + abs y|} = Set.univ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [abs_of_pos (by positivity)]; linarith [abs_nonneg y]
  change P {y : ℝ | (3 / 2 : ℝ) < |(2 : ℝ) + abs y|} ≤ _ at h32; rw [heq, measure_univ] at h32
  have hp : 0 < (3 / 2 : ℝ) ^ m := Real.rpow_pos_of_pos (by norm_num) m
  exact not_le_of_gt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) h32
end WeibullMomentEquivalence

end Papers.arxiv_2110_03430
end

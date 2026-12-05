module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01777.Defs
public import Papers.arxiv_2107_01777.RelativeGuarantees
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic

/-!
# Lipschitz Constants and Concrete Excess-Risk Bounds for Common CMMs

Formalization of Appendix B.1 (`app:lipschitz_constants`) of Singh and Khim, *Optimal Binary
Classification Beyond Accuracy* (`arXiv:2107.01777`): weighted accuracy (including a realized
`Uniform(Bool)` counterexample to the claimed constant $\max\{w, 1 - w\}$ and the sharp repair
$L_M = 1$), the multiplicative Chernoff lower-tail bound on the empirical positive rate $\hat P$,
and local Lipschitz constants and finite-sample excess-risk bounds for Recall and $F_\beta$ scores.

## Main declarations

- `weightedAccuracy`, `weightedAccuracy_isCMM`, `weightedAccuracy_lipschitz_counterexample`,
  `weightedAccuracy_lipschitz_one`, `weightedAccuracy_error_decomposition`,
  `weightedAccuracy_bayes_error_decomposition`: weighted accuracy, realized counterexample to
  `L_M = max w (1 - w)`, sharp `1`-Lipschitz constant, and excess-risk bounds.
- `empiricalPosRate_chernoff_lower_compl`, `empiricalPosRate_chernoff_lower`: multiplicative
  Chernoff lower-tail bound $\mathbb{P}[\hat P \ge P/2] \ge 1 - e^{-nP/8}$ via
  `ProbabilityTheory.iIndepFun.measureReal_sum_le_one_sub_mul_le_exp`.
- `recallMeasure`, `recallMeasure_isCMM`, `recallMeasure_lipschitz_on_posRate`,
  `recall_error_decomposition`, `recall_bayes_error_decomposition`: Recall CMM, local
  `2 / P`-Lipschitzness on `{C | P / 2 ≤ C.tp + C.fn}`, and high-probability excess-risk bounds.
- `fBetaMeasure`, `fBetaMeasure_isCMM`, `fBetaMeasure_lipschitz_on_posRate_sharp`,
  `fBetaMeasure_lipschitz_on_posRate`, `fBeta_error_decomposition`,
  `fBeta_bayes_error_decomposition`: $F_\beta$ CMM, sharp local Lipschitz constant
  `2 * (1 + β ^ 2) / (β ^ 2 * P)` (implying `(2 * (1 + β ^ 2) / P) * max (β⁻¹²) (β⁻¹⁴)`), and
  high-probability excess-risk bounds.

## Source correspondence

- `weightedAccuracy`, `weightedAccuracy_lipschitz_counterexample`,
  `weightedAccuracy_lipschitz_one`: `appendix.tex` Example 26 (Weighted Accuracy).
- `empiricalPosRate_chernoff_lower`: `appendix.tex` Section B.1 (multiplicative Chernoff bound on
  $\hat P$).
- `recallMeasure`, `recallMeasure_lipschitz_on_posRate`, `recall_error_decomposition`:
  `appendix.tex` Example 27 (`ex:recall_lipschitz`).
- `fBetaMeasure`, `fBetaMeasure_lipschitz_on_posRate_sharp`, `fBetaMeasure_lipschitz_on_posRate`,
  `fBeta_error_decomposition`: `appendix.tex` Example 28 (`ex:f_beta_lipschitz`).

## Formalization Notes

- In `appendix.tex` Section B.1 (Weighted Accuracy), the claimed $\ell_\infty$-Lipschitz constant
  $L_M = \max\{w, 1 - w\}$ for $M(C) = (1 - w)\,\mathrm{TP} + w\,\mathrm{TN}$ with $w \in (0, 1)$
  fails for every $w \in (0, 1)$ on the confusion matrices realized by the all-correct and
  all-incorrect deterministic classifiers on `Uniform(Bool)` with $\eta(b) = 1_{b = \mathrm{true}}$
  (`weightedAccuracy_lipschitz_counterexample`), where
  $|M(C_1) - M(C_2)| = 1/2 = \|C_1 - C_2\|_\infty$.
  The sharp $\ell_\infty$-Lipschitz constant is $L_M = 1$ (`weightedAccuracy_lipschitz_one`).
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-! ### Weighted Accuracy (Erratum and Sharp Repair) -/

section WeightedAccuracy

/-- Weighted accuracy `M(C) = (1 - w) * TP + w * TN` for weight `w ∈ [0, 1]`. -/
def weightedAccuracy (w : ℝ) (C : ConfusionMatrix) : ℝ :=
  (1 - w) * C.tp + w * C.tn

@[simp]
theorem weightedAccuracy_def (w : ℝ) (C : ConfusionMatrix) :
    weightedAccuracy w C = (1 - w) * C.tp + w * C.tn := by rfl

/-- Weighted accuracy is a valid CMM for every `w ∈ [0, 1]`. -/
theorem weightedAccuracy_isCMM {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsCMM (weightedAccuracy w) := by
  rw [isCMM_def]
  intro C ε₁ ε₂ h₁₀ _ h₂₀ _
  simp only [weightedAccuracy_def, ConfusionMatrix.correct_tp, ConfusionMatrix.correct_tn]
  have h1 : 0 ≤ (1 - w) * ε₂ := mul_nonneg (sub_nonneg.mpr hw.2) h₂₀
  have h2 : 0 ≤ w * ε₁ := mul_nonneg hw.1 h₁₀
  linarith

/-- Counterexample to the claimed `ℓ_∞`-Lipschitz constant `max w (1 - w)` for `w`-weighted
accuracy (`appendix.tex` Section B.1): for every `w ∈ (0, 1)`, the confusion matrices `C₁, C₂`
realized on `Uniform(Bool)` with `η(b) = 1{b = true}` by the all-correct and all-incorrect
classifiers satisfy `dist C₁ C₂ = 1 / 2` and
`|M C₁ - M C₂| = 1 / 2 > max w (1 - w) * dist C₁ C₂`. -/
theorem weightedAccuracy_lipschitz_counterexample {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    let PX : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨1 / 2, by norm_num⟩
    let η : Bool → ℝ := fun b => if b then 1 else 0
    let hη : Measurable η := Measurable.of_discrete
    let hηI : ∀ b : Bool, η b ∈ Set.Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [η]
    ∃ s₁ s₂ : StochasticClassifier Bool,
      let C₁ := confusionMatrixOf PX η hη hηI s₁
      let C₂ := confusionMatrixOf PX η hη hηI s₂
      dist C₁ C₂ = 1 / 2 ∧
      |weightedAccuracy w C₁ - weightedAccuracy w C₂| = dist C₁ C₂ ∧
      max w (1 - w) * dist C₁ C₂ < |weightedAccuracy w C₁ - weightedAccuracy w C₂| := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let PX : Measure Bool := ProbabilityTheory.bernoulliMeasure (true : Bool) false p
  let η : Bool → ℝ := fun b => if b then 1 else 0
  let hη : Measurable η := Measurable.of_discrete
  let hηI : ∀ b : Bool, η b ∈ Set.Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [η]
  let s₁ : StochasticClassifier Bool :=
    ⟨fun b => if b then 1 else 0, Measurable.of_discrete, fun b => by cases b <;> simp⟩
  let s₂ : StochasticClassifier Bool :=
    ⟨fun b => if b then 0 else 1, Measurable.of_discrete, fun b => by cases b <;> simp⟩
  refine ⟨s₁, s₂, ?_⟩
  let C₁ := confusionMatrixOf PX η hη hηI s₁
  let C₂ := confusionMatrixOf PX η hη hηI s₂
  have hC₁_tn : C₁.tn = 1 / 2 := by
    simp only [C₁, confusionMatrixOf_tn, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₁,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₁_fp : C₁.fp = 0 := by
    simp only [C₁, confusionMatrixOf_fp, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₁,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₁_fn : C₁.fn = 0 := by
    simp only [C₁, confusionMatrixOf_fn, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₁,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₁_tp : C₁.tp = 1 / 2 := by
    simp only [C₁, confusionMatrixOf_tp, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₁,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₂_tn : C₂.tn = 0 := by
    simp only [C₂, confusionMatrixOf_tn, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₂,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₂_fp : C₂.fp = 1 / 2 := by
    simp only [C₂, confusionMatrixOf_fp, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₂,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₂_fn : C₂.fn = 1 / 2 := by
    simp only [C₂, confusionMatrixOf_fn, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₂,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hC₂_tp : C₂.tp = 0 := by
    simp only [C₂, confusionMatrixOf_tp, PX, ProbabilityTheory.integral_bernoulliMeasure, η, s₂,
      StochasticClassifier.coe_mk, p]
    norm_num
  have hdist : dist C₁ C₂ = 1 / 2 := by
    rw [ConfusionMatrix.dist_eq_max, hC₁_tn, hC₁_fp, hC₁_fn, hC₁_tp, hC₂_tn, hC₂_fp, hC₂_fn, hC₂_tp]
    norm_num
  have hdiff : |weightedAccuracy w C₁ - weightedAccuracy w C₂| = 1 / 2 := by
    simp only [weightedAccuracy_def, hC₁_tp, hC₁_tn, hC₂_tp, hC₂_tn]
    have hval : (1 - w) * (1 / 2) + w * (1 / 2) - ((1 - w) * 0 + w * 0) = 1 / 2 := by ring
    rw [hval]
    norm_num
  have hmax_lt : max w (1 - w) < 1 := max_lt hw.2 (by linarith [hw.1])
  refine ⟨hdist, by rw [hdiff, hdist], ?_⟩
  rw [hdiff, hdist]
  linarith

/-- Sharp repair for weighted accuracy (`appendix.tex` Section B.1): for every `w ∈ [0, 1]`,
`weightedAccuracy w` is `1`-Lipschitz with respect to `dist` on `ConfusionMatrix`. -/
theorem weightedAccuracy_lipschitz_one {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (C₁ C₂ : ConfusionMatrix) :
    |weightedAccuracy w C₁ - weightedAccuracy w C₂| ≤ 1 * dist C₁ C₂ := by
  have hd : dist C₁ C₂ ≤ dist C₁ C₂ := le_rfl
  rw [ConfusionMatrix.dist_le_iff dist_nonneg] at hd
  rw [weightedAccuracy_def, weightedAccuracy_def]
  have hsplit : ((1 - w) * C₁.tp + w * C₁.tn) - ((1 - w) * C₂.tp + w * C₂.tn) =
      (1 - w) * (C₁.tp - C₂.tp) + w * (C₁.tn - C₂.tn) := by ring
  rw [hsplit]
  calc
    |(1 - w) * (C₁.tp - C₂.tp) + w * (C₁.tn - C₂.tn)|
        ≤ |(1 - w) * (C₁.tp - C₂.tp)| + |w * (C₁.tn - C₂.tn)| := abs_add_le _ _
    _ = (1 - w) * |C₁.tp - C₂.tp| + w * |C₁.tn - C₂.tn| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
    _ ≤ (1 - w) * dist C₁ C₂ + w * dist C₁ C₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hd.2.2.2 (sub_nonneg.mpr hw.2))
            (mul_le_mul_of_nonneg_left hd.1 hw.1)
    _ = 1 * dist C₁ C₂ := by ring

/-- High-probability excess-risk decomposition for `w`-weighted accuracy (`L_M = 1`). -/
theorem weightedAccuracy_error_decomposition {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ w : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      weightedAccuracy w (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        weightedAccuracy w (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    1 - δ ≤ (sampleMeasure PXY n).real
      { ω | weightedAccuracy w
              (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
            weightedAccuracy w (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          1 * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
            2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } :=
  cmm_error_decomposition PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    (weightedAccuracy w) 1 zero_le_one (weightedAccuracy_lipschitz_one hw)
    pStar tStar hpStar htStar pHat tHat hpHat htHat hemp_opt hmargin

/-- Full Bayes-optimal excess-risk decomposition for `w`-weighted accuracy (`L_M = 1`) over all
stochastic classifiers `s : StochasticClassifier X`. -/
theorem weightedAccuracy_bayes_error_decomposition {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ w : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (hpop_opt : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      weightedAccuracy w (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht η hη)) ≤
        weightedAccuracy w
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)))
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      weightedAccuracy w (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        weightedAccuracy w (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    1 - δ ≤ (sampleMeasure PXY n).real
      { ω | ∀ s : StochasticClassifier X,
          weightedAccuracy w (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) -
            weightedAccuracy w (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          1 * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
            2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } :=
  cmm_bayes_error_decomposition PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    (weightedAccuracy w) (weightedAccuracy_isCMM hw) 1 zero_le_one
    (weightedAccuracy_lipschitz_one hw) pStar tStar hpStar htStar hpop_opt pHat tHat hpHat htHat
    hemp_opt hmargin

end WeightedAccuracy

/-! ### Multiplicative Chernoff Lower Tail on the Empirical Positive Rate -/

section EmpiricalPosRateChernoff

variable {X : Type*} [MeasurableSpace X]

/-- Upper bound on the failure probability `P[P̂ < P / 2] ≤ exp(-n * P / 8)` via
`ProbabilityTheory.iIndepFun.measureReal_sum_le_one_sub_mul_le_exp`. -/
theorem empiricalPosRate_chernoff_lower_compl (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (n : ℕ) (hn : 0 < n) :
    let P := ∫ x, η x ∂(PXY.map Prod.fst)
    (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ≤
      Real.exp (-(n : ℝ) * P / 8) := by
  intro P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let lbl : (X × Bool) × ℝ → ℝ := fun q => if q.1.2 then 1 else 0
  have hlbl_meas : Measurable lbl :=
    Measurable.ite ((measurable_snd.comp measurable_fst) (measurableSet_singleton true))
      measurable_const measurable_const
  let Y : Fin n → (Fin n → (X × Bool) × ℝ) → ℝ := fun i ω => lbl (ω i)
  have hindep : ProbabilityTheory.iIndepFun Y (sampleMeasure PXY n) := by
    rw [sampleMeasure_def]
    exact (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => PXY.prod uniformIcc)
      (X := fun _ q => lbl q) (fun _ => hlbl_meas.aemeasurable))
  have hY_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      AEMeasurable (Y i) (sampleMeasure PXY n) := fun i _ =>
    (hlbl_meas.comp (measurable_pi_apply i)).aemeasurable
  have hY_01 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂(sampleMeasure PXY n), Y i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ =>
    ae_of_all _ fun ω => by dsimp only [Y, lbl]; split_ifs <;> norm_num
  have hY_int : ∀ i : Fin n, ∫ ω, Y i ω ∂(sampleMeasure PXY n) = P := fun i => by
    have hmp := measurePreserving_eval (fun _ : Fin n => PXY.prod uniformIcc) i
    have h1 : ∫ ω, Y i ω ∂(sampleMeasure PXY n) = ∫ q, lbl q ∂(PXY.prod uniformIcc) := by
      have hmap : ∫ q, lbl q ∂((Measure.pi fun _ : Fin n => PXY.prod uniformIcc).map
          (Function.eval i)) = ∫ ω, lbl (ω i) ∂(Measure.pi fun _ : Fin n => PXY.prod uniformIcc) :=
        integral_map (measurable_pi_apply i).aemeasurable hlbl_meas.aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      rw [sampleMeasure_def]
      exact hmap.symm
    have h2 : ∫ q, lbl q ∂(PXY.prod uniformIcc) =
        ∫ p : X × Bool, (if p.2 then (1 : ℝ) else 0) ∂PXY := by
      have hint : Integrable lbl (PXY.prod uniformIcc) :=
        Integrable.of_mem_Icc 0 1 hlbl_meas.aemeasurable
          (ae_of_all _ fun q => by dsimp only [lbl]; split_ifs <;> norm_num)
      rw [integral_prod _ hint]
      dsimp only [lbl]
      congr 1; funext x
      rw [integral_const (if x.2 then (1 : ℝ) else 0), probReal_univ, one_smul]
    have h3 : ∫ p : X × Bool, (if p.2 then (1 : ℝ) else 0) ∂PXY = P := by
      have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
      have hU := (confusionMatrixOf_eq_joint PXY η hη hηI hreg
        (StochasticClassifier.const 1 h1I)).2.2.2
      have htp : (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
          (StochasticClassifier.const 1 h1I)).tp = P := by
        simp [P, StochasticClassifier.const_apply]
      rw [← htp, hU]
      simp [StochasticClassifier.const_apply]
    rw [h1, h2, h3]
  have hchern := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (δ := (1 / 2 : ℝ)) hY_meas hY_01 (by norm_num)
  have hsum_mean : (∑ i ∈ (Finset.univ : Finset (Fin n)),
      ∫ ω, Y i ω ∂(sampleMeasure PXY n)) = (n : ℝ) * P := by
    simp [hY_int]
  rw [hsum_mean] at hchern
  have hsub : { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ⊆
      { ω | ∑ i ∈ (Finset.univ : Finset (Fin n)), Y i ω ≤ (1 - 1 / 2) * ((n : ℝ) * P) } := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, empiricalPosRate_def] at hω ⊢
    have hmul : ∑ i : Fin n, Y i ω < (n : ℝ) * (P / 2) := by
      rwa [inv_mul_lt_iff₀ hn_pos] at hω
    linarith
  refine (measureReal_mono hsub).trans (hchern.trans_eq ?_)
  congr 1; ring

/-- Multiplicative Chernoff lower-tail bound (`appendix.tex` Section B.1): with probability at
least `1 - exp(-n * P / 8)` under `sampleMeasure PXY n`, the empirical positive rate `P̂` satisfies
`P / 2 ≤ P̂`. -/
theorem empiricalPosRate_chernoff_lower (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (n : ℕ) (hn : 0 < n) :
    let P := ∫ x, η x ∂(PXY.map Prod.fst)
    1 - Real.exp (-(n : ℝ) * P / 8) ≤
      (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω } := by
  intro P
  have hmeas : MeasurableSet { ω : Fin n → (X × Bool) × ℝ | P / 2 ≤ empiricalPosRate n hn ω } :=
    (measurable_empiricalPosRate n hn) measurableSet_Ici
  have hcompl : (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ≤
      Real.exp (-(n : ℝ) * P / 8) :=
    empiricalPosRate_chernoff_lower_compl PXY η hη hηI hreg n hn
  rw [measureReal_compl hmeas, probReal_univ] at hcompl
  linarith

end EmpiricalPosRateChernoff

/-! ### Recall -/

section Recall

/-- Recall performance measure `TP / (TP + FN)` on confusion matrices (taking `0` when
`TP + FN = 0` via real division). -/
noncomputable def recallMeasure (C : ConfusionMatrix) : ℝ :=
  C.tp / (C.tp + C.fn)

@[simp]
theorem recallMeasure_def (C : ConfusionMatrix) :
    recallMeasure C = C.tp / (C.tp + C.fn) := by rfl

/-- Recall is a valid CMM on all confusion matrices. -/
theorem recallMeasure_isCMM : IsCMM recallMeasure := by
  rw [isCMM_def]
  intro C ε₁ ε₂ _ _ h₂₀ _
  simp only [recallMeasure_def, ConfusionMatrix.correct_tp, ConfusionMatrix.correct_fn]
  have hden : C.tp + ε₂ + (C.fn - ε₂) = C.tp + C.fn := by ring
  rw [hden]
  exact div_le_div_of_nonneg_right (by linarith) (add_nonneg C.tp_nonneg C.fn_nonneg)

/-- Local Lipschitz constant `2 / P` for Recall over confusion matrices with positive rate at least
`P / 2` (`ex:recall_lipschitz` in `appendix.tex`). -/
theorem recallMeasure_lipschitz_on_posRate {P : ℝ} (hP : 0 < P) {C₁ C₂ : ConfusionMatrix}
    (h₁ : P / 2 ≤ C₁.tp + C₁.fn) (h₂ : P / 2 ≤ C₂.tp + C₂.fn) :
    |recallMeasure C₁ - recallMeasure C₂| ≤ (2 / P) * dist C₁ C₂ := by
  have hd : dist C₁ C₂ ≤ dist C₁ C₂ := le_rfl
  rw [ConfusionMatrix.dist_le_iff dist_nonneg] at hd
  have hp₁ : 0 < C₁.tp + C₁.fn := lt_of_lt_of_le (half_pos hP) h₁
  have hp₂ : 0 < C₂.tp + C₂.fn := lt_of_lt_of_le (half_pos hP) h₂
  rw [recallMeasure_def, recallMeasure_def, div_sub_div _ _ hp₁.ne' hp₂.ne', abs_div,
    abs_of_pos (mul_pos hp₁ hp₂)]
  have hnum : C₁.tp * (C₂.tp + C₂.fn) - (C₁.tp + C₁.fn) * C₂.tp =
      (C₁.tp - C₂.tp) * C₂.fn + C₂.tp * (C₂.fn - C₁.fn) := by ring
  have hnum_le : |C₁.tp * (C₂.tp + C₂.fn) - (C₁.tp + C₁.fn) * C₂.tp| ≤
      dist C₁ C₂ * (C₂.tp + C₂.fn) := by
    rw [hnum]
    calc
      |(C₁.tp - C₂.tp) * C₂.fn + C₂.tp * (C₂.fn - C₁.fn)|
          ≤ |(C₁.tp - C₂.tp) * C₂.fn| + |C₂.tp * (C₂.fn - C₁.fn)| := abs_add_le _ _
      _ = |C₁.tp - C₂.tp| * C₂.fn + C₂.tp * |C₁.fn - C₂.fn| := by
            rw [abs_mul, abs_mul, abs_of_nonneg C₂.fn_nonneg, abs_of_nonneg C₂.tp_nonneg,
              abs_sub_comm C₂.fn C₁.fn]
      _ ≤ dist C₁ C₂ * C₂.fn + C₂.tp * dist C₁ C₂ :=
            add_le_add (mul_le_mul_of_nonneg_right hd.2.2.2 C₂.fn_nonneg)
              (mul_le_mul_of_nonneg_left hd.2.2.1 C₂.tp_nonneg)
      _ = dist C₁ C₂ * (C₂.tp + C₂.fn) := by ring
  calc
    |C₁.tp * (C₂.tp + C₂.fn) - (C₁.tp + C₁.fn) * C₂.tp| / ((C₁.tp + C₁.fn) * (C₂.tp + C₂.fn))
        ≤ (dist C₁ C₂ * (C₂.tp + C₂.fn)) / ((C₁.tp + C₁.fn) * (C₂.tp + C₂.fn)) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hp₁ hp₂).le
    _ = dist C₁ C₂ / (C₁.tp + C₁.fn) := mul_div_mul_right _ _ hp₂.ne'
    _ ≤ dist C₁ C₂ / (P / 2) := div_le_div_of_nonneg_left dist_nonneg (half_pos hP) h₁
    _ = (2 / P) * dist C₁ C₂ := by field_simp [hP.ne']

/-- High-probability excess-risk decomposition for Recall (`ex:recall_lipschitz`). -/
theorem recall_error_decomposition {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : 0 < ∫ x, η x ∂(PXY.map Prod.fst))
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      recallMeasure (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        recallMeasure (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    let P := ∫ x, η x ∂(PXY.map Prod.fst)
    1 - δ - Real.exp (-(n : ℝ) * P / 8) ≤ (sampleMeasure PXY n).real
      { ω | recallMeasure
              (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
            recallMeasure (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          (2 / P) * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
            2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  intro P
  have hloc := cmm_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    recallMeasure (2 / P) (by positivity) (fun M => P / 2 ≤ M.tp + M.fn)
    (fun C₁ C₂ h₁ h₂ => recallMeasure_lipschitz_on_posRate hP h₁ h₂)
    (fun s => by rw [confusionMatrixOf_tp_add_fn]; linarith)
    { ω | P / 2 ≤ empiricalPosRate n hn ω }
    ((measurable_empiricalPosRate n hn) measurableSet_Ici)
    (fun ω hω s => by rw [empiricalConfusionMatrix_tp_add_fn]; exact hω)
    pStar tStar hpStar htStar pHat tHat hpHat htHat hemp_opt hmargin
  have hch : (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ≤
      Real.exp (-(n : ℝ) * P / 8) :=
    empiricalPosRate_chernoff_lower_compl PXY η hη hηI hreg n hn
  linarith

/-- Full Bayes-optimal high-probability excess-risk decomposition for Recall over all stochastic
classifiers `s : StochasticClassifier X`. -/
theorem recall_bayes_error_decomposition {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP : 0 < ∫ x, η x ∂(PXY.map Prod.fst))
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (hpop_opt : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      recallMeasure (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht η hη)) ≤
        recallMeasure
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)))
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      recallMeasure (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        recallMeasure (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    let P := ∫ x, η x ∂(PXY.map Prod.fst)
    1 - δ - Real.exp (-(n : ℝ) * P / 8) ≤ (sampleMeasure PXY n).real
      { ω | ∀ s : StochasticClassifier X,
          recallMeasure (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) -
            recallMeasure (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          (2 / P) * (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
            2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  intro P
  have hloc := cmm_bayes_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0
    hδ1 recallMeasure recallMeasure_isCMM (2 / P) (by positivity) (fun M => P / 2 ≤ M.tp + M.fn)
    (fun C₁ C₂ h₁ h₂ => recallMeasure_lipschitz_on_posRate hP h₁ h₂)
    (fun s => by rw [confusionMatrixOf_tp_add_fn]; linarith)
    { ω | P / 2 ≤ empiricalPosRate n hn ω }
    ((measurable_empiricalPosRate n hn) measurableSet_Ici)
    (fun ω hω s => by rw [empiricalConfusionMatrix_tp_add_fn]; exact hω)
    pStar tStar hpStar htStar hpop_opt pHat tHat hpHat htHat hemp_opt hmargin
  have hch : (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ≤
      Real.exp (-(n : ℝ) * P / 8) :=
    empiricalPosRate_chernoff_lower_compl PXY η hη hηI hreg n hn
  linarith

end Recall

/-! ### `F_β` Score -/

section FBeta

/-- `F_β` score `(1 + β²) * TP / ((1 + β²) * TP + FP + β² * FN)` for `β > 0`. -/
noncomputable def fBetaMeasure (β : ℝ) (C : ConfusionMatrix) : ℝ :=
  (1 + β ^ 2) * C.tp / ((1 + β ^ 2) * C.tp + C.fp + β ^ 2 * C.fn)

@[simp]
theorem fBetaMeasure_def (β : ℝ) (C : ConfusionMatrix) :
    fBetaMeasure β C = (1 + β ^ 2) * C.tp / ((1 + β ^ 2) * C.tp + C.fp + β ^ 2 * C.fn) := by rfl

/-- `F_β` is a valid CMM for every `β > 0`. -/
theorem fBetaMeasure_isCMM {β : ℝ} (hβ : 0 < β) : IsCMM (fBetaMeasure β) := by
  rw [isCMM_def]
  intro C ε₁ ε₂ h₁₀ h₁ h₂₀ h₂
  simp only [fBetaMeasure_def, ConfusionMatrix.correct_tp, ConfusionMatrix.correct_fp,
    ConfusionMatrix.correct_fn]
  have hw_pos : 0 < β ^ 2 := sq_pos_of_pos hβ
  have h1w_pos : 0 < 1 + β ^ 2 := by positivity
  rcases eq_or_lt_of_le (add_nonneg C.tp_nonneg C.fn_nonneg) with hp0 | hp_pos
  · have htp0 : C.tp = 0 := by linarith [C.tp_nonneg, C.fn_nonneg]
    have hfn0 : C.fn = 0 := by linarith [C.tp_nonneg, C.fn_nonneg]
    have hε2 : ε₂ = 0 := by linarith
    simp [htp0, hε2]
  · have hD₁ : 0 < (1 + β ^ 2) * C.tp + C.fp + β ^ 2 * C.fn := by
      have : (1 + β ^ 2) * C.tp + C.fp + β ^ 2 * C.fn = C.tp + C.fp + β ^ 2 * (C.tp + C.fn) := by
        ring
      rw [this]
      have : 0 < β ^ 2 * (C.tp + C.fn) := mul_pos hw_pos hp_pos
      linarith [C.tp_nonneg, C.fp_nonneg]
    have hD₂ : 0 < (1 + β ^ 2) * (C.tp + ε₂) + (C.fp - ε₁) + β ^ 2 * (C.fn - ε₂) := by
      have : (1 + β ^ 2) * (C.tp + ε₂) + (C.fp - ε₁) + β ^ 2 * (C.fn - ε₂) =
          (C.tp + ε₂) + (C.fp - ε₁) + β ^ 2 * (C.tp + C.fn) := by ring
      rw [this]
      have : 0 < β ^ 2 * (C.tp + C.fn) := mul_pos hw_pos hp_pos
      linarith [C.tp_nonneg, h₂₀, sub_nonneg.mpr h₁]
    rw [div_le_div_iff₀ hD₁ hD₂]
    have hdiff :
        (1 + β ^ 2) * (C.tp + ε₂) * ((1 + β ^ 2) * C.tp + C.fp + β ^ 2 * C.fn) -
          (1 + β ^ 2) * C.tp * ((1 + β ^ 2) * (C.tp + ε₂) + (C.fp - ε₁) + β ^ 2 * (C.fn - ε₂)) =
        (1 + β ^ 2) * (C.tp * ε₁ + ε₂ * (C.fp + β ^ 2 * (C.tp + C.fn))) := by ring
    have hnn : 0 ≤ (1 + β ^ 2) * (C.tp * ε₁ + ε₂ * (C.fp + β ^ 2 * (C.tp + C.fn))) :=
      mul_nonneg h1w_pos.le (add_nonneg (mul_nonneg C.tp_nonneg h₁₀)
        (mul_nonneg h₂₀ (add_nonneg C.fp_nonneg (mul_nonneg hw_pos.le hp_pos.le))))
    linarith

/-- Sharp local Lipschitz constant `2 * (1 + β²) / (β² * P)` for `F_β` over confusion matrices with
positive rate at least `P / 2`. -/
theorem fBetaMeasure_lipschitz_on_posRate_sharp {β P : ℝ} (hβ : 0 < β) (hP : 0 < P)
    {C₁ C₂ : ConfusionMatrix} (h₁ : P / 2 ≤ C₁.tp + C₁.fn) (h₂ : P / 2 ≤ C₂.tp + C₂.fn) :
    |fBetaMeasure β C₁ - fBetaMeasure β C₂| ≤ (2 * (1 + β ^ 2) / (β ^ 2 * P)) * dist C₁ C₂ := by
  have hd : dist C₁ C₂ ≤ dist C₁ C₂ := le_rfl
  rw [ConfusionMatrix.dist_le_iff dist_nonneg] at hd
  have hw_pos : 0 < β ^ 2 := sq_pos_of_pos hβ
  have h1w_pos : 0 < 1 + β ^ 2 := by positivity
  let D₁ := (1 + β ^ 2) * C₁.tp + C₁.fp + β ^ 2 * C₁.fn
  let D₂ := (1 + β ^ 2) * C₂.tp + C₂.fp + β ^ 2 * C₂.fn
  have hD₁_ge : β ^ 2 * (P / 2) ≤ D₁ := by
    have : D₁ = C₁.tp + C₁.fp + β ^ 2 * (C₁.tp + C₁.fn) := by dsimp [D₁]; ring
    rw [this]; nlinarith [C₁.tp_nonneg, C₁.fp_nonneg]
  have hD₂_ge : β ^ 2 * (P / 2) ≤ D₂ := by
    have : D₂ = C₂.tp + C₂.fp + β ^ 2 * (C₂.tp + C₂.fn) := by dsimp [D₂]; ring
    rw [this]; nlinarith [C₂.tp_nonneg, C₂.fp_nonneg]
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le (mul_pos hw_pos (half_pos hP)) hD₁_ge
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le (mul_pos hw_pos (half_pos hP)) hD₂_ge
  rw [fBetaMeasure_def, fBetaMeasure_def]
  change |(1 + β ^ 2) * C₁.tp / D₁ - (1 + β ^ 2) * C₂.tp / D₂| ≤ _
  rw [div_sub_div _ _ hD₁_pos.ne' hD₂_pos.ne', abs_div, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
  have hnum : (1 + β ^ 2) * C₁.tp * D₂ - D₁ * ((1 + β ^ 2) * C₂.tp) =
      (1 + β ^ 2) * ((C₁.tp - C₂.tp) * (C₂.fp + β ^ 2 * C₂.fn) +
        C₂.tp * (C₂.fp - C₁.fp) + β ^ 2 * C₂.tp * (C₂.fn - C₁.fn)) := by
    dsimp only [D₁, D₂]; ring
  have hinner_le :
      |(C₁.tp - C₂.tp) * (C₂.fp + β ^ 2 * C₂.fn) + C₂.tp * (C₂.fp - C₁.fp) +
        β ^ 2 * C₂.tp * (C₂.fn - C₁.fn)| ≤ dist C₁ C₂ * D₂ := by
    have hcoeff1 : 0 ≤ C₂.fp + β ^ 2 * C₂.fn :=
      add_nonneg C₂.fp_nonneg (mul_nonneg hw_pos.le C₂.fn_nonneg)
    have hcoeff3 : 0 ≤ β ^ 2 * C₂.tp := mul_nonneg hw_pos.le C₂.tp_nonneg
    calc
      |(C₁.tp - C₂.tp) * (C₂.fp + β ^ 2 * C₂.fn) + C₂.tp * (C₂.fp - C₁.fp) +
          β ^ 2 * C₂.tp * (C₂.fn - C₁.fn)|
          ≤ |(C₁.tp - C₂.tp) * (C₂.fp + β ^ 2 * C₂.fn) + C₂.tp * (C₂.fp - C₁.fp)| +
              |β ^ 2 * C₂.tp * (C₂.fn - C₁.fn)| := abs_add_le _ _
      _ ≤ |(C₁.tp - C₂.tp) * (C₂.fp + β ^ 2 * C₂.fn)| + |C₂.tp * (C₂.fp - C₁.fp)| +
            |β ^ 2 * C₂.tp * (C₂.fn - C₁.fn)| := add_le_add_left (abs_add_le _ _) _
      _ = |C₁.tp - C₂.tp| * (C₂.fp + β ^ 2 * C₂.fn) + C₂.tp * |C₁.fp - C₂.fp| +
            β ^ 2 * C₂.tp * |C₁.fn - C₂.fn| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hcoeff1, abs_of_nonneg C₂.tp_nonneg,
            abs_of_nonneg hcoeff3, abs_sub_comm C₂.fp C₁.fp, abs_sub_comm C₂.fn C₁.fn]
      _ ≤ dist C₁ C₂ * (C₂.fp + β ^ 2 * C₂.fn) + C₂.tp * dist C₁ C₂ +
            β ^ 2 * C₂.tp * dist C₁ C₂ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd.2.2.2 hcoeff1)
            (mul_le_mul_of_nonneg_left hd.2.1 C₂.tp_nonneg))
            (mul_le_mul_of_nonneg_left hd.2.2.1 hcoeff3)
      _ = dist C₁ C₂ * D₂ := by dsimp only [D₂]; ring
  have hnum_le : |(1 + β ^ 2) * C₁.tp * D₂ - D₁ * ((1 + β ^ 2) * C₂.tp)| ≤
      (1 + β ^ 2) * dist C₁ C₂ * D₂ := by
    calc |(1 + β ^ 2) * C₁.tp * D₂ - D₁ * ((1 + β ^ 2) * C₂.tp)|
        = (1 + β ^ 2) * |(C₁.tp - C₂.tp) * (C₂.fp + β ^ 2 * C₂.fn) + C₂.tp * (C₂.fp - C₁.fp) +
            β ^ 2 * C₂.tp * (C₂.fn - C₁.fn)| := by rw [hnum, abs_mul, abs_of_pos h1w_pos]
      _ ≤ (1 + β ^ 2) * (dist C₁ C₂ * D₂) := mul_le_mul_of_nonneg_left hinner_le h1w_pos.le
      _ = (1 + β ^ 2) * dist C₁ C₂ * D₂ := by ring
  calc
    |(1 + β ^ 2) * C₁.tp * D₂ - D₁ * ((1 + β ^ 2) * C₂.tp)| / (D₁ * D₂)
        ≤ ((1 + β ^ 2) * dist C₁ C₂ * D₂) / (D₁ * D₂) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hD₁_pos hD₂_pos).le
    _ = ((1 + β ^ 2) * dist C₁ C₂) / D₁ := mul_div_mul_right _ _ hD₂_pos.ne'
    _ ≤ ((1 + β ^ 2) * dist C₁ C₂) / (β ^ 2 * (P / 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg h1w_pos.le dist_nonneg)
            (mul_pos hw_pos (half_pos hP)) hD₁_ge
    _ = (2 * (1 + β ^ 2) / (β ^ 2 * P)) * dist C₁ C₂ := by
          field_simp [hβ.ne', hP.ne']

/-- Paper-form local Lipschitz bound `(2 * (1 + β²) / P) * max (β⁻²) (β⁻⁴)` for `F_β`
(`ex:f_beta_lipschitz` in `appendix.tex`). -/
theorem fBetaMeasure_lipschitz_on_posRate {β P : ℝ} (hβ : 0 < β) (hP : 0 < P)
    {C₁ C₂ : ConfusionMatrix} (h₁ : P / 2 ≤ C₁.tp + C₁.fn) (h₂ : P / 2 ≤ C₂.tp + C₂.fn) :
    |fBetaMeasure β C₁ - fBetaMeasure β C₂| ≤
      (2 * (1 + β ^ 2) / P) * max (β ^ (-2 : ℝ)) (β ^ (-4 : ℝ)) * dist C₁ C₂ := by
  refine (fBetaMeasure_lipschitz_on_posRate_sharp hβ hP h₁ h₂).trans ?_
  have hpow : β ^ (-2 : ℝ) = (β ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ.le, Real.rpow_natCast]
  have hrew : 2 * (1 + β ^ 2) / (β ^ 2 * P) = (2 * (1 + β ^ 2) / P) * β ^ (-2 : ℝ) := by
    rw [hpow]; field_simp [hβ.ne', hP.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) dist_nonneg

/-- High-probability excess-risk decomposition for `F_β` (`ex:f_beta_lipschitz`) with the sharp
constant `2 * (1 + β²) / (β² * P)`. -/
theorem fBeta_error_decomposition {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ βF : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβF : 0 < βF)
    (hP : 0 < ∫ x, η x ∂(PXY.map Prod.fst))
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      fBetaMeasure βF (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        fBetaMeasure βF (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    let P := ∫ x, η x ∂(PXY.map Prod.fst)
    1 - δ - Real.exp (-(n : ℝ) * P / 8) ≤ (sampleMeasure PXY n).real
      { ω | fBetaMeasure βF
              (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)) -
            fBetaMeasure βF (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          (2 * (1 + βF ^ 2) / (βF ^ 2 * P)) *
            (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
              2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  intro P
  have hloc := cmm_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0 hδ1
    (fBetaMeasure βF) (2 * (1 + βF ^ 2) / (βF ^ 2 * P)) (by positivity)
    (fun M => P / 2 ≤ M.tp + M.fn)
    (fun C₁ C₂ h₁ h₂ => fBetaMeasure_lipschitz_on_posRate_sharp hβF hP h₁ h₂)
    (fun s => by rw [confusionMatrixOf_tp_add_fn]; linarith)
    { ω | P / 2 ≤ empiricalPosRate n hn ω }
    ((measurable_empiricalPosRate n hn) measurableSet_Ici)
    (fun ω hω s => by rw [empiricalConfusionMatrix_tp_add_fn]; exact hω)
    pStar tStar hpStar htStar pHat tHat hpHat htHat hemp_opt hmargin
  have hch : (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ≤
      Real.exp (-(n : ℝ) * P / 8) :=
    empiricalPosRate_chernoff_lower_compl PXY η hη hηI hreg n hn
  linarith

/-- Full Bayes-optimal high-probability excess-risk decomposition for `F_β` over all stochastic
classifiers `s : StochasticClassifier X`. -/
theorem fBeta_bayes_error_decomposition {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (ηHat : X → ℝ) (hηHat : Measurable ηHat) (hηHatI : ∀ x, ηHat x ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) {δ βF : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβF : 0 < βF)
    (hP : 0 < ∫ x, η x ∂(PXY.map Prod.fst))
    (pStar tStar : ℝ) (hpStar : pStar ∈ Set.Icc (0 : ℝ) 1) (htStar : tStar ∈ Set.Icc (0 : ℝ) 1)
    (hpop_opt : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      fBetaMeasure βF (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc p t hp ht η hη)) ≤
        fBetaMeasure βF
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI (rtc pStar tStar hpStar htStar η hη)))
    (pHat tHat : (Fin n → (X × Bool) × ℝ) → ℝ)
    (hpHat : ∀ ω, pHat ω ∈ Set.Icc (0 : ℝ) 1) (htHat : ∀ ω, tHat ω ∈ Set.Icc (0 : ℝ) 1)
    (hemp_opt : ∀ ω (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      fBetaMeasure βF (empiricalConfusionMatrix n hn (rtc p t hp ht ηHat hηHat) ω) ≤
        fBetaMeasure βF (empiricalConfusionMatrix n hn
          (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat) ω))
    {C β : ℝ} (hmargin : HasTsybakovMargin (PXY.map Prod.fst) η C β tStar) :
    let P := ∫ x, η x ∂(PXY.map Prod.fst)
    1 - δ - Real.exp (-(n : ℝ) * P / 8) ≤ (sampleMeasure PXY n).real
      { ω | ∀ s : StochasticClassifier X,
          fBetaMeasure βF (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) -
            fBetaMeasure βF (confusionMatrixOf (PXY.map Prod.fst) η hη hηI
              (rtc (pHat ω) (tHat ω) (hpHat ω) (htHat ω) ηHat hηHat)) ≤
          (2 * (1 + βF ^ 2) / (βF ^ 2 * P)) *
            (C * (sSup (Set.range fun x => |η x - ηHat x|)) ^ β +
              2 * √(8 / (n : ℝ) * Real.log (32 * (2 * (n : ℝ) + 1) / δ))) } := by
  intro P
  have hloc := cmm_bayes_error_decomposition_local PXY η hη hηI hreg ηHat hηHat hηHatI n hn hδ0
    hδ1 (fBetaMeasure βF) (fBetaMeasure_isCMM hβF) (2 * (1 + βF ^ 2) / (βF ^ 2 * P))
    (by positivity) (fun M => P / 2 ≤ M.tp + M.fn)
    (fun C₁ C₂ h₁ h₂ => fBetaMeasure_lipschitz_on_posRate_sharp hβF hP h₁ h₂)
    (fun s => by rw [confusionMatrixOf_tp_add_fn]; linarith)
    { ω | P / 2 ≤ empiricalPosRate n hn ω }
    ((measurable_empiricalPosRate n hn) measurableSet_Ici)
    (fun ω hω s => by rw [empiricalConfusionMatrix_tp_add_fn]; exact hω)
    pStar tStar hpStar htStar hpop_opt pHat tHat hpHat htHat hemp_opt hmargin
  have hch : (sampleMeasure PXY n).real { ω | P / 2 ≤ empiricalPosRate n hn ω }ᶜ ≤
      Real.exp (-(n : ℝ) * P / 8) :=
    empiricalPosRate_chernoff_lower_compl PXY η hη hηI hreg n hn
  linarith

end FBeta

end Papers.arxiv_2107_01777

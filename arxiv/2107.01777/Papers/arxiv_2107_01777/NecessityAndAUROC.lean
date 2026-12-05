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

public import Papers.arxiv_2107_01777.GeneralizedBayes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Necessity of Stochastic Thresholding and AUROC Optimality

Formalization of the singleton example proving that stochastic thresholding is necessary to
optimize general confusion matrix measures, together with the extension of generalized Bayes
optimality to ROC curves and AUROC, from Singh and Khim, *Optimal Binary Classification Beyond
Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `isCMM_tp_rpow_mul_tn`: $M(C) = \mathrm{TP}^\theta \cdot \mathrm{TN}$ is a CMM for $\theta > 0$.
- `stochasticity_necessary_example`: singleton covariate example establishing necessity of both
  $(p, t)$ and strict separation between stochastic RTCs and all deterministic classifiers.
- `rocCurve`, `rocCurve_eq_sSup_fp_le`, `rocCurve_mono`, `rocCurve_maximized_by_true_reg`:
  ROC curve characterization, monotonicity, and pointwise optimality of $\eta^*$.
- `auroc`, `auroc_nonneg`, `auroc_le_one`, `auroc_maximized_by_true_reg`: AUROC optimality of
  the true regression function $\eta^*$.

## Source correspondence

- `isCMM_tp_rpow_mul_tn`, `stochasticity_necessary_example`: `main.tex` Example 4
  (`example:stochasticity_necessary`).
- `rocCurve`, `auroc`, `auroc_maximized_by_true_reg`: `appendix.tex` Section A.1 (`app:AUROC`,
  `eq:ROC`, `eq:AUROC`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory Filter Set Topology

/-! ### Necessity of Stochasticity (`example:stochasticity_necessary`) -/

section NecessityOfStochasticity

/-- For any exponent `θ > 0`, `C ↦ C.tp ^ θ * C.tn` is a valid confusion matrix measure. -/
theorem isCMM_tp_rpow_mul_tn {θ : ℝ} (hθ : 0 < θ) :
    IsCMM (fun C : ConfusionMatrix => C.tp ^ θ * C.tn) := by
  rw [isCMM_def]
  intro C ε₁ ε₂ h₁₀ _ h₂₀ _
  simp only [ConfusionMatrix.correct_tp, ConfusionMatrix.correct_tn]
  have htp2 : 0 ≤ C.tp + ε₂ := add_nonneg C.tp_nonneg h₂₀
  refine mul_le_mul ?_ (le_add_of_nonneg_right h₁₀) C.tn_nonneg (Real.rpow_nonneg htp2 θ)
  exact Real.rpow_le_rpow C.tp_nonneg (le_add_of_nonneg_right h₂₀) hθ.le

private lemma rpow_mul_one_sub_strict_max {θ p : ℝ} (hθ : 0 < θ) (hp0 : 0 < p) (hp1 : p < 1)
    (hne : p ≠ θ / (θ + 1)) :
    p ^ θ * (1 - p) < (θ / (θ + 1)) ^ θ * (1 - θ / (θ + 1)) := by
  let pStar : ℝ := θ / (θ + 1)
  have hpStar0 : 0 < pStar := by dsimp [pStar]; positivity
  have hpStar1 : pStar < 1 := by dsimp [pStar]; rw [div_lt_one (by linarith)]; linarith
  have h1pStar : 0 < 1 - pStar := sub_pos.mpr hpStar1
  let u : ℝ := p / pStar
  let v : ℝ := (1 - p) / (1 - pStar)
  have hu_pos : 0 < u := div_pos hp0 hpStar0
  have hv_pos : 0 < v := div_pos (sub_pos.mpr hp1) h1pStar
  have hu_ne : u ≠ 1 := fun hu1 => hne ((div_eq_one_iff_eq hpStar0.ne').mp hu1)
  have hsum : θ * u + v = θ + 1 := by
    have h1pS_eq : 1 - pStar = 1 / (θ + 1) := by dsimp [pStar]; field_simp; ring
    dsimp [u, v]
    rw [h1pS_eq]
    dsimp [pStar]
    field_simp
    ring
  have hlog : θ * Real.log u + Real.log v < 0 := by
    have h1 := Real.log_lt_sub_one_of_pos hu_pos hu_ne
    have h2 := Real.log_le_sub_one_of_pos hv_pos
    nlinarith
  have hexp : Real.exp (θ * Real.log u + Real.log v) < 1 := by
    simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hlog
  have hprod : u ^ θ * v < 1 := by
    rwa [Real.rpow_def_of_pos hu_pos, ← Real.exp_log hv_pos, ← Real.exp_add, mul_comm (Real.log u)]
  have hratio : p ^ θ * (1 - p) / (pStar ^ θ * (1 - pStar)) = u ^ θ * v := by
    rw [Real.div_rpow hp0.le hpStar0.le]
    dsimp [u, v]
    field_simp
  have hdenom_pos : 0 < pStar ^ θ * (1 - pStar) := mul_pos (Real.rpow_pos_of_pos hpStar0 θ) h1pStar
  rwa [← hratio, div_lt_one hdenom_pos] at hprod

/-- Necessity of stochasticity (`example:stochasticity_necessary` in `main.tex`): on a singleton
space `Unit` with `η () = q ∈ (0, 1)` and `M(C) = C.tp ^ θ * C.tn` (`θ > 0`),
1. `M` is a CMM;
2. on any RTC `(p, t)`, `M` evaluates to `(p * q) ^ θ * (1 - p) * (1 - q) * 1{t = q}`;
3. `(p*, t*) = (θ / (θ + 1), q)` uniquely maximizes `M` over `[0, 1]^2` with positive value;
4. every deterministic classifier achieves `0`. -/
theorem stochasticity_necessary_example {q θ : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ) :
    let PX : Measure Unit := Measure.dirac ()
    let η : Unit → ℝ := fun _ => q
    let hη : Measurable η := measurable_const
    let hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨hq.1.le, hq.2.le⟩
    let M : ConfusionMatrix → ℝ := fun C => C.tp ^ θ * C.tn
    let pStar : ℝ := θ / (θ + 1)
    let hpStar : pStar ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [pStar]; positivity, by dsimp [pStar]; rw [div_le_one (by linarith)]; linarith⟩
    let hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
    IsCMM M ∧
    (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)) =
        (p * q) ^ θ * (1 - p) * (1 - q) * (if t = q then 1 else 0)) ∧
    0 < M (confusionMatrixOf PX η hη hηI (rtc pStar q hpStar hq_Icc η hη)) ∧
    (∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      (p ≠ pStar ∨ t ≠ q) →
      M (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)) <
        M (confusionMatrixOf PX η hη hηI (rtc pStar q hpStar hq_Icc η hη))) ∧
    (∀ s : StochasticClassifier Unit, s.IsDeterministic →
      M (confusionMatrixOf PX η hη hηI s) = 0) := by
  intro PX η hη hηI M pStar hpStar hq_Icc
  have heval_s : ∀ s : StochasticClassifier Unit,
      M (confusionMatrixOf PX η hη hηI s) = (s () * q) ^ θ * (1 - s ()) * (1 - q) := by
    intro s
    dsimp [M]
    rw [confusionMatrixOf_tp, confusionMatrixOf_tn]
    simp only [PX, integral_dirac, η]
    rw [mul_comm q (s ())]
    ring
  have heval_rtc : ∀ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      M (confusionMatrixOf PX η hη hηI (rtc p t hp ht η hη)) =
        (p * q) ^ θ * (1 - p) * (1 - q) * (if t = q then 1 else 0) := by
    intro p hp t ht
    rw [heval_s]
    simp only [rtc_apply, rtcScore_def, η]
    rcases lt_trichotomy q t with hlt | rfl | hgt
    · simp [hlt.ne, hlt.not_gt, hlt.ne.symm, Real.zero_rpow hθ.ne']
    · simp
    · simp [hgt.ne', hgt, hgt.ne]
  have hpStar_pos : 0 < pStar := by dsimp [pStar]; positivity
  have hpStar_lt : pStar < 1 := by dsimp [pStar]; rw [div_lt_one (by linarith)]; linarith
  have hopt_pos : 0 < M (confusionMatrixOf PX η hη hηI (rtc pStar q hpStar hq_Icc η hη)) := by
    rw [heval_rtc pStar hpStar q hq_Icc]
    simp only [↓reduceIte, mul_one]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hpStar_pos hq.1) θ)
      (sub_pos.mpr hpStar_lt)) (sub_pos.mpr hq.2)
  refine ⟨isCMM_tp_rpow_mul_tn hθ, heval_rtc, hopt_pos, ?_, ?_⟩
  · intro p hp t ht hne
    rw [heval_rtc p hp t ht, heval_rtc pStar hpStar q hq_Icc]
    simp only [↓reduceIte, mul_one]
    rcases eq_or_ne t q with rfl | htq_ne
    · simp only [↓reduceIte, mul_one]
      have hp_ne : p ≠ pStar := hne.resolve_right (fun h => h rfl)
      rcases eq_or_lt_of_le hp.1 with rfl | hp0
      · simp only [zero_mul, Real.zero_rpow hθ.ne']
        simpa [heval_rtc, pStar] using hopt_pos
      · rcases eq_or_lt_of_le hp.2 with rfl | hp1
        · simp only [sub_self, mul_zero, zero_mul]
          simpa [heval_rtc, pStar] using hopt_pos
        · rw [Real.mul_rpow hp0.le hq.1.le, Real.mul_rpow hpStar_pos.le hq.1.le]
          have hcore := rpow_mul_one_sub_strict_max hθ hp0 hp1 hp_ne
          have hscaled := mul_lt_mul_of_pos_right hcore
            (mul_pos (Real.rpow_pos_of_pos hq.1 θ) (sub_pos.mpr hq.2))
          linarith
    · simp only [htq_ne, ↓reduceIte, mul_zero]
      simpa [heval_rtc, pStar] using hopt_pos
  · intro s hs
    rw [heval_s s]
    rcases (StochasticClassifier.isDeterministic_def s).mp hs () with hs0 | hs1
    · simp [hs0, Real.zero_rpow hθ.ne']
    · simp [hs1]

end NecessityOfStochasticity

/-! ### Extension to ROC Curves and AUROC (`app:AUROC`) -/

section AUROC

private theorem isCMM_rocCutoff (x : ℝ) :
    IsCMM (fun C : ConfusionMatrix => C.tp * (if C.fp ≤ x then 1 else 0)) := by
  rw [isCMM_def]
  intro C ε₁ ε₂ h₁₀ _ h₂₀ _
  simp only [ConfusionMatrix.correct_tp, ConfusionMatrix.correct_fp]
  by_cases hx : C.fp ≤ x
  · have hx' : C.fp - ε₁ ≤ x := (sub_le_self _ h₁₀).trans hx
    simp only [hx, hx', ↓reduceIte, mul_one]
    linarith
  · simp only [hx, ↓reduceIte, mul_zero]
    by_cases hx' : C.fp - ε₁ ≤ x
    · simp only [hx', ↓reduceIte, mul_one]
      exact add_nonneg C.tp_nonneg h₂₀
    · simp only [hx', ↓reduceIte, mul_zero, le_rfl]

variable {X : Type*} [MeasurableSpace X]

/-- Receiver operating characteristic (ROC) curve of a regressor `η` evaluated against the true
regression function `η_true` under covariate measure `PX` (`eq:ROC` in `appendix.tex`). -/
noncomputable def rocCurve (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (x : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
    let C := confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)
    y = C.tp * (if C.fp ≤ x then 1 else 0) }

theorem rocCurve_def (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (x : ℝ) :
    rocCurve PX η_true hη_true hη_trueI η hη x =
      sSup { y : ℝ | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        let C := confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)
        y = C.tp * (if C.fp ≤ x then 1 else 0) } := by rfl

private lemma rocCurve_set_nonempty_bddAbove (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (x : ℝ) :
    let S : Set ℝ := { y : ℝ |
      ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        let C := confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)
        y = C.tp * (if C.fp ≤ x then 1 else 0) }
    S.Nonempty ∧ BddAbove S := by
  refine ⟨⟨_, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩, 1, ?_⟩
  rintro y ⟨p, hp, t, ht, rfl⟩
  have htp := (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp_le_one
  have htp0 := (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp_nonneg
  split_ifs <;> linarith

theorem rocCurve_eq_sSup_fp_le (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    {x : ℝ} (hx : 0 ≤ x) :
    rocCurve PX η_true hη_true hη_trueI η hη x =
      sSup { y : ℝ | ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
        let C := confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)
        C.fp ≤ x ∧ y = C.tp } := by
  let S₂ : Set ℝ := { y : ℝ |
    ∃ (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      let C := confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)
      C.fp ≤ x ∧ y = C.tp }
  have hp0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrtc0 : ∀ w, rtc 0 1 hp0 ht1 η hη w = 0 := fun w => by
    rw [rtc_apply, rtcScore_def]
    split_ifs with heq hlt
    · rfl
    · exact False.elim ((hηI w).2.not_gt hlt)
    · rfl
  have hfp0 : (confusionMatrixOf PX η_true hη_true hη_trueI (rtc 0 1 hp0 ht1 η hη)).fp = 0 := by
    rw [confusionMatrixOf_fp]
    simp [hrtc0]
  have hS₂_wit : ∃ y ∈ S₂, 0 ≤ y := ⟨_, ⟨0, hp0, 1, ht1, hfp0.le.trans hx, rfl⟩,
    (confusionMatrixOf PX η_true hη_true hη_trueI _).tp_nonneg⟩
  obtain ⟨y₀, hy₀_mem, hy₀_nonneg⟩ := hS₂_wit
  have hS₂_ne : S₂.Nonempty := ⟨y₀, hy₀_mem⟩
  have hS₂_bdd : BddAbove S₂ := ⟨1, by
    rintro y ⟨p, hp, t, ht, _, rfl⟩
    exact (confusionMatrixOf PX η_true hη_true hη_trueI _).tp_le_one⟩
  have hS₁ := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η hη x
  rw [rocCurve_def]
  apply le_antisymm
  · refine csSup_le hS₁.1 ?_
    rintro y ⟨p, hp, t, ht, rfl⟩
    by_cases hfp : (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).fp ≤ x
    · simp only [hfp, ↓reduceIte, mul_one]
      exact le_csSup hS₂_bdd ⟨p, hp, t, ht, hfp, rfl⟩
    · simp only [hfp, ↓reduceIte, mul_zero]
      exact hy₀_nonneg.trans (le_csSup hS₂_bdd hy₀_mem)
  · refine csSup_le hS₂_ne ?_
    rintro y ⟨p, hp, t, ht, hfp, rfl⟩
    exact le_csSup hS₁.2 ⟨p, hp, t, ht, by simp only [hfp, ↓reduceIte, mul_one]⟩

theorem rocCurve_nonneg (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (x : ℝ) :
    0 ≤ rocCurve PX η_true hη_true hη_trueI η hη x := by
  have hS := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η hη x
  obtain ⟨y, p, hp, t, ht, hy⟩ := hS.1
  have hy0 : 0 ≤ y := by
    rw [hy]
    have htp := (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp_nonneg
    split_ifs <;> linarith
  exact hy0.trans (le_csSup hS.2 ⟨p, hp, t, ht, hy⟩)

theorem rocCurve_le_one (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (x : ℝ) :
    rocCurve PX η_true hη_true hη_trueI η hη x ≤ 1 := by
  have hS := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η hη x
  refine csSup_le hS.1 ?_
  rintro y ⟨p, hp, t, ht, rfl⟩
  have htp := (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp_le_one
  have htp0 := (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp_nonneg
  split_ifs <;> linarith

theorem rocCurve_mono (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) :
    Monotone (rocCurve PX η_true hη_true hη_trueI η hη) := by
  intro x₁ x₂ hle
  have hS₁ := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η hη x₁
  have hS₂ := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η hη x₂
  refine csSup_le hS₁.1 ?_
  rintro y ⟨p, hp, t, ht, rfl⟩
  have htp := (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp_nonneg
  have hle_val : (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp *
      (if (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).fp ≤ x₁
        then 1 else 0) ≤
      (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).tp *
      (if (confusionMatrixOf PX η_true hη_true hη_trueI (rtc p t hp ht η hη)).fp ≤ x₂
        then 1 else 0) := by
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact False.elim (h₂ (h₁.trans hle))
    · linarith
    · exact le_rfl
  exact hle_val.trans (le_csSup hS₂.2 ⟨p, hp, t, ht, rfl⟩)

theorem rocCurve_maximized_by_true_reg (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) (x : ℝ) :
    rocCurve PX η_true hη_true hη_trueI η hη x ≤
      rocCurve PX η_true hη_true hη_trueI η_true hη_true x := by
  have hS := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η hη x
  have hSt := rocCurve_set_nonempty_bddAbove PX η_true hη_true hη_trueI η_true hη_true x
  refine csSup_le hS.1 ?_
  rintro y ⟨p, hp, t, ht, rfl⟩
  obtain ⟨p', hp', t', ht', hopt⟩ := generalized_bayes_optimality PX η_true hη_true hη_trueI
    (isCMM_rocCutoff x) (rtc p t hp ht η hη)
  exact hopt.trans (le_csSup hSt.2 ⟨p', hp', t', ht', rfl⟩)

/-- Area under the ROC curve (`eq:AUROC` in `appendix.tex`). -/
noncomputable def auroc (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) : ℝ :=
  ∫ x in (0 : ℝ)..1, rocCurve PX η_true hη_true hη_trueI η hη x

theorem auroc_def (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) :
    auroc PX η_true hη_true hη_trueI η hη =
      ∫ x in (0 : ℝ)..1, rocCurve PX η_true hη_true hη_trueI η hη x := by rfl

theorem auroc_nonneg (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) :
    0 ≤ auroc PX η_true hη_true hη_trueI η hη := by
  rw [auroc_def]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun x _ => rocCurve_nonneg PX η_true hη_true hη_trueI η hη x)

theorem auroc_le_one (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) :
    auroc PX η_true hη_true hη_trueI η hη ≤ 1 := by
  rw [auroc_def]
  have hint : IntervalIntegrable (rocCurve PX η_true hη_true hη_trueI η hη) volume 0 1 :=
    (rocCurve_mono PX η_true hη_true hη_trueI η hη).intervalIntegrable
  calc
    ∫ x in (0 : ℝ)..1, rocCurve PX η_true hη_true hη_trueI η hη x
        ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
          (fun x _ => rocCurve_le_one PX η_true hη_true hη_trueI η hη x)
    _ = 1 := by simp

/-- Optimality of the true regression function under AUROC (`app:AUROC` in `appendix.tex`). -/
theorem auroc_maximized_by_true_reg (PX : Measure X) [IsProbabilityMeasure PX]
    (η_true : X → ℝ) (hη_true : Measurable η_true) (hη_trueI : ∀ x, η_true x ∈ Set.Icc (0 : ℝ) 1)
    (η : X → ℝ) (hη : Measurable η) :
    auroc PX η_true hη_true hη_trueI η hη ≤
      auroc PX η_true hη_true hη_trueI η_true hη_true := by
  rw [auroc_def, auroc_def]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((rocCurve_mono PX η_true hη_true hη_trueI η hη).intervalIntegrable (μ := volume))
    ((rocCurve_mono PX η_true hη_true hη_trueI η_true hη_true).intervalIntegrable (μ := volume))
    (fun x _ => rocCurve_maximized_by_true_reg PX η_true hη_true hη_trueI η hη x)

end AUROC

end Papers.arxiv_2107_01777

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.ErrorDecomposition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2109_11692.SamplerStatisticalError
import Papers.arxiv_2109_11692.SoftmaxPolicy
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Erratum Counterexamples for Unscaled Step Sizes in Section 3 and Theorem 9

Formalizes explicit genuine softmax MDP counterexamples refuting the unscaled step-size
statements in Section 3 (`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`) and
Section 4 (`\label{alg:npg}`, Theorem 9 `\label{thm:main}`, `\eqref{eq:thm}`) of Alfano and
Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement
Learning* (`arXiv:2109.11692v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.thm9_unscaled_stepsize_counterexample`: exhibits an explicit
  connected softmax MDP ($K = 1$, $|\mathcal{S}| = 1$, $|\mathcal{A}| = 2$, $d = 1$, $T = 100$,
  $W = 1$, $\delta = 3$, $\kappa' = 2$, $\gamma = 1 - \eta / (4 \pi) \in (0, 1)$) satisfying
  every assumption of Theorem 9 (`TauCeti.HasLipschitzGrad`, `LocalPolicyAssm`, `QExpDecayProp`,
  `VExpDecayProp`, uniform initialization, ball optimality, concentrability) under Algorithm 1
  with the paper's unscaled step size $\eta = \sqrt{2 \log |\mathcal{A}| / (\delta K W^2 T)}$,
  for which `\eqref{eq:thm}` strictly fails.
- `Papers.arxiv_2109_11692.centralized_npg_unscaled_stepsize_counterexample`: exhibits the same
  smooth softmax MDP satisfying every assumption of Section 3 (`\eqref{eq:npg_update2}`,
  `\eqref{eq:agar}`, `\eqref{eq:gua}`) under the centralized NPG update
  $\theta^{(t+1)} = \theta^{(t)} + \frac{\eta}{1 - \gamma} w^{(t)}$ with unscaled
  $\eta = \sqrt{2 \log |\mathcal{A}| / (\delta W^2 T)}$, for which `\eqref{eq:agar}` and
  `\eqref{eq:gua}` strictly fail.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Section 3
(`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`), Section 4 (`\label{alg:npg}`,
`\eqref{eq:thm}`), and Appendix E.1 (`Lemma 18`).

## Formalization Notes

In `Section 3` (`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`, lines 326–362) and
`Theorem 9` (`\label{thm:main}`, line 415), substituting the unscaled step size
$\eta = \sqrt{2 \log |\mathcal{A}| / (\delta W^2 T)}$ (or $\delta K W^2 T$) into
$\theta^{(t+1)} = \theta^{(t)} + \frac{\eta}{1 - \gamma} w^{(t)}$ divides by $(1 - \gamma)$ a
second time relative to Appendix E.1 (`Lemma 18`), causing periodic cycling on this smooth
softmax MDP; see `README.md#formalization-notes`, `CentralizedNPG.lean`, and
`DecentralizedConvergence.lean` for the $(1 - \gamma)$-scaled theorems.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Shared Smooth Softmax MDP Witness for Unscaled Step-Size Errata -/

section ErrataCounterexample

private def ceG : SimpleGraph (Fin 1) := ⊥
private abbrev ceS : Fin 1 → Type := fun _ ↦ Unit
private abbrev ceA : Fin 1 → Type := fun _ ↦ Fin 2
private def ceP : ∀ _ : Fin 1, GlobalState ceS → GlobalAction ceA → PMF Unit :=
  fun _ _ _ ↦ PMF.pure ()
private def ceR : ∀ _ : Fin 1, Unit → Fin 2 → ℝ := fun _ _ a ↦ if a = 0 then 1 else 0
private def ceEta : ℝ := Real.sqrt (2 * Real.log (Fintype.card (GlobalAction ceA) : ℝ) /
  (3 * (Fintype.card (Fin 1) : ℝ) * (1 : ℝ) ^ 2 * (100 : ℝ)))
private def ceGamma : ℝ := 1 - ceEta / (4 * Real.pi)
private def cePiStar : ∀ _ : Fin 1, GlobalState ceS → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
private def ceMu : PMF (GlobalState ceS) := PMF.pure (fun _ ↦ ())
private def ceNu : PMF (GlobalState ceS × GlobalAction ceA) := ProbabilityTheory.uniformPMF _
private def ceSRef : GlobalState ceS := fun _ ↦ ()
private def ceActiveCoords : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
private def ceScore : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → GlobalState ceS → Fin 2 → ℝ :=
  fun _ θ_k _ a ↦ (if a = 0 then (1 : ℝ) else -1) * Real.sin (θ_k.ofLp 0)
private def cePiParam :
    ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → GlobalState ceS → PMF (Fin 2) :=
  fun k θ_k s ↦ softmaxLocalPolicy ceScore (fun _ ↦ θ_k) k s
private def ceThetaSeq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun t _ ↦ WithLp.toLp 2 (fun _ ↦ (t : ℝ) * (2 * Real.pi))
private def ceWSeq : Fin 100 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))

private lemma ceCardA : Fintype.card (GlobalAction ceA) = 2 := by
  rw [Fintype.card_pi]; simp [ceA]

private lemma ceMaxA : maxActionCard ceA = 2 := by rw [maxActionCard_def]; simp [ceA]

private lemma ceEta_pos : 0 < ceEta := by
  dsimp only [ceEta]; rw [ceCardA]
  exact Real.sqrt_pos.mpr (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])

private lemma ceEta_lt_one : ceEta < 1 := by
  dsimp only [ceEta]; rw [ceCardA]
  have hlog : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hrad : (2 : ℝ) * Real.log 2 / (3 * (Fintype.card (Fin 1) : ℝ) * 1 ^ 2 * 100) < 1 := by
    simp only [Fintype.card_fin, Nat.cast_one, mul_one, one_pow]; linarith
  calc Real.sqrt (2 * Real.log 2 / (3 * (Fintype.card (Fin 1) : ℝ) * 1 ^ 2 * 100))
      < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hrad
    _ = 1 := Real.sqrt_one

private lemma ceGamma_nonneg : 0 ≤ ceGamma := by
  have h4pi_gt : 4 < 4 * Real.pi := by linarith [Real.pi_gt_three]
  have hdiv : ceEta / (4 * Real.pi) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith [ceEta_lt_one])
  dsimp only [ceGamma]; linarith

private lemma ceGamma_lt_one : ceGamma < 1 := by
  have hdiv : 0 < ceEta / (4 * Real.pi) :=
    div_pos ceEta_pos (by linarith [Real.pi_gt_three])
  dsimp only [ceGamma]; linarith

private lemma ceEta_div_one_sub : ceEta / (1 - ceGamma) = 4 * Real.pi := by
  have h1γ : 1 - ceGamma = ceEta / (4 * Real.pi) := by dsimp only [ceGamma]; ring
  rw [h1γ, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ ceEta_pos.ne']

private lemma ceSin_t (t : ℕ) : Real.sin ((t : ℝ) * (2 * Real.pi)) = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have heq : ((t + 1 : ℕ) : ℝ) * (2 * Real.pi) = (t : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.sin_add_two_pi, ih]

private lemma ceCos_t (t : ℕ) : Real.cos ((t : ℝ) * (2 * Real.pi)) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have heq : ((t + 1 : ℕ) : ℝ) * (2 * Real.pi) = (t : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [heq, Real.cos_add_two_pi, ih]

private lemma cePi_unif_t (t : ℕ) (k : Fin 1) (s : GlobalState ceS) :
    cePiParam k (ceThetaSeq t k) s = ProbabilityTheory.uniformPMF (Fin 2) := by
  ext a
  simp only [cePiParam, softmaxLocalPolicy_def, gibbsPMF_apply,
    ProbabilityTheory.uniformPMF_apply, Fintype.card_fin]
  have hscore : ∀ b : Fin 2, ceScore k (ceThetaSeq t k) s b = 0 := fun b ↦ by
    simp [ceScore, ceThetaSeq, ceSin_t t]
  simp only [hscore, gibbsWeight_def, zero_div, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_div]
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

private lemma cePol_t (t : ℕ) (s : GlobalState ceS) :
    globalPolicy (fun k ↦ cePiParam k (ceThetaSeq t k)) s =
      ProbabilityTheory.uniformPMF (GlobalAction ceA) := by
  have hfun : (fun k ↦ cePiParam k (ceThetaSeq t k)) =
      fun k _ ↦ ProbabilityTheory.uniformPMF (ceA k) := by
    ext k s' a; rw [cePi_unif_t t k s']
  rw [hfun]; exact globalPolicy_uniformPMF s

private lemma ceLog_deriv (θ_k : EuclideanSpace ℝ (Fin 1)) (s : GlobalState ceS) (a_k : Fin 2) :
    let x := θ_k.ofLp 0
    let sgn : ℝ := if a_k = 0 then 1 else -1
    let th : ℝ := (Real.exp (Real.sin x) - Real.exp (-Real.sin x)) /
      (Real.exp (Real.sin x) + Real.exp (-Real.sin x))
    HasDerivAt (fun t : ℝ ↦ Real.log ((cePiParam 0 (WithLp.toLp 2 (fun _ ↦ t)) s a_k).toReal))
      (Real.cos x * (sgn - th)) x := by
  intro x sgn th
  have hlog_eq : (fun t : ℝ ↦
      Real.log ((cePiParam 0 (WithLp.toLp 2 (fun _ ↦ t)) s a_k).toReal)) =
      fun t : ℝ ↦ sgn * Real.sin t -
        Real.log (Real.exp (Real.sin t) + Real.exp (-Real.sin t)) := by
    ext t
    rw [show cePiParam 0 (WithLp.toLp 2 (fun _ ↦ t)) s =
      softmaxLocalPolicy ceScore (fun _ ↦ WithLp.toLp 2 (fun _ ↦ t)) 0 s from rfl,
      softmaxLocalPolicy_toReal_apply]
    have hden : ∑ b : Fin 2, Real.exp (ceScore 0 (WithLp.toLp 2 (fun _ ↦ t)) s b) =
        Real.exp (Real.sin t) + Real.exp (-Real.sin t) := by
      rw [Fin.sum_univ_two]; simp [ceScore]
    have hnum : Real.exp (ceScore 0 (WithLp.toLp 2 (fun _ ↦ t)) s a_k) =
        Real.exp (sgn * Real.sin t) := by
      fin_cases a_k <;> simp [ceScore, sgn]
    rw [hden, hnum, Real.log_div (Real.exp_pos _).ne'
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne', Real.log_exp]
  rw [hlog_eq]
  have hsin_d : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  have h1 : HasDerivAt (fun t : ℝ ↦ sgn * Real.sin t) (sgn * Real.cos x) x :=
    hsin_d.const_mul sgn
  have hexp_p : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.sin t))
      (Real.exp (Real.sin x) * Real.cos x) x := hsin_d.exp
  have hexp_m : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.sin t))
      (Real.exp (-Real.sin x) * (-Real.cos x)) x := hsin_d.neg.exp
  have hsum_pos : Real.exp (Real.sin x) + Real.exp (-Real.sin x) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp (Real.sin t) + Real.exp (-Real.sin t)))
      ((Real.exp (Real.sin x) * Real.cos x + Real.exp (-Real.sin x) * (-Real.cos x)) /
        (Real.exp (Real.sin x) + Real.exp (-Real.sin x))) x :=
    (hexp_p.add hexp_m).log hsum_pos
  convert h1.sub h2 using 1
  dsimp only [th]; field_simp [hsum_pos]; ring

private lemma ceGrad_formula (θ_k : EuclideanSpace ℝ (Fin 1)) (s : GlobalState ceS)
    (a_k : Fin 2) :
    gradient (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      Real.log ((cePiParam 0 θ' s a_k).toReal)) θ_k =
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        Real.cos (θ_k.ofLp 0) * ((if a_k = 0 then (1 : ℝ) else -1) -
          (Real.exp (Real.sin (θ_k.ofLp 0)) - Real.exp (-Real.sin (θ_k.ofLp 0))) /
            (Real.exp (Real.sin (θ_k.ofLp 0)) + Real.exp (-Real.sin (θ_k.ofLp 0))))) := by
  let c : ℝ := Real.cos (θ_k.ofLp 0) * ((if a_k = 0 then (1 : ℝ) else -1) -
    (Real.exp (Real.sin (θ_k.ofLp 0)) - Real.exp (-Real.sin (θ_k.ofLp 0))) /
      (Real.exp (Real.sin (θ_k.ofLp 0)) + Real.exp (-Real.sin (θ_k.ofLp 0))))
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hf : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log ((cePiParam 0 θ' s a_k).toReal)) =
      (fun t : ℝ ↦ Real.log ((cePiParam 0 (WithLp.toLp 2 (fun _ ↦ t)) s a_k).toReal)) ∘
        proj0 := by
    ext θ'
    have hpt : WithLp.toLp 2 (fun _ : Fin 1 ↦ proj0 θ') = θ' := by ext i; fin_cases i; rfl
    rw [Function.comp_apply, hpt]
  have hcomp : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 1) ↦
      Real.log ((cePiParam 0 θ' s a_k).toReal))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp proj0) θ_k := by
    rw [hf]
    exact (ceLog_deriv θ_k s a_k).hasFDerivAt.comp θ_k proj0.hasFDerivAt
  have hdual : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c).comp proj0 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 (fun _ ↦ c)) := by
    ext v; simp [proj0, PiLp.inner_apply]
  rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hcomp
  exact hcomp.gradient

private lemma ceLoc_smooth (s : GlobalState ceS) (a_k : Fin 2) :
    TauCeti.HasLipschitzGrad 3
      (fun θ_k : EuclideanSpace ℝ (Fin 1) ↦ Real.log ((cePiParam 0 θ_k s a_k).toReal))
      (gradient fun θ_k : EuclideanSpace ℝ (Fin 1) ↦
        Real.log ((cePiParam 0 θ_k s a_k).toReal)) := by
  let g' : ℝ → ℝ := fun x ↦
    Real.cos x * ((if a_k = 0 then (1 : ℝ) else -1) -
      (Real.exp (Real.sin x) - Real.exp (-Real.sin x)) /
        (Real.exp (Real.sin x) + Real.exp (-Real.sin x)))
  let g'' : ℝ → ℝ := fun x ↦
    -Real.sin x * ((if a_k = 0 then (1 : ℝ) else -1) -
      (Real.exp (Real.sin x) - Real.exp (-Real.sin x)) /
        (Real.exp (Real.sin x) + Real.exp (-Real.sin x))) -
    Real.cos x ^ 2 * (4 / (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2)
  have hderiv_g' : ∀ x : ℝ, HasDerivAt g' (g'' x) x := fun x ↦ by
    have hsum_pos : Real.exp (Real.sin x) + Real.exp (-Real.sin x) ≠ 0 :=
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have hsin_d := Real.hasDerivAt_sin x
    have hexp_p : HasDerivAt (fun t ↦ Real.exp (Real.sin t))
        (Real.exp (Real.sin x) * Real.cos x) x := hsin_d.exp
    have hexp_m : HasDerivAt (fun t ↦ Real.exp (-Real.sin t))
        (Real.exp (-Real.sin x) * (-Real.cos x)) x := hsin_d.neg.exp
    have hnum : HasDerivAt (fun t ↦ Real.exp (Real.sin t) - Real.exp (-Real.sin t))
        (Real.cos x * (Real.exp (Real.sin x) + Real.exp (-Real.sin x))) x := by
      convert hexp_p.sub hexp_m using 1; ring
    have hden : HasDerivAt (fun t ↦ Real.exp (Real.sin t) + Real.exp (-Real.sin t))
        (Real.cos x * (Real.exp (Real.sin x) - Real.exp (-Real.sin x))) x := by
      convert hexp_p.add hexp_m using 1; ring
    have hquot : HasDerivAt
        (fun t ↦ (Real.exp (Real.sin t) - Real.exp (-Real.sin t)) /
          (Real.exp (Real.sin t) + Real.exp (-Real.sin t)))
        (Real.cos x * (4 / (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2)) x := by
      convert hnum.div hden hsum_pos using 1
      have h1 : Real.exp (Real.sin x) * Real.exp (-Real.sin x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hsum_pos]
      calc Real.cos x * 4 = Real.cos x * (4 * 1) := by ring
        _ = Real.cos x * (4 * (Real.exp (Real.sin x) * Real.exp (-Real.sin x))) := by rw [h1]
        _ = _ := by ring
    have hfac : HasDerivAt (fun t ↦ (if a_k = 0 then (1 : ℝ) else -1) -
          (Real.exp (Real.sin t) - Real.exp (-Real.sin t)) /
            (Real.exp (Real.sin t) + Real.exp (-Real.sin t)))
        (-(Real.cos x * (4 / (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2))) x := by
      convert (hasDerivAt_const x _).sub hquot using 1; ring
    convert (Real.hasDerivAt_cos x).mul hfac using 1; dsimp only [g'']; ring
  have hg''_bdd : ∀ x : ℝ, |g'' x| ≤ 3 := fun x ↦ by
    have hsum_pos : 0 < Real.exp (Real.sin x) + Real.exp (-Real.sin x) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hth_abs : |(Real.exp (Real.sin x) - Real.exp (-Real.sin x)) /
        (Real.exp (Real.sin x) + Real.exp (-Real.sin x))| ≤ 1 := by
      rw [abs_div, abs_of_pos hsum_pos, div_le_one hsum_pos]
      exact abs_sub_le_iff.mpr
        ⟨by linarith [Real.exp_pos (-Real.sin x)], by linarith [Real.exp_pos (Real.sin x)]⟩
    have hsgn_abs : |(if a_k = 0 then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
    have hdiff_abs : |(if a_k = 0 then (1 : ℝ) else -1) -
        (Real.exp (Real.sin x) - Real.exp (-Real.sin x)) /
          (Real.exp (Real.sin x) + Real.exp (-Real.sin x))| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hsech : 4 / (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2 ≤ 1 := by
      have h1 : Real.exp (Real.sin x) * Real.exp (-Real.sin x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsq : 4 ≤ (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (Real.sin x) - Real.exp (-Real.sin x)), h1]
      exact (div_le_one (sq_pos_of_pos hsum_pos)).mpr hsq
    have h4pos : 0 ≤ 4 / (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2 := by positivity
    have ht1 : |-Real.sin x * ((if a_k = 0 then (1 : ℝ) else -1) -
        (Real.exp (Real.sin x) - Real.exp (-Real.sin x)) /
          (Real.exp (Real.sin x) + Real.exp (-Real.sin x)))| ≤ 2 := by
      rw [abs_mul, abs_neg]
      calc |Real.sin x| * _ ≤ 1 * 2 :=
            mul_le_mul (Real.abs_sin_le_one x) hdiff_abs (abs_nonneg _) zero_le_one
        _ = 2 := by ring
    have ht2 : |Real.cos x ^ 2 *
        (4 / (Real.exp (Real.sin x) + Real.exp (-Real.sin x)) ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg h4pos]
      exact (mul_le_mul (Real.cos_sq_le_one x) hsech h4pos zero_le_one).trans_eq (mul_one _)
    dsimp only [g'']; exact (abs_sub _ _).trans (by linarith)
  have hdiff_all : Differentiable ℝ (fun θ_k : EuclideanSpace ℝ (Fin 1) ↦
      Real.log ((cePiParam 0 θ_k s a_k).toReal)) := fun θ_k ↦ by
    let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hf : (fun θ' : EuclideanSpace ℝ (Fin 1) ↦ Real.log ((cePiParam 0 θ' s a_k).toReal)) =
        (fun t : ℝ ↦ Real.log ((cePiParam 0 (WithLp.toLp 2 (fun _ ↦ t)) s a_k).toReal)) ∘
          proj0 := by
      ext θ'
      have hpt : WithLp.toLp 2 (fun _ : Fin 1 ↦ proj0 θ') = θ' := by ext i; fin_cases i; rfl
      rw [Function.comp_apply, hpt]
    rw [hf]; exact (ceLog_deriv θ_k s a_k).differentiableAt.comp θ_k proj0.differentiableAt
  refine hasLipschitzGrad_of_differentiable_lipschitzGradient (by norm_num) hdiff_all fun θ₁ θ₂ ↦ ?_
  rw [ceGrad_formula θ₁ s a_k, ceGrad_formula θ₂ s a_k]
  have hnorm_lhs : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ g' (θ₁.ofLp 0)) -
      WithLp.toLp 2 (fun _ : Fin 1 ↦ g' (θ₂.ofLp 0))‖ =
      |g' (θ₁.ofLp 0) - g' (θ₂.ofLp 0)| := by
    rw [← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_rhs : ‖θ₁ - θ₂‖ = |θ₁.ofLp 0 - θ₂.ofLp 0| := by
    rw [← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_lhs, hnorm_rhs]
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hderiv_g' x).hasDerivWithinAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hg''_bdd x)
    (Set.mem_univ (θ₂.ofLp 0)) (Set.mem_univ (θ₁.ofLp 0))

private lemma ceSmooth (s : GlobalState ceS) (a : GlobalAction ceA) :
    TauCeti.HasLipschitzGrad 3
      (fun θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ↦
        Real.log ((globalPolicy (fun k ↦ cePiParam k (θ.ofLp k)) s a).toReal))
      (gradient fun θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ↦
        Real.log ((globalPolicy (fun k ↦ cePiParam k (θ.ofLp k)) s a).toReal)) :=
  hasLipschitzGrad_log_globalPolicy_of_local cePiParam s a (by norm_num)
    (fun j θ_j ↦ softmaxLocalPolicy_ne_zero ceScore (fun _ ↦ θ_j) j s (a j))
    (fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact ceLoc_smooth s (a 0))

private lemma ceUnivA :
    (Finset.univ : Finset (GlobalAction ceA)) = {(fun _ ↦ 0), (fun _ ↦ 1)} := by
  ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have ha : a 0 = 0 ∨ a 0 = 1 := by
    obtain ⟨n, hn⟩ := a 0
    match n, hn with
    | 0, _ => left; rfl
    | 1, _ => right; rfl
  rcases ha with h | h
  · left; ext j; rw [Subsingleton.elim j 0, h]
  · right; ext j; rw [Subsingleton.elim j 0, h]

private lemma ceV_star :
    expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu =
      1 / (1 - ceGamma) := by
  have hfp : ProbabilityTheory.randPolicyBellmanOp (globalTrans ceP)
      (fun s' a' ↦ ceR 0 (s' 0) (a' 0)) ceGamma (globalPolicy cePiStar)
      (fun _ ↦ 1 / (1 - ceGamma)) = fun _ ↦ 1 / (1 - ceGamma) := by
    ext s
    rw [randPolicyBellmanOp_apply]
    have ha_one : ∀ a : GlobalAction ceA, (globalPolicy cePiStar s a).toReal =
        if a 0 = 0 then 1 else 0 := fun a ↦ by
      rw [globalPolicy_toReal_apply, Fin.prod_univ_one]
      simp only [cePiStar, PMF.pure_apply]; split_ifs <;> simp
    have hasum : ∑ a : GlobalAction ceA, (globalPolicy cePiStar s a).toReal *
        ProbabilityTheory.bellmanActionVal (globalTrans ceP)
          (fun s' a' ↦ ceR 0 (s' 0) (a' 0)) ceGamma (fun _ ↦ 1 / (1 - ceGamma)) s a =
        1 + ceGamma * (1 / (1 - ceGamma)) := by
      let a0 : GlobalAction ceA := fun _ ↦ 0
      rw [Finset.sum_eq_single a0]
      · have ha0 : (globalPolicy cePiStar s a0).toReal = 1 := by rw [ha_one]; simp [a0]
        rw [ha0, one_mul, bellmanActionVal_def]
        simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
        simp [ceR, a0]
      · intro a _ hne
        have ha0 : a 0 ≠ 0 := fun h0 ↦ hne (funext fun j ↦ by rw [Subsingleton.elim j 0, h0])
        rw [ha_one a, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), zero_mul]
      · intro ha0; exact absurd (Finset.mem_univ a0) ha0
    rw [hasum]; field_simp [sub_ne_zero.mpr ceGamma_lt_one.ne']; ring
  have hlocV : localValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar 0 =
      fun _ ↦ 1 / (1 - ceGamma) := by
    rw [localValue_def]; exact (ProbabilityTheory.randPolicyValue_unique _ _ _ _ _ hfp).symm
  rw [expectedGlobalValue_def]
  simp_rw [globalValue_def, Fintype.card_fin, Fin.sum_univ_one, hlocV, Nat.cast_one, div_one,
    one_mul, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma ceLocV_t (t : ℕ) :
    localValue ceP ceR ceGamma_nonneg ceGamma_lt_one (fun k ↦ cePiParam k (ceThetaSeq t k)) 0 =
      fun _ ↦ 1 / (2 * (1 - ceGamma)) := by
  have hfp : ProbabilityTheory.randPolicyBellmanOp (globalTrans ceP)
      (fun s' a' ↦ ceR 0 (s' 0) (a' 0)) ceGamma
      (globalPolicy fun k ↦ cePiParam k (ceThetaSeq t k))
      (fun _ ↦ 1 / (2 * (1 - ceGamma))) = fun _ ↦ 1 / (2 * (1 - ceGamma)) := by
    ext s
    rw [randPolicyBellmanOp_apply]
    have hev : ∀ a : GlobalAction ceA,
        (globalPolicy (fun k ↦ cePiParam k (ceThetaSeq t k)) s a).toReal = 1 / 2 := fun a ↦ by
      rw [cePol_t, ProbabilityTheory.toReal_uniformPMF_apply, ceCardA]; norm_num
    have hbell : ∀ a : GlobalAction ceA,
        ProbabilityTheory.bellmanActionVal (globalTrans ceP)
          (fun s' a' ↦ ceR 0 (s' 0) (a' 0)) ceGamma (fun _ ↦ 1 / (2 * (1 - ceGamma))) s a =
          (if a 0 = 0 then 1 else 0) + ceGamma * (1 / (2 * (1 - ceGamma))) := fun a ↦ by
      rw [bellmanActionVal_def]
      simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, ceR]
    simp_rw [hev, hbell]
    have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) :=
      fun h ↦ by have := congrFun h 0; simp at this
    rw [ceUnivA, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [sub_ne_zero.mpr ceGamma_lt_one.ne']; ring
  rw [localValue_def]; exact (ProbabilityTheory.randPolicyValue_unique _ _ _ _ _ hfp).symm

private lemma ceV_t (t : ℕ) :
    expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
        (fun k ↦ cePiParam k (ceThetaSeq t k)) ceMu = 1 / (2 * (1 - ceGamma)) := by
  rw [expectedGlobalValue_def]
  simp_rw [globalValue_def, Fintype.card_fin, Fin.sum_univ_one, ceLocV_t t, Nat.cast_one, div_one,
    one_mul, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma ceV_loc_eq (t : ℕ) (k : Fin 1) (s : GlobalState ceS) :
    localValue ceP ceR ceGamma_nonneg ceGamma_lt_one (fun k ↦ cePiParam k (ceThetaSeq t k)) k s =
      1 / (2 * (1 - ceGamma)) := by
  obtain rfl : k = 0 := Subsingleton.elim k 0; rw [ceLocV_t t]

private lemma ceQ_eq (t : ℕ) (k : Fin 1) (s : GlobalState ceS) (a : GlobalAction ceA) :
    localQ ceP ceR ceGamma_nonneg ceGamma_lt_one (fun k ↦ cePiParam k (ceThetaSeq t k)) k s a =
      (if a 0 = 0 then 1 else 0) + ceGamma * (1 / (2 * (1 - ceGamma))) := by
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [localQ_eq_add_sum, ceLocV_t t]
  simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, ceR]

private lemma ceAdv_eq (t : ℕ) (k : Fin 1) (s : GlobalState ceS) (a : GlobalAction ceA) :
    localAdvantage ceP ceR ceGamma_nonneg ceGamma_lt_one
        (fun k ↦ cePiParam k (ceThetaSeq t k)) k s a =
      if a 0 = 0 then (1 / 2 : ℝ) else -(1 / 2) := by
  rw [localAdvantage_def, ceQ_eq, ceV_loc_eq]
  split_ifs <;> · field_simp [sub_ne_zero.mpr ceGamma_lt_one.ne']; ring

private lemma ceScore_loc_eq (t : ℕ) (k : Fin 1) (s : GlobalState ceS) (a_k : Fin 2) :
    localScoreGrad cePiParam (ceThetaSeq t) k s a_k =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if a_k = 0 then (1 : ℝ) else -1) := by
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [localScoreGrad_def, ceGrad_formula]
  ext i
  simp only [ceThetaSeq, ceSin_t t, ceCos_t t, neg_zero, Real.exp_zero, sub_self, zero_div,
    sub_zero, one_mul]

private lemma ceGap_const (t : Fin 100) :
    expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
      expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
        (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) ceMu = 1 / (2 * (1 - ceGamma)) := by
  rw [ceV_star, ceV_t t.1]; field_simp [sub_ne_zero.mpr ceGamma_lt_one.ne']; ring

private lemma ceGap_inf :
    Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
      expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
        expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) ceMu) = 1 / (2 * (1 - ceGamma)) := by
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 100))).trans_eq (ceGap_const 0)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun t _ ↦ (ceGap_const t).ge

private lemma ceRate_lt_gap :
    ((1 : ℝ) / (1 - ceGamma)) * Real.sqrt (2 * 3 * Real.log 2 / (100 : ℝ)) <
      1 / (2 * (1 - ceGamma)) := by
  have h1γ_pos : 0 < 1 - ceGamma := sub_pos.mpr ceGamma_lt_one
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hsqrt_lt : Real.sqrt (2 * 3 * Real.log 2 / 100) < 1 / 2 := by
    have hrad : 2 * 3 * Real.log 2 / 100 < (1 / 2 : ℝ) ^ 2 := by norm_num; linarith
    calc Real.sqrt (2 * 3 * Real.log 2 / 100)
        < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hrad
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  calc ((1 : ℝ) / (1 - ceGamma)) * Real.sqrt (2 * 3 * Real.log 2 / 100)
      < ((1 : ℝ) / (1 - ceGamma)) * (1 / 2) :=
        mul_lt_mul_of_pos_left hsqrt_lt (one_div_pos.mpr h1γ_pos)
    _ = 1 / (2 * (1 - ceGamma)) := by rw [one_div_mul_one_div, mul_comm (1 - ceGamma) 2]

private lemma ceW_norm (t : Fin 100) (k : Fin 1) : ‖ceWSeq t k‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [ceWSeq]; norm_num

private lemma ceTheta_step (t : Fin 100) :
    ceThetaSeq (t.1 + 1) = decentralizedNPGStep ceEta ceGamma (ceThetaSeq t.1) (ceWSeq t) := by
  ext k i
  simp only [decentralizedNPGStep_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ceEta_div_one_sub, ceThetaSeq, ceWSeq]
  push_cast; ring

/-! ### Theorem 9 Unscaled Step-Size Erratum Counterexample -/

/-- **Theorem 9 unscaled step-size erratum counterexample**:
there exists a genuine connected multi-agent softmax MDP ($K = 1$, $|\mathcal{S}| = 1$,
$|\mathcal{A}| = 2$, $d = 1$, $T = 100$, $W = 1$, $\delta = 3$, $\kappa' = 2$,
$\gamma \in (0, 1)$) satisfying all assumptions of Theorem 9 (`LocalPolicyAssm`,
`QExpDecayProp` with $c = 0$, `VExpDecayProp` with $c' = 0$, uniform $\pi^{(0)}$,
`TauCeti.HasLipschitzGrad 3` of $\log \pi_\theta$, ball optimality with $\varepsilon_{\mathrm{bias}}
= 0$ and $\varepsilon_{\mathrm{stat}} = 0$, and score-covariance concentrability $\kappa' = 2$)
under Algorithm `\ref{alg:npg}` with the paper's unscaled step size
$\eta = \sqrt{\frac{2 \log |\mathcal{A}|}{\delta K W^2 T}}$, for which the conclusion
`\eqref{eq:thm}` strictly fails. -/
theorem thm9_unscaled_stepsize_counterexample :
    ∃ (G : SimpleGraph (Fin 1))
      (P : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) →
        GlobalAction (fun _ : Fin 1 ↦ Fin 2) → PMF Unit)
      (r_rew : ∀ _ : Fin 1, Unit → Fin 2 → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
      (π_star : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) → PMF (Fin 2))
      (μ : PMF (GlobalState (fun _ : Fin 1 ↦ Unit)))
      (ν : PMF (GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 2)))
      (μ_ref : PMF (GlobalState (fun _ : Fin 1 ↦ Unit)))
      (ν_ref : PMF (GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 2)))
      (s_ref : GlobalState (fun _ : Fin 1 ↦ Unit))
      (activeCoords : Fin 1 → Finset (Fin 1))
      (πParam : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) →
        GlobalState (fun _ : Fin 1 ↦ Unit) → PMF (Fin 2))
      (θ_seq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (w_seq w_star : Fin 100 → Fin 1 → EuclideanSpace ℝ (Fin 1)),
      G.Connected ∧
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      (∀ k : Fin 1, restrictCoords (activeCoords k)ᶜ (θ_seq 0 k) = 0) ∧
      (∀ s, globalPolicy (fun k ↦ πParam k (θ_seq 0 k)) s =
        ProbabilityTheory.uniformPMF (GlobalAction (fun _ : Fin 1 ↦ Fin 2))) ∧
      (∀ (k : Fin 1) (θ_k : EuclideanSpace ℝ (Fin 1)) (s : GlobalState (fun _ : Fin 1 ↦ Unit))
        (a_k : Fin 2), πParam k θ_k s a_k ≠ 0) ∧
      (∀ t : Fin 100,
        let η := Real.sqrt (2 * Real.log (Fintype.card (GlobalAction (fun _ : Fin 1 ↦ Fin 2)) : ℝ) /
          (3 * (Fintype.card (Fin 1) : ℝ) * (1 : ℝ) ^ 2 * (100 : ℝ)))
        θ_seq (t.1 + 1) = decentralizedNPGStep η γ (θ_seq t.1) (w_seq t)) ∧
      (∀ (t : Fin 100) (k : Fin 1), restrictCoords (activeCoords k)ᶜ (w_seq t k) = 0) ∧
      (∀ (t : Fin 100) (k : Fin 1), ‖w_seq t k‖ ≤ 1) ∧
      (∀ (t : Fin 100) (k : Fin 1), ‖w_star t k‖ ≤ 1) ∧
      LocalPolicyAssm G πParam
        (fun k θ_k s a_k ↦ restrictCoords (activeCoords k)
          (gradient (fun θ' ↦ Real.log ((πParam k θ' s a_k).toReal)) θ_k))
        (fun k θ_k ↦ restrictCoords (activeCoords k)ᶜ θ_k = 0) 0 ∧
      (∀ t : Fin 100, QExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 0) ∧
      (∀ t : Fin 100, VExpDecayProp G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 0) ∧
      (∀ (t : Fin 100) (k : Fin 1) (u : EuclideanSpace ℝ (Fin 1)), ‖u‖ ≤ 1 →
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_star t k) ≤
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k u) ∧
      (∀ (t : Fin 100) (k : Fin 1) (u : EuclideanSpace ℝ (Fin 1)),
        localScoreCovQuad (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k u ≤
        2 * localScoreCovQuad (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (fun sa ↦ (ν sa).toReal) k u) ∧
      (∀ (s : GlobalState (fun _ : Fin 1 ↦ Unit)) (a : GlobalAction (fun _ : Fin 1 ↦ Fin 2)),
        TauCeti.HasLipschitzGrad 3
          (fun θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ↦
            Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))
          (gradient fun θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ↦
            Real.log ((globalPolicy (fun k ↦ πParam k (θ.ofLp k)) s a).toReal))) ∧
      (∀ (t : Fin 100) (k : Fin 1),
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) k (w_star t k) ≤ 0) ∧
      (∀ (t : Fin 100) (k : Fin 1),
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k (w_seq t k) -
        localizedLoss
          (localizedAdvantage G P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) 0 μ_ref ν_ref)
          (localizedScoreGrad G activeCoords πParam 0 s_ref (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) ν) k
          (w_star t k) ≤ 0) ∧
      ((1 : ℝ) / (1 - γ)) *
          Real.sqrt (2 * 3 * Real.log (maxActionCard (fun _ : Fin 1 ↦ Fin 2) : ℝ) / (100 : ℝ)) +
          Real.sqrt (2 * 0 / (1 - γ) ^ 3) + Real.sqrt 0 / (1 - γ) +
          (0 * 0 ^ (0 + 1) + 0 * 0 ^ (0 + 1)) / (1 - γ) <
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (fun k ↦ πParam k (θ_seq t.1 k)) μ) := by
  have hconn : ceG.Connected := ⟨fun i j ↦ by fin_cases i; fin_cases j; exact Reachable.refl 0⟩
  have hlocalPol : LocalPolicyAssm ceG cePiParam
      (fun k θ_k s a_k ↦ restrictCoords (ceActiveCoords k)
        (gradient (fun θ' ↦ Real.log ((cePiParam k θ' s a_k).toReal)) θ_k))
      (fun k θ_k ↦ restrictCoords (ceActiveCoords k)ᶜ θ_k = 0) 0 := by
    rw [localPolicyAssm_def]
    exact ⟨fun _ _ _ s s' _ ↦ by rw [Subsingleton.elim s s'],
      fun _ _ _ s s' _ _ ↦ by rw [Subsingleton.elim s s']⟩
  have hQ_dec : ∀ t : Fin 100,
      QExpDecayProp ceG ceP ceR ceGamma_nonneg ceGamma_lt_one
        (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0 0 := fun t ↦ by
    rw [qExpDecayProp_def]
    intro k rad s s' a a' _ ha
    have hak : a k = a' k := ha k (self_mem_ball ceG k rad)
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [ceQ_eq t.1 0 s a, ceQ_eq t.1 0 s' a', hak, sub_self, abs_zero, zero_mul]
  have hV_dec : ∀ t : Fin 100,
      VExpDecayProp ceG ceP ceR ceGamma_nonneg ceGamma_lt_one
        (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0 0 := fun t ↦ by
    rw [vExpDecayProp_def]
    intro k rad s s' _; rw [ceV_loc_eq t.1 k s, ceV_loc_eq t.1 k s', sub_self, abs_zero, zero_mul]
  have hA_loc_eq : ∀ (t : Fin 100) (k : Fin 1) (s : GlobalState ceS) (a : GlobalAction ceA),
      localizedAdvantage ceG ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0 ceMu ceNu k s a =
        if a 0 = 0 then (1 / 2 : ℝ) else -(1 / 2) := fun t k s a ↦ by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [localizedAdvantage_def, localizedQ_def, localizedValue_def]
    have hq_sp : ∀ sa' : GlobalState ceS × GlobalAction ceA,
        localQ ceP ceR ceGamma_nonneg ceGamma_lt_one (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0
          (ProbabilityTheory.spliceConfig (ball ceG 0 0) s sa'.1)
          (ProbabilityTheory.spliceConfig (ball ceG 0 0) a sa'.2) =
          (if a 0 = 0 then 1 else 0) + ceGamma * (1 / (2 * (1 - ceGamma))) := fun sa' ↦ by
      rw [ceQ_eq, ProbabilityTheory.spliceConfig_of_mem (self_mem_ball ceG 0 0)]
    have hv_sp : ∀ s' : GlobalState ceS,
        localValue ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0
          (ProbabilityTheory.spliceConfig (ball ceG 0 0) s s') = 1 / (2 * (1 - ceGamma)) :=
      fun s' ↦ ceV_loc_eq t.1 0 _
    simp_rw [hq_sp, hv_sp, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    split_ifs <;> · field_simp [sub_ne_zero.mpr ceGamma_lt_one.ne']; ring
  have hg_loc_eq : ∀ (t : Fin 100) (k : Fin 1) (s : GlobalState ceS) (a_k : Fin 2),
      localizedScoreGrad ceG ceActiveCoords cePiParam 0 ceSRef (ceThetaSeq t.1) k s a_k =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ if a_k = 0 then (1 : ℝ) else -1) :=
    fun t k s a_k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [localizedScoreGrad_def, truncLocalScoreGrad_def, ceScore_loc_eq]
      ext i; fin_cases i; dsimp only [ceActiveCoords]; simp
  have hinner_eq : ∀ (t : Fin 100) (k : Fin 1) (s : GlobalState ceS) (a : GlobalAction ceA)
      (u : EuclideanSpace ℝ (Fin 1)),
      inner ℝ (localizedScoreGrad ceG ceActiveCoords cePiParam 0 ceSRef (ceThetaSeq t.1) k s
          (a k)) u = (if a 0 = 0 then (1 : ℝ) else -1) * u.ofLp 0 := fun t k s a u ↦ by
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [hg_loc_eq, PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
  have hloss_w : ∀ (t : Fin 100) (k : Fin 1) (dist_sa : GlobalState ceS × GlobalAction ceA → ℝ),
      localizedLoss
        (localizedAdvantage ceG ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0 ceMu ceNu)
        (localizedScoreGrad ceG ceActiveCoords cePiParam 0 ceSRef (ceThetaSeq t.1))
        dist_sa k (ceWSeq t k) = 0 := fun t k dist_sa ↦ by
    rw [localizedLoss_def]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hA_loc_eq, hinner_eq, show (ceWSeq t k).ofLp 0 = 1 / 2 from rfl]
    split_ifs <;> ring
  have hloss_nn : ∀ (t : Fin 100) (k : Fin 1) (u : EuclideanSpace ℝ (Fin 1)),
      0 ≤ localizedLoss
        (localizedAdvantage ceG ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) 0 ceMu ceNu)
        (localizedScoreGrad ceG ceActiveCoords cePiParam 0 ceSRef (ceThetaSeq t.1))
        (stateActionVisitation ceP ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) ceNu) k u := fun t k u ↦ by
    rw [localizedLoss_def]
    exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg (stateActionVisitation_nonneg ceP ceGamma_nonneg ceGamma_lt_one _ ceNu (s, a))
        (sq_nonneg _)
  have hcov : ∀ (t : Fin 100) (k : Fin 1) (u : EuclideanSpace ℝ (Fin 1)),
      localScoreCovQuad (localizedScoreGrad ceG ceActiveCoords cePiParam 0 ceSRef (ceThetaSeq t.1))
        (stateActionDist ceP ceGamma_nonneg ceGamma_lt_one cePiStar ceMu) k u ≤
      2 * localScoreCovQuad
        (localizedScoreGrad ceG ceActiveCoords cePiParam 0 ceSRef (ceThetaSeq t.1))
        (fun sa ↦ (ceNu sa).toReal) k u := fun t k u ↦ by
    rw [localScoreCovQuad_def, localScoreCovQuad_def]
    simp_rw [hinner_eq]
    have hsq : ∀ a : GlobalAction ceA,
        ((if a 0 = 0 then (1 : ℝ) else -1) * u.ofLp 0) ^ 2 = u.ofLp 0 ^ 2 := fun a ↦ by
      split_ifs <;> ring
    simp_rw [hsq, ← Finset.sum_mul, sum_stateActionDist_eq_one,
      (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal_eq_one ceNu), one_mul]
    nlinarith [sq_nonneg (u.ofLp 0)]
  have hineq :
      ((1 : ℝ) / (1 - ceGamma)) *
          Real.sqrt (2 * 3 * Real.log (maxActionCard ceA : ℝ) / (100 : ℝ)) +
          Real.sqrt (2 * 0 / (1 - ceGamma) ^ 3) + Real.sqrt 0 / (1 - ceGamma) +
          (0 * 0 ^ (0 + 1) + 0 * 0 ^ (0 + 1)) / (1 - ceGamma) <
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
          expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
            expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
              (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) ceMu) := by
    rw [ceGap_inf, ceMaxA]
    simpa only [mul_zero, zero_div, Real.sqrt_zero, zero_pow (Nat.succ_ne_zero 0), add_zero,
      Nat.cast_ofNat] using ceRate_lt_gap
  refine ⟨ceG, ceP, ceR, ceGamma, ceGamma_nonneg, ceGamma_lt_one, cePiStar, ceMu, ceNu, ceMu,
    ceNu, ceSRef, ceActiveCoords, cePiParam, ceThetaSeq, ceWSeq, ceWSeq, hconn,
    fun k _ a_k ↦ by dsimp only [ceR]; split_ifs <;> norm_num,
    fun k ↦ by ext i; fin_cases i; simp [ceActiveCoords],
    cePol_t 0,
    fun k θ_k s a_k ↦ softmaxLocalPolicy_ne_zero ceScore (fun _ ↦ θ_k) k s a_k,
    ceTheta_step,
    fun _ k ↦ by ext i; fin_cases i; simp [ceActiveCoords],
    ceW_norm, ceW_norm, hlocalPol, hQ_dec, hV_dec,
    fun t k u _ ↦ (hloss_w t k _).le.trans (hloss_nn t k u),
    hcov, ceSmooth,
    fun t k ↦ (hloss_w t k _).le,
    fun t k ↦ by rw [hloss_w t k _, sub_self],
    hineq⟩

/-! ### Section 3 (`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`) Erratum -/

/-- **Section 3 (`\eqref{eq:npg_update2}`, `\eqref{eq:agar}`, `\eqref{eq:gua}`) unscaled step-size
erratum counterexample**: there exists a genuine softmax MDP ($K = 1$, $|\mathcal{S}| = 1$,
$|\mathcal{A}| = 2$, $d = 1$, $T = 100$, $W = 1$, $\delta = 3$, $\kappa = 1$,
$\gamma \in (0, 1)$) satisfying every assumption of Section 3 (`TauCeti.HasLipschitzGrad 3` of
$\log \pi_\theta$, uniform $\pi^{(0)}$, ball optimality with $\varepsilon_{\mathrm{bias}} = 0$
and $\varepsilon_{\mathrm{stat}} = 0$, and score-covariance concentrability $\kappa = 1$) under
the centralized NPG update `\eqref{eq:npg_update2}`
$\theta^{(t+1)} = \theta^{(t)} + \frac{\eta}{1 - \gamma} w^{(t)}$ with the paper's unscaled step
size $\eta = \sqrt{\frac{2 \log |\mathcal{A}|}{\delta W^2 T}} =
\sqrt{\frac{2 \log |\mathcal{A}|}{\delta K W^2 T}}$, for which both `\eqref{eq:agar}` and
`\eqref{eq:gua}` strictly fail. -/
theorem centralized_npg_unscaled_stepsize_counterexample :
    ∃ (P : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) →
        GlobalAction (fun _ : Fin 1 ↦ Fin 2) → PMF Unit)
      (r_rew : ∀ _ : Fin 1, Unit → Fin 2 → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
      (π_star : ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) → PMF (Fin 2))
      (μ : PMF (GlobalState (fun _ : Fin 1 ↦ Unit)))
      (ν : PMF (GlobalState (fun _ : Fin 1 ↦ Unit) × GlobalAction (fun _ : Fin 1 ↦ Fin 2)))
      (πParam : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) →
        ∀ _ : Fin 1, GlobalState (fun _ : Fin 1 ↦ Unit) → PMF (Fin 2))
      (θ_seq : ℕ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))
      (w_seq w_star : Fin 100 → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))),
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      (∀ s, globalPolicy (πParam (θ_seq 0)) s =
        ProbabilityTheory.uniformPMF (GlobalAction (fun _ : Fin 1 ↦ Fin 2))) ∧
      (∀ (θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)))
        (s : GlobalState (fun _ : Fin 1 ↦ Unit)) (a : GlobalAction (fun _ : Fin 1 ↦ Fin 2)),
        globalPolicy (πParam θ) s a ≠ 0) ∧
      (∀ t : Fin 100,
        let η := Real.sqrt (2 * Real.log (Fintype.card (GlobalAction (fun _ : Fin 1 ↦ Fin 2)) : ℝ) /
          (3 * (1 : ℝ) ^ 2 * (100 : ℝ)))
        θ_seq (t.1 + 1) = centralizedNPGStep η γ (θ_seq t.1) (w_seq t)) ∧
      (∀ t : Fin 100, ‖w_seq t‖ ≤ 1) ∧
      (∀ t : Fin 100, ‖w_star t‖ ≤ Real.sqrt (Fintype.card (Fin 1) : ℝ) * 1) ∧
      (∀ (t : Fin 100) (u : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))),
        ‖u‖ ≤ Real.sqrt (Fintype.card (Fin 1) : ℝ) * 1 →
        centralizedLoss (globalAdvantage P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_star t) ≤
        centralizedLoss (globalAdvantage P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) u) ∧
      (∀ (t : Fin 100) (w : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))),
        centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) w ≤
        1 * centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq t.1))
          (fun sa ↦ (ν sa).toReal) w) ∧
      (∀ (s : GlobalState (fun _ : Fin 1 ↦ Unit)) (a : GlobalAction (fun _ : Fin 1 ↦ Fin 2)),
        TauCeti.HasLipschitzGrad 3
          (fun θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ↦
            Real.log ((globalPolicy (πParam θ) s a).toReal))
          (gradient fun θ : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ↦
            Real.log ((globalPolicy (πParam θ) s a).toReal))) ∧
      (∀ t : Fin 100,
        centralizedLoss (globalAdvantage P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionDist P hγ₀ hγ₁ π_star μ) (w_star t) ≤ 0) ∧
      (∀ t : Fin 100,
        centralizedLoss (globalAdvantage P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_seq t) -
        centralizedLoss (globalAdvantage P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)))
          (centralizedScoreGrad πParam (θ_seq t.1))
          (stateActionVisitation P hγ₀ hγ₁ (πParam (θ_seq t.1)) ν) (w_star t) ≤ 0) ∧
      ((1 : ℝ) / (1 - γ)) *
          Real.sqrt (2 * 3 * Real.log (Fintype.card (GlobalAction (fun _ : Fin 1 ↦ Fin 2)) : ℝ) /
            (100 : ℝ)) +
          Real.sqrt (1 * 0 / (1 - γ) ^ 3) + Real.sqrt 0 / (1 - γ) <
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)) μ) ∧
      ((1 : ℝ) * (Fintype.card (Fin 1) : ℝ) / (1 - γ)) *
          Real.sqrt (2 * 3 * Real.log (maxActionCard (fun _ : Fin 1 ↦ Fin 2) : ℝ) / (100 : ℝ)) +
          Real.sqrt (1 * 0 / (1 - γ) ^ 3) + Real.sqrt 0 / (1 - γ) <
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
          expectedGlobalValue P r_rew hγ₀ hγ₁ π_star μ -
            expectedGlobalValue P r_rew hγ₀ hγ₁ (πParam (θ_seq t.1)) μ) := by
  let E := PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1))
  let πParam : E → ∀ _ : Fin 1, GlobalState ceS → PMF (Fin 2) :=
    fun θ k ↦ cePiParam k (θ.ofLp k)
  let θ_seq : ℕ → E := fun t ↦ WithLp.toLp 2 (ceThetaSeq t)
  let w_seq : Fin 100 → E := fun t ↦ WithLp.toLp 2 (ceWSeq t)
  have hθ_step : ∀ t : Fin 100,
      let η := Real.sqrt (2 * Real.log (Fintype.card (GlobalAction ceA) : ℝ) /
        (3 * (1 : ℝ) ^ 2 * (100 : ℝ)))
      θ_seq (t.1 + 1) = centralizedNPGStep η ceGamma (θ_seq t.1) (w_seq t) := fun t ↦ by
    have hη_eq : Real.sqrt (2 * Real.log (Fintype.card (GlobalAction ceA) : ℝ) /
        (3 * (1 : ℝ) ^ 2 * (100 : ℝ))) = ceEta := by
      simp [ceEta]
    rw [hη_eq]
    ext k i
    have hk := congrFun (ceTheta_step t) k
    dsimp only [θ_seq, w_seq]
    rw [hk, decentralizedNPGStep_def, centralizedNPGStep_def, PiLp.add_apply, PiLp.smul_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply,
      PiLp.smul_apply]
  have hw_norm : ∀ t : Fin 100, ‖w_seq t‖ ≤ 1 := fun t ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (ceW_norm t 0) 2
    simpa using h0
  have hgrad_eq : ∀ (t : Fin 100) (s : GlobalState ceS) (a : GlobalAction ceA) (u : E),
      inner ℝ (centralizedScoreGrad πParam (θ_seq t.1) s a) u =
        (if a 0 = 0 then (1 : ℝ) else -1) * (u.ofLp 0).ofLp 0 := fun t s a u ↦ by
    have hdiff : DifferentiableAt ℝ
        (fun θ' : E ↦ Real.log ((globalPolicy (fun j ↦ cePiParam j (θ'.ofLp j)) s a).toReal))
        (WithLp.toLp 2 (ceThetaSeq t.1)) :=
      ((ceSmooth s a).hasFDerivAt (WithLp.toLp 2 (ceThetaSeq t.1))).differentiableAt
    have hcoord := gradient_log_globalPolicy_ofLp_eq cePiParam (ceThetaSeq t.1) s a
      (fun j θ_j ↦ softmaxLocalPolicy_ne_zero ceScore (fun _ ↦ θ_j) j s (a j)) hdiff 0
    rw [PiLp.inner_apply, Fin.sum_univ_one, centralizedScoreGrad_def]
    change inner ℝ ((gradient (fun θ' : E ↦
      Real.log ((globalPolicy (fun j ↦ cePiParam j (θ'.ofLp j)) s a).toReal))
      (WithLp.toLp 2 (ceThetaSeq t.1))).ofLp 0) (u.ofLp 0) = _
    rw [hcoord, ceScore_loc_eq, PiLp.inner_apply, Fin.sum_univ_one]
    simp [mul_comm]
  have hadv_eq : ∀ (t : Fin 100) (s : GlobalState ceS) (a : GlobalAction ceA),
      globalAdvantage ceP ceR ceGamma_nonneg ceGamma_lt_one (πParam (θ_seq t.1)) s a =
        if a 0 = 0 then (1 / 2 : ℝ) else -(1 / 2) := fun t s a ↦ by
    rw [globalAdvantage_def, Fintype.card_fin, Nat.cast_one, div_one, Fin.sum_univ_one,
      one_mul, ceAdv_eq]
  have hloss_w : ∀ (t : Fin 100) (dist_sa : GlobalState ceS × GlobalAction ceA → ℝ),
      centralizedLoss (globalAdvantage ceP ceR ceGamma_nonneg ceGamma_lt_one (πParam (θ_seq t.1)))
        (centralizedScoreGrad πParam (θ_seq t.1)) dist_sa (w_seq t) = 0 := fun t dist_sa ↦ by
    rw [centralizedLoss_def]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    rw [hadv_eq, hgrad_eq, show ((w_seq t).ofLp 0).ofLp 0 = 1 / 2 from rfl]
    split_ifs <;> ring
  have hloss_nn : ∀ (t : Fin 100) (u : E),
      0 ≤ centralizedLoss (globalAdvantage ceP ceR ceGamma_nonneg ceGamma_lt_one
          (πParam (θ_seq t.1))) (centralizedScoreGrad πParam (θ_seq t.1))
        (stateActionVisitation ceP ceGamma_nonneg ceGamma_lt_one (πParam (θ_seq t.1)) ceNu) u :=
    fun t u ↦ by
      rw [centralizedLoss_def]
      exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (stateActionVisitation_nonneg ceP ceGamma_nonneg ceGamma_lt_one _ ceNu (s, a))
          (sq_nonneg _)
  have hcov : ∀ (t : Fin 100) (w : E),
      centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq t.1))
        (stateActionDist ceP ceGamma_nonneg ceGamma_lt_one cePiStar ceMu) w ≤
      1 * centralizedScoreCovQuad (centralizedScoreGrad πParam (θ_seq t.1))
        (fun sa ↦ (ceNu sa).toReal) w := fun t w ↦ by
    rw [centralizedScoreCovQuad_def, centralizedScoreCovQuad_def]
    simp_rw [hgrad_eq]
    have hsq : ∀ a : GlobalAction ceA,
        ((if a 0 = 0 then (1 : ℝ) else -1) * (w.ofLp 0).ofLp 0) ^ 2 = (w.ofLp 0).ofLp 0 ^ 2 :=
      fun a ↦ by split_ifs <;> ring
    simp_rw [hsq, ← Finset.sum_mul, sum_stateActionDist_eq_one,
      (Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal_eq_one ceNu), one_mul]
    exact le_rfl
  have hineq₁ :
      ((1 : ℝ) / (1 - ceGamma)) *
          Real.sqrt (2 * 3 * Real.log (Fintype.card (GlobalAction ceA) : ℝ) / (100 : ℝ)) +
          Real.sqrt (1 * 0 / (1 - ceGamma) ^ 3) + Real.sqrt 0 / (1 - ceGamma) <
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
          expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
            expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
              (πParam (θ_seq t.1)) ceMu) := by
    change _ < Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
      expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
        expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) ceMu)
    rw [ceGap_inf, ceCardA]
    simpa only [mul_zero, zero_div, Real.sqrt_zero, add_zero, Nat.cast_ofNat] using ceRate_lt_gap
  have hineq₂ :
      ((1 : ℝ) * (Fintype.card (Fin 1) : ℝ) / (1 - ceGamma)) *
          Real.sqrt (2 * 3 * Real.log (maxActionCard ceA : ℝ) / (100 : ℝ)) +
          Real.sqrt (1 * 0 / (1 - ceGamma) ^ 3) + Real.sqrt 0 / (1 - ceGamma) <
        Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
          expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
            expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
              (πParam (θ_seq t.1)) ceMu) := by
    change _ < Finset.univ.inf' Finset.univ_nonempty (fun t : Fin 100 ↦
      expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one cePiStar ceMu -
        expectedGlobalValue ceP ceR ceGamma_nonneg ceGamma_lt_one
          (fun k ↦ cePiParam k (ceThetaSeq t.1 k)) ceMu)
    rw [ceGap_inf, ceMaxA]
    simpa only [Fintype.card_fin, Nat.cast_one, mul_one, mul_zero, zero_div, Real.sqrt_zero,
      add_zero, Nat.cast_ofNat] using ceRate_lt_gap
  refine ⟨ceP, ceR, ceGamma, ceGamma_nonneg, ceGamma_lt_one, cePiStar, ceMu, ceNu, πParam,
    θ_seq, w_seq, w_seq,
    fun k _ a_k ↦ by dsimp only [ceR]; split_ifs <;> norm_num,
    cePol_t 0,
    fun θ s a ↦ globalPolicy_ne_zero_of_local _ s a fun j ↦
      softmaxLocalPolicy_ne_zero ceScore (fun _ ↦ θ.ofLp j) j s (a j),
    hθ_step, hw_norm,
    fun t ↦ by simpa using hw_norm t,
    fun t u _ ↦ (hloss_w t _).le.trans (hloss_nn t u),
    hcov, ceSmooth,
    fun t ↦ (hloss_w t _).le,
    fun t ↦ by rw [hloss_w t _, sub_self],
    hineq₁, hineq₂⟩

end ErrataCounterexample

end Papers.arxiv_2109_11692

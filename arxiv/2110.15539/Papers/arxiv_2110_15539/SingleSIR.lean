module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Single-Population SIR Epidemic Model

Formalizes Section 2.1 (`\eqref{B-1}`, Proposition `\ref{P2.1}`) of Ha, Park, and Yang
(`arXiv:2110.15539v1`):

- `classicSIRDeriv` and `IsClassicSIRSolution`: the three-compartment SIR Cauchy problem
  `S' = -a S I`, `I' = a S I - b I`, `R' = b I` on `[0, ∞)` with parameters `a, b > 0`.
- `proposition_2_1`: conservation of total probability `S(t) + I(t) + R(t) = 1`, simplex
  invariance `S(t), I(t), R(t) ≥ 0` (`W(t) ∈ epidemicSimplex`), monotonicity of `S` and `R`,
  existence of asymptotic limits `(S^∞, 0, R^∞)`, and asymptotic extinction `lim_{t → ∞} I(t) = 0`.

## Main declarations

- `Papers.arxiv_2110_15539.classicSIRDeriv`, `Papers.arxiv_2110_15539.IsClassicSIRSolution`
- `Papers.arxiv_2110_15539.proposition_2_1`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology

/-- Vector field of the classic single-population SIR system `\eqref{B-1}` with transmission rate
`a > 0` and recovery rate `b > 0`. -/
def classicSIRDeriv (a b : ℝ) (W : SIRCompartment) : SIRCompartment :=
  (-a * W.S * W.I, a * W.S * W.I - b * W.I, b * W.I)

/-- Definitional unfolding of `classicSIRDeriv`. -/
lemma classicSIRDeriv_def (a b : ℝ) (W : SIRCompartment) :
    classicSIRDeriv a b W = (-a * W.S * W.I, a * W.S * W.I - b * W.I, b * W.I) := by rfl

@[simp, grind =]
lemma classicSIRDeriv_S (a b : ℝ) (W : SIRCompartment) :
    (classicSIRDeriv a b W).S = -a * W.S * W.I := by rfl

@[simp, grind =]
lemma classicSIRDeriv_I (a b : ℝ) (W : SIRCompartment) :
    (classicSIRDeriv a b W).I = a * W.S * W.I - b * W.I := by rfl

@[simp, grind =]
lemma classicSIRDeriv_R (a b : ℝ) (W : SIRCompartment) :
    (classicSIRDeriv a b W).R = b * W.I := by rfl

/-- Predicate stating that `W : ℝ → SIRCompartment` is a global classical solution on `[0, ∞)` to
the SIR Cauchy problem `\eqref{B-1}` with initial state `W₀`. -/
def IsClassicSIRSolution (a b : ℝ) (W₀ : SIRCompartment) (W : ℝ → SIRCompartment) : Prop :=
  0 < a ∧ 0 < b ∧ W₀ ∈ epidemicSimplex ∧ ContinuousOn W (Ici 0) ∧ W 0 = W₀ ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt W (classicSIRDeriv a b (W t)) (Ici 0) t

/-- Definitional unfolding of `IsClassicSIRSolution`. -/
lemma isClassicSIRSolution_def (a b : ℝ) (W₀ : SIRCompartment) (W : ℝ → SIRCompartment) :
    IsClassicSIRSolution a b W₀ W =
      (0 < a ∧ 0 < b ∧ W₀ ∈ epidemicSimplex ∧ ContinuousOn W (Ici 0) ∧ W 0 = W₀ ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt W (classicSIRDeriv a b (W t)) (Ici 0) t) := by
  rfl

@[grind =]
lemma isClassicSIRSolution_iff {a b : ℝ} {W₀ : SIRCompartment} {W : ℝ → SIRCompartment} :
    IsClassicSIRSolution a b W₀ W ↔
      0 < a ∧ 0 < b ∧ W₀ ∈ epidemicSimplex ∧ ContinuousOn W (Ici 0) ∧ W 0 = W₀ ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt W (classicSIRDeriv a b (W t)) (Ici 0) t := by
  rfl

lemma IsClassicSIRSolution.a_pos {a b : ℝ} {W₀ : SIRCompartment} {W : ℝ → SIRCompartment}
    (hW : IsClassicSIRSolution a b W₀ W) : 0 < a := by exact hW.1

lemma IsClassicSIRSolution.b_pos {a b : ℝ} {W₀ : SIRCompartment} {W : ℝ → SIRCompartment}
    (hW : IsClassicSIRSolution a b W₀ W) : 0 < b := by exact hW.2.1

lemma IsClassicSIRSolution.init_mem_simplex {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) : W₀ ∈ epidemicSimplex := by
  exact hW.2.2.1

lemma IsClassicSIRSolution.continuousOn {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) : ContinuousOn W (Ici 0) := by
  exact hW.2.2.2.1

lemma IsClassicSIRSolution.apply_zero {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) : W 0 = W₀ := by
  exact hW.2.2.2.2.1

lemma IsClassicSIRSolution.hasDerivWithinAt {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt W (classicSIRDeriv a b (W t)) (Ici 0) t := by
  exact hW.2.2.2.2.2 t ht

private lemma IsClassicSIRSolution.hasDerivAt_S {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (W s).S) (-a * (W t).S * (W t).I) t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
    ((hW.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht))

private lemma IsClassicSIRSolution.hasDerivAt_I {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (W s).I) (a * (W t).S * (W t).I - b * (W t).I) t :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
    ((hW.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht))

private lemma IsClassicSIRSolution.hasDerivAt_R {a b : ℝ} {W₀ : SIRCompartment}
    {W : ℝ → SIRCompartment} (hW : IsClassicSIRSolution a b W₀ W) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (W s).R) (b * (W t).I) t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
    ((hW.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht))

/-- Exponential integrating-factor nonnegativity on `[0, ∞)`: if `f` is continuous on `[0, ∞)`
with `f 0 ≥ 0`, `r` is continuous on `[0, ∞)`, and `f'(t) = r t * f t` on `(0, ∞)`, then
`f t ≥ 0` for all `t ≥ 0`. -/
private lemma nonneg_on_Ici_of_deriv_eq_mul {f r : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hr_cont : ContinuousOn r (Ici 0))
    (hf0 : 0 ≤ f 0) (hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f (r t * f t) t) :
    ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact hf0
  · let M : ℝ := sSup ((fun s ↦ |r s|) '' Icc 0 t)
    have hM_bdd : BddAbove ((fun s ↦ |r s|) '' Icc 0 t) :=
      (isCompact_Icc.image_of_continuousOn (hr_cont.mono Icc_subset_Ici_self).abs).bddAbove
    have hM_le : ∀ s ∈ Icc 0 t, |r s| ≤ M := fun s hs ↦ le_csSup hM_bdd ⟨s, hs, rfl⟩
    let S_nn := {s ∈ Icc (0 : ℝ) t | 0 ≤ f s}
    have hAne : S_nn.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hf0⟩
    have hAbdd : BddAbove S_nn := ⟨t, fun _ hs ↦ hs.1.2⟩
    let t_star := sSup S_nn
    by_contra! hft_neg
    have ht_star_mem : t_star ∈ Icc 0 t :=
      ⟨le_csSup hAbdd ⟨⟨le_rfl, ht⟩, hf0⟩, csSup_le hAne fun _ hs ↦ hs.1.2⟩
    have hft_star_nn : 0 ≤ f t_star := by
      by_contra! hlt
      obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (-(f t_star) / 2)
          (by linarith)
      obtain ⟨s, ⟨hs_icc, hfs_nn⟩, hs_gt⟩ :=
        exists_lt_of_lt_csSup hAne (show t_star - δ < t_star by linarith)
      have hs_le : s ≤ t_star := le_csSup hAbdd ⟨hs_icc, hfs_nn⟩
      have hdist : dist s t_star < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hclose := hball hs_icc.1 hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    have ht_star_lt : t_star < t := lt_of_le_of_ne ht_star_mem.2 fun heq ↦ by
      rw [heq] at hft_star_nn; linarith
    have hneg_on : ∀ s ∈ Ioo t_star t, f s < 0 := fun s hs ↦ by
      by_contra! hnn
      linarith [le_csSup hAbdd ⟨⟨ht_star_mem.1.trans hs.1.le, hs.2.le⟩, hnn⟩, hs.1]
    have hft_star_eq : f t_star = 0 := by
      refine le_antisymm ?_ hft_star_nn
      by_contra! hpos_f
      obtain ⟨δ, hδ_pos, hball⟩ :=
        Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (f t_star / 2)
          (by linarith)
      let s₁ := min (t_star + δ / 2) ((t_star + t) / 2)
      have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨lt_min (by linarith) (by linarith),
        (min_le_right _ _).trans_lt (by linarith)⟩
      have hs₁_dist : dist s₁ t_star < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs₁_mem.1.le)]
        exact (sub_le_sub_right (min_le_left _ _) _).trans_lt (by linarith)
      have hclose := hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hneg_on s₁ hs₁_mem]
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (-M * s) * f s
    have hΦ_cont : ContinuousOn Φ (Icc t_star t) :=
      (Continuous.continuousOn (by fun_prop)).mul (hf_cont.mono fun _ hs ↦ ht_star_mem.1.trans hs.1)
    have hΦ_deriv : ∀ s ∈ interior (Icc t_star t), 0 ≤ deriv Φ s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs0 : 0 < s := ht_star_mem.1.trans_lt hs.1
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (-M * u)) (-M * Real.exp (-M * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-M)).exp
      have hd : HasDerivAt Φ (-M * Real.exp (-M * s) * f s + Real.exp (-M * s) * (r s * f s)) s :=
        hd_exp.mul (hf_deriv s hs0)
      rw [hd.deriv]
      have hexp_pos : 0 < Real.exp (-M * s) := Real.exp_pos _
      have hle : |r s| ≤ M := hM_le s ⟨ht_star_mem.1.trans hs.1.le, hs.2.le⟩
      have hM_r : 0 ≤ M - r s := sub_nonneg.mpr (abs_le.mp hle).2
      have hf_neg' : 0 ≤ -f s := neg_nonneg.mpr (hneg_on s hs).le
      have hpos : 0 ≤ Real.exp (-M * s) * ((M - r s) * (-f s)) :=
        mul_nonneg hexp_pos.le (mul_nonneg hM_r hf_neg')
      linarith [show -M * Real.exp (-M * s) * f s + Real.exp (-M * s) * (r s * f s) =
        Real.exp (-M * s) * ((M - r s) * (-f s)) by ring]
    have hmono : MonotoneOn Φ (Icc t_star t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc t_star t) hΦ_cont
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (((hasDerivAt_id' s).const_mul (-M)).exp.mul
            (hf_deriv s (ht_star_mem.1.trans_lt hs.1))).differentiableAt.differentiableWithinAt)
        hΦ_deriv
    have ht_star_le := hmono ⟨le_rfl, ht_star_lt.le⟩ ⟨ht_star_lt.le, le_rfl⟩ ht_star_lt.le
    dsimp [Φ] at ht_star_le
    rw [hft_star_eq, mul_zero] at ht_star_le
    linarith [mul_neg_of_pos_of_neg (Real.exp_pos (-M * t)) hft_neg]

private lemma is_const_on_Ici_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hdiff : DifferentiableOn ℝ f (Ici 0) := fun s hs ↦ (hf s hs).differentiableWithinAt
  have hfd : ∀ s ∈ Ici (0 : ℝ), fderivWithin ℝ f (Ici 0) s = 0 := fun s hs ↦ by
    have hud := (uniqueDiffOn_Ici (0 : ℝ)) s hs
    rw [ContinuousLinearMap.ext_iff]
    intro v
    have hfv := (hf s hs).hasFDerivWithinAt.fderivWithin hud
    rw [hfv, ContinuousLinearMap.toSpanSingleton_apply, smul_zero, zero_apply]
  exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hfd ht le_rfl

/-- **Proposition 2.1**: Along any global solution `W = (S, I, R)` of `\eqref{B-1}`
starting in `epidemicSimplex`, we have `W t ∈ epidemicSimplex` (`S + I + R = 1`, `S, I, R ≥ 0`) for
all `t ≥ 0` and `I t → 0` as `t → +∞`. -/
theorem proposition_2_1 {a b : ℝ} {W₀ : SIRCompartment} {W : ℝ → SIRCompartment}
    (hW : IsClassicSIRSolution a b W₀ W) :
    (∀ t ≥ (0 : ℝ), W t ∈ epidemicSimplex) ∧ Tendsto (fun t ↦ (W t).I) atTop (𝓝 0) := by
  have hS_cont : ContinuousOn (fun s ↦ (W s).S) (Ici 0) :=
    continuous_fst.comp_continuousOn hW.continuousOn
  have hI_cont : ContinuousOn (fun s ↦ (W s).I) (Ici 0) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hW.continuousOn
  have hR_cont : ContinuousOn (fun s ↦ (W s).R) (Ici 0) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hW.continuousOn
  have hW₀_mem := (mem_epidemicSimplex_iff.1 hW.init_mem_simplex)
  have hsum_const : ∀ t ≥ (0 : ℝ), (W t).S + (W t).I + (W t).R = 1 := fun t ht ↦ by
    have hderiv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (W u).S + (W u).I + (W u).R) 0 (Ici 0) s := fun s hs ↦ by
      have hds := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
        (hW.hasDerivWithinAt hs)
      have hdi := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
        (hW.hasDerivWithinAt hs)
      have hdr := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
        (hW.hasDerivWithinAt hs)
      refine ((hds.add hdi).add hdr).congr_deriv ?_
      simp [classicSIRDeriv]; ring
    rw [is_const_on_Ici_of_hasDerivWithinAt_zero hderiv ht, hW.apply_zero]
    exact hW₀_mem.2.2.2.2.2.2
  have hS_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (W t).S :=
    nonneg_on_Ici_of_deriv_eq_mul hS_cont (hI_cont.const_mul (-a))
      (by rw [hW.apply_zero]; exact hW₀_mem.1) fun t ht ↦ by
        have h := hW.hasDerivAt_S ht
        rwa [show -a * (W t).S * (W t).I = (-a * (W t).I) * (W t).S by ring] at h
  have hI_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (W t).I :=
    nonneg_on_Ici_of_deriv_eq_mul hI_cont ((hS_cont.const_mul a).sub continuousOn_const)
      (by rw [hW.apply_zero]; exact hW₀_mem.2.2.1) fun t ht ↦ by
        have h := hW.hasDerivAt_I ht
        rwa [show a * (W t).S * (W t).I - b * (W t).I = (a * (W t).S - b) * (W t).I by ring] at h
  have hR_mono : MonotoneOn (fun s ↦ (W s).R) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hR_cont
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hW.hasDerivAt_R hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hW.hasDerivAt_R hs).deriv]
        exact mul_nonneg hW.b_pos.le (hI_nn s hs.le))
  have hR_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (W t).R := fun t ht ↦ by
    have h0 : 0 ≤ (W 0).R := by rw [hW.apply_zero]; exact hW₀_mem.2.2.2.2.1
    exact h0.trans (hR_mono le_rfl ht ht)
  have hsim : ∀ t ≥ (0 : ℝ), W t ∈ epidemicSimplex := fun t ht ↦
    mem_epidemicSimplex_of_nonneg (hS_nn t ht) (hI_nn t ht) (hR_nn t ht) (hsum_const t ht)
  have hR_bdd : BddAbove ((fun t ↦ (W t).R) '' Ici 0) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (mem_epidemicSimplex_iff.1 (hsim t ht)).2.2.2.2.2.1⟩
  have hR_lim : Tendsto (fun t ↦ (W t).R) atTop (𝓝 (⨆ t : ↥(Ici (0 : ℝ)), (W t).R)) :=
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici hR_mono hR_bdd
  have hI_uc : UniformContinuousOn (fun t ↦ (W t).I) (Ici 0) := by
    have ha_pos : 0 < a := hW.a_pos
    have hb_pos : 0 < b := hW.b_pos
    refine ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (C := Real.toNNReal (a + b))
      (f' := fun t ↦ a * (W t).S * (W t).I - b * (W t).I)
      (fun t ht ↦
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
          (hW.hasDerivWithinAt ht))
      (fun t ht ↦ ?_)).uniformContinuousOn
    have hmem := mem_epidemicSimplex_iff.1 (hsim t ht)
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnNorm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs, abs_le]
    have haS_nn : 0 ≤ a * (W t).S := mul_nonneg ha_pos.le hmem.1
    have haS_le : a * (W t).S ≤ a := mul_le_of_le_one_right ha_pos.le hmem.2.1
    constructor <;> nlinarith [hmem.2.2.1, hmem.2.2.2.1, ha_pos, hb_pos]
  have hI_lim : Tendsto (fun t ↦ (W t).I) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hI_uc (ε / 2) (half_pos hε)
    have hdiff_lim : Tendsto (fun t : ℝ ↦ (W (t + δ / 2)).R - (W t).R) atTop (𝓝 0) := by
      have h1 := hR_lim.comp (tendsto_atTop_add_const_right atTop (δ / 2) tendsto_id)
      simpa using h1.sub hR_lim
    have hb_pos : 0 < b := hW.b_pos
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hdiff_lim (b * (δ / 2) * (ε / 2)) (by positivity)
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hTle : T ≤ t := (le_max_left T 0).trans ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hI_nn t ht0)]
    by_contra! hge
    have hlb : ∀ s ∈ Icc t (t + δ / 2), ε / 2 ≤ (W s).I := fun s hs ↦ by
      have hs0 : 0 ≤ s := ht0.trans hs.1
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
        linarith [hs.2, hδ_pos]
      have hclose : |(W s).I - (W t).I| < ε / 2 := by
        simpa [Real.dist_eq] using huc s hs0 t ht0 hdist
      linarith [(abs_lt.mp hclose).1]
    have hint_R : IntervalIntegrable (fun s : ℝ ↦ b * (W s).I)
        MeasureTheory.volume t (t + δ / 2) :=
      ((hI_cont.mono (fun s hs ↦ by
        rw [uIcc_of_le (by linarith [hδ_pos])] at hs
        exact ht0.trans hs.1)).const_mul b).intervalIntegrable
    have hI_int_R : (W (t + δ / 2)).R - (W t).R = ∫ s in t..(t + δ / 2), b * (W s).I := by
      refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun s ↦ (W s).R)
        (f' := fun s ↦ b * (W s).I) ?_ ?_ hint_R).symm
      · rw [uIcc_of_le (by linarith [hδ_pos])]
        exact hR_cont.mono (fun s hs ↦ ht0.trans hs.1)
      · intro s hs
        rw [min_eq_left (by linarith [hδ_pos]), max_eq_right (by linarith [hδ_pos])] at hs
        exact (hW.hasDerivAt_R (ht0.trans_lt hs.1)).hasDerivWithinAt
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ b * (ε / 2))
        MeasureTheory.volume t (t + δ / 2) :=
      intervalIntegrable_const
    have hint_lb : b * (ε / 2) * (δ / 2) ≤ ∫ s in t..(t + δ / 2), b * (W s).I := by
      have hmono_int := intervalIntegral.integral_mono_on (by linarith [hδ_pos]) hint_const hint_R
        fun s hs ↦ mul_le_mul_of_nonneg_left (hlb s hs) hW.b_pos.le
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono_int
      linarith [hmono_int]
    have hdiff_lt := hT t hTle
    have hR_le : (W t).R ≤ (W (t + δ / 2)).R :=
      hR_mono ht0 (show (0 : ℝ) ≤ t + δ / 2 by linarith) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2 hR_le)] at hdiff_lt
    have hdiff_lt' : (W (t + δ / 2)).R - (W t).R < b * (δ / 2) * (ε / 2) := hdiff_lt
    have hprod_eq : b * (δ / 2) * (ε / 2) = b * (ε / 2) * (δ / 2) := by ring
    linarith [hI_int_R, hint_lb, hdiff_lt', hprod_eq]
  exact ⟨hsim, hI_lim⟩

end Papers.arxiv_2110_15539

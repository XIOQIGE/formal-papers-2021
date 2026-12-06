module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Non-asymptotic tails estimations for sums of random vectors having moderate decreasing
   tails", arXiv:2110.03429, https://arxiv.org/abs/2110.03429. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03429.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Grand Lebesgue Spaces, Layer-Cake Identities, and Finite Variance under MDT

This module formalizes the foundational Section 1–2 properties of Grand Lebesgue Spaces (GLS)
and moderate decreasing tails from M. R. Formica, E. Ostrovsky, and L. Sirota,
*Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails*
(`arXiv:2110.03429v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_03429.naturalFunction_gls_norm_eq_one`: unit GLS norm for the natural
  generating function $\psi[\xi](p) = \|\xi\|_p$.
- `Papers.arxiv_2110_03429.ofReal_tailProb_le_exp_neg_regionalYoungFenchel`,
  `Papers.arxiv_2110_03429.tailProb_le_exp_neg_regionalYoungFenchel`: exponential tail bound
  $T[\xi](z) \le \exp(-\nu^*(\ln z))$ via Markov's inequality and the regional Young-Fenchel
  transform.
- `Papers.arxiv_2110_03429.lintegral_abs_rpow_eq_lintegral_meas_lt`,
  `Papers.arxiv_2110_03429.eLpNorm_rpow_eq_lintegral_tailProb`,
  `Papers.arxiv_2110_03429.grandLebesgueIntervalENorm_eq_iSup_lintegral_tailProb`: layer-cake
  moment and GLS norm representations in terms of the tail probability $T[\xi]$.
- `Papers.arxiv_2110_03429.memLp_two_of_hasMDT`,
  `Papers.arxiv_2110_03429.hasFiniteWeakSecondMoment_of_hasMDT`: finite second moment for
  random variables and Banach-space random vectors in $\mathrm{MDT}(\beta, \gamma, V)$.

## Source correspondence

- `main.tex` (`arXiv:2110.03429v1`): Section 1 finite-variance
  remark, Section 2 Eq. (5) (`\|\xi\|_{G\psi[\xi]} = 1`),
  Eq. (6) (`T[\xi](z) \le \exp(-\nu^*(\ln z))`), and Eq. (7).
-/

public section

namespace Papers.arxiv_2110_03429

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section NaturalFunction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- When `eLpNorm ξ (ENNReal.ofReal p) μ` is finite, `ENNReal.ofReal (naturalFunction μ ξ p)`
recovers the extended $L^p$ seminorm. -/
theorem ofReal_naturalFunction_eq_eLpNorm {μ : Measure Ω} {ξ : Ω → ℝ} {p : ℝ}
    (hfin : eLpNorm ξ (ENNReal.ofReal p) μ ≠ ⊤) :
    ENNReal.ofReal (naturalFunction μ ξ p) = eLpNorm ξ (ENNReal.ofReal p) μ := by
  rw [naturalFunction_def, ENNReal.ofReal_toReal hfin]

/-- Eq. (5): if $\psi[\xi](p) = \|\xi\|_p \in (0, \infty)$ for all
$p \in [2, b)$ with $b > 2$, then $\|\xi\|_{G\psi[\xi](b)} = 1$. -/
theorem naturalFunction_gls_norm_eq_one {b : EReal} (hb : (2 : EReal) < b)
    {ξ : Ω → ℝ} {μ : Measure Ω}
    (hpos : ∀ p : ℝ, 2 ≤ p → (p : EReal) < b → 0 < naturalFunction μ ξ p)
    (hfin : ∀ p : ℝ, 2 ≤ p → (p : EReal) < b → eLpNorm ξ (ENNReal.ofReal p) μ ≠ ⊤) :
    grandLebesgueIntervalENorm b (naturalFunction μ ξ) ξ μ = 1 := by
  rw [grandLebesgueIntervalENorm_def]
  have hratio : ∀ (p : ℝ) (hp : 2 ≤ p) (hpb : (p : EReal) < b),
      eLpNorm ξ (ENNReal.ofReal p) μ / ENNReal.ofReal (naturalFunction μ ξ p) = 1 := by
    intro p hp hpb
    rw [ofReal_naturalFunction_eq_eLpNorm (hfin p hp hpb)]
    have hne0 : eLpNorm ξ (ENNReal.ofReal p) μ ≠ 0 := by
      intro h0
      have hpos_p := hpos p hp hpb
      rw [naturalFunction_def, h0, ENNReal.toReal_zero] at hpos_p
      exact lt_irrefl 0 hpos_p
    exact ENNReal.div_self hne0 (hfin p hp hpb)
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p hp ↦ iSup_le fun hpb ↦ ?_
    exact (hratio p hp hpb).le
  · have hterm : eLpNorm ξ (ENNReal.ofReal 2) μ / ENNReal.ofReal (naturalFunction μ ξ 2) ≤
        ⨆ (hpb : ((2 : ℝ) : EReal) < b),
          eLpNorm ξ (ENNReal.ofReal 2) μ / ENNReal.ofReal (naturalFunction μ ξ 2) :=
      le_iSup (f := fun _ : ((2 : ℝ) : EReal) < b ↦
        eLpNorm ξ (ENNReal.ofReal 2) μ / ENNReal.ofReal (naturalFunction μ ξ 2)) hb
    have h2 : (1 : ℝ≥0∞) ≤
        ⨆ (hpb : ((2 : ℝ) : EReal) < b),
          eLpNorm ξ (ENNReal.ofReal 2) μ / ENNReal.ofReal (naturalFunction μ ξ 2) :=
      (hratio 2 le_rfl hb).symm.trans_le hterm
    exact h2.trans (le_iSup₂_of_le (2 : ℝ) le_rfl le_rfl)

end NaturalFunction

section YoungFenchelTailBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tailProb_le_div_rpow_of_eLpNorm_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → ℝ} {p c z : ℝ} (hp : 0 < p) (hc : 0 < c) (hz : 0 < z)
    (hLp : eLpNorm ξ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal c) :
    ENNReal.ofReal (tailProb μ ξ z) ≤
      ENNReal.ofReal (Real.exp (-(p * Real.log z - p * Real.log c))) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {ω | z < ‖ξ ω‖} ⊆ {ω | ENNReal.ofReal z ≤ ‖ξ ω‖ₑ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs] at hω ⊢
    exact ENNReal.ofReal_le_ofReal hω.le
  have hmarkov : (ENNReal.ofReal z) ^ p * μ {ω | ENNReal.ofReal z ≤ ‖ξ ω‖ₑ} ≤
      (ENNReal.ofReal c) ^ p := by
    have hm := MeasureTheory.mul_meas_ge_le_pow_eLpNorm'
      (μ := μ) (f := ξ) hp_ne0 hp_netop (ENNReal.ofReal z)
    rw [ENNReal.toReal_ofReal hp.le] at hm
    exact hm.trans (ENNReal.rpow_le_rpow hLp hp.le)
  have hzp_ne0 : (ENNReal.ofReal z) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hz) ENNReal.ofReal_ne_top).ne'
  have hzp_netop : (ENNReal.ofReal z) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hmeas_le : μ {ω | z < ‖ξ ω‖} ≤ (ENNReal.ofReal c) ^ p / (ENNReal.ofReal z) ^ p := by
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hzp_ne0) (Or.inl hzp_netop), mul_comm]
    exact hmarkov
  have htail_eq : ENNReal.ofReal (tailProb μ ξ z) = μ {ω | z < ‖ξ ω‖} := by
    rw [tailProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [htail_eq]
  refine hmeas_le.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hc.le hp.le, ENNReal.ofReal_rpow_of_nonneg hz.le hp.le,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hz p)]
  congr 1
  rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hz, ← Real.exp_sub]
  congr 1
  ring

/-- Eq. (6) in `ℝ≥0∞`: if $\|\xi\|_{G\psi(b)} \le 1$ and $z > 0$, then for
every $r \in \mathbb{R}$ with $r \le \nu^*(\ln z)$ where $\nu(p) = p \ln \psi(p)$, we have
$\mathrm{ofReal}(T[\xi](z)) \le \mathrm{ofReal}(\exp(-r))$. -/
theorem ofReal_tailProb_le_exp_neg_regionalYoungFenchel {b : EReal} {ψ : ℝ → ℝ}
    {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hψ : ∀ p : ℝ, 2 ≤ p → (p : EReal) < b → 0 < ψ p)
    (hgls : grandLebesgueIntervalENorm b ψ ξ μ ≤ 1)
    {z r : ℝ} (hz : 0 < z)
    (hr : (r : EReal) ≤ regionalYoungFenchel b (fun p ↦ p * Real.log (ψ p)) (Real.log z)) :
    ENNReal.ofReal (tailProb μ ξ z) ≤ ENNReal.ofReal (Real.exp (-r)) := by
  have happrox : ∀ n : ℕ,
      ENNReal.ofReal (tailProb μ ξ z) ≤
        ENNReal.ofReal (Real.exp (-(r - 1 / ((n : ℝ) + 1)))) := by
    intro n
    have heps : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt_r : ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal) <
        regionalYoungFenchel b (fun p ↦ p * Real.log (ψ p)) (Real.log z) :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hr
    rw [regionalYoungFenchel_def] at hlt_r
    obtain ⟨p, hlt1⟩ := lt_iSup_iff.mp hlt_r
    obtain ⟨hp, hlt2⟩ := lt_iSup_iff.mp hlt1
    obtain ⟨hpb, hlt3⟩ := lt_iSup_iff.mp hlt2
    have hbound : r - 1 / ((n : ℝ) + 1) < p * Real.log z - p * Real.log (ψ p) :=
      EReal.coe_lt_coe_iff.mp hlt3
    have hLp : eLpNorm ξ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ψ p) := by
      have h1 := eLpNorm_le_mul_grandLebesgueIntervalENorm
        (X := ξ) (μ := μ) hp hpb (hψ p hp hpb)
      exact h1.trans ((mul_le_mul_right hgls _).trans_eq (mul_one _))
    have htail := tailProb_le_div_rpow_of_eLpNorm_le (by linarith : 0 < p) (hψ p hp hpb) hz hLp
    exact htail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
  have htend_eps : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(r - 1 / ((n : ℝ) + 1)))))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-r)))) := by
    have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(r - t))) :=
      ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)
    have ht0 : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(r - t)))) 0 :=
      hcont.continuousAt
    rw [ContinuousAt, show -(r - (0 : ℝ)) = -r by ring] at ht0
    exact ht0.comp htend_eps
  exact ge_of_tendsto' htend happrox

/-- Eq. (6): if $\|\xi\|_{G\psi(b)} \le 1$ and $z > 0$, then for every
$r \in \mathbb{R}$ with $r \le \nu^*(\ln z)$ where $\nu(p) = p \ln \psi(p)$, we have
$T[\xi](z) \le \exp(-r)$. -/
theorem tailProb_le_exp_neg_regionalYoungFenchel {b : EReal} {ψ : ℝ → ℝ}
    {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hψ : ∀ p : ℝ, 2 ≤ p → (p : EReal) < b → 0 < ψ p)
    (hgls : grandLebesgueIntervalENorm b ψ ξ μ ≤ 1)
    {z r : ℝ} (hz : 0 < z)
    (hr : (r : EReal) ≤ regionalYoungFenchel b (fun p ↦ p * Real.log (ψ p)) (Real.log z)) :
    tailProb μ ξ z ≤ Real.exp (-r) :=
  (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp
    (ofReal_tailProb_le_exp_neg_regionalYoungFenchel hψ hgls hz hr)

end YoungFenchelTailBound

section LayerCake

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Layer-cake identity for the $p$-th absolute moment in `ℝ≥0∞`:
$\int^- |\xi|^p \, d\mu = p \int_0^\infty x^{p-1} \mu(\{|\xi| > x\}) \, dx$ for $p > 0$. -/
theorem lintegral_abs_rpow_eq_lintegral_meas_lt {ξ : Ω → ℝ} {μ : Measure Ω}
    (hξ : AEMeasurable ξ μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ =
      ENNReal.ofReal p *
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (p - 1)) * μ {ω | x < |ξ ω|} := by
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ |ξ ω| := ae_of_all _ fun ω ↦ abs_nonneg (ξ ω)
  rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ hnn hξ.norm hp]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  exact mul_comm _ _

/-- Layer-cake representation of $(eLpNorm \ \xi \ p \ \mu)^p$ in terms of `tailProb μ ξ`. -/
theorem eLpNorm_rpow_eq_lintegral_tailProb {ξ : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : AEMeasurable ξ μ) {p : ℝ} (hp : 0 < p) :
    (eLpNorm ξ (ENNReal.ofReal p) μ) ^ p =
      ENNReal.ofReal p *
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hξ.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hint_eq : ∫⁻ ω, (‖ξ ω‖ₑ) ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (|ξ ω| ^ p) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [hint_eq, lintegral_abs_rpow_eq_lintegral_meas_lt hξ hp]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  congr 1
  rw [tailProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rfl

/-- Layer-cake representation of `eLpNorm ξ (ENNReal.ofReal p) μ` in terms of `tailProb μ ξ`. -/
theorem eLpNorm_eq_lintegral_tailProb {ξ : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : AEMeasurable ξ μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm ξ (ENNReal.ofReal p) μ =
      (ENNReal.ofReal p *
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x)) ^ (1 / p) := by
  rw [← eLpNorm_rpow_eq_lintegral_tailProb hξ hp, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Eq. (7): Grand Lebesgue Space seminorm expressed directly via
the tail probability function $T[\xi](x)$. -/
theorem grandLebesgueIntervalENorm_eq_iSup_lintegral_tailProb
    (b : EReal) (ψ : ℝ → ℝ) {ξ : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hξ : AEMeasurable ξ μ) :
    grandLebesgueIntervalENorm b ψ ξ μ =
      ⨆ (p : ℝ) (_ : 2 ≤ p) (_ : (p : EReal) < b),
        (ENNReal.ofReal p *
          ∫⁻ x in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (x ^ (p - 1)) * ENNReal.ofReal (tailProb μ ξ x)) ^ (1 / p) /
          ENNReal.ofReal (ψ p) := by
  rw [grandLebesgueIntervalENorm_def]
  refine iSup_congr fun p ↦ iSup_congr fun hp ↦ iSup_congr fun _ ↦ ?_
  rw [eLpNorm_eq_lintegral_tailProb hξ (by linarith : 0 < p)]

/-- Tail domination implies domination of Grand Lebesgue Space seminorms. -/
theorem grandLebesgueIntervalENorm_mono_tailProb {Ω' : Type*} [MeasurableSpace Ω']
    (b : EReal) (ψ : ℝ → ℝ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {μ' : Measure Ω'} [IsFiniteMeasure μ']
    {ξ : Ω → ℝ} {ξ' : Ω' → ℝ} (hξ : AEMeasurable ξ μ) (hξ' : AEMeasurable ξ' μ')
    (htail : ∀ x : ℝ, 0 < x → tailProb μ ξ x ≤ tailProb μ' ξ' x) :
    grandLebesgueIntervalENorm b ψ ξ μ ≤ grandLebesgueIntervalENorm b ψ ξ' μ' := by
  rw [grandLebesgueIntervalENorm_eq_iSup_lintegral_tailProb b ψ hξ,
    grandLebesgueIntervalENorm_eq_iSup_lintegral_tailProb b ψ hξ']
  refine iSup_mono fun p ↦ iSup_mono fun hp ↦ iSup_mono fun _ ↦ ?_
  refine ENNReal.div_le_div_right ?_ _
  refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) (by positivity)
  refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (htail x hx)) _

end LayerCake

section FiniteSecondMomentOfMDT

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma lintegral_Ioc_mul_tailProb_lt_top {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : Ω → ℝ) :
    ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp 1), ENNReal.ofReal (x * tailProb μ ξ x) < ⊤ := by
  have hle : ∫⁻ x in Set.Ioc (0 : ℝ) (Real.exp 1), ENNReal.ofReal (x * tailProb μ ξ x) ≤
      ∫⁻ _ in Set.Ioc (0 : ℝ) (Real.exp 1), ENNReal.ofReal (Real.exp 1) := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 : x * tailProb μ ξ x ≤ x * 1 :=
      mul_le_mul_of_nonneg_left (tailProb_le_one μ ξ x) hx.1.le
    exact h1.trans ((mul_one x).le.trans hx.2)
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

private lemma lintegral_Ioc_mdt_majorant_lt_top {β γ : ℝ} {V : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ioi 0)) (u₀ : ℝ) :
    ∫⁻ x in Set.Ioc (Real.exp 1) u₀,
      ENNReal.ofReal (x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)) < ⊤ := by
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)
  have hg_cont : ContinuousOn g (Set.Icc (Real.exp 1) u₀) := by
    have hx_ne : ∀ x ∈ Set.Icc (Real.exp 1) u₀, x ≠ 0 :=
      fun x hx ↦ ((Real.exp_pos 1).trans_le hx.1).ne'
    have hlog_pos : ∀ x ∈ Set.Icc (Real.exp 1) u₀, 0 < Real.log x := by
      intro x hx
      have h1 : (1 : ℝ) ≤ Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hx.1
      linarith
    have hlog_cont : ContinuousOn Real.log (Set.Icc (Real.exp 1) u₀) :=
      Real.continuousOn_log.mono fun x hx ↦ (hx_ne x hx)
    refine ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hx_ne x hx)).mul
      (hlog_cont.rpow_const fun x hx ↦ Or.inl (hlog_pos x hx).ne')).mul ?_
    exact hV_cont.comp hlog_cont fun x hx ↦ hlog_pos x hx
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hle : ∫⁻ x in Set.Ioc (Real.exp 1) u₀, ENNReal.ofReal (g x) ≤
      ∫⁻ _ in Set.Ioc (Real.exp 1) u₀, ENNReal.ofReal M := by
    refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self (g x)).trans (hM x ⟨hx.1.le, hx.2⟩)
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

private lemma lintegral_Ioi_mdt_tail_lt_top {β γ : ℝ} {V : ℝ → ℝ}
    (hβ : 2 < β) (hV_sv : Asymptotics.IsSlowlyVarying V)
    (hV_cont : ContinuousOn V (Set.Ioi 0)) :
    ∫⁻ x in Set.Ioi (Real.exp 1),
      ENNReal.ofReal (x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)) < ⊤ := by
  let V₀ : ℝ → ℝ := (Set.Ioi (0 : ℝ)).piecewise V 0
  have hV₀_meas : Measurable V₀ :=
    hV_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hV₀_sv : Asymptotics.IsSlowlyVarying V₀ := by
    refine hV_sv.congr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp [V₀, hy]
  set δ : ℝ := (β - 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨T, _, hT_pos, hpotter⟩ :=
    hV₀_sv.exists_potter_bound hV₀_meas (by norm_num : (1 : ℝ) < 2) hδ
  set y₁ : ℝ := max T 1
  have hy₁_T : T ≤ y₁ := le_max_left T 1
  have hy₁_one : 1 ≤ y₁ := le_max_right T 1
  have hy₁_pos : 0 < y₁ := zero_lt_one.trans_le hy₁_one
  have hVy₁_pos : 0 < V y₁ := by
    have h0 := hT_pos y₁ hy₁_T
    simpa [V₀, hy₁_pos] using h0
  set u₀ : ℝ := Real.exp y₁
  have hu₀_ge : Real.exp 1 ≤ u₀ := Real.exp_le_exp.mpr hy₁_one
  have hu₀_pos : 0 < u₀ := Real.exp_pos y₁
  set α : ℝ := max (γ + δ) 0
  have hα_nonneg : 0 ≤ α := le_max_right _ 0
  set ε : ℝ := δ / (α + 1)
  have hε : 0 < ε := by positivity
  set C : ℝ := 2 * V y₁ * y₁ ^ (-δ) * ε ^ (-α)
  have hC_nonneg : 0 ≤ C := by positivity
  have hint_tail : ∫⁻ x in Set.Ioi u₀,
      ENNReal.ofReal (x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)) < ⊤ := by
    have hpt : ∀ x ∈ Set.Ioi u₀,
        x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x) ≤ C * x ^ (1 - β + δ) := by
      intro x hx
      have hx_gt : u₀ < x := hx
      have hx_pos : 0 < x := hu₀_pos.trans hx_gt
      have hx_ge_one : 1 ≤ x := (Real.one_le_exp (zero_le_one.trans hy₁_one)).trans hx_gt.le
      have hlog_ge_y₁ : y₁ ≤ Real.log x := by
        rw [← Real.log_exp y₁]
        exact Real.log_le_log hu₀_pos hx_gt.le
      have hlog_ge_one : 1 ≤ Real.log x := hy₁_one.trans hlog_ge_y₁
      have hlog_pos : 0 < Real.log x := zero_lt_one.trans_le hlog_ge_one
      have hratio_ge_one : 1 ≤ Real.log x / y₁ := (one_le_div hy₁_pos).mpr hlog_ge_y₁
      have hpot := hpotter y₁ hy₁_T (Real.log x) (hy₁_T.trans hlog_ge_y₁)
      have hV₀_y₁ : V₀ y₁ = V y₁ := by simp [V₀, hy₁_pos]
      have hV₀_log : V₀ (Real.log x) = V (Real.log x) := by simp [V₀, hlog_pos]
      rw [hV₀_y₁, hV₀_log, div_le_iff₀ hVy₁_pos] at hpot
      have hmax : max ((Real.log x / y₁) ^ δ) ((Real.log x / y₁) ^ (-δ)) =
          (Real.log x / y₁) ^ δ := by
        refine max_eq_left ?_
        exact (Real.rpow_le_one_of_one_le_of_nonpos hratio_ge_one (by linarith)).trans
          (Real.one_le_rpow hratio_ge_one hδ.le)
      rw [hmax, Real.div_rpow hlog_pos.le hy₁_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hy₁_pos.le] at hpot
      have hlog_pow1 : (Real.log x) ^ (γ + δ) ≤ (Real.log x) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hlog_ge_one (le_max_left (γ + δ) 0)
      have hlog_eps : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
      have hlog_pow2 : (Real.log x) ^ α ≤ ε ^ (-α) * x ^ δ := by
        have h1 : (Real.log x) ^ α ≤ (x ^ ε / ε) ^ α :=
          Real.rpow_le_rpow hlog_pos.le hlog_eps hα_nonneg
        rw [Real.div_rpow (Real.rpow_nonneg hx_pos.le ε) hε.le, div_eq_mul_inv,
          ← Real.rpow_neg hε.le, ← Real.rpow_mul hx_pos.le, mul_comm] at h1
        have hεα_le : ε * α ≤ δ := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : x ^ (ε * α) ≤ x ^ δ :=
          Real.rpow_le_rpow_of_exponent_le hx_ge_one hεα_le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hε.le _))
      calc x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)
          ≤ x ^ (1 - β) * (Real.log x) ^ γ *
              (2 * ((Real.log x) ^ δ * y₁ ^ (-δ)) * V y₁) := by
            gcongr
        _ = (2 * V y₁ * y₁ ^ (-δ)) * x ^ (1 - β) *
              ((Real.log x) ^ γ * (Real.log x) ^ δ) := by ring
        _ = (2 * V y₁ * y₁ ^ (-δ)) * x ^ (1 - β) * (Real.log x) ^ (γ + δ) := by
            rw [← Real.rpow_add hlog_pos]
        _ ≤ (2 * V y₁ * y₁ ^ (-δ)) * x ^ (1 - β) * (ε ^ (-α) * x ^ δ) := by
            gcongr
            exact hlog_pow1.trans hlog_pow2
        _ = C * (x ^ (1 - β) * x ^ δ) := by dsimp [C]; ring
        _ = C * x ^ (1 - β + δ) := by rw [← Real.rpow_add hx_pos]
    have hexp_lt : 1 - β + δ < -1 := by dsimp [δ]; linarith
    have hint : IntegrableOn (fun x : ℝ ↦ C * x ^ (1 - β + δ)) (Set.Ioi u₀) :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt hu₀_pos).const_mul C
    have hle : ∫⁻ x in Set.Ioi u₀,
        ENNReal.ofReal (x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)) ≤
        ∫⁻ x in Set.Ioi u₀, ENNReal.ofReal (C * x ^ (1 - β + δ)) :=
      setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal (hpt x hx)
    refine hle.trans_lt (lt_of_eq_of_lt ?_ hint.hasFiniteIntegral)
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hu₀_pos.trans hx
    exact (Real.eNorm_eq_ofReal (mul_nonneg hC_nonneg (Real.rpow_nonneg hx_pos.le _))).symm
  have hsplit : Set.Ioi (Real.exp 1) = Set.Ioc (Real.exp 1) u₀ ∪ Set.Ioi u₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi hu₀_ge).symm
  rw [hsplit]
  exact (lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨lintegral_Ioc_mdt_majorant_lt_top hV_cont u₀, hint_tail⟩)

/-- Section 1 finite-variance remark: every real-valued random variable $\xi$ in
$\mathrm{MDT}(\beta, \gamma, V)$ on a probability space has finite second moment (`MemLp ξ 2 μ`). -/
theorem memLp_two_of_hasMDT {ξ : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hξ : AEMeasurable ξ μ) {β γ : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ ξ β γ V) :
    MemLp ξ 2 μ := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hpow : (eLpNorm ξ (ENNReal.ofReal 2) μ) ^ (2 : ℝ) < ⊤ := by
    rw [eLpNorm_rpow_eq_lintegral_tailProb hξ (by norm_num : (0 : ℝ) < 2)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hsimp : ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (x ^ ((2 : ℝ) - 1)) * ENNReal.ofReal (tailProb μ ξ x) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * tailProb μ ξ x) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := hx
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← ENNReal.ofReal_mul hx_pos.le]
    rw [hsimp]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (Real.exp 1) ∪ Set.Ioi (Real.exp 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 1).le).symm
    rw [hsplit]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ?_)
    refine ⟨lintegral_Ioc_mul_tailProb_lt_top ξ, ?_⟩
    have hdom : ∫⁻ x in Set.Ioi (Real.exp 1), ENNReal.ofReal (x * tailProb μ ξ x) ≤
        ∫⁻ x in Set.Ioi (Real.exp 1),
          ENNReal.ofReal (x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
      have htail := hmdt.tailProb_le hx.le
      calc x * tailProb μ ξ x
          ≤ x * (x ^ (-β) * (Real.log x) ^ γ * V (Real.log x)) :=
            mul_le_mul_of_nonneg_left htail hx_pos.le
        _ = (x ^ (1 : ℝ) * x ^ (-β)) * (Real.log x) ^ γ * V (Real.log x) := by
            rw [Real.rpow_one]; ring
        _ = x ^ (1 - β) * (Real.log x) ^ γ * V (Real.log x) := by
            rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
    exact hdom.trans_lt
      (lintegral_Ioi_mdt_tail_lt_top hmdt.two_lt_beta hmdt.isSlowlyVarying hmdt.continuousOn)
  have hfin : eLpNorm ξ 2 μ < ⊤ := by
    rw [h2]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hpow
    exact lt_irrefl ⊤ hpow
  exact hfin

/-- Every Banach-space random vector $\xi \in \mathrm{MDT}(\beta, \gamma, V)$ has finite weak
second moment `HasFiniteWeakSecondMoment μ ξ`. -/
theorem hasFiniteWeakSecondMoment_of_hasMDT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hξ : AEStronglyMeasurable ξ μ) {β γ : ℝ} {V : ℝ → ℝ} (hmdt : HasMDT μ ξ β γ V) :
    HasFiniteWeakSecondMoment μ ξ := by
  have hnorm_mdt : HasMDT μ (fun ω ↦ ‖ξ ω‖) β γ V := by
    refine ⟨hmdt.two_lt_beta, hmdt.isSlowlyVarying, hmdt.continuousOn, fun _ hy ↦ hmdt.pos hy, ?_⟩
    intro u hu
    have htail_eq : tailProb μ (fun ω ↦ ‖ξ ω‖) u = tailProb μ ξ u := by
      simp only [tailProb_def, Real.norm_eq_abs, abs_norm]
    rw [htail_eq]
    exact hmdt.tailProb_le hu
  have hnorm_mem : MemLp (fun ω ↦ ‖ξ ω‖) 2 μ :=
    memLp_two_of_hasMDT hξ.norm.aemeasurable hnorm_mdt
  intro y
  have hy_meas : AEStronglyMeasurable (fun ω ↦ y (ξ ω)) μ :=
    y.continuous.comp_aestronglyMeasurable hξ
  refine (hnorm_mem.const_mul ‖y‖).mono hy_meas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (y.le_opNorm (ξ ω)).trans (le_abs_self _)

end FiniteSecondMomentOfMDT

end Papers.arxiv_2110_03429

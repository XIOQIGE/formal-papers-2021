module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with
   infinite measure", arXiv:2110.02761, https://arxiv.org/abs/2110.02761. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_02761.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper Tail Estimate via the Regional Young–Fenchel Transform

This module formalizes Section 2 (`Main result. Upper estimate.`) of M. R. Formica, E. Ostrovsky,
and L. Sirota, *Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the
set with infinite measure*, `arXiv:2110.02761` (2021).

Given a Grand Lebesgue Space generating function $\psi$ on $(a, b)$ and a function
$f \in G\psi[a, b]$ with $\gamma = \|f\|_{G\psi} \in (0, \infty)$, we define
$\nu[\psi](p) = p \ln \psi(p)$ and its regional Young–Fenchel transform
$\nu^*(t) = \sup_{p \in (a, b)} (p t - \nu[\psi](p))$ valued in `EReal`, and prove the upper
tail estimate $T[f](t) \le \exp(-\nu^*(\ln(t / \gamma)))$ for all $t > 0$ (and in particular
for $t > e \gamma$), together with the finite-valued real exponential specialization when
$\nu^*(\ln(t / \gamma)) < \infty$, the tail formula of Example 2.1, and a joint-satisfiability
witness on the infinite-measure half-line $((0, \infty), dx)$.

## Main declarations

* `Papers.arxiv_2110_02761.nuPsi`: the auxiliary function $\nu[\psi](p) = p \ln \psi(p)$.
* `Papers.arxiv_2110_02761.regionalLegendre`: the `EReal`-valued regional Young–Fenchel
  transform $\nu^*(t) = \sup_{p \in (a, b)} (p t - \nu[\psi](p))$.
* `Papers.arxiv_2110_02761.tailMeasure_le_exp_neg_regionalLegendre`: upper tail estimate
  for all $t > 0$ under standard Lean axioms.
* `Papers.arxiv_2110_02761.theorem_2_1_tail_upper_estimate`: Theorem 2.1 for $t > e \gamma$.
* `Papers.arxiv_2110_02761.theorem_2_1_tail_upper_estimate_real`: real exponential form of
  Theorem 2.1 when $\nu^*(\ln(t / \gamma)) < \infty$.
* `Papers.arxiv_2110_02761.upperEstimate_nonvacuity`: joint satisfiability of
  `InfiniteMeasureSpace`, `IsGLSGenerating`, `MemGLS`, `0 < glsNorm`, $t > e \gamma$, and
  $\nu^*(\ln(t / \gamma)) < \infty$ on `volume.restrict (Ioi 0)`.

## Source correspondence

* `main.tex`, Section 2 (`Main result. Upper estimate.`,
  lines 297–367): `nuPsi` (line 305), `regionalLegendre` (line 309),
  `theorem_2_1_tail_upper_estimate` (Theorem 2.1, `\label{upp estim}`, lines 315–350), and
  Example 2.1 (lines 353–365).

## Formalization notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2110_02761

section UpperEstimate

/-- The auxiliary function $\nu[\psi](p) = p \ln \psi(p)$ associated with a Grand Lebesgue Space
generating function $\psi$. -/
noncomputable def nuPsi (ψ : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * Real.log (ψ p)

lemma nuPsi_def (ψ : ℝ → ℝ) :
    nuPsi ψ = fun p ↦ p * Real.log (ψ p) := by rfl

@[simp]
lemma nuPsi_apply (ψ : ℝ → ℝ) (p : ℝ) :
    nuPsi ψ p = p * Real.log (ψ p) := by rfl

/-- The regional Young–Fenchel transform $\nu^*(t) = \sup_{p \in (a, b)} (p t - \nu[\psi](p))$,
valued in `EReal` so that unbounded suprema evaluate to `⊤` and $\exp(-\nu^*(t)) = 0$. -/
noncomputable def regionalLegendre (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (t : ℝ) : EReal :=
  ⨆ p ∈ glsSupp a b, ((p * t - nuPsi ψ p : ℝ) : EReal)

lemma regionalLegendre_def (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) :
    regionalLegendre a b ψ = fun t ↦ ⨆ p ∈ glsSupp a b, ((p * t - nuPsi ψ p : ℝ) : EReal) := by
  rfl

@[simp]
lemma regionalLegendre_apply (a : ℝ) (b : ℝ≥0∞) (ψ : ℝ → ℝ) (t : ℝ) :
    regionalLegendre a b ψ t = ⨆ p ∈ glsSupp a b, ((p * t - nuPsi ψ p : ℝ) : EReal) := by
  rfl

lemma regionalLegendre_ne_bot {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (hψ : IsGLSGenerating a b ψ) (t : ℝ) :
    regionalLegendre a b ψ t ≠ ⊥ := by
  obtain ⟨p₀, hp₀⟩ := glsSupp_nonempty hψ.1 hψ.2.1
  have hle : ((p₀ * t - nuPsi ψ p₀ : ℝ) : EReal) ≤ regionalLegendre a b ψ t := by
    rw [regionalLegendre_apply]
    exact le_iSup₂ (f := fun p _ ↦ ((p * t - nuPsi ψ p : ℝ) : EReal)) p₀ hp₀
  intro hbot
  rw [hbot] at hle
  exact EReal.coe_ne_bot (p₀ * t - nuPsi ψ p₀) (le_bot_iff.mp hle)

lemma regionalLegendre_lt_top_of_ne_top {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ}
    (hψ : IsGLSGenerating a b ψ) (hb : b ≠ ⊤) (t : ℝ) :
    regionalLegendre a b ψ t < ⊤ := by
  obtain ⟨c, hc_pos, hc_le⟩ := hψ.exists_pos_le
  set M : ℝ := b.toReal * max (t - Real.log c) 0
  have hbound : regionalLegendre a b ψ t ≤ (M : EReal) := by
    rw [regionalLegendre_apply]
    refine iSup₂_le fun p hp ↦ ?_
    have hp_pos : 0 < p := lt_of_le_of_lt hψ.1 hp.1
    have hp_lt_b : p < b.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (le_trans hψ.1 hp.1.le) hb).mp hp.2
    have hlog : Real.log c ≤ Real.log (ψ p) := Real.log_le_log hc_pos (hc_le p hp)
    have hnu : p * Real.log c ≤ nuPsi ψ p := by
      rw [nuPsi_apply]
      exact mul_le_mul_of_nonneg_left hlog hp_pos.le
    have hstep1 : p * t - nuPsi ψ p ≤ p * (t - Real.log c) := by linarith
    have hstep2 : p * (t - Real.log c) ≤ p * max (t - Real.log c) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hp_pos.le
    have hstep3 : p * max (t - Real.log c) 0 ≤ M :=
      mul_le_mul_of_nonneg_right hp_lt_b.le (le_max_right _ _)
    exact EReal.coe_le_coe_iff.mpr (le_trans hstep1 (le_trans hstep2 hstep3))
  exact lt_of_le_of_lt hbound (EReal.coe_lt_top M)

private lemma tailMeasure_le_exp_neg_regionalLegendre_unit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} (hψ : IsGLSGenerating a b ψ)
    {g : α → ℝ} (hg : glsENorm μ a b ψ g ≤ 1) {s : ℝ} (hs : 0 < s) :
    tailMeasure μ g s ≤ EReal.exp (-regionalLegendre a b ψ (Real.log s)) := by
  have hpt : ∀ p ∈ glsSupp a b,
      tailMeasure μ g s ≤ EReal.exp (-((p * Real.log s - nuPsi ψ p : ℝ) : EReal)) := by
    intro p hp
    have hp_pos : 0 < p := lt_of_le_of_lt hψ.1 hp.1
    have hψp : 0 < ψ p := hψ.pos hp
    have heLp : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ψ p) := by
      calc
        eLpNorm g (ENNReal.ofReal p) μ
          ≤ glsENorm μ a b ψ g * ENNReal.ofReal (ψ p) := eLpNorm_le_glsENorm_mul hp hψp
        _ ≤ 1 * ENNReal.ofReal (ψ p) := mul_le_mul_left hg _
        _ = ENNReal.ofReal (ψ p) := one_mul _
    have hmarkov : ENNReal.ofReal s ^ p * tailMeasure μ g s ≤ ENNReal.ofReal (ψ p) ^ p :=
      le_trans (mul_rpow_tailMeasure_le_eLpNorm_rpow μ hp_pos s)
        (ENNReal.rpow_le_rpow heLp hp_pos.le)
    rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos hψp, mul_comm] at hmarkov
    have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs p
    have hdiv : tailMeasure μ g s ≤ ENNReal.ofReal (ψ p ^ p) / ENNReal.ofReal (s ^ p) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hsp_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr hmarkov
    rw [← ENNReal.ofReal_div_of_pos hsp_pos] at hdiv
    have hreal : ψ p ^ p / s ^ p = Real.exp (-(p * Real.log s - nuPsi ψ p)) := by
      rw [Real.rpow_def_of_pos hψp, Real.rpow_def_of_pos hs, ← Real.exp_sub, nuPsi_apply]
      congr 1
      ring
    rwa [hreal, ← EReal.exp_coe, EReal.coe_neg] at hdiv
  have hsup : regionalLegendre a b ψ (Real.log s) ≤
      -(EReal.expOrderIso.symm (tailMeasure μ g s)) := by
    rw [regionalLegendre_apply]
    refine iSup₂_le fun p hp ↦ ?_
    have hle := hpt p hp
    rw [← EReal.expOrderIso_apply] at hle
    have hmono := EReal.expOrderIso.symm.monotone hle
    rw [EReal.expOrderIso.symm_apply_apply] at hmono
    exact EReal.le_neg.mp hmono
  have hlog := EReal.expOrderIso.monotone (EReal.le_neg.mp hsup)
  rwa [EReal.expOrderIso.apply_symm_apply, EReal.expOrderIso_apply] at hlog

/-- Generalized Theorem 2.1 of `arXiv:2110.02761`: for any generating function $\psi$ on
$(a, b)$, any $f \in G\psi[a, b]$ with $\gamma = \|f\|_{G\psi} \in (0, \infty)$, and every
$t > 0$, the tail measure satisfies
$T[f](t) \le \exp\bigl(-\nu^*(\ln(t / \gamma))\bigr)$. -/
theorem tailMeasure_le_exp_neg_regionalLegendre
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} (hψ : IsGLSGenerating a b ψ)
    {f : α → ℝ} (hf : MemGLS μ a b ψ f) (hγ : 0 < glsNorm μ a b ψ f)
    {t : ℝ} (ht : 0 < t) :
    tailMeasure μ f t ≤
      EReal.exp (-regionalLegendre a b ψ (Real.log (t / glsNorm μ a b ψ f))) := by
  set γ : ℝ := glsNorm μ a b ψ f
  let g : α → ℝ := γ⁻¹ • f
  have hfg : f = γ • g := (smul_inv_smul₀ hγ.ne' f).symm
  have htail : tailMeasure μ f t = tailMeasure μ g (t / γ) := by
    conv_lhs => rw [hfg]
    rw [tailMeasure_const_smul μ hγ.ne' g t, abs_of_pos hγ]
  have hg_norm : glsNorm μ a b ψ g = 1 := by
    change glsNorm μ a b ψ (γ⁻¹ • f) = 1
    rw [glsNorm_const_smul, abs_of_pos (inv_pos.mpr hγ), inv_mul_cancel₀ hγ.ne']
  have hg_enorm_ne_top : glsENorm μ a b ψ g ≠ ⊤ := by
    change glsENorm μ a b ψ (γ⁻¹ • f) ≠ ⊤
    rw [glsENorm_const_smul]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memGLS_iff.mp hf).2).ne
  have hg_enorm : glsENorm μ a b ψ g ≤ 1 := by
    rw [← ofReal_glsNorm hg_enorm_ne_top, hg_norm, ENNReal.ofReal_one]
  rw [htail]
  exact tailMeasure_le_exp_neg_regionalLegendre_unit hψ hg_enorm (div_pos ht hγ)

/-- Theorem 2.1 (`\label{upp estim}`) of `arXiv:2110.02761`: for $f \in G\psi$ with
$\gamma = \|f\|_{G\psi} \in (0, \infty)$ and $t > e \gamma$,
$T[f](t) \le \exp\bigl(-\nu^*(\ln(t / \gamma))\bigr)$. -/
theorem theorem_2_1_tail_upper_estimate
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} (hψ : IsGLSGenerating a b ψ)
    {f : α → ℝ} (hf : MemGLS μ a b ψ f) (hγ : 0 < glsNorm μ a b ψ f)
    {t : ℝ} (ht : Real.exp 1 * glsNorm μ a b ψ f < t) :
    tailMeasure μ f t ≤
      EReal.exp (-regionalLegendre a b ψ (Real.log (t / glsNorm μ a b ψ f))) :=
  tailMeasure_le_exp_neg_regionalLegendre hψ hf hγ
    (lt_trans (mul_pos (Real.exp_pos 1) hγ) ht)

/-- Real-valued form of `tailMeasure_le_exp_neg_regionalLegendre` when
$\nu^*(\ln(t / \gamma)) < \infty$. -/
theorem tailMeasure_le_exp_neg_regionalLegendre_real
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} (hψ : IsGLSGenerating a b ψ)
    {f : α → ℝ} (hf : MemGLS μ a b ψ f) (hγ : 0 < glsNorm μ a b ψ f)
    {t : ℝ} (ht : 0 < t)
    (hfin : regionalLegendre a b ψ (Real.log (t / glsNorm μ a b ψ f)) < ⊤) :
    tailMeasure μ f t ≤
      ENNReal.ofReal
        (Real.exp (-(regionalLegendre a b ψ (Real.log (t / glsNorm μ a b ψ f))).toReal)) := by
  have hle := tailMeasure_le_exp_neg_regionalLegendre hψ hf hγ ht
  have hbot := regionalLegendre_ne_bot hψ (Real.log (t / glsNorm μ a b ψ f))
  rwa [← EReal.coe_toReal hfin.ne hbot, ← EReal.coe_neg, EReal.exp_coe] at hle

/-- Real-valued specialization of Theorem 2.1 of `arXiv:2110.02761`: when $t > e \gamma$ and
$\nu^*(\ln(t / \gamma)) < \infty$, the tail upper estimate takes the classical real exponential
form `ENNReal.ofReal (Real.exp (-(regionalLegendre a b ψ (Real.log (t / γ))).toReal))`. -/
theorem theorem_2_1_tail_upper_estimate_real
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} {b : ℝ≥0∞} {ψ : ℝ → ℝ} (hψ : IsGLSGenerating a b ψ)
    {f : α → ℝ} (hf : MemGLS μ a b ψ f) (hγ : 0 < glsNorm μ a b ψ f)
    {t : ℝ} (ht : Real.exp 1 * glsNorm μ a b ψ f < t)
    (hfin : regionalLegendre a b ψ (Real.log (t / glsNorm μ a b ψ f)) < ⊤) :
    tailMeasure μ f t ≤
      ENNReal.ofReal
        (Real.exp (-(regionalLegendre a b ψ (Real.log (t / glsNorm μ a b ψ f))).toReal)) :=
  tailMeasure_le_exp_neg_regionalLegendre_real hψ hf hγ
    (lt_trans (mul_pos (Real.exp_pos 1) hγ) ht) hfin

end UpperEstimate

section ExampleAndNonVacuity

/-- Example 2.1 (`t > 1` or `1 ≤ t`): for $g(x) = \exp(-x^\theta)$ on $(0, \infty)$ with
$\theta > 0$, the tail measure satisfies $T[g](t) = 0$ for $t \ge 1$. -/
theorem tailMeasure_exp_neg_rpow_Ioi_zero_of_one_le (θ : ℝ)
    {t : ℝ} (ht : 1 ≤ t) :
    tailMeasure ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      (fun x : ℝ ↦ if 0 < x then Real.exp (-x ^ θ) else 0) t = 0 := by
  have hset :
      {x : ℝ | t < |if 0 < x then Real.exp (-x ^ θ) else 0|} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    split_ifs with hx
    · have hpow : 0 < x ^ θ := Real.rpow_pos_of_pos hx θ
      have hexp : Real.exp (-x ^ θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpow)
      rw [abs_of_pos (Real.exp_pos _)]
      exact le_trans hexp.le ht
    · rw [abs_zero]
      exact le_trans zero_le_one ht
  rw [tailMeasure_def, hset, measure_empty]

/-- Example 2.1 (`t ∈ (0, 1)`): for $g(x) = \exp(-x^\theta)$ on $(0, \infty)$ with $\theta > 0$,
the tail measure satisfies $T[g](t) = |\ln t|^{1 / \theta}$ for $t \in (0, 1)$. -/
theorem tailMeasure_exp_neg_rpow_Ioi_zero_of_lt_one {θ : ℝ} (hθ : 0 < θ)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    tailMeasure ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      (fun x : ℝ ↦ if 0 < x then Real.exp (-x ^ θ) else 0) t =
      ENNReal.ofReal (|Real.log t| ^ (1 / θ)) := by
  have hlog_neg : Real.log t < 0 := Real.log_neg ht0 ht1
  have hlog_pos : 0 < -Real.log t := neg_pos.mpr hlog_neg
  have hset :
      {x : ℝ | t < |if 0 < x then Real.exp (-x ^ θ) else 0|} =
        Ioo 0 ((-Real.log t) ^ (1 / θ)) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor
    · intro hx
      split_ifs at hx with hx0
      · rw [abs_of_pos (Real.exp_pos _)] at hx
        have hlt : x ^ θ < -Real.log t := lt_neg.mp ((Real.log_lt_iff_lt_exp ht0).mpr hx)
        have hrpow : (x ^ θ) ^ (1 / θ) < (-Real.log t) ^ (1 / θ) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hx0.le θ) hlt (one_div_pos.mpr hθ)
        rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hθ.ne', Real.rpow_one] at hrpow
        exact ⟨hx0, hrpow⟩
      · rw [abs_zero] at hx
        exact False.elim (lt_asymm ht0 hx)
    · rintro ⟨hx0, hxb⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, abs_of_pos (Real.exp_pos _)]
      have hrpow : x ^ θ < ((-Real.log t) ^ (1 / θ)) ^ θ := Real.rpow_lt_rpow hx0.le hxb hθ
      rw [← Real.rpow_mul hlog_pos.le, one_div_mul_cancel hθ.ne', Real.rpow_one] at hrpow
      exact (Real.log_lt_iff_lt_exp ht0).mp (lt_neg.mp hrpow)
  rw [tailMeasure_def, hset, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero, abs_of_neg hlog_neg]

/-- The Lebesgue measure restricted to $(0, \infty)$ satisfies the standing
`InfiniteMeasureSpace` hypothesis ($\sigma$-finite with total measure $\infty$). -/
theorem infiniteMeasureSpace_volume_restrict_Ioi_zero :
    InfiniteMeasureSpace ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
  infiniteMeasureSpace_iff.mpr
    ⟨inferInstance, by rw [Measure.restrict_apply_univ, Real.volume_Ioi]⟩

private lemma eLpNorm_exp_neg_Ioi_zero_rpow {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0)
      (ENNReal.ofReal p) ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) ^ p =
      ENNReal.ofReal (1 / p) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hcongr :
      ∫⁻ x in Ioi (0 : ℝ), ‖f x‖ₑ ^ p =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-p * x)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    change ‖if 0 < x then Real.exp (-x) else 0‖ₑ ^ p = ENNReal.ofReal (Real.exp (-p * x))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    ring
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hp) 0]
  simp [neg_div_neg_eq]

/-- Non-vacuity witness for Section 2 of `arXiv:2110.02761`: on the infinite-measure space
`((0, ∞), dx)`, the exponential decay function $f(x) = \mathbf{1}_{(0,\infty)}(x) e^{-x}$
with generating function $\psi \equiv 1$ on $(1, 2)$ satisfies `InfiniteMeasureSpace`,
`IsGLSGenerating`, `MemGLS`, `0 < glsNorm`, `Real.exp 1 * glsNorm < 4`, and
`regionalLegendre < ∞` simultaneously. -/
theorem upperEstimate_nonvacuity :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
    let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    let ψ : ℝ → ℝ := fun _ ↦ 1
    let γ : ℝ := glsNorm μ 1 (ENNReal.ofReal 2) ψ f
    InfiniteMeasureSpace μ ∧
      IsGLSGenerating 1 (ENNReal.ofReal 2) ψ ∧
      MemGLS μ 1 (ENNReal.ofReal 2) ψ f ∧
      0 < γ ∧
      Real.exp 1 * γ < 4 ∧
      regionalLegendre 1 (ENNReal.ofReal 2) ψ (Real.log (4 / γ)) < ⊤ := by
  intro μ f ψ γ
  have hinf : InfiniteMeasureSpace μ := infiniteMeasureSpace_volume_restrict_Ioi_zero
  have hψ : IsGLSGenerating 1 (ENNReal.ofReal 2) ψ := by
    refine ⟨zero_le_one, (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two,
      fun _ _ ↦ zero_lt_one, 1, zero_lt_one, fun _ _ ↦ le_rfl⟩
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have henorm_le : glsENorm μ 1 (ENNReal.ofReal 2) ψ f ≤ 1 := by
    rw [glsENorm_le_iff]
    intro p hp
    have hp1 : 1 < p := hp.1
    have hp_pos : 0 < p := lt_trans zero_lt_one hp1
    have hpsi_eq : ENNReal.ofReal (ψ p) = 1 := ENNReal.ofReal_one
    rw [hpsi_eq, div_one]
    have hrpow_le : eLpNorm f (ENNReal.ofReal p) μ ^ p ≤ 1 := by
      rw [eLpNorm_exp_neg_Ioi_zero_rpow hp_pos]
      exact ENNReal.ofReal_le_one.mpr ((div_le_one hp_pos).mpr hp1.le)
    have hroot := ENNReal.rpow_le_rpow hrpow_le (one_div_nonneg.mpr hp_pos.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.one_rpow] at hroot
  have hf_mem : MemGLS μ 1 (ENNReal.ofReal 2) ψ f :=
    ⟨hf_meas.aestronglyMeasurable, lt_of_le_of_lt henorm_le ENNReal.one_lt_top⟩
  have hγ_pos : 0 < γ := by
    have hp_mem : (3 / 2 : ℝ) ∈ glsSupp 1 (ENNReal.ofReal 2) := by
      rw [glsSupp_ofReal zero_le_one]
      norm_num
    have heLp_ne_zero : eLpNorm f (ENNReal.ofReal (3 / 2)) μ ≠ 0 := by
      intro hzero
      have hpow := eLpNorm_exp_neg_Ioi_zero_rpow (p := 3 / 2) (by norm_num)
      rw [hzero, ENNReal.zero_rpow_of_pos (by norm_num)] at hpow
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (3 / 2 : ℝ)) :=
        ENNReal.ofReal_pos.mpr (by norm_num)
      exact hpos.ne hpow
    have henorm_pos : 0 < glsENorm μ 1 (ENNReal.ofReal 2) ψ f := by
      have hle : eLpNorm f (ENNReal.ofReal (3 / 2)) μ / ENNReal.ofReal (ψ (3 / 2)) ≤
          glsENorm μ 1 (ENNReal.ofReal 2) ψ f :=
        le_iSup₂ (f := fun p _ ↦ eLpNorm f (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p))
          (3 / 2) hp_mem
      have hdiv_pos : 0 < eLpNorm f (ENNReal.ofReal (3 / 2)) μ / ENNReal.ofReal (ψ (3 / 2)) := by
        change 0 < eLpNorm f (ENNReal.ofReal (3 / 2)) μ / ENNReal.ofReal 1
        rw [ENNReal.ofReal_one, div_one]
        exact pos_iff_ne_zero.mpr heLp_ne_zero
      exact lt_of_lt_of_le hdiv_pos hle
    exact ENNReal.toReal_pos henorm_pos.ne' (memGLS_iff.mp hf_mem).2.ne
  have hγ_le : γ ≤ 1 := by
    change (glsENorm μ 1 (ENNReal.ofReal 2) ψ f).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top henorm_le
  have ht_gt : Real.exp 1 * γ < 4 := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [Real.exp_pos 1]
  have hfin : regionalLegendre 1 (ENNReal.ofReal 2) ψ (Real.log (4 / γ)) < ⊤ :=
    regionalLegendre_lt_top_of_ne_top hψ ENNReal.ofReal_ne_top (Real.log (4 / γ))
  exact ⟨hinf, hψ, hf_mem, hγ_pos, ht_gt, hfin⟩

end ExampleAndNonVacuity

end Papers.arxiv_2110_02761

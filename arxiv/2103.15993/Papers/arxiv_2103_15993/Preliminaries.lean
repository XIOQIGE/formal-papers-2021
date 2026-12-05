module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Y. Aravkin, Robert Baraldi,
   Dominique Orban, "A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized
   Optimization", arXiv:2103.15993, https://arxiv.org/abs/2103.15993, DOI:
   https://doi.org/10.1137/21m1409536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15993.Defs

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries: Moreau Envelopes, Subdifferentials, and Proximal-Gradient Descent

Formalization of Section 2 (`preliminaries.tex`) and the first-step proximal-gradient trust-region
decrease inequality (`trustregion.tex`) of Aravkin, Baraldi, and Orban, *A Proximal Quasi-Newton
Trust-Region Method for Nonsmooth Regularized Optimization* (`arXiv:2103.15993`):

- `descent_lemma`: $C^1$ quadratic upper bound under $L$-Lipschitz gradient;
- `prop_prox`: Proposition 2.3 (nonemptiness and compactness of the proximal mapping, joint
  continuity of the Moreau envelope, monotonicity and convergence $e_{\nu h}(x) \nearrow h(x)$);
- `prop_rtrw`: Proposition 2.5 (Fermat local optimality, convex sufficiency via the limiting
  subdifferential, and smooth sum rule);
- `prop_pg_descent`, `prop_pg_descent_proxBounded`, `decrease_smooth_palm`, and
  `pg1_decrease_optimMeasure` / `pg1_decrease_palm`: Proposition 2.6 and its trust-region
  first-step specialization.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

private lemma gradient_eq_of_fderiv_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x y : E}
    (h : fderiv ℝ f x = fderiv ℝ g y) :
    gradient f x = gradient g y := by
  simp only [gradient, h]

private lemma ne_bot_of_mem_proxMap {E : Type*} [NormedAddCommGroup E]
    {ψ : E → EReal} {ν : ℝ} {x w : E} (hw : w ∈ proxMap ψ ν x) (z : E) :
    ψ z ≠ ⊥ := by
  intro hz
  have hbot : moreauEnv ψ ν x ≠ ⊥ := (mem_proxMap_iff.mp hw).1
  have hle : moreauEnv ψ ν x ≤ VariationalAnalysis.highOrderProxObj ψ 2 ν x z := by
    rw [moreauEnv_def]
    exact VariationalAnalysis.highOrderMoreauEnv_le ψ 2 ν x z
  rw [VariationalAnalysis.highOrderProxObj_apply, hz, EReal.bot_add] at hle
  exact hbot (le_antisymm hle bot_le)

public section

/-! ### Descent lemma for $C^1$ functions with Lipschitz gradient -/

section DescentLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Classical descent lemma: if $\varphi \in C^1(E)$ has $L$-Lipschitz gradient ($L \ge 0$), then
$\varphi(y) \le \varphi(x) + \langle \nabla \varphi(x), y - x \rangle + \frac{L}{2}\|y - x\|^2$. -/
theorem descent_lemma {φ : E → ℝ} {L : ℝ} (hφ : ContDiff ℝ 1 φ) (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖) (x y : E) :
    φ y ≤ φ x + ⟪gradient φ x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  set d : E := y - x
  let g : ℝ → ℝ := fun t ↦ φ (x + t • d)
  let g' : ℝ → ℝ := fun t ↦ ⟪gradient φ (x + t • d), d⟫
  have hdiff : ∀ z : E, DifferentiableAt ℝ φ z := fun z ↦
    (hφ.differentiable one_ne_zero).differentiableAt
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have hgrad : HasGradientAt φ (gradient φ (x + t • d)) (x + t • d) :=
      (hdiff (x + t • d)).hasGradientAt
    have hfderiv : HasFDerivAt φ (innerSL ℝ (gradient φ (x + t • d))) (x + t • d) :=
      (hasGradientAt_iff_hasFDerivAt).mp hgrad
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa using (hasDerivAt_id t).smul_const d |>.const_add x
    have hcomp := hfderiv.comp_hasDerivAt t hline
    simpa [g, g', Function.comp_def, innerSL_apply_apply] using hcomp
  have hgrad_cont : Continuous (gradient φ) := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖gradient φ v - gradient φ u‖
        ≤ L * ‖v - u‖ := hlip v u
      _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hg'_cont : Continuous g' := by
    have hline_cont : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hgrad_cont.comp hline_cont).inner continuous_const
  have hint : IntervalIntegrable g' MeasureTheory.volume 0 1 :=
    hg'_cont.intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hg1 : g 1 = φ y := by simp [g, d]
  have hg0 : g 0 = φ x := by simp [g]
  let rhs : ℝ → ℝ := fun t ↦ ⟪gradient φ x, d⟫ + L * ‖d‖ ^ 2 * t
  have hrhs_int : IntervalIntegrable rhs MeasureTheory.volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, g' t ≤ ∫ t in (0 : ℝ)..1, rhs t := by
    refine intervalIntegral.integral_mono_on zero_le_one hint hrhs_int fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have h1 : g' t - ⟪gradient φ x, d⟫ = ⟪gradient φ (x + t • d) - gradient φ x, d⟫ := by
      simp only [g', inner_sub_left]
    have h2 : ⟪gradient φ (x + t • d) - gradient φ x, d⟫ ≤
        ‖gradient φ (x + t • d) - gradient φ x‖ * ‖d‖ := real_inner_le_norm _ _
    have h3 : ‖gradient φ (x + t • d) - gradient φ x‖ ≤ L * (t * ‖d‖) := by
      have hsub : (x + t • d) - x = t • d := add_sub_cancel_left x (t • d)
      calc ‖gradient φ (x + t • d) - gradient φ x‖
          ≤ L * ‖(x + t • d) - x‖ := hlip _ _
        _ = L * ‖t • d‖ := by rw [hsub]
        _ = L * (t * ‖d‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have h4 : g' t - ⟪gradient φ x, d⟫ ≤ L * ‖d‖ ^ 2 * t := by
      calc g' t - ⟪gradient φ x, d⟫
          ≤ ‖gradient φ (x + t • d) - gradient φ x‖ * ‖d‖ := h1 ▸ h2
        _ ≤ (L * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
        _ = L * ‖d‖ ^ 2 * t := by ring
    dsimp only [rhs]
    linarith
  have hrhs_val : ∫ t in (0 : ℝ)..1, rhs t = ⟪gradient φ x, d⟫ + (L / 2) * ‖d‖ ^ 2 := by
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 2 / 2) (f' := fun t : ℝ ↦ t)
        (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    have hadd : ∫ t in (0 : ℝ)..1, rhs t =
        (∫ _ in (0 : ℝ)..1, ⟪gradient φ x, d⟫) +
          ∫ t in (0 : ℝ)..1, L * ‖d‖ ^ 2 * t :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [hadd, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, hid]
    ring
  linarith [hftc, hg1, hg0, hmono, hrhs_val]

end DescentLemma

/-! ### Proposition 2.3: Properties of the Moreau envelope and proximal mapping -/

section PropProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Part 1 of Proposition 2.3 (`prop:prox`): for a proper lsc prox-bounded function $h$ and
$\nu \in (0, \nu_h)$, the proximal set $\mathrm{prox}_{\nu h}(x)$ is nonempty and compact. -/
theorem prop_prox_nonempty_compact {h : E → EReal}
    (hh : VariationalAnalysis.IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {ν : ℝ} (hν : 0 < ν) (hν_lt : ENNReal.ofReal ν < proxThreshold h) (x : E) :
    (proxMap h ν x).Nonempty ∧ IsCompact (proxMap h ν x) := by
  have hp : (1 : ℝ) < 2 := by norm_num
  rw [proxThreshold_def] at hν_lt
  refine ⟨?_, ?_⟩
  · rw [proxMap_def]
    exact VariationalAnalysis.nonempty_highOrderProxOp hh hlsc hp hν hν_lt x
  · rw [proxMap_def]
    exact VariationalAnalysis.isCompact_highOrderProxOp hh hlsc hp hν hν_lt x

/-- Part 2a of Proposition 2.3 (`prop:prox`): the Moreau envelope $(\nu, x) \mapsto e_{\nu h}(x)$
is jointly continuous at every $(\nu_0, x_0)$ with $0 < \nu_0 < \nu_h$. -/
theorem prop_prox_continuousAt {h : E → EReal}
    (hh : VariationalAnalysis.IsProperPotential h) (hlsc : LowerSemicontinuous h)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) (hν₀_lt : ENNReal.ofReal ν₀ < proxThreshold h) (x₀ : E) :
    ContinuousAt (fun q : ℝ × E ↦ moreauEnv h q.1 q.2) (ν₀, x₀) := by
  have hp : (1 : ℝ) < 2 := by norm_num
  rw [proxThreshold_def] at hν₀_lt
  rw [ContinuousAt, tendsto_iff_seq_tendsto]
  intro q hq
  have hq1 : Tendsto (fun k ↦ (q k).1) atTop (𝓝 ν₀) :=
    (continuous_fst.tendsto (ν₀, x₀)).comp hq
  have hq2 : Tendsto (fun k ↦ (q k).2) atTop (𝓝 x₀) :=
    (continuous_snd.tendsto (ν₀, x₀)).comp hq
  have htoReal : Tendsto (fun k ↦ (moreauEnv h (q k).1 (q k).2).toReal) atTop
      (𝓝 (moreauEnv h ν₀ x₀).toReal) := by
    simp only [moreauEnv_def]
    exact VariationalAnalysis.tendsto_toReal_highOrderMoreauEnv_of_tendsto
      hh hlsc hp hν₀ hν₀_lt hq2 hq1
  have hcoe_tend : Tendsto (fun k ↦ ((moreauEnv h (q k).1 (q k).2).toReal : EReal)) atTop
      (𝓝 ((moreauEnv h ν₀ x₀).toReal : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp htoReal
  have hm0_eq : ((moreauEnv h ν₀ x₀).toReal : EReal) = moreauEnv h ν₀ x₀ := by
    rw [moreauEnv_def]
    exact EReal.coe_toReal (VariationalAnalysis.highOrderMoreauEnv_ne_top hh 2 ν₀ x₀)
      (VariationalAnalysis.highOrderMoreauEnv_ne_bot hh hlsc hp hν₀ hν₀_lt x₀)
  rw [hm0_eq] at hcoe_tend
  have hev_pos : ∀ᶠ k in atTop, 0 < (q k).1 := hq1.eventually (Ioi_mem_nhds hν₀)
  obtain ⟨ν_hi, hν_lt_hi, hν_hi_pos, x', hx'⟩ :=
    VariationalAnalysis.exists_gt_of_lt_highOrderProxThreshold hν₀_lt
  have hν_hi_le : ENNReal.ofReal ν_hi ≤ VariationalAnalysis.highOrderProxThreshold h 2 := by
    rw [VariationalAnalysis.highOrderProxThreshold_def]
    exact le_sSup ⟨ν_hi, hν_hi_pos, rfl, x', hx'⟩
  have hev_lt : ∀ᶠ k in atTop, (q k).1 < ν_hi := hq1.eventually (Iio_mem_nhds hν_lt_hi)
  refine hcoe_tend.congr' ?_
  filter_upwards [hev_pos, hev_lt] with k hk_pos hk_lt
  have hk_lt_th : ENNReal.ofReal (q k).1 < VariationalAnalysis.highOrderProxThreshold h 2 := by
    calc ENNReal.ofReal (q k).1
        < ENNReal.ofReal ν_hi := (ENNReal.ofReal_lt_ofReal_iff hν_hi_pos).mpr hk_lt
      _ ≤ VariationalAnalysis.highOrderProxThreshold h 2 := hν_hi_le
  dsimp only [Function.comp_apply]
  rw [moreauEnv_def]
  exact EReal.coe_toReal (VariationalAnalysis.highOrderMoreauEnv_ne_top hh 2 (q k).1 (q k).2)
    (VariationalAnalysis.highOrderMoreauEnv_ne_bot hh hlsc hp hk_pos hk_lt_th (q k).2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Part 2b of Proposition 2.3 (`prop:prox`): $e_{\nu h}(x)$ is antitone in $\nu > 0$. -/
theorem prop_prox_antitone (h : E → EReal) {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hle : ν₁ ≤ ν₂) (x : E) :
    moreauEnv h ν₂ x ≤ moreauEnv h ν₁ x := by
  rw [moreauEnv_def, moreauEnv_def]
  exact VariationalAnalysis.highOrderMoreauEnv_antitone_gamma h (by norm_num) hν₁ hle x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Part 2c of Proposition 2.3 (`prop:prox`): for a proper lsc prox-bounded function $h$,
$e_{\nu h}(x) \nearrow h(x)$ as $\nu \searrow 0$. -/
theorem prop_prox_tendsto_zero {h : E → EReal}
    (hh : VariationalAnalysis.IsProperPotential h) (hlsc : LowerSemicontinuous h)
    (hpb : IsProxBounded h) (x : E) :
    Tendsto (fun ν : ℝ ↦ moreauEnv h ν x) (𝓝[>] 0) (𝓝 (h x)) := by
  have hp : (1 : ℝ) < 2 := by norm_num
  have hp0 : (0 : ℝ) < 2 := by norm_num
  rw [isProxBounded_def, VariationalAnalysis.isHighOrderProxBounded_iff_exists_rpow_lower_bound hp]
    at hpb
  obtain ⟨c, hc_nonneg, b, hbound⟩ := hpb
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun u hu ↦ ?_⟩
  · -- Lower bound: find real `r` with `a < (r : EReal) < h x`
    obtain ⟨r, har, hrx⟩ : ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < h x := by
      cases a with
      | bot =>
        cases hxh : h x with
        | bot => exact absurd hxh (hh.ne_bot x)
        | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
        | coe y => exact ⟨y - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact absurd ha (not_lt.mpr le_top)
      | coe a₀ =>
        cases hxh : h x with
        | bot => exact absurd hxh (hh.ne_bot x)
        | top =>
          exact ⟨a₀ + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
        | coe y =>
          rw [hxh, EReal.coe_lt_coe_iff] at ha
          refine ⟨(a₀ + y) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hnhds : ∀ᶠ y in 𝓝 x, (r : EReal) < h y := hlsc x (r : EReal) hrx
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    let base : ℝ := b - 2 * c * ‖x‖ ^ 2
    let M : ℝ := max 0 (r - base)
    have hM_nonneg : 0 ≤ M := le_max_left _ _
    let K : ℝ := 2 * c + M / δ ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    let ν₀ : ℝ := (2 * K)⁻¹
    have hν₀_pos : 0 < ν₀ := inv_pos.mpr (by positivity)
    have hmem : Set.Ioo (0 : ℝ) ν₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hν₀_pos
    refine Filter.mem_of_superset hmem fun ν hν ↦ ?_
    have hν_pos : 0 < ν := hν.1
    have hν_lt : ν < ν₀ := hν.2
    refine lt_of_lt_of_le har ?_
    rw [moreauEnv_def, VariationalAnalysis.le_highOrderMoreauEnv_iff]
    intro y
    rw [VariationalAnalysis.highOrderProxObj_apply]
    by_cases hy : ‖x - y‖ < δ
    · have hdist : dist y x < δ := by rwa [dist_eq_norm, norm_sub_rev]
      have hry : (r : EReal) < h y := hδ hdist
      have hpen : (0 : EReal) ≤ ((‖x - y‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) := by
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff, Real.rpow_two]
        positivity
      calc (r : EReal) = (r : EReal) + 0 := (add_zero _).symm
        _ ≤ h y + ((‖x - y‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) := add_le_add hry.le hpen
    · push Not at hy
      have hynorm_sq : ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
        have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
          calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
            _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
        have hsq : ‖y‖ ^ 2 ≤ (‖x - y‖ + ‖x‖) ^ 2 := by
          nlinarith [norm_nonneg y, norm_nonneg (x - y), norm_nonneg x]
        nlinarith [sq_nonneg (‖x - y‖ - ‖x‖)]
      have hinv : K ≤ (2 * ν)⁻¹ := by
        have h1 : 2 * ν < 2 * ν₀ := by linarith
        have h2 : (2 * ν₀)⁻¹ < (2 * ν)⁻¹ := (inv_lt_inv₀ (by positivity) (by positivity)).mpr h1
        have h3 : (2 * ν₀)⁻¹ = K := by
          dsimp only [ν₀]
          field_simp [hK_pos.ne']
        linarith
      have hcoeff : M / δ ^ 2 ≤ (2 * ν)⁻¹ - 2 * c := by
        dsimp only [K] at hinv
        linarith
      have hδ2 : δ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        nlinarith [norm_nonneg (x - y)]
      have hquad : M ≤ ((2 * ν)⁻¹ - 2 * c) * ‖x - y‖ ^ 2 := by
        have hnonneg : 0 ≤ (2 * ν)⁻¹ - 2 * c := le_trans (by positivity) hcoeff
        calc M = (M / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
          _ ≤ ((2 * ν)⁻¹ - 2 * c) * δ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff (sq_nonneg δ)
          _ ≤ ((2 * ν)⁻¹ - 2 * c) * ‖x - y‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hδ2 hnonneg
      have hreal : r ≤ (b - c * ‖y‖ ^ (2 : ℝ)) + ‖x - y‖ ^ (2 : ℝ) / (2 * ν) := by
        rw [Real.rpow_two, Real.rpow_two, div_eq_inv_mul]
        have hM_ge : r - base ≤ M := le_max_right _ _
        have hcy : c * ‖y‖ ^ 2 ≤ 2 * c * ‖x - y‖ ^ 2 + 2 * c * ‖x‖ ^ 2 := by
          nlinarith [hynorm_sq]
        dsimp only [base] at hM_ge
        linarith
      calc (r : EReal)
          ≤ (((b - c * ‖y‖ ^ (2 : ℝ)) + ‖x - y‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr hreal
        _ = ((b - c * ‖y‖ ^ (2 : ℝ) : ℝ) : EReal) +
              ((‖x - y‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) := EReal.coe_add _ _
        _ ≤ h y + ((‖x - y‖ ^ (2 : ℝ) / (2 * ν) : ℝ) : EReal) := add_le_add (hbound y) le_rfl
  · -- Upper bound: `moreauEnv h ν x ≤ h x < u` for all `ν > 0`
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hle : moreauEnv h ν x ≤ h x := by
      rw [moreauEnv_def]
      exact VariationalAnalysis.highOrderMoreauEnv_le_self h hp0 x
    exact lt_of_le_of_lt hle hu

/-- Proposition 2.3 (`prop:prox`): combined properties of the proximal mapping and Moreau envelope
of a proper lsc prox-bounded function $h : E \to \overline{\mathbb{R}}$. -/
theorem prop_prox {h : E → EReal}
    (hh : VariationalAnalysis.IsProperPotential h) (hlsc : LowerSemicontinuous h)
    (hpb : IsProxBounded h) {ν : ℝ} (hν : 0 < ν)
    (hν_lt : ENNReal.ofReal ν < proxThreshold h) (x : E) :
    ((proxMap h ν x).Nonempty ∧ IsCompact (proxMap h ν x)) ∧
      ContinuousAt (fun q : ℝ × E ↦ moreauEnv h q.1 q.2) (ν, x) ∧
      (∀ {ν₁ ν₂ : ℝ}, 0 < ν₁ → ν₁ ≤ ν₂ → moreauEnv h ν₂ x ≤ moreauEnv h ν₁ x) ∧
      Tendsto (fun t : ℝ ↦ moreauEnv h t x) (𝓝[>] 0) (𝓝 (h x)) :=
  ⟨prop_prox_nonempty_compact hh hlsc hν hν_lt x,
    prop_prox_continuousAt hh hlsc hν hν_lt x,
    fun hν₁ hle ↦ prop_prox_antitone h hν₁ hle x,
    prop_prox_tendsto_zero hh hlsc hpb x⟩

end PropProx

/-! ### Proposition 2.5: Optimality conditions and subdifferential calculus -/

section PropRTRW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Part 1 of Proposition 2.5 (`prop:rtrw`): if a proper function $\phi$ has a finite local
minimum at $\bar{x}$, then $0 \in \hat{\partial}\phi(\bar{x}) \subseteq \partial\phi(\bar{x})$. -/
theorem prop_rtrw_local_min {φ : E → EReal} {xBar : E}
    (hφ : VariationalAnalysis.IsProperPotential φ) (htop : φ xBar ≠ ⊤) (hmin : IsLocalMin φ xBar) :
    (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff φ xBar ∧
      VariationalAnalysis.frechetSubdiff φ xBar ⊆ VariationalAnalysis.limitingSubdiff φ xBar :=
  ⟨VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin (hφ.ne_bot xBar) htop hmin,
    VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff φ xBar⟩

/-- Part 2 of Proposition 2.5 (`prop:rtrw`): if $\phi$ has convex epigraph and
$0 \in \partial \phi(\bar{x})$, then $\bar{x}$ is a global minimum of $\phi$. -/
theorem prop_rtrw_convex_min {φ : E → EReal} {xBar : E}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hzero : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar) :
    IsMinOn φ Set.univ xBar := by
  rw [VariationalAnalysis.mem_limitingSubdiff_iff] at hzero
  obtain ⟨hbot, htop, u, η, hη, hu, hval, hη_lim⟩ := hzero
  intro y _
  change φ xBar ≤ φ y
  have hsub : ∀ n, φ (u n) ≠ ⊥ ∧ φ (u n) ≠ ⊤ ∧
      φ (u n) + (η n (y - u n) : EReal) ≤ φ y := by
    intro n
    have hmem : η n ∈ TauCeti.subdifferential (VariationalAnalysis.evalPairing E) φ (u n) := by
      rw [← VariationalAnalysis.frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv]
      exact hη n
    rw [TauCeti.mem_subdifferential_iff] at hmem
    refine ⟨hmem.1, hmem.2.1, ?_⟩
    simpa [VariationalAnalysis.evalPairing_apply] using hmem.2.2 y
  cases hy : φ y with
  | top => exact le_top
  | bot =>
    exfalso
    have h0 := (hsub 0).2.2
    rw [hy] at h0
    have hfin : φ (u 0) + (η 0 (y - u 0) : EReal) =
        (((φ (u 0)).toReal + η 0 (y - u 0) : ℝ) : EReal) := by
      rw [EReal.coe_add, EReal.coe_toReal (hsub 0).2.1 (hsub 0).1]
    rw [hfin] at h0
    exact (EReal.coe_ne_bot _) (le_antisymm h0 bot_le)
  | coe r =>
    have hineq : ∀ n, (φ (u n)).toReal + η n (y - u n) ≤ r := by
      intro n
      have h0 := (hsub n).2.2
      rw [hy] at h0
      have hfin : φ (u n) + (η n (y - u n) : EReal) =
          (((φ (u n)).toReal + η n (y - u n) : ℝ) : EReal) := by
        rw [EReal.coe_add, EReal.coe_toReal (hsub n).2.1 (hsub n).1]
      rw [hfin, EReal.coe_le_coe_iff] at h0
      exact h0
    have hpair : Tendsto (fun n ↦ η n (y - u n)) atTop (𝓝 (0 : ℝ)) := by
      have hdiff : Tendsto (fun n ↦ y - u n) atTop (𝓝 (y - xBar)) :=
        tendsto_const_nhds.sub hu
      have hcont : Continuous (fun p : (E →L[ℝ] ℝ) × E ↦ p.1 p.2) :=
        isBoundedBilinearMap_apply.continuous
      have hcomp := (hcont.tendsto (0, y - xBar)).comp (hη_lim.prodMk_nhds hdiff)
      simpa only [Function.comp_def, zero_apply] using hcomp
    have hsum : Tendsto (fun n ↦ (φ (u n)).toReal + η n (y - u n)) atTop
        (𝓝 ((φ xBar).toReal + 0)) := hval.add hpair
    rw [add_zero] at hsum
    have hle_real : (φ xBar).toReal ≤ r :=
      le_of_tendsto hsum (Eventually.of_forall hineq)
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    exact hle_real

/-- Part 3 of Proposition 2.5 (`prop:rtrw`): smooth sum rule for the limiting subdifferential. -/
theorem prop_rtrw_sum_rule {f : E → ℝ} {h : E → EReal} {xBar : E}
    (hf : ContDiffAt ℝ 1 f xBar) :
    VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + h y) xBar =
      (fun ξ ↦ fderiv ℝ f xBar + ξ) '' VariationalAnalysis.limitingSubdiff h xBar := by
  have hcomm : (fun y ↦ (f y : EReal) + h y) = (fun y ↦ h y + (f y : EReal)) := by
    ext y; exact add_comm _ _
  ext ξ
  rw [hcomm, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf]
  constructor
  · intro hξ
    exact ⟨ξ - fderiv ℝ f xBar, hξ, add_sub_cancel _ _⟩
  · rintro ⟨η, hη, rfl⟩
    simpa [add_sub_cancel_left] using hη

/-- Proposition 2.5 (`prop:rtrw`): Fermat optimality, convex sufficiency, and smooth sum rule. -/
theorem prop_rtrw {φ : E → EReal} {xBar : E}
    (hφ : VariationalAnalysis.IsProperPotential φ) (htop : φ xBar ≠ ⊤) :
    (IsLocalMin φ xBar →
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff φ xBar ∧
        VariationalAnalysis.frechetSubdiff φ xBar ⊆ VariationalAnalysis.limitingSubdiff φ xBar) ∧
    (Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} →
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar → IsMinOn φ Set.univ xBar) ∧
    (∀ {f : E → ℝ}, ContDiffAt ℝ 1 f xBar →
      VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
        (fun ξ ↦ fderiv ℝ f xBar + ξ) '' VariationalAnalysis.limitingSubdiff φ xBar) :=
  ⟨fun hmin ↦ prop_rtrw_local_min hφ htop hmin,
    fun hconv h0 ↦ prop_rtrw_convex_min hconv h0,
    fun hf ↦ prop_rtrw_sum_rule hf⟩

end PropRTRW

/-! ### Proposition 2.6: Proximal-gradient descent and first-step trust-region decrease -/

section ProxGradDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Fundamental single-step optimality inequality for a proximal-gradient step
$s_{\mathrm{next}} \in \mathrm{prox}_{\nu \psi}(s_{\mathrm{curr}} - \nu g)$. -/
theorem proxMap_step_ineq {ψ : E → EReal} {ν : ℝ} {s_curr s_next g : E}
    (hν : 0 < ν) (hcurr_top : ψ s_curr ≠ ⊤)
    (hstep : s_next ∈ proxMap ψ ν (s_curr - ν • g)) :
    ψ s_next ≠ ⊥ ∧ ψ s_next ≠ ⊤ ∧
      (ψ s_next).toReal + ⟪g, s_next - s_curr⟫ ≤
        (ψ s_curr).toReal - (1 / 2) * ν⁻¹ * ‖s_next - s_curr‖ ^ 2 := by
  have hstep' : s_next ∈ VariationalAnalysis.highOrderProxOp ψ 2 ν (s_curr - ν • g) := by
    rwa [proxMap_def] at hstep
  have hnext_bot : ψ s_next ≠ ⊥ :=
    VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hstep'
  have hnext_top : ψ s_next ≠ ⊤ :=
    VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hstep'
  have hcurr_bot : ψ s_curr ≠ ⊥ := ne_bot_of_mem_proxMap hstep s_curr
  refine ⟨hnext_bot, hnext_top, ?_⟩
  have hmin : VariationalAnalysis.highOrderProxObj ψ 2 ν (s_curr - ν • g) s_next ≤
      VariationalAnalysis.highOrderProxObj ψ 2 ν (s_curr - ν • g) s_curr :=
    VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hstep'
      (Set.mem_univ s_curr)
  rw [VariationalAnalysis.highOrderProxObj_apply, VariationalAnalysis.highOrderProxObj_apply,
    ← EReal.coe_toReal hnext_top hnext_bot, ← EReal.coe_toReal hcurr_top hcurr_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Real.rpow_two, Real.rpow_two] at hmin
  have hlhs : ‖(s_curr - ν • g) - s_next‖ ^ 2 =
      ‖s_next - s_curr‖ ^ 2 + 2 * ν * ⟪g, s_next - s_curr⟫ + ν ^ 2 * ‖g‖ ^ 2 := by
    have hsub : (s_curr - ν • g) - s_next = -(s_next - s_curr + ν • g) := by abel
    rw [hsub, norm_neg, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hν,
      inner_smul_right, real_inner_comm]
    ring
  have hrhs : ‖(s_curr - ν • g) - s_curr‖ ^ 2 = ν ^ 2 * ‖g‖ ^ 2 := by
    have hsub : (s_curr - ν • g) - s_curr = -(ν • g) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hν]
    ring
  rw [hlhs, hrhs] at hmin
  have h2ν_pos : 0 < 2 * ν := by positivity
  have hmul := mul_le_mul_of_nonneg_right hmin h2ν_pos.le
  have hclear : (ψ s_next).toReal * (2 * ν) +
      (‖s_next - s_curr‖ ^ 2 + 2 * ν * ⟪g, s_next - s_curr⟫ + ν ^ 2 * ‖g‖ ^ 2) ≤
      (ψ s_curr).toReal * (2 * ν) + ν ^ 2 * ‖g‖ ^ 2 := by
    have h1 : ((ψ s_next).toReal +
        (‖s_next - s_curr‖ ^ 2 + 2 * ν * ⟪g, s_next - s_curr⟫ + ν ^ 2 * ‖g‖ ^ 2) / (2 * ν)) *
        (2 * ν) =
        (ψ s_next).toReal * (2 * ν) +
        (‖s_next - s_curr‖ ^ 2 + 2 * ν * ⟪g, s_next - s_curr⟫ + ν ^ 2 * ‖g‖ ^ 2) := by
      field_simp [h2ν_pos.ne']
    have h2 : ((ψ s_curr).toReal + ν ^ 2 * ‖g‖ ^ 2 / (2 * ν)) * (2 * ν) =
        (ψ s_curr).toReal * (2 * ν) + ν ^ 2 * ‖g‖ ^ 2 := by
      field_simp [h2ν_pos.ne']
    linarith
  have hdiv : ((ψ s_next).toReal + ⟪g, s_next - s_curr⟫ +
      (1 / 2) * ν⁻¹ * ‖s_next - s_curr‖ ^ 2) * (2 * ν) ≤ (ψ s_curr).toReal * (2 * ν) := by
    have hkey : ((ψ s_next).toReal + ⟪g, s_next - s_curr⟫ +
        (1 / 2) * ν⁻¹ * ‖s_next - s_curr‖ ^ 2) * (2 * ν) =
        (ψ s_next).toReal * (2 * ν) + 2 * ν * ⟪g, s_next - s_curr⟫ + ‖s_next - s_curr‖ ^ 2 := by
      field_simp [hν.ne']
    linarith
  have hfinal := le_of_mul_le_mul_right hdiv h2ν_pos
  linarith

/-- Applying an `IsProxGradSeq` hypothesis at iteration index `j`. -/
theorem isProxGradSeq_apply {φ : E → ℝ} {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hs : IsProxGradSeq φ ψ ν s) (j : ℕ) :
    s (j + 1) ∈ proxMap ψ ν (s j - ν • gradient φ (s j)) := by
  rw [isProxGradSeq_def] at hs
  exact hs j

/-- Finiteness of $\psi(s_j)$ along any proximal-gradient sequence initialized with
$\psi(s_0) \ne \top$. -/
theorem proxGradSeq_psi_ne_top {φ : E → ℝ} {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq φ ψ ν s) (j : ℕ) :
    ψ (s j) ≠ ⊤ := by
  cases j with
  | zero => exact hψ0
  | succ k =>
    have hk : s (k + 1) ∈ VariationalAnalysis.highOrderProxOp ψ 2 ν
        (s k - ν • gradient φ (s k)) := by
      simpa [proxMap_def] using isProxGradSeq_apply hs k
    exact VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hk

/-- Proposition 2.6 (`prop:pg-descent`) and its prox-bounded generalization (`preliminaries.tex`):
for any proximal-gradient sequence `s` with $\varphi \in C^1$, $L$-Lipschitz $\nabla \varphi$,
$0 < \nu$, and $\psi(s_0) \ne \top$, every step satisfies the quadratic decrease inequality. -/
theorem prop_pg_descent {φ : E → ℝ} {ψ : E → EReal} {L ν : ℝ} {s : ℕ → E}
    (hφ : ContDiff ℝ 1 φ) (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hν : 0 < ν) (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq φ ψ ν s) (j : ℕ) :
    ψ (s j) ≠ ⊤ ∧ ψ (s (j + 1)) ≠ ⊤ ∧
      φ (s (j + 1)) + (ψ (s (j + 1))).toReal ≤
        φ (s j) + (ψ (s j)).toReal - (1 / 2) * (ν⁻¹ - L) * ‖s (j + 1) - s j‖ ^ 2 := by
  have hj_top : ψ (s j) ≠ ⊤ := proxGradSeq_psi_ne_top hψ0 hs j
  obtain ⟨_, hj1_top, hstep⟩ := proxMap_step_ineq hν hj_top (isProxGradSeq_apply hs j)
  have hdesc := descent_lemma hφ hL hlip (s j) (s (j + 1))
  refine ⟨hj_top, hj1_top, ?_⟩
  linarith

/-- Extended-real form of Proposition 2.6 (`prop:pg-descent`). -/
theorem prop_pg_descent_ereal {φ : E → ℝ} {ψ : E → EReal} {L ν : ℝ} {s : ℕ → E}
    (hφ : ContDiff ℝ 1 φ) (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hν : 0 < ν) (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq φ ψ ν s) (j : ℕ) :
    ((φ (s (j + 1)) : EReal) + ψ (s (j + 1))) ≤
      ((φ (s j) : EReal) + ψ (s j)) -
        (((1 / 2) * (ν⁻¹ - L) * ‖s (j + 1) - s j‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨hj_top, hj1_top, hreal⟩ := prop_pg_descent hφ hL hlip hν hψ0 hs j
  have hsj := isProxGradSeq_apply hs j
  have hj_bot : ψ (s j) ≠ ⊥ := ne_bot_of_mem_proxMap hsj (s j)
  have hj1_bot : ψ (s (j + 1)) ≠ ⊥ := ne_bot_of_mem_proxMap hsj (s (j + 1))
  rw [← EReal.coe_toReal hj1_top hj1_bot, ← EReal.coe_toReal hj_top hj_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hreal

/-- Prox-bounded existence and descent (`preliminaries.tex:137`): on a finite-dimensional space,
if $\psi$ is proper, lsc, and prox-bounded with $0 < \nu < \nu_\psi$, then from any $s_0$ with
$\psi(s_0) \ne \top$ there exists a proximal-gradient sequence satisfying the descent bound of
Proposition 2.6. -/
theorem prop_pg_descent_proxBounded [FiniteDimensional ℝ E]
    {φ : E → ℝ} {ψ : E → EReal} {L ν : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hψ : VariationalAnalysis.IsProperPotential ψ) (hψ_lsc : LowerSemicontinuous ψ)
    (hν : 0 < ν) (hν_lt : ENNReal.ofReal ν < proxThreshold ψ)
    {s₀ : E} (hψ0 : ψ s₀ ≠ ⊤) :
    ∃ s : ℕ → E, s 0 = s₀ ∧ IsProxGradSeq φ ψ ν s ∧
      ∀ j : ℕ, φ (s (j + 1)) + (ψ (s (j + 1))).toReal ≤
        φ (s j) + (ψ (s j)).toReal - (1 / 2) * (ν⁻¹ - L) * ‖s (j + 1) - s j‖ ^ 2 := by
  have hne : ∀ x : E, (proxMap ψ ν x).Nonempty := fun x ↦
    (prop_prox_nonempty_compact hψ hψ_lsc hν hν_lt x).1
  let next : E → E := fun x ↦ (hne (x - ν • gradient φ x)).choose
  let s : ℕ → E := Nat.rec s₀ (fun _ prev ↦ next prev)
  have hs0 : s 0 = s₀ := rfl
  have hs_pg : IsProxGradSeq φ ψ ν s := by
    rw [isProxGradSeq_def]
    intro j
    exact (hne (s j - ν • gradient φ (s j))).choose_spec
  refine ⟨s, hs0, hs_pg, fun j ↦ (prop_pg_descent hφ hL hlip hν (hs0 ▸ hψ0) hs_pg j).2.2⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Proximal mapping of the zero function:
$\mathrm{prox}_{\nu \cdot 0}(x) = \{x\}$ for $\nu > 0$. -/
theorem proxMap_zero {ν : ℝ} (hν : 0 < ν) (x : E) :
    proxMap (fun _ : E ↦ (0 : EReal)) ν x = {x} := by
  have hm : moreauEnv (fun _ : E ↦ (0 : EReal)) ν x = 0 := by
    rw [moreauEnv_def, VariationalAnalysis.highOrderMoreauEnv_eq_iInf]
    apply le_antisymm
    · refine (iInf_le _ x).trans ?_
      simp [VariationalAnalysis.highOrderProxObj_apply]
    · refine le_iInf fun y ↦ ?_
      rw [VariationalAnalysis.highOrderProxObj_apply, zero_add, ← EReal.coe_zero,
        EReal.coe_le_coe_iff, Real.rpow_two]
      positivity
  ext w
  rw [mem_proxMap_iff, hm, Set.mem_singleton_iff]
  have h2ν : 0 < 2 * ν := by positivity
  constructor
  · rintro ⟨_, _, h⟩
    rw [zero_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff, Real.rpow_two] at h
    have hsq : ‖x - w‖ ^ 2 = 0 := by
      have hmul := congrArg (· * (2 * ν)) h
      simpa [div_mul_cancel₀ _ h2ν.ne'] using hmul
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  · rintro rfl
    refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, ?_⟩
    simp

/-- Smooth case of Proposition 2.6 (`eq:decrease-smooth-palm`): when $\psi = 0$, the first
proximal-gradient step $s_1 = s_0 - \nu \nabla \varphi(s_0)$ yields
$\varphi(s_1) \le \varphi(s_0) - \frac{1}{2}\nu^2 (\nu^{-1} - L)\|\nabla \varphi(s_0)\|^2$. -/
theorem decrease_smooth_palm {φ : E → ℝ} {L ν : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hL : 0 ≤ L)
    (hlip : ∀ u v : E, ‖gradient φ u - gradient φ v‖ ≤ L * ‖u - v‖)
    (hν : 0 < ν) (s₀ : E) :
    let s₁ := s₀ - ν • gradient φ s₀
    s₁ ∈ proxMap (fun _ : E ↦ (0 : EReal)) ν (s₀ - ν • gradient φ s₀) ∧
      φ s₁ ≤ φ s₀ - (1 / 2) * ν ^ 2 * (ν⁻¹ - L) * ‖gradient φ s₀‖ ^ 2 := by
  dsimp only
  have hmem : s₀ - ν • gradient φ s₀ ∈
      proxMap (fun _ : E ↦ (0 : EReal)) ν (s₀ - ν • gradient φ s₀) := by
    rw [proxMap_zero hν, Set.mem_singleton_iff]
  refine ⟨hmem, ?_⟩
  have hdesc := descent_lemma hφ hL hlip s₀ (s₀ - ν • gradient φ s₀)
  have hsub : (s₀ - ν • gradient φ s₀) - s₀ = -(ν • gradient φ s₀) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hν] at hdesc
  have halg : (1 / 2) * ν ^ 2 * (ν⁻¹ - L) * ‖gradient φ s₀‖ ^ 2 =
      (1 / 2) * ν * ‖gradient φ s₀‖ ^ 2 - (L / 2) * (ν * ‖gradient φ s₀‖) ^ 2 := by
    field_simp [hν.ne']
  have hnonneg : 0 ≤ (1 / 2) * ν * ‖gradient φ s₀‖ ^ 2 := by positivity
  linarith

/-- Nonnegativity of the first-order optimality measure $\xi(\Delta; x, \nu) \ge 0$ when
$\Delta \ge 0$, $h(x) = \psi(0; x)$ is finite, and $P(\Delta; x, \nu)$ is inhabited. -/
theorem optimMeasure_nonneg_of_mem_pgArgmin {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {Δ : ℝ} {x : E} {ν : ℝ} {s₁ : E}
    (hΔ : 0 ≤ Δ) (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤)
    (hs₁ : s₁ ∈ pgArgmin nTR f ψ Δ x ν) :
    0 ≤ optimMeasure nTR f h ψ Δ x ν := by
  rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def] at hs₁
  obtain ⟨hval_bot, hval_top, _⟩ := hs₁
  have hle : pgVal nTR f ψ Δ x ν ≤ trObj nTR (pgQuadModel f ν) ψ Δ x 0 := by
    rw [pgVal_def, trVal_def]
    exact iInf_le _ 0
  have h0_obj : trObj nTR (pgQuadModel f ν) ψ Δ x 0 = (f x : EReal) + h x := by
    rw [trObj_def, pgQuadModel_def, hψ0, trIndicator_of_le (by simpa using hΔ)]
    simp
  rw [h0_obj] at hle
  have hh_bot : h x ≠ ⊥ := by
    intro hb
    rw [hb, EReal.add_bot] at hle
    exact hval_bot (le_antisymm hle bot_le)
  rw [← EReal.coe_toReal hval_top hval_bot, ← EReal.coe_toReal hh_top hh_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  rw [optimMeasure_def]
  linarith

/-- Strong first-step proximal-gradient decrease inequality for trust-region models under
Model Assumption 3.2 (`asm:parametric-all`): for any $s_1 \in P(\Delta; x, \nu)$,
$m(0; x) - m(s_1; x) \ge \xi(\Delta; x, \nu) + \frac{1}{2}(\nu^{-1} - L(x))\|s_1\|^2$. -/
theorem pg1_decrease_optimMeasure {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ}
    (hm : ModelAssumptionAll f h φ ψ L) {Δ : ℝ} {x : E} {ν : ℝ} {s₁ : E}
    (hν : 0 < ν) (hs₁ : s₁ ∈ pgArgmin nTR f ψ Δ x ν) :
    ψ s₁ x ≠ ⊥ ∧ ψ s₁ x ≠ ⊤ ∧ nTR s₁ ≤ Δ ∧
      φ 0 x + (ψ 0 x).toReal - (φ s₁ x + (ψ s₁ x).toReal) ≥
        optimMeasure nTR f h ψ Δ x ν + (1 / 2) * (ν⁻¹ - L x) * ‖s₁‖ ^ 2 := by
  rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def] at hs₁
  obtain ⟨hval_bot, hval_top, heq⟩ := hs₁
  have htr_le : nTR s₁ ≤ Δ := by
    by_contra hlt
    push Not at hlt
    rw [trObj_def, trIndicator_of_lt hlt] at heq
    have hψ_bot : ψ s₁ x ≠ ⊥ := (hm.ψ_proper x).ne_bot s₁
    have hsum_ne_bot : (pgQuadModel f ν s₁ x : EReal) + ψ s₁ x ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hψ_bot⟩
    rw [EReal.add_top_of_ne_bot hsum_ne_bot] at heq
    exact hval_top heq.symm
  have hψ_bot : ψ s₁ x ≠ ⊥ := (hm.ψ_proper x).ne_bot s₁
  have hψ_top : ψ s₁ x ≠ ⊤ := by
    intro ht
    rw [trObj_def, trIndicator_of_le htr_le, add_zero, ht,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at heq
    exact hval_top heq.symm
  refine ⟨hψ_bot, hψ_top, htr_le, ?_⟩
  have hval_real : (pgVal nTR f ψ Δ x ν).toReal =
      f x + ⟪gradient f x, s₁⟫ + (2 * ν)⁻¹ * ‖s₁‖ ^ 2 + (ψ s₁ x).toReal := by
    rw [trObj_def, trIndicator_of_le htr_le, add_zero, ← EReal.coe_toReal hψ_top hψ_bot,
      ← EReal.coe_add] at heq
    rw [← heq, EReal.toReal_coe, pgQuadModel_def]
  have hgrad0 : gradient (fun s ↦ φ s x) 0 = gradient f x :=
    gradient_eq_of_fderiv_eq (hm.grad_φ_zero x)
  have hdesc := descent_lemma (hm.φ_contDiff x) (hm.L_nonneg x) (hm.grad_φ_lip x) 0 s₁
  rw [sub_zero, hm.φ_zero x, hgrad0] at hdesc
  have halg : (2 * ν)⁻¹ = (1 / 2) * ν⁻¹ := by
    field_simp [hν.ne']
  rw [optimMeasure_def, hval_real, hm.φ_zero x, hm.ψ_zero x, halg]
  linarith

/-- One-step proximal-gradient decrease inequality (`eq:pg1-decrease-palm`, `trustregion.tex:146`):
for $s_1 \in P(\Delta; x, \nu)$ with $\Delta \ge 0$ and $h(x) \ne \top$,
$\varphi(s_1; x) + \psi(s_1; x) \le f(x) + h(x) - \frac{1}{2}(\nu^{-1} - L(x))\|s_1\|^2$. -/
theorem pg1_decrease_palm {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {φ : E → E → ℝ} {ψ : E → E → EReal} {L : E → ℝ}
    (hm : ModelAssumptionAll f h φ ψ L) {Δ : ℝ} {x : E} {ν : ℝ} {s₁ : E}
    (hΔ : 0 ≤ Δ) (hν : 0 < ν) (hh_top : h x ≠ ⊤) (hs₁ : s₁ ∈ pgArgmin nTR f ψ Δ x ν) :
    φ s₁ x + (ψ s₁ x).toReal ≤
      f x + (h x).toReal - (1 / 2) * (ν⁻¹ - L x) * ‖s₁‖ ^ 2 := by
  have hstrong := (pg1_decrease_optimMeasure hm hν hs₁).2.2.2
  have hxi := optimMeasure_nonneg_of_mem_pgArgmin hΔ (hm.ψ_zero x) hh_top hs₁
  rw [hm.φ_zero x, hm.ψ_zero x] at hstrong
  linarith

end ProxGradDescent

end

end Papers.arxiv_2103_15993

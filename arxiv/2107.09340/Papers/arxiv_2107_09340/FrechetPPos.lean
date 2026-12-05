module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2107_09340.FrechetPPosUpper

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Subdifferential Characterizations and Optimality Conditions for $q_{s,p}$ ($p \in (0, 1)$)

Full characterizations of nonemptiness and exact formulas for $\widehat{\partial} q_{s,p}(\bar u)$
in both regimes $s = 1$ and $s \in (1, \infty)$, together with necessary first-order optimality
conditions for minimizing $f + q_{s,p}$, completing §4.1 of Patrick Mehlitz and Gerd Wachsmuth,
*Subdifferentiation of nonconvex sparsity-promoting functionals on Lebesgue spaces*
(`SubdifferentialsSparsity.tex`, `arXiv:2107.09340v1`, lines
1490–1960).

## Main declarations

- `lpFrechetSubdiff_sparsityFunctional_one_eq_empty_of_ne_zero`,
  `nonempty_lpFrechetSubdiff_sparsityFunctional_iff`.
- `lpFrechetSubdiff_sparsityFunctional_one`.
- `lpFrechetSubdiff_sparsityFunctional`,
  `lpFrechetSubdiff_sparsityFunctional_eq_empty_of_not_memLp`.
- `eq_zero_and_fderiv_eq_zero_of_isLocalMin_add_sparsityFunctional_one`,
  `ae_eq_neg_mul_rpow_of_isLocalMin_add_sparsityFunctional`,
  `counterexample_rem_frechet_qsp_minimization_sign`.

## Source correspondence

- Lemma 4.2:
  `lpFrechetSubdiff_sparsityFunctional_one_eq_empty_of_ne_zero`,
  `nonempty_lpFrechetSubdiff_sparsityFunctional_iff`.
- Theorem 4.3: `lpFrechetSubdiff_sparsityFunctional_one`.
- Theorem 4.4: `lpFrechetSubdiff_sparsityFunctional`,
  `lpFrechetSubdiff_sparsityFunctional_eq_empty_of_not_memLp`.
- Remark 4.5:
  `eq_zero_and_fderiv_eq_zero_of_isLocalMin_add_sparsityFunctional_one`,
  `ae_eq_neg_mul_rpow_of_isLocalMin_add_sparsityFunctional`,
  `counterexample_rem_frechet_qsp_minimization_sign`.

## Formalization Notes

- In `SubdifferentialsSparsity.tex` (`arXiv:2107.09340v1`), Remark 4.5(b) (line 1952),
  immediately after recording the necessary optimality condition
  $-f'(\bar u) \in \widehat{\partial} q_{s,p}(\bar u)$, the prose omits the minus sign when
  substituting Theorem 4.4 and states that $f'(\bar u)$ equals $p |\bar u|^{p-2} \bar u$ almost
  everywhere on $\{\bar u \neq 0\}$. Because $-f'(\bar u)$ belongs to
  $\widehat{\partial} q_{s,p}(\bar u)$, the resulting pointwise identity is
  $f'(\bar u) = -p |\bar u|^{p-2} \bar u$ a.e. on $\{\bar u \neq 0\}$, established in
  `ae_eq_neg_mul_rpow_of_isLocalMin_add_sparsityFunctional` and contrasted with a concrete
  counterexample to the unsigned formula on $L^2((0, 1))$ in
  `counterexample_rem_frechet_qsp_minimization_sign`.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section Nonemptiness

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_atomless_null_seq {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    {E : Set Ω} (hE_m : MeasurableSet E) (hE_pos : 0 < μ E) :
    ∃ B : ℕ → Set Ω, (∀ k, MeasurableSet (B k)) ∧ (∀ k, B k ⊆ E) ∧
      (∀ k, 0 < μ.real (B k)) ∧ Tendsto (fun k ↦ μ.real (B k)) atTop (𝓝 0) := by
  have hm_le : ∀ k : ℕ, μ E / ((k : ℝ≥0∞) + 1) ≤ μ E := fun k ↦
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le (by simp))
  choose B hB_m hB_sub hB_meas using fun k ↦ IsAtomless.exists_subset_measure_eq hE_m (hm_le k)
  refine ⟨B, hB_m, hB_sub, fun k ↦ ?_, ?_⟩
  · have hk_ne : ((k : ℝ≥0∞) + 1) ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, by simp⟩
    rw [measureReal_def, hB_meas k]
    exact ENNReal.toReal_pos (ENNReal.div_pos hE_pos.ne' hk_ne).ne'
      ((hm_le k).trans_lt (measure_lt_top μ E)).ne
  · have h1 : Tendsto (fun k : ℕ ↦ μ.real E * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (μ.real E)
    refine h1.congr fun k ↦ ?_
    rw [measureReal_def, measureReal_def, hB_meas k, ENNReal.toReal_div,
      ENNReal.toReal_add (ENNReal.natCast_ne_top k) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_one, div_eq_mul_inv]

/-- On a finite atomless measure space, if $\bar u \in L^1(\mu)$ is nonzero and $0 < p < 1$, then
$\widehat{\partial} q_{1,p}(\bar u) = \varnothing$. -/
theorem lpFrechetSubdiff_sparsityFunctional_one_eq_empty_of_ne_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {uBar : Lp ℝ 1 μ} (hu : uBar ≠ 0) :
    lpFrechetSubdiff μ ∞ (sparsityFunctional μ p) uBar = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro η hη
  have hae_eq := ae_eq_mul_rpow_of_mem_lpFrechetSubdiff (s := 1) (r := ∞) (by norm_num) hp0 hp1 hη
  let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u0 := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hu_abs_m : Measurable (fun x ↦ |u0 x|) := continuous_abs.measurable.comp hu_m
  have hS_pos : 0 < μ {x | u0 x ≠ 0} := by
    by_contra h0
    have h0' : μ {x | u0 x ≠ 0} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    have hzero : (uBar : Ω → ℝ) =ᵐ[μ] (0 : Lp ℝ 1 μ) := by
      filter_upwards [hu0, measure_eq_zero_iff_ae_notMem.1 h0', Lp.coeFn_zero ℝ 1 μ]
        with x hux hx0 hz0
      rw [hux, hz0]; exact not_ne_iff.1 hx0
    exact hu (Lp.ext_iff.2 hzero)
  let E : ℕ → Set Ω := fun n ↦ {x | ((n : ℝ) + 1)⁻¹ ≤ |u0 x| ∧ |u0 x| ≤ (n : ℝ) + 1}
  have hE_m : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_le measurable_const hu_abs_m).inter (measurableSet_le hu_abs_m measurable_const)
  have hE_cov : {x | u0 x ≠ 0} ⊆ ⋃ n, E n := fun x hx ↦ by
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt |u0 x|
    refine mem_iUnion.2 ⟨max n₁ n₂, ?_, ?_⟩
    · have hle1 : (((max n₁ n₂ : ℕ) : ℝ) + 1)⁻¹ ≤ ((n₁ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)
      exact hle1.trans (by simpa [one_div] using hn₁.le)
    · have hle2 : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right n₁ n₂
      linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n, 0 < μ (E n) := by
    by_contra hno; push Not at hno
    exact hS_pos.ne' (nonpos_iff_eq_zero.1 ((measure_mono hE_cov).trans_eq
      (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (hno n))))
  let ρ : ℝ := ((n₀ : ℝ) + 1)⁻¹
  let L : ℝ := (n₀ : ℝ) + 1
  have hρ_pos : 0 < ρ := inv_pos.2 (by positivity)
  have hL_pos : 0 < L := by positivity
  obtain ⟨B, hB_m, hB_sub, hm_pos, hm_lim⟩ := exists_atomless_null_seq (hE_m n₀) hn₀
  let c : ℕ → ℝ := fun k ↦ (μ.real (B k)) ^ (-(1 / 2 : ℝ))
  have hc_pos : ∀ k, 0 < c k := fun k ↦ Real.rpow_pos_of_pos (hm_pos k) _
  have hmem_h : ∀ k, MemLp ((B k).indicator (fun x ↦ c k * uBar x)) 1 μ := fun k ↦
    ((Lp.memLp uBar).const_mul (c k)).indicator (hB_m k).nullMeasurableSet
  let h : ℕ → Lp ℝ 1 μ := fun k ↦ (hmem_h k).toLp _
  have hh_coe : ∀ k, (h k : Ω → ℝ) =ᵐ[μ] (B k).indicator (fun x ↦ c k * uBar x) := fun k ↦
    MemLp.coeFn_toLp (hmem_h k)
  have hh_norm : ∀ k, ‖h k‖ = c k * ∫ x in B k, |uBar x| ∂μ := fun k ↦ by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable (h k)),
      ← integral_const_mul, ← integral_indicator (hB_m k)]
    refine integral_congr_ae ((hh_coe k).mono fun x hx ↦ ?_)
    change |h k x| = (B k).indicator (fun y ↦ c k * |uBar y|) x
    rw [hx]
    by_cases hxB : x ∈ B k <;> simp [hxB, abs_of_pos (hc_pos k)]
  have hden_bounds : ∀ k, ρ * μ.real (B k) ≤ ∫ x in B k, |uBar x| ∂μ ∧
      ∫ x in B k, |uBar x| ∂μ ≤ L * μ.real (B k) := fun k ↦ by
    constructor
    · rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top μ (B k)))
        ((memLp_one_iff_integrable.1 (Lp.memLp uBar)).norm.integrableOn) ?_
      filter_upwards [ae_restrict_of_ae hu0, ae_restrict_mem (hB_m k)] with x hux hxB
      rw [hux]; exact (hB_sub k hxB).1
    · rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_ae_restrict
        ((memLp_one_iff_integrable.1 (Lp.memLp uBar)).norm.integrableOn)
        (integrableOn_const (measure_ne_top μ (B k))) ?_
      filter_upwards [ae_restrict_of_ae hu0, ae_restrict_mem (hB_m k)] with x hux hxB
      rw [hux]; exact (hB_sub k hxB).2
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ L * t ^ (1 / 2 : ℝ)) 0 :=
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).continuousAt
    have h0 := hcont.tendsto.comp hm_lim
    rw [Function.comp_def, Real.zero_rpow (by norm_num), mul_zero] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
    rw [hh_norm k]
    calc c k * ∫ x in B k, |uBar x| ∂μ
        ≤ c k * (L * μ.real (B k)) := mul_le_mul_of_nonneg_left (hden_bounds k).2 (hc_pos k).le
      _ = L * ((μ.real (B k)) ^ (-(1 / 2 : ℝ)) * (μ.real (B k)) ^ (1 : ℝ)) := by
          dsimp [c]; rw [Real.rpow_one]; ring
      _ = L * (μ.real (B k)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add (hm_pos k)]; norm_num
  have hRatio_ge : ∀ k, ρ ^ p / L ≤ (∫ x in B k, |uBar x| ^ p ∂μ) /
      (∫ x in B k, |uBar x| ∂μ) := fun k ↦ by
    have hnum_ge : ρ ^ p * μ.real (B k) ≤ ∫ x in B k, |uBar x| ^ p ∂μ := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top μ (B k)))
        (integrableOn_abs_rpow_lp (by norm_num) hp0 (by simpa using hp1.le) (B k) uBar) ?_
      filter_upwards [ae_restrict_of_ae hu0, ae_restrict_mem (hB_m k)] with x hux hxB
      rw [hux]; exact Real.rpow_le_rpow hρ_pos.le (hB_sub k hxB).1 hp0.le
    have hden_pos : 0 < ∫ x in B k, |uBar x| ∂μ :=
      (mul_pos hρ_pos (hm_pos k)).trans_le (hden_bounds k).1
    rw [div_le_div_iff₀ hL_pos hden_pos]
    have h1 : ρ ^ p * (∫ x in B k, |uBar x| ∂μ) ≤ ρ ^ p * (L * μ.real (B k)) :=
      mul_le_mul_of_nonneg_left (hden_bounds k).2 (Real.rpow_nonneg hρ_pos.le _)
    have h2 : L * (ρ ^ p * μ.real (B k)) ≤ L * (∫ x in B k, |uBar x| ^ p ∂μ) :=
      mul_le_mul_of_nonneg_left hnum_ge hL_pos.le
    linarith
  have hFactor_lim : Tendsto (fun k ↦ ((1 + c k) ^ p - 1 - p * c k) / c k) atTop (𝓝 (-p)) := by
    have hc_top : Tendsto c atTop atTop := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousAt
      have h0 := hcont.tendsto.comp hm_lim
      rw [Function.comp_def, Real.zero_rpow (by norm_num)] at h0
      have hhalf : Tendsto (fun k ↦ (μ.real (B k)) ^ (1 / 2 : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
          (Eventually.of_forall fun k ↦ Real.rpow_pos_of_pos (hm_pos k) _)
      refine (tendsto_inv_nhdsGT_zero.comp hhalf).congr fun k ↦ ?_
      dsimp [c]; rw [Real.rpow_neg (hm_pos k).le]
    have hterm1 : Tendsto (fun k ↦ (1 + c k) ^ p / c k) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k ↦ (c k) ^ (p - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (sub_pos.2 hp1)).comp hc_top).congr fun k ↦ by
          simp only [Function.comp_def, show -(1 - p) = p - 1 by ring]
      refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
          (Real.rpow_nonneg (by linarith [hc_pos k]) _) (hc_pos k).le) ?_
          (by simpa using hpow.const_mul ((2 : ℝ) ^ p))
      filter_upwards [hc_top.eventually_ge_atTop 1] with k hk
      have hr : (1 + c k) ^ p ≤ (2 * c k) ^ p :=
        Real.rpow_le_rpow (by linarith [hc_pos k]) (by linarith) hp0.le
      rw [Real.mul_rpow (by norm_num) (hc_pos k).le] at hr
      rw [div_le_iff₀ (hc_pos k), mul_assoc, ← Real.rpow_add_one (hc_pos k).ne', sub_add_cancel]
      exact hr
    have hterm2 : Tendsto (fun k ↦ (1 : ℝ) / c k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc_top
    have hcomb := (hterm1.sub hterm2).sub (tendsto_const_nhds (x := p))
    rw [sub_zero, zero_sub] at hcomb
    exact hcomb.congr fun k ↦ by have hcn : c k ≠ 0 := (hc_pos k).ne'; field_simp [hcn]
  have hquot_eq : ∀ k, (sparsityFunctional μ p (uBar + h k) - sparsityFunctional μ p uBar -
      ∫ x, η x * h k x ∂μ) / ‖h k‖ =
      (((1 + c k) ^ p - 1 - p * c k) / c k) *
        ((∫ x in B k, |uBar x| ^ p ∂μ) / (∫ x in B k, |uBar x| ∂μ)) := fun k ↦ by
    have hps : p ≤ (1 : ℝ≥0∞).toReal := by simpa using hp1.le
    have h1 := integrable_abs_rpow_lp (by norm_num) hp0 hps (uBar + h k)
    have h2 := integrable_abs_rpow_lp (by norm_num) hp0 hps uBar
    have h3 : Integrable (fun x ↦ η x * h k x) μ := (Lp.memLp η).integrable_mul (Lp.memLp (h k))
    have h12 : Integrable (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) μ :=
      (h1.sub h2).congr ((Lp.coeFn_add uBar (h k)).mono fun x hx ↦ by
        change |((uBar + h k) : Lp ℝ 1 μ) x| ^ p - |uBar x| ^ p = _; rw [hx, Pi.add_apply])
    have hnum : sparsityFunctional μ p (uBar + h k) - sparsityFunctional μ p uBar -
        ∫ x, η x * h k x ∂μ =
        ((1 + c k) ^ p - 1 - p * c k) * ∫ x in B k, |uBar x| ^ p ∂μ := by
      rw [sparsityFunctional_of_ne_zero μ hp0.ne', sparsityFunctional_of_ne_zero μ hp0.ne',
        ← integral_sub h1 h2]
      have hc12 : ∫ x, (|((uBar + h k) : Lp ℝ 1 μ) x| ^ p - |uBar x| ^ p) ∂μ =
          ∫ x, (|uBar x + h k x| ^ p - |uBar x| ^ p) ∂μ :=
        integral_congr_ae ((Lp.coeFn_add uBar (h k)).mono fun x hx ↦ by
          change |((uBar + h k) : Lp ℝ 1 μ) x| ^ p - |uBar x| ^ p = _; rw [hx, Pi.add_apply])
      rw [hc12, ← integral_sub h12 h3, ← integral_const_mul, ← integral_indicator (hB_m k)]
      refine integral_congr_ae ?_
      filter_upwards [hh_coe k, hu0, hae_eq] with x hhx hux hηx
      rw [hhx]
      by_cases hxB : x ∈ B k
      · simp only [Set.indicator_of_mem hxB]
        have hne : uBar x ≠ 0 := abs_pos.1 (hρ_pos.trans_le (hux ▸ (hB_sub k hxB).1))
        have habs : 0 < |uBar x| := abs_pos.2 hne
        have hterm1 : |uBar x + c k * uBar x| ^ p = (1 + c k) ^ p * |uBar x| ^ p := by
          rw [show uBar x + c k * uBar x = (1 + c k) * uBar x by ring, abs_mul,
            abs_of_pos (by linarith [hc_pos k]),
            Real.mul_rpow (by linarith [hc_pos k]) (abs_nonneg _)]
        have hterm3 : η x * (c k * uBar x) = p * c k * |uBar x| ^ p := by
          rw [hηx hne]
          have hu2 : uBar x * uBar x = |uBar x| ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
          calc p * |uBar x| ^ (p - 2) * uBar x * (c k * uBar x)
              = p * c k * (|uBar x| ^ (p - 2) * (uBar x * uBar x)) := by ring
            _ = p * c k * (|uBar x| ^ (p - 2) * |uBar x| ^ (2 : ℝ)) := by rw [hu2]
            _ = p * c k * |uBar x| ^ p := by
                rw [← Real.rpow_add habs, show p - 2 + 2 = p by ring]
        rw [hterm1, hterm3]; ring
      · simp [hxB]
    rw [hnum, hh_norm k]
    ring
  let ε : ℝ := p * (ρ ^ p / L) / 4
  have hε_pos : 0 < ε := by positivity
  have hadd_lim : Tendsto (fun k ↦ uBar + h k) atTop (𝓝 uBar) := by
    simpa using tendsto_const_nhds.add hh_lim
  have hev1 := hadd_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη ε hε_pos)
  have hev2 := hFactor_lim.eventually (gt_mem_nhds (by linarith : -p < -p / 2))
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  rw [add_sub_cancel_left] at hk1
  have hden_pos : 0 < ‖h k‖ := by
    rw [hh_norm k]
    exact mul_pos (hc_pos k) ((mul_pos hρ_pos (hm_pos k)).trans_le (hden_bounds k).1)
  have hge : -ε ≤ (sparsityFunctional μ p (uBar + h k) - sparsityFunctional μ p uBar -
      ∫ x, η x * h k x ∂μ) / ‖h k‖ := (le_div_iff₀ hden_pos).2 (by linarith)
  rw [hquot_eq k] at hge
  have h1 : (((1 + c k) ^ p - 1 - p * c k) / c k) ≤ -(p / 2) := by linarith
  have h2 : ρ ^ p / L ≤ (∫ x in B k, |uBar x| ^ p ∂μ) / (∫ x in B k, |uBar x| ∂μ) := hRatio_ge k
  have h3 : (((1 + c k) ^ p - 1 - p * c k) / c k) *
      ((∫ x in B k, |uBar x| ^ p ∂μ) / (∫ x in B k, |uBar x| ∂μ)) ≤ -(p / 2) * (ρ ^ p / L) := by
    have hneg_ge : 0 ≤ (∫ x in B k, |uBar x| ^ p ∂μ) / (∫ x in B k, |uBar x| ∂μ) :=
      div_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (integral_nonneg fun _ ↦ abs_nonneg _)
    nlinarith [show 0 < ρ ^ p / L by positivity]
  dsimp [ε] at hge
  linarith [show (0 : ℝ) < p * (ρ ^ p / L) by positivity]

/-- Characterization of nonemptiness of $\widehat{\partial} q_{s,p}(\bar u)$ on a finite atomless
measure space ($1 \le s < \infty$, $r$ Hölder conjugate to $s$, $0 < p < 1$). -/
theorem nonempty_lpFrechetSubdiff_sparsityFunctional_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    [IsAtomless μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    (lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar).Nonempty ↔
      uBar = 0 ∨
        (1 < s ∧ MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ) := by
  constructor
  · rintro ⟨η, hη⟩
    by_cases hu0 : uBar = 0
    · exact Or.inl hu0
    · refine Or.inr ⟨?_, memLp_rpow_sub_one_of_ae_eq hp0
        (ae_eq_mul_rpow_of_mem_lpFrechetSubdiff hs_top hp0 hp1 hη)⟩
      rcases eq_or_lt_of_le (Fact.out : 1 ≤ s) with hs1 | hs_gt
      · exfalso
        obtain rfl : s = 1 := hs1.symm
        obtain rfl : r = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one r 1).2 rfl
        have hemp := lpFrechetSubdiff_sparsityFunctional_one_eq_empty_of_ne_zero hp0 hp1 hu0
        rw [hemp] at hη
        exact hη
      · exact hs_gt
  · rintro (rfl | ⟨hs_gt, hmem⟩)
    · exact ⟨0, zero_mem_lpFrechetSubdiff_sparsityFunctional_zero hp0⟩
    · exact ⟨(memLp_derivFun hmem).toLp _,
        derivFun_mem_lpFrechetSubdiff_sparsityFunctional hs_gt hs_top hp0 hp1 hmem⟩

end Nonemptiness

section CharacterizationsAndOptimality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Full characterization of $\widehat{\partial} q_{1,p}(\bar u)$ on a finite atomless measure
space ($0 < p < 1$): it equals $\{0\}$ if $\bar u = 0$ and $\varnothing$ otherwise. -/
theorem lpFrechetSubdiff_sparsityFunctional_one {μ : Measure Ω} [IsFiniteMeasure μ]
    [IsAtomless μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ 1 μ) :
    lpFrechetSubdiff μ ∞ (sparsityFunctional μ p) uBar =
      @ite _ (uBar = 0) (Classical.propDecidable _) {0} ∅ := by
  classical
  split_ifs with hu0
  · subst hu0
    ext η
    simp only [mem_singleton_iff]
    refine ⟨fun hη ↦ ?_, fun h0 ↦ h0 ▸ zero_mem_lpFrechetSubdiff_sparsityFunctional_zero hp0⟩
    by_contra hne
    let g := (Lp.aestronglyMeasurable η).mk η
    have hg_ae : η =ᵐ[μ] g := (Lp.aestronglyMeasurable η).ae_eq_mk
    have hg_m : Measurable g := (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
    have hg_abs_m : Measurable (fun x ↦ |g x|) := continuous_abs.measurable.comp hg_m
    have hS_pos : 0 < μ {x | g x ≠ 0} := by
      by_contra h0
      have h0' : μ {x | g x ≠ 0} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      have hzero : (η : Ω → ℝ) =ᵐ[μ] (0 : Lp ℝ ∞ μ) := by
        filter_upwards [hg_ae, measure_eq_zero_iff_ae_notMem.1 h0', Lp.coeFn_zero ℝ ∞ μ]
          with x hgx hx0 hz0
        rw [hgx, hz0]; exact not_ne_iff.1 hx0
      exact hne (Lp.ext_iff.2 hzero)
    let E : ℕ → Set Ω := fun n ↦ {x | ((n : ℝ) + 1)⁻¹ ≤ |g x|}
    have hE_m : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_le measurable_const hg_abs_m
    have hE_cov : {x | g x ≠ 0} ⊆ ⋃ n, E n := fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      exact mem_iUnion.2 ⟨n, by simpa [one_div, E] using hn.le⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n, 0 < μ (E n) := by
      by_contra hno; push Not at hno
      exact hS_pos.ne' (nonpos_iff_eq_zero.1 ((measure_mono hE_cov).trans_eq
        (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (hno n))))
    let ρ : ℝ := ((n₀ : ℝ) + 1)⁻¹
    have hρ_pos : 0 < ρ := inv_pos.2 (by positivity)
    let α : ℝ := (ρ / 2) ^ (1 / (p - 1))
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (half_pos hρ_pos) _
    have hα_pow : α ^ (p - 1) = ρ / 2 := by
      dsimp [α]
      rw [← Real.rpow_mul (half_pos hρ_pos).le, one_div_mul_cancel (sub_ne_zero.2 hp1.ne),
        Real.rpow_one]
    obtain ⟨B, hB_m, hB_sub, hm_pos, hm_lim⟩ := exists_atomless_null_seq (hE_m n₀) hn₀
    let sgn : Ω → ℝ := fun x ↦ if 0 ≤ g x then 1 else -1
    have hsgn_m : Measurable sgn :=
      Measurable.ite (measurableSet_le measurable_const hg_m) measurable_const measurable_const
    have hmem_h : ∀ k, MemLp ((B k).indicator (fun x ↦ α * sgn x)) 1 μ := fun k ↦ by
      refine (memLp_const α).mono'
        ((measurable_const.mul hsgn_m).indicator (hB_m k)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hxB : x ∈ B k
      · simp only [Set.indicator_of_mem hxB, Real.norm_eq_abs, abs_mul, abs_of_pos hα_pos]
        have hs1 : |sgn x| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        rw [hs1, mul_one]
      · simp only [Set.indicator_of_notMem hxB, norm_zero]; positivity
    let h : ℕ → Lp ℝ 1 μ := fun k ↦ (hmem_h k).toLp _
    have hh_coe : ∀ k, (h k : Ω → ℝ) =ᵐ[μ] (B k).indicator (fun x ↦ α * sgn x) := fun k ↦
      MemLp.coeFn_toLp (hmem_h k)
    have hh_norm : ∀ k, ‖h k‖ = α * μ.real (B k) := fun k ↦ by
      rw [Lp.norm_def, toReal_eLpNorm, lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable (h k))]
      have hcongr : ∫ x, ‖h k x‖ ∂μ = ∫ x in B k, α ∂μ := by
        rw [← integral_indicator (hB_m k)]
        refine integral_congr_ae ((hh_coe k).mono fun x hx ↦ ?_)
        change |h k x| = (B k).indicator (fun _ ↦ α) x
        rw [hx]
        by_cases hxB : x ∈ B k
        · simp only [Set.indicator_of_mem hxB, abs_mul, abs_of_pos hα_pos]
          have hs1 : |sgn x| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          rw [hs1, mul_one]
        · simp [hxB]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    have hh_lim : Tendsto h atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hh_norm]; simpa using hm_lim.const_mul α
    have hq_val : ∀ k, sparsityFunctional μ p (h k) = α ^ p * μ.real (B k) := fun k ↦ by
      rw [sparsityFunctional_of_ne_zero μ hp0.ne']
      have hcongr : ∫ x, |h k x| ^ p ∂μ = ∫ x in B k, α ^ p ∂μ := by
        rw [← integral_indicator (hB_m k)]
        refine integral_congr_ae ((hh_coe k).mono fun x hx ↦ ?_)
        change |h k x| ^ p = (B k).indicator (fun _ ↦ α ^ p) x
        rw [hx]
        by_cases hxB : x ∈ B k
        · simp only [Set.indicator_of_mem hxB, abs_mul, abs_of_pos hα_pos]
          have hs1 : |sgn x| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
          rw [hs1, mul_one]
        · simp [hxB, Real.zero_rpow hp0.ne']
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    have hint_ge : ∀ k, α * ρ * μ.real (B k) ≤ ∫ x, η x * h k x ∂μ := fun k ↦ by
      have hcongr : ∫ x, η x * h k x ∂μ = ∫ x in B k, α * |g x| ∂μ := by
        rw [← integral_indicator (hB_m k)]
        refine integral_congr_ae ?_
        filter_upwards [hg_ae, hh_coe k] with x hgx hhx
        rw [hgx, hhx]
        by_cases hxB : x ∈ B k
        · simp only [Set.indicator_of_mem hxB]; dsimp [sgn]
          split_ifs with h0
          · rw [abs_of_nonneg h0]; ring
          · rw [abs_of_neg (lt_of_not_ge h0)]; ring
        · simp [hxB]
      rw [hcongr, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top μ (B k)))
        (((memLp_one_iff_integrable.1 ((Lp.memLp η).mono_exponent (by simp))).congr
          hg_ae).norm.const_mul α).integrableOn ?_
      filter_upwards [ae_restrict_mem (hB_m k)] with x hxB
      exact mul_le_mul_of_nonneg_left (hB_sub k hxB) hα_pos.le
    obtain ⟨k, hk⟩ := (hh_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη (ρ / 4)
      (by positivity))).exists
    rw [sparsityFunctional_apply_zero μ hp0.le, zero_add, sub_zero, hq_val k, hh_norm k] at hk
    have hαp : α ^ p = α * (ρ / 2) := by
      rw [← hα_pow, mul_comm, ← Real.rpow_add_one hα_pos.ne', sub_add_cancel]
    have hmul_pos : 0 < α * μ.real (B k) := mul_pos hα_pos (hm_pos k)
    have hge_int := hint_ge k
    have h1 : α * ρ * μ.real (B k) - ρ / 4 * (α * μ.real (B k)) ≤ α * (ρ / 2) * μ.real (B k) := by
      linarith [show α ^ p * μ.real (B k) = α * (ρ / 2) * μ.real (B k) by rw [hαp]]
    have h2 : (ρ / 4) * (α * μ.real (B k)) ≤ 0 := by linarith
    have h3 : 0 < (ρ / 4) * (α * μ.real (B k)) := mul_pos (by positivity) hmul_pos
    linarith
  · exact lpFrechetSubdiff_sparsityFunctional_one_eq_empty_of_ne_zero hp0 hp1 hu0

private lemma setIntegral_indicator_prod_le {μ : Measure Ω} {s r : ℝ≥0∞} {T : Set Ω}
    (hT_m : MeasurableSet T) (Z : Set Ω) (η : Lp ℝ r μ) (h : Lp ℝ s μ) [r.HolderConjugate s] :
    ∫ x in Z, T.indicator (fun y ↦ |η y * h y|) x ∂μ ≤
      ‖h‖ * (eLpNorm η r (μ.restrict T)).toReal := by
  have hsub : ∫ x in Z, T.indicator (fun y ↦ |η y * h y|) x ∂μ ≤ ∫ x in T, |h x * η x| ∂μ := by
    have hcongr : ∫ x in T, |h x * η x| ∂μ = ∫ x in T, |η x * h x| ∂μ :=
      setIntegral_congr_ae hT_m (Eventually.of_forall fun x _ ↦ by rw [mul_comm])
    rw [hcongr, ← integral_indicator hT_m]
    exact setIntegral_le_integral (((Lp.memLp η).integrable_mul (Lp.memLp h)).norm.indicator hT_m)
      (Eventually.of_forall fun x ↦ by
        change (0 : ℝ) ≤ T.indicator (fun y ↦ |η y * h y|) x
        by_cases hx : x ∈ T
        · rw [Set.indicator_of_mem hx]; exact abs_nonneg _
        · rw [Set.indicator_of_notMem hx])
  have hhold := holder_integral_mul_le_eLpNorm (μ := μ.restrict T) (r := r) (s := s)
    ((Lp.memLp h).restrict T) ((Lp.memLp η).restrict T)
  have hnorm_le : (eLpNorm h s (μ.restrict T)).toReal ≤ ‖h‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact hsub.trans (hhold.trans (mul_le_mul_of_nonneg_right hnorm_le ENNReal.toReal_nonneg))

private lemma liminf_zero_part_nonneg {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [r.HolderConjugate s]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    {h : ℕ → Lp ℝ s μ} (hh_ne : ∀ k, h k ≠ 0) (hh_lim : Tendsto h atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      -ε ≤ (∫ x in {x | uBar x = 0}, (|h k x| ^ p - η x * h k x) ∂μ) / ‖h k‖ := by
  have hr0 : r ≠ 0 := (ENNReal.HolderConjugate.pos r s).ne'
  have hr_top : r ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs).ne
  have hps : p ≤ s.toReal :=
    hp1.le.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  intro ε hε
  let g := (Lp.aestronglyMeasurable η).mk η
  have hg_ae : η =ᵐ[μ] g := (Lp.aestronglyMeasurable η).ae_eq_mk
  have hg_m : Measurable g := (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
  let T : ℕ → Set Ω := fun n ↦ {x | (n : ℝ) + 1 < |g x|}
  have hT_m : ∀ n, MeasurableSet (T n) :=
    fun n ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp hg_m)
  have hT_anti : Antitone T := fun a b hab x (hx : (b : ℝ) + 1 < |g x|) ↦
    lt_of_le_of_lt (by exact_mod_cast Nat.add_le_add_right hab 1) hx
  have hT_inter : (⋂ n, T n) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt |g x|
    have hmem : (n : ℝ) + 1 < |g x| := mem_iInter.1 hx n
    linarith
  have hT_lim : Tendsto (fun n ↦ μ (T n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hT_m n).nullMeasurableSet)
      hT_anti ⟨0, measure_ne_top μ _⟩
    change Tendsto (fun n ↦ μ (T n)) atTop (𝓝 (μ (⋂ n, T n))) at h
    simpa [hT_inter] using h
  obtain ⟨n₀, hn₀⟩ := ((eLpNorm_restrict_toReal_tendsto_zero hr0 hr_top (Lp.memLp η)
    hT_lim).eventually (gt_mem_nhds (half_pos hε))).exists
  let t : ℝ := (n₀ : ℝ) + 1
  have ht_pos : 0 < t := by positivity
  let c : ℝ := t ^ (1 / (p - 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht_pos _
  have hc_pow : c ^ (p - 1) = t := by
    dsimp [c]
    rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel (sub_ne_zero.2 hp1.ne), Real.rpow_one]
  let E : ℕ → Set Ω := fun k ↦ {x | c ≤ |h k x|}
  have hE_norm_lim := eLpNorm_restrict_toReal_tendsto_zero hr0 hr_top (Lp.memLp η)
    (measure_tendsto_zero_of_lp_tendsto_zero hs_top hh_lim hc_pos)
  filter_upwards [hE_norm_lim.eventually (gt_mem_nhds (half_pos hε))] with k hk
  have hden_pos : 0 < ‖h k‖ := norm_pos_iff.2 (hh_ne k)
  rw [le_div_iff₀ hden_pos]
  let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
  let h0 := (Lp.aestronglyMeasurable (h k)).mk (h k)
  have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hh0 : h k =ᵐ[μ] h0 := (Lp.aestronglyMeasurable (h k)).ae_eq_mk
  have hu_m := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hh_m := (Lp.aestronglyMeasurable (h k)).stronglyMeasurable_mk.measurable
  let Z0 : Set Ω := {x | u0 x = 0}
  have hZ0_m : MeasurableSet Z0 := hu_m (measurableSet_singleton 0)
  let E0 : Set Ω := {x | c ≤ |h0 x|}
  have hE0_m : MeasurableSet E0 := measurableSet_le measurable_const
    (continuous_abs.measurable.comp hh_m)
  have hI_int : IntegrableOn (fun x ↦ |h k x| ^ p - η x * h k x) Z0 μ :=
    ((integrable_abs_rpow_lp hs_top hp0 hps (h k)).sub
      ((Lp.memLp η).integrable_mul (Lp.memLp (h k)))).integrableOn
  have hlower_int : IntegrableOn (fun x ↦ -((T n₀).indicator (fun y ↦ |η y * h k y|) x +
      E0.indicator (fun y ↦ |η y * h k y|) x)) Z0 μ := by
    have hprod := ((Lp.memLp η).integrable_mul (Lp.memLp (h k))).norm
    exact ((hprod.indicator (hT_m n₀)).add (hprod.indicator hE0_m)).neg.integrableOn
  have hpt : ∀ᵐ x ∂μ.restrict Z0,
      -((T n₀).indicator (fun y ↦ |η y * h k y|) x + E0.indicator (fun y ↦ |η y * h k y|) x) ≤
        |h k x| ^ p - η x * h k x := by
    filter_upwards [ae_restrict_of_ae hg_ae, ae_restrict_of_ae hh0] with x hgx hhx
    by_cases hxE : x ∈ E0
    · rw [Set.indicator_of_mem hxE]
      have h1 : 0 ≤ (T n₀).indicator (fun y ↦ |η y * h k y|) x := by
        by_cases hxT : x ∈ T n₀
        · rw [Set.indicator_of_mem hxT]; exact abs_nonneg _
        · rw [Set.indicator_of_notMem hxT]
      linarith [Real.rpow_nonneg (abs_nonneg (h k x)) p, le_abs_self (η x * h k x)]
    · rw [Set.indicator_of_notMem hxE, add_zero]
      by_cases hxT : x ∈ T n₀
      · rw [Set.indicator_of_mem hxT]
        linarith [Real.rpow_nonneg (abs_nonneg (h k x)) p, le_abs_self (η x * h k x)]
      · rw [Set.indicator_of_notMem hxT, neg_zero]
        by_cases hhk0 : h k x = 0
        · simp [hhk0, Real.zero_rpow hp0.ne']
        · have habs_pos : 0 < |h k x| := abs_pos.2 hhk0
          have hle_c : |h k x| ≤ c := by rw [hhx]; exact (lt_of_not_ge hxE).le
          have hle_t : |η x| ≤ t := by rw [hgx]; exact not_lt.1 hxT
          have hrpow_ge : t ≤ |h k x| ^ (p - 1) := by
            rw [← hc_pow]; exact Real.rpow_le_rpow_of_nonpos habs_pos hle_c (sub_nonpos.2 hp1.le)
          have hge_prod : |η x| * |h k x| ≤ |h k x| ^ p := by
            have h1 := mul_le_mul_of_nonneg_right (hle_t.trans hrpow_ge) (abs_nonneg (h k x))
            rwa [← Real.rpow_add_one habs_pos.ne', sub_add_cancel] at h1
          linarith [show η x * h k x ≤ |η x| * |h k x| from by rw [← abs_mul]; exact le_abs_self _]
  have hint_le := setIntegral_mono_ae_restrict hlower_int hI_int hpt
  have hZ_eq : ({x | uBar x = 0} : Set Ω) =ᵐ[μ] Z0 := hu0.mono fun x hx ↦ by simp [Z0, hx]
  rw [setIntegral_congr_set hZ_eq]
  have h1_bound := setIntegral_indicator_prod_le (hT_m n₀) Z0 η (h k)
  have h2_bound := setIntegral_indicator_prod_le hE0_m Z0 η (h k)
  have hEE0 : (E k : Set Ω) =ᵐ[μ] E0 := hh0.mono fun x hx ↦ by simp [E, E0, hx]
  rw [Measure.restrict_congr_set hEE0.symm] at h2_bound
  have hlower_eq : ∫ x in Z0, -((T n₀).indicator (fun y ↦ |η y * h k y|) x +
      E0.indicator (fun y ↦ |η y * h k y|) x) ∂μ =
      -((∫ x in Z0, (T n₀).indicator (fun y ↦ |η y * h k y|) x ∂μ) +
        (∫ x in Z0, E0.indicator (fun y ↦ |η y * h k y|) x ∂μ)) := by
    have hprod : Integrable (fun x ↦ |η x * h k x|) μ :=
      ((Lp.memLp η).integrable_mul (Lp.memLp (h k))).norm
    rw [integral_neg, integral_add (hprod.indicator (hT_m n₀)).integrableOn
      (hprod.indicator hE0_m).integrableOn]
  rw [hlower_eq] at hint_le; nlinarith

/-- Full characterization of $\widehat{\partial} q_{s,p}(\bar u)$ on a finite measure space for
$1 < s < \infty$, $r$ Hölder conjugate to $s$, and $0 < p < 1$ (no atomlessness required). -/
theorem lpFrechetSubdiff_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar =
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = p * |uBar x| ^ (p - 2) * uBar x} := by
  refine Subset.antisymm (lpFrechetSubdiff_sparsityFunctional_subset hs_top hp0 hp1 uBar) ?_
  intro η hη_ae
  have hmem := memLp_rpow_sub_one_of_ae_eq hp0 hη_ae
  have hps : p ≤ s.toReal :=
    hp1.le.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  rw [mem_lpFrechetSubdiff_iff]; intro ε hε; by_contra hnot
  have hfreq : ∀ n : ℕ, ∃ u : Lp ℝ s μ, ‖u - uBar‖ < ((n : ℝ) + 1)⁻¹ ∧
      sparsityFunctional μ p u < sparsityFunctional μ p uBar +
        (∫ x, η x * (u - uBar) x ∂μ) - ε * ‖u - uBar‖ := fun n ↦ by
    by_contra hno; push Not at hno; apply hnot
    exact Metric.eventually_nhds_iff.2 ⟨((n : ℝ) + 1)⁻¹, inv_pos.2 (by positivity),
      fun {u} hu ↦ hno u (by simpa [dist_eq_norm] using hu)⟩
  choose u hu_dist hu_lt using hfreq
  let h : ℕ → Lp ℝ s μ := fun n ↦ u n - uBar
  have hh_ne : ∀ n, h n ≠ 0 := fun n h0 ↦ by
    have hun : u n = uBar := sub_eq_zero.1 h0
    have hint0 : ∫ x, η x * (0 : Lp ℝ s μ) x ∂μ = 0 := integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ s μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, mul_zero])
    have hlt := hu_lt n
    rw [hun, sub_self, hint0, norm_zero, mul_zero, add_zero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  have hh_lim : Tendsto h atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_dist n).le)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hev1 := liminf_zero_part_nonneg (uBar := uBar) (η := η) hs hs_top hp0 hp1 hh_ne hh_lim
    (ε / 2) (half_pos hε)
  have hev2 := liminf_support_part_nonneg hs hs_top hp0 hp1 hmem hh_ne hh_lim
    (ε / 2) (half_pos hε)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hden_pos : 0 < ‖h k‖ := norm_pos_iff.2 (hh_ne k)
  have hsplit : sparsityFunctional μ p (u k) - sparsityFunctional μ p uBar -
      ∫ x, η x * h k x ∂μ =
      (∫ x in {x | uBar x = 0}, (|h k x| ^ p - η x * h k x) ∂μ) +
        (∫ x in {x | uBar x ≠ 0}, (|uBar x + h k x| ^ p - |uBar x| ^ p -
          p * |uBar x| ^ (p - 2) * uBar x * h k x) ∂μ) := by
    have h1 := integrable_abs_rpow_lp hs_top hp0 hps (u k)
    have h2 := integrable_abs_rpow_lp hs_top hp0 hps uBar
    have h3 : Integrable (fun x ↦ η x * h k x) μ := (Lp.memLp η).integrable_mul (Lp.memLp _)
    have h12 : Integrable (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) μ :=
      (h1.sub h2).congr ((show u k = uBar + h k by simp [h]) ▸ Lp.coeFn_add uBar (h k) |>.mono
        fun x hx ↦ by change |u k x| ^ p - |uBar x| ^ p = _; rw [hx, Pi.add_apply])
    have hfull : sparsityFunctional μ p (u k) - sparsityFunctional μ p uBar -
        ∫ x, η x * h k x ∂μ =
        ∫ x, ((|uBar x + h k x| ^ p - |uBar x| ^ p) - η x * h k x) ∂μ := by
      rw [sparsityFunctional_of_ne_zero μ hp0.ne', sparsityFunctional_of_ne_zero μ hp0.ne',
        ← integral_sub h1 h2]
      have hc : ∫ x, (|u k x| ^ p - |uBar x| ^ p) ∂μ =
          ∫ x, (|uBar x + h k x| ^ p - |uBar x| ^ p) ∂μ :=
        integral_congr_ae ((show u k = uBar + h k by simp [h]) ▸
          Lp.coeFn_add uBar (h k) |>.mono fun x hx ↦ by
            change |u k x| ^ p - |uBar x| ^ p = _; rw [hx, Pi.add_apply])
      rw [hc, ← integral_sub h12 h3]
    rw [hfull]
    let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
    have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    have hZ0_m : MeasurableSet {x | u0 x = 0} :=
      (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
    have hZ_eq : ({x | uBar x = 0} : Set Ω) =ᵐ[μ] {x | u0 x = 0} :=
      hu0.mono fun x hx ↦ by simp [hx]
    have hS_eq : ({x | uBar x ≠ 0} : Set Ω) =ᵐ[μ] {x | u0 x = 0}ᶜ :=
      hu0.mono fun x hx ↦ by simp [hx]
    have hsub_fn : (fun x ↦ (|uBar x + h k x| ^ p - |uBar x| ^ p) - η x * h k x) =
        ((fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) - fun x ↦ η x * h k x) := rfl
    rw [hsub_fn, ← integral_add_compl hZ0_m (h12.sub h3)]
    have h1_eq : ∫ x in {x | u0 x = 0},
        ((fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) - fun x ↦ η x * h k x) x ∂μ =
        ∫ x in {x | uBar x = 0}, (|h k x| ^ p - η x * h k x) ∂μ := by
      rw [setIntegral_congr_set hZ_eq]
      refine setIntegral_congr_ae hZ0_m (hu0.mono fun x hux hx0 ↦ ?_)
      have h0 : uBar x = 0 := hux.trans hx0
      change (|uBar x + h k x| ^ p - |uBar x| ^ p) - η x * h k x = _
      rw [h0, zero_add, abs_zero, Real.zero_rpow hp0.ne', sub_zero]
    have h2_eq : ∫ x in {x | u0 x = 0}ᶜ,
        ((fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) - fun x ↦ η x * h k x) x ∂μ =
        ∫ x in {x | uBar x ≠ 0}, (|uBar x + h k x| ^ p - |uBar x| ^ p -
          p * |uBar x| ^ (p - 2) * uBar x * h k x) ∂μ := by
      rw [setIntegral_congr_set hS_eq]
      refine setIntegral_congr_ae hZ0_m.compl ?_
      filter_upwards [hu0, hη_ae] with x hux hηx hxne
      change (|uBar x + h k x| ^ p - |uBar x| ^ p) - η x * h k x = _
      rw [hηx (hux.symm ▸ hxne)]
    rw [h1_eq, h2_eq]
  have hge1 := (le_div_iff₀ hden_pos).1 hk1
  have hge2 := (le_div_iff₀ hden_pos).1 hk2
  have hlt := hu_lt k; linarith

/-- If $|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \notin L^r(\mu)$, then
$\widehat{\partial} q_{s,p}(\bar u) = \varnothing$ ($1 < s < \infty$, $r$ Hölder conjugate to $s$,
$0 < p < 1$). -/
theorem lpFrechetSubdiff_sparsityFunctional_eq_empty_of_not_memLp {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s μ}
    (hnot : ¬ MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ) :
    lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar = ∅ := by
  rw [lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar, Set.eq_empty_iff_forall_notMem]
  exact fun η hη ↦ hnot (memLp_rpow_sub_one_of_ae_eq hp0 hη)

/-- Necessary optimality condition for minimizing $f + q_{1,p}$ on $L^1(\mu)$ over a finite
atomless measure space ($0 < p < 1$): any local minimizer $\bar u$ satisfies $\bar u = 0$ and
$f'(\bar u) = 0$. -/
theorem eq_zero_and_fderiv_eq_zero_of_isLocalMin_add_sparsityFunctional_one {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : Lp ℝ 1 μ → ℝ} {f' : StrongDual ℝ (Lp ℝ 1 μ)} {uBar : Lp ℝ 1 μ}
    (hf : HasFDerivAt f f' uBar)
    (hmin : IsLocalMin (fun u ↦ f u + sparsityFunctional μ p u) uBar) :
    uBar = 0 ∧ f' = 0 := by
  classical
  have hmem := neg_symm_fderiv_mem_lpFrechetSubdiff_of_isLocalMin (r := ∞) (s := 1) (by norm_num)
    hmin hf
  rw [lpFrechetSubdiff_sparsityFunctional_one hp0 hp1 uBar] at hmem
  by_cases hu0 : uBar = 0
  · refine ⟨hu0, ?_⟩
    have hmem0 : -(lpDualEquiv μ ∞ 1 (by norm_num)).symm f' ∈ ({0} : Set (Lp ℝ ∞ μ)) := by
      simpa [hu0] using hmem
    have hsym0 : (lpDualEquiv μ ∞ 1 (by norm_num)).symm f' = 0 :=
      neg_eq_zero.1 (mem_singleton_iff.1 hmem0)
    simpa using congrArg (lpDualEquiv μ ∞ 1 (by norm_num)) hsym0
  · exfalso
    simp [hu0] at hmem

/-- Necessary optimality condition for minimizing $f + q_{s,p}$ on $L^s(\mu)$ ($1 < s < \infty$,
$r$ Hölder conjugate to $s$, $0 < p < 1$): if $\bar u$ is a local minimizer, then
$f'(\bar u) = -p |\bar u|^{p-2} \bar u$ a.e. on $\{\bar u \neq 0\}$ and
$|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$. -/
theorem ae_eq_neg_mul_rpow_of_isLocalMin_add_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : Lp ℝ s μ → ℝ} {f' : StrongDual ℝ (Lp ℝ s μ)} {uBar : Lp ℝ s μ}
    (hf : HasFDerivAt f f' uBar)
    (hmin : IsLocalMin (fun u ↦ f u + sparsityFunctional μ p u) uBar) :
    (∀ᵐ x ∂μ, uBar x ≠ 0 →
        (lpDualEquiv μ r s hs_top).symm f' x = -(p * |uBar x| ^ (p - 2) * uBar x)) ∧
      MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ := by
  have hmem := neg_symm_fderiv_mem_lpFrechetSubdiff_of_isLocalMin (r := r) (s := s) hs_top hmin hf
  rw [lpFrechetSubdiff_sparsityFunctional hs hs_top hp0 hp1 uBar] at hmem
  refine ⟨?_, memLp_rpow_sub_one_of_ae_eq hp0 hmem⟩
  filter_upwards [hmem, Lp.coeFn_neg ((lpDualEquiv μ r s hs_top).symm f')] with x hx hneg hne
  have h1 : -((lpDualEquiv μ r s hs_top).symm f' x) = p * |uBar x| ^ (p - 2) * uBar x := by
    have := hx hne
    rwa [hneg, Pi.neg_apply] at this
  linarith

end CharacterizationsAndOptimality

section Counterexample

private local instance instIsFiniteMeasureRestrictIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioo])

private lemma pointwise_min_penalty_ge_one (y : ℝ) :
    1 ≤ 10 * (y - 4) ^ 2 - (1 / 4 : ℝ) * y + |y| ^ (1 / 2 : ℝ) := by
  rcases le_or_gt y 0 with hy | hy
  · have h1 : 16 ≤ (y - 4) ^ 2 := by nlinarith
    have h2 : 0 ≤ |y| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg y) _
    nlinarith
  · let t : ℝ := y ^ (1 / 2 : ℝ)
    have ht_nonneg : 0 ≤ t := Real.rpow_nonneg hy.le _
    have ht_sq : t ^ 2 = y := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have habs : |y| ^ (1 / 2 : ℝ) = t := by rw [abs_of_pos hy]
    rw [habs, ← ht_sq]
    have hfac : 10 * (t ^ 2 - 4) ^ 2 - (1 / 4 : ℝ) * t ^ 2 + t - 1 =
        (t - 2) ^ 2 * (10 * (t + 2) ^ 2 - 1 / 4) := by ring
    have hpos : 0 ≤ 10 * (t + 2) ^ 2 - (1 / 4 : ℝ) := by nlinarith
    have hprod : 0 ≤ (t - 2) ^ 2 * (10 * (t + 2) ^ 2 - 1 / 4) :=
      mul_nonneg (sq_nonneg _) hpos
    linarith

/-- Counterexample on $L^2((0, 1))$ with $p = 1 / 2$ showing that for a Fréchet differentiable
functional $f : L^2((0, 1)) \to \mathbb{R}$ and a local (even global) minimizer $\bar u$ of
$f + q_{2, 1/2}$ with $\mu(\{\bar u \neq 0\}) > 0$, the unsigned identity
$f'(\bar u) = p |\bar u|^{p-2} \bar u$ a.e. on $\{\bar u \neq 0\}$ fails because the optimality
condition $-f'(\bar u) \in \widehat{\partial} q_{s,p}(\bar u)$ carries a minus sign. -/
theorem counterexample_rem_frechet_qsp_minimization_sign :
    let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    IsAtomless μ₀ ∧ NeZero μ₀ ∧
      ∃ (f : Lp ℝ 2 μ₀ → ℝ) (f' : StrongDual ℝ (Lp ℝ 2 μ₀)) (uBar : Lp ℝ 2 μ₀),
        Differentiable ℝ f ∧
        HasFDerivAt f f' uBar ∧
        IsLocalMin (fun u ↦ f u + sparsityFunctional μ₀ (1 / 2) u) uBar ∧
        0 < μ₀ {x | uBar x ≠ 0} ∧
        ¬ (∀ᵐ x ∂μ₀, uBar x ≠ 0 →
            (lpDualEquiv μ₀ 2 2 (by norm_num)).symm f' x =
              (1 / 2 : ℝ) * |uBar x| ^ ((1 / 2 : ℝ) - 2) * uBar x) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ₀_univ : μ₀ Set.univ = 1 := by simp [μ₀, Real.volume_Ioo]
  have hμ₀_real : μ₀.real Set.univ = 1 := by simp [measureReal_def, hμ₀_univ]
  have hatom : IsAtomless μ₀ := isAtomless_iff_nullSingletonClass.2 inferInstance
  have hne0 : NeZero μ₀ := ⟨Measure.measure_univ_ne_zero.1 (by rw [hμ₀_univ]; exact one_ne_zero)⟩
  let oneLp : Lp ℝ 2 μ₀ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ Set.univ) 1
  let uBar : Lp ℝ 2 μ₀ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ₀ Set.univ) 4
  let L : StrongDual ℝ (Lp ℝ 2 μ₀) := Lp.toDual ℝ μ₀ 2 2 ((-1 / 4 : ℝ) • oneLp)
  let f : Lp ℝ 2 μ₀ → ℝ := fun u ↦ 10 * ‖u - uBar‖ ^ 2 + L u
  have hone_ae : (oneLp : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ₀ Set.univ) (c := (1 : ℝ))] with x hx
    rw [hx, Set.indicator_univ]
  have huBar_ae : (uBar : ℝ → ℝ) =ᵐ[μ₀] fun _ ↦ (4 : ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ₀ Set.univ) (c := (4 : ℝ))] with x hx
    rw [hx, Set.indicator_univ]
  refine ⟨hatom, hne0, f, L, uBar, ?_, ?_, ?_, ?_, ?_⟩
  · have hsq : Differentiable ℝ (fun u : Lp ℝ 2 μ₀ ↦ ‖u - uBar‖ ^ 2) :=
      ((differentiable_id (𝕜 := ℝ)).sub_const uBar).norm_sq ℝ
    exact (hsq.const_mul 10).add L.differentiable
  · have hsq0 : HasFDerivAt (fun u : Lp ℝ 2 μ₀ ↦ ‖u - uBar‖ ^ 2)
        (0 : StrongDual ℝ (Lp ℝ 2 μ₀)) uBar := by
      have hd := ((hasFDerivAt_id uBar).sub_const uBar).norm_sq
      simpa [sub_self] using hd
    have hmul0 : HasFDerivAt (fun u : Lp ℝ 2 μ₀ ↦ 10 * ‖u - uBar‖ ^ 2)
        (0 : StrongDual ℝ (Lp ℝ 2 μ₀)) uBar := by
      simpa using hsq0.const_mul (10 : ℝ)
    have h := hmul0.add L.hasFDerivAt
    rw [zero_add] at h
    exact h
  · refine Eventually.of_forall fun u ↦ ?_
    change f uBar + sparsityFunctional μ₀ (1 / 2) uBar ≤
      f u + sparsityFunctional μ₀ (1 / 2) u
    have hval_uBar : f uBar + sparsityFunctional μ₀ (1 / 2) uBar = 1 := by
      have hL_uBar : L uBar = -1 := by
        dsimp [L]
        rw [Lp.toDual_apply]
        have hc : (fun x ↦ (((-1 / 4 : ℝ) • oneLp : Lp ℝ 2 μ₀) x) * uBar x) =ᵐ[μ₀]
            fun _ ↦ (-1 : ℝ) := by
          filter_upwards [Lp.coeFn_smul (-1 / 4 : ℝ) oneLp, hone_ae, huBar_ae] with x hs h1 h4
          rw [hs, Pi.smul_apply, smul_eq_mul, h1, h4]
          norm_num
        rw [integral_congr_ae hc, integral_const, hμ₀_real, one_smul]
      have hq_uBar : sparsityFunctional μ₀ (1 / 2) uBar = 2 := by
        rw [sparsityFunctional_of_ne_zero μ₀ (by norm_num)]
        have h4 : |(4 : ℝ)| ^ (1 / 2 : ℝ) = 2 := by
          rw [abs_of_pos (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hc : (fun x ↦ |uBar x| ^ (1 / 2 : ℝ)) =ᵐ[μ₀] fun _ ↦ (2 : ℝ) :=
          huBar_ae.mono fun x hx ↦ by dsimp only; rw [hx, h4]
        rw [integral_congr_ae hc, integral_const, hμ₀_real, one_smul]
      dsimp [f]
      rw [sub_self, norm_zero, hL_uBar, hq_uBar]
      norm_num
    rw [hval_uBar]
    have hnorm_int : ‖u - uBar‖ ^ 2 = ∫ x, (u x - 4) ^ 2 ∂μ₀ := by
      have h1 : ‖u - uBar‖ ^ 2 = ∫ x, (u - uBar) x * (u - uBar) x ∂μ₀ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        rfl
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u uBar, huBar_ae] with x hsub h4
      rw [hsub, Pi.sub_apply, h4, sq]
    have hsq_int : Integrable (fun x ↦ (u x - 4) ^ 2) μ₀ := by
      refine ((Lp.memLp (u - uBar)).integrable_mul (Lp.memLp (u - uBar))).congr ?_
      filter_upwards [Lp.coeFn_sub u uBar, huBar_ae] with x hsub h4
      change (u - uBar) x * (u - uBar) x = (u x - 4) ^ 2
      rw [hsub, Pi.sub_apply, h4, sq]
    have hL_int : Integrable (fun x ↦ (-1 / 4 : ℝ) * u x) μ₀ := by
      refine ((Lp.memLp ((-1 / 4 : ℝ) • oneLp)).integrable_mul (Lp.memLp u)).congr ?_
      filter_upwards [Lp.coeFn_smul (-1 / 4 : ℝ) oneLp, hone_ae] with x hs h1
      change (((-1 / 4 : ℝ) • oneLp : Lp ℝ 2 μ₀) x) * u x = (-1 / 4 : ℝ) * u x
      rw [hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hL_eq : L u = ∫ x, (-1 / 4 : ℝ) * u x ∂μ₀ := by
      dsimp [L]
      rw [Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (-1 / 4 : ℝ) oneLp, hone_ae] with x hs h1
      rw [hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hq_int : Integrable (fun x ↦ |u x| ^ (1 / 2 : ℝ)) μ₀ :=
      integrable_abs_rpow_lp (by norm_num) (by norm_num) (by norm_num) u
    have h12_int : Integrable (fun x ↦ 10 * (u x - 4) ^ 2 + (-1 / 4 : ℝ) * u x) μ₀ :=
      (hsq_int.const_mul 10).add hL_int
    have h123_int : Integrable
        (fun x ↦ (10 * (u x - 4) ^ 2 + (-1 / 4 : ℝ) * u x) + |u x| ^ (1 / 2 : ℝ)) μ₀ :=
      h12_int.add hq_int
    calc (1 : ℝ)
        = ∫ _ : ℝ, (1 : ℝ) ∂μ₀ := by rw [integral_const, hμ₀_real, one_smul]
      _ ≤ ∫ x, ((10 * (u x - 4) ^ 2 + (-1 / 4 : ℝ) * u x) + |u x| ^ (1 / 2 : ℝ)) ∂μ₀ :=
          integral_mono_ae (integrable_const 1) h123_int (Eventually.of_forall fun x ↦ by
            linarith [pointwise_min_penalty_ge_one (u x)])
      _ = (∫ x, (10 * (u x - 4) ^ 2 + (-1 / 4 : ℝ) * u x) ∂μ₀) +
            ∫ x, |u x| ^ (1 / 2 : ℝ) ∂μ₀ := integral_add h12_int hq_int
      _ = (10 * ∫ x, (u x - 4) ^ 2 ∂μ₀ + ∫ x, (-1 / 4 : ℝ) * u x ∂μ₀) +
            ∫ x, |u x| ^ (1 / 2 : ℝ) ∂μ₀ := by
          rw [integral_add (hsq_int.const_mul 10) hL_int, integral_const_mul]
      _ = f u + sparsityFunctional μ₀ (1 / 2) u := by
          dsimp [f]
          rw [hnorm_int, hL_eq, sparsityFunctional_of_ne_zero μ₀ (by norm_num)]
  · have hset : ({x : ℝ | uBar x ≠ 0} : Set ℝ) =ᵐ[μ₀] Set.univ :=
      huBar_ae.mono fun x hx ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change uBar x ≠ 0; rw [hx]; norm_num⟩
    rw [measure_congr hset, hμ₀_univ]
    exact zero_lt_one
  · intro hae
    have hsymm : (lpDualEquiv μ₀ 2 2 (by norm_num)).symm L = (-1 / 4 : ℝ) • oneLp :=
      lpDualEquiv_symm_toDual μ₀ 2 2 (by norm_num) _
    rw [hsymm] at hae
    have hfalse : ∀ᵐ x ∂μ₀, False := by
      filter_upwards [hae, Lp.coeFn_smul (-1 / 4 : ℝ) oneLp, hone_ae, huBar_ae]
        with x hx hs h1 h4
      have heq := hx (by rw [h4]; norm_num)
      rw [hs, Pi.smul_apply, smul_eq_mul, h1, mul_one, h4] at heq
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) * |(4 : ℝ)| ^ ((1 / 2 : ℝ) - 2) * 4 := by positivity
      linarith
    have h0 : μ₀ Set.univ = 0 := by simpa using ae_iff.1 hfalse
    rw [hμ₀_univ] at h0
    exact one_ne_zero h0

end Counterexample

end Papers.arxiv_2107_09340

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import PaperLib.Probability.VariationalSPDE.CylindricalBdgLp
public import PaperLib.Probability.VariationalSPDE.CylindricalExistence
public import Papers.arxiv_2107_11875.ProcessScale

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Drift Integral, Picard Wiener Integral, and Well-Definedness of $\mathcal{T}$

This file constructs the integral operators appearing in Section 3 of
`arXiv:2107.11875v2` on the process scale $\mathfrak{Z}_T^p$:
- Fubini–Tonelli integrability and moment bounds on `[0, t] ⊆ [0, T]`
  (`process_rpow_integrable_Icc`) and composition of processes in $Z_{\alpha, T}^p$ with
  generalized Lipschitz maps (`IsInProcessSpace.comp_generalizedLipschitz`).
- The drift Bochner integral $\int_0^t f(u(s))\,ds$ (`driftIntegral`).
- The cylindrical Hilbert–Schmidt Wiener integral $\int_0^t B(u(s))\,dW(s)$
  (`picardWienerIntegral`, `isCylindricalHSWienerIntegral_picardWienerIntegral`).
- The Picard integral operator $\mathcal{T}$ (`picardMap`) and its well-definedness into
  $Z_{\beta, T}^p$ for $\alpha < \beta$ (`picardMap_mem_processSpace`).

## Main declarations

- `Papers.arxiv_2107_11875.process_rpow_integrable_Icc`,
  `Papers.arxiv_2107_11875.norm_bochner_integral_Icc_rpow_le`,
  `Papers.arxiv_2107_11875.rpow_linear_bound`,
  `Papers.arxiv_2107_11875.IsInProcessSpace.comp_generalizedLipschitz`.
- `Papers.arxiv_2107_11875.driftIntegral`, `Papers.arxiv_2107_11875.driftIntegral_def`.
- `Papers.arxiv_2107_11875.picardWienerIntegral`,
  `Papers.arxiv_2107_11875.isCylindricalHSWienerIntegral_picardWienerIntegral`.
- `Papers.arxiv_2107_11875.picardMap`, `Papers.arxiv_2107_11875.picardMap_def`,
  `Papers.arxiv_2107_11875.picardMap_mem_processSpace`.

## Source correspondence

- Section 3, Eq. (8): `driftIntegral`,
  `picardWienerIntegral`, `picardMap`, and `picardMap_mem_processSpace`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

section PicardOperator

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ]
  {a b : ℝ} {X : NormedSpace.HilbertScale a b}

/-- The drift Bochner integral $\int_0^t f(u(s))\,ds$ in $X_\beta$ for `u : ℝ≥0 → Ω → X.space α`
and `α < β`. -/
noncomputable def driftIntegral
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    {α β : Set.Icc a b} (hαβ : α < β) (u : ℝ≥0 → Ω → X.space α) (t : ℝ≥0) (ω : Ω) :
    X.space β :=
  ∫ s in Set.Icc (0 : ℝ) t, f hαβ (u s.toNNReal ω)

/-- Unfolding lemma for `driftIntegral`. -/
theorem driftIntegral_def
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    {α β : Set.Icc a b} (hαβ : α < β) (u : ℝ≥0 → Ω → X.space α) (t : ℝ≥0) (ω : Ω) :
    driftIntegral f hαβ u t ω = ∫ s in Set.Icc (0 : ℝ) t, f hαβ (u s.toNNReal ω) := by
  unfold driftIntegral
  rfl

private lemma rpow_two_le_one_add_rpow {p x : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ x) :
    x ^ (2 : ℝ) ≤ 1 + x ^ p := by
  by_cases hx1 : x ≤ 1
  · have h1 : x ^ (2 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hx hx1 (by positivity : (0 : ℝ) ≤ 2)
    linarith [Real.rpow_nonneg hx p]
  · push Not at hx1
    have h2 : x ^ (2 : ℝ) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le hx1.le hp
    linarith

/-- Hölder/Jensen $L^p$ bound `‖∫_0^t g(s) ds‖^p ≤ t^(p - 1) ∫_0^t ‖g(s)‖^p ds` (`1 ≤ p`). -/
theorem norm_bochner_integral_Icc_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p)
    {g : ℝ → E} (hg : IntegrableOn g (Set.Icc 0 t))
    (hgp : IntegrableOn (fun s : ℝ ↦ ‖g s‖ ^ p) (Set.Icc 0 t)) :
    ‖∫ s in Set.Icc (0 : ℝ) t, g s‖ ^ p ≤ t ^ (p - 1) * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 : ‖∫ s in Set.Icc (0 : ℝ) t, g s‖ ≤ ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ :=
    norm_integral_le_integral_norm _
  have h1_pow : ‖∫ s in Set.Icc (0 : ℝ) t, g s‖ ^ p ≤ (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hp0.ne']
  · let μ : Measure ℝ := (ENNReal.ofReal t)⁻¹ • volume.restrict (Set.Icc 0 t)
    have hμ_univ : μ Set.univ = 1 := by
      simp [μ, Real.volume_Icc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne'
        ENNReal.ofReal_ne_top]
    have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
    have hinv_ne : (ENNReal.ofReal t)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht_pos).ne'
    have hfi : Integrable (fun s ↦ ‖g s‖) μ := hg.norm.smul_measure hinv_ne
    have hgi : Integrable ((fun x : ℝ ↦ x ^ p) ∘ fun s ↦ ‖g s‖) μ :=
      hgp.smul_measure hinv_ne
    have hjen := (convexOn_rpow hp).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le) isClosed_Ici
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hfi hgi
    have hint_f : ∫ s, ‖g s‖ ∂μ = t⁻¹ * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ := by
      simp [μ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht]
    have hint_gf : ∫ s, ‖g s‖ ^ p ∂μ = t⁻¹ * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p := by
      simp [μ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal ht]
    rw [hint_f, hint_gf, Real.mul_rpow (inv_nonneg.mpr ht)
      (integral_nonneg fun _ ↦ norm_nonneg _), Real.inv_rpow ht] at hjen
    have hmul : (t ^ p)⁻¹ * (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) ^ p * t ^ p ≤
        (t⁻¹ * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p) * t ^ p :=
      mul_le_mul_of_nonneg_right hjen (Real.rpow_nonneg ht p)
    have htp_ne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht_pos p).ne'
    have htp_sub : t⁻¹ * t ^ p = t ^ (p - 1) := by
      conv_lhs => lhs; rw [← Real.rpow_neg_one t]
      rw [← Real.rpow_add ht_pos]
      congr 1
      ring
    have hfinal : (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) ^ p ≤
        t ^ (p - 1) * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p := by
      calc (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) ^ p
          = ((t ^ p)⁻¹ * (∫ s in Set.Icc (0 : ℝ) t, ‖g s‖) ^ p) * t ^ p := by
              rw [mul_comm ((t ^ p)⁻¹), mul_assoc, inv_mul_cancel₀ htp_ne, mul_one]
        _ ≤ (t⁻¹ * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p) * t ^ p := hmul
        _ = (t⁻¹ * t ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p := by ring
        _ = t ^ (p - 1) * ∫ s in Set.Icc (0 : ℝ) t, ‖g s‖ ^ p := by rw [htp_sub]
    exact h1_pow.trans hfinal

/-- Convexity bound `(C₀ + C₁ * x)^p ≤ 2^(p - 1) * C₀^p + 2^(p - 1) * C₁^p * x^p` (`1 ≤ p`). -/
theorem rpow_linear_bound {p C₀ C₁ x : ℝ} (hp : 1 ≤ p) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hx : 0 ≤ x) :
    (C₀ + C₁ * x) ^ p ≤ 2 ^ (p - 1) * C₀ ^ p + 2 ^ (p - 1) * C₁ ^ p * x ^ p := by
  have hp0 : 0 < p := by linarith
  have hconv := (convexOn_rpow hp).2 (show C₀ ∈ Set.Ici (0 : ℝ) from hC₀)
    (show C₁ * x ∈ Set.Ici (0 : ℝ) from mul_nonneg hC₁ hx)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)] at hmul
  have hlhs : 2 * (1 / 2 * C₀ + 1 / 2 * (C₁ * x)) = C₀ + C₁ * x := by ring
  have h2p : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
    rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← sub_eq_add_neg]
  rw [hlhs, Real.mul_rpow hC₁ hx] at hmul
  calc (C₀ + C₁ * x) ^ p
      ≤ (2 : ℝ) ^ p * (1 / 2 * C₀ ^ p + 1 / 2 * (C₁ ^ p * x ^ p)) := hmul
    _ = ((2 : ℝ) ^ p * (1 / 2)) * C₀ ^ p + ((2 : ℝ) ^ p * (1 / 2)) * C₁ ^ p * x ^ p := by ring
    _ = 2 ^ (p - 1) * C₀ ^ p + 2 ^ (p - 1) * C₁ ^ p * x ^ p := by rw [h2p]

/-- Fubini–Tonelli integrability and moment bound for `s ↦ ‖u s ω‖^p` on `[0, t] ⊆ [0, T]`. -/
theorem process_rpow_integrable_Icc {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 1 ≤ p) {u : ℝ≥0 → Ω → E}
    (hu : IsInProcessSpace ℱ P T p E u) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Set.Icc 0 t)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) P ∧
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) ∂P ≤
        (t : ℝ) * processNorm P T p u ^ p := by
  have hu' := hu; rw [isInProcessSpace_def] at hu'; obtain ⟨hu_prog, hu_mem, _⟩ := hu'
  have hp0 : 0 < p := by linarith
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hprog_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖u s ω‖ ^ p) := by
    intro r hr
    have hc : Continuous (fun v : E ↦ ‖v‖ ^ p) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le
    exact hc.comp_stronglyMeasurable (hu_prog r hr)
  have hprod_T : StronglyMeasurable
      (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s) :=
    hprog_p.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  have hprod_t : StronglyMeasurable
      (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s) := by
    have heq : (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s) =
        Set.indicator {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t}
          (Function.uncurry fun ω (s : ℝ) ↦
            (Set.Icc (0 : ℝ) T).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s) := by
      ext ⟨ω, s⟩
      by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem hs,
          Set.indicator_of_mem (show (ω, s) ∈ {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} from hs),
          Set.indicator_of_mem (hsub_t hs)]
      · simp only [Function.uncurry_apply_pair, Set.indicator_of_notMem hs,
          Set.indicator_of_notMem (show (ω, s) ∉ {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} from hs)]
    rw [heq]
    exact hprod_T.indicator (measurableSet_Icc.preimage measurable_snd)
  have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖u s.toNNReal ω‖ ^ p ∂P) (Set.Icc 0 t) := by
    refine (integrableOn_const (C := processNorm P T p u ^ p)
      (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · have hsm_T : AEStronglyMeasurable
          (fun s : ℝ ↦ ∫ ω, (Set.Icc (0 : ℝ) T).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s ∂P)
          (volume : Measure ℝ) :=
        (hprod_T.integral_prod_left (μ := P)).aestronglyMeasurable
      have hsm : AEStronglyMeasurable
          (fun s : ℝ ↦ ∫ ω, (Set.Icc (0 : ℝ) T).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s ∂P)
          (volume.restrict (Set.Icc (0 : ℝ) t)) :=
        hsm_T.mono_measure Measure.restrict_le_self
      refine hsm.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      rw [integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem (hsub_t hs) _)]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
      exact integral_norm_rpow_le_processNorm_rpow hp0 hu
        ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
  have hprod_int : Integrable
      (Function.uncurry fun ω (s : ℝ) ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s)
      (P.prod volume) := by
    rw [integrable_prod_iff' hprod_t.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem hs]
        have h :=
          (hu_mem s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        simpa only [ENNReal.toReal_ofReal hp0.le] using h
      · simp [Function.uncurry_apply_pair, Set.indicator_of_notMem hs]
    · dsimp only [Function.uncurry_apply_pair]
      have hcongr : (fun s : ℝ ↦ ∫ ω,
          ‖(Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s‖ ∂P) =
          (Set.Icc (0 : ℝ) t).indicator (fun s : ℝ ↦ ∫ ω, ‖u s.toNNReal ω‖ ^ p ∂P) := by
        ext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) t
        · simp [Set.indicator_of_mem hs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        · simp [Set.indicator_of_notMem hs]
      rw [hcongr, integrable_indicator_iff measurableSet_Icc]
      exact hint_s
  have hae_slice : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Set.Icc 0 t) := by
    filter_upwards [hprod_int.prod_right_ae] with ω hω
    rw [← integrable_indicator_iff measurableSet_Icc]
    exact hω
  have hint_outer : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) P := by
    refine hprod_int.integral_prod_left.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [integral_indicator measurableSet_Icc]
  have hswap : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) ∂P =
      ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u s.toNNReal ω‖ ^ p ∂P) := by
    have h1 := integral_integral_swap hprod_int
    conv_lhs at h1 =>
      arg 2; ext ω
      rw [integral_indicator measurableSet_Icc]
    have hrhs : (fun s : ℝ ↦
        ∫ ω, (Set.Icc (0 : ℝ) t).indicator (fun s ↦ ‖u s.toNNReal ω‖ ^ p) s ∂P) =
        (Set.Icc (0 : ℝ) t).indicator (fun s : ℝ ↦ ∫ ω, ‖u s.toNNReal ω‖ ^ p ∂P) := by
      ext s
      by_cases hs : s ∈ Set.Icc (0 : ℝ) t
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs]
    rw [hrhs, integral_indicator measurableSet_Icc] at h1
    exact h1
  refine ⟨hae_slice, hint_outer, ?_⟩
  rw [hswap]
  calc ∫ s in Set.Icc (0 : ℝ) t, (∫ ω, ‖u s.toNNReal ω‖ ^ p ∂P)
      ≤ ∫ _s in Set.Icc (0 : ℝ) t, processNorm P T p u ^ p :=
        setIntegral_mono_on hint_s (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun s hs ↦
            integral_norm_rpow_le_processNorm_rpow hp0 hu
              ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht)
    _ = (t : ℝ) * processNorm P T p u ^ p := by
        simp [Measure.real, Real.volume_Icc]

/-- Composition of a process in $Z_{\alpha, T}^p$ (`1 ≤ p`) with a generalized Lipschitz map
$f_{\alpha,\beta} : X_\alpha \to X_\beta$ lies in $Z_{\beta, T}^p$. -/
theorem IsInProcessSpace.comp_generalizedLipschitz
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {p q Lf : ℝ} (hp : 1 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    {α β : Set.Icc a b} (hαβ : α < β) {u : ℝ≥0 → Ω → X.space α}
    (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    IsInProcessSpace ℱ P T p (X.space β) (fun s ω ↦ f hαβ (u s ω)) := by
  have hu' := hu; rw [isInProcessSpace_def] at hu'; obtain ⟨hu_prog, hu_mem, _⟩ := hu'
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hq_f := hf.q_pos; have hL_f := hf.L_pos
  let Cf₀ : ℝ := ‖f hαβ 0‖
  let Cf₁ : ℝ := Lf / ((β : ℝ) - (α : ℝ)) ^ (1 / q)
  have hCf₀ : 0 ≤ Cf₀ := norm_nonneg _
  have hCf₁ : 0 ≤ Cf₁ := by positivity
  let Mf : ℝ := 2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * processNorm P T p u ^ p
  have hMf_nn : 0 ≤ Mf := by
    have := processNorm_nonneg P T p u
    positivity
  have hf_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ f hαβ (u s ω)) :=
    hu_prog.comp_continuous (hf.continuous hαβ)
  have ht_mem (t : ℝ≥0) (ht : t ≤ T) :
      MemLp (fun ω ↦ f hαβ (u t ω)) (ENNReal.ofReal p) P ∧
        ∫ ω, ‖f hαβ (u t ω)‖ ^ p ∂P ≤ Mf := by
    have hsm : AEStronglyMeasurable (fun ω ↦ f hαβ (u t ω)) P := by
      have hcomp := (hf_prog t ht).comp_measurable
        (measurable_const (a := (⟨t, le_rfl⟩ : Set.Iic t)).prodMk measurable_id)
      exact (hcomp.mono (ℱ.le t)).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦
        2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * ‖u t ω‖ ^ p) P := by
      have hu_p := ((hu_mem t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top)
      rw [ENNReal.toReal_ofReal hp0.le] at hu_p
      exact (integrable_const _).add (hu_p.const_mul _)
    have hint_p : Integrable (fun ω ↦ ‖f hαβ (u t ω)‖ ^ p) P := by
      refine hdom.mono'
        ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hsm) ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact (Real.rpow_le_rpow (norm_nonneg _) (hf.norm_apply_le hαβ (u t ω)) hp0.le).trans
        (rpow_linear_bound hp hCf₀ hCf₁ (norm_nonneg _))
    have hmem := (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hp0.le] using hint_p)
    refine ⟨hmem, ?_⟩
    calc ∫ ω, ‖f hαβ (u t ω)‖ ^ p ∂P
        ≤ ∫ ω, (2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * ‖u t ω‖ ^ p) ∂P :=
          integral_mono_ae hint_p hdom (Eventually.of_forall fun ω ↦
            (Real.rpow_le_rpow (norm_nonneg _) (hf.norm_apply_le hαβ (u t ω)) hp0.le).trans
              (rpow_linear_bound hp hCf₀ hCf₁ (norm_nonneg _)))
      _ = 2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * ∫ ω, ‖u t ω‖ ^ p ∂P := by
          have hu_p := ((hu_mem t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top)
          rw [ENNReal.toReal_ofReal hp0.le] at hu_p
          rw [integral_add (integrable_const _) (hu_p.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ Mf := by
          dsimp only [Mf]
          gcongr
          exact integral_norm_rpow_le_processNorm_rpow hp0 hu ht
  refine (isInProcessSpace_def _ _ _ _ _).mpr
    ⟨hf_prog, fun t ht ↦ (ht_mem t ht).1, ⟨Mf ^ (1 / p), ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (ht_mem t ht).2 (one_div_nonneg.mpr hp0.le)

omit [TopologicalSpace.SeparableSpace ℋ] in
private lemma picard_diffusion_integrable
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    {T : ℝ≥0} {p q L : ℝ} (hp : 2 ≤ p)
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q L B)
    {α β : Set.Icc a b} (hαβ : α < β) {u : ℝ≥0 → Ω → X.space α}
    (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    (∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ 2) P := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hu' := hu; rw [isInProcessSpace_def] at hu'; obtain ⟨hu_prog, _, _⟩ := hu'
  have hp0 : 0 < p := by linarith
  have hprog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ (B hαβ (u s ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ 2) := by
    intro r hr
    have hc : Continuous (fun A : NormedSpace.HilbertSchmidtOperator ℋ (X.space β) ↦
        A.toContinuousLinearMap.hilbertSchmidtNorm ^ 2) := by
      have heq : (fun A : NormedSpace.HilbertSchmidtOperator ℋ (X.space β) ↦
          A.toContinuousLinearMap.hilbertSchmidtNorm ^ 2) = fun A ↦ ‖A‖ ^ 2 := by
        ext A
        rw [NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
      rw [heq]
      exact continuous_norm.pow 2
    exact hc.comp_stronglyMeasurable ((hu_prog.comp_continuous (hB.continuous hαβ)) r hr)
  let C₀ : ℝ := ‖B hαβ 0‖
  let C₁ : ℝ := L / ((β : ℝ) - (α : ℝ)) ^ (1 / q)
  have hC₀ : 0 ≤ C₀ := norm_nonneg _
  have hC₁ : 0 ≤ C₁ := by
    have hq := hB.q_pos; have hL := hB.L_pos; have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
    positivity
  let g : ℝ → Ω → ℝ := fun s ω ↦
    2 * C₀ ^ 2 + 2 * C₁ ^ 2 + 2 * C₁ ^ 2 * ‖u s.toNNReal ω‖ ^ p
  have hbound (s : ℝ) (ω : Ω) :
      (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ 2 ≤ g s ω := by
    have h1 : (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ≤
        C₀ + C₁ * ‖u s.toNNReal ω‖ := by
      rw [← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
      exact hB.norm_apply_le hαβ (u s.toNNReal ω)
    have h2 : (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ 2 ≤
        (C₀ + C₁ * ‖u s.toNNReal ω‖) ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h1 2
    have h3 : (C₀ + C₁ * ‖u s.toNNReal ω‖) ^ 2 ≤
        2 * C₀ ^ 2 + 2 * C₁ ^ 2 * ‖u s.toNNReal ω‖ ^ (2 : ℝ) := by
      have hsq : ‖u s.toNNReal ω‖ ^ (2 : ℝ) = ‖u s.toNNReal ω‖ ^ 2 := Real.rpow_two _
      rw [hsq]
      nlinarith [sq_nonneg (C₀ - C₁ * ‖u s.toNNReal ω‖)]
    have h4 := rpow_two_le_one_add_rpow hp (norm_nonneg (u s.toNNReal ω))
    dsimp only [g]
    nlinarith [sq_nonneg C₁]
  obtain ⟨hu_ae, hu_int, _⟩ := process_rpow_integrable_Icc le_rfl (by linarith : 1 ≤ p) hu
  refine integrable_setIntegral_Icc_of_isStronglyProgressiveOn le_rfl hprog
    (fun _ _ _ ↦ sq_nonneg _) ?_ ?_ (Eventually.of_forall fun ω s _ ↦ hbound s ω)
  · filter_upwards [hu_ae] with ω hω
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hω.const_mul _)
  · refine ((integrable_const ((T : ℝ) * (2 * C₀ ^ 2 + 2 * C₁ ^ 2))).add
      (hu_int.const_mul (2 * C₁ ^ 2))).congr ?_
    filter_upwards [hu_ae] with ω hω
    dsimp only [g, Pi.add_apply]
    rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hω.const_mul _),
      setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg T), smul_eq_mul, integral_const_mul]

/-- The cylindrical Hilbert–Schmidt Wiener integral $\int_0^t B(u(s))\,dW(s)$ in $X_\beta$
constructed via `ProbabilityTheory.exists_isCylindricalHSWienerIntegral`. -/
noncomputable def picardWienerIntegral
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α β : Set.Icc a b} (hαβ : α < β) (u : ℝ≥0 → Ω → X.space α) :
    ℝ≥0 → Ω → X.space β := by
  classical
  exact if h : ∃ I : ℝ≥0 → Ω → X.space β,
      IsCylindricalHSWienerIntegral ℱ P W e T
        (fun s ω ↦ (B hαβ (u s ω)).toContinuousLinearMap) I then
    Classical.choose h
  else 0

/-- Specification of `picardWienerIntegral` as a cylindrical Hilbert–Schmidt Wiener integral on
`[0, T]` whenever `2 ≤ p` and `u ∈ Z_{α, T}^p`. -/
theorem isCylindricalHSWienerIntegral_picardWienerIntegral
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q L : ℝ} (hp : 2 ≤ p)
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q L B)
    {α β : Set.Icc a b} (hαβ : α < β) {u : ℝ≥0 → Ω → X.space α}
    (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    IsCylindricalHSWienerIntegral ℱ P W e T
      (fun s ω ↦ (B hαβ (u s ω)).toContinuousLinearMap)
      (picardWienerIntegral ℱ P W e T B hαβ u) := by
  have hu' := hu; rw [isInProcessSpace_def] at hu'; obtain ⟨hu_prog, _, _⟩ := hu'
  have hcont : Continuous
      (fun A : NormedSpace.HilbertSchmidtOperator ℋ (X.space β) ↦ A.toContinuousLinearMap) := by
    refine ((lipschitzWith_iff_norm_sub_le (C := 1)).mpr fun A B ↦ ?_).continuous
    simp only [NNReal.coe_one, one_mul]
    have hsub : A.toContinuousLinearMap - B.toContinuousLinearMap =
        (A - B).toContinuousLinearMap := rfl
    rw [hsub]
    exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ e
      ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e).mp
        (A - B).isHilbertSchmidt_toContinuousLinearMap)).trans
      (NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm (A - B)).ge
  let g_cont : X.space α → ℋ →L[ℝ] X.space β := fun x ↦ (B hαβ x).toContinuousLinearMap
  have hg_cont : Continuous g_cont := hcont.comp (hB.continuous hαβ)
  have hex := exists_isCylindricalHSWienerIntegral hW e T
    (hu_prog.comp_continuous hg_cont)
    (fun s _ ω ↦ TauCeti.HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap (B hαβ (u s ω)))
    (picard_diffusion_integrable hW hp hB hαβ hu).1
    (picard_diffusion_integrable hW hp hB hαβ hu).2
  unfold picardWienerIntegral
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- The Picard integral operator $\mathcal{T}$ mapping `u : ℝ≥0 → Ω → X.space α` to
`u₀ + ∫_0^t f(u(s)) ds + ∫_0^t B(u(s)) dW(s)` in `X.space β` (`α₀ ≤ β`, `α < β`). -/
noncomputable def picardMap
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β) (u : ℝ≥0 → Ω → X.space α)
    (t : ℝ≥0) (ω : Ω) : X.space β :=
  X.embed hα₀ u₀ + driftIntegral f hαβ u t ω + picardWienerIntegral ℱ P W e T B hαβ u t ω

omit [TopologicalSpace.SeparableSpace ℋ] in
/-- Unfolding lemma for `picardMap`. -/
theorem picardMap_def
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0)
    (f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β)
    (B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β))
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β) (u : ℝ≥0 → Ω → X.space α)
    (t : ℝ≥0) (ω : Ω) :
    picardMap ℱ P W e T f B u₀ hα₀ hαβ u t ω =
      X.embed hα₀ u₀ + driftIntegral f hαβ u t ω +
        picardWienerIntegral ℱ P W e T B hαβ u t ω := by
  unfold picardMap
  rfl

/-- Well-definedness of the Picard integral operator $\mathcal{T}$ on $\mathfrak{Z}_T^p$:
if `2 ≤ p` and `u ∈ Z_{α, T}^p`, then `picardMap ℱ P W e T f B u₀ hα₀ hαβ u ∈ Z_{β, T}^p`. -/
theorem picardMap_mem_processSpace
    [∀ α, TopologicalSpace.SeparableSpace (X.space α)]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β) {u : ℝ≥0 → Ω → X.space α}
    (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    IsInProcessSpace ℱ P T p (X.space β) (picardMap ℱ P W e T f B u₀ hα₀ hαβ u) := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hu' := hu; rw [isInProcessSpace_def] at hu'; obtain ⟨hu_prog, _, _⟩ := hu'
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
  have hq_f := hf.q_pos; have hL_f := hf.L_pos
  have hq_B := hB.q_pos; have hL_B := hB.L_pos
  obtain ⟨hu_ae, hu_int, _⟩ := process_rpow_integrable_Icc le_rfl hp1 hu
  have hconst : IsInProcessSpace ℱ P T p (X.space β) (fun _ _ ↦ X.embed hα₀ u₀) :=
    IsInProcessSpace.const ℱ T hp0 (X.embed hα₀ u₀)
  have hdrift : IsInProcessSpace ℱ P T p (X.space β) (driftIntegral f hαβ u) := by
    let Cf₀ : ℝ := ‖f hαβ 0‖
    let Cf₁ : ℝ := Lf / ((β : ℝ) - (α : ℝ)) ^ (1 / q)
    have hCf₀ : 0 ≤ Cf₀ := norm_nonneg _
    have hCf₁ : 0 ≤ Cf₁ := by positivity
    let Mf : ℝ := 2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * processNorm P T p u ^ p
    have hMf_nn : 0 ≤ Mf := by
      have := processNorm_nonneg P T p u
      positivity
    have hf_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ f hαβ (u s ω)) :=
      hu_prog.comp_continuous (hf.continuous hαβ)
    have hdrift_prog : IsStronglyProgressiveOn ℱ T (driftIntegral f hαβ u) := by
      intro t ht
      let m0 : MeasurableSpace (Set.Iic t) := inferInstance
      let mP : MeasurableSpace (Set.Iic t × Ω) := m0.prod (ℱ t)
      let mR : MeasurableSpace ℝ := inferInstance
      let F : (Set.Iic t × Ω) × ℝ → X.space β := fun q ↦
        if q.2 ∈ Set.Icc (0 : ℝ) (q.1.1 : ℝ) then f hαβ (u q.2.toNNReal q.1.2) else 0
      have hF_meas : StronglyMeasurable[mP.prod mR] F := by
        let S : Set ((Set.Iic t × Ω) × ℝ) := {q | q.2 ∈ Set.Icc (0 : ℝ) (q.1.1 : ℝ)}
        have hS : MeasurableSet[mP.prod mR] S := by
          have h1 : MeasurableSet[mP.prod mR] {q : (Set.Iic t × Ω) × ℝ | (0 : ℝ) ≤ q.2} :=
            measurableSet_Ici.preimage (@measurable_snd (Set.Iic t × Ω) ℝ mP mR)
          have h2 : MeasurableSet[mP.prod mR]
              {q : (Set.Iic t × Ω) × ℝ | q.2 ≤ (q.1.1 : ℝ)} :=
            measurableSet_le (@measurable_snd (Set.Iic t × Ω) ℝ mP mR)
              ((measurable_subtype_coe.comp measurable_subtype_coe).comp
                ((@measurable_fst (Set.Iic t) Ω m0 (ℱ t)).comp
                  (@measurable_fst (Set.Iic t × Ω) ℝ mP mR)))
          exact h1.inter h2
        let τ : (Set.Iic t × Ω) × ℝ → Set.Iic t × Ω :=
          fun q ↦ (⟨min q.2.toNNReal t, min_le_right _ _⟩, q.1.2)
        have hτ : @Measurable ((Set.Iic t × Ω) × ℝ) (Set.Iic t × Ω) (mP.prod mR) mP τ := by
          refine Measurable.prodMk ?_
            ((@measurable_snd (Set.Iic t) Ω m0 (ℱ t)).comp
              (@measurable_fst (Set.Iic t × Ω) ℝ mP mR))
          refine Measurable.subtype_mk (Measurable.subtype_mk ?_)
          have hcont_min : Continuous (fun s : ℝ ↦ min (max s 0) (t : ℝ)) :=
            (continuous_id.max continuous_const).min continuous_const
          have heq_min : (fun q : (Set.Iic t × Ω) × ℝ ↦ min (q.2.toNNReal : ℝ) (t : ℝ)) =
              fun q ↦ min (max q.2 0) (t : ℝ) := by
            ext q
            simp [Real.coe_toNNReal']
          convert hcont_min.measurable.comp (@measurable_snd (Set.Iic t × Ω) ℝ mP mR) using 1
          exact heq_min.symm
        have heq : F = S.indicator (fun q ↦ f hαβ (u (τ q).1 q.1.2)) := by
          ext ⟨⟨r, ω⟩, s⟩
          by_cases hq : (⟨⟨r, ω⟩, s⟩ : (Set.Iic t × Ω) × ℝ) ∈ S
          · have hq' : s ∈ Set.Icc (0 : ℝ) (r : ℝ) := hq
            have hmin : min s.toNNReal t = s.toNNReal :=
              min_eq_left ((Real.toNNReal_le_iff_le_coe.mpr hq'.2).trans r.2)
            simp only [F, τ, hq', ↓reduceIte, Set.indicator_of_mem hq, hmin]
          · have hq' : s ∉ Set.Icc (0 : ℝ) (r : ℝ) := hq
            simp only [F, hq', ↓reduceIte, Set.indicator_of_notMem hq]
        rw [heq]
        exact ((hf_prog t ht).comp_measurable hτ).indicator hS
      have hcongr : (fun q : Set.Iic t × Ω ↦ driftIntegral f hαβ u q.1 q.2) =
          fun q : Set.Iic t × Ω ↦ ∫ s in Set.Icc (0 : ℝ) t, F (q, s) := by
        ext ⟨r, ω⟩
        dsimp only [driftIntegral, F]
        rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
        congr 1
        ext s
        by_cases hqr : s ∈ Set.Icc (0 : ℝ) (r : ℝ)
        · have hqt : s ∈ Set.Icc (0 : ℝ) t :=
            ⟨hqr.1, hqr.2.trans (NNReal.coe_le_coe.mpr r.2)⟩
          simp only [Set.indicator_of_mem hqr, Set.indicator_of_mem hqt, hqr, ↓reduceIte]
        · by_cases hqt : s ∈ Set.Icc (0 : ℝ) t
          · simp only [Set.indicator_of_notMem hqr, Set.indicator_of_mem hqt, hqr, ↓reduceIte]
          · simp only [Set.indicator_of_notMem hqr, Set.indicator_of_notMem hqt]
      rw [hcongr]
      exact hF_meas.integral_prod_right
    have hf_ae_p : ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ ‖f hαβ (u s.toNNReal ω)‖ ^ p) (Set.Icc 0 T) := by
      filter_upwards [hu_ae] with ω hω
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ ‖f hαβ (u s.toNNReal ω)‖ ^ p)
          (volume.restrict (Set.Icc 0 T)) := by
        have h1 : AEStronglyMeasurable (fun s : ℝ ↦ f hαβ (u s.toNNReal ω))
            (volume.restrict (Set.Icc 0 T)) :=
          ((hf_prog.stronglyMeasurable_indicator_Icc.comp_measurable
            (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
            (Measure.restrict_le_self (s := Set.Icc (0 : ℝ) T))).congr
            ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
              simp only [Function.comp_apply, id_eq, Set.indicator_of_mem hs])
        exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable h1
      refine ((integrableOn_const (C := 2 ^ (p - 1) * Cf₀ ^ p)
        (hs := measure_Icc_lt_top.ne)).add (hω.const_mul (2 ^ (p - 1) * Cf₁ ^ p))).mono' hsm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact (Real.rpow_le_rpow (norm_nonneg _)
        (hf.norm_apply_le hαβ (u s.toNNReal ω)) hp0.le).trans
        (rpow_linear_bound hp1 hCf₀ hCf₁ (norm_nonneg _))
    have hf_ae_1 : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f hαβ (u s.toNNReal ω)) (Set.Icc 0 T) := by
      filter_upwards [hf_ae_p] with ω hω
      have hsm : AEStronglyMeasurable (fun s : ℝ ↦ f hαβ (u s.toNNReal ω))
          (volume.restrict (Set.Icc 0 T)) :=
        ((hf_prog.stronglyMeasurable_indicator_Icc.comp_measurable
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
          (Measure.restrict_le_self (s := Set.Icc (0 : ℝ) T))).congr
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            simp only [Function.comp_apply, id_eq, Set.indicator_of_mem hs])
      have hmemLp : MemLp (fun s : ℝ ↦ f hαβ (u s.toNNReal ω)) (ENNReal.ofReal p)
          (volume.restrict (Set.Icc 0 T)) :=
        (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.ofReal_ne_top).mp
          (by rwa [ENNReal.toReal_ofReal hp0.le])
      have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
      have _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
        ⟨by simp [Real.volume_Icc]⟩
      exact memLp_one_iff_integrable.mp (hmemLp.mono_exponent hp_ge1)
    have hdrift_t (t : ℝ≥0) (ht : t ≤ T) :
        MemLp (driftIntegral f hαβ u t) (ENNReal.ofReal p) P ∧
          ∫ ω, ‖driftIntegral f hαβ u t ω‖ ^ p ∂P ≤ (t : ℝ) ^ p * Mf := by
      have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
      have hsm : AEStronglyMeasurable (driftIntegral f hαβ u t) P :=
        ((hf_prog.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).aestronglyMeasurable
      have hdom : Integrable (fun ω ↦ (t : ℝ) ^ (p - 1) *
          ((t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
            (2 ^ (p - 1) * Cf₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p)) P :=
        ((integrable_const _).add
          ((process_rpow_integrable_Icc ht hp1 hu).2.1.const_mul _)).const_mul _
      have hint_p : Integrable (fun ω ↦ ‖driftIntegral f hαβ u t ω‖ ^ p) P := by
        refine hdom.mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hsm) ?_
        filter_upwards [hf_ae_1, hf_ae_p, (process_rpow_integrable_Icc ht hp1 hu).1]
          with ω h1ω hpω huω
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        have hstep1 := norm_bochner_integral_Icc_rpow_le t.2 hp1
          (h1ω.mono_set hsub_t) (hpω.mono_set hsub_t)
        have hstep2 : ∫ s in Set.Icc (0 : ℝ) t, ‖f hαβ (u s.toNNReal ω)‖ ^ p ≤
            (t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
              (2 ^ (p - 1) * Cf₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p := by
          calc ∫ s in Set.Icc (0 : ℝ) t, ‖f hαβ (u s.toNNReal ω)‖ ^ p
              ≤ ∫ s in Set.Icc (0 : ℝ) t,
                  (2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * ‖u s.toNNReal ω‖ ^ p) :=
                setIntegral_mono_on (hpω.mono_set hsub_t)
                  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (huω.const_mul _))
                  measurableSet_Icc fun s _ ↦
                    (Real.rpow_le_rpow (norm_nonneg _)
                      (hf.norm_apply_le hαβ (u s.toNNReal ω)) hp0.le).trans
                      (rpow_linear_bound hp1 hCf₀ hCf₁ (norm_nonneg _))
            _ = (t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                  (2 ^ (p - 1) * Cf₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p := by
                rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
                  (huω.const_mul _), setIntegral_const, Measure.real, Real.volume_Icc,
                  sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg t), smul_eq_mul,
                  integral_const_mul]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg t.2 _))
      have hmem := (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.ofReal_ne_top).mp
        (by simpa only [ENNReal.toReal_ofReal hp0.le] using hint_p)
      refine ⟨hmem, ?_⟩
      calc ∫ ω, ‖driftIntegral f hαβ u t ω‖ ^ p ∂P
          ≤ ∫ ω, (t : ℝ) ^ (p - 1) *
              ((t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                (2 ^ (p - 1) * Cf₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) ∂P := by
            refine integral_mono_ae hint_p hdom ?_
            filter_upwards [hf_ae_1, hf_ae_p, (process_rpow_integrable_Icc ht hp1 hu).1]
              with ω h1ω hpω huω
            have hstep1 := norm_bochner_integral_Icc_rpow_le t.2 hp1
              (h1ω.mono_set hsub_t) (hpω.mono_set hsub_t)
            have hstep2 : ∫ s in Set.Icc (0 : ℝ) t, ‖f hαβ (u s.toNNReal ω)‖ ^ p ≤
                (t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                  (2 ^ (p - 1) * Cf₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p := by
              calc ∫ s in Set.Icc (0 : ℝ) t, ‖f hαβ (u s.toNNReal ω)‖ ^ p
                  ≤ ∫ s in Set.Icc (0 : ℝ) t,
                      (2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * ‖u s.toNNReal ω‖ ^ p) :=
                    setIntegral_mono_on (hpω.mono_set hsub_t)
                      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (huω.const_mul _))
                      measurableSet_Icc fun s _ ↦
                        (Real.rpow_le_rpow (norm_nonneg _)
                          (hf.norm_apply_le hαβ (u s.toNNReal ω)) hp0.le).trans
                          (rpow_linear_bound hp1 hCf₀ hCf₁ (norm_nonneg _))
                _ = (t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                      (2 ^ (p - 1) * Cf₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p := by
                    rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
                      (huω.const_mul _), setIntegral_const, Measure.real, Real.volume_Icc,
                      sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg t), smul_eq_mul,
                      integral_const_mul]
            exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg t.2 _))
        _ = (t : ℝ) ^ (p - 1) *
              ((t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                (2 ^ (p - 1) * Cf₁ ^ p) *
                  ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) ∂P) := by
            rw [integral_const_mul, integral_add (integrable_const _)
              ((process_rpow_integrable_Icc ht hp1 hu).2.1.const_mul _),
              integral_const, probReal_univ, one_smul, integral_const_mul]
        _ ≤ (t : ℝ) ^ (p - 1) *
              ((t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                (2 ^ (p - 1) * Cf₁ ^ p) * ((t : ℝ) * processNorm P T p u ^ p)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg t.2 _)
            gcongr
            exact (process_rpow_integrable_Icc ht hp1 hu).2.2
        _ = (t : ℝ) ^ p * Mf := by
            have htp : (t : ℝ) ^ (p - 1) * (t : ℝ) = (t : ℝ) ^ p := by
              rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht_pos
              · rw [← ht0, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul,
                  Real.zero_rpow hp0.ne']
              · have h1 : (t : ℝ) ^ (p - 1) * (t : ℝ) ^ (1 : ℝ) = (t : ℝ) ^ (p - 1 + 1) :=
                  (Real.rpow_add ht_pos (p - 1) 1).symm
                rw [Real.rpow_one] at h1
                rw [h1]
                congr 1
                ring
            dsimp only [Mf]
            calc (t : ℝ) ^ (p - 1) *
                    ((t : ℝ) * (2 ^ (p - 1) * Cf₀ ^ p) +
                      (2 ^ (p - 1) * Cf₁ ^ p) * ((t : ℝ) * processNorm P T p u ^ p))
                = ((t : ℝ) ^ (p - 1) * (t : ℝ)) *
                    (2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * processNorm P T p u ^ p) := by
                  ring
              _ = (t : ℝ) ^ p *
                    (2 ^ (p - 1) * Cf₀ ^ p + 2 ^ (p - 1) * Cf₁ ^ p * processNorm P T p u ^ p) := by
                  rw [htp]
    refine (isInProcessSpace_def _ _ _ _ _).mpr
      ⟨hdrift_prog, fun t ht ↦ (hdrift_t t ht).1, ⟨((T : ℝ) ^ p * Mf) ^ (1 / p), ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) ?_
      (one_div_nonneg.mpr hp0.le)
    exact (hdrift_t t ht).2.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow t.2 (NNReal.coe_le_coe.mpr ht) hp0.le) hMf_nn)
  have hwiener : IsInProcessSpace ℱ P T p (X.space β)
      (picardWienerIntegral ℱ P W e T B hαβ u) := by
    let hI := isCylindricalHSWienerIntegral_picardWienerIntegral hW e T hp hB hαβ hu
    let CB₀ : ℝ := ‖B hαβ 0‖
    let CB₁ : ℝ := LB / ((β : ℝ) - (α : ℝ)) ^ (1 / q)
    have hCB₀ : 0 ≤ CB₀ := norm_nonneg _
    have hCB₁ : 0 ≤ CB₁ := by positivity
    let MB : ℝ := 2 ^ (p - 1) * CB₀ ^ p + 2 ^ (p - 1) * CB₁ ^ p * processNorm P T p u ^ p
    have hMB_nn : 0 ≤ MB := by
      have := processNorm_nonneg P T p u
      positivity
    have hB_ae_p : ∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p)
        (Set.Icc 0 T) := by
      filter_upwards [hu_ae] with ω hω
      have hsm : AEStronglyMeasurable
          (fun s : ℝ ↦ (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p)
          (volume.restrict (Set.Icc 0 T)) := by
        have heq_hs : (fun s : ℝ ↦
            (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) =
            fun s : ℝ ↦ ‖B hαβ (u s.toNNReal ω)‖ ^ p := by
          ext s; rw [NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
        rw [heq_hs]
        have h1 : AEStronglyMeasurable (fun s : ℝ ↦ B hαβ (u s.toNNReal ω))
            (volume.restrict (Set.Icc 0 T)) :=
          (((hu_prog.comp_continuous (hB.continuous hαβ)).stronglyMeasurable_indicator_Icc
            ).comp_measurable
            (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mono_measure
            Measure.restrict_le_self |>.congr
            ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
              dsimp only [Function.comp_apply, id_eq]
              exact Set.indicator_of_mem hs (fun s : ℝ ↦ B hαβ (u s.toNNReal ω)))
        exact (continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable h1
      refine ((integrableOn_const (C := 2 ^ (p - 1) * CB₀ ^ p)
        (hs := measure_Icc_lt_top.ne)).add (hω.const_mul (2 ^ (p - 1) * CB₁ ^ p))).mono' hsm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [Real.norm_of_nonneg
        (Real.rpow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p)]
      have hBnorm : (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ≤
          CB₀ + CB₁ * ‖u s.toNNReal ω‖ := by
        rw [← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
        exact hB.norm_apply_le hαβ (u s.toNNReal ω)
      exact (Real.rpow_le_rpow (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        hBnorm hp0.le).trans (rpow_linear_bound hp1 hCB₀ hCB₁ (norm_nonneg _))
    have hwiener_t (t : ℝ≥0) (ht : t ≤ T) :
        MemLp (picardWienerIntegral ℱ P W e T B hαβ u t) (ENNReal.ofReal p) P ∧
          ∫ ω, ‖picardWienerIntegral ℱ P W e T B hαβ u t ω‖ ^ p ∂P ≤
            (p * (p - 1) / 2) ^ (p / 2) * (T : ℝ) ^ (p / 2) * MB := by
      have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
        Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
      have hdom : Integrable (fun ω ↦
          (t : ℝ) * (2 ^ (p - 1) * CB₀ ^ p) +
            (2 ^ (p - 1) * CB₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) P :=
        (integrable_const _).add ((process_rpow_integrable_Icc ht hp1 hu).2.1.const_mul _)
      have hsm_int : AEStronglyMeasurable
          (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
            (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) P := by
        have hprog_p : IsStronglyProgressiveOn ℱ T
            (fun s ω ↦ (B hαβ (u s ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) := by
          have heq : (fun s ω ↦
              (B hαβ (u s ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) =
              fun s ω ↦ ‖B hαβ (u s ω)‖ ^ p := by
            ext s ω
            rw [NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
          rw [heq]
          exact hu_prog.comp_continuous ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).comp
            (hB.continuous hαβ))
        exact ((hprog_p.stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)).aestronglyMeasurable
      have hB_int_p : Integrable
          (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
            (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) P := by
        refine hdom.mono' hsm_int ?_
        filter_upwards [hB_ae_p, (process_rpow_integrable_Icc ht hp1 hu).1] with ω hBω huω
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) p)]
        calc ∫ s in Set.Icc (0 : ℝ) t,
              (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p
            ≤ ∫ s in Set.Icc (0 : ℝ) t,
                (2 ^ (p - 1) * CB₀ ^ p + 2 ^ (p - 1) * CB₁ ^ p * ‖u s.toNNReal ω‖ ^ p) :=
              setIntegral_mono_on (hBω.mono_set hsub_t)
                ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (huω.const_mul _))
                measurableSet_Icc fun s _ ↦ by
                  have hBnorm :
                      (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ≤
                        CB₀ + CB₁ * ‖u s.toNNReal ω‖ := by
                    rw [← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
                    exact hB.norm_apply_le hαβ (u s.toNNReal ω)
                  exact (Real.rpow_le_rpow (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                    hBnorm hp0.le).trans (rpow_linear_bound hp1 hCB₀ hCB₁ (norm_nonneg _))
          _ = (t : ℝ) * (2 ^ (p - 1) * CB₀ ^ p) +
                (2 ^ (p - 1) * CB₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p := by
              rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
                (huω.const_mul _), setIntegral_const, Measure.real, Real.volume_Icc,
                sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg t), smul_eq_mul,
                integral_const_mul]
      have hbdg := hI.memLp_and_integral_norm_rpow_le hW ht hp
        (hB_ae_p.mono fun _ hω ↦ hω.mono_set hsub_t) hB_int_p
      refine ⟨hbdg.1, ?_⟩
      have hinner : ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) ∂P ≤
            (t : ℝ) * MB := by
        calc ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
              (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) ∂P
            ≤ ∫ ω, ((t : ℝ) * (2 ^ (p - 1) * CB₀ ^ p) +
                (2 ^ (p - 1) * CB₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) ∂P := by
              refine integral_mono_ae hB_int_p hdom ?_
              filter_upwards [hB_ae_p, (process_rpow_integrable_Icc ht hp1 hu).1] with ω hBω huω
              calc ∫ s in Set.Icc (0 : ℝ) t,
                    (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p
                  ≤ ∫ s in Set.Icc (0 : ℝ) t,
                      (2 ^ (p - 1) * CB₀ ^ p + 2 ^ (p - 1) * CB₁ ^ p * ‖u s.toNNReal ω‖ ^ p) :=
                    setIntegral_mono_on (hBω.mono_set hsub_t)
                      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (huω.const_mul _))
                      measurableSet_Icc fun s _ ↦ by
                        have hBnorm :
                            (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ≤
                              CB₀ + CB₁ * ‖u s.toNNReal ω‖ := by
                          rw [← NormedSpace.HilbertSchmidtOperator.norm_eq_hilbertSchmidtNorm]
                          exact hB.norm_apply_le hαβ (u s.toNNReal ω)
                        exact (Real.rpow_le_rpow (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                          hBnorm hp0.le).trans (rpow_linear_bound hp1 hCB₀ hCB₁ (norm_nonneg _))
                _ = (t : ℝ) * (2 ^ (p - 1) * CB₀ ^ p) +
                      (2 ^ (p - 1) * CB₁ ^ p) * ∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p := by
                    rw [integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
                      (huω.const_mul _), setIntegral_const, Measure.real, Real.volume_Icc,
                      sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg t), smul_eq_mul,
                      integral_const_mul]
          _ = (t : ℝ) * (2 ^ (p - 1) * CB₀ ^ p) +
                (2 ^ (p - 1) * CB₁ ^ p) *
                  ∫ ω, (∫ s in Set.Icc (0 : ℝ) t, ‖u s.toNNReal ω‖ ^ p) ∂P := by
              rw [integral_add (integrable_const _)
                ((process_rpow_integrable_Icc ht hp1 hu).2.1.const_mul _),
                integral_const, probReal_univ, one_smul, integral_const_mul]
          _ ≤ (t : ℝ) * (2 ^ (p - 1) * CB₀ ^ p) +
                (2 ^ (p - 1) * CB₁ ^ p) * ((t : ℝ) * processNorm P T p u ^ p) := by
              gcongr
              exact (process_rpow_integrable_Icc ht hp1 hu).2.2
          _ = (t : ℝ) * MB := by
              dsimp only [MB]; ring
      have hc_nn : 0 ≤ (p * (p - 1) / 2) ^ (p / 2) := by positivity
      have htp2 : (t : ℝ) ^ (p / 2 - 1) * (t : ℝ) = (t : ℝ) ^ (p / 2) := by
        rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht_pos
        · rw [← ht0, mul_zero, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
        · have h1 : (t : ℝ) ^ (p / 2 - 1) * (t : ℝ) ^ (1 : ℝ) = (t : ℝ) ^ (p / 2 - 1 + 1) :=
            (Real.rpow_add ht_pos (p / 2 - 1) 1).symm
          rw [Real.rpow_one] at h1
          rw [h1]
          congr 1
          ring
      calc ∫ ω, ‖picardWienerIntegral ℱ P W e T B hαβ u t ω‖ ^ p ∂P
          ≤ (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) *
              ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
                (B hαβ (u s.toNNReal ω)).toContinuousLinearMap.hilbertSchmidtNorm ^ p) ∂P := hbdg.2
        _ ≤ (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2 - 1) * ((t : ℝ) * MB) := by
            gcongr
        _ = (p * (p - 1) / 2) ^ (p / 2) * (t : ℝ) ^ (p / 2) * MB := by
            rw [← mul_assoc, mul_assoc ((p * (p - 1) / 2) ^ (p / 2)), htp2]
        _ ≤ (p * (p - 1) / 2) ^ (p / 2) * (T : ℝ) ^ (p / 2) * MB := by
            have : (t : ℝ) ^ (p / 2) ≤ (T : ℝ) ^ (p / 2) :=
              Real.rpow_le_rpow t.2 (NNReal.coe_le_coe.mpr ht) (by linarith)
            gcongr
    refine (isInProcessSpace_def _ _ _ _ _).mpr ⟨hI.hasContinuousSupMoment.isStronglyProgressiveOn,
      fun t ht ↦ (hwiener_t t ht).1,
      ⟨((p * (p - 1) / 2) ^ (p / 2) * (T : ℝ) ^ (p / 2) * MB) ^ (1 / p), ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (hwiener_t t ht).2 (one_div_nonneg.mpr hp0.le)
  exact IsInProcessSpace.add hp1 (IsInProcessSpace.add hp1 hconst hdrift) hwiener

end PicardOperator

end Papers.arxiv_2107_11875

end

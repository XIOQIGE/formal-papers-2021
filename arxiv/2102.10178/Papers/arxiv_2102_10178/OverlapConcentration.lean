module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.GaussianSK
public import Papers.arxiv_2102_10178.OverlapFixedPoint

import Papers.arxiv_2102_10178.HierarchicalMagTAP

/-!
# Overlap Concentration for the High-Temperature SK Model ($t < \log 2$)

High-temperature concentration of the empirical Sherrington–Kirkpatrick (SK) overlap
$q_N = N^{-1} \sum_{k=1}^N m_k^2$ and its single-site cavity version $q_N^{(i)}$ around the
unique TAP overlap fixed point $q(t, h)$ (`Papers.arxiv_2102_10178.skTapOverlap t h`) in $L^2$ and
$L^p$ ($p \ge 2$) for $0 \le t < \log 2$, via Fubini Gaussian cavity-field identities and a
Lipschitz contraction argument.

## Main declarations

- **Fubini Gaussian expectation identities for cavity fields**:
  `Papers.arxiv_2102_10178.integral_tanh_sq_cavity_eq_skTapOverlapFn`,
  `Papers.arxiv_2102_10178.integral_tanh_sq_cavity_pair_eq_skTapOverlapFn_sq`.
- **Overlap concentration in $L^2$ (`prop:concentration`, `eq:concentration`)**:
  `Papers.arxiv_2102_10178.skOverlapMean_sub_skTapOverlap_sq_integral_le`,
  `Papers.arxiv_2102_10178.skOverlapMean_sub_fixedPt_sq_integral_le`,
  `Papers.arxiv_2102_10178.skOverlapMean_sub_skTapOverlap_sq_integral_le_of_hasLaw`.
- **Overlap concentration in $L^p$ (`eq:concentrationLp`)**:
  `Papers.arxiv_2102_10178.skOverlapMean_sub_skTapOverlap_rpow_integral_le`,
  `Papers.arxiv_2102_10178.skOverlapMean_sub_fixedPt_rpow_integral_le`,
  `Papers.arxiv_2102_10178.skOverlapMean_sub_skTapOverlap_rpow_integral_le_of_hasLaw`,
  `Papers.arxiv_2102_10178.skOverlapMeanOff_singleton_sub_skTapOverlap_rpow_integral_le`.

## Source correspondence

In `main.tex`:
- Section 1 (`prop:concentration`, `eq:concentration`, lines 203–206):
  `skOverlapMean_sub_skTapOverlap_sq_integral_le`,
  `skOverlapMean_sub_fixedPt_sq_integral_le`,
  `skOverlapMean_sub_skTapOverlap_sq_integral_le_of_hasLaw`.
- Section 6 (`sec:conc`, lines 754–829, `eq:concentrationLp`):
  `integral_tanh_sq_cavity_eq_skTapOverlapFn`,
  `integral_tanh_sq_cavity_pair_eq_skTapOverlapFn_sq`,
  `skOverlapMean_sub_skTapOverlap_rpow_integral_le`,
  `skOverlapMean_sub_fixedPt_rpow_integral_le`,
  `skOverlapMean_sub_skTapOverlap_rpow_integral_le_of_hasLaw`,
  `skOverlapMeanOff_singleton_sub_skTapOverlap_rpow_integral_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section BasicHelpers

private noncomputable abbrev skUnif {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) :
    Fin N → Fin N → ℝ :=
  skScaledMatrix (fun _ ↦ t) w

private noncomputable abbrev skMag0 {N : ℕ} (t h : ℝ) (B : Finset (Fin N))
    (w : SKBond N → ℝ) (k : Fin N) : ℝ :=
  skMag (skUnif t w) h ∅ B (fun _ ↦ true) k

private noncomputable abbrev skOv {N : ℕ} (t h : ℝ) (w : SKBond N → ℝ) : ℝ :=
  skOverlapMean (skUnif t w) h

private noncomputable abbrev skOvOff {N : ℕ} (t h : ℝ) (B : Finset (Fin N))
    (w : SKBond N → ℝ) : ℝ :=
  skOverlapMeanOff (skUnif t w) h B

private noncomputable abbrev skCav {N : ℕ} (t h : ℝ) (B : Finset (Fin N))
    (τ : Fin N → Bool) (a : Fin N) (w : SKBond N → ℝ) : ℝ :=
  h + ∑ r ∈ Finset.univ \ B, skUnif t w a r * skMag (skUnif t w) h ∅ B τ r

private lemma skUnif_entry {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) {a r : Fin N} (hra : r ≠ a) :
    skUnif t w a r = √(t / N) * w (skBondOfNe hra) := by
  rw [skUnif, skScaledMatrix_def, skSymMatrix_skBondOfNe _ hra]

private lemma integrable_of_cont_bd {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma integrable_fun_add_oc {N : ℕ} {f g : (SKBond N → ℝ) → ℝ}
    (hf : Integrable f (skStdMeasure N)) (hg : Integrable g (skStdMeasure N)) :
    Integrable (fun w ↦ f w + g w) (skStdMeasure N) := hf.add hg

private lemma integrable_fun_sub_oc {N : ℕ} {f g : (SKBond N → ℝ) → ℝ}
    (hf : Integrable f (skStdMeasure N)) (hg : Integrable g (skStdMeasure N)) :
    Integrable (fun w ↦ f w - g w) (skStdMeasure N) := hf.sub hg

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩).le

private lemma abs_tanh_sub_tanh_le_oc (x y : ℝ) :
    |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hlt {a b : ℝ} (hab : a < b) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh
      (fun z ↦ 1 / Real.cosh z ^ 2) hab Real.continuous_tanh.continuousOn
      (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hcosh : 1 ≤ Real.cosh c ^ 2 := by nlinarith [Real.one_le_cosh c]
    have hslope_nn : 0 ≤ 1 / Real.cosh c ^ 2 := by positivity
    have hslope_le : 1 / Real.cosh c ^ 2 ≤ 1 := div_le_one_of_le₀ hcosh (by positivity)
    rw [abs_sub_comm (Real.tanh a) (Real.tanh b), abs_sub_comm a b, abs_of_pos hba]
    have hdiff : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ hba.ne']
    rw [hdiff, abs_mul, abs_of_nonneg hslope_nn, abs_of_pos hba]
    exact mul_le_of_le_one_left hba.le hslope_le
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt hxy
  · simp
  · rw [abs_sub_comm (Real.tanh x) (Real.tanh y), abs_sub_comm x y]
    exact hlt hyx

private lemma abs_sq_le_one {x : ℝ} (hx : |x| ≤ 1) : |x ^ 2| ≤ 1 := by
  rw [abs_pow]; nlinarith [abs_nonneg x]

private lemma abs_sq_sub_sq_le_two_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a ^ 2 - b ^ 2| ≤ 2 * |a - b| := by
  have hadd : |a + b| ≤ 2 := (abs_add_le a b).trans (by linarith)
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hadd (abs_nonneg _)

private lemma abs_tanh_sq_sub_tanh_sq_le (a b : ℝ) :
    |Real.tanh a ^ 2 - Real.tanh b ^ 2| ≤ 2 * |a - b| :=
  (abs_sq_sub_sq_le_two_mul (abs_tanh_le_one a) (abs_tanh_le_one b)).trans
    (mul_le_mul_of_nonneg_left (abs_tanh_sub_tanh_le_oc a b) zero_le_two)

private lemma abs_prod_sub_prod_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : |a₁| ≤ 1) (hb₂ : |b₂| ≤ 1) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 := mul_le_of_le_one_left (abs_nonneg (b₁ - b₂)) ha₁
  have h2 := mul_le_of_le_one_right (abs_nonneg (a₁ - a₂)) hb₂
  calc |a₁ * b₁ - a₂ * b₂| = |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂| := by ring_nf
    _ ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
        simpa [abs_mul] using abs_add_le (a₁ * (b₁ - b₂)) ((a₁ - a₂) * b₂)
    _ ≤ |a₁ - a₂| + |b₁ - b₂| := by linarith

private lemma continuous_skUnif_entry {N : ℕ} (t : ℝ) (a r : Fin N) :
    Continuous (fun w : SKBond N → ℝ ↦ skUnif t w a r) :=
  (continuous_apply r).comp ((continuous_apply a).comp (continuous_skScaledMatrix (fun _ ↦ t)))

private lemma continuous_skMag_scaled {N : ℕ} (t h : ℝ) (A B : Finset (Fin N))
    (τ : Fin N → Bool) (k : Fin N) :
    Continuous (fun w : SKBond N → ℝ ↦ skMag (skUnif t w) h A B τ k) :=
  (contDiff_skMag (n := 0) h A B τ k).continuous.comp (continuous_skScaledMatrix _)

private lemma continuous_skOverlapMeanOff {N : ℕ} (h : ℝ) (B : Finset (Fin N)) :
    Continuous (fun g : Fin N → Fin N → ℝ ↦ skOverlapMeanOff g h B) := by
  classical
  simp_rw [funext fun g ↦ skOverlapMeanOff_def g h B]
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
  by_cases hk : k ∈ B
  · simp only [hk, ↓reduceIte]; exact continuous_const
  · simp only [hk, ↓reduceIte]
    exact (contDiff_skMag (n := 0) h ∅ B (fun _ ↦ true) k).continuous.pow 2

private lemma continuous_skOverlapMean {N : ℕ} (h : ℝ) :
    Continuous (fun g : Fin N → Fin N → ℝ ↦ skOverlapMean g h) := by
  simp_rw [← skOverlapMeanOff_empty]; exact continuous_skOverlapMeanOff h ∅

private lemma continuous_skOvOff {N : ℕ} (t h : ℝ) (B : Finset (Fin N)) :
    Continuous (skOvOff t h B : (SKBond N → ℝ) → ℝ) :=
  (continuous_skOverlapMeanOff h B).comp (continuous_skScaledMatrix _)

private lemma continuous_skCav {N : ℕ} (t h : ℝ) (B : Finset (Fin N))
    (τ : Fin N → Bool) (a : Fin N) : Continuous (skCav t h B τ a : (SKBond N → ℝ) → ℝ) :=
  continuous_const.add (continuous_finsetSum _ fun r _ ↦
    (continuous_skUnif_entry t a r).mul (continuous_skMag_scaled t h ∅ B τ r))

private lemma abs_skOvOff_le_one {N : ℕ} (t h : ℝ) (B : Finset (Fin N)) (w : SKBond N → ℝ) :
    |skOvOff t h B w| ≤ 1 := by
  have hm := skOverlapMeanOff_mem_Icc (skUnif t w) h B; rw [abs_of_nonneg hm.1]; exact hm.2

private lemma abs_skTapOverlapFn_le_one (t h x : ℝ) : |skTapOverlapFn t h x| ≤ 1 := by
  rw [abs_of_nonneg (skTapOverlapFn_nonneg t h x)]; exact skTapOverlapFn_le_one t h x

private lemma integrable_sub_abs_bd {N : ℕ} {f₁ f₂ : (SKBond N → ℝ) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hb₁ : ∀ w, |f₁ w| ≤ 1) (hb₂ : ∀ w, |f₂ w| ≤ 1) :
    Integrable (fun w ↦ |f₁ w - f₂ w|) (skStdMeasure N) :=
  integrable_of_cont_bd (hf₁.sub hf₂).abs (M := 2) fun w ↦ by
    rw [abs_of_nonneg (abs_nonneg _)]
    have h1 := abs_le.mp (hb₁ w); have h2 := abs_le.mp (hb₂ w)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrable_mul_bd {N : ℕ} {f₁ f₂ : (SKBond N → ℝ) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hb₁ : ∀ w, |f₁ w| ≤ 1) (hb₂ : ∀ w, |f₂ w| ≤ 1) :
    Integrable (fun w ↦ f₁ w * f₂ w) (skStdMeasure N) :=
  integrable_of_cont_bd (hf₁.mul hf₂) (M := 1) fun w ↦ by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb₂ w)).trans (hb₁ w)

private lemma continuous_skOv {N : ℕ} (t h : ℝ) : Continuous (skOv t h : (SKBond N → ℝ) → ℝ) :=
  (continuous_skOverlapMean h).comp (continuous_skScaledMatrix (fun _ ↦ t))

private lemma integrable_skMag_sq_mul {N : ℕ} (t h : ℝ) (k l : Fin N) :
    Integrable (fun w ↦ skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2) (skStdMeasure N) :=
  integrable_mul_bd ((continuous_skMag_scaled t h ∅ ∅ (fun _ ↦ true) k).pow 2)
    ((continuous_skMag_scaled t h ∅ ∅ (fun _ ↦ true) l).pow 2)
    (fun _ ↦ abs_sq_le_one (abs_skMag_le_one _ h ∅ ∅ _ k))
    (fun _ ↦ abs_sq_le_one (abs_skMag_le_one _ h ∅ ∅ _ l))

private lemma integrable_skTapOverlapFn_off {N : ℕ} (t h : ℝ) (B : Finset (Fin N)) :
    Integrable (fun w ↦ skTapOverlapFn t h (skOvOff t h B w)) (skStdMeasure N) :=
  integrable_of_cont_bd ((continuous_skTapOverlapFn t h).comp (continuous_skOvOff t h B))
    (M := 1) fun _ ↦ abs_skTapOverlapFn_le_one t h _

private lemma integrable_skTapOverlapFn_off_sq {N : ℕ} (t h : ℝ) (B : Finset (Fin N)) :
    Integrable (fun w ↦ skTapOverlapFn t h (skOvOff t h B w) ^ 2) (skStdMeasure N) :=
  integrable_of_cont_bd (((continuous_skTapOverlapFn t h).comp (continuous_skOvOff t h B)).pow 2)
    (M := 1) fun _ ↦ abs_sq_le_one (abs_skTapOverlapFn_le_one t h _)

private lemma integral_abs_le_sqrt_of_sq_le {N : ℕ} {X : (SKBond N → ℝ) → ℝ} (hX : Continuous X)
    {B : ℝ} (hsq : ∫ w, (X w) ^ 2 ∂skStdMeasure N ≤ B)
    (hX2 : Integrable (fun w ↦ (X w) ^ 2) (skStdMeasure N)) :
    ∫ w, |X w| ∂skStdMeasure N ≤ √B := by
  have hX1 : Integrable (fun w ↦ |X w|) (skStdMeasure N) :=
    (integrable_fun_add_oc (integrable_const (1 : ℝ)) hX2).mono'
      hX.abs.measurable.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        nlinarith [sq_abs (X w), sq_nonneg (|X w| - 1)])
  let m : ℝ := ∫ w, |X w| ∂skStdMeasure N
  have hnonneg : 0 ≤ ∫ w, (|X w| - m) ^ 2 ∂skStdMeasure N := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun w ↦ (|X w| - m) ^ 2) = fun w ↦ (X w) ^ 2 - 2 * m * |X w| + m ^ 2 :=
    funext fun w ↦ by rw [← sq_abs (X w)]; ring
  rw [heq, integral_add (integrable_fun_sub_oc hX2 (hX1.const_mul (2 * m)))
      (integrable_const (m ^ 2)), integral_sub hX2 (hX1.const_mul (2 * m)), integral_const_mul,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  have hm_sq : m ^ 2 ≤ B := by
    change 0 ≤ ∫ w, (X w) ^ 2 ∂skStdMeasure N - 2 * m * m + m ^ 2 at hnonneg; linarith
  exact Real.le_sqrt_of_sq_le hm_sq

private lemma integral_abs_sub_le_sqrt_div {N : ℕ} {f₁ f₂ : (SKBond N → ℝ) → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hb₁ : ∀ w, |f₁ w| ≤ 1) (hb₂ : ∀ w, |f₂ w| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hsq : ∫ w, (f₁ w - f₂ w) ^ 2 ∂skStdMeasure N ≤ C / (N : ℝ)) :
    ∫ w, |f₁ w - f₂ w| ∂skStdMeasure N ≤ √C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  have h2_int : Integrable (fun w ↦ (f₁ w - f₂ w) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd ((hf₁.sub hf₂).pow 2) (M := 4) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := abs_le.mp (hb₁ w); have h2 := abs_le.mp (hb₂ w); nlinarith
  have h := integral_abs_le_sqrt_of_sq_le (hf₁.sub hf₂) hsq h2_int
  rwa [Real.sqrt_div hC, Real.sqrt_eq_rpow (N : ℝ)] at h

private lemma integral_prod_sub_prod_abs_le {N : ℕ} {a₁ b₁ a₂ b₂ : (SKBond N → ℝ) → ℝ}
    (ha₁ : Continuous a₁) (hb₁ : Continuous b₁) (ha₂ : Continuous a₂) (hb₂ : Continuous b₂)
    (ha₁b : ∀ w, |a₁ w| ≤ 1) (hb₁b : ∀ w, |b₁ w| ≤ 1)
    (ha₂b : ∀ w, |a₂ w| ≤ 1) (hb₂b : ∀ w, |b₂ w| ≤ 1) {B₁ B₂ : ℝ}
    (hA : ∫ w, |a₁ w - a₂ w| ∂skStdMeasure N ≤ B₁)
    (hB : ∫ w, |b₁ w - b₂ w| ∂skStdMeasure N ≤ B₂) :
    |∫ w, a₁ w * b₁ w ∂skStdMeasure N - ∫ w, a₂ w * b₂ w ∂skStdMeasure N| ≤ B₁ + B₂ := by
  have hi₁ := integrable_mul_bd ha₁ hb₁ ha₁b hb₁b
  have hi₂ := integrable_mul_bd ha₂ hb₂ ha₂b hb₂b
  have hd₁ := integrable_sub_abs_bd ha₁ ha₂ ha₁b ha₂b
  have hd₂ := integrable_sub_abs_bd hb₁ hb₂ hb₁b hb₂b
  rw [← integral_sub hi₁ hi₂]
  have hm := integral_mono (hi₁.sub hi₂).abs (integrable_fun_add_oc hd₁ hd₂) fun w ↦
    abs_prod_sub_prod_le (ha₁b w) (hb₂b w)
  rw [integral_add hd₁ hd₂] at hm
  exact (abs_integral_le_integral_abs.trans hm).trans (add_le_add hA hB)

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])

private lemma one_div_rpow_le_one_div_rpow {N : ℕ} (hN : 0 < N) {α β : ℝ} (hαβ : α ≤ β) :
    1 / (N : ℝ) ^ β ≤ 1 / (N : ℝ) ^ α :=
  one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) α)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hαβ)

end BasicHelpers

section FubiniCavityIdentities

private lemma skReducedHam_empty_eq_of_eqOn {N : ℕ} {g₁ g₂ : Fin N → Fin N → ℝ}
    {B : Finset (Fin N)} (h_eq : ∀ a b, a ∉ B → b ∉ B → g₁ a b = g₂ a b)
    (h : ℝ) (σ : Fin N → Bool) :
    skReducedHam g₁ h ∅ B σ = skReducedHam g₂ h ∅ B σ := by
  simp only [skReducedHam_def, empty_union]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hc : a < b ∧ a ∉ B ∧ b ∉ B
  · rw [ite_eq_left hc, ite_eq_left hc, h_eq a b hc.2.1 hc.2.2]
  · rw [ite_eq_right hc, ite_eq_right hc]

private lemma skMag_empty_eq_of_eqOn {N : ℕ} {g₁ g₂ : Fin N → Fin N → ℝ}
    {B : Finset (Fin N)} (h_eq : ∀ a b, a ∉ B → b ∉ B → g₁ a b = g₂ a b)
    (h : ℝ) (τ : Fin N → Bool) (r : Fin N) :
    skMag g₁ h ∅ B τ r = skMag g₂ h ∅ B τ r := by
  simp only [skMag_def, skExpect_def, skPartition_def, skWeight_def,
    skReducedHam_empty_eq_of_eqOn h_eq]

private lemma skOverlapMeanOff_eq_of_eqOn {N : ℕ} {g₁ g₂ : Fin N → Fin N → ℝ}
    {B : Finset (Fin N)} (h_eq : ∀ a b, a ∉ B → b ∉ B → g₁ a b = g₂ a b) (h : ℝ) :
    skOverlapMeanOff g₁ h B = skOverlapMeanOff g₂ h B := by
  simp only [skOverlapMeanOff_def]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> [rfl; rw [skMag_empty_eq_of_eqOn h_eq]]

private lemma skScaledMatrix_eq_of_off {N : ℕ} (s : SKBond N → ℝ)
    {B : Finset (Fin N)} {a : Fin N} {w₁ w₂ : SKBond N → ℝ}
    (hw : ∀ e : SKBond N, ¬ ((e.1.1 = a ∧ e.1.2 ∉ B) ∨ (e.1.2 = a ∧ e.1.1 ∉ B)) →
      w₁ e = w₂ e)
    {x y : Fin N} (hx : x ≠ a) (hy : y ≠ a) :
    skScaledMatrix s w₁ x y = skScaledMatrix s w₂ x y := by
  rw [skScaledMatrix_def, skScaledMatrix_def]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [skSymMatrix_lt _ hxy, skSymMatrix_lt _ hxy,
      hw ⟨(x, y), hxy⟩ (fun hc ↦ hc.elim (fun h1 ↦ hx h1.1) (fun h2 ↦ hy h2.1))]
  · simp
  · rw [skSymMatrix_gt _ hyx, skSymMatrix_gt _ hyx,
      hw ⟨(y, x), hyx⟩ (fun hc ↦ hc.elim (fun h1 ↦ hy h1.1) (fun h2 ↦ hx h2.1))]

private lemma cavity_sdiff_split_identities {N : ℕ} (t h : ℝ) {B : Finset (Fin N)}
    {a : Fin N} (haB : a ∈ B) (τ : Fin N → Bool)
    (w₁ : {e : SKBond N // (e.1.1 = a ∧ e.1.2 ∉ B) ∨ (e.1.2 = a ∧ e.1.1 ∉ B)} → ℝ)
    (w₂ : {e : SKBond N // ¬ ((e.1.1 = a ∧ e.1.2 ∉ B) ∨ (e.1.2 = a ∧ e.1.1 ∉ B))} → ℝ) :
    let p : SKBond N → Prop := fun e ↦ (e.1.1 = a ∧ e.1.2 ∉ B) ∨ (e.1.2 = a ∧ e.1.1 ∉ B)
    let wfull : ({e // p e} → ℝ) → ({e // ¬ p e} → ℝ) → SKBond N → ℝ :=
      fun u₁ u₂ e ↦ if he : p e then u₁ ⟨e, he⟩ else u₂ ⟨e, he⟩
    let other : SKBond N → Fin N := fun e ↦ if e.1.1 = a then e.1.2 else e.1.1
    (∑ r ∈ Finset.univ \ B, skUnif t (wfull w₁ w₂) a r * skMag (skUnif t (wfull w₁ w₂)) h ∅ B τ r) =
      (∑ e : {e : SKBond N // p e},
        (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ B τ (other e.1)) * w₁ e) ∧
    √(∑ e : {e : SKBond N // p e},
        (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ B τ (other e.1)) ^ 2) =
      √(t * skOvOff t h B (wfull 0 w₂)) := by
  classical
  intro p wfull other
  have hw_off : ∀ e : SKBond N, ¬ p e → wfull w₁ w₂ e = wfull 0 w₂ e := fun e hne ↦ by
    dsimp only [wfull]; simp [hne]
  have hmag_eq (r : Fin N) :
      skMag (skUnif t (wfull w₁ w₂)) h ∅ B τ r = skMag (skUnif t (wfull 0 w₂)) h ∅ B τ r :=
    skMag_empty_eq_of_eqOn (fun x y hx hy ↦
      skScaledMatrix_eq_of_off _ hw_off (fun hxa ↦ hx (hxa ▸ haB)) (fun hya ↦ hy (hya ▸ haB)))
      h τ r
  have hp_of_sdiff {r : Fin N} (hr : r ∈ Finset.univ \ B) :
      p (skBondOfNe (fun hre : r = a ↦ (Finset.mem_sdiff.mp hr).2 (hre ▸ haB))) := by
    have hrB : r ∉ B := (Finset.mem_sdiff.mp hr).2
    rw [skBondOfNe_def]; split_ifs <;> [exact Or.inl ⟨rfl, hrB⟩; exact Or.inr ⟨rfl, hrB⟩]
  let fwd : ∀ r ∈ Finset.univ \ B, {e : SKBond N // p e} := fun r hr ↦
    ⟨skBondOfNe (fun hre : r = a ↦ (Finset.mem_sdiff.mp hr).2 (hre ▸ haB)), hp_of_sdiff hr⟩
  have hbwd_mem : ∀ e ∈ (Finset.univ : Finset {e : SKBond N // p e}),
      other e.1 ∈ Finset.univ \ B := fun e _ ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [other]
    rcases e.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1 ▸ e.1.2.ne, h2]
  have hleft_inv : ∀ r (hr : r ∈ Finset.univ \ B), other (fwd r hr).1 = r := fun r hr ↦ by
    have hre : r ≠ a := fun h ↦ (Finset.mem_sdiff.mp hr).2 (h ▸ haB)
    dsimp only [other, fwd]; rw [skBondOfNe_def]; by_cases har : a < r <;> simp [har, hre]
  have hright_inv : ∀ (e : {e : SKBond N // p e})
      (he : e ∈ (Finset.univ : Finset {e : SKBond N // p e})),
      fwd (other e.1) (hbwd_mem e he) = e := fun e _ ↦ by
    apply Subtype.ext; dsimp only [fwd, other]
    rcases e.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hlt : a < e.1.1.2 := h1 ▸ e.1.2
      simp only [h1, ↓reduceIte, skBondOfNe_def, hlt, ↓reduceDIte]
      exact Subtype.ext (Prod.ext h1.symm rfl)
    · have hne : e.1.1.1 ≠ a := h1 ▸ e.1.2.ne
      have hnlt : ¬(a < e.1.1.1) := h1 ▸ e.1.2.asymm
      simp only [hne, ↓reduceIte, skBondOfNe_def, hnlt, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl h1.symm)
  refine ⟨Finset.sum_bij' (fun r hr ↦ fwd r hr) (fun e _ ↦ other e.1)
      (fun _ _ ↦ Finset.mem_univ _) hbwd_mem hleft_inv hright_inv fun r hr ↦ ?_, ?_⟩
  · have hre : r ≠ a := fun h ↦ (Finset.mem_sdiff.mp hr).2 (h ▸ haB)
    have htouch : p (skBondOfNe hre) := hp_of_sdiff hr
    have hg : skUnif t (wfull w₁ w₂) a r = √(t / N) * w₁ (fwd r hr) := by
      rw [skUnif_entry t _ hre]; dsimp only [wfull, fwd]; simp only [htouch, ↓reduceDIte]
    rw [hg, hmag_eq r, hleft_inv r hr]; dsimp only [fwd]; ring
  · have hsum_sq :
        (∑ e : {e : SKBond N // p e},
          (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ B τ (other e.1)) ^ 2) =
        ∑ r ∈ Finset.univ \ B, (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ B τ r) ^ 2 :=
      Finset.sum_bij' (fun e _ ↦ other e.1) (fun r hr ↦ fwd r hr) hbwd_mem
        (fun _ _ ↦ Finset.mem_univ _) hright_inv hleft_inv fun _ _ ↦ rfl
    have hfilt : Finset.univ \ B = Finset.univ.filter (fun r ↦ r ∉ B) := by ext r; simp
    have hS :
        (∑ r ∈ Finset.univ \ B, (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ B τ r) ^ 2) =
        (√(t / N)) ^ 2 * ∑ r : Fin N, if r ∈ B then 0 else skMag0 t h B (wfull 0 w₂) r ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]; congr 1; rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ B
      · rw [ite_eq_right (not_not.mpr hr), ite_eq_left hr]
      · rw [ite_eq_left hr, ite_eq_right hr, skMag0, skMag_def, skMag_def,
          skExpect_empty_left _ h B τ (fun _ ↦ true)]
    rw [hsum_sq, hS]
    rcases le_or_gt 0 t with ht | ht
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos a)
      rw [Real.sq_sqrt (div_nonneg ht hNpos.le), skOvOff, skOverlapMeanOff_def]
      congr 1; field_simp [hNpos.ne']
    · have htN : t / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.le (Nat.cast_nonneg N)
      have hprod : t * skOvOff t h B (wfull 0 w₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ht.le (skOverlapMeanOff_mem_Icc _ h B).1
      rw [Real.sqrt_eq_zero'.mpr htN, zero_pow two_ne_zero, zero_mul, Real.sqrt_zero,
        Real.sqrt_eq_zero'.mpr hprod]

private lemma integral_mul_tanh_sq_cavity_sdiff_eq {N : ℕ} (t h : ℝ)
    {B : Finset (Fin N)} {a : Fin N} (haB : a ∈ B) (τ : Fin N → Bool)
    {G : (SKBond N → ℝ) → ℝ} (hGm : Measurable G) {M : ℝ} (hGb : ∀ w, |G w| ≤ M)
    (hG_indep : ∀ w₁ w₂ : SKBond N → ℝ,
      (∀ e : SKBond N, ¬ ((e.1.1 = a ∧ e.1.2 ∉ B) ∨ (e.1.2 = a ∧ e.1.1 ∉ B)) →
        w₁ e = w₂ e) → G w₁ = G w₂) :
    ∫ w, G w * Real.tanh (skCav t h B τ a w) ^ 2 ∂skStdMeasure N =
      ∫ w, G w * skTapOverlapFn t h (skOvOff t h B w) ∂skStdMeasure N := by
  classical
  let p : SKBond N → Prop := fun e ↦ (e.1.1 = a ∧ e.1.2 ∉ B) ∨ (e.1.2 = a ∧ e.1.1 ∉ B)
  let wfull : ({e // p e} → ℝ) → ({e // ¬ p e} → ℝ) → SKBond N → ℝ :=
    fun u₁ u₂ e ↦ if he : p e then u₁ ⟨e, he⟩ else u₂ ⟨e, he⟩
  let μ₁ : Measure ({e : SKBond N // p e} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hLHS_int : Integrable (fun w ↦ G w * Real.tanh (skCav t h B τ a w) ^ 2) (skStdMeasure N) :=
    (integrable_const M).mono'
      (hGm.mul ((Real.continuous_tanh.comp
        (continuous_skCav t h B τ a)).pow 2).measurable).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.tanh _))]
        exact (mul_le_of_le_one_right (abs_nonneg (G w))
          (by nlinarith [abs_le.mp (abs_tanh_le_one (skCav t h B τ a w))])).trans (hGb w))
  have hm_rhs : Measurable (fun w ↦ G w * skTapOverlapFn t h (skOvOff t h B w)) :=
    hGm.mul ((continuous_skTapOverlapFn t h).comp (continuous_skOvOff t h B)).measurable
  have hRHS_int : Integrable (fun w ↦ G w * skTapOverlapFn t h (skOvOff t h B w))
      (skStdMeasure N) :=
    (integrable_const M).mono' hm_rhs.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (skTapOverlapFn_nonneg t h _)]
      exact (mul_le_of_le_one_right (abs_nonneg (G w)) (skTapOverlapFn_le_one t h _)).trans
        (hGb w))
  rw [skStdMeasure_def, integral_pi_gaussian_split p hLHS_int,
    integral_pi_gaussian_split p hRHS_int]
  refine integral_congr_ae (ae_of_all _ fun w₂ ↦ ?_)
  have hw_off (w₁ : {e // p e} → ℝ) :
      ∀ e : SKBond N, ¬ p e → wfull w₁ w₂ e = wfull 0 w₂ e := fun e hne ↦ by
    dsimp only [wfull]; simp [hne]
  have hG_eq (w₁ : {e // p e} → ℝ) : G (wfull w₁ w₂) = G (wfull 0 w₂) := hG_indep _ _ (hw_off w₁)
  have hq_eq (w₁ : {e // p e} → ℝ) : skOvOff t h B (wfull w₁ w₂) = skOvOff t h B (wfull 0 w₂) :=
    skOverlapMeanOff_eq_of_eqOn (fun x y hx hy ↦
      skScaledMatrix_eq_of_off _ (hw_off w₁) (fun hxa ↦ hx (hxa ▸ haB))
        (fun hya ↦ hy (hya ▸ haB))) h
  let other : SKBond N → Fin N := fun e ↦ if e.1.1 = a then e.1.2 else e.1.1
  let c : {e : SKBond N // p e} → ℝ := fun e ↦ √(t / N) *
    skMag (skUnif t (wfull 0 w₂)) h ∅ B τ (other e.1)
  have hL : (∫ w₁ : {e // p e} → ℝ, G (wfull w₁ w₂) *
      Real.tanh (skCav t h B τ a (wfull w₁ w₂)) ^ 2 ∂μ₁) =
      G (wfull 0 w₂) * ∫ w₁ : {e // p e} → ℝ,
        Real.tanh (h + ∑ e : {e // p e}, c e * w₁ e) ^ 2 ∂μ₁ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w₁ ↦ by
      dsimp only [skCav]; rw [hG_eq w₁, (cavity_sdiff_split_identities t h haB τ w₁ w₂).1])
  have hR : (∫ w₁ : {e // p e} → ℝ, G (wfull w₁ w₂) *
      skTapOverlapFn t h (skOvOff t h B (wfull w₁ w₂)) ∂μ₁) =
      G (wfull 0 w₂) * skTapOverlapFn t h (skOvOff t h B (wfull 0 w₂)) := by
    have hconst : (fun w₁ : {e // p e} → ℝ ↦ G (wfull w₁ w₂) *
        skTapOverlapFn t h (skOvOff t h B (wfull w₁ w₂))) =
        fun _ ↦ G (wfull 0 w₂) * skTapOverlapFn t h (skOvOff t h B (wfull 0 w₂)) :=
      funext fun w₁ ↦ by rw [hG_eq w₁, hq_eq w₁]
    rw [hconst, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hgauss : (∫ w₁ : {e // p e} → ℝ, Real.tanh (h + ∑ e : {e // p e}, c e * w₁ e) ^ 2 ∂μ₁) =
      skTapOverlapFn t h (skOvOff t h B (wfull 0 w₂)) := by
    have hψm : Measurable (fun x : ℝ ↦ Real.tanh (h + x) ^ 2) :=
      ((Real.continuous_tanh.comp (continuous_const.add continuous_id)).pow 2).measurable
    have hψb : ∃ M₀ : ℝ, ∀ x : ℝ, |Real.tanh (h + x) ^ 2| ≤ M₀ := ⟨1, fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp (abs_tanh_le_one (h + x))]⟩
    rw [integral_fintype_sum_comp_eq_sqrt c hψm hψb,
      (cavity_sdiff_split_identities t h haB τ 0 w₂).2, ← skTapOverlapFn_def]
  change (∫ w₁ : {e // p e} → ℝ, G (wfull w₁ w₂) *
      Real.tanh (skCav t h B τ a (wfull w₁ w₂)) ^ 2 ∂μ₁) =
    ∫ w₁ : {e // p e} → ℝ, G (wfull w₁ w₂) * skTapOverlapFn t h (skOvOff t h B (wfull w₁ w₂)) ∂μ₁
  rw [hL, hR, hgauss]

/-- Fubini Gaussian expectation identity for a single-site cavity field: integrating out the
disorder edges incident to site `k` turns the squared hyperbolic tangent of the cavity field into
`skTapOverlapFn t h` evaluated at the cavity overlap `skOverlapMeanOff ... {k}`. -/
theorem integral_tanh_sq_cavity_eq_skTapOverlapFn {N : ℕ} (t h : ℝ)
    (τ : Fin N → Bool) (k : Fin N) :
    ∫ w, Real.tanh (h + ∑ r ∈ Finset.univ.erase k,
      skScaledMatrix (fun _ ↦ t) w k r *
        skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {k} τ r) ^ 2 ∂skStdMeasure N =
      ∫ w, skTapOverlapFn t h (skOverlapMeanOff (skScaledMatrix (fun _ ↦ t) w) h {k})
        ∂skStdMeasure N := by
  have hid := integral_mul_tanh_sq_cavity_sdiff_eq t h (Finset.mem_singleton_self k) τ
    (G := fun _ ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ ↦ by norm_num) (fun _ _ _ ↦ rfl)
  simpa [skCav, skOvOff, Finset.sdiff_singleton_eq_erase] using hid

/-- Fubini Gaussian expectation identity for a pair of disjoint cavity fields at distinct sites
`k ≠ l`: integrating out the edges touching `k` (and not `l`) and then the edges touching `l` (and
not `k`) yields the expectation of `(skTapOverlapFn t h (skOverlapMeanOff ... {k, l})) ^ 2`. -/
theorem integral_tanh_sq_cavity_pair_eq_skTapOverlapFn_sq {N : ℕ} (t h : ℝ)
    (τ : Fin N → Bool) {k l : Fin N} (hkl : k ≠ l) :
    ∫ w, Real.tanh (h + ∑ r ∈ Finset.univ \ ({k, l} : Finset (Fin N)),
        skScaledMatrix (fun _ ↦ t) w k r *
          skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {k, l} τ r) ^ 2 *
      Real.tanh (h + ∑ r ∈ Finset.univ \ ({k, l} : Finset (Fin N)),
        skScaledMatrix (fun _ ↦ t) w l r *
          skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {k, l} τ r) ^ 2 ∂skStdMeasure N =
      ∫ w, (skTapOverlapFn t h
        (skOverlapMeanOff (skScaledMatrix (fun _ ↦ t) w) h {k, l})) ^ 2 ∂skStdMeasure N := by
  let B : Finset (Fin N) := {k, l}
  let F₁ : (SKBond N → ℝ) → ℝ := fun w ↦ Real.tanh (skCav t h B τ k w) ^ 2
  let F₂ : (SKBond N → ℝ) → ℝ := fun w ↦ Real.tanh (skCav t h B τ l w) ^ 2
  let F₃ : (SKBond N → ℝ) → ℝ := fun w ↦ skTapOverlapFn t h (skOvOff t h B w)
  have hkB : k ∈ B := Finset.mem_insert_self k {l}
  have hlB : l ∈ B := Finset.mem_insert_of_mem (Finset.mem_singleton_self l)
  have hF₂m : Measurable F₂ :=
    ((Real.continuous_tanh.comp (continuous_skCav t h B τ l)).pow 2).measurable
  have hF₂b : ∀ w, |F₂ w| ≤ 1 := fun w ↦ abs_sq_le_one (abs_tanh_le_one (skCav t h B τ l w))
  have hF₂_indep : ∀ w₁ w₂ : SKBond N → ℝ,
      (∀ e : SKBond N, ¬ ((e.1.1 = k ∧ e.1.2 ∉ B) ∨ (e.1.2 = k ∧ e.1.1 ∉ B)) →
        w₁ e = w₂ e) → F₂ w₁ = F₂ w₂ := fun w₁ w₂ hw ↦ by
    dsimp only [F₂, skCav, skUnif]; congr 2
    refine congrArg (h + ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hrk : r ≠ k := fun he ↦ (Finset.mem_sdiff.mp hr).2 (he ▸ hkB)
    rw [skScaledMatrix_eq_of_off _ hw hkl.symm hrk,
      skMag_empty_eq_of_eqOn (fun x y hx hy ↦
        skScaledMatrix_eq_of_off _ hw (fun hxk ↦ hx (hxk ▸ hkB)) (fun hyk ↦ hy (hyk ▸ hkB)))]
  have hF₃m : Measurable F₃ :=
    ((continuous_skTapOverlapFn t h).comp (continuous_skOvOff t h B)).measurable
  have hF₃b : ∀ w, |F₃ w| ≤ 1 := fun w ↦ abs_skTapOverlapFn_le_one t h _
  have hF₃_indep : ∀ w₁ w₂ : SKBond N → ℝ,
      (∀ e : SKBond N, ¬ ((e.1.1 = l ∧ e.1.2 ∉ B) ∨ (e.1.2 = l ∧ e.1.1 ∉ B)) →
        w₁ e = w₂ e) → F₃ w₁ = F₃ w₂ := fun w₁ w₂ hw ↦ by
    dsimp only [F₃, skOvOff, skUnif]; congr 1
    exact skOverlapMeanOff_eq_of_eqOn (fun x y hx hy ↦
      skScaledMatrix_eq_of_off _ hw (fun hxl ↦ hx (hxl ▸ hlB)) (fun hyl ↦ hy (hyl ▸ hlB))) h
  calc ∫ w, F₁ w * F₂ w ∂skStdMeasure N
      = ∫ w, F₂ w * F₁ w ∂skStdMeasure N := by simp_rw [mul_comm (F₁ _) (F₂ _)]
    _ = ∫ w, F₂ w * F₃ w ∂skStdMeasure N :=
        integral_mul_tanh_sq_cavity_sdiff_eq t h hkB τ hF₂m hF₂b hF₂_indep
    _ = ∫ w, F₃ w * F₂ w ∂skStdMeasure N := by simp_rw [mul_comm (F₂ _) (F₃ _)]
    _ = ∫ w, F₃ w * F₃ w ∂skStdMeasure N :=
        integral_mul_tanh_sq_cavity_sdiff_eq t h hlB τ hF₃m hF₃b hF₃_indep
    _ = ∫ w, (F₃ w) ^ 2 ∂skStdMeasure N := by simp_rw [← sq]

end FubiniCavityIdentities

section OverlapReplacementBounds

private lemma skOverlapMeanOff_sub_insert_abs_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N →
      ∀ (B : Finset (Fin N)) {i : Fin N}, i ∉ B →
        ∫ w, |skOvOff t h B w - skOvOff t h (insert i B) w| ∂skStdMeasure N ≤
          C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨C_rem, hC_rem, hrem⟩ := skMag_sub_removed_sq_integral_le ht0 ht1
  refine ⟨1 + 2 * √C_rem, by positivity, fun N h hN B i hiB ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let d : Fin N → (SKBond N → ℝ) → ℝ := fun r w ↦
    (if r ∈ B then 0 else skMag0 t h B w r ^ 2) -
      (if r ∈ insert i B then 0 else skMag0 t h (insert i B) w r ^ 2)
  have hd_le (r : Fin N) (w : SKBond N → ℝ) :
      |d r w| ≤ (if r = i then (1 : ℝ) else 0) +
        (if r ∉ B ∧ r ≠ i then 2 * |skMag0 t h B w r - skMag0 t h (insert i B) w r| else 0) := by
    by_cases hrB : r ∈ B
    · simp [d, hrB, show r ≠ i from fun he ↦ hiB (he ▸ hrB)]
    · by_cases hri : r = i
      · subst hri; simp only [d, hiB, ↓reduceIte, Finset.mem_insert_self, sub_zero, abs_pow]
        have hm : |skMag0 t h B w r| ^ 2 ≤ 1 := by
          simpa only [abs_pow] using
            abs_sq_le_one (abs_skMag_le_one (skUnif t w) h ∅ B (fun _ ↦ true) r)
        simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero] using hm
      · have hrins : r ∉ insert i B := fun hm ↦ (Finset.mem_insert.mp hm).elim hri hrB
        simp only [d, hrB, ↓reduceIte, hrins, hri, zero_add, ne_eq, not_false_eq_true, and_self]
        exact abs_sq_sub_sq_le_two_mul (abs_skMag_le_one _ h ∅ B _ r)
          (abs_skMag_le_one _ h ∅ (insert i B) _ r)
  have hpt (w : SKBond N → ℝ) : |skOvOff t h B w - skOvOff t h (insert i B) w| ≤ (N : ℝ)⁻¹ *
      (1 + ∑ r : Fin N, if r ∉ B ∧ r ≠ i then
        2 * |skMag0 t h B w r - skMag0 t h (insert i B) w r| else 0) := by
    have hdiff_eq :
        skOvOff t h B w - skOvOff t h (insert i B) w = (N : ℝ)⁻¹ * ∑ r : Fin N, d r w := by
      simp only [skOvOff, skOverlapMeanOff_def, ← mul_sub, ← Finset.sum_sub_distrib, d, skMag0]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (inv_nonneg.mpr hNpos.le)
    rw [← show (∑ r : Fin N, if r = i then (1 : ℝ) else 0) = 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ ↦ hd_le r w
  have hterm_int (r : Fin N) : Integrable (fun w ↦ if r ∉ B ∧ r ≠ i then
      2 * |skMag0 t h B w r - skMag0 t h (insert i B) w r| else 0) (skStdMeasure N) := by
    by_cases hc : r ∉ B ∧ r ≠ i
    · simp only [ite_eq_left hc]
      exact (integrable_sub_abs_bd (continuous_skMag_scaled t h ∅ B _ r)
        (continuous_skMag_scaled t h ∅ (insert i B) _ r)
        (fun _ ↦ abs_skMag_le_one _ h ∅ B _ r)
        (fun _ ↦ abs_skMag_le_one _ h ∅ (insert i B) _ r)).const_mul 2
    · simp only [ite_eq_right hc]; exact integrable_zero _ _ _
  have hLHS_int := integrable_sub_abs_bd (continuous_skOvOff t h B)
    (continuous_skOvOff t h (insert i B)) (abs_skOvOff_le_one t h B)
    (abs_skOvOff_le_one t h (insert i B))
  have hsum_int : Integrable (fun w ↦ (N : ℝ)⁻¹ * (1 + ∑ r : Fin N, if r ∉ B ∧ r ≠ i then
      2 * |skMag0 t h B w r - skMag0 t h (insert i B) w r| else 0)) (skStdMeasure N) :=
    (integrable_fun_add_oc (integrable_const 1)
      (integrable_finsetSum _ fun r _ ↦ hterm_int r)).const_mul _
  have him := integral_mono hLHS_int hsum_int hpt
  rw [integral_const_mul, integral_add (integrable_const 1)
      (integrable_finsetSum _ fun r _ ↦ hterm_int r),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_finsetSum _ fun r _ ↦ hterm_int r] at him
  have hterm_bd (r : Fin N) :
      ∫ w, (if r ∉ B ∧ r ≠ i then 2 * |skMag0 t h B w r - skMag0 t h (insert i B) w r| else 0)
        ∂skStdMeasure N ≤ 2 * √C_rem / (N : ℝ) ^ (1 / 2 : ℝ) := by
    by_cases hc : r ∉ B ∧ r ≠ i
    · simp only [ite_eq_left hc]; rw [integral_const_mul]
      have hL1 := integral_abs_sub_le_sqrt_div (continuous_skMag_scaled t h ∅ B (fun _ ↦ true) r)
        (continuous_skMag_scaled t h ∅ (insert i B) (fun _ ↦ true) r)
        (fun _ ↦ abs_skMag_le_one _ h ∅ B (fun _ ↦ true) r)
        (fun _ ↦ abs_skMag_le_one _ h ∅ (insert i B) (fun _ ↦ true) r) hC_rem.le
        (hrem N h (fun _ ↦ ⟨ht0, le_rfl⟩) B hiB hc.2 hc.1 (fun _ ↦ true))
      exact (mul_le_mul_of_nonneg_left hL1 zero_le_two).trans_eq (by ring)
    · simp only [ite_eq_right hc, integral_zero]; positivity
  have hsum_bd :
      (∑ r : Fin N, ∫ w, (if r ∉ B ∧ r ≠ i then
        2 * |skMag0 t h B w r - skMag0 t h (insert i B) w r| else 0) ∂skStdMeasure N) ≤
        (N : ℝ) * (2 * √C_rem / (N : ℝ) ^ (1 / 2 : ℝ)) :=
    (Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin N))) ↦ hterm_bd r).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hN_one : (N : ℝ)⁻¹ ≤ 1 / (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa [one_div] using one_div_rpow_le_one_div_rpow hN (by norm_num : (1 / 2 : ℝ) ≤ 1)
  calc ∫ w, |skOvOff t h B w - skOvOff t h (insert i B) w| ∂skStdMeasure N
      ≤ (N : ℝ)⁻¹ * (1 + (N : ℝ) * (2 * √C_rem / (N : ℝ) ^ (1 / 2 : ℝ))) :=
        him.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_bd) (inv_nonneg.mpr hNpos.le))
    _ = (N : ℝ)⁻¹ + 2 * √C_rem / (N : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hNpos.ne']
    _ ≤ 1 / (N : ℝ) ^ (1 / 2 : ℝ) + 2 * √C_rem / (N : ℝ) ^ (1 / 2 : ℝ) := add_le_add hN_one le_rfl
    _ = (1 + 2 * √C_rem) / (N : ℝ) ^ (1 / 2 : ℝ) := by ring

private lemma skOverlapMean_sub_pair_abs_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N → ∀ {k l : Fin N}, k ≠ l →
      ∫ w, |skOv t h w - skOvOff t h {k, l} w| ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skOverlapMeanOff_sub_insert_abs_integral_le ht0 ht1
  refine ⟨2 * C, by positivity, fun N h hN k l hkl ↦ ?_⟩
  have h1 := hbd N h hN ∅ (Finset.notMem_empty k)
  have h2 := hbd N h hN {k} (Finset.notMem_singleton.mpr hkl.symm)
  simp only [insert_empty_eq, Finset.pair_comm l k] at h1 h2
  have hsub (B₁ B₂ : Finset (Fin N)) := integrable_sub_abs_bd (continuous_skOvOff t h B₁)
    (continuous_skOvOff t h B₂) (abs_skOvOff_le_one t h B₁) (abs_skOvOff_le_one t h B₂)
  have him := integral_mono (by simpa only [skOvOff, skOverlapMeanOff_empty] using hsub ∅ {k, l})
    (integrable_fun_add_oc (hsub ∅ {k}) (hsub {k} {k, l}))
    fun w ↦ by simp only [← skOverlapMeanOff_empty]; exact abs_sub_le _ _ _
  rw [integral_add (hsub ∅ {k}) (hsub {k} {k, l})] at him
  exact (him.trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma skMag_sq_sub_tanh_sq_cavity_abs_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (k : Fin N),
      ∫ w, |skMag (skUnif t w) h ∅ ∅ τ k ^ 2 -
        Real.tanh (h + ∑ r ∈ Finset.univ.erase k,
          skUnif t w k r * skMag (skUnif t w) h ∅ {k} τ r) ^ 2| ∂skStdMeasure N ≤
        C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_h, hC_h, hbd⟩ := skMag_sub_tanh_cavity_sq_integral_le ht0 ht1
  refine ⟨2 * √C_h, by positivity, fun N h τ k ↦ ?_⟩
  let F : (SKBond N → ℝ) → ℝ := fun w ↦ skCav t h {k} τ k w
  have hF_cont : Continuous F := continuous_skCav t h {k} τ k
  have hm2_cont : Continuous (fun w ↦ skMag (skUnif t w) h ∅ ∅ τ k ^ 2) :=
    (continuous_skMag_scaled t h ∅ ∅ τ k).pow 2
  have ht_cont : Continuous (fun w ↦ Real.tanh (F w)) := Real.continuous_tanh.comp hF_cont
  have ht2_cont : Continuous (fun w ↦ Real.tanh (F w) ^ 2) := ht_cont.pow 2
  have hL1_int := integrable_sub_abs_bd hm2_cont ht2_cont
    (fun _ ↦ abs_sq_le_one (abs_skMag_le_one _ h ∅ ∅ τ k))
    (fun w ↦ abs_sq_le_one (abs_tanh_le_one (F w)))
  have hdiff_int := (integrable_sub_abs_bd (continuous_skMag_scaled t h ∅ ∅ τ k) ht_cont
    (fun _ ↦ abs_skMag_le_one _ h ∅ ∅ τ k) (fun w ↦ abs_tanh_le_one (F w))).const_mul 2
  have him := integral_mono hL1_int hdiff_int fun w ↦
    abs_sq_sub_sq_le_two_mul (abs_skMag_le_one _ h ∅ ∅ τ k) (abs_tanh_le_one (F w))
  rw [integral_const_mul] at him
  have hL1 := integral_abs_sub_le_sqrt_div (continuous_skMag_scaled t h ∅ ∅ τ k) ht_cont
    (fun _ ↦ abs_skMag_le_one _ h ∅ ∅ τ k) (fun w ↦ abs_tanh_le_one (F w)) hC_h.le
    (by simpa only [F, skCav, Finset.sdiff_singleton_eq_erase] using hbd N h τ k)
  simpa only [F, skCav, Finset.sdiff_singleton_eq_erase] using
    (show ∫ w, |skMag (skUnif t w) h ∅ ∅ τ k ^ 2 - Real.tanh (F w) ^ 2| ∂skStdMeasure N ≤
        2 * √C_h / (N : ℝ) ^ (1 / 2 : ℝ) from
      (him.trans (mul_le_mul_of_nonneg_left hL1 zero_le_two)).trans_eq (by ring))

private lemma integrable_row_sum_sq_scaled {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (k : Fin N)
    {F : (Fin N → Fin N → ℝ) → Fin N → ℝ} (hFc : Continuous F)
    {M : ℝ} (hFb : ∀ G r, |F G r| ≤ M) :
    Integrable (fun w ↦ (∑ r ∈ Finset.univ.erase k, skUnif t w k r * F (skUnif t w) r) ^ 2)
      (skStdMeasure N) := by
  have hMnn : 0 ≤ M := (abs_nonneg _).trans (hFb 0 k)
  have hcont : Continuous (fun w ↦ (∑ r ∈ Finset.univ.erase k,
      skUnif t w k r * F (skUnif t w) r) ^ 2) :=
    (continuous_finsetSum _ fun r _ ↦ (continuous_skUnif_entry t k r).mul
      ((continuous_apply r).comp (hFc.comp (continuous_skScaledMatrix (fun _ ↦ t))))).pow 2
  refine integrable_of_abs_le_const_add_norm_pow hcont.measurable.aestronglyMeasurable
    (((N : ℝ) * √t * M) ^ 2) 2 fun w ↦ ?_
  have hnorm : ‖skUnif t w‖ ≤ √t * ‖w‖ :=
    norm_skScaledMatrix_le ht0 (fun _ ↦ ht0) (fun _ ↦ le_rfl) w
  have hterm (r : Fin N) : |skUnif t w k r * F (skUnif t w) r| ≤ √t * M * (1 + ‖w‖) := by
    rw [abs_mul]
    have hg : |skUnif t w k r| ≤ √t * (1 + ‖w‖) :=
      ((norm_le_pi_norm (skUnif t w k) r).trans (norm_le_pi_norm (skUnif t w) k)).trans
        (hnorm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (Real.sqrt_nonneg t)))
    exact (mul_le_mul hg (hFb _ r) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hcard : ((Finset.univ.erase k).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase k)).trans_eq (Fintype.card_fin N)
  have hsum : |∑ r ∈ Finset.univ.erase k, skUnif t w k r * F (skUnif t w) r| ≤
      (N : ℝ) * √t * M * (1 + ‖w‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hterm r).trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans_eq (mul_pow _ _ 2)

private lemma cavity_field_singleton_sub_pair_sq_integral_le
    {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) (h : ℝ) (τ : Fin N → Bool)
    {k l : Fin N} (hkl : k ≠ l) {C_rem : ℝ} (hC_rem : 0 < C_rem)
    (hrem : ∀ {B : Finset (Fin N)} {i r : Fin N}, i ∉ B → r ≠ i → r ∉ B →
      ∫ w, (skMag (skUnif t w) h ∅ B τ r - skMag (skUnif t w) h ∅ (insert i B) τ r) ^ 2
        ∂skStdMeasure N ≤ C_rem / (N : ℝ)) :
    Integrable (fun w ↦ (skCav t h {k} τ k w - skCav t h {k, l} τ k w) ^ 2) (skStdMeasure N) ∧
      ∫ w, (skCav t h {k} τ k w - skCav t h {k, l} τ k w) ^ 2 ∂skStdMeasure N ≤
        (2 + 2 * C_rem) / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  let e : SKBond N := skBondOfNe hkl.symm
  let D : (Fin N → Fin N → ℝ) → Fin N → ℝ := fun M r ↦
    if r = l then 0 else skMag M h ∅ {k} τ r - skMag M h ∅ {k, l} τ r
  have herase_eq : Finset.univ.erase k = insert l (Finset.univ \ ({k, l} : Finset (Fin N))) := by
    ext r; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_singleton, not_or, true_and, and_true]
    by_cases hrl : r = l <;> [simp [hrl, hkl.symm]; simp [hrl]]
  have hl_not_sdiff : l ∉ Finset.univ \ ({k, l} : Finset (Fin N)) := by simp
  have hD_eq (w : SKBond N → ℝ) :
      (∑ r ∈ Finset.univ.erase k, skUnif t w k r * D (skUnif t w) r) =
        ∑ r ∈ Finset.univ \ ({k, l} : Finset (Fin N)), skUnif t w k r *
          (skMag (skUnif t w) h ∅ {k} τ r - skMag (skUnif t w) h ∅ {k, l} τ r) := by
    rw [herase_eq, Finset.sum_insert hl_not_sdiff]
    simp only [D, ↓reduceIte, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [show r ≠ l from fun he ↦ hl_not_sdiff (he ▸ hr)]
  have hF_diff (w : SKBond N → ℝ) :
      skCav t h {k} τ k w - skCav t h {k, l} τ k w =
        skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l +
        ∑ r ∈ Finset.univ.erase k, skUnif t w k r * D (skUnif t w) r := by
    rw [hD_eq]; dsimp only [skCav]
    rw [Finset.sdiff_singleton_eq_erase, herase_eq, Finset.sum_insert hl_not_sdiff]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hD_indep : ∀ M₁ M₂, (∀ a b, a ≠ k → b ≠ k → M₁ a b = M₂ a b) → ∀ r, D M₁ r = D M₂ r :=
    fun M₁ M₂ hM r ↦ by
      dsimp only [D]; split_ifs
      · rfl
      · rw [skMag_empty_eq_of_eqOn (fun a b ha hb ↦
              hM a b (fun hak ↦ ha (by subst hak; simp)) (fun hbk ↦ hb (by subst hbk; simp))) h τ r,
            skMag_empty_eq_of_eqOn (fun a b ha hb ↦
              hM a b (fun hak ↦ ha (by subst hak; simp)) (fun hbk ↦ hb (by subst hbk; simp))) h τ r]
  have hD_cont : Continuous D := continuous_pi fun r ↦ by
    dsimp only [D]; split_ifs
    · exact continuous_const
    · exact ((contDiff_skMag (n := 0) h ∅ {k} τ r).continuous).sub
        ((contDiff_skMag (n := 0) h ∅ {k, l} τ r).continuous)
  have hD_bd : ∀ M r, |D M r| ≤ 2 := fun M r ↦ by
    dsimp only [D]; split_ifs
    · norm_num
    · have h1 := abs_le.mp (abs_skMag_le_one M h ∅ {k} τ r)
      have h2 := abs_le.mp (abs_skMag_le_one M h ∅ {k, l} τ r)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht1' : t ≤ 1 := (ht1.trans log_two_lt_one).le
  have hwe_int : Integrable (fun w : SKBond N → ℝ ↦ (w e) ^ 2) (skStdMeasure N) :=
    integrable_of_abs_le_const_add_norm_pow
      (((continuous_apply e).pow 2).measurable.aestronglyMeasurable) 1 2 fun w ↦ by
      rw [abs_pow]; have hle := norm_le_pi_norm w e; rw [Real.norm_eq_abs] at hle
      nlinarith [abs_nonneg (w e), norm_nonneg w]
  have hS₀_cont : Continuous (fun w ↦ (skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l) ^ 2) :=
    ((continuous_skUnif_entry t k l).mul (continuous_skMag_scaled t h ∅ {k} τ l)).pow 2
  have hS₀_pt (w : SKBond N → ℝ) :
      (skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l) ^ 2 ≤ (t / N) * (w e) ^ 2 := by
    have hm : skMag (skUnif t w) h ∅ {k} τ l ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ {k} τ l)]
    rw [skUnif_entry t w hkl.symm, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg ht0 hNpos.le)]
    exact mul_le_of_le_one_right (mul_nonneg (div_nonneg ht0 hNpos.le) (sq_nonneg _)) hm
  have hS₀_int : Integrable (fun w ↦ (skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l) ^ 2)
      (skStdMeasure N) := (hwe_int.const_mul (t / N)).mono' hS₀_cont.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hS₀_pt w)
  have hbd₀ : ∫ w, (skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l) ^ 2 ∂skStdMeasure N ≤
      1 / (N : ℝ) := by
    have him := integral_mono hS₀_int (hwe_int.const_mul (t / N)) hS₀_pt
    have hev : ∫ w : SKBond N → ℝ, (w e) ^ 2 ∂skStdMeasure N = 1 := by
      simpa using integral_eval_pow_two_mul_skStdMeasure e 1
    rw [integral_const_mul, hev, mul_one] at him
    exact him.trans (div_le_div_of_nonneg_right ht1' hNpos.le)
  have hbd_rem : ∫ w, (∑ r ∈ Finset.univ.erase k, skUnif t w k r * D (skUnif t w) r) ^ 2
      ∂skStdMeasure N ≤ C_rem / (N : ℝ) := by
    rw [integral_row_sum_sq_eq ht0 k hD_indep hD_cont hD_bd]
    have hterm (r : Fin N) (hr : r ∈ Finset.univ.erase k) :
        ∫ w, D (skUnif t w) r ^ 2 ∂skStdMeasure N ≤ C_rem / (N : ℝ) := by
      by_cases hrl : r = l
      · subst hrl
        simp only [D, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          integral_zero]
        positivity
      · have hrk : r ≠ k := Finset.ne_of_mem_erase hr
        simp only [D, hrl, ↓reduceIte, ← Finset.pair_comm l k]
        exact hrem (by simp [hkl.symm]) hrl (by simp [hrk])
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase k)).trans_eq (Fintype.card_fin N)
    have hsum_bd := (Finset.sum_le_sum fun r hr ↦ hterm r hr).trans
      (by simpa using mul_le_mul_of_nonneg_right hcard (div_nonneg hC_rem.le hNpos.le))
    calc (t / N) * ∑ r ∈ Finset.univ.erase k, ∫ w, D (skUnif t w) r ^ 2 ∂skStdMeasure N
        ≤ (t / N) * ((N : ℝ) * (C_rem / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_bd (div_nonneg ht0 hNpos.le)
      _ = t * (C_rem / (N : ℝ)) := by field_simp [hNpos.ne']
      _ ≤ 1 * (C_rem / (N : ℝ)) := mul_le_mul_of_nonneg_right ht1' (by positivity)
      _ = C_rem / (N : ℝ) := one_mul _
  have hS_int := integrable_row_sum_sq_scaled ht0 k hD_cont hD_bd
  have hF_diff_cont := (continuous_skCav t h {k} τ k).sub (continuous_skCav t h {k, l} τ k)
  have hadd_int := integrable_fun_add_oc (hS₀_int.const_mul 2) (hS_int.const_mul 2)
  have hF_diff_int : Integrable (fun w ↦ (skCav t h {k} τ k w - skCav t h {k, l} τ k w) ^ 2)
      (skStdMeasure N) :=
    hadd_int.mono' (hF_diff_cont.pow 2).measurable.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hF_diff w]
      nlinarith [sq_nonneg (skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l -
        ∑ r ∈ Finset.univ.erase k, skUnif t w k r * D (skUnif t w) r)])
  refine ⟨hF_diff_int, ?_⟩
  have him := integral_mono hF_diff_int hadd_int fun w ↦ by
    rw [hF_diff w]
    nlinarith [sq_nonneg (skUnif t w k l * skMag (skUnif t w) h ∅ {k} τ l -
      ∑ r ∈ Finset.univ.erase k, skUnif t w k r * D (skUnif t w) r)]
  rw [integral_add (hS₀_int.const_mul 2) (hS_int.const_mul 2), integral_const_mul,
    integral_const_mul] at him
  exact (him.trans (add_le_add (mul_le_mul_of_nonneg_left hbd₀ zero_le_two)
    (mul_le_mul_of_nonneg_left hbd_rem zero_le_two))).trans_eq (by ring)

private lemma tanh_sq_cavity_singleton_sub_pair_abs_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {k l : Fin N}, k ≠ l →
      ∫ w, |Real.tanh (skCav t h {k} τ k w) ^ 2 - Real.tanh (skCav t h {k, l} τ k w) ^ 2|
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_rem, hC_rem, hrem⟩ := skMag_sub_removed_sq_integral_le ht0 ht1
  refine ⟨2 * √(2 + 2 * C_rem), by positivity, fun N h τ k l hkl ↦ ?_⟩
  have ⟨hF_diff_int, hF_sq_bd⟩ := cavity_field_singleton_sub_pair_sq_integral_le ht0 ht1 h τ hkl
    hC_rem fun {B i r} hiB hri hrB ↦ hrem N h (fun _ ↦ ⟨ht0, le_rfl⟩) B hiB hri hrB τ
  have hL1_int := integrable_sub_abs_bd
    ((Real.continuous_tanh.comp (continuous_skCav t h {k} τ k)).pow 2)
    ((Real.continuous_tanh.comp (continuous_skCav t h {k, l} τ k)).pow 2)
    (fun w ↦ abs_sq_le_one (abs_tanh_le_one (skCav t h {k} τ k w)))
    (fun w ↦ abs_sq_le_one (abs_tanh_le_one (skCav t h {k, l} τ k w)))
  have hdiff_abs_cont : Continuous (fun w ↦ |skCav t h {k} τ k w - skCav t h {k, l} τ k w|) :=
    ((continuous_skCav t h {k} τ k).sub (continuous_skCav t h {k, l} τ k)).abs
  have hdiff_abs_int : Integrable (fun w ↦ 2 * |skCav t h {k} τ k w - skCav t h {k, l} τ k w|)
      (skStdMeasure N) :=
    ((integrable_fun_add_oc (integrable_const (1 : ℝ)) hF_diff_int).mono'
      hdiff_abs_cont.measurable.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        nlinarith [sq_abs (skCav t h {k} τ k w - skCav t h {k, l} τ k w),
          sq_nonneg (|skCav t h {k} τ k w - skCav t h {k, l} τ k w| - 1)])).const_mul 2
  have him := integral_mono hL1_int hdiff_abs_int fun w ↦
    abs_tanh_sq_sub_tanh_sq_le (skCav t h {k} τ k w) (skCav t h {k, l} τ k w)
  rw [integral_const_mul] at him
  have hL1 := integral_abs_le_sqrt_of_sq_le
    ((continuous_skCav t h {k} τ k).sub (continuous_skCav t h {k, l} τ k)) hF_sq_bd hF_diff_int
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (N : ℝ)] at hL1
  exact (him.trans (mul_le_mul_of_nonneg_left hL1 zero_le_two)).trans_eq (by ring)

private lemma integral_skOverlapMean_sub_skTapOverlapFn_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N →
      |∫ w, skOv t h w ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N| ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := skOverlapMeanOff_sub_insert_abs_integral_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := skMag_sq_sub_tanh_sq_cavity_abs_integral_le ht0 ht1
  refine ⟨C₁ + C₂, by positivity, fun N h hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_int (k : Fin N) : Integrable (fun w ↦ skMag0 t h ∅ w k ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd ((continuous_skMag_scaled t h ∅ ∅ _ k).pow 2) (M := 1) fun _ ↦
      abs_sq_le_one (abs_skMag_le_one _ h ∅ ∅ _ k)
  have hq_eq : ∫ w, skOv t h w ∂skStdMeasure N =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ∫ w, skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N := by
    simp_rw [skOv, skOverlapMean_def, integral_const_mul, integral_finsetSum _ fun k _ ↦ hm_int k]
  have hf_eq : ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N =
      (N : ℝ)⁻¹ * ∑ _ : Fin N, ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hNpos.ne', one_mul]
  have hterm (k : Fin N) :
      |∫ w, skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N| ≤
        (C₁ + C₂) / (N : ℝ) ^ (1 / 2 : ℝ) := by
    let T_k : (SKBond N → ℝ) → ℝ := fun w ↦ Real.tanh (skCav t h {k} (fun _ ↦ true) k w) ^ 2
    have hT_int : Integrable T_k (skStdMeasure N) := integrable_of_cont_bd
      ((Real.continuous_tanh.comp (continuous_skCav t h {k} (fun _ ↦ true) k)).pow 2) (M := 1)
      fun _ ↦ abs_sq_le_one (abs_tanh_le_one _)
    have h1 : |∫ w, skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N - ∫ w, T_k w ∂skStdMeasure N| ≤
        C₂ / (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← integral_sub (hm_int k) hT_int]
      exact abs_integral_le_integral_abs.trans (by
        simpa only [T_k, skCav, Finset.sdiff_singleton_eq_erase] using hbd₂ N h (fun _ ↦ true) k)
    have h2 : ∫ w, T_k w ∂skStdMeasure N =
        ∫ w, skTapOverlapFn t h (skOvOff t h {k} w) ∂skStdMeasure N := by
      simpa only [T_k, skCav, skOvOff, Finset.sdiff_singleton_eq_erase] using
        integral_tanh_sq_cavity_eq_skTapOverlapFn t h (fun _ ↦ true) k
    have h3 : |∫ w, skTapOverlapFn t h (skOvOff t h {k} w) ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N| ≤ C₁ / (N : ℝ) ^ (1 / 2 : ℝ) := by
      simp_rw [skOv, ← skOverlapMeanOff_empty]
      rw [← integral_sub (integrable_skTapOverlapFn_off t h {k})
        (integrable_skTapOverlapFn_off t h ∅)]
      have hdiff_int := integrable_sub_abs_bd (continuous_skOvOff t h ∅)
        (continuous_skOvOff t h {k}) (abs_skOvOff_le_one t h ∅) (abs_skOvOff_le_one t h {k})
      have hmono := integral_mono ((integrable_skTapOverlapFn_off t h {k}).sub
          (integrable_skTapOverlapFn_off t h ∅)).abs hdiff_int fun w ↦ by
        have hlip := abs_skTapOverlapFn_sub_le ht0 h
          (skOverlapMeanOff_mem_Icc (skUnif t w) h {k}).1
          (skOverlapMeanOff_mem_Icc (skUnif t w) h ∅).1
        calc |skTapOverlapFn t h (skOvOff t h {k} w) - skTapOverlapFn t h (skOvOff t h ∅ w)|
            ≤ t * |skOvOff t h {k} w - skOvOff t h ∅ w| := hlip
          _ ≤ 1 * |skOvOff t h {k} w - skOvOff t h ∅ w| :=
              mul_le_mul_of_nonneg_right (ht1.trans log_two_lt_one).le (abs_nonneg _)
          _ = |skOvOff t h ∅ w - skOvOff t h {k} w| := by rw [one_mul, abs_sub_comm]
      have hrem_k := hbd₁ N h hN ∅ (Finset.notMem_empty k); rw [insert_empty_eq] at hrem_k
      exact (abs_integral_le_integral_abs.trans hmono).trans hrem_k
    rw [h2] at h1
    exact ((abs_sub_le _ _ _).trans (add_le_add h1 h3)).trans_eq (by ring)
  rw [hq_eq, hf_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc (N : ℝ)⁻¹ * |∑ k : Fin N, (∫ w, skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N)|
      ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, |∫ w, skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N -
          ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (C₁ + C₂) / (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (inv_nonneg.mpr hNpos.le)
    _ = (C₁ + C₂) / (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]

private lemma off_diag_pair_abs_integral_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    (h : ℝ) {k l : Fin N} (hkl : k ≠ l) {C_m C_repl C_pair : ℝ}
    (hm : ∀ a : Fin N, ∫ w, |skMag0 t h ∅ w a ^ 2 -
      Real.tanh (skCav t h {a} (fun _ ↦ true) a w) ^ 2| ∂skStdMeasure N ≤
      C_m / (N : ℝ) ^ (1 / 2 : ℝ))
    (hrepl : ∀ {a b : Fin N}, a ≠ b → ∫ w, |Real.tanh (skCav t h {a} (fun _ ↦ true) a w) ^ 2 -
      Real.tanh (skCav t h {a, b} (fun _ ↦ true) a w) ^ 2| ∂skStdMeasure N ≤
      C_repl / (N : ℝ) ^ (1 / 2 : ℝ))
    (hpair : ∫ w, |skOv t h w - skOvOff t h {k, l} w| ∂skStdMeasure N ≤
      C_pair / (N : ℝ) ^ (1 / 2 : ℝ)) :
    |∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2 ∂skStdMeasure N -
      ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤
      (2 * C_m + 2 * C_repl + 2 * C_pair) / (N : ℝ) ^ (1 / 2 : ℝ) := by
  let τ₀ : Fin N → Bool := fun _ ↦ true
  let T1 : Fin N → (SKBond N → ℝ) → ℝ := fun a w ↦ Real.tanh (skCav t h {a} τ₀ a w) ^ 2
  let T2 : Fin N → (SKBond N → ℝ) → ℝ := fun a w ↦ Real.tanh (skCav t h {k, l} τ₀ a w) ^ 2
  have hT1_bd (a : Fin N) (w : SKBond N → ℝ) : |T1 a w| ≤ 1 := abs_sq_le_one (abs_tanh_le_one _)
  have hT2_bd (a : Fin N) (w : SKBond N → ℝ) : |T2 a w| ≤ 1 := abs_sq_le_one (abs_tanh_le_one _)
  have hT1_cont (a : Fin N) : Continuous (T1 a) :=
    (Real.continuous_tanh.comp (continuous_skCav t h {a} τ₀ a)).pow 2
  have hT2_cont (a : Fin N) : Continuous (T2 a) :=
    (Real.continuous_tanh.comp (continuous_skCav t h {k, l} τ₀ a)).pow 2
  have hstep1 := integral_prod_sub_prod_abs_le
    ((continuous_skMag_scaled t h ∅ ∅ τ₀ k).pow 2) ((continuous_skMag_scaled t h ∅ ∅ τ₀ l).pow 2)
    (hT1_cont k) (hT1_cont l)
    (fun _ ↦ by dsimp only [Pi.pow_apply]; exact abs_sq_le_one (abs_skMag_le_one _ h ∅ ∅ _ k))
    (fun _ ↦ by dsimp only [Pi.pow_apply]; exact abs_sq_le_one (abs_skMag_le_one _ h ∅ ∅ _ l))
    (hT1_bd k) (hT1_bd l) (hm k) (hm l)
  have hl_bd := hrepl hkl.symm
  simp_rw [Finset.pair_comm l k] at hl_bd
  have hstep2 := integral_prod_sub_prod_abs_le (hT1_cont k) (hT1_cont l) (hT2_cont k) (hT2_cont l)
    (hT1_bd k) (hT1_bd l) (hT2_bd k) (hT2_bd l) (hrepl hkl) hl_bd
  have hstep3 : ∫ w, T2 k w * T2 l w ∂skStdMeasure N =
      ∫ w, skTapOverlapFn t h (skOvOff t h {k, l} w) ^ 2 ∂skStdMeasure N :=
    integral_tanh_sq_cavity_pair_eq_skTapOverlapFn_sq t h τ₀ hkl
  have hstep4 : |∫ w, skTapOverlapFn t h (skOvOff t h {k, l} w) ^ 2 ∂skStdMeasure N -
      ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤
      2 * C_pair / (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hf0 : Integrable (fun w ↦ skTapOverlapFn t h (skOv t h w) ^ 2) (skStdMeasure N) := by
      simpa only [skOv, skOvOff, skOverlapMeanOff_empty] using
        integrable_skTapOverlapFn_off_sq t h ∅
    rw [← integral_sub (integrable_skTapOverlapFn_off_sq t h {k, l}) hf0]
    have hdiff_int := (integrable_sub_abs_bd (continuous_skOvOff t h ∅)
      (continuous_skOvOff t h {k, l}) (abs_skOvOff_le_one t h ∅)
      (abs_skOvOff_le_one t h {k, l})).const_mul 2
    simp only [skOverlapMeanOff_empty] at hdiff_int
    have hmono := integral_mono
      ((integrable_skTapOverlapFn_off_sq t h {k, l}).sub hf0).abs hdiff_int fun w ↦ by
      have hlip := abs_skTapOverlapFn_sub_le ht0 h
        (skOverlapMeanOff_mem_Icc (skUnif t w) h {k, l}).1 (skOverlapMean_mem_Icc (skUnif t w) h).1
      calc |skTapOverlapFn t h (skOvOff t h {k, l} w) ^ 2 - skTapOverlapFn t h (skOv t h w) ^ 2|
          ≤ 2 * |skTapOverlapFn t h (skOvOff t h {k, l} w) - skTapOverlapFn t h (skOv t h w)| :=
            abs_sq_sub_sq_le_two_mul
              (abs_skTapOverlapFn_le_one t h _) (abs_skTapOverlapFn_le_one t h _)
        _ ≤ 2 * (t * |skOvOff t h {k, l} w - skOv t h w|) :=
            mul_le_mul_of_nonneg_left hlip zero_le_two
        _ ≤ 2 * (1 * |skOvOff t h {k, l} w - skOv t h w|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (ht1.trans log_two_lt_one).le (abs_nonneg _)) zero_le_two
        _ = 2 * |skOv t h w - skOvOff t h {k, l} w| := by rw [one_mul, abs_sub_comm]
    rw [integral_const_mul] at hmono
    exact (abs_integral_le_integral_abs.trans hmono).trans
      ((mul_le_mul_of_nonneg_left hpair zero_le_two).trans_eq (by ring))
  have h23 : |∫ w, T1 k w * T1 l w ∂skStdMeasure N -
      ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤
      (C_repl + C_repl) / (N : ℝ) ^ (1 / 2 : ℝ) + 2 * C_pair / (N : ℝ) ^ (1 / 2 : ℝ) := by
    have htri := abs_sub_le (∫ w, T1 k w * T1 l w ∂skStdMeasure N)
      (∫ w, T2 k w * T2 l w ∂skStdMeasure N)
      (∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N)
    rw [hstep3] at htri hstep2
    exact htri.trans (add_le_add (by simpa only [add_div] using hstep2) hstep4)
  exact ((abs_sub_le _ (∫ w, T1 k w * T1 l w ∂skStdMeasure N) _).trans
    (add_le_add hstep1 h23)).trans_eq (by ring)

private lemma integral_skOverlapMean_sq_sub_skTapOverlapFn_sq_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N →
      |∫ w, skOv t h w ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C_pair, hC_pair, hpair⟩ := skOverlapMean_sub_pair_abs_integral_le ht0 ht1
  obtain ⟨C_m, hC_m, hm⟩ := skMag_sq_sub_tanh_sq_cavity_abs_integral_le ht0 ht1
  obtain ⟨C_repl, hC_repl, hrepl⟩ := tanh_sq_cavity_singleton_sub_pair_abs_integral_le ht0 ht1
  let C_off : ℝ := 2 * C_m + 2 * C_repl + 2 * C_pair
  refine ⟨1 + C_off, by positivity, fun N h hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq2_eq : ∫ w, skOv t h w ^ 2 ∂skStdMeasure N =
      (N : ℝ)⁻¹ ^ 2 * ∑ k : Fin N, ∑ l : Fin N,
        ∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2 ∂skStdMeasure N := by
    have hpt (w : SKBond N → ℝ) : skOv t h w ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ k : Fin N, ∑ l : Fin N, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2 := by
      rw [skOv, skOverlapMean_def, mul_pow]; congr 1
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [hpt, integral_const_mul]; congr 1
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_skMag_sq_mul t h k l]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_finsetSum _ fun l _ ↦ integrable_skMag_sq_mul t h k l
  have hf2_eq : ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N =
      (N : ℝ)⁻¹ ^ 2 * ∑ _ : Fin N, ∑ _ : Fin N,
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  have hdiag (k : Fin N) :
      |∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤ 1 := by
    have hf0 : Integrable (fun w ↦ skTapOverlapFn t h (skOv t h w) ^ 2) (skStdMeasure N) := by
      simpa only [skOv, skOvOff, skOverlapMeanOff_empty] using
        integrable_skTapOverlapFn_off_sq t h ∅
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h0 : 0 ≤ ∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N :=
        integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h1 : ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N ≤ 1 :=
        (integral_mono hf0 (integrable_const 1) fun w ↦ by
          have hm := skTapOverlapFn_mem_Icc t h (skOv t h w); nlinarith [hm.1, hm.2]).trans_eq
          (by simp [measureReal_def])
      linarith
    · have h0 : 0 ≤ ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : ∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w k ^ 2 ∂skStdMeasure N ≤ 1 :=
        (integral_mono (integrable_skMag_sq_mul t h k k) (integrable_const 1) fun w ↦ by
          have hm := abs_sq_le_one (abs_skMag_le_one (skUnif t w) h ∅ ∅ (fun _ ↦ true) k)
          rw [abs_of_nonneg (sq_nonneg _)] at hm
          exact (mul_le_of_le_one_right (sq_nonneg _) hm).trans hm).trans_eq
          (by simp [measureReal_def])
      linarith
  have hoff {k l : Fin N} (hkl : k ≠ l) := off_diag_pair_abs_integral_le ht0 ht1 h hkl
    (fun a ↦ by simpa only [skCav, Finset.sdiff_singleton_eq_erase] using hm N h (fun _ ↦ true) a)
    (fun hne ↦ by
      simpa only [skCav, Finset.sdiff_singleton_eq_erase] using hrepl N h (fun _ ↦ true) hne)
    (hpair N h hN hkl)
  have hsub_in : (∑ k : Fin N, (∑ l : Fin N, ∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2
        ∂skStdMeasure N - ∑ _ : Fin N, ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N)) =
      ∑ k : Fin N, ∑ l : Fin N, (∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_sub_distrib]
  have hpt_kl (k l : Fin N) :
      |∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤
        (if k = l then (1 : ℝ) else 0) + C_off / (N : ℝ) ^ (1 / 2 : ℝ) := by
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      exact (hdiag k).trans (le_add_of_nonneg_right (by positivity))
    · simp only [hkl, ↓reduceIte, zero_add]; exact hoff hkl
  have hsum_le :
      |∑ k : Fin N, ∑ l : Fin N, (∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N)| ≤
        (N : ℝ) + (N : ℝ) ^ 2 * (C_off / (N : ℝ) ^ (1 / 2 : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have hdiag_sum : (∑ k : Fin N, ∑ l : Fin N, if k = l then (1 : ℝ) else 0) = (N : ℝ) := by simp
    calc ∑ k : Fin N, ∑ l : Fin N, |∫ w, skMag0 t h ∅ w k ^ 2 * skMag0 t h ∅ w l ^ 2
            ∂skStdMeasure N - ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N|
        ≤ ∑ k : Fin N, ∑ l : Fin N, ((if k = l then (1 : ℝ) else 0) +
            C_off / (N : ℝ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt_kl k l
      _ = (N : ℝ) + (N : ℝ) ^ 2 * (C_off / (N : ℝ) ^ (1 / 2 : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]; rw [hdiag_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hN_one : (N : ℝ)⁻¹ ≤ 1 / (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa [one_div] using one_div_rpow_le_one_div_rpow hN (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [hq2_eq, hf2_eq, ← mul_sub, ← Finset.sum_sub_distrib, hsub_in, abs_mul,
    abs_of_nonneg (sq_nonneg (N : ℝ)⁻¹)]
  calc (N : ℝ)⁻¹ ^ 2 * |∑ k : Fin N, ∑ l : Fin N, (∫ w, skMag0 t h ∅ w k ^ 2 *
          skMag0 t h ∅ w l ^ 2 ∂skStdMeasure N -
        ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N)|
      ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) + (N : ℝ) ^ 2 * (C_off / (N : ℝ) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (N : ℝ)⁻¹ + C_off / (N : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hNpos.ne']
    _ ≤ 1 / (N : ℝ) ^ (1 / 2 : ℝ) + C_off / (N : ℝ) ^ (1 / 2 : ℝ) := add_le_add hN_one le_rfl
    _ = (1 + C_off) / (N : ℝ) ^ (1 / 2 : ℝ) := by ring

end OverlapReplacementBounds

section ContractionAndConcentration

private lemma integral_sub_sq_eq_var_add {N : ℕ} {X : (SKBond N → ℝ) → ℝ}
    (hX : Continuous X) {M : ℝ} (hX_bd : ∀ w, |X w| ≤ M) (c : ℝ) :
    ∫ w, (X w - c) ^ 2 ∂skStdMeasure N =
      ∫ w, (X w - ∫ w', X w' ∂skStdMeasure N) ^ 2 ∂skStdMeasure N +
        (∫ w', X w' ∂skStdMeasure N - c) ^ 2 := by
  let μ := ∫ w', X w' ∂skStdMeasure N
  have hX_int : Integrable X (skStdMeasure N) := integrable_of_cont_bd hX hX_bd
  have hXμ_int : Integrable (fun w ↦ X w - μ) (skStdMeasure N) := hX_int.sub (integrable_const μ)
  have hXμ2_int : Integrable (fun w ↦ (X w - μ) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd ((hX.sub continuous_const).pow 2) (M := (M + |μ|) ^ 2) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hX_bd w) le_rfl)) 2
  have hcross : ∫ w, 2 * (μ - c) * (X w - μ) ∂skStdMeasure N = 0 := by
    rw [integral_const_mul, integral_sub hX_int (integrable_const μ), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp [μ]
  have heq : (fun w ↦ (X w - c) ^ 2) =
      fun w ↦ (X w - μ) ^ 2 + 2 * (μ - c) * (X w - μ) + (μ - c) ^ 2 := funext fun w ↦ by ring
  rw [heq, integral_add (integrable_fun_add_oc hXμ2_int (hXμ_int.const_mul _)) (integrable_const _),
    integral_add hXμ2_int (hXμ_int.const_mul _), hcross, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, add_zero]

private lemma variance_skOverlapMean_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    (h : ℝ) {C₁ C₂ : ℝ}
    (hbd₁ : |∫ w, skOv t h w ∂skStdMeasure N -
      ∫ w, skTapOverlapFn t h (skOv t h w) ∂skStdMeasure N| ≤ C₁ / (N : ℝ) ^ (1 / 2 : ℝ))
    (hbd₂ : |∫ w, skOv t h w ^ 2 ∂skStdMeasure N -
      ∫ w, skTapOverlapFn t h (skOv t h w) ^ 2 ∂skStdMeasure N| ≤ C₂ / (N : ℝ) ^ (1 / 2 : ℝ)) :
    let μN : ℝ := ∫ w, skOv t h w ∂skStdMeasure N
    Integrable (fun w ↦ (skOv t h w - μN) ^ 2) (skStdMeasure N) ∧
      ∫ w, (skOv t h w - μN) ^ 2 ∂skStdMeasure N ≤
        ((1 - t ^ 2)⁻¹ * (C₂ + 2 * C₁)) / (N : ℝ) ^ (1 / 2 : ℝ) := by
  intro μN
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  let f : ℝ → ℝ := skTapOverlapFn t h
  have hqN_cont : Continuous (skOv t h : (SKBond N → ℝ) → ℝ) := continuous_skOv t h
  have hqN_bd (w : SKBond N → ℝ) : |skOv t h w| ≤ 1 := abs_skOvOff_le_one t h ∅ w
  have hqN_int : Integrable (skOv t h) (skStdMeasure N) := integrable_of_cont_bd hqN_cont hqN_bd
  have hqN2_int : Integrable (fun w ↦ skOv t h w ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd (hqN_cont.pow 2) (M := 1) fun w ↦ abs_sq_le_one (hqN_bd w)
  have hf_cont : Continuous (fun w ↦ f (skOv t h w)) :=
    (continuous_skTapOverlapFn t h).comp hqN_cont
  have hf_int : Integrable (fun w ↦ f (skOv t h w)) (skStdMeasure N) :=
    integrable_of_cont_bd hf_cont (M := 1) fun w ↦ abs_skTapOverlapFn_le_one t h _
  have hf2_int : Integrable (fun w ↦ f (skOv t h w) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd (hf_cont.pow 2) (M := 1) fun w ↦
      abs_sq_le_one (abs_skTapOverlapFn_le_one t h _)
  have hμN_mem : μN ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun w ↦ (skOverlapMean_mem_Icc _ h).1,
     (integral_mono hqN_int (integrable_const 1) fun w ↦
       (skOverlapMean_mem_Icc _ h).2).trans_eq (by simp [measureReal_def])⟩
  have hfμ_mem : f μN ∈ Set.Icc (0 : ℝ) 1 := skTapOverlapFn_mem_Icc t h μN
  have hvar_int : Integrable (fun w ↦ (skOv t h w - μN) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd ((hqN_cont.sub continuous_const).pow 2) (M := 4) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hm := skOverlapMean_mem_Icc (skUnif t w) h
      nlinarith [hm.1, hm.2, hμN_mem.1, hμN_mem.2]
  refine ⟨hvar_int, ?_⟩
  have hvar_le : ∫ w, (skOv t h w - μN) ^ 2 ∂skStdMeasure N ≤
      ∫ w, (skOv t h w - f μN) ^ 2 ∂skStdMeasure N := by
    have hdec := integral_sub_sq_eq_var_add hqN_cont hqN_bd (f μN)
    change _ = ∫ w, (skOv t h w - μN) ^ 2 ∂skStdMeasure N + (μN - f μN) ^ 2 at hdec
    linarith [sq_nonneg (μN - f μN)]
  have hexp_sub (X : (SKBond N → ℝ) → ℝ) (hX : Integrable X (skStdMeasure N))
      (hX2 : Integrable (fun w ↦ X w ^ 2) (skStdMeasure N)) :
      ∫ w, (X w - f μN) ^ 2 ∂skStdMeasure N =
        ∫ w, X w ^ 2 ∂skStdMeasure N - 2 * f μN * ∫ w, X w ∂skStdMeasure N + f μN ^ 2 := by
    have hsub : (fun w ↦ (X w - f μN) ^ 2) = fun w ↦ X w ^ 2 - 2 * f μN * X w + f μN ^ 2 :=
      funext fun w ↦ by ring
    rw [hsub, integral_add (integrable_fun_sub_oc hX2 (hX.const_mul _)) (integrable_const _),
      integral_sub hX2 (hX.const_mul _), integral_const_mul, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]
  have hdiff_var :
      ∫ w, (skOv t h w - f μN) ^ 2 ∂skStdMeasure N -
        ∫ w, (f (skOv t h w) - f μN) ^ 2 ∂skStdMeasure N ≤
        (C₂ + 2 * C₁) / (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hexp_sub (skOv t h) hqN_int hqN2_int, hexp_sub (fun w ↦ f (skOv t h w)) hf_int hf2_int]
    have h1 : ∫ w, skOv t h w ^ 2 ∂skStdMeasure N - ∫ w, f (skOv t h w) ^ 2 ∂skStdMeasure N ≤
        C₂ / (N : ℝ) ^ (1 / 2 : ℝ) := (le_abs_self _).trans hbd₂
    have h2 : -(2 * f μN * (∫ w, skOv t h w ∂skStdMeasure N -
        ∫ w, f (skOv t h w) ∂skStdMeasure N)) ≤ 2 * C₁ / (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc -(2 * f μN * (∫ w, skOv t h w ∂skStdMeasure N -
            ∫ w, f (skOv t h w) ∂skStdMeasure N))
          ≤ |-(2 * f μN * (∫ w, skOv t h w ∂skStdMeasure N -
              ∫ w, f (skOv t h w) ∂skStdMeasure N))| := le_abs_self _
        _ = 2 * f μN * |∫ w, skOv t h w ∂skStdMeasure N -
              ∫ w, f (skOv t h w) ∂skStdMeasure N| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hfμ_mem.1]
        _ ≤ 2 * 1 * (C₁ / (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfμ_mem.2 zero_le_two) hbd₁ (abs_nonneg _)
              (by norm_num)
        _ = 2 * C₁ / (N : ℝ) ^ (1 / 2 : ℝ) := by ring
    rw [mul_sub] at h2; rw [add_div]; linarith
  have hf_diff_int : Integrable (fun w ↦ (f (skOv t h w) - f μN) ^ 2) (skStdMeasure N) :=
    integrable_of_cont_bd ((hf_cont.sub continuous_const).pow 2) (M := 4) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hf1 := skTapOverlapFn_mem_Icc t h (skOv t h w)
      nlinarith [hf1.1, hf1.2, hfμ_mem.1, hfμ_mem.2]
  have hcontr : ∫ w, (f (skOv t h w) - f μN) ^ 2 ∂skStdMeasure N ≤
      t ^ 2 * ∫ w, (skOv t h w - μN) ^ 2 ∂skStdMeasure N := by
    rw [← integral_const_mul]
    refine integral_mono hf_diff_int (hvar_int.const_mul (t ^ 2)) fun w ↦ ?_
    have hlip := abs_skTapOverlapFn_sub_le ht0 h
      (skOverlapMean_mem_Icc (skUnif t w) h).1 hμN_mem.1
    change |f (skOv t h w) - f μN| ≤ t * |skOv t h w - μN| at hlip
    rw [← sq_abs (f (skOv t h w) - f μN), ← sq_abs (skOv t h w - μN)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
    rw [mul_pow] at hsq
    exact hsq
  have h1mt2_le : (1 - t ^ 2) * ∫ w, (skOv t h w - μN) ^ 2 ∂skStdMeasure N ≤
      (C₂ + 2 * C₁) / (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1mt2_le (inv_pos.mpr h1mt2_pos).le
  rw [← mul_assoc, inv_mul_cancel₀ h1mt2_pos.ne', one_mul] at hmul
  exact hmul.trans_eq (by ring)

/-- Overlap concentration in $L^2$ (`prop:concentration`, `eq:concentration`) around the canonical
TAP overlap fixed point `skTapOverlap t h`, for $0 \le t < \log 2$ and $N > 0$:
$\mathbb{E}[|q(t, h) - q_N|^2] \le C / N^{1/2}$. -/
theorem skOverlapMean_sub_skTapOverlap_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N →
      ∫ w, |skTapOverlap t h - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h| ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := integral_skOverlapMean_sub_skTapOverlapFn_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := integral_skOverlapMean_sq_sub_skTapOverlapFn_sq_le ht0 ht1
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  let C_var : ℝ := (1 - t ^ 2)⁻¹ * (C₂ + 2 * C₁)
  let C_mean : ℝ := ((1 - t)⁻¹ * (C₁ + √C_var)) ^ 2
  have hC_var_pos : 0 < C_var := mul_pos (inv_pos.mpr h1mt2_pos) (by positivity)
  refine ⟨C_var + C_mean, by positivity, fun N h hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : ℝ → ℝ := skTapOverlapFn t h
  let μN : ℝ := ∫ w, skOv t h w ∂skStdMeasure N
  let q : ℝ := skTapOverlap t h
  have hqN_cont : Continuous (skOv t h : (SKBond N → ℝ) → ℝ) := continuous_skOv t h
  have hqN_bd (w : SKBond N → ℝ) : |skOv t h w| ≤ 1 := abs_skOvOff_le_one t h ∅ w
  have hqN_int : Integrable (skOv t h) (skStdMeasure N) := integrable_of_cont_bd hqN_cont hqN_bd
  have hf_int : Integrable (fun w ↦ f (skOv t h w)) (skStdMeasure N) :=
    integrable_of_cont_bd ((continuous_skTapOverlapFn t h).comp hqN_cont) (M := 1)
      fun _ ↦ abs_skTapOverlapFn_le_one t h _
  have hμN_mem : μN ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun w ↦ (skOverlapMean_mem_Icc _ h).1,
     (integral_mono hqN_int (integrable_const 1) fun w ↦ (skOverlapMean_mem_Icc _ h).2).trans_eq
       (by rw [integral_const]
           simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul])⟩
  obtain ⟨hvar_int, hvar_bd⟩ := variance_skOverlapMean_le ht0 ht1 h (hbd₁ N h hN) (hbd₂ N h hN)
  have hL1_var : ∫ w, |skOv t h w - μN| ∂skStdMeasure N ≤ √C_var / (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hL1 := integral_abs_le_sqrt_of_sq_le (hqN_cont.sub continuous_const) hvar_bd hvar_int
    have hsqrt_pow : √((N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
    rwa [Real.sqrt_div hC_var_pos.le, hsqrt_pow] at hL1
  have hμ_sub_fμ : |μN - f μN| ≤ (C₁ + √C_var) / (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : |μN - ∫ w, f (skOv t h w) ∂skStdMeasure N| ≤ C₁ / (N : ℝ) ^ (1 / 4 : ℝ) :=
      calc |μN - ∫ w, f (skOv t h w) ∂skStdMeasure N|
          ≤ C₁ / (N : ℝ) ^ (1 / 2 : ℝ) := hbd₁ N h hN
        _ = C₁ * (1 / (N : ℝ) ^ (1 / 2 : ℝ)) := by rw [div_eq_mul_one_div]
        _ ≤ C₁ * (1 / (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_div_rpow_le_one_div_rpow hN (by norm_num)) hC₁.le
        _ = C₁ / (N : ℝ) ^ (1 / 4 : ℝ) := (div_eq_mul_one_div _ _).symm
    have h2 : |∫ w, f (skOv t h w) ∂skStdMeasure N - f μN| ≤ √C_var / (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hconst : f μN = ∫ _, f μN ∂skStdMeasure N := by
        rw [integral_const]; simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hconst, ← integral_sub hf_int (integrable_const (f μN))]
      have hLip_int : Integrable (fun w ↦ |skOv t h w - μN|) (skStdMeasure N) :=
        integrable_of_cont_bd (hqN_cont.sub continuous_const).abs (M := 2) fun w ↦ by
          rw [abs_of_nonneg (abs_nonneg _)]
          have hm := skOverlapMean_mem_Icc (skUnif t w) h
          exact abs_le.mpr ⟨by linarith [hm.1, hμN_mem.2], by linarith [hm.2, hμN_mem.1]⟩
      have hmono := integral_mono (hf_int.sub (integrable_const (f μN))).abs hLip_int fun w ↦
        (abs_skTapOverlapFn_sub_le ht0 h
          (skOverlapMean_mem_Icc (skUnif t w) h).1 hμN_mem.1).trans
          (mul_le_of_le_one_left (abs_nonneg _) ht_lt1.le)
      exact (abs_integral_le_integral_abs.trans hmono).trans hL1_var
    exact (abs_sub_le μN (∫ w, f (skOv t h w) ∂skStdMeasure N) (f μN)).trans
      ((add_le_add h1 h2).trans_eq (by ring))
  have hq_sub_μ : |q - μN| ≤ (1 - t)⁻¹ * (C₁ + √C_var) / (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hfix : q = f q := (skTapOverlap_spec ht0 ht_lt1 h).symm
    have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := skTapOverlap_mem_Icc ht0 ht_lt1 h
    have htri : |q - μN| ≤ t * |q - μN| + (C₁ + √C_var) / (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc |q - μN| = |f q - μN| := by rw [← hfix]
        _ ≤ |f q - f μN| + |f μN - μN| := abs_sub_le _ _ _
        _ ≤ t * |q - μN| + (C₁ + √C_var) / (N : ℝ) ^ (1 / 4 : ℝ) :=
            add_le_add (abs_skTapOverlapFn_sub_le ht0 h hq_mem.1 hμN_mem.1)
              (by rw [abs_sub_comm]; exact hμ_sub_fμ)
    have hinv := mul_le_mul_of_nonneg_left (show (1 - t) * |q - μN| ≤
      (C₁ + √C_var) / (N : ℝ) ^ (1 / 4 : ℝ) by linarith) (inv_pos.mpr h1mt_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ h1mt_pos.ne', one_mul] at hinv
    exact hinv.trans_eq (by ring)
  have hmean_bd : (μN - q) ^ 2 ≤ C_mean / (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← sq_abs (μN - q), abs_sub_comm μN q]
    have hpow := pow_le_pow_left₀ (abs_nonneg (q - μN)) hq_sub_μ 2
    have hN12 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    rwa [div_pow, hN12] at hpow
  have hfinal_eq :
      ∫ w, |q - skOv t h w| ^ 2 ∂skStdMeasure N =
        ∫ w, (skOv t h w - μN) ^ 2 ∂skStdMeasure N + (μN - q) ^ 2 := by
    have hsq (w : SKBond N → ℝ) : |q - skOv t h w| ^ 2 = (skOv t h w - q) ^ 2 := by
      rw [sq_abs]; ring
    simp_rw [hsq]
    exact integral_sub_sq_eq_var_add hqN_cont hqN_bd q
  rw [show (fun w ↦ |skTapOverlap t h - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h| ^ 2) =
      fun w ↦ |q - skOv t h w| ^ 2 from rfl, hfinal_eq]
  exact (add_le_add hvar_bd hmean_bd).trans_eq (by ring)

/-- Overlap concentration in $L^2$ (`prop:concentration`, `eq:concentration`) around any solution
`q` of $q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$, for $0 \le t < \log 2$ and $N > 0$:
$\mathbb{E}[|q - q_N|^2] \le C / N^{1/2}$. -/
theorem skOverlapMean_sub_fixedPt_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N → ∀ {q : ℝ},
      q = ∫ z, Real.tanh (h + √(t * q) * z) ^ 2 ∂gaussianReal 0 1 →
      ∫ w, |q - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h| ^ 2 ∂skStdMeasure N ≤
        C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skOverlapMean_sub_skTapOverlap_sq_integral_le ht0 ht1
  refine ⟨C, hC, fun N h hN {q} hq ↦ ?_⟩
  rw [skTapOverlap_eq ht0 (ht1.trans log_two_lt_one) hq.symm]
  exact hbd N h hN

/-- Arbitrary-probability-space overlap concentration in $L^2$ (`prop:concentration`), transferred
from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem skOverlapMean_sub_skTapOverlap_sq_integral_le_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ},
      0 < N →
      ∀ {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ),
          ∫ ω, |skTapOverlap t h - skOverlapMean (g ω) h| ^ 2 ∂P ≤
            C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skOverlapMean_sub_skTapOverlap_sq_integral_le ht0 ht1
  refine ⟨C, hC, fun {Ω} _ {P N} hN {g} hsym hdiag hindep hlaw h ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦
      |skTapOverlap t h - skOverlapMean M h| ^ 2) :=
    ((continuous_const.sub (continuous_skOverlapMean h)).abs).pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbd N h hN

private lemma abs_sub_rpow_le_sq_of_mem_Icc {a b p : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hp : 2 ≤ p) :
    |a - b| ^ p ≤ |a - b| ^ 2 := by
  have hab_le1 : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  rcases eq_or_lt_of_le (abs_nonneg (a - b)) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), zero_pow two_ne_zero]
  · calc |a - b| ^ p ≤ |a - b| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hab_le1 hp
      _ = |a - b| ^ 2 := Real.rpow_two _

private lemma integrable_skTapOverlap_sub_rpow {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    (h : ℝ) (B : Finset (Fin N)) {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun w ↦ |skTapOverlap t h - skOvOff t h B w| ^ p) (skStdMeasure N) :=
  integrable_of_cont_bd
    (((continuous_const.sub (continuous_skOvOff t h B)).abs).rpow_const fun _ ↦
      Or.inr (by linarith)) (M := 1) fun w ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hq := skTapOverlap_mem_Icc ht0 (ht1.trans log_two_lt_one) h
    have hm := skOverlapMeanOff_mem_Icc (skUnif t w) h B
    exact Real.rpow_le_one (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hq.1, hm.2], by linarith [hq.2, hm.1]⟩) (by linarith)

private lemma integrable_skTapOverlap_sub_sq {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    (h : ℝ) :
    Integrable (fun w ↦ |skTapOverlap t h - skOv t h w| ^ 2) (skStdMeasure N) :=
  integrable_of_cont_bd
    (((continuous_const.sub (continuous_skOvOff t h ∅)).abs).pow 2) (M := 1) fun w ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq_abs]
    have hq := skTapOverlap_mem_Icc ht0 (ht1.trans log_two_lt_one) h
    have hm := skOverlapMeanOff_mem_Icc (skUnif t w) h ∅
    rw [skOverlapMeanOff_empty] at hm
    nlinarith [hq.1, hq.2, hm.1, hm.2]

/-- Overlap concentration in $L^p$ (`eq:concentrationLp`) around `skTapOverlap t h`, for all
$p \ge 2$, $0 \le t < \log 2$, and $N > 0$:
$\mathbb{E}[|q(t, h) - q_N|^p] \le C / N^{1/2}$. -/
theorem skOverlapMean_sub_skTapOverlap_rpow_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N → ∀ {p : ℝ}, 2 ≤ p →
      ∫ w, |skTapOverlap t h - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h| ^ p
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skOverlapMean_sub_skTapOverlap_sq_integral_le ht0 ht1
  refine ⟨C, hC, fun N h hN {p} hp ↦ ?_⟩
  have hq_mem := skTapOverlap_mem_Icc ht0 (ht1.trans log_two_lt_one) h
  have hp_int : Integrable (fun w ↦ |skTapOverlap t h - skOv t h w| ^ p) (skStdMeasure N) := by
    simpa only [skOv, skOvOff, skOverlapMeanOff_empty] using
      integrable_skTapOverlap_sub_rpow ht0 ht1 h ∅ hp
  have him := integral_mono hp_int (integrable_skTapOverlap_sub_sq ht0 ht1 h) fun w ↦
    abs_sub_rpow_le_sq_of_mem_Icc hq_mem (skOverlapMean_mem_Icc (skUnif t w) h) hp
  exact him.trans (hbd N h hN)

/-- Overlap concentration in $L^p$ (`eq:concentrationLp`) around any solution `q` of
$q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$, for all $p \ge 2$, $0 \le t < \log 2$, and
$N > 0$. -/
theorem skOverlapMean_sub_fixedPt_rpow_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ), 0 < N → ∀ {q : ℝ},
      q = ∫ z, Real.tanh (h + √(t * q) * z) ^ 2 ∂gaussianReal 0 1 →
      ∀ {p : ℝ}, 2 ≤ p →
        ∫ w, |q - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h| ^ p ∂skStdMeasure N ≤
          C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skOverlapMean_sub_skTapOverlap_rpow_integral_le ht0 ht1
  refine ⟨C, hC, fun N h hN {q} hq {p} hp ↦ ?_⟩
  rw [skTapOverlap_eq ht0 (ht1.trans log_two_lt_one) hq.symm]
  exact hbd N h hN hp

/-- Arbitrary-probability-space overlap concentration in $L^p$ (`eq:concentrationLp`) for
$p \ge 2$, transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem skOverlapMean_sub_skTapOverlap_rpow_integral_le_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ},
      0 < N →
      ∀ {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) {p : ℝ}, 2 ≤ p →
          ∫ ω, |skTapOverlap t h - skOverlapMean (g ω) h| ^ p ∂P ≤
            C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := skOverlapMean_sub_skTapOverlap_rpow_integral_le ht0 ht1
  refine ⟨C, hC, fun {Ω} _ {P N} hN {g} hsym hdiag hindep hlaw h {p} hp ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦
      |skTapOverlap t h - skOverlapMean M h| ^ p) :=
    ((continuous_const.sub (continuous_skOverlapMean h)).abs).rpow_const fun _ ↦
      Or.inr (by linarith)
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbd N h hN hp

/-- Cavity overlap concentration in $L^p$ (`eq:concentrationLp` applied to $q_N^{(i)}$) around
`skTapOverlap t h`, for all $p \ge 2$ and $0 \le t < \log 2$:
$\mathbb{E}[|q(t, h) - q_N^{(\{i\})}|^p] \le C / N^{1/2}$. -/
theorem skOverlapMeanOff_singleton_sub_skTapOverlap_rpow_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (i : Fin N) {p : ℝ}, 2 ≤ p →
      ∫ w, |skTapOverlap t h - skOverlapMeanOff (skScaledMatrix (fun _ ↦ t) w) h {i}| ^ p
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hconc⟩ := skOverlapMean_sub_skTapOverlap_sq_integral_le ht0 ht1
  obtain ⟨C₂, hC₂, hrem⟩ := skOverlapMeanOff_sub_insert_abs_integral_le ht0 ht1
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun N h i {p} hp ↦ ?_⟩
  have hq_mem := skTapOverlap_mem_Icc ht0 (ht1.trans log_two_lt_one) h
  have h2_int := integrable_skTapOverlap_sub_sq (N := N) ht0 ht1 h
  have hrem_int : Integrable (fun w ↦ |skOv t h w - skOvOff t h {i} w|) (skStdMeasure N) := by
    simpa only [skOv, skOvOff, skOverlapMeanOff_empty] using integrable_sub_abs_bd
      (continuous_skOvOff t h ∅) (continuous_skOvOff t h {i})
      (abs_skOvOff_le_one t h ∅) (abs_skOvOff_le_one t h {i})
  have hpt (w : SKBond N → ℝ) :
      |skTapOverlap t h - skOvOff t h {i} w| ^ p ≤
        2 * |skTapOverlap t h - skOv t h w| ^ 2 + 2 * |skOv t h w - skOvOff t h {i} w| := by
    have hle2 := abs_sub_rpow_le_sq_of_mem_Icc hq_mem
      (skOverlapMeanOff_mem_Icc (skUnif t w) h {i}) hp
    have hsplit : (skTapOverlap t h - skOvOff t h {i} w) ^ 2 ≤
        2 * (skTapOverlap t h - skOv t h w) ^ 2 + 2 * (skOv t h w - skOvOff t h {i} w) ^ 2 := by
      nlinarith [sq_nonneg ((skTapOverlap t h - skOv t h w) - (skOv t h w - skOvOff t h {i} w))]
    have hd_le1 : |skOv t h w - skOvOff t h {i} w| ≤ 1 := by
      have h1 := skOverlapMean_mem_Icc (skUnif t w) h
      have h2 := skOverlapMeanOff_mem_Icc (skUnif t w) h {i}
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hd_sq : (skOv t h w - skOvOff t h {i} w) ^ 2 ≤ |skOv t h w - skOvOff t h {i} w| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (skOv t h w - skOvOff t h {i} w)]
    rw [← sq_abs (skTapOverlap t h - skOvOff t h {i} w),
      ← sq_abs (skTapOverlap t h - skOv t h w)] at hsplit
    linarith
  have hadd_int := integrable_fun_add_oc (h2_int.const_mul 2) (hrem_int.const_mul 2)
  have him := integral_mono (integrable_skTapOverlap_sub_rpow ht0 ht1 h {i} hp) hadd_int hpt
  rw [integral_add (h2_int.const_mul 2) (hrem_int.const_mul 2), integral_const_mul,
    integral_const_mul] at him
  have h1 := hconc N h (Fin.pos i)
  have h2 := hrem N h (Fin.pos i) ∅ (Finset.notMem_empty i)
  simp only [insert_empty_eq, skOverlapMeanOff_empty] at h2
  exact (him.trans (add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two)
    (mul_le_mul_of_nonneg_left h2 zero_le_two))).trans_eq (by ring)

end ContractionAndConcentration

end Papers.arxiv_2102_10178

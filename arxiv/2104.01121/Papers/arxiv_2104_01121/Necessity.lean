module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01121.CauchyKernel
public import Papers.arxiv_2104_01121.LocallyFiniteSet
public import Papers.arxiv_2104_01121.PaleyWienerSampling

/-!
# Necessity Direction `(2) => (1)` for Irregular Cauchy Gabor Frames

For `w : ℂ` with `w.re ≠ 0` and sets `M Λ : Set ℝ`, this module proves the necessity direction
`(2) => (1)` of the Main Theorem of Belov–Kulikov–Lyubarskii (`arXiv:2104.01121v2`, lines
198–202 and 305–331): whenever the irregular Cauchy Gabor system
`{e^{-2π i μ t} / (t - λ - i w) : (λ, μ) ∈ Λ × M}` forms a frame in `L²(ℝ, ℂ)`, the frequency
set `M` is locally finite (`IsLocallyFiniteFreqSet M`) and `Λ` is a sampling set for the
Paley–Wiener space `PW_{[0, maxGap M]}` (`IsPaleyWienerSamplingSet (maxGap M) Λ`).

## Main declarations

- `Papers.arxiv_2104_01121.locallyFinite_and_sampling_of_isCauchyGaborFrameWith`
- `Papers.arxiv_2104_01121.locallyFinite_and_sampling_of_isCauchyGaborFrame`

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`):
- Main Theorem (`2) => (1)`, lines 198–202 and 305–331:
  * Unit-interval count bound ``: `exists_finset_unitIcc_card_le_of_frame`.
  * Relative density `` & local finiteness of `M`:
    `isLocallyFiniteFreqSet_of_frame_pos`.
  * Uniform band sampling on `PW_{[0, μ_{n+1} - μ_n]}` and exhaustion lift to `PW_{[0, β(M)]}`:
    `isPaleyWienerSamplingSetWith_band_of_frame_pos`,
    `isPaleyWienerSamplingSet_maxGap_of_frame_pos`.
  * Full necessity theorem (for both `w.re > 0` and `w.re < 0`):
    `locallyFinite_and_sampling_of_isCauchyGaborFrameWith`,
    `locallyFinite_and_sampling_of_isCauchyGaborFrame`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace Papers.arxiv_2104_01121

/-! ### 1. Unit-Interval Point-Count Bound (``) -/

private lemma norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
      ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_two_pi_mul_re (w : ℂ) (d : ℝ) :
    ‖Complex.exp (-2 * Real.pi * w * (d : ℂ))‖ = Real.exp (-2 * Real.pi * w.re * d) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma exists_finset_unitIcc_card_le_of_frame {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re)
    {M Λ : Set ℝ} {A B : ℝ} (hframe : IsCauchyGaborFrameWith w hw Λ M A B) :
    ∃ K : ℕ, ∀ (x : ℝ) (F : Finset ℝ), (F : Set ℝ) ⊆ M ∩ Set.Icc x (x + 1) → F.card ≤ K := by
  obtain ⟨_, _, hconj⟩ := isCauchyGaborFrameWith_iff_conj.mp hframe
  obtain ⟨lam₀_val, hlam₀⟩ := hframe.nonempty_left
  let lam₀ : ↥Λ := ⟨lam₀_val, hlam₀⟩
  let c₀ : ℝ := (Real.pi / w.re) * Real.exp (-2 * Real.pi * w.re)
  have hc₀_pos : 0 < c₀ := by positivity [Real.pi_pos]
  refine ⟨⌊(B * (Real.pi / w.re)) / c₀ ^ 2⌋₊, fun x F hF ↦ ?_⟩
  let f : Lp ℂ 2 (volume : Measure ℝ) := conjCauchyGaborAtomLp w hw lam₀.1 x
  have hf_sq : ‖f‖ ^ 2 = Real.pi / w.re := by
    rw [norm_conjCauchyGaborAtomLp, norm_cauchyKernelLp_sq, abs_of_pos hw_pos]
  let φ : {m // m ∈ F} → ↥Λ × ↥M := fun m ↦ (lam₀, ⟨m.1, (hF (Finset.mem_coe.mpr m.2)).1⟩)
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    Subtype.ext (congrArg (fun p : ↥Λ × ↥M ↦ p.2.1) hab)
  let s : Finset (↥Λ × ↥M) := F.attach.image φ
  have hterm : ∀ m ∈ F.attach,
      c₀ ^ 2 ≤ ‖⟪conjCauchyGaborAtomLp w hw (φ m).1.1 (φ m).2.1, f⟫_ℂ‖ ^ 2 := by
    intro m _
    have hm_mem := (hF (Finset.mem_coe.mpr m.2)).2
    have hinner_symm : ‖⟪conjCauchyGaborAtomLp w hw lam₀.1 m.1, f⟫_ℂ‖ =
        ‖⟪f, conjCauchyGaborAtomLp w hw lam₀.1 m.1⟫_ℂ‖ := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    have hinner_val : ‖⟪f, conjCauchyGaborAtomLp w hw lam₀.1 m.1⟫_ℂ‖ =
        (Real.pi / w.re) * Real.exp (-2 * Real.pi * w.re * (m.1 - x)) := by
      dsimp only [f]
      rw [inner_conjCauchyGaborAtomLp_self_of_le (hw := hw) hw_pos lam₀.1 hm_mem.1,
        norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity [Real.pi_pos]),
        show 2 * (Real.pi : ℂ) * Complex.I * (lam₀.1 : ℂ) * ((m.1 - x : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * ((lam₀.1 * (m.1 - x) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, mul_one, norm_exp_neg_two_pi_mul_re]
    have hexp_ge : Real.exp (-2 * Real.pi * w.re) ≤
        Real.exp (-2 * Real.pi * w.re * (m.1 - x)) := by
      rw [Real.exp_le_exp]
      have hcoef : 0 ≤ 2 * Real.pi * w.re := by positivity [Real.pi_pos]
      nlinarith [hm_mem.2]
    have hc₀_le : c₀ ≤ ‖⟪conjCauchyGaborAtomLp w hw (φ m).1.1 (φ m).2.1, f⟫_ℂ‖ := by
      dsimp only [φ]
      rw [hinner_symm, hinner_val]
      exact mul_le_mul_of_nonneg_left hexp_ge (by positivity [Real.pi_pos])
    exact pow_le_pow_left₀ hc₀_pos.le hc₀_le 2
  obtain ⟨hsum, _, hhi⟩ := hconj f
  have hsum_le : (F.card : ℝ) * c₀ ^ 2 ≤ B * (Real.pi / w.re) := by
    calc (F.card : ℝ) * c₀ ^ 2
        = ∑ _m ∈ F.attach, c₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ ∑ m ∈ F.attach, ‖⟪conjCauchyGaborAtomLp w hw (φ m).1.1 (φ m).2.1, f⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum hterm
      _ = ∑ p ∈ s, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hφ_inj hab)]
      _ ≤ ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2 :=
            hsum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
      _ ≤ B * ‖f‖ ^ 2 := hhi
      _ = B * (Real.pi / w.re) := by rw [hf_sq]
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos hc₀_pos)).mpr hsum_le)

/-! ### 2. Relative Density (``) and Local Finiteness of `M` -/

private def boxFourierFun (a b : ℝ) : ℝ → ℂ :=
  (Set.Icc a b).indicator fun _ : ℝ ↦ ((Real.sqrt (b - a) : ℝ)⁻¹ : ℂ)

private lemma memLp_boxFourierFun (a b : ℝ) : MemLp (boxFourierFun a b) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Icc)).mpr ?_
  have hconst : IntegrableOn (fun _ : ℝ ↦ ((Real.sqrt (b - a))⁻¹) ^ (2 : ℕ)) (Set.Icc a b) volume :=
    integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine (hconst.integrable_indicator measurableSet_Icc).congr (.of_forall fun ξ ↦ ?_)
  dsimp only [boxFourierFun]
  by_cases hξ : ξ ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero, zero_pow two_ne_zero]

private def boxFourierLp {a b : ℝ} (_hab : a < b) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm ((memLp_boxFourierFun a b).toLp (boxFourierFun a b))

private lemma coeFn_fourier_boxFourierLp {a b : ℝ} (hab : a < b) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab)) =ᵐ[volume]
      (Set.Icc a b).indicator (fun _ : ℝ ↦ ((Real.sqrt (b - a) : ℝ)⁻¹ : ℂ)) := by
  dsimp only [boxFourierLp]
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  exact (memLp_boxFourierFun a b).coeFn_toLp

private lemma norm_boxFourierLp {a b : ℝ} (hab : a < b) : ‖boxFourierLp hab‖ = 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsq : ‖boxFourierLp hab‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
    calc (((‖Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab)‖ ^ 2 : ℝ)) : ℂ)
        = ⟪Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab),
            Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab)⟫_ℂ := by
            simp [inner_self_eq_norm_sq_to_K]
      _ = ∫ ξ : ℝ,
            ⟪(Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab) : ℝ → ℂ) ξ,
              (Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab) : ℝ → ℂ) ξ⟫_ℂ := L2.inner_def _ _
      _ = ∫ ξ : ℝ, (Set.Icc a b).indicator
            (fun _ : ℝ ↦ (((b - a)⁻¹ : ℝ) : ℂ)) ξ := by
            refine integral_congr_ae ?_
            filter_upwards [coeFn_fourier_boxFourierLp hab] with ξ hξ
            rw [hξ]
            by_cases hm : ξ ∈ Set.Icc a b
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, inner_self_eq_norm_sq_to_K,
                norm_inv, Complex.norm_real,
                Real.norm_of_nonneg (Real.sqrt_nonneg _), sq]
              norm_cast
              rw [← sq, inv_pow, Real.sq_sqrt hba.le]
              rfl
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inner_zero_left]
      _ = ((1 : ℝ) : ℂ) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
              Real.volume_Icc, ENNReal.toReal_ofReal hba.le, Complex.real_smul,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hba.ne']
  nlinarith [norm_nonneg (boxFourierLp hab)]

private lemma isPaleyWienerOn_boxFourierLp {a b : ℝ} (hab : a < b) :
    Lp.IsPaleyWienerOn (Set.Icc a b) (boxFourierLp hab) := by
  rw [Lp.isPaleyWienerOn_iff]
  filter_upwards [coeFn_fourier_boxFourierLp hab] with ξ hξ hnot
  change (Lp.fourierTransformₗᵢ ℝ ℂ (boxFourierLp hab) : ℝ → ℂ) ξ = 0
  rw [hξ, Set.indicator_of_notMem hnot]

private lemma inner_conjCauchyGaborAtomLp_eq_zero_of_isPaleyWienerOn_Icc_left
    {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re) (lam mu : ℝ) {a b : ℝ} (hb : b ≤ mu)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWienerOn (Set.Icc a b) f) :
    ⟪conjCauchyGaborAtomLp w hw lam mu, f⟫_ℂ = 0 := by
  rw [inner_conjCauchyGaborAtomLp_eq_integral hw_pos, ← integral_indicator measurableSet_Ioi]
  have hzero : (Set.Ioi mu).indicator (fun ξ : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((ξ - mu : ℝ) : ℂ)) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) =ᵐ[volume] 0 := by
    filter_upwards [Lp.isPaleyWienerOn_iff.mp hf] with ξ hξ
    change (ξ ∉ Set.Icc a b → (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0) at hξ
    rw [Pi.zero_apply]
    by_cases hm : ξ ∈ Set.Ioi mu
    · rw [Set.indicator_of_mem hm, hξ (fun hmem ↦ not_lt_of_ge (hmem.2.trans hb) hm), mul_zero]
    · rw [Set.indicator_of_notMem hm]
  rw [integral_congr_ae hzero]
  simp

private lemma norm_inner_conjCauchyGaborAtomLp_shift_freq {w : ℂ} {hw : w.re ≠ 0}
    (hw_pos : 0 < w.re) (lam : ℝ) {mu₁ mu₂ a b : ℝ} (h12 : mu₁ ≤ mu₂) (h2a : mu₂ ≤ a)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : Lp.IsPaleyWienerOn (Set.Icc a b) f) :
    ‖⟪conjCauchyGaborAtomLp w hw lam mu₁, f⟫_ℂ‖ ^ 2 =
      Real.exp (-4 * Real.pi * w.re * (mu₂ - mu₁)) *
        ‖⟪conjCauchyGaborAtomLp w hw lam mu₂, f⟫_ℂ‖ ^ 2 := by
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
    Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ))
  have hinner : ⟪conjCauchyGaborAtomLp w hw lam mu₁, f⟫_ℂ =
      c * ⟪conjCauchyGaborAtomLp w hw lam mu₂, f⟫_ℂ := by
    rw [inner_conjCauchyGaborAtomLp_eq_integral hw_pos,
      inner_conjCauchyGaborAtomLp_eq_integral hw_pos,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← mul_assoc c, mul_comm c, mul_assoc (2 * (Real.pi : ℂ) * Complex.I),
      ← integral_const_mul c]
    congr 1
    refine integral_congr_ae ?_
    have hnot_a : ∀ᵐ ξ ∂volume, ξ ≠ a := ae_iff.mpr (by simp)
    filter_upwards [Lp.isPaleyWienerOn_iff.mp hf, hnot_a] with ξ hξ hnea
    change (ξ ∉ Set.Icc a b → (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ) ξ = 0) at hξ
    by_cases hm2 : ξ ∈ Set.Ioi mu₂
    · have hm1 : ξ ∈ Set.Ioi mu₁ := Set.Ioi_subset_Ioi h12 hm2
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      have hexp1 :
          Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₁ : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - mu₂ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp2 :
          Complex.exp (-2 * Real.pi * w * ((ξ - mu₁ : ℝ) : ℂ)) =
            Complex.exp (-2 * Real.pi * w * ((mu₂ - mu₁ : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * w * ((ξ - mu₂ : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp only [c]
      rw [hexp1, hexp2]
      ring
    · rw [Set.indicator_of_notMem hm2]
      by_cases hm1 : ξ ∈ Set.Ioi mu₁
      · rw [Set.indicator_of_mem hm1]
        have hnotIcc : ξ ∉ Set.Icc a b := fun hmem ↦
          hnea (le_antisymm (not_lt.mp hm2 |>.trans h2a) hmem.1)
        rw [hξ hnotIcc, mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem hm1, mul_zero]
  have hnorm_c : ‖c‖ = Real.exp (-2 * Real.pi * w.re * (mu₂ - mu₁)) := by
    dsimp only [c]
    rw [norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * ((mu₂ - mu₁ : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * ((lam * (mu₂ - mu₁) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, one_mul, norm_exp_neg_two_pi_mul_re]
  rw [hinner, norm_mul, hnorm_c, mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  ring

private lemma sum_exp_neg_four_pi_le_of_unitIcc {w : ℂ} (hw_pos : 0 < w.re) {M : Set ℝ} {K : ℕ}
    (hunit : ∀ x : ℝ, (M ∩ Set.Icc x (x + 1)).Finite ∧ (M ∩ Set.Icc x (x + 1)).ncard ≤ K)
    (mu₀ : ℝ) :
    Summable (fun m : ↥M ↦
      if m.1 ≤ mu₀ then Real.exp (-4 * Real.pi * w.re * (mu₀ - m.1)) else 0) ∧
    (∑' m : ↥M,
      if m.1 ≤ mu₀ then Real.exp (-4 * Real.pi * w.re * (mu₀ - m.1)) else 0) ≤
      ∑' k : ℕ, (K : ℝ) * (Real.exp (-4 * Real.pi * w.re)) ^ k := by
  let r : ℝ := Real.exp (-4 * Real.pi * w.re)
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hgeom : Summable (fun k : ℕ ↦ (K : ℝ) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (K : ℝ)
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (mu₀ - ((k + 1 : ℕ) : ℝ)) (mu₀ - (k : ℝ))
  have hsub_I : ∀ k : ℕ,
      M ∩ I k ⊆ M ∩ Set.Icc (mu₀ - ((k + 1 : ℕ) : ℝ)) (mu₀ - ((k + 1 : ℕ) : ℝ) + 1) :=
    fun k y ⟨hyM, hy1, hy2⟩ ↦ ⟨hyM, hy1.le, by push_cast at hy2 ⊢; linarith⟩
  have hfin_I : ∀ k : ℕ, (M ∩ I k).Finite := fun k ↦
    (hunit (mu₀ - ((k + 1 : ℕ) : ℝ))).1.subset (hsub_I k)
  have hcard_I : ∀ k : ℕ, (M ∩ I k).ncard ≤ K := fun k ↦
    (Set.ncard_le_ncard (hsub_I k) (hunit (mu₀ - ((k + 1 : ℕ) : ℝ))).1).trans
      (hunit (mu₀ - ((k + 1 : ℕ) : ℝ))).2
  let embedI : ∀ k : ℕ, {y // y ∈ (hfin_I k).toFinset} → ↥M := fun k y ↦
    ⟨y.1, ((hfin_I k).mem_toFinset.mp y.2).1⟩
  let slice : ℕ → Finset ↥M := fun k ↦ (hfin_I k).toFinset.attach.image (embedI k)
  have hslice_card : ∀ k : ℕ, (slice k).card ≤ K := fun k ↦ by
    have hinj : Function.Injective (embedI k) := fun a b hab ↦
      Subtype.ext (congrArg (Subtype.val : ↥M → ℝ) hab)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      ← Set.ncard_eq_toFinset_card _ (hfin_I k)]
    exact hcard_I k
  let g : ↥M → ℝ := fun m ↦
    if m.1 ≤ mu₀ then Real.exp (-4 * Real.pi * w.re * (mu₀ - m.1)) else 0
  have hslice_bound : ∀ k : ℕ, ∑ m ∈ slice k, g m ≤ (K : ℝ) * r ^ k := fun k ↦ by
    have hterm : ∀ m ∈ slice k, g m ≤ r ^ k := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
      have hyI : y.1 ∈ M ∩ I k := (hfin_I k).mem_toFinset.mp y.2
      have hle_mu₀ : y.1 ≤ mu₀ := hyI.2.2.trans (sub_le_self mu₀ (Nat.cast_nonneg k))
      have hk_le : (k : ℝ) ≤ mu₀ - y.1 := by linarith [hyI.2.2]
      dsimp only [g, r, embedI]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_mu₀ h, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hcoef : 0 ≤ 4 * Real.pi * w.re := by positivity [Real.pi_pos]
      nlinarith
    calc ∑ m ∈ slice k, g m
        ≤ ∑ _m ∈ slice k, r ^ k := Finset.sum_le_sum hterm
      _ = ((slice k).card : ℝ) * r ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * r ^ k :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hslice_card k)) (pow_nonneg hr_nonneg k)
  have hfinset_bound : ∀ s : Finset ↥M, ∑ m ∈ s, g m ≤ ∑' k : ℕ, (K : ℝ) * r ^ k := by
    intro s
    let N : ℕ := s.sup (fun m : ↥M ↦ ⌊mu₀ - m.1⌋₊) + 1
    have hcover : ∀ m ∈ s, m.1 ≤ mu₀ → m ∈ (Finset.range N).biUnion slice := fun m hm hle ↦ by
      let k : ℕ := ⌊mu₀ - m.1⌋₊
      have hkN : k ∈ Finset.range N := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun m : ↥M ↦ ⌊mu₀ - m.1⌋₊) hm))
      have hmI : m.1 ∈ M ∩ I k := by
        refine ⟨m.2, ?_, ?_⟩
        · have hlt := Nat.lt_floor_add_one (mu₀ - m.1)
          push_cast
          linarith
        · have hfl := Nat.floor_le (sub_nonneg.mpr hle)
          linarith
      refine Finset.mem_biUnion.mpr ⟨k, hkN, Finset.mem_image.mpr ?_⟩
      exact ⟨⟨m.1, (hfin_I k).mem_toFinset.mpr hmI⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hdisj : PairwiseDisjoint (Finset.range N : Set ℕ) slice := by
      intro i _ j _ hij
      change Disjoint (slice i) (slice j)
      rw [Finset.disjoint_left]
      intro m hmi hmj
      rcases Finset.mem_image.mp hmi with ⟨yi, _, hmi_eq⟩
      rcases Finset.mem_image.mp hmj with ⟨yj, _, hmj_eq⟩
      have hy_eq : yi.1 = yj.1 := congrArg (Subtype.val : ↥M → ℝ) (hmi_eq.trans hmj_eq.symm)
      have hiI := ((hfin_I i).mem_toFinset.mp yi.2).2
      have hjI := ((hfin_I j).mem_toFinset.mp yj.2).2
      dsimp only [I] at hiI hjI
      rw [hy_eq] at hiI
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle_nat : (i + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        push_cast at hiI
        linarith [hiI.1, hjI.2]
      · have hle_nat : (j + 1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        push_cast at hjI
        linarith [hjI.1, hiI.2]
    calc ∑ m ∈ s, g m
        = ∑ m ∈ s.filter (fun m : ↥M ↦ m.1 ≤ mu₀), g m := by
            rw [← Finset.sum_filter_add_sum_filter_not s (fun m : ↥M ↦ m.1 ≤ mu₀)]
            have hzero : ∑ m ∈ s.filter (fun m : ↥M ↦ ¬ m.1 ≤ mu₀), g m = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                dsimp only [g]
                exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hm).2
            rw [hzero, add_zero]
      _ ≤ ∑ m ∈ (Finset.range N).biUnion slice, g m :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm ↦ hcover m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2)
              (fun m _ _ ↦ by dsimp only [g]; split_ifs <;> positivity)
      _ = ∑ k ∈ Finset.range N, ∑ m ∈ slice k, g m := Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.range N, (K : ℝ) * r ^ k := Finset.sum_le_sum fun k _ ↦ hslice_bound k
      _ ≤ ∑' k : ℕ, (K : ℝ) * r ^ k :=
            hgeom.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
  have hsum_g : Summable g :=
    summable_of_sum_le (fun _ ↦ by dsimp only [g]; split_ifs <;> positivity) hfinset_bound
  exact ⟨hsum_g, hsum_g.tsum_le_of_sum_le hfinset_bound⟩

private lemma exists_gap_start_mem_of_disjoint_Ioo {M : Set ℝ}
    (hfin_Icc : ∀ a b : ℝ, (M ∩ Set.Icc a b).Finite) {x L : ℝ}
    (hdisj : Disjoint M (Set.Ioo x (x + L))) (hne : (M ∩ Set.Iic x).Nonempty) :
    ∃ mu₀ ∈ M, Disjoint M (Set.Ioo mu₀ (mu₀ + L)) := by
  let S : Set ℝ := M ∩ Set.Iic x
  have hSbdd : BddAbove S := ⟨x, fun _ hy ↦ hy.2⟩
  let mu₀ : ℝ := sSup S
  have hmu₀_le : mu₀ ≤ x := csSup_le hne fun _ hy ↦ hy.2
  let T : Set ℝ := M ∩ Set.Icc (mu₀ - 1) mu₀
  have hTfin : T.Finite := hfin_Icc (mu₀ - 1) mu₀
  have hTne : T.Nonempty := by
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup hne (by linarith : mu₀ - 1 < mu₀)
    exact ⟨y, hyS.1, hylt.le, le_csSup hSbdd hyS⟩
  let m_max : ℝ := hTfin.toFinset.max' (hTfin.toFinset_nonempty.mpr hTne)
  have hm_mem : m_max ∈ T := hTfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hm_eq : m_max = mu₀ := by
    refine le_antisymm hm_mem.2.2 ?_
    refine csSup_le hne fun y hyS ↦ ?_
    by_contra hlt
    push Not at hlt
    have hyT : y ∈ T := ⟨hyS.1, by linarith [hm_mem.2.1], le_csSup hSbdd hyS⟩
    exact not_lt_of_ge (Finset.le_max' _ y (hTfin.mem_toFinset.mpr hyT)) hlt
  refine ⟨mu₀, hm_eq ▸ hm_mem.1, Set.disjoint_left.mpr fun y hyM ⟨hy1, hy2⟩ ↦ ?_⟩
  have hxy : x < y := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (le_csSup hSbdd ⟨hyM, hle⟩) hy1
  exact Set.disjoint_left.mp hdisj hyM ⟨hxy, by linarith⟩

private lemma isLocallyFiniteFreqSet_of_frame_pos {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re)
    {M Λ : Set ℝ} {A B : ℝ} (hframe : IsCauchyGaborFrameWith w hw Λ M A B) :
    IsLocallyFiniteFreqSet M := by
  obtain ⟨hA_pos, _, hconj⟩ := isCauchyGaborFrameWith_iff_conj.mp hframe
  obtain ⟨K₀, hK_finset⟩ := exists_finset_unitIcc_card_le_of_frame hw_pos hframe
  obtain ⟨K, hunit⟩ := exists_unitIcc_ncard_le_iff_finset_card_le.mpr ⟨K₀, hK_finset⟩
  have hfin_Icc : ∀ a b : ℝ, (M ∩ Set.Icc a b).Finite :=
    finite_inter_Icc_of_forall_unitIcc_finite fun x ↦ (hunit x).1
  obtain ⟨mu_init_val, hmu_init⟩ := hframe.nonempty_right
  let m_init : ↥M := ⟨mu_init_val, hmu_init⟩
  rw [isLocallyFiniteFreqSet_iff_relDense_and_unitCount]
  refine ⟨?_, ⟨K, hunit⟩⟩
  by_contra hnot_rel
  push Not at hnot_rel
  let r : ℝ := Real.exp (-4 * Real.pi * w.re)
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let C_M : ℝ := ∑' k : ℕ, (K : ℝ) * r ^ k
  have hCM_nonneg : 0 ≤ C_M := tsum_nonneg fun _ ↦ by positivity
  have htend0 : Tendsto (fun L : ℝ ↦ (B * C_M) * Real.exp (-Real.pi * w.re * L)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (B * C_M) * 0 by simp]
    exact (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))).const_mul (B * C_M)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend0).2 A hA_pos)
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hL_lt : (B * C_M) * Real.exp (-Real.pi * w.re * L) < A := hL₀ L (le_max_left L₀ 1)
  obtain ⟨x, hx⟩ := hnot_rel L hL_pos
  have hdisj_x : Disjoint M (Set.Ioo x (x + L)) := Set.disjoint_iff_inter_eq_empty.mpr hx
  by_cases hne_left : (M ∩ Set.Iic x).Nonempty
  · obtain ⟨mu₀, hmu₀_mem, hdisj_mu₀⟩ :=
      exists_gap_start_mem_of_disjoint_Ioo hfin_Icc hdisj_x hne_left
    let a : ℝ := mu₀ + L / 4
    let b : ℝ := mu₀ + 3 * L / 4
    have hab : a < b := by dsimp only [a, b]; linarith
    let f_L : Lp ℂ 2 (volume : Measure ℝ) := boxFourierLp hab
    have hf_L_norm : ‖f_L‖ = 1 := norm_boxFourierLp hab
    have hf_L_pw : Lp.IsPaleyWienerOn (Set.Icc a b) f_L := isPaleyWienerOn_boxFourierLp hab
    let g_L : Lp ℂ 2 (volume : Measure ℝ) := (Gabor.modulateLp (a - m_init.1)).symm f_L
    have hg_L_norm : ‖g_L‖ = 1 := by
      dsimp only [g_L]
      rw [(Gabor.modulateLp (a - m_init.1)).symm.norm_map, hf_L_norm]
    have hlam_eq : ∀ lam : ℝ,
        ⟪conjCauchyGaborAtomLp w hw lam a, f_L⟫_ℂ =
          ⟪conjCauchyGaborAtomLp w hw lam m_init.1, g_L⟫_ℂ := fun lam ↦ by
      have hmod : conjCauchyGaborAtomLp w hw lam a =
          Gabor.modulateLp (a - m_init.1) (conjCauchyGaborAtomLp w hw lam m_init.1) := by
        rw [modulateLp_conjCauchyGaborAtomLp, add_sub_cancel]
      dsimp only [g_L]
      rw [hmod, ← (Gabor.modulateLp (a - m_init.1)).inner_map_eq_flip]
    obtain ⟨hsum_g, _, hhi_g⟩ := hconj g_L
    have hslice_g :
        Summable (fun lam : ↥Λ ↦ ‖⟪conjCauchyGaborAtomLp w hw lam.1 m_init.1, g_L⟫_ℂ‖ ^ 2) ∧
        (∑' lam : ↥Λ, ‖⟪conjCauchyGaborAtomLp w hw lam.1 m_init.1, g_L⟫_ℂ‖ ^ 2) ≤ B := by
      have hinj : Function.Injective (fun lam : ↥Λ ↦ (lam, m_init)) := fun _ _ h ↦
        (Prod.mk.inj h).1
      have hs := hsum_g.comp_injective hinj
      refine ⟨hs, ?_⟩
      calc (∑' lam : ↥Λ, ‖⟪conjCauchyGaborAtomLp w hw lam.1 m_init.1, g_L⟫_ℂ‖ ^ 2)
          ≤ ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, g_L⟫_ℂ‖ ^ 2 :=
              hs.tsum_le_tsum_of_inj (fun lam : ↥Λ ↦ (lam, m_init)) hinj
                (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hsum_g
        _ ≤ B * ‖g_L‖ ^ 2 := hhi_g
        _ = B := by rw [hg_L_norm, one_pow, mul_one]
    let u : ↥Λ → ℝ := fun lam ↦ ‖⟪conjCauchyGaborAtomLp w hw lam.1 mu₀, f_L⟫_ℂ‖ ^ 2
    have hu_eq : u = fun lam : ↥Λ ↦
        Real.exp (-Real.pi * w.re * L) *
          ‖⟪conjCauchyGaborAtomLp w hw lam.1 m_init.1, g_L⟫_ℂ‖ ^ 2 := funext fun lam ↦ by
      dsimp only [u]
      rw [norm_inner_conjCauchyGaborAtomLp_shift_freq hw_pos lam.1
          (by dsimp only [a]; linarith) le_rfl hf_L_pw, hlam_eq]
      congr 2
      dsimp only [a]
      ring
    have hu_sum : Summable u ∧ (∑' lam : ↥Λ, u lam) ≤ B * Real.exp (-Real.pi * w.re * L) := by
      have hs : Summable u := by
        rw [hu_eq]
        exact hslice_g.1.mul_left _
      refine ⟨hs, ?_⟩
      rw [hu_eq, tsum_mul_left, mul_comm]
      exact mul_le_mul_of_nonneg_right hslice_g.2 (Real.exp_nonneg _)
    let v : ↥M → ℝ := fun m ↦
      if m.1 ≤ mu₀ then Real.exp (-4 * Real.pi * w.re * (mu₀ - m.1)) else 0
    have hv_sum : Summable v ∧ (∑' m : ↥M, v m) ≤ C_M :=
      sum_exp_neg_four_pi_le_of_unitIcc hw_pos hunit mu₀
    have hprod_eq : ∀ p : ↥Λ × ↥M,
        ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f_L⟫_ℂ‖ ^ 2 = u p.1 * v p.2 := fun p ↦ by
      by_cases hpm : p.2.1 ≤ mu₀
      · dsimp only [u, v]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpm h,
          norm_inner_conjCauchyGaborAtomLp_shift_freq hw_pos p.1.1 hpm
            (by dsimp only [a]; linarith) hf_L_pw, mul_comm]
      · push Not at hpm
        have hge : mu₀ + L ≤ p.2.1 := by
          by_contra hlt
          push Not at hlt
          exact Set.disjoint_left.mp hdisj_mu₀ p.2.2 ⟨hpm, hlt⟩
        have hb_le : b ≤ p.2.1 := by dsimp only [b]; linarith
        dsimp only [v]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpm),
          inner_conjCauchyGaborAtomLp_eq_zero_of_isPaleyWienerOn_Icc_left hw_pos p.1.1 p.2.1
            hb_le hf_L_pw,
          norm_zero, zero_pow two_ne_zero, mul_zero]
    obtain ⟨hsum_f, hlo_f, _⟩ := hconj f_L
    have hsum_uv : Summable (fun p : ↥Λ × ↥M ↦ u p.1 * v p.2) := hsum_f.congr hprod_eq
    have htsum_prod : (∑' p : ↥Λ × ↥M, u p.1 * v p.2) =
        (∑' lam : ↥Λ, u lam) * (∑' m : ↥M, v m) := by
      rw [hsum_uv.tsum_prod]
      simp_rw [tsum_mul_left]
      exact tsum_mul_right
    have hv_nonneg : ∀ m : ↥M, 0 ≤ v m := fun _ ↦ by
      dsimp only [v]
      split_ifs <;> positivity
    have hcontra : A ≤ (B * C_M) * Real.exp (-Real.pi * w.re * L) := by
      calc A = A * ‖f_L‖ ^ 2 := by rw [hf_L_norm, one_pow, mul_one]
        _ ≤ ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f_L⟫_ℂ‖ ^ 2 := hlo_f
        _ = ∑' p : ↥Λ × ↥M, u p.1 * v p.2 := by simp_rw [hprod_eq]
        _ = (∑' lam : ↥Λ, u lam) * (∑' m : ↥M, v m) := htsum_prod
        _ ≤ (B * Real.exp (-Real.pi * w.re * L)) * C_M :=
              mul_le_mul hu_sum.2 hv_sum.2 (tsum_nonneg hv_nonneg)
                (by positivity [hA_pos.trans_le (isCauchyGaborFrameWith_iff_conj.mp hframe).2.1])
        _ = (B * C_M) * Real.exp (-Real.pi * w.re * L) := by ring
    linarith
  · let g : Lp ℂ 2 (volume : Measure ℝ) := boxFourierLp (by linarith : x - 1 < x)
    have hg_norm : ‖g‖ = 1 := norm_boxFourierLp (by linarith : x - 1 < x)
    have hg_pw : Lp.IsPaleyWienerOn (Set.Icc (x - 1) x) g :=
      isPaleyWienerOn_boxFourierLp (by linarith : x - 1 < x)
    obtain ⟨_, hlo_g, _⟩ := hconj g
    have hzero :
        ∀ p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, g⟫_ℂ‖ ^ 2 = 0 := fun p ↦ by
      have hxp : x ≤ p.2.1 := by
        by_contra hlt
        push Not at hlt
        exact hne_left ⟨p.2.1, p.2.2, hlt.le⟩
      rw [inner_conjCauchyGaborAtomLp_eq_zero_of_isPaleyWienerOn_Icc_left hw_pos p.1.1 p.2.1
          hxp hg_pw, norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, tsum_zero] at hlo_g
    rw [hg_norm, one_pow, mul_one] at hlo_g
    linarith

/-! ### 3. Band-by-Band and Maximal-Gap Paley–Wiener Sampling for `Λ` -/

private lemma fourier_modulateLp_ae (μ : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp μ g)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ g) (ξ - μ) := by
  have h0 : Gabor.modulateLp μ g = Gabor.timeFreqShiftLp 0 μ g := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero]
  rw [h0, Gabor.fourierTransform_timeFreqShiftLp]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, neg_zero,
    Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
  filter_upwards [Gabor.coeFn_translateLp μ (Lp.fourierTransformₗᵢ ℝ ℂ g)] with ξ hξ
  rw [hξ, Gabor.translateFun_apply]

private lemma inner_conjCauchyGaborAtomLp_modulateLp_paleyWienerIcc {w : ℂ} {hw : w.re ≠ 0}
    (hw_pos : 0 < w.re) {μ : ℤ → ℝ} (hμ : StrictMono μ) (n : ℤ)
    (h : PaleyWienerIcc 0 (μ (n + 1) - μ n)) (lam : ℝ) (k : ℤ) :
    ⟪conjCauchyGaborAtomLp w hw lam (μ k), Gabor.modulateLp (μ n) h.toLp⟫_ℂ =
      if k ≤ n then
        2 * Real.pi * Complex.I *
          Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) *
          h ((lam : ℂ) + Complex.I * w)
      else 0 := by
  let f : Lp ℂ 2 (volume : Measure ℝ) := Gabor.modulateLp (μ n) h.toLp
  have hf_pw : Lp.IsPaleyWienerOn (Set.Icc (μ n) (μ (n + 1))) f := by
    have heq : f = ((modulateShiftEquiv (μ n) (μ (n + 1) - μ n)).symm h).toLp := by
      rw [toLp_modulateShiftEquiv_symm]
    have hset : Set.Icc (μ n) (μ (n + 1)) = Set.Icc (μ n) (μ n + (μ (n + 1) - μ n)) := by
      ring_nf
    rw [heq, hset]
    exact ((modulateShiftEquiv (μ n) (μ (n + 1) - μ n)).symm h).isPaleyWienerOn_toLp
  split_ifs with hkn
  · rw [inner_conjCauchyGaborAtomLp_eq_integral hw_pos, ← integral_indicator measurableSet_Ioi]
    have hshifted :
        ∫ ξ : ℝ, (Set.Ioi (μ k)).indicator (fun ξ : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - μ k : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * w * ((ξ - μ k : ℝ) : ℂ)) *
            (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) ξ =
        ∫ η : ℝ, (Set.Icc (0 : ℝ) (μ (n + 1) - μ n)).indicator (fun η : ℝ ↦
          (Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ))) *
            ((Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) η *
              Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * ((lam : ℂ) + Complex.I * w))))
          η := by
      rw [← integral_add_right_eq_self _ (μ n)]
      refine integral_congr_ae ?_
      have hmp := measurePreserving_add_right (volume : Measure ℝ) (μ n)
      have hmod := hmp.quasiMeasurePreserving.ae (fourier_modulateLp_ae (μ n) h.toLp)
      have hsupp := Lp.isPaleyWienerOn_iff.mp h.isPaleyWienerOn_toLp
      have hne0 : ∀ᵐ η : ℝ ∂volume, η ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hmod, hsupp, hne0] with η hmod_η hsupp_η hη0
      change (η ∉ Set.Icc (0 : ℝ) (μ (n + 1) - μ n) →
        (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp : ℝ → ℂ) η = 0) at hsupp_η
      change (Set.Ioi (μ k)).indicator (fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - μ k : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((ξ - μ k : ℝ) : ℂ)) *
          (Lp.fourierTransformₗᵢ ℝ ℂ f) ξ) (η + μ n) = _
      by_cases hm : η ∈ Set.Icc (0 : ℝ) (μ (n + 1) - μ n)
      · have hη_pos : 0 < η := lt_of_le_of_ne hm.1 hη0.symm
        have hgt : η + μ n ∈ Set.Ioi (μ k) := Set.mem_Ioi.mpr (by
          have hmuk : μ k ≤ μ n := hμ.monotone hkn
          linarith)
        rw [Set.indicator_of_mem hgt, Set.indicator_of_mem hm, hmod_η, add_sub_cancel_right]
        have hexp1 :
            Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((η + μ n - μ k : ℝ) : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (η : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hexp2 :
            Complex.exp (-2 * Real.pi * w * ((η + μ n - μ k : ℝ) : ℂ)) =
              Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * w * (η : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hexp3 :
            Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (η : ℂ)) *
              Complex.exp (-2 * Real.pi * w * (η : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * ((lam : ℂ) + Complex.I * w)) := by
          rw [← Complex.exp_add]
          congr 1
          calc 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * (η : ℂ) +
                -2 * (Real.pi : ℂ) * w * (η : ℂ)
              = 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (lam : ℂ) +
                  2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (η : ℂ) * w := by
                rw [Complex.I_mul_I]
                ring
            _ = 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * ((lam : ℂ) + Complex.I * w) := by ring
        rw [hexp1, hexp2]
        calc (Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (η : ℂ))) *
              (Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * w * (η : ℂ))) *
              (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) η
            = (Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ))) *
              ((Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) η *
                (Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (η : ℂ)) *
                  Complex.exp (-2 * Real.pi * w * (η : ℂ)))) := by ring
          _ = _ := by rw [hexp3]
      · rw [Set.indicator_of_notMem hm]
        by_cases hgt : η + μ n ∈ Set.Ioi (μ k)
        · rw [Set.indicator_of_mem hgt, hmod_η, add_sub_cancel_right, hsupp_η hm, mul_zero]
        · rw [Set.indicator_of_notMem hgt]
    rw [hshifted, integral_indicator measurableSet_Icc, integral_const_mul,
      PaleyWienerIcc.coe_apply]
    change 2 * (Real.pi : ℂ) * Complex.I *
      (Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) *
        evalEntire h ((lam : ℂ) + Complex.I * w)) = _
    ring
  · push Not at hkn
    have hle : μ (n + 1) ≤ μ k := hμ.monotone (Int.add_one_le_iff.mpr hkn)
    exact inner_conjCauchyGaborAtomLp_eq_zero_of_isPaleyWienerOn_Icc_left hw_pos lam (μ k) hle hf_pw

private lemma isPaleyWienerSamplingSetWith_band_of_frame_pos {w : ℂ} {hw : w.re ≠ 0}
    (hw_pos : 0 < w.re) {M Λ : Set ℝ} {A B : ℝ} (hframe : IsCauchyGaborFrameWith w hw Λ M A B)
    (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M) :
    ∃ A₀ B₀ : ℝ, 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ n : ℤ,
      IsPaleyWienerSamplingSetWith (μ (n + 1) - μ n) Λ A₀ B₀ := by
  obtain ⟨hA_pos, hAB, hconj⟩ := isCauchyGaborFrameWith_iff_conj.mp hframe
  obtain ⟨N, hN1, hN⟩ := hM.exists_nat_sep_ge_one hμ hrange
  let hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n := ⟨N, hN1, hN⟩
  let T := cauchyBandMatrixEquiv w hw_pos μ hμ hsep
  let normT : ℝ := ‖(T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖
  have hnormT_pos : 0 < normT := opNorm_cauchyBandMatrixEquiv_pos w hw_pos μ hμ hsep
  have hnormT_ge : (1 / 4 : ℝ) ≤ normT ^ 2 := by
    let e0 : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
    have he0 : ‖e0‖ = 1 := by
      simp [e0, lp.norm_single (E := fun _ : ℤ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2)]
    have h1 := quarter_mul_norm_sq_le_cauchyBandMatrixEquiv w hw_pos μ hμ hsep e0
    have h2 := norm_cauchyBandMatrixEquiv_sq_le w hw_pos μ hμ hsep e0
    rw [he0, one_pow, mul_one] at h1 h2
    exact h1.trans h2
  let A₁ : ℝ := A / (normT * (2 * Real.pi)) ^ 2
  let B₁ : ℝ := B / Real.pi ^ 2
  have hA₁_pos : 0 < A₁ := by positivity [Real.pi_pos]
  have hAB₁ : A₁ ≤ B₁ := by
    have hden : Real.pi ^ 2 ≤ (normT * (2 * Real.pi)) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    calc A₁ = A / (normT * (2 * Real.pi)) ^ 2 := rfl
      _ ≤ B / (normT * (2 * Real.pi)) ^ 2 :=
            div_le_div_of_nonneg_right hAB (sq_nonneg _)
      _ ≤ B / Real.pi ^ 2 :=
            div_le_div_of_nonneg_left (hA_pos.trans_le hAB).le (sq_pos_of_pos Real.pi_pos) hden
  let A₀ : ℝ := A₁ * Real.exp (-4 * Real.pi * |w.re| * maxGap M)
  let B₀ : ℝ := B₁ * Real.exp (4 * Real.pi * |w.re| * maxGap M)
  have hA₀_pos : 0 < A₀ := by positivity
  have hAB₀ : A₀ ≤ B₀ := by
    have hexp : Real.exp (-4 * Real.pi * |w.re| * maxGap M) ≤
        Real.exp (4 * Real.pi * |w.re| * maxGap M) := by
      rw [Real.exp_le_exp]
      have hnonneg : 0 ≤ 4 * Real.pi * |w.re| * maxGap M :=
        mul_nonneg (by positivity [Real.pi_pos]) hM.maxGap_pos.le
      linarith
    exact (mul_le_mul_of_nonneg_right hAB₁ (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hexp (hA₁_pos.trans_le hAB₁).le)
  refine ⟨A₀, B₀, hA₀_pos, hAB₀, fun n ↦ ?_⟩
  let βn : ℝ := μ (n + 1) - μ n
  have hβn_pos : 0 < βn := sub_pos.mpr (hμ (by omega : n < n + 1))
  have hβn_le : βn ≤ maxGap M := hM.gap_le_maxGap hμ hrange n
  have hvert : IsPaleyWienerSamplingSetWith βn Λ
      (A₁ * Real.exp (-4 * Real.pi * |w.re| * βn))
      (B₁ * Real.exp (4 * Real.pi * |w.re| * βn)) := by
    refine IsPaleyWienerSamplingSetWith.of_verticalShift hβn_pos hA₁_pos hAB₁ w fun h ↦ ?_
    let f : Lp ℂ 2 (volume : Measure ℝ) := Gabor.modulateLp (μ n) h.toLp
    have hf_norm : ‖f‖ = ‖h‖ := by
      dsimp only [f]
      rw [(Gabor.modulateLp (μ n)).norm_map, PaleyWienerIcc.norm_toLp]
    obtain ⟨hsum_f, hlo_f, hhi_f⟩ := hconj f
    have hexM : ∀ m : ↥M, ∃ k : ℤ, μ k = m.1 := fun m ↦ hrange ▸ m.2
    let eM : ℤ ≃ ↥M :=
      { toFun := fun k ↦ ⟨μ k, hrange ▸ ⟨k, rfl⟩⟩
        invFun := fun m ↦ (hexM m).choose
        left_inv := fun k ↦ hμ.injective (hexM ⟨μ k, hrange ▸ ⟨k, rfl⟩⟩).choose_spec
        right_inv := fun m ↦ Subtype.ext (hexM m).choose_spec }
    let eProd : ↥Λ × ℤ ≃ ↥Λ × ↥M := Equiv.prodCongr (Equiv.refl ↥Λ) eM
    have hsum_Z : Summable (fun q : ↥Λ × ℤ ↦
        ‖⟪conjCauchyGaborAtomLp w hw q.1.1 (μ q.2), f⟫_ℂ‖ ^ 2) :=
      eProd.summable_iff.mpr hsum_f
    have htsum_Z : (∑' q : ↥Λ × ℤ, ‖⟪conjCauchyGaborAtomLp w hw q.1.1 (μ q.2), f⟫_ℂ‖ ^ 2) =
        ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2 :=
      eProd.tsum_eq fun p : ↥Λ × ↥M ↦ ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2
    have hslice_bounds : ∀ lam : ℝ,
        Real.pi ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2 ≤
          (∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam (μ k), f⟫_ℂ‖ ^ 2) ∧
        (∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam (μ k), f⟫_ℂ‖ ^ 2) ≤
          (normT * (2 * Real.pi)) ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2 := fun lam ↦ by
      let c_lam : ℂ := 2 * Real.pi * Complex.I *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (μ n : ℂ)) *
        h ((lam : ℂ) + Complex.I * w)
      let x_lam : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 n c_lam
      have hx_norm_sq : ‖x_lam‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2 := by
        dsimp only [x_lam, c_lam]
        rw [lp.norm_single (E := fun _ : ℤ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2),
          norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          show 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * (μ n : ℂ) =
            2 * Real.pi * Complex.I * ((lam * μ n : ℝ) : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul, mul_one, mul_pow]
      have hcoord : ∀ k : ℤ,
          ‖(T x_lam) k‖ ^ 2 = ‖⟪conjCauchyGaborAtomLp w hw lam (μ k), f⟫_ℂ‖ ^ 2 := fun k ↦ by
        dsimp only [T, x_lam]
        rw [cauchyBandMatrixEquiv_single_apply,
          inner_conjCauchyGaborAtomLp_modulateLp_paleyWienerIcc hw_pos hμ n h lam k]
        split_ifs with hkn
        · have heq : Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) * c_lam =
              Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (μ k : ℂ)) *
                (2 * Real.pi * Complex.I *
                  Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) *
                  Complex.exp (-2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) *
                  h ((lam : ℂ) + Complex.I * w)) := by
            dsimp only [c_lam]
            have hexp : Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (μ n : ℂ)) =
                Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (μ k : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((μ n - μ k : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]
              congr 1
              push_cast
              ring
            rw [hexp]
            ring
          rw [heq, norm_mul,
            show 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * (μ k : ℂ) =
              2 * Real.pi * Complex.I * ((lam * μ k : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I_mul, one_mul]
        · simp
      have hT_sq : (∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam (μ k), f⟫_ℂ‖ ^ 2) =
          ‖T x_lam‖ ^ 2 := by
        simp_rw [← hcoord]
        simpa [Real.rpow_two] using
          (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (T x_lam)).tsum_eq
      rw [hT_sq]
      refine ⟨?_, ?_⟩
      · calc Real.pi ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2
            = (1 / 4 : ℝ) * ((2 * Real.pi) ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2) := by ring
          _ = (1 / 4 : ℝ) * ‖x_lam‖ ^ 2 := by rw [hx_norm_sq]
          _ ≤ ‖T x_lam‖ ^ 2 := quarter_mul_norm_sq_le_cauchyBandMatrixEquiv w hw_pos μ hμ hsep x_lam
      · calc ‖T x_lam‖ ^ 2
            ≤ normT ^ 2 * ‖x_lam‖ ^ 2 :=
                norm_cauchyBandMatrixEquiv_sq_le w hw_pos μ hμ hsep x_lam
          _ = normT ^ 2 * ((2 * Real.pi) ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2) := by
                rw [hx_norm_sq]
          _ = (normT * (2 * Real.pi)) ^ 2 * ‖h ((lam : ℂ) + Complex.I * w)‖ ^ 2 := by ring
    have hsum_iter : Summable (fun lam : ↥Λ ↦
        ∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam.1 (μ k), f⟫_ℂ‖ ^ 2) :=
      hsum_Z.prod
    have htsum_iter : (∑' lam : ↥Λ,
        ∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam.1 (μ k), f⟫_ℂ‖ ^ 2) =
        ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2 := by
      rw [← htsum_Z]
      exact (hsum_Z.tsum_prod).symm
    have hsum_h : Summable (fun lam : ↥Λ ↦ ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2) := by
      have hs_scaled : Summable (fun lam : ↥Λ ↦
          Real.pi ^ 2 * ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun lam ↦ (hslice_bounds lam.1).1)
          hsum_iter
      exact (summable_mul_left_iff (sq_pos_of_pos Real.pi_pos).ne').mp hs_scaled
    refine ⟨hsum_h, ?_, ?_⟩
    · have hle : A * ‖h‖ ^ 2 ≤ (normT * (2 * Real.pi)) ^ 2 *
          ∑' lam : ↥Λ, ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2 := by
        calc A * ‖h‖ ^ 2
            = A * ‖f‖ ^ 2 := by rw [hf_norm]
          _ ≤ ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2 := hlo_f
          _ = ∑' lam : ↥Λ,
                ∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam.1 (μ k), f⟫_ℂ‖ ^ 2 := htsum_iter.symm
          _ ≤ ∑' lam : ↥Λ,
                (normT * (2 * Real.pi)) ^ 2 * ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2 :=
                hsum_iter.tsum_le_tsum (fun lam ↦ (hslice_bounds lam.1).2)
                  (hsum_h.mul_left _)
          _ = (normT * (2 * Real.pi)) ^ 2 *
                ∑' lam : ↥Λ, ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2 := tsum_mul_left
      dsimp only [A₁]
      rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity [Real.pi_pos])]
      exact hle
    · have hle : Real.pi ^ 2 * (∑' lam : ↥Λ, ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2) ≤
          B * ‖h‖ ^ 2 := by
        calc Real.pi ^ 2 * (∑' lam : ↥Λ, ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2)
            = ∑' lam : ↥Λ, Real.pi ^ 2 * ‖h ((lam.1 : ℂ) + Complex.I * w)‖ ^ 2 :=
                tsum_mul_left.symm
          _ ≤ ∑' lam : ↥Λ,
                ∑' k : ℤ, ‖⟪conjCauchyGaborAtomLp w hw lam.1 (μ k), f⟫_ℂ‖ ^ 2 :=
                (hsum_h.mul_left _).tsum_le_tsum (fun lam ↦ (hslice_bounds lam.1).1) hsum_iter
          _ = ∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1.1 p.2.1, f⟫_ℂ‖ ^ 2 := htsum_iter
          _ ≤ B * ‖f‖ ^ 2 := hhi_f
          _ = B * ‖h‖ ^ 2 := by rw [hf_norm]
      dsimp only [B₁]
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos Real.pi_pos)]
      exact hle
  have hA_mono : A₀ ≤ A₁ * Real.exp (-4 * Real.pi * |w.re| * βn) := by
    dsimp only [A₀]
    refine mul_le_mul_of_nonneg_left ?_ hA₁_pos.le
    rw [Real.exp_le_exp]
    have hcoef : 0 ≤ 4 * Real.pi * |w.re| := by positivity [Real.pi_pos]
    nlinarith
  have hB_mono : B₁ * Real.exp (4 * Real.pi * |w.re| * βn) ≤ B₀ := by
    dsimp only [B₀]
    refine mul_le_mul_of_nonneg_left ?_ (hA₁_pos.trans_le hAB₁).le
    rw [Real.exp_le_exp]
    have hcoef : 0 ≤ 4 * Real.pi * |w.re| := by positivity [Real.pi_pos]
    nlinarith
  refine ⟨hβn_pos, hA₀_pos, hAB₀, fun h ↦ ?_⟩
  obtain ⟨hs, hlo, hhi⟩ := hvert.2.2.2 h
  exact ⟨hs, (mul_le_mul_of_nonneg_right hA_mono (sq_nonneg _)).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hB_mono (sq_nonneg _))⟩

private lemma isPaleyWienerSamplingSet_maxGap_of_frame_pos {w : ℂ} {hw : w.re ≠ 0}
    (hw_pos : 0 < w.re) {M Λ : Set ℝ} {A B : ℝ} (hframe : IsCauchyGaborFrameWith w hw Λ M A B)
    (hM : IsLocallyFiniteFreqSet M) :
    IsPaleyWienerSamplingSet (maxGap M) Λ := by
  obtain ⟨⟨μ, hμ, hrange, _⟩, _⟩ := isLocallyFiniteFreqSet_iff.mp hM
  obtain ⟨A₀, B₀, hA₀, hAB₀, hband⟩ :=
    isPaleyWienerSamplingSetWith_band_of_frame_pos hw_pos hframe hM hμ hrange
  by_cases hexact : ∃ n : ℤ, μ (n + 1) - μ n = maxGap M
  · obtain ⟨n, hn⟩ := hexact
    exact ⟨A₀, B₀, hn ▸ hband n⟩
  · push Not at hexact
    refine ⟨A₀, B₀,
      isPaleyWienerSamplingSetWith_of_forall_Ioo hM.maxGap_pos hA₀ hAB₀ fun ε hε ↦ ?_⟩
    obtain ⟨n, hn_gt⟩ := hM.exists_gap_gt hε hμ hrange
    have hn_pos : 0 < μ (n + 1) - μ n := sub_pos.mpr (hμ (by omega : n < n + 1))
    have hn_lt : μ (n + 1) - μ n < maxGap M :=
      lt_of_le_of_ne (hM.gap_le_maxGap hμ hrange n) (hexact n)
    exact ⟨μ (n + 1) - μ n, ⟨max_lt hn_pos hn_gt, hn_lt⟩, hband n⟩

/-! ### 4. Necessity Direction `(2) => (1)` of the Main Theorem -/

/-- Necessity direction `(2) => (1)` of the Main Theorem (`arXiv:2104.01121v2`, lines 198–202
and 305–331) with explicit frame bounds: if `{e^{-2π i μ t} / (t - λ - i w) : (λ, μ) ∈ Λ × M}`
forms an `(A, B)`-frame in `L²(ℝ, ℂ)` for `w.re ≠ 0`, then `M` is a locally finite frequency set
and `Λ` is a sampling set for `PW_{[0, maxGap M]}`. -/
theorem locallyFinite_and_sampling_of_isCauchyGaborFrameWith {w : ℂ} (hw : w.re ≠ 0)
    {M Λ : Set ℝ} {A B : ℝ} (hframe : IsCauchyGaborFrameWith w hw Λ M A B) :
    IsLocallyFiniteFreqSet M ∧ IsPaleyWienerSamplingSet (maxGap M) Λ := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hw' : (-w).re ≠ 0 := by simp [hw]
    have hpos' : 0 < (-w).re := by simp [hneg]
    have hframe' : IsCauchyGaborFrameWith (-w) hw' (-Λ) (-M) A B :=
      (isCauchyGaborFrameWith_neg_iff hw hw').mpr hframe
    have hM_neg := isLocallyFiniteFreqSet_of_frame_pos hpos' hframe'
    have hsamp_neg := isPaleyWienerSamplingSet_maxGap_of_frame_pos hpos' hframe' hM_neg
    rw [maxGap_neg, isPaleyWienerSamplingSet_neg_iff] at hsamp_neg
    exact ⟨isLocallyFiniteFreqSet_neg_iff.mp hM_neg, hsamp_neg⟩
  · have hM := isLocallyFiniteFreqSet_of_frame_pos hpos hframe
    exact ⟨hM, isPaleyWienerSamplingSet_maxGap_of_frame_pos hpos hframe hM⟩

/-- Necessity direction `(2) => (1)` of the Main Theorem (`arXiv:2104.01121v2`, lines 198–202
and 305–331): if `{e^{-2π i μ t} / (t - λ - i w) : (λ, μ) ∈ Λ × M}` forms a frame in `L²(ℝ, ℂ)`
for `w.re ≠ 0`, then `M` is a locally finite frequency set and `Λ` is a sampling set for
`PW_{[0, maxGap M]}`. -/
theorem locallyFinite_and_sampling_of_isCauchyGaborFrame {w : ℂ} (hw : w.re ≠ 0)
    {M Λ : Set ℝ} (hframe : IsCauchyGaborFrame w hw Λ M) :
    IsLocallyFiniteFreqSet M ∧ IsPaleyWienerSamplingSet (maxGap M) Λ := by
  obtain ⟨A, B, hAB⟩ := isCauchyGaborFrame_iff.mp hframe
  exact locallyFinite_and_sampling_of_isCauchyGaborFrameWith hw hAB

end Papers.arxiv_2104_01121

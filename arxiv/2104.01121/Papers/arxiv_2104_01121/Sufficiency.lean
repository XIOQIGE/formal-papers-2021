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
public import Papers.arxiv_2104_01121.PaleyWienerIcc
public import Papers.arxiv_2104_01121.PaleyWienerSampling

import Papers.arxiv_2104_01121.PaleyWienerSamplingWitnesses

/-!
# Sufficiency of Local Finiteness and Sampling for Irregular Cauchy Gabor Frames

Formalization of the sufficiency implication `1) => 2)` of the Main Theorem of
`arXiv:2104.01121v2`: if $M \subset \mathbb{R}$ is a locally finite frequency set and
$\Lambda \subset \mathbb{R}$ is a sampling set for $PW_{[0, \beta(M)]}$, then for every
$w \in \mathbb{C}$ with $\mathrm{Re}\,w \neq 0$, the irregular Cauchy Gabor system
$\mathcal{G}(\Lambda, M) = \{e^{-2\pi i \mu t}/(t - \lambda - i w)\}_{(\lambda, \mu) \in
\Lambda \times M}$ forms a frame in $L^2(\mathbb{R}, \mathbb{C})$, proven under standard Lean
axioms.

## Main declarations

- Sufficiency theorems (`Papers.arxiv_2104_01121`):
  `isCauchyGaborFrameWith_of_locallyFinite_and_sampling`,
  `isCauchyGaborFrame_of_locallyFinite_and_sampling`.
- Source discrepancy counterexample (`Papers.arxiv_2104_01121`):
  `errata_label9_missing_two_pi_I_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`, lines 198–300):
- Main Theorem, `1) => 2)` (``–``):
  `isCauchyGaborFrameWith_of_locallyFinite_and_sampling`,
  `isCauchyGaborFrame_of_locallyFinite_and_sampling`.
- Equation `` prefactor counterexample (lines 231–241):
  `errata_label9_missing_two_pi_I_counterexample`.

## Formalization Notes

In equation `` (`main.tex`, lines 231–241), the displayed residue evaluation omits the
constant Cauchy integral prefactor $2\pi i$ (`2 * Real.pi * Complex.I`); see
`README.md#formalization-notes` and
`errata_label9_missing_two_pi_I_counterexample` for a concrete counterexample on genuine carriers
satisfying all standing assumptions. Because $|2\pi i| = 2\pi > 0$ is a nonzero constant, the
two-sided frame bounds rescale uniformly by $4\pi^2$ and the Main Theorem holds unchanged.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace Papers.arxiv_2104_01121

/-! ### 1. Frequency-Band Projection into `PW_{[0, \beta(M)]}` -/

private def bandPWBase {μ : ℤ → ℝ} (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    PaleyWienerIcc (μ k) (μ k + (μ (k + 1) - μ k)) :=
  PaleyWienerIcc.ofLp (Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f) (by
    simpa only [add_sub_cancel] using
      Lp.mem_paleyWienerSubmodule.mp (Lp.paleyWienerProj_mem (Set.Icc (μ k) (μ (k + 1))) f))

private def bandPW {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ}
    (hμ : StrictMono μ) (hrange : Set.range μ = M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) : PaleyWienerIcc 0 (maxGap M) :=
  PaleyWienerIcc.castLE (le_refl 0) (hM.gap_le_maxGap hμ hrange k)
    (modulateShiftEquiv (μ k) (μ (k + 1) - μ k) (bandPWBase f k))

private lemma norm_bandPW {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ}
    (hμ : StrictMono μ) (hrange : Set.range μ = M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    ‖bandPW hM hμ hrange f k‖ = ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ := by
  change ‖PaleyWienerIcc.castLE (le_refl 0) (hM.gap_le_maxGap hμ hrange k)
    (modulateShiftEquiv (μ k) (μ (k + 1) - μ k) (bandPWBase f k))‖ = _
  rw [(PaleyWienerIcc.castLE (le_refl 0) (hM.gap_le_maxGap hμ hrange k)).norm_map,
    (modulateShiftEquiv (μ k) (μ (k + 1) - μ k)).norm_map]
  change ‖bandPWBase f k‖ = _
  rw [← PaleyWienerIcc.norm_toLp]
  rfl

private lemma bandPW_apply {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ}
    (hμ : StrictMono μ) (hrange : Set.range μ = M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) (z : ℂ) :
    bandPW hM hμ hrange f k z =
      Complex.exp (-2 * Real.pi * Complex.I * (μ k : ℂ) * z) *
        ∫ ξ in Set.Icc (μ k) (μ (k + 1)),
          (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f)) ξ *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
  change (PaleyWienerIcc.castLE (le_refl 0) (hM.gap_le_maxGap hμ hrange k)
    (modulateShiftEquiv (μ k) (μ (k + 1) - μ k) (bandPWBase f k))) z = _
  rw [PaleyWienerIcc.castLE_apply, modulateShiftEquiv_apply, PaleyWienerIcc.coe_apply,
    evalEntire_def]
  have htoLp : (bandPWBase f k).toLp = Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f := rfl
  have heq : μ k + (μ (k + 1) - μ k) = μ (k + 1) := add_sub_cancel _ _
  simp only [htoLp, heq]

/-! ### 2. Triangular Pairing Between Conjugated Cauchy Atoms and Band Projections -/

private lemma inner_conjCauchyGaborAtomLp_paleyWienerProj_of_lt {w : ℂ} {hw : w.re ≠ 0}
    (hw_pos : 0 < w.re) {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℝ) {k n : ℤ} (hkn : k < n) :
    ⟪conjCauchyGaborAtomLp w hw lam (μ n),
      Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f⟫_ℂ = 0 := by
  set fk := Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f
  rw [inner_conjCauchyGaborAtomLp_eq_integral hw_pos, ← integral_indicator measurableSet_Ioi]
  have hsupp : ∀ᵐ ξ : ℝ, ξ ∉ Set.Icc (μ k) (μ (k + 1)) →
      (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ = 0 :=
    Lp.isPaleyWienerOn_iff.mp (Lp.mem_paleyWienerSubmodule.mp (Lp.paleyWienerProj_mem _ f))
  have hzero :
      (Set.Ioi (μ n)).indicator (fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - μ n : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((ξ - μ n : ℝ) : ℂ)) *
          (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ) =ᵐ[volume] fun _ : ℝ ↦ (0 : ℂ) := by
    filter_upwards [hsupp] with ξ hξ
    by_cases hmem : ξ ∈ Set.Ioi (μ n)
    · rw [Set.indicator_of_mem hmem]
      have hnot : ξ ∉ Set.Icc (μ k) (μ (k + 1)) := by
        intro hIcc
        have hle1 : μ (k + 1) ≤ μ n := hμ.monotone (Int.add_one_le_iff.mpr hkn)
        have hlt : μ n < ξ := Set.mem_Ioi.mp hmem
        linarith [hIcc.2]
      rw [hξ hnot, mul_zero]
    · rw [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hzero, integral_zero, mul_zero]

private lemma inner_conjCauchyGaborAtomLp_paleyWienerProj_of_le {w : ℂ} {hw : w.re ≠ 0}
    (hw_pos : 0 < w.re) {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ}
    (hμ : StrictMono μ) (hrange : Set.range μ = M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℝ) {k n : ℤ} (hnk : n ≤ k) :
    ⟪conjCauchyGaborAtomLp w hw lam (μ n),
      Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f⟫_ℂ =
      (2 * Real.pi * Complex.I *
        Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ))) *
        (Complex.exp (-2 * Real.pi * w * ((μ k - μ n : ℝ) : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
            bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w))) := by
  set fk := Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f
  set z : ℂ := (lam : ℂ) + Complex.I * w
  rw [inner_conjCauchyGaborAtomLp_eq_integral hw_pos, ← integral_indicator measurableSet_Ioi]
  have hsupp : ∀ᵐ ξ : ℝ, ξ ∉ Set.Icc (μ k) (μ (k + 1)) →
      (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ = 0 :=
    Lp.isPaleyWienerOn_iff.mp (Lp.mem_paleyWienerSubmodule.mp (Lp.paleyWienerProj_mem _ f))
  have hne_pt : ∀ᵐ ξ : ℝ, ξ ≠ μ k := compl_mem_ae_iff.mpr (measure_singleton (μ k))
  have hae_ind :
      (Set.Ioi (μ n)).indicator (fun ξ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - μ n : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * w * ((ξ - μ n : ℝ) : ℂ)) *
          (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ) =ᵐ[volume]
      (Set.Icc (μ k) (μ (k + 1))).indicator (fun ξ : ℝ ↦
        (Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
          Complex.exp (2 * Real.pi * w * (μ n : ℂ))) *
          ((Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z))) := by
    filter_upwards [hsupp, hne_pt] with ξ hξ hne
    by_cases hIcc : ξ ∈ Set.Icc (μ k) (μ (k + 1))
    · have hlt : μ n < ξ := lt_of_le_of_lt (hμ.monotone hnk)
        (lt_of_le_of_ne hIcc.1 hne.symm)
      rw [Set.indicator_of_mem hlt, Set.indicator_of_mem hIcc]
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - μ n : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * w * ((ξ - μ n : ℝ) : ℂ)) =
          (Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
            Complex.exp (2 * Real.pi * w * (μ n : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [z, Complex.ofReal_sub]
        calc 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * ((ξ : ℂ) - (μ n : ℂ)) +
              -2 * (Real.pi : ℂ) * w * ((ξ : ℂ) - (μ n : ℂ))
            = (-2 * (Real.pi : ℂ) * Complex.I * (μ n : ℂ) * (lam : ℂ) +
                2 * (Real.pi : ℂ) * w * (μ n : ℂ)) +
                (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (lam : ℂ) +
                  2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (ξ : ℂ) * w) := by
              rw [Complex.I_mul_I]; ring
          _ = -2 * (Real.pi : ℂ) * Complex.I * (μ n : ℂ) * (lam : ℂ) +
                2 * (Real.pi : ℂ) * w * (μ n : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * ((lam : ℂ) + Complex.I * w) := by
              ring
      calc Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * ((ξ - μ n : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * w * ((ξ - μ n : ℝ) : ℂ)) *
            (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ
          = ((Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
              Complex.exp (2 * Real.pi * w * (μ n : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z)) *
              (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ := by rw [hexp]
        _ = (Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
              Complex.exp (2 * Real.pi * w * (μ n : ℂ))) *
              ((Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ *
                Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z)) := by ring
    · rw [Set.indicator_of_notMem hIcc]
      by_cases hIoi : ξ ∈ Set.Ioi (μ n)
      · rw [Set.indicator_of_mem hIoi, hξ hIcc, mul_zero]
      · rw [Set.indicator_of_notMem hIoi]
  rw [integral_congr_ae hae_ind, integral_indicator measurableSet_Icc, integral_const_mul,
    bandPW_apply]
  have hexp_k :
      Complex.exp (-2 * Real.pi * w * ((μ k - μ n : ℝ) : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (μ k : ℂ) * z)) =
      Complex.exp (2 * Real.pi * w * (μ n : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hzero :
        -2 * (Real.pi : ℂ) * w * ((μ k - μ n : ℝ) : ℂ) +
          (2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * (lam : ℂ) +
            -2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * z) =
        2 * (Real.pi : ℂ) * w * (μ n : ℂ) := by
      simp only [z, Complex.ofReal_sub]
      calc -2 * (Real.pi : ℂ) * w * ((μ k : ℂ) - (μ n : ℂ)) +
            (2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * (lam : ℂ) +
              -2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * ((lam : ℂ) + Complex.I * w))
          = -2 * (Real.pi : ℂ) * w * (μ k : ℂ) + 2 * (Real.pi : ℂ) * w * (μ n : ℂ) -
              2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (μ k : ℂ) * w := by ring
        _ = 2 * (Real.pi : ℂ) * w * (μ n : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hzero]
  set I0 : ℂ := ∫ ξ in Set.Icc (μ k) (μ (k + 1)),
    (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z)
  calc 2 * (Real.pi : ℂ) * Complex.I *
        ((Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
          Complex.exp (2 * Real.pi * w * (μ n : ℂ))) * I0)
      = (2 * (Real.pi : ℂ) * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ))) *
          (Complex.exp (2 * Real.pi * w * (μ n : ℂ)) * I0) := by ring
    _ = (2 * (Real.pi : ℂ) * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ))) *
          ((Complex.exp (-2 * Real.pi * w * ((μ k - μ n : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (μ k : ℂ) * z))) * I0) := by
          rw [hexp_k]
    _ = (2 * (Real.pi : ℂ) * Complex.I *
          Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ))) *
          (Complex.exp (-2 * Real.pi * w * ((μ k - μ n : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
              (Complex.exp (-2 * Real.pi * Complex.I * (μ k : ℂ) * z) * I0))) := by ring

/-! ### 3. Vertically Shifted Sample Sequences in `ℓ²(ℤ)` and `ℓ²(Λ × ℤ)` -/

private lemma norm_modulate_bandPW_eq (w : ℂ) {M : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ℝ) (k : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
      bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ =
      ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ := by
  rw [norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * (lam : ℂ) =
      ((2 * Real.pi * μ k * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma summable_bandSample_prod {w : ℂ} (hw_pos : 0 < w.re) {M Λ : Set ℝ}
    (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun p : ℤ × ↥Λ ↦
      ‖bandPW hM hμ hrange f p.1 ((p.2 : ℂ) + Complex.I * w)‖ ^ 2) := by
  let Bw : ℝ := B * Real.exp (4 * Real.pi * w.re * maxGap M)
  have hsum_f :
      Summable (fun k : ℤ ↦ Bw * ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ ^ 2) :=
    (hasSum_norm_paleyWienerProj_Icc_sq hμ (hM.tendsto_atTop hμ hrange)
      (hM.tendsto_atBot hμ hrange) f).summable.mul_left Bw
  refine (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
    ⟨fun k ↦ (hΛ.verticalShift w (bandPW hM hμ hrange f k)).1, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ ?_) hsum_f
  have hhi := (hΛ.verticalShift w (bandPW hM hμ hrange f k)).2.2
  rw [abs_of_pos hw_pos, norm_bandPW] at hhi
  exact hhi

private lemma memℓp_bandSampleSeq {w : ℂ} (hw_pos : 0 < w.re) {M Λ : Set ℝ}
    (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ↥Λ) :
    Memℓp (fun k : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
        bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)) 2 := by
  let g : ℤ × ↥Λ → ℝ := fun p ↦ ‖bandPW hM hμ hrange f p.1 ((p.2 : ℂ) + Complex.I * w)‖ ^ 2
  have hsum_lam : Summable (g ∘ fun k : ℤ ↦ (k, lam)) :=
    (summable_bandSample_prod hw_pos hM hμ hrange hΛ f).comp_injective
      (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hcongr : Summable (fun k : ℤ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
        bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        rw [norm_modulate_bandPW_eq]
        exact le_rfl) hsum_lam
  exact memℓp_gen (by simpa [Real.rpow_two] using hcongr)

private def bandSampleSeq {w : ℂ} (hw_pos : 0 < w.re) {M Λ : Set ℝ}
    (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ↥Λ) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun k : ℤ ↦
    Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
      bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w),
    memℓp_bandSampleSeq hw_pos hM hμ hrange hΛ f lam⟩

@[simp] private lemma bandSampleSeq_apply {w : ℂ} (hw_pos : 0 < w.re) {M Λ : Set ℝ}
    (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ↥Λ) (k : ℤ) :
    bandSampleSeq hw_pos hM hμ hrange hΛ f lam k =
      Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
        bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w) := rfl

private lemma hasSum_norm_sq_lp_int (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    HasSum (fun n : ℤ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa [Real.rpow_two] using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private lemma summable_and_bounds_bandSampleSeq {w : ℂ} (hw_pos : 0 < w.re) {M Λ : Set ℝ}
    (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ) (hrange : Set.range μ = M)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun lam : ↥Λ ↦ ‖bandSampleSeq hw_pos hM hμ hrange hΛ f lam‖ ^ 2) ∧
    (A * Real.exp (-4 * Real.pi * w.re * maxGap M)) * ‖f‖ ^ 2 ≤
      (∑' lam : ↥Λ, ‖bandSampleSeq hw_pos hM hμ hrange hΛ f lam‖ ^ 2) ∧
    (∑' lam : ↥Λ, ‖bandSampleSeq hw_pos hM hμ hrange hΛ f lam‖ ^ 2) ≤
      (B * Real.exp (4 * Real.pi * w.re * maxGap M)) * ‖f‖ ^ 2 := by
  have hprod : Summable (fun p : ℤ × ↥Λ ↦
      ‖bandPW hM hμ hrange f p.1 ((p.2 : ℂ) + Complex.I * w)‖ ^ 2) :=
    summable_bandSample_prod hw_pos hM hμ hrange hΛ f
  have hprod_swap : Summable (fun q : ↥Λ × ℤ ↦
      ‖bandPW hM hμ hrange f q.2 ((q.1 : ℂ) + Complex.I * w)‖ ^ 2) :=
    (Equiv.prodComm ℤ ↥Λ).summable_iff.mp hprod
  have hlam_eq : ∀ lam : ↥Λ, ‖bandSampleSeq hw_pos hM hμ hrange hΛ f lam‖ ^ 2 =
      ∑' k : ℤ, ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2 := fun lam ↦ by
    rw [← (hasSum_norm_sq_lp_int (bandSampleSeq hw_pos hM hμ hrange hΛ f lam)).tsum_eq]
    congr 1; ext k; rw [bandSampleSeq_apply, norm_modulate_bandPW_eq]
  have hsum_lam : Summable (fun lam : ↥Λ ↦ ‖bandSampleSeq hw_pos hM hμ hrange hΛ f lam‖ ^ 2) := by
    simp_rw [hlam_eq]
    exact ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hprod_swap).2
  have hcomm : (∑' lam : ↥Λ, ‖bandSampleSeq hw_pos hM hμ hrange hΛ f lam‖ ^ 2) =
      ∑' k : ℤ, ∑' lam : ↥Λ, ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2 := by
    simp_rw [hlam_eq]
    exact (Summable.tsum_comm
      (f := fun (lam : ↥Λ) (k : ℤ) ↦ ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2)
      hprod_swap).symm
  set Aw : ℝ := A * Real.exp (-4 * Real.pi * w.re * maxGap M)
  set Bw : ℝ := B * Real.exp (4 * Real.pi * w.re * maxGap M)
  have hfk_sum : HasSum (fun k : ℤ ↦ ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ ^ 2)
      (‖f‖ ^ 2) :=
    hasSum_norm_paleyWienerProj_Icc_sq hμ (hM.tendsto_atTop hμ hrange)
      (hM.tendsto_atBot hμ hrange) f
  have hsum_k_inner : Summable (fun k : ℤ ↦
      ∑' lam : ↥Λ, ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2) :=
    ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mp hprod).2
  have hlo_k : ∀ k : ℤ,
      Aw * ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ ^ 2 ≤
        ∑' lam : ↥Λ, ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2 := fun k ↦ by
    have h := (hΛ.verticalShift w (bandPW hM hμ hrange f k)).2.1
    rw [abs_of_pos hw_pos, norm_bandPW] at h
    exact h
  have hhi_k : ∀ k : ℤ,
      (∑' lam : ↥Λ, ‖bandPW hM hμ hrange f k ((lam : ℂ) + Complex.I * w)‖ ^ 2) ≤
        Bw * ‖Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f‖ ^ 2 := fun k ↦ by
    have h := (hΛ.verticalShift w (bandPW hM hμ hrange f k)).2.2
    rw [abs_of_pos hw_pos, norm_bandPW] at h
    exact h
  refine ⟨hsum_lam, ?_, ?_⟩
  · rw [hcomm, ← hfk_sum.tsum_eq, ← tsum_mul_left]
    exact (hfk_sum.summable.mul_left Aw).tsum_le_tsum hlo_k hsum_k_inner
  · rw [hcomm, ← hfk_sum.tsum_eq, ← tsum_mul_left]
    exact hsum_k_inner.tsum_le_tsum hhi_k (hfk_sum.summable.mul_left Bw)

/-! ### 4. Band-Operator Factorization of Frame Coefficients (`Re w > 0`) -/

private lemma norm_inner_conjCauchyGaborAtomLp_eq {w : ℂ} {hw : w.re ≠ 0} (hw_pos : 0 < w.re)
    {M Λ : Set ℝ} (hM : IsLocallyFiniteFreqSet M) {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (hrange : Set.range μ = M) (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (lam : ↥Λ) (n : ℤ) :
    ‖⟪conjCauchyGaborAtomLp w hw lam (μ n), f⟫_ℂ‖ =
      (2 * Real.pi) *
        ‖(cauchyBandMatrixEquiv w hw_pos μ hμ hsep
          (bandSampleSeq hw_pos hM hμ hrange hΛ f lam)) n‖ := by
  let L := innerSL ℂ (conjCauchyGaborAtomLp w hw lam (μ n))
  have hf_sum : HasSum (fun k : ℤ ↦ L (Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f)) (L f) :=
    L.hasSum (hasSum_paleyWienerProj_Icc hμ (hM.tendsto_atTop hμ hrange)
      (hM.tendsto_atBot hμ hrange) f)
  let φ : ℕ → ℤ := fun j ↦ n + (j : ℤ)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ Int.ofNat.inj (add_left_cancel hij)
  have houtside : ∀ k ∉ Set.range φ,
      L (Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f) = 0 := by
    intro k hk
    have hkn : k < n := by
      by_contra hnot
      push Not at hnot
      exact hk ⟨(k - n).toNat, by dsimp only [φ]; omega⟩
    exact inner_conjCauchyGaborAtomLp_paleyWienerProj_of_lt hw_pos hμ f lam hkn
  have hnat_sum : HasSum
      (fun j : ℕ ↦ L (Lp.paleyWienerProj (Set.Icc (μ (n + (j : ℤ))) (μ (n + (j : ℤ) + 1))) f))
      (L f) :=
    (hφ_inj.hasSum_iff houtside).mpr hf_sum
  set Cn : ℂ := 2 * Real.pi * Complex.I *
    Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ))
  have hterm_j : ∀ j : ℕ,
      L (Lp.paleyWienerProj (Set.Icc (μ (n + (j : ℤ))) (μ (n + (j : ℤ) + 1))) f) =
        Cn * (Complex.exp (-2 * Real.pi * w * ((μ (n + (j : ℤ)) - μ n : ℝ) : ℂ)) *
          bandSampleSeq hw_pos hM hμ hrange hΛ f lam (n + (j : ℤ))) := fun j ↦ by
    have hle : n ≤ n + (j : ℤ) := by omega
    exact inner_conjCauchyGaborAtomLp_paleyWienerProj_of_le hw_pos hM hμ hrange f lam hle
  have hinner_eq : ⟪conjCauchyGaborAtomLp w hw lam (μ n), f⟫_ℂ =
      Cn * (cauchyBandMatrixEquiv w hw_pos μ hμ hsep
        (bandSampleSeq hw_pos hM hμ hrange hΛ f lam)) n := by
    change L f = _
    rw [← hnat_sum.tsum_eq]
    simp_rw [hterm_j]
    rw [tsum_mul_left, cauchyBandMatrixEquiv_apply]
  have hCn_norm : ‖Cn‖ = 2 * Real.pi := by
    dsimp only [Cn]
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      show -2 * (Real.pi : ℂ) * Complex.I * (μ n : ℂ) * (lam : ℂ) =
        ((-2 * Real.pi * μ n * lam : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hinner_eq, norm_mul, hCn_norm]

private lemma quarter_le_opNorm_cauchyBandMatrixEquiv_sq {w : ℂ} (hw_pos : 0 < w.re)
    {μ : ℤ → ℝ} (hμ : StrictMono μ)
    (hsep : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℤ, 1 ≤ μ (n + (N : ℤ)) - μ n) :
    (1 / 4 : ℝ) ≤
      ‖(cauchyBandMatrixEquiv w hw_pos μ hμ hsep :
        lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖ ^ 2 := by
  let e : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ)
  have he : ‖e‖ = 1 := by
    rw [show e = lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) from rfl,
      lp.norm_single (E := fun _ : ℤ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact norm_one
  have hlo := quarter_mul_norm_sq_le_cauchyBandMatrixEquiv w hw_pos μ hμ hsep e
  have hhi := norm_cauchyBandMatrixEquiv_sq_le w hw_pos μ hμ hsep e
  rw [he, one_pow, mul_one] at hlo hhi
  linarith

private theorem isCauchyGaborFrameWith_of_locallyFinite_and_sampling_pos {w : ℂ}
    {hw : w.re ≠ 0} (hw_pos : 0 < w.re) {M Λ : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    {A B : ℝ} (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B) :
    ∃ A_frame B_frame : ℝ, IsCauchyGaborFrameWith w hw Λ M A_frame B_frame := by
  rcases (isLocallyFiniteFreqSet_iff.mp hM).1 with ⟨μ, hμ, hrange, _⟩
  have hsep := hM.exists_nat_sep_ge_one hμ hrange
  let T := cauchyBandMatrixEquiv w hw_pos μ hμ hsep
  let normT : ℝ := ‖(T : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)‖
  let Aw : ℝ := A * Real.exp (-4 * Real.pi * w.re * maxGap M)
  let Bw : ℝ := B * Real.exp (4 * Real.pi * w.re * maxGap M)
  let A_frame : ℝ := (2 * Real.pi) ^ 2 * (1 / 4 : ℝ) * Aw
  let B_frame : ℝ := (2 * Real.pi) ^ 2 * normT ^ 2 * Bw
  have hA_pos : 0 < A := hΛ.2.1
  have hAB : A ≤ B := hΛ.2.2.1
  have hgap_nonneg : 0 ≤ maxGap M := hM.maxGap_pos.le
  have hAw_pos : 0 < Aw := by dsimp only [Aw]; positivity
  have hA_frame_pos : 0 < A_frame := by dsimp only [A_frame]; positivity
  have hAw_le_Bw : Aw ≤ Bw := by
    dsimp only [Aw, Bw]
    refine mul_le_mul hAB (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (le_of_lt (lt_of_lt_of_le hA_pos hAB))
    have hnonneg : 0 ≤ 4 * Real.pi * w.re * maxGap M := by positivity
    linarith
  have hAB_frame : A_frame ≤ B_frame := by
    dsimp only [A_frame, B_frame]
    have hq : (1 / 4 : ℝ) ≤ normT ^ 2 := quarter_le_opNorm_cauchyBandMatrixEquiv_sq hw_pos hμ hsep
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (2 * Real.pi))
    exact mul_le_mul hq hAw_le_Bw hAw_pos.le (sq_nonneg normT)
  refine ⟨A_frame, B_frame,
    isCauchyGaborFrameWith_iff_conj.mpr ⟨hA_frame_pos, hAB_frame, fun f ↦ ?_⟩⟩
  let ω := bandSampleSeq hw_pos hM hμ hrange hΛ f
  obtain ⟨hsum_ω, hlo_ω, hhi_ω⟩ := summable_and_bounds_bandSampleSeq hw_pos hM hμ hrange hΛ f
  have hT_inner : ∀ lam : ↥Λ,
      Summable (fun n : ℤ ↦ (2 * Real.pi) ^ 2 * ‖T (ω lam) n‖ ^ 2) ∧
      (∑' n : ℤ, (2 * Real.pi) ^ 2 * ‖T (ω lam) n‖ ^ 2) = (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2 :=
    fun lam ↦ by
      have hs := (hasSum_norm_sq_lp_int (T (ω lam))).mul_left ((2 * Real.pi) ^ 2)
      exact ⟨hs.summable, hs.tsum_eq⟩
  have hprod_T : Summable (fun q : ↥Λ × ℤ ↦ (2 * Real.pi) ^ 2 * ‖T (ω q.1) q.2‖ ^ 2) := by
    refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun lam ↦ (hT_inner lam).1, ?_⟩
    simp_rw [fun lam ↦ (hT_inner lam).2]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun lam ↦ ?_)
      (hsum_ω.mul_left ((2 * Real.pi) ^ 2 * normT ^ 2))
    have hle := norm_cauchyBandMatrixEquiv_sq_le w hw_pos μ hμ hsep (ω lam)
    calc (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 * (normT ^ 2 * ‖ω lam‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = ((2 * Real.pi) ^ 2 * normT ^ 2) * ‖ω lam‖ ^ 2 := by ring
  let eμ : ℤ ≃ ↥M := Equiv.ofBijective (fun n : ℤ ↦ (⟨μ n, hrange ▸ ⟨n, rfl⟩⟩ : ↥M))
    ⟨fun _ _ h ↦ hμ.injective (Subtype.ext_iff.mp h),
     fun ⟨_, hy⟩ ↦ let ⟨n, hn⟩ := hrange ▸ hy; ⟨n, Subtype.ext hn⟩⟩
  let σ : ↥Λ × ℤ ≃ ↥Λ × ↥M := Equiv.prodCongr (Equiv.refl ↥Λ) eμ
  have hterm_σ : ∀ q : ↥Λ × ℤ,
      ‖⟪conjCauchyGaborAtomLp w hw (σ q).1 (σ q).2, f⟫_ℂ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * ‖T (ω q.1) q.2‖ ^ 2 := fun ⟨lam, n⟩ ↦ by
    change ‖⟪conjCauchyGaborAtomLp w hw lam (μ n), f⟫_ℂ‖ ^ 2 = _
    rw [norm_inner_conjCauchyGaborAtomLp_eq hw_pos hM hμ hrange hsep hΛ f lam n, mul_pow]
  have hsum_M : Summable (fun p : ↥Λ × ↥M ↦ ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) :=
    σ.summable_iff.mp (hprod_T.congr fun q ↦ (hterm_σ q).symm)
  have htsum_M : (∑' p : ↥Λ × ↥M, ‖⟪conjCauchyGaborAtomLp w hw p.1 p.2, f⟫_ℂ‖ ^ 2) =
      ∑' lam : ↥Λ, (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2 := by
    have hcongr1 :
        (∑' q : ↥Λ × ℤ, ‖⟪conjCauchyGaborAtomLp w hw (σ q).1 (σ q).2, f⟫_ℂ‖ ^ 2) =
          ∑' q : ↥Λ × ℤ, (2 * Real.pi) ^ 2 * ‖T (ω q.1) q.2‖ ^ 2 := by
      congr 1; ext q; exact hterm_σ q
    exact (σ.tsum_eq _).symm.trans (hcongr1.trans
      (hprod_T.tsum_prod.trans (by congr 1; ext lam; exact (hT_inner lam).2)))
  have hsum_T_lam : Summable (fun lam : ↥Λ ↦ (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2) := by
    simp_rw [← fun lam ↦ (hT_inner lam).2]
    exact ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hprod_T).2
  refine ⟨hsum_M, ?_, ?_⟩
  · rw [htsum_M]
    calc A_frame * ‖f‖ ^ 2
        = ((2 * Real.pi) ^ 2 * (1 / 4 : ℝ)) * (Aw * ‖f‖ ^ 2) := by dsimp only [A_frame]; ring
      _ ≤ ((2 * Real.pi) ^ 2 * (1 / 4 : ℝ)) * (∑' lam : ↥Λ, ‖ω lam‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlo_ω (by positivity)
      _ = ∑' lam : ↥Λ, ((2 * Real.pi) ^ 2 * (1 / 4 : ℝ)) * ‖ω lam‖ ^ 2 := tsum_mul_left.symm
      _ ≤ ∑' lam : ↥Λ, (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2 := by
          refine (hsum_ω.mul_left ((2 * Real.pi) ^ 2 * (1 / 4 : ℝ))).tsum_le_tsum
            (fun lam ↦ ?_) hsum_T_lam
          calc ((2 * Real.pi) ^ 2 * (1 / 4 : ℝ)) * ‖ω lam‖ ^ 2
              = (2 * Real.pi) ^ 2 * ((1 / 4 : ℝ) * ‖ω lam‖ ^ 2) := by ring
            _ ≤ (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (quarter_mul_norm_sq_le_cauchyBandMatrixEquiv w hw_pos μ hμ hsep (ω lam))
                  (sq_nonneg _)
  · rw [htsum_M]
    calc (∑' lam : ↥Λ, (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2)
        ≤ ∑' lam : ↥Λ, ((2 * Real.pi) ^ 2 * normT ^ 2) * ‖ω lam‖ ^ 2 := by
          refine hsum_T_lam.tsum_le_tsum (fun lam ↦ ?_)
            (hsum_ω.mul_left ((2 * Real.pi) ^ 2 * normT ^ 2))
          calc (2 * Real.pi) ^ 2 * ‖T (ω lam)‖ ^ 2
              ≤ (2 * Real.pi) ^ 2 * (normT ^ 2 * ‖ω lam‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (norm_cauchyBandMatrixEquiv_sq_le w hw_pos μ hμ hsep (ω lam))
                  (sq_nonneg _)
            _ = ((2 * Real.pi) ^ 2 * normT ^ 2) * ‖ω lam‖ ^ 2 := by ring
      _ = ((2 * Real.pi) ^ 2 * normT ^ 2) * (∑' lam : ↥Λ, ‖ω lam‖ ^ 2) := tsum_mul_left
      _ ≤ ((2 * Real.pi) ^ 2 * normT ^ 2) * (Bw * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hhi_ω (by positivity)
      _ = B_frame * ‖f‖ ^ 2 := by dsimp only [B_frame]; ring

/-! ### 5. Sufficiency Direction `1) => 2)` of the Main Theorem -/

/-- **Sufficiency (`1) => 2)` of the Main Theorem, explicit frame bounds):**
if `M ⊆ ℝ` is a locally finite frequency set and `Λ ⊆ ℝ` is an `(A, B)`-sampling set for
`PW_{[0, maxGap M]}`, then for every `w : ℂ` with `w.re ≠ 0`, the irregular Cauchy Gabor system
`cauchyGaborSystemLp w hw Λ M` forms an `(A_frame, B_frame)`-frame in `L²(ℝ, ℂ)`. -/
theorem isCauchyGaborFrameWith_of_locallyFinite_and_sampling {w : ℂ} (hw : w.re ≠ 0)
    {M Λ : Set ℝ} (hM : IsLocallyFiniteFreqSet M) {A B : ℝ}
    (hΛ : IsPaleyWienerSamplingSetWith (maxGap M) Λ A B) :
    ∃ A_frame B_frame : ℝ, IsCauchyGaborFrameWith w hw Λ M A_frame B_frame := by
  rcases lt_or_gt_of_ne hw with hneg | hpos
  · have hw' : (-w).re ≠ 0 := by simp [hw]
    have hpos' : 0 < (-w).re := by simp [hneg]
    have hM' : IsLocallyFiniteFreqSet (-M) := isLocallyFiniteFreqSet_neg_iff.mpr hM
    have hΛ' : IsPaleyWienerSamplingSetWith (maxGap (-M)) (-Λ) A B := by
      rw [maxGap_neg, isPaleyWienerSamplingSetWith_neg_iff]
      exact hΛ
    obtain ⟨A_frame, B_frame, hf'⟩ :=
      isCauchyGaborFrameWith_of_locallyFinite_and_sampling_pos (hw := hw') hpos' hM' hΛ'
    exact ⟨A_frame, B_frame, (isCauchyGaborFrameWith_neg_iff hw hw').mp hf'⟩
  · exact isCauchyGaborFrameWith_of_locallyFinite_and_sampling_pos (hw := hw) hpos hM hΛ

/-- **Sufficiency (`1) => 2)` of the Main Theorem):**
if `M ⊆ ℝ` is a locally finite frequency set and `Λ ⊆ ℝ` is a sampling set for
`PW_{[0, maxGap M]}`, then for every `w : ℂ` with `w.re ≠ 0`, the irregular Cauchy Gabor system
`cauchyGaborSystemLp w hw Λ M` forms a frame in `L²(ℝ, ℂ)`. -/
theorem isCauchyGaborFrame_of_locallyFinite_and_sampling {w : ℂ} (hw : w.re ≠ 0)
    {M Λ : Set ℝ} (hM : IsLocallyFiniteFreqSet M)
    (hΛ : IsPaleyWienerSamplingSet (maxGap M) Λ) :
    IsCauchyGaborFrame w hw Λ M := by
  obtain ⟨A, B, hΛ'⟩ := hΛ
  exact isCauchyGaborFrame_iff.mpr (isCauchyGaborFrameWith_of_locallyFinite_and_sampling hw hM hΛ')

/-! ### 6. Source Discrepancy Witness for Equation `` -/

/-- Counterexample showing that under all standing sufficiency assumptions (`0 < w.re`, locally
finite `M` enumerated by `μ`, `PW_{[0, maxGap M]}`-sampling set `Λ`, `lam ∈ Λ`, `f ≠ 0`, and
`n ≤ k`), the Cauchy band-pairing integral equals `2π i` times the residue expression and strictly
differs (both in value and in modulus) from the unscaled expression without `2π i`. -/
theorem errata_label9_missing_two_pi_I_counterexample :
    ∃ (M Λ : Set ℝ) (μ : ℤ → ℝ) (w : ℂ) (hw : w.re ≠ 0) (lam : ℝ)
      (f : Lp ℂ 2 (volume : Measure ℝ)) (n k : ℤ) (hk : PaleyWienerIcc 0 (maxGap M)),
      IsLocallyFiniteFreqSet M ∧
      StrictMono μ ∧
      Set.range μ = M ∧
      IsPaleyWienerSamplingSet (maxGap M) Λ ∧
      0 < w.re ∧
      lam ∈ Λ ∧
      f ≠ 0 ∧
      n ≤ k ∧
      ((hk.toLp : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (μ k : ℂ) * (t : ℂ)) *
          (Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f : ℝ → ℂ) t) ∧
      Integrable (fun t : ℝ ↦
        hk (t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) volume ∧
      ⟪conjCauchyGaborAtomLp w hw lam (μ n),
        Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f⟫_ℂ =
        (∫ t : ℝ,
          hk (t : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
            ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) ∧
      (∫ t : ℝ,
        hk (t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) =
        (2 * Real.pi * Complex.I) *
          (Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
            hk ((lam : ℂ) + Complex.I * w) *
            Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
            Complex.exp (2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ))) ∧
      (∫ t : ℝ,
        hk (t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) ≠
        Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
          hk ((lam : ℂ) + Complex.I * w) *
          Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
          Complex.exp (2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) ∧
      ‖∫ t : ℝ,
        hk (t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w))‖ ≠
        ‖Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
          hk ((lam : ℂ) + Complex.I * w) *
          Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
          Complex.exp (2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ))‖ := by
  let M : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let Λ : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let μ : ℤ → ℝ := Int.cast
  let w : ℂ := 1
  have hw : w.re ≠ 0 := by simp [w]
  have hw_pos : 0 < w.re := by simp [w]
  let lam : ℝ := 1
  let n : ℤ := 0
  let k : ℤ := 1
  have hM : IsLocallyFiniteFreqSet M := isLocallyFiniteFreqSet_range_int
  have hμ : StrictMono μ := Int.cast_strictMono
  have hrange : Set.range μ = M := rfl
  have hΛ : IsPaleyWienerSamplingSet (maxGap M) Λ := by
    dsimp only [M, Λ]
    rw [maxGap_range_int]
    exact ⟨1, 1, isPaleyWienerSamplingSetWith_int⟩
  have hlam : lam ∈ Λ := ⟨1, Int.cast_one⟩
  have hnk : n ≤ k := by decide
  let ν : Measure ℝ := volume.restrict (Set.Icc (μ k) (μ (k + 1)))
  let ψ : ℝ → ℂ := fun ξ ↦ Complex.exp (-2 * Real.pi * Complex.I * (lam : ℂ) * (ξ : ℂ))
  have hψ : MemLp ψ 2 ν := by
    have : Fact (volume (Set.Icc (μ k) (μ (k + 1))) < ⊤) := ⟨measure_Icc_lt_top⟩
    refine MemLp.of_bound (by unfold ψ; fun_prop) 1 (.of_forall fun ξ ↦ ?_)
    dsimp only [ψ]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * (ξ : ℂ) =
      ((-2 * Real.pi * lam * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let g₀ : PaleyWienerIcc (μ k) (μ (k + 1)) :=
    (PaleyWienerIcc.fourierEquiv (μ k) (μ (k + 1))).symm (hψ.toLp ψ)
  let f : Lp ℂ 2 (volume : Measure ℝ) := g₀.toLp
  let fk : Lp ℂ 2 (volume : Measure ℝ) := Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f
  have hfk_eq : fk = g₀.toLp :=
    Lp.paleyWienerProj_eq_self_iff.mpr g₀.isPaleyWienerOn_toLp
  let hk : PaleyWienerIcc 0 (maxGap M) := bandPW hM hμ hrange f k
  have hhk_toLp : (hk.toLp : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (μ k : ℂ) * (t : ℂ)) * (fk : ℝ → ℂ) t := by
    have h1 : hk.toLp = Gabor.modulateLp (-μ k) fk := by
      change (PaleyWienerIcc.castLE _ _ (modulateShiftEquiv _ _ (bandPWBase f k))).toLp = _
      rw [PaleyWienerIcc.toLp_castLE, toLp_modulateShiftEquiv]
      rfl
    rw [h1]
    filter_upwards [Gabor.coeFn_modulateLp (-μ k) fk] with t ht
    rw [ht, Gabor.modulateFun_apply, Complex.ofReal_neg]
    ring
  have hΦ_ae : (fun t : ℝ ↦
      hk (t : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
        ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) =ᵐ[volume]
      fun t : ℝ ↦ fk t * cauchyGaborAtomFun w lam (μ n) t := by
    filter_upwards [coeFn_toLp_ae_eq_evalEntire hk, hhk_toLp] with t hev hmod
    rw [PaleyWienerIcc.coe_apply, ← hev, hmod, cauchyGaborAtomFun_apply]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * (t : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ n : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * (t : ℂ)) * fk t) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w))
        = fk t * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ k : ℂ) * (t : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ))) /
            ((t : ℂ) - (lam : ℂ) - Complex.I * w) := by
          congr 1 <;> ring
      _ = fk t * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ n : ℂ) * (t : ℂ)) /
            ((t : ℂ) - (lam : ℂ) - Complex.I * w)) := by
          rw [hexp, mul_div_assoc]
  have hint_Φ : Integrable (fun t : ℝ ↦
      hk (t : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
        ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) volume :=
    (integrable_mul_cauchyGaborAtomFun hw lam (μ n) fk).congr hΦ_ae.symm
  have hinner_eq_int : ⟪conjCauchyGaborAtomLp w hw lam (μ n), fk⟫_ℂ =
      ∫ t : ℝ,
        hk (t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w)) := by
    rw [inner_conjCauchyGaborAtomLp_eq_time_integral]
    exact integral_congr_ae hΦ_ae.symm
  let R : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * (μ n : ℂ) * (lam : ℂ)) *
      hk ((lam : ℂ) + Complex.I * w) *
      Complex.exp (2 * Real.pi * Complex.I * (μ k : ℂ) * (lam : ℂ)) *
      Complex.exp (2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ))
  have hint_eq_two_pi_I :
      (∫ t : ℝ,
        hk (t : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
          ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) =
        (2 * Real.pi * Complex.I) * R := by
    rw [← hinner_eq_int]
    change ⟪conjCauchyGaborAtomLp w hw lam (μ n),
      Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f⟫_ℂ = _
    rw [inner_conjCauchyGaborAtomLp_paleyWienerProj_of_le hw_pos hM hμ hrange f lam hnk]
    dsimp only [hk, R]
    have hexp_sub : Complex.exp (-2 * Real.pi * w * ((μ k - μ n : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * w * ((μ n - μ k : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_sub]
    ring
  have hhk_nz : hk ((lam : ℂ) + Complex.I * w) ≠ 0 := by
    dsimp only [hk]
    rw [bandPW_apply]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    have hF_ae : ⇑(Lp.fourierTransformₗᵢ ℝ ℂ fk) =ᵐ[ν] ψ := by
      rw [hfk_eq]
      refine (PaleyWienerIcc.coeFn_fourierEquiv (μ k) (μ (k + 1)) g₀).symm.trans ?_
      dsimp only [g₀]
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hψ.coeFn_toLp
    have hint_congr :
        (∫ ξ in Set.Icc (μ k) (μ (k + 1)),
          (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((lam : ℂ) + Complex.I * w))) =
        ∫ ξ in Set.Icc (1 : ℝ) 2, ((Real.exp (-2 * Real.pi * ξ) : ℝ) : ℂ) := by
      have hIcc : Set.Icc (μ k) (μ (k + 1)) = Set.Icc (1 : ℝ) 2 := by
        dsimp only [μ, k]; norm_num
      have hae : (fun ξ : ℝ ↦
          (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((lam : ℂ) + Complex.I * w)))
          =ᵐ[ν] fun ξ : ℝ ↦ ((Real.exp (-2 * Real.pi * ξ) : ℝ) : ℂ) := by
        filter_upwards [hF_ae] with ξ hξ
        rw [hξ]
        dsimp only [ψ, w]
        rw [← Complex.exp_add, Complex.ofReal_exp]
        congr 1
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        push_cast
        linear_combination 2 * (Real.pi : ℂ) * (ξ : ℂ) * hI2
      exact (integral_congr_ae hae).trans (by dsimp only [ν]; rw [hIcc])
    change (∫ ξ in Set.Icc (μ k) (μ (k + 1)),
      (Lp.fourierTransformₗᵢ ℝ ℂ fk) ξ *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * ((lam : ℂ) + Complex.I * w))) ≠ 0
    rw [hint_congr, integral_complex_ofReal, Complex.ofReal_ne_zero]
    have hlo : ∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-4 * Real.pi) ≤
        ∫ ξ in Set.Icc (1 : ℝ) 2, Real.exp (-2 * Real.pi * ξ) := by
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-2 * Real.pi * ξ)).integrableOn_Icc
        measurableSet_Icc fun ξ hξ ↦ ?_
      rw [Real.exp_le_exp]
      nlinarith [Real.pi_pos, hξ.2]
    have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, Real.exp (-4 * Real.pi) = Real.exp (-4 * Real.pi) := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc]
      norm_num
    have hpos : 0 < Real.exp (-4 * Real.pi) := Real.exp_pos _
    linarith
  have hf_nz : f ≠ 0 := by
    intro hf0
    apply hhk_nz
    have hbase0 : bandPWBase (μ := μ) f k = 0 := by
      apply PaleyWienerIcc.ext
      change Lp.paleyWienerProj (Set.Icc (μ k) (μ (k + 1))) f = 0
      rw [hf0, map_zero]
    have hhk0 : hk = 0 := by
      change PaleyWienerIcc.castLE _ _ (modulateShiftEquiv _ _ (bandPWBase (μ := μ) f k)) = 0
      rw [hbase0, map_zero, map_zero]
    rw [hhk0, PaleyWienerIcc.zero_apply]
  have hR_nz : R ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hhk_nz) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  have hneq : (∫ t : ℝ,
      hk (t : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
        ((t : ℂ) - ((lam : ℂ) + Complex.I * w))) ≠ R := by
    rw [hint_eq_two_pi_I]
    intro heq
    have h1 : 2 * (Real.pi : ℂ) * Complex.I = 1 :=
      mul_right_cancel₀ hR_nz (heq.trans (one_mul R).symm)
    have hre := congrArg Complex.re h1
    simp at hre
  have hnorm_neq : ‖∫ t : ℝ,
      hk (t : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((μ n - μ k : ℝ) : ℂ) * (t : ℂ)) /
        ((t : ℂ) - ((lam : ℂ) + Complex.I * w))‖ ≠ ‖R‖ := by
    rw [hint_eq_two_pi_I, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    intro heq
    have hnormR : ‖R‖ ≠ 0 := norm_ne_zero_iff.mpr hR_nz
    have h1 : 2 * Real.pi = 1 := mul_right_cancel₀ hnormR (heq.trans (one_mul ‖R‖).symm)
    linarith [Real.two_le_pi]
  exact ⟨M, Λ, μ, w, hw, lam, f, n, k, hk, hM, hμ, hrange, hΛ, hw_pos, hlam, hf_nz, hnk,
    hhk_toLp, hint_Φ, hinner_eq_int, hint_eq_two_pi_I, hneq, hnorm_neq⟩

end Papers.arxiv_2104_01121

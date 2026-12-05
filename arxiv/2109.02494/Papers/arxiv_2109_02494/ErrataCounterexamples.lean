module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.BeyondV
public import Papers.arxiv_2109_02494.QuadratureError
public import Papers.arxiv_2109_02494.Reconstruction
public import Papers.arxiv_2109_02494.SamplingAlgorithm

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2109_02494.ExplicitDecay
import Papers.arxiv_2109_02494.ThetaReciprocal

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies (`arXiv:2109.02494v4`)

Machine-checked counterexamples on genuine carriers satisfying all standing and local assumptions
of Grohs–Liehr (*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`), documented under
`## Formalization Notes` in `Papers/arxiv_2109_02494/README.md`:

1. **Discrepancy 1 (`erratum1_prop_tensorproduct_part2_counterexample`, `main.tex:495`)**:
   Proposition 3.1 Part (2) assumes agreement of tensor products on the one-sided segment
   $D^r = \{(p + \omega, \omega) : 0 \le \omega \le r\}$ and concludes phase agreement for all
   $|\omega| \le r$. Continuous bounded signals $f, h : \mathbb{R} \to \mathbb{C}$ refute this on
   $[p - r, p)$.
2. **Discrepancy 2 (`erratum2_eq_lambda_sign_counterexample`, `main.tex:635`, Eq. (22))**:
   Equation (22) writes $\sqrt{2} e^{-\omega^2/(4\sigma^2)} T_{\omega/2}\mathcal{F}^{-1}\Lambda$
   with a minus sign in the Gaussian prefactor instead of $+\omega^2/(4\sigma^2)$, scaling the
   biorthogonal inner product and series by $e^{-\omega^2/(2\sigma^2)} \neq 1$ for every
   $\sigma, \beta > 0$ and $\omega \neq 0$.
3. **Discrepancy 3 (`erratum3a_beyond_V_nyquist_counterexample` and
   `erratum3b_beyond_V_sign_counterexample`, `main.tex:1370, 1375, 1390`)**:
   Section 4.4 (Proposition 4.12) defines $\mathcal{P}_\omega(f)$ with $e^{+2\pi i \omega h j}$ and
   states that $\mathcal{P}_\omega(f)$ equals the orthogonal projection of $f_\omega$ onto
   $V_{\beta/2}^2(\varphi^\sigma_\omega)$ for all $\omega \in \mathbb{R}$. Both the omitted Nyquist
   bound $|\omega| \le \frac{1}{2h}$ and the $+2\pi i \omega h j$ sign fail on genuine signals in
   $L^4[-a, a]$.
4. **Discrepancy 4 (`erratum4a_step_count_even_J` and
   `erratum4b_genuine_signal_part1_counterexample`, `main.tex:1285-1313`)**:
   Theorem 4.9 (`thm:numerical_sampling`) Part (1) uses $J - 1 \le \frac{4s}{r}$ (which fails for
   even $J$) and $\frac{r\varepsilon}{4s} \le \varepsilon$ (which fails whenever $r > 4s$), allowing
   admissible noise to trigger false detections in Step 2 of Algorithm 1 on a genuine signal
   $f \in V_\beta^\infty(\varphi^\sigma)$ violating Condition **(P)**.
5. **Discrepancy 5 (`erratum5_paleyWiener_factor_counterexample`, `main.tex:1422`)**:
   Section 4.4 ("Band-limited signals") writes $|\mathcal{G}_\sigma f(x, t)| \le a
   \|\widehat{f}\|_{L^2[-a/2, a/2]} \|\widehat{\varphi^\sigma}\|_{L^\infty[t - a/2, t + a/2]}$ for
   $f \in PW_a^2(\mathbb{R})$, dropping the square root in $\sqrt{a} =
   \|\mathbf{1}_{[-a/2, a/2]}\|_{L^2}$. For $0 < a < 1$, genuine band-limited signals violate the
   bound with factor $a$.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set InnerProductSpace
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Discrepancy 1: Proposition 3.1 Part (2) One-Sided Segment Counterexample -/

/-- Counterexample showing that tensor-product agreement on the one-sided diagonal segment
$D^1 = \{(\omega, \omega) : 0 \le \omega \le 1\}$ with $f_0(0) \neq 0$ for continuous bounded
signals $f, h : \mathbb{R} \to \mathbb{C}$ does not imply agreement up to a unimodular phase on
the two-sided interval $[-1, 1]$. -/
theorem erratum1_prop_tensorproduct_part2_counterexample :
    ∃ f h : ℝ → ℂ,
      Continuous f ∧ Continuous h ∧
      (∀ t : ℝ, ‖f t‖ ≤ 1) ∧ (∀ t : ℝ, ‖h t‖ ≤ 1) ∧
      tensorProd f 0 0 ≠ 0 ∧
      (∀ ω ∈ Set.Icc (0 : ℝ) 1, tensorProd h ω (0 + ω) = tensorProd f ω (0 + ω)) ∧
      ¬ SameUpToPhaseOn (Set.Icc (0 - 1 : ℝ) (0 + 1)) f h := by
  let f : ℝ → ℂ := fun _ ↦ 1
  let h : ℝ → ℂ := fun t ↦ ((min 1 (max 0 (1 + t)) : ℝ) : ℂ)
  have hf_cont : Continuous f := continuous_const
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hf_bd : ∀ t : ℝ, ‖f t‖ ≤ 1 := fun _ ↦ by simp [f]
  have hh_bd : ∀ t : ℝ, ‖h t‖ ≤ 1 := fun t ↦ by
    dsimp only [h]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 _))]
    exact min_le_left 1 _
  have hf0 : tensorProd f 0 0 ≠ 0 := by simp [f, tensorProd_apply]
  have hagree : ∀ ω ∈ Set.Icc (0 : ℝ) 1, tensorProd h ω (0 + ω) = tensorProd f ω (0 + ω) := by
    intro ω hω
    have hh0 : h 0 = 1 := by
      dsimp only [h]
      norm_num
    have hhω : h ω = 1 := by
      dsimp only [h]
      have hmax : max 0 (1 + ω) = 1 + ω := max_eq_right (by linarith [hω.1])
      have hmin : min 1 (1 + ω) = 1 := min_eq_left (by linarith [hω.1])
      rw [hmax, hmin, Complex.ofReal_one]
    simp [f, tensorProd_apply, hh0, hhω]
  refine ⟨f, h, hf_cont, hh_cont, hf_bd, hh_bd, hf0, hagree, ?_⟩
  rintro ⟨τ, _, hτ⟩
  have h_at_0 : f 0 = τ * h 0 := hτ 0 ⟨by norm_num, by norm_num⟩
  have h_at_neg1 : f (-1) = τ * h (-1) := hτ (-1) ⟨by norm_num, by norm_num⟩
  have hh0 : h 0 = 1 := by dsimp only [h]; norm_num
  have hh_neg1 : h (-1) = 0 := by dsimp only [h]; norm_num
  rw [hh0, mul_one] at h_at_0
  rw [hh_neg1, mul_zero] at h_at_neg1
  have h10 : (1 : ℂ) = 0 := h_at_neg1
  exact one_ne_zero h10

/-! ### 2. Discrepancy 2: Equation (22) Dual Tensor Generator Sign Counterexample -/

/-- Dual tensor generator candidate using the negative exponent $-\omega^2 / (4\sigma^2)$
instead of $+\omega^2 / (4\sigma^2)$. -/
def paperTypoDualTensorGaussian (σ β ω t : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    Gabor.translateFun (ω / 2) (𝓕⁻ (tensorDualLambda σ β)) t

theorem paperTypoDualTensorGaussian_def (σ β ω t : ℝ) :
    paperTypoDualTensorGaussian σ β ω t =
      ((Real.sqrt 2 * Real.exp (-ω ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        Gabor.translateFun (ω / 2) (𝓕⁻ (tensorDualLambda σ β)) t := by
  unfold paperTypoDualTensorGaussian; rfl

/-- Pointwise ratio between `paperTypoDualTensorGaussian` and the true biorthogonal dual generator
`dualTensorGaussian`: they differ by the factor $e^{-\omega^2/(2\sigma^2)}$. -/
theorem paperTypoDualTensorGaussian_eq_mul_dualTensorGaussian {σ : ℝ} (hσ : σ ≠ 0)
    (β ω t : ℝ) :
    paperTypoDualTensorGaussian σ β ω t =
      ((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * dualTensorGaussian σ β ω t := by
  rw [paperTypoDualTensorGaussian_def, dualTensorGaussian_def, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [show Real.exp (-ω ^ 2 / (2 * σ ^ 2)) * (Real.sqrt 2 * Real.exp (ω ^ 2 / (4 * σ ^ 2))) =
      Real.sqrt 2 * (Real.exp (-ω ^ 2 / (2 * σ ^ 2)) * Real.exp (ω ^ 2 / (4 * σ ^ 2))) by ring,
    ← Real.exp_add]
  congr 3
  field_simp [hσ]
  ring

/-- Counterexample to biorthogonality with a negative exponent sign in the dual tensor
generator: for every $\sigma > 0$, $\beta > 0$, and $\omega \neq 0$,
`paperTypoDualTensorGaussian σ β ω` fails biorthogonality with
$(T_{(\beta/2)n}\varphi^\sigma_\omega)_{n \in \mathbb{Z}}$ at $n = 0$ (its inner product
with $\varphi^\sigma_\omega$ equals $e^{-\omega^2/(2\sigma^2)} \neq 1$), whereas the
repaired generator `dualTensorGaussian σ β ω` satisfies
$\langle \varphi^\sigma_\omega, \widetilde{\varphi^\sigma_\omega} \rangle = 1$. -/
theorem erratum2_eq_lambda_sign_counterexample {σ β ω : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hω : ω ≠ 0) :
    (∫ u : ℝ, tensorProd (gaussianPhi σ) ω u * star (dualTensorGaussian σ β ω u) = 1) ∧
      (∫ u : ℝ, tensorProd (gaussianPhi σ) ω u * star (paperTypoDualTensorGaussian σ β ω u) =
        ((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)) ∧
      (∫ u : ℝ, tensorProd (gaussianPhi σ) ω u * star (paperTypoDualTensorGaussian σ β ω u)) ≠
        1 := by
  have hbio0 := inner_translateLp_dualGeneratorLp_translateLp (β / 2)
    (memLp_two_tensorProd_gaussianPhi hσ ω) (half_pos hβ)
    (isRieszBasis_tensorProd_gaussianPhi hσ hβ ω) 0 0
  rw [← dualTensorGaussian_toLp_eq_dualGeneratorLp hσ hβ ω] at hbio0
  simp only [Int.cast_zero, mul_zero, Gabor.translateLp_zero, ↓reduceIte] at hbio0
  have htrue : ∫ u : ℝ, tensorProd (gaussianPhi σ) ω u * star (dualTensorGaussian σ β ω u) = 1 := by
    rw [← hbio0, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(dualTensorGaussian_memLp_two hσ hβ ω).coeFn_toLp,
      (memLp_two_tensorProd_gaussianPhi hσ ω).coeFn_toLp] with u h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm]
  have htypo : ∫ u : ℝ, tensorProd (gaussianPhi σ) ω u *
        star (paperTypoDualTensorGaussian σ β ω u) =
      ((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    have hcongr : (fun u : ℝ ↦ tensorProd (gaussianPhi σ) ω u *
          star (paperTypoDualTensorGaussian σ β ω u)) =
        fun u : ℝ ↦ ((Real.exp (-ω ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
          (tensorProd (gaussianPhi σ) ω u * star (dualTensorGaussian σ β ω u)) := by
      ext u
      rw [paperTypoDualTensorGaussian_eq_mul_dualTensorGaussian hσ.ne' β ω u, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hcongr, integral_const_mul, htrue, mul_one]
  have hlt1 : Real.exp (-ω ^ 2 / (2 * σ ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hω)) (by positivity)
  refine ⟨htrue, htypo, ?_⟩
  rw [htypo]
  intro heq
  exact hlt1.ne (Complex.ofReal_injective heq)

/-! ### 3. Discrepancy 3: Section 4.4 Nyquist Restriction and Fourier Sign Counterexamples -/

/-- Dual Gabor-type projection operator for compactly supported signals with the positive
sign $+2\pi i \omega h j$ in the discrete Fourier series. -/
def paperBeyondVProjOp (σ β a h : ℝ) (ω : ℝ) (f : ℝ → ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if hpos : 0 < σ ∧ 0 < β then
    (h : ℂ) • ∑' n : ℤ,
      (∑' j : ℤ,
        ((‖gaborTransform σ ((Set.Icc (-a) a).indicator f) (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) •
      Gabor.translateLp (β / 2 * n)
        ((dualTensorGaussian_memLp_two hpos.1 hpos.2 ω).toLp (dualTensorGaussian σ β ω))
  else 0

theorem paperBeyondVProjOp_def (σ β a h : ℝ) (ω : ℝ) (f : ℝ → ℂ) :
    paperBeyondVProjOp σ β a h ω f =
      if hpos : 0 < σ ∧ 0 < β then
        (h : ℂ) • ∑' n : ℤ,
          (∑' j : ℤ,
            ((‖gaborTransform σ ((Set.Icc (-a) a).indicator f)
              (β / 2 * n) (h * j)‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (h : ℂ) * (j : ℂ))) •
          Gabor.translateLp (β / 2 * n)
            ((dualTensorGaussian_memLp_two hpos.1 hpos.2 ω).toLp (dualTensorGaussian σ β ω))
      else 0 := by
  unfold paperBeyondVProjOp; rfl

private lemma inner_phi_tsum_dualTensorGaussian {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (ω : ℝ)
    {d : ℤ → ℂ} (hd : Summable fun n : ℤ ↦ ‖d n‖ ^ 2) :
    ⟪(memLp_two_tensorProd_gaussianPhi hσ ω).toLp (tensorProd (gaussianPhi σ) ω),
      ∑' n : ℤ, d n • Gabor.translateLp (β / 2 * n)
        ((dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω))⟫_ℂ = d 0 := by
  let hφ := memLp_two_tensorProd_gaussianPhi hσ ω
  let hBasis := isRieszBasis_tensorProd_gaussianPhi hσ hβ ω
  let V := shiftInvariantSubspaceLp (β / 2) hφ
  let hv := hBasis.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily
  have hd_lp : Memℓp d 2 := memℓp_gen (by simpa using hd)
  let dlp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨d, hd_lp⟩
  have hsum_V := (hv.hasSum_synthesisCLM dlp).mapL V.subtypeL
  have hsum_L2 : HasSum (fun n : ℤ ↦ d n • Gabor.translateLp (β / 2 * n)
        ((dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω)))
      (V.subtypeL (hv.synthesisCLM dlp)) := by
    refine hsum_V.congr_fun fun n ↦ ?_
    have hfam := thm_dual_generator_family (β / 2) hφ (half_pos hβ) hBasis n
    rw [← hBasis.isHilbertFrame.dualFamily_apply n] at hfam
    have hval : (hBasis.isHilbertFrame.dualFamily n : Lp ℂ 2 (volume : Measure ℝ)) =
        Gabor.translateLp (β / 2 * n)
          ((dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω)) := by
      rw [dualTensorGaussian_toLp_eq_dualGeneratorLp hσ hβ ω]
      exact congrArg Subtype.val hfam.symm
    simp only [Submodule.coe_subtypeL, Submodule.coe_smul_of_tower, Submodule.coe_subtype, hval]
    rfl
  rw [hsum_L2.tsum_eq]
  have hinner_sum := (innerSL ℂ (hφ.toLp (tensorProd (gaussianPhi σ) ω))).hasSum hsum_L2
  have hterm : (fun n : ℤ ↦ (innerSL ℂ (hφ.toLp (tensorProd (gaussianPhi σ) ω)))
        (d n • Gabor.translateLp (β / 2 * n)
          ((dualTensorGaussian_memLp_two hσ hβ ω).toLp (dualTensorGaussian σ β ω)))) =
      fun n : ℤ ↦ if n = 0 then d 0 else 0 := by
    ext n
    simp only [innerSL_apply_apply, inner_smul_right]
    have hbio := inner_translateLp_dualGeneratorLp_translateLp (β / 2) hφ (half_pos hβ) hBasis n 0
    rw [← dualTensorGaussian_toLp_eq_dualGeneratorLp hσ hβ ω] at hbio
    simp only [Int.cast_zero, mul_zero, Gabor.translateLp_zero] at hbio
    rw [← inner_conj_symm, hbio]
    by_cases hn : n = 0 <;> simp [hn]
  rw [hterm] at hinner_sum
  simpa only [innerSL_apply_apply] using hinner_sum.unique (hasSum_ite_eq 0 (d 0))

/-- Nyquist-restriction counterexample for compactly supported signals:
with $\sigma = \beta = 1$, $a = \frac{1}{4}$, $h = 1$ ($a h = \frac{1}{4} \le \frac{1}{4}$),
$f = \mathbf{1}_{[-1/4, 1/4]} \in L^4[-\frac{1}{4}, \frac{1}{4}]$, and
$\omega = 1 > \frac{1}{2h}$, the orthogonal projection of $f_1 = 0$ onto
$V_{1/2}^2(\varphi^1_1)$ is $0$, whereas both `paperBeyondVProjOp` and `beyondVProjOp`
evaluate to a nonzero element of $L^2(\mathbb{R})$. -/
theorem erratum3a_beyond_V_nyquist_counterexample :
    ∃ f : ℝ → ℂ,
      MemLp f 4 volume ∧
      (∀ t ∉ Set.Icc (-((1 : ℝ) / 4)) (1 / 4), f t = 0) ∧
      (shiftInvariantSubspaceLp ((1 : ℝ) / 2)
          (memLp_two_tensorProd_gaussianPhi zero_lt_one 1)).starProjection
        ((memLp_two_tensorProd_of_memLp_four
          (memLp_indicator_const 4 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
            (Or.inr isCompact_Icc.measure_lt_top.ne)) 1).toLp
          (tensorProd ((Set.Icc (-((1 : ℝ) / 4)) (1 / 4)).indicator fun _ ↦ (1 : ℂ)) 1)) = 0 ∧
      paperBeyondVProjOp 1 1 (1 / 4) 1 1 f ≠ 0 ∧
      beyondVProjOp 1 1 (1 / 4) 1 1 f ≠ 0 := by
  let f : ℝ → ℂ := (Set.Icc (-((1 : ℝ) / 4)) (1 / 4)).indicator (fun _ ↦ (1 : ℂ))
  have hf_mem : MemLp f 4 volume :=
    memLp_indicator_const 4 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr isCompact_Icc.measure_lt_top.ne)
  have hf_supp : ∀ t ∉ Set.Icc (-((1 : ℝ) / 4)) (1 / 4), f t = 0 :=
    fun t ht ↦ Set.indicator_of_notMem ht _
  have hind : (Set.Icc (-((1 : ℝ) / 4)) (1 / 4)).indicator f = f := by
    ext t
    by_cases ht : t ∈ Set.Icc (-((1 : ℝ) / 4)) (1 / 4)
    · exact Set.indicator_of_mem ht f
    · rw [Set.indicator_of_notMem ht, hf_supp t ht]
  have hf1_zero : tensorProd f 1 = 0 := by
    ext t
    by_contra hne
    obtain ⟨ht1, ht2⟩ := tensorProd_support_of_support_Icc hf_supp hne
    linarith [ht1.2, ht2.1]
  have htoLp_zero : (memLp_two_tensorProd_of_memLp_four hf_mem 1).toLp (tensorProd f 1) = 0 := by
    refine Lp.ext ?_
    filter_upwards [(memLp_two_tensorProd_of_memLp_four hf_mem 1).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 volume] with t h1 h2
    rw [h1, h2, hf1_zero, Pi.zero_apply]
  have hproj_zero : (shiftInvariantSubspaceLp ((1 : ℝ) / 2)
        (memLp_two_tensorProd_gaussianPhi zero_lt_one 1)).starProjection
      ((memLp_two_tensorProd_of_memLp_four hf_mem 1).toLp (tensorProd f 1)) = 0 := by
    rw [htoLp_zero, map_zero]
  let φ0Lp := (memLp_two_tensorProd_gaussianPhi zero_lt_one 0).toLp (tensorProd (gaussianPhi 1) 0)
  let f0Lp := (memLp_two_tensorProd_of_memLp_four hf_mem 0).toLp (tensorProd f 0)
  let d : ℤ → ℂ := fun n ↦ ⟪Gabor.translateLp ((1 : ℝ) / 2 * n) φ0Lp, f0Lp⟫_ℂ
  have hd_sum : Summable fun n : ℤ ↦ ‖d n‖ ^ 2 := by
    let V0 := shiftInvariantSubspaceLp ((1 : ℝ) / 2)
      (memLp_two_tensorProd_gaussianPhi zero_lt_one 0)
    have hbessel := (isRieszBasis_tensorProd_gaussianPhi zero_lt_one zero_lt_one
      0).isHilbertFrame.isBesselFamily
    have hs := hbessel.summable ⟨V0.starProjection f0Lp, Submodule.starProjection_apply_mem V0 f0Lp⟩
    refine hs.congr fun n ↦ ?_
    congr 2
    have hmem : Gabor.translateLp ((1 : ℝ) / 2 * n) φ0Lp ∈ V0 := by
      dsimp only [V0, φ0Lp]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    have horth := inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero f0Lp _ hmem)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hd0_re_pos : 0 < (d 0).re := by
    have hre_eq : (d 0).re = ∫ t in Set.Icc (-((1 : ℝ) / 4)) (1 / 4), Real.exp (-t ^ 2) := by
      dsimp only [d]
      rw [Int.cast_zero, mul_zero, Gabor.translateLp_zero, L2.inner_def,
        ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner φ0Lp f0Lp),
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_tensorProd_gaussianPhi zero_lt_one 0).coeFn_toLp,
        (memLp_two_tensorProd_of_memLp_four hf_mem 0).coeFn_toLp] with t h1 h2
      rw [h1, h2, tensorProd_zero, tensorProd_zero, norm_gaussianPhi]
      by_cases ht : t ∈ Set.Icc (-((1 : ℝ) / 4)) (1 / 4)
      · dsimp only [f]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        simp only [norm_one, one_pow, Complex.ofReal_one, RCLike.inner_apply,
          Complex.conj_ofReal, one_mul, RCLike.re_eq_complex_re, Complex.ofReal_re,
          ← Real.exp_nat_mul]
        congr 1; ring
      · dsimp only [f]
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
        simp
    rw [hre_eq]
    have hlow : ∀ t ∈ Set.Icc (-((1 : ℝ) / 4)) (1 / 4), Real.exp (-1) ≤ Real.exp (-t ^ 2) :=
      fun t ht ↦ Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have hle := setIntegral_mono_on (μ := volume) (Continuous.integrableOn_Icc continuous_const)
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc hlow
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by norm_num)] at hle
    exact (mul_pos (by norm_num) (Real.exp_pos (-1))).trans_le hle
  have hd_eq_pos : ∀ n : ℤ,
      (∑' j : ℤ, ((‖gaborTransform 1 f ((1 : ℝ) / 2 * n) (1 * j)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) * (j : ℂ))) = d n := fun n ↦ by
    have hsh := shannon_fourierCoeff_gaborTransform_half_beta (β := 1) zero_lt_one zero_lt_one
      (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1 / (2 * 1)) hf_mem hf_supp n
    rw [Complex.ofReal_one, one_mul] at hsh
    dsimp only [d, φ0Lp, f0Lp]
    rw [← hsh]
    refine tsum_congr fun j ↦ ?_
    congr 1
    rw [show 2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) * (j : ℂ) =
      (j : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    simp
  have hd_eq_neg : ∀ n : ℤ,
      (∑' j : ℤ, ((‖gaborTransform 1 f ((1 : ℝ) / 2 * n) (1 * j)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) * (j : ℂ))) = d n := fun n ↦ by
    rw [← hd_eq_pos n]
    refine tsum_congr fun j ↦ ?_
    congr 1
    rw [show -2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) * (j : ℂ) =
        ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I,
      show 2 * Real.pi * Complex.I * (1 : ℂ) * (1 : ℂ) * (j : ℂ) =
        (j : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hpaper_eq : paperBeyondVProjOp 1 1 (1 / 4) 1 1 f =
      ∑' n : ℤ, d n • Gabor.translateLp ((1 : ℝ) / 2 * n)
        ((dualTensorGaussian_memLp_two zero_lt_one zero_lt_one 1).toLp
          (dualTensorGaussian 1 1 1)) := by
    rw [paperBeyondVProjOp_def, dite_eq_left_of_eq_true (eq_true ⟨zero_lt_one, zero_lt_one⟩),
      hind, Complex.ofReal_one, one_smul]
    exact tsum_congr fun n ↦ by rw [hd_eq_pos n]
  have hrep_eq : beyondVProjOp 1 1 (1 / 4) 1 1 f = paperBeyondVProjOp 1 1 (1 / 4) 1 1 f := by
    rw [beyondVProjOp_of_support_Icc zero_lt_one zero_lt_one 1 1 hf_supp, hpaper_eq,
      Complex.ofReal_one, one_smul]
    exact tsum_congr fun n ↦ by rw [hd_eq_neg n]
  have hne_zero : paperBeyondVProjOp 1 1 (1 / 4) 1 1 f ≠ 0 := by
    intro h0
    have hinner := inner_phi_tsum_dualTensorGaussian zero_lt_one zero_lt_one 1 hd_sum
    rw [← hpaper_eq, h0, inner_zero_right] at hinner
    rw [← hinner, Complex.zero_re] at hd0_re_pos
    exact lt_irrefl 0 hd0_re_pos
  exact ⟨f, hf_mem, hf_supp, hproj_zero, hne_zero, hrep_eq ▸ hne_zero⟩

/-- Fourier-sign counterexample for compactly supported signals in the Nyquist interval
$|\omega| \le \frac{1}{2h}$ ($\sigma = \beta = 1$, $a = h = \omega = \frac{1}{2}$,
$a h = \frac{1}{4}$): for
$f = \mathbf{1}_{[-1/2, 0]} + i \mathbf{1}_{(0, 1/2]} \in L^4[-\frac{1}{2}, \frac{1}{2}]$,
`paperBeyondVProjOp 1 1 (1/2) (1/2) (1/2) f` differs from `starProjection` of $f_{1/2}$,
while `beyondVProjOp` equals `starProjection` of $f_{1/2}$. -/
theorem erratum3b_beyond_V_sign_counterexample :
    ∃ (f : ℝ → ℂ) (hf : MemLp f 4 volume),
      (∀ t ∉ Set.Icc (-((1 : ℝ) / 2)) (1 / 2), f t = 0) ∧
      beyondVProjOp 1 1 (1 / 2) (1 / 2) (1 / 2) f =
        (shiftInvariantSubspaceLp ((1 : ℝ) / 2)
            (memLp_two_tensorProd_gaussianPhi zero_lt_one (1 / 2))).starProjection
          ((memLp_two_tensorProd_of_memLp_four hf (1 / 2)).toLp (tensorProd f (1 / 2))) ∧
      paperBeyondVProjOp 1 1 (1 / 2) (1 / 2) (1 / 2) f ≠
        (shiftInvariantSubspaceLp ((1 : ℝ) / 2)
            (memLp_two_tensorProd_gaussianPhi zero_lt_one (1 / 2))).starProjection
          ((memLp_two_tensorProd_of_memLp_four hf (1 / 2)).toLp (tensorProd f (1 / 2))) := by
  let f : ℝ → ℂ := (Set.Icc (-((1 : ℝ) / 2)) 0).indicator (fun _ ↦ (1 : ℂ)) +
    (Set.Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ Complex.I)
  have hf_mem : MemLp f 4 volume :=
    (memLp_indicator_const 4 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr isCompact_Icc.measure_lt_top.ne)).add
    (memLp_indicator_const 4 measurableSet_Ioc.nullMeasurableSet Complex.I
      (Or.inr measure_Ioc_lt_top.ne))
  have hf_supp : ∀ t ∉ Set.Icc (-((1 : ℝ) / 2)) (1 / 2), f t = 0 := fun t ht ↦ by
    have h1 : t ∉ Set.Icc (-((1 : ℝ) / 2)) 0 :=
      fun h ↦ ht ⟨h.1, h.2.trans (by norm_num)⟩
    have h2 : t ∉ Set.Ioc (0 : ℝ) (1 / 2) :=
      fun h ↦ ht ⟨(by norm_num : -((1 : ℝ) / 2) ≤ 0).trans h.1.le, h.2⟩
    dsimp only [f, Pi.add_apply]
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  have hind : (Set.Icc (-((1 : ℝ) / 2)) (1 / 2)).indicator f = f := by
    ext t
    by_cases ht : t ∈ Set.Icc (-((1 : ℝ) / 2)) (1 / 2)
    · exact Set.indicator_of_mem ht f
    · rw [Set.indicator_of_notMem ht, hf_supp t ht]
  have hrep := prop_beyond_V_compact_support (β := 1) zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
    (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / (2 * (1 / 2))) hf_mem hf_supp
  refine ⟨f, hf_mem, hf_supp, hrep, ?_⟩
  let φPosLp := (memLp_two_tensorProd_gaussianPhi zero_lt_one (1 / 2)).toLp
    (tensorProd (gaussianPhi 1) (1 / 2))
  let φNegLp := (memLp_two_tensorProd_gaussianPhi zero_lt_one (-((1 : ℝ) / 2))).toLp
    (tensorProd (gaussianPhi 1) (-((1 : ℝ) / 2)))
  let fPosLp := (memLp_two_tensorProd_of_memLp_four hf_mem (1 / 2)).toLp (tensorProd f (1 / 2))
  let fNegLp := (memLp_two_tensorProd_of_memLp_four hf_mem (-((1 : ℝ) / 2))).toLp
    (tensorProd f (-((1 : ℝ) / 2)))
  let V := shiftInvariantSubspaceLp ((1 : ℝ) / 2)
    (memLp_two_tensorProd_gaussianPhi zero_lt_one (1 / 2))
  let d : ℤ → ℂ := fun n ↦ ⟪Gabor.translateLp ((1 : ℝ) / 2 * n) φNegLp, fNegLp⟫_ℂ
  have hd_sum : Summable fun n : ℤ ↦ ‖d n‖ ^ 2 := by
    let VNeg := shiftInvariantSubspaceLp ((1 : ℝ) / 2)
      (memLp_two_tensorProd_gaussianPhi zero_lt_one (-((1 : ℝ) / 2)))
    have hbessel := (isRieszBasis_tensorProd_gaussianPhi zero_lt_one zero_lt_one
      (-((1 : ℝ) / 2))).isHilbertFrame.isBesselFamily
    have hs := hbessel.summable
      ⟨VNeg.starProjection fNegLp, Submodule.starProjection_apply_mem VNeg fNegLp⟩
    refine hs.congr fun n ↦ ?_
    congr 2
    have hmem : Gabor.translateLp ((1 : ℝ) / 2 * n) φNegLp ∈ VNeg := by
      dsimp only [VNeg, φNegLp]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    have horth := inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero fNegLp _ hmem)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have h2d_sum : Summable fun n : ℤ ↦ ‖2 * d n‖ ^ 2 := by
    refine (hd_sum.mul_left 4).congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_ofNat, mul_pow]
    ring
  have hpaper_eq : paperBeyondVProjOp 1 1 (1 / 2) (1 / 2) (1 / 2) f =
      (((1 / 2 : ℝ) : ℂ)) • ∑' n : ℤ, (2 * d n) • Gabor.translateLp ((1 : ℝ) / 2 * n)
        ((dualTensorGaussian_memLp_two zero_lt_one zero_lt_one (1 / 2)).toLp
          (dualTensorGaussian 1 1 (1 / 2))) := by
    rw [paperBeyondVProjOp_def, dite_eq_left_of_eq_true (eq_true ⟨zero_lt_one, zero_lt_one⟩),
      hind]
    congr 1
    refine tsum_congr fun n ↦ ?_
    congr 1
    have hsh := shannon_fourierCoeff_gaborTransform_half_beta (β := 1) zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) ≤ 1 / 4)
      (by norm_num : |-((1 : ℝ) / 2)| ≤ 1 / (2 * (1 / 2))) hf_mem hf_supp n
    have htsum_eq : (∑' j : ℤ,
        ((‖gaborTransform 1 f ((1 : ℝ) / 2 * n) ((1 / 2) * j)‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * (j : ℂ))) =
        ∑' j : ℤ,
          ((‖gaborTransform 1 f ((1 : ℝ) / 2 * n) ((1 / 2) * j)‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((-((1 : ℝ) / 2) : ℝ) : ℂ) *
              ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) := by
      refine tsum_congr fun j ↦ ?_
      congr 2
      push_cast
      ring
    rw [htsum_eq]
    dsimp only [d, φNegLp, fNegLp]
    rw [← hsh]
    push_cast
    ring
  have hpaper_inner : ⟪φPosLp, paperBeyondVProjOp 1 1 (1 / 2) (1 / 2) (1 / 2) f⟫_ℂ = d 0 := by
    rw [hpaper_eq, inner_smul_right]
    have hinner := inner_phi_tsum_dualTensorGaussian zero_lt_one zero_lt_one (1 / 2) h2d_sum
    dsimp only [φPosLp]
    rw [hinner]
    push_cast
    ring
  have hproj_inner : ⟪φPosLp, V.starProjection fPosLp⟫_ℂ = ⟪φPosLp, fPosLp⟫_ℂ := by
    have hφ_mem : φPosLp ∈ V := by
      dsimp only [V, φPosLp]
      rw [shiftInvariantSubspaceLp_def]
      have h := Submodule.le_topologicalClosure
        (Submodule.span ℂ (Set.range fun n : ℤ ↦ Gabor.translateLp ((1 : ℝ) / 2 * n)
          ((memLp_two_tensorProd_gaussianPhi zero_lt_one (1 / 2)).toLp
            (tensorProd (gaussianPhi 1) (1 / 2)))))
        (Submodule.subset_span ⟨0, rfl⟩)
      simpa only [Int.cast_zero, mul_zero, Gabor.translateLp_zero] using h
    have horth := inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero fPosLp _ hφ_mem)
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hφ_real : ∀ ω t : ℝ,
      tensorProd (gaussianPhi 1) ω t = (((tensorProd (gaussianPhi 1) ω t).re : ℝ) : ℂ) :=
    fun ω t ↦ Complex.ext rfl (by
      rw [tensorProd_apply, star_gaussianPhi, gaussianPhi_apply, gaussianPhi_apply,
        ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_im])
  have hf_zero_of_notMem : ∀ u : ℝ,
      u ∉ Set.Icc (-((1 : ℝ) / 2)) 0 → u ∉ Set.Ioc (0 : ℝ) (1 / 2) → f u = 0 :=
    fun u h1 h2 ↦ by
      dsimp only [f, Pi.add_apply]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  have hd0_im_pos : 0 < (d 0).im := by
    have him_eq : (d 0).im =
        ∫ t in Set.Ioc (-((1 : ℝ) / 2)) 0, (tensorProd (gaussianPhi 1) (-((1 : ℝ) / 2)) t).re := by
      dsimp only [d]
      rw [Int.cast_zero, mul_zero, Gabor.translateLp_zero, L2.inner_def,
        ← RCLike.im_eq_complex_im, ← integral_im (L2.integrable_inner φNegLp fNegLp),
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ -((1 : ℝ) / 2) := by rw [ae_iff]; simp
      filter_upwards [(memLp_two_tensorProd_gaussianPhi zero_lt_one (-((1 : ℝ) / 2))).coeFn_toLp,
        (memLp_two_tensorProd_of_memLp_four hf_mem (-((1 : ℝ) / 2))).coeFn_toLp, hne]
        with t h1 h2 ht_ne
      rw [h1, h2, RCLike.inner_apply, RCLike.im_eq_complex_im]
      by_cases ht : t ∈ Set.Ioc (-((1 : ℝ) / 2)) 0
      · have ht_Icc : t ∈ Set.Icc (-((1 : ℝ) / 2)) 0 := ⟨ht.1.le, ht.2⟩
        have ht_not_Ioc : t ∉ Set.Ioc (0 : ℝ) (1 / 2) := fun h ↦ not_lt_of_ge ht.2 h.1
        have hshift_Ioc : t - -((1 : ℝ) / 2) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hshift_not_Icc : t - -((1 : ℝ) / 2) ∉ Set.Icc (-((1 : ℝ) / 2)) 0 :=
          fun h ↦ not_lt_of_ge h.2 hshift_Ioc.1
        have hft1 : f t = 1 := by
          dsimp only [f, Pi.add_apply]
          rw [Set.indicator_of_mem ht_Icc, Set.indicator_of_notMem ht_not_Ioc, add_zero]
        have hft2 : f (t - -((1 : ℝ) / 2)) = Complex.I := by
          dsimp only [f, Pi.add_apply]
          rw [Set.indicator_of_notMem hshift_not_Icc, Set.indicator_of_mem hshift_Ioc, zero_add]
        have hft : tensorProd f (-((1 : ℝ) / 2)) t = Complex.I := by
          rw [tensorProd_apply, hft1, hft2, star_one, mul_one]
        rw [Set.indicator_of_mem ht, hft, hφ_real (-((1 : ℝ) / 2)) t, Complex.conj_ofReal,
          Complex.I_mul_im, Complex.ofReal_re]
      · rw [Set.indicator_of_notMem ht]
        have hft0 : tensorProd f (-((1 : ℝ) / 2)) t = 0 := by
          rw [tensorProd_apply]
          by_cases hle0 : t ≤ 0
          · have hlt : t < -((1 : ℝ) / 2) := lt_of_le_of_ne
              (not_lt.mp fun hgt ↦ ht ⟨hgt, hle0⟩) ht_ne
            rw [hf_zero_of_notMem t (fun h ↦ not_lt_of_ge h.1 hlt)
              (fun h ↦ not_lt_of_ge hle0 h.1), star_zero, mul_zero]
          · rw [hf_zero_of_notMem (t - -((1 : ℝ) / 2)) (fun h ↦ by linarith [h.2])
              (fun h ↦ by linarith [h.2]), zero_mul]
        rw [hft0, zero_mul, Complex.zero_im]
    rw [him_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hlow : ∀ t ∈ Set.Icc (-((1 : ℝ) / 2)) 0,
        Real.exp (-1) ≤ (tensorProd (gaussianPhi 1) (-((1 : ℝ) / 2)) t).re := fun t ht ↦ by
      rw [tensorProd_apply, star_gaussianPhi, gaussianPhi_apply, gaussianPhi_apply,
        ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have hcont_re : Continuous (fun t : ℝ ↦
        (tensorProd (gaussianPhi 1) (-((1 : ℝ) / 2)) t).re) := by
      have heq : (fun t : ℝ ↦ (tensorProd (gaussianPhi 1) (-((1 : ℝ) / 2)) t).re) =
          fun t : ℝ ↦ Real.exp (-(t - -((1 : ℝ) / 2)) ^ 2 / (2 * 1 ^ 2)) *
            Real.exp (-t ^ 2 / (2 * 1 ^ 2)) := by
        ext t
        rw [tensorProd_apply, star_gaussianPhi, gaussianPhi_apply, gaussianPhi_apply,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [heq]; fun_prop
    have hle := setIntegral_mono_on (μ := volume) (Continuous.integrableOn_Icc continuous_const)
      (Continuous.integrableOn_Icc hcont_re) measurableSet_Icc hlow
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by norm_num)] at hle
    exact (mul_pos (by norm_num) (Real.exp_pos (-1))).trans_le hle
  have hpos_im_nonpos : (⟪φPosLp, fPosLp⟫_ℂ).im ≤ 0 := by
    have him_eq : (⟪φPosLp, fPosLp⟫_ℂ).im =
        -∫ t in Set.Ioc (0 : ℝ) (1 / 2), (tensorProd (gaussianPhi 1) (1 / 2) t).re := by
      rw [L2.inner_def, ← RCLike.im_eq_complex_im,
        ← integral_im (L2.integrable_inner φPosLp fPosLp), ← integral_neg,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [(memLp_two_tensorProd_gaussianPhi zero_lt_one (1 / 2)).coeFn_toLp,
        (memLp_two_tensorProd_of_memLp_four hf_mem (1 / 2)).coeFn_toLp, hne0]
        with t h1 h2 ht_ne0
      rw [h1, h2, RCLike.inner_apply, RCLike.im_eq_complex_im]
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)
      · have ht_not_Icc : t ∉ Set.Icc (-((1 : ℝ) / 2)) 0 := fun h ↦ not_lt_of_ge h.2 ht.1
        have hshift_Icc : t - 1 / 2 ∈ Set.Icc (-((1 : ℝ) / 2)) 0 :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hshift_not_Ioc : t - 1 / 2 ∉ Set.Ioc (0 : ℝ) (1 / 2) :=
          fun h ↦ not_lt_of_ge hshift_Icc.2 h.1
        have hft1 : f t = Complex.I := by
          dsimp only [f, Pi.add_apply]
          rw [Set.indicator_of_notMem ht_not_Icc, Set.indicator_of_mem ht, zero_add]
        have hft2 : f (t - 1 / 2) = 1 := by
          dsimp only [f, Pi.add_apply]
          rw [Set.indicator_of_mem hshift_Icc, Set.indicator_of_notMem hshift_not_Ioc, add_zero]
        have hft : tensorProd f (1 / 2) t = -Complex.I := by
          rw [tensorProd_apply, hft1, hft2, one_mul, Complex.star_def, Complex.conj_I]
        rw [Set.indicator_of_mem ht, hft, hφ_real (1 / 2) t, Complex.conj_ofReal, neg_mul,
          Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re]
      · rw [Set.indicator_of_notMem ht]
        have hft0 : tensorProd f (1 / 2) t = 0 := by
          rw [tensorProd_apply]
          by_cases hle0 : t ≤ 0
          · have hlt0 : t < 0 := lt_of_le_of_ne hle0 ht_ne0
            rw [hf_zero_of_notMem (t - 1 / 2) (fun h ↦ by linarith [h.1])
              (fun h ↦ by linarith [h.1]), zero_mul]
          · have hgt : 1 / 2 < t := not_le.mp fun hle ↦ ht ⟨not_le.mp hle0, hle⟩
            rw [hf_zero_of_notMem t (fun h ↦ by linarith [h.2])
              (fun h ↦ by linarith [h.2]), star_zero, mul_zero]
        rw [hft0, zero_mul, Complex.zero_im]
    rw [him_eq, neg_nonpos]
    refine setIntegral_nonneg measurableSet_Ioc fun t _ ↦ ?_
    rw [tensorProd_apply, star_gaussianPhi, gaussianPhi_apply, gaussianPhi_apply,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  intro heq
  have him_eq : (d 0).im = (⟪φPosLp, fPosLp⟫_ℂ).im := by
    rw [← hpaper_inner, heq, hproj_inner]
  linarith

/-! ### 4. Discrepancy 4: Theorem 4.9 (`thm:numerical_sampling`) Counterexamples -/

/-- Arithmetic counterexample showing that $J - 1 \le \frac{4s}{r}$ fails for even $J$:
with $s = \frac{11}{10}$, $r = 2$, $J = 4$, and $p = (-\frac{11}{10}, -1, \frac{9}{10},
\frac{11}{10})$, all partition, threshold, mesh, and separation conditions hold, yet
$J - 1 = 3 > \frac{22}{10} = \frac{4s}{r}$. -/
theorem erratum4a_step_count_even_J :
    ∃ (s r : ℝ) (J : ℕ) (p : Fin J → ℝ),
      0 < s ∧ 0 < r ∧ 2 ≤ J ∧ StrictMono p ∧
      (∀ j : Fin J, p j ∈ Set.Icc (-s) s) ∧
      (∀ (j : ℕ) (hj : j + 1 < J), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r) ∧
      (∀ (j : ℕ) (hj : j + 2 < J), r ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩) ∧
      4 * s / r < (J : ℝ) - 1 := by
  let p : Fin 4 → ℝ := ![-((11 : ℝ) / 10), -1, 9 / 10, 11 / 10]
  refine ⟨11 / 10, 2, 4, p, by norm_num, by norm_num, by omega, ?_, ?_, ?_, ?_, by norm_num⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i <;> simp [p] <;> norm_num
  · intro j
    fin_cases j <;> simp [p] <;> norm_num
  · intro j hj
    have : j < 3 := by omega
    interval_cases j <;> simp [p] <;> norm_num
  · intro j hj
    have : j < 2 := by omega
    interval_cases j <;> simp [p] <;> norm_num

private lemma dualTensorGaussian_zero_zero_re_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < (dualTensorGaussian σ β 0 0).re := by
  set c : ℝ := Real.exp (-β ^ 2 / (8 * σ ^ 2))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hβ)) (by positivity))
  have hreal : ∀ ξ : ℝ, tensorDualLambda σ β ξ =
      ((Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
        (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re : ℝ) : ℂ) := fun ξ ↦ by
    rw [tensorDualLambda_def, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg]
    congr 1
    exact Complex.ext rfl (jacobiTheta3_real_im hc0 hc1 _)
  have hre_eq : (dualTensorGaussian σ β 0 0).re =
      Real.sqrt 2 * ∫ ξ : ℝ,
        Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
          (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re := by
    rw [dualTensorGaussian_def, Gabor.translateFun_apply, zero_div, sub_zero, sq, zero_mul,
      zero_div, Real.exp_zero, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Real.fourierInv_eq']
    congr 1
    rw [← RCLike.re_eq_complex_re, ← integral_re (by
      refine (integrable_tensorDualLambda hσ hβ).congr (.of_forall fun ξ ↦ ?_)
      simp [smul_eq_mul, RCLike.inner_apply])]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [RCLike.inner_apply, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul, hreal ξ, RCLike.re_eq_complex_re, Complex.ofReal_re]
  rw [hre_eq]
  refine mul_pos (Real.sqrt_pos.mpr zero_lt_two) ?_
  have hint_re : Integrable (fun ξ : ℝ ↦
      Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
        (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re) volume := by
    have h1 := (Complex.reCLM.integrable_comp (integrable_tensorDualLambda hσ hβ))
    exact h1.congr (.of_forall fun ξ ↦ by
      dsimp only
      rw [hreal ξ, Complex.reCLM_apply, Complex.ofReal_re])
  have hnonneg : ∀ ξ : ℝ, 0 ≤ Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
      (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re := fun ξ ↦
    div_nonneg (Real.exp_pos _).le (jacobiTheta3_real_re_pos hc0 hc1 _).le
  have hset_le : ∫ ξ in Set.Icc (-1 : ℝ) 1,
        Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
          (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re ≤
      ∫ ξ : ℝ, Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
        (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re :=
    setIntegral_le_integral hint_re (.of_forall hnonneg)
  have hM_pos : 0 < (jacobiTheta3 0 c).re := by
    simpa using jacobiTheta3_real_re_pos hc0 hc1 0
  let m₀ : ℝ := Real.exp (-(Real.pi ^ 2 * σ ^ 2)) / (jacobiTheta3 0 c).re
  have hm₀_pos : 0 < m₀ := div_pos (Real.exp_pos _) hM_pos
  have hlow : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, m₀ ≤
      Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) /
        (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re := fun ξ hξ ↦ by
    have hξ_sq : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
    have hnum : Real.exp (-(Real.pi ^ 2 * σ ^ 2)) ≤
        Real.exp (-(Real.pi ^ 2 * σ ^ 2 * ξ ^ 2)) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ Real.pi ^ 2 * σ ^ 2 := by positivity
        nlinarith)
    have hden : (jacobiTheta3 ((β / 2 * Real.pi * ξ : ℝ) : ℂ) c).re ≤ (jacobiTheta3 0 c).re :=
      (jacobiTheta3_real_min_max hc0 hc1 _).2
    exact div_le_div₀ (Real.exp_pos _).le hnum (jacobiTheta3_real_re_pos hc0 hc1 _) hden
  have hmono := setIntegral_mono_on (Continuous.integrableOn_Icc continuous_const)
    hint_re.integrableOn measurableSet_Icc hlow
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by norm_num)] at hmono
  exact (mul_pos (by norm_num) hm₀_pos).trans_le (hmono.trans hset_le)

private lemma approxConstant_single_origin_noise (σ β h η₀ : ℝ) (N H : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    approxConstant σ β h N H
        (noisySpectrogram σ β h f (fun n k ↦ if n = 0 ∧ k = 0 then η₀ else 0)) x =
      (dualApproxSum σ β h N H (noisySpectrogram σ β h f (fun _ _ ↦ 0)) x 0).re +
        (h * η₀) * (dualTensorGaussian σ β 0 x).re := by
  let η : ℤ → ℤ → ℝ := fun n k ↦ if n = 0 ∧ k = 0 then η₀ else 0
  let h0 : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  have hsplit : dualApproxSum σ β h N H (noisySpectrogram σ β h f η) x 0 =
      dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) x 0 +
        ((h * η₀ : ℝ) : ℂ) * dualTensorGaussian σ β 0 x := by
    rw [dualApproxSum_def, dualApproxSum_def]
    have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((noisySpectrogram σ β h f η n k : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (0 : ℝ) * h * k)) *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) (x + 0) =
        (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((noisySpectrogram σ β h f h0 n k : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (0 : ℝ) * h * k)) *
          Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) (x + 0) +
        if n = 0 then ((η₀ : ℝ) : ℂ) * dualTensorGaussian σ β 0 x else 0 := fun n _ ↦ by
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero]
      have hk_sum : (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((noisySpectrogram σ β h f η n k : ℝ) : ℂ)) =
          (∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((noisySpectrogram σ β h f h0 n k : ℝ) : ℂ)) +
          if n = 0 then ((η₀ : ℝ) : ℂ) else 0 := by
        have hsub_k : ∀ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            ((noisySpectrogram σ β h f η n k : ℝ) : ℂ) =
            ((noisySpectrogram σ β h f h0 n k : ℝ) : ℂ) +
              if k = 0 then (if n = 0 then ((η₀ : ℝ) : ℂ) else 0) else 0 := fun k _ ↦ by
          rw [noisySpectrogram_def, noisySpectrogram_def]
          dsimp only [h0, η]
          by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn]
        have h0H : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
          Finset.mem_Icc.mpr ⟨by simp, by simp⟩
        rw [Finset.sum_congr rfl hsub_k, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', h0H, ↓reduceIte]
      rw [hk_sum, add_mul]
      congr 1
      by_cases hn : n = 0
      · subst hn
        simp [Gabor.translateFun_apply]
      · simp [hn]
    have h0N : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by simp, by simp⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', h0N, ↓reduceIte]
    rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul]
  rw [approxConstant_def, hsplit, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- **Genuine-signal counterexample to unpatched numerical sampling**: under $\sigma = \frac{1}{2}$,
$\beta = 1$ ($\frac{\beta}{4} \le \sigma \le \frac{\beta}{2} \le 1$) and explicit constants
$(\mathcal{D}, a, b)$, there exist a nonzero Gaussian signal $f = \frac{1}{2}\varphi^\sigma \in
V_\beta^\infty(\varphi^\sigma)$ with sequence $c \in \ell^\infty(\mathbb{Z})$, parameters
$\mathcal{L}, r, \gamma, s, \varepsilon, h > 0$ and $H, N \in \mathbb{N}$ satisfying all grid and
log-positivity hypotheses with $4s/r$ scaling, an admissible noise matrix $\eta$ with
$\|\eta\|_\infty \le \frac{\varepsilon r}{16 h \mathcal{D} s}$, and detected points $p_0 < p_1$
in $[-s, s]$ satisfying `IsAlgoDetectedPartition` with $\tilde{\gamma} = \frac{3}{2}\gamma^2$,
yet `SatisfiesCondP f p γ` is false. -/
theorem erratum4b_genuine_signal_part1_counterexample :
    let σ : ℝ := 1 / 2
    let β : ℝ := 1
    let D : ℝ := 40000 * (2 + 16 / β) * (1 + σ / β * (2 * Real.sqrt (2 * Real.pi))) ^ 2
    let a : ℝ := β / 8
    let b : ℝ := 2 * Real.pi ^ 2 * σ ^ 2
    ∃ (f : ℝ → ℂ) (c : ℤ → ℂ) (L r γ s ε h : ℝ) (H N : ℕ) (η : ℤ → ℤ → ℝ) (p : Fin 2 → ℝ),
      f ≠ 0 ∧
      HasShiftExpansion ⊤ β (gaussianPhi σ) c f ∧
      (∀ t : ℝ, ‖f t‖ ≤ L) ∧ (∀ n : ℤ, ‖c n‖ ≤ L) ∧
      0 < r ∧ r ≤ 2 * σ ∧ 0 < γ ∧ 0 < s ∧ 0 < h ∧
      0 < ε ∧ ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * L)) ∧
      1 < 16 * D * L ^ 2 * s / (ε * r) ∧
      σ * Real.log (16 * D * L ^ 2 * s / (ε * r) + 1) ≤ 1 / h ∧
      (1 / h) * Real.sqrt ((1 / b) * Real.log (16 * D * L ^ 2 * s / (ε * r))) ≤ (H : ℝ) ∧
      (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
          (1 / a) * Real.log (16 * D * L ^ 2 * s / (ε * r)) ≤ (N : ℝ) ∧
      noiseOpNorm N H η ≤ ε * r / (16 * h * D * s) ∧
      StrictMono p ∧
      (∀ j : Fin 2, p j ∈ Set.Icc (-s) s) ∧
      (∀ (j : ℕ) (hj : j + 1 < 2), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r) ∧
      (∀ (j : ℕ) (hj : j + 2 < 2), r ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩) ∧
      (∀ j : Fin 2,
        3 / 2 * γ ^ 2 ≤ approxConstant σ β h N H (noisySpectrogram σ β h f η) (p j)) ∧
      ¬ SatisfiesCondP f p γ := by
  intro σ β D a b
  have hσ : 0 < σ := by dsimp only [σ]; norm_num
  have hβ : 0 < β := by dsimp only [β]; norm_num
  have hD_gt_one : 1 < D := by
    dsimp only [D, σ, β]
    have h1 : (1 : ℝ) ≤ (1 + 1 / 2 / 1 * (2 * Real.sqrt (2 * Real.pi))) ^ 2 := by
      have : (0 : ℝ) ≤ 1 / 2 / 1 * (2 * Real.sqrt (2 * Real.pi)) := by positivity
      nlinarith
    nlinarith
  have hD_pos : 0 < D := zero_lt_one.trans hD_gt_one
  have ha_pos : 0 < a := by dsimp only [a, β]; norm_num
  have hb_pos : 0 < b := by dsimp only [b, σ]; positivity
  have hdual0_pos : 0 < (dualTensorGaussian σ β 0 0).re := dualTensorGaussian_zero_zero_re_pos hσ hβ
  obtain ⟨α₀, hα₀_def⟩ : ∃ α₀ : ℝ, α₀ = (dualTensorGaussian σ β 0 0).re / 2 := ⟨_, rfl⟩
  have hα₀_pos : 0 < α₀ := hα₀_def ▸ half_pos hdual0_pos
  have hcont_dual : Continuous (fun t : ℝ ↦ (dualTensorGaussian σ β 0 t).re) := by
    have heq : (fun t : ℝ ↦ (dualTensorGaussian σ β 0 t).re) =
        fun t : ℝ ↦ ((((Real.sqrt 2 * Real.exp (0 ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          𝓕⁻ (tensorDualLambda σ β) (t - 0 / 2))).re :=
      funext fun t ↦ by rw [dualTensorGaussian_def, Gabor.translateFun_apply]
    rw [heq]
    exact Complex.continuous_re.comp (continuous_const.mul
      ((continuous_fourierInv_tensorDualLambda hσ hβ).comp (continuous_id.sub continuous_const)))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_dual.continuousAt α₀ hα₀_pos
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = min (1 / 4) (δ₀ / 2) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_def ▸ lt_min (by norm_num) (half_pos hδ₀_pos)
  have hδ_le_quarter : δ ≤ 1 / 4 := hδ_def ▸ min_le_left _ _
  have hdual_ge : ∀ t : ℝ, |t| ≤ δ → α₀ ≤ (dualTensorGaussian σ β 0 t).re := fun t ht ↦ by
    have hlt : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (ht.trans (hδ_def ▸ min_le_right _ _)) (half_lt_self hδ₀_pos)
    have hdist := hδ₀ hlt
    rw [Real.dist_eq] at hdist
    have hsub := (abs_lt.mp hdist).1
    linarith [hα₀_def]
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = max 1 (Real.sqrt (12 * D / α₀) + α₀ / (δ * D)) := ⟨_, rfl⟩
  have hL_ge_one : 1 ≤ L := hL_def ▸ le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge_one
  have hL_sq_ge : 12 * D / α₀ ≤ L ^ 2 := by
    have h1 : Real.sqrt (12 * D / α₀) ≤ L :=
      hL_def ▸ (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
    calc 12 * D / α₀ = (Real.sqrt (12 * D / α₀)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hL_ge_δ : α₀ / (δ * D) ≤ L :=
    hL_def ▸ (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = 1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ_def⟩ : ∃ γ : ℝ, γ = 1 := ⟨_, rfl⟩
  have hr_pos : 0 < r := hr_def ▸ zero_lt_one
  have hγ_pos : 0 < γ := hγ_def ▸ zero_lt_one
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * L)) :=
    ⟨_, rfl⟩
  have hε_pos : 0 < ε := hε_def ▸ lt_min (by positivity) (by positivity)
  have hε_le_L : ε ≤ 1 / (4 * L) :=
    (hε_def ▸ min_le_right _ _).trans_eq (by rw [hγ_def]; ring)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = ε * α₀ / (48 * D) := ⟨_, rfl⟩
  have hs_pos : 0 < s := hs_def ▸ by positivity
  have hs_le_δ : s ≤ δ := by
    have h1 : ε * L ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hε_le_L hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
    have h2 : ε * (α₀ / (δ * D)) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hL_ge_δ hε_pos.le).trans h1
    have h3 : ε * α₀ / (δ * D) ≤ 1 / 4 := by rwa [← mul_div_assoc] at h2
    have h4 : ε * α₀ ≤ (1 / 4) * (δ * D) := (div_le_iff₀ (by positivity)).mp h3
    rw [hs_def, div_le_iff₀ (by positivity)]
    nlinarith [hD_pos, hδ_pos]
  have hs_le_quarter : s ≤ 1 / 4 := hs_le_δ.trans hδ_le_quarter
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ, Q = 16 * D * L ^ 2 * s / (ε * r) := ⟨_, rfl⟩
  have hQ_eq : Q = L ^ 2 * α₀ / 3 := by
    rw [hQ_def, hs_def, hr_def]
    field_simp [hε_pos.ne', hD_pos.ne']
    ring
  have hQ_gt_one : 1 < Q := by
    have h4D : 4 * D ≤ Q := by
      rw [hQ_eq, le_div_iff₀ (by norm_num)]
      have hm := mul_le_mul_of_nonneg_right hL_sq_ge hα₀_pos.le
      rw [div_mul_cancel₀ _ hα₀_pos.ne'] at hm
      linarith
    linarith [hD_gt_one]
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt_one
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ_gt_one
  have hlogQ1_pos : 0 < Real.log (Q + 1) := Real.log_pos (by linarith)
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = 1 / (σ * Real.log (Q + 1)) := ⟨_, rfl⟩
  have hh_pos : 0 < h := hh_def ▸ by positivity
  have hh_grid : σ * Real.log (Q + 1) ≤ 1 / h := by
    rw [hh_def, one_div_one_div]
  obtain ⟨H, hH_def⟩ : ∃ H : ℕ, H = Nat.ceil ((1 / h) * Real.sqrt ((1 / b) * Real.log Q)) :=
    ⟨_, rfl⟩
  have hH_grid : (1 / h) * Real.sqrt ((1 / b) * Real.log Q) ≤ (H : ℝ) :=
    hH_def ▸ Nat.le_ceil _
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.ceil ((1 / a) * Real.log Q) := ⟨_, rfl⟩
  have hm_ceil : (1 / a) * Real.log Q ≤ (m : ℝ) := hm_def ▸ Nat.le_ceil _
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = Nat.ceil (2 / β * (s + r / 2)) + m := ⟨_, rfl⟩
  have hN_grid : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) + (1 / a) * Real.log Q ≤ (N : ℝ) := by
    rw [hN_def]
    push_cast
    linarith [hm_ceil]
  let f : ℝ → ℂ := fun t ↦ ((1 / 2 : ℝ) : ℂ) * gaussianPhi σ t
  let c : ℤ → ℂ := fun n ↦ if n = 0 then ((1 / 2 : ℝ) : ℂ) else 0
  have hf_ne : f ≠ 0 := by
    intro h0
    have hf0 := congrFun h0 0
    dsimp only [f] at hf0
    simp [gaussianPhi_apply] at hf0
  have hf_exp : HasShiftExpansion ⊤ β (gaussianPhi σ) c f := by
    refine ⟨memℓp_infty ⟨1 / 2, ?_⟩, fun t ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      by_cases hn : n = 0 <;> simp [c, hn]
    · have hterm : (fun n : ℤ ↦ c n * gaussianPhi σ (t - β * n)) =
          fun n : ℤ ↦ if n = 0 then f t else 0 := by
        ext n
        by_cases hn : n = 0 <;> simp [c, f, hn]
      rw [hterm]
      exact hasSum_ite_eq 0 (f t)
  have hc_half : ∀ n : ℤ, ‖c n‖ ≤ 1 / 2 := fun n ↦ by
    by_cases hn : n = 0 <;> simp [c, hn]
  have hf_half : ∀ t : ℝ, ‖f t‖ ≤ 1 / 2 := fun t ↦ by
    dsimp only [f]
    rw [norm_mul, norm_gaussianPhi, show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by norm_num, norm_inv,
      Complex.norm_ofNat]
    have hexp : Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
        (by positivity))
    linarith
  have hf_L : ∀ t : ℝ, ‖f t‖ ≤ L := fun t ↦ (hf_half t).trans (by linarith [hL_ge_one])
  have hc_L : ∀ n : ℤ, ‖c n‖ ≤ L := fun n ↦ (hc_half n).trans (by linarith [hL_ge_one])
  obtain ⟨η₀, hη₀_def⟩ : ∃ η₀ : ℝ, η₀ = ε * r / (16 * h * D * s) := ⟨_, rfl⟩
  have hη₀_pos : 0 < η₀ := hη₀_def ▸ by positivity
  let η : ℤ → ℤ → ℝ := fun n k ↦ if n = 0 ∧ k = 0 then η₀ else 0
  have hη_norm : noiseOpNorm N H η ≤ η₀ := by
    rw [noiseOpNorm_def]
    refine Finset.sup'_le _ _ fun n _ ↦ ?_
    have hle_sum : ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), |η n k| ≤
        ∑ k ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), if k = 0 then η₀ else 0 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k = 0
      · subst hk
        by_cases hn : n = 0 <;> simp [η, hn, abs_of_pos hη₀_pos, hη₀_pos.le]
      · simp [η, hk]
    have h0H : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
      Finset.mem_Icc.mpr ⟨by simp, by simp⟩
    simp only [Finset.sum_ite_eq', h0H, ↓reduceIte] at hle_sum
    exact hle_sum
  let p : Fin 2 → ℝ := ![-s, s]
  have hp_mono : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; simp [p]; linarith
  have hp_mem : ∀ j : Fin 2, p j ∈ Set.Icc (-s) s := fun j ↦ by
    fin_cases j <;> simp [p] <;> linarith
  have hp_step1 : ∀ (j : ℕ) (hj : j + 1 < 2), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r := by
    intro j hj
    obtain rfl : j = 0 := by omega
    have h01 : (⟨0 + 1, hj⟩ : Fin 2) = 1 := rfl
    have h00 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [h01, h00, hr_def]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hs_le_quarter]
  have hp_step2 : ∀ (j : ℕ) (hj : j + 2 < 2), r ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩ := by
    intro j hj; omega
  have hexp_am : Real.exp (-a * m) ≤ 1 / Q := by
    have hm_ge : Real.log Q ≤ a * (m : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hm_ceil ha_pos.le
      rwa [← mul_assoc, mul_one_div_cancel ha_pos.ne', one_mul] at h2
    rw [one_div, ← Real.exp_log hQ_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_h : 1 / (Real.exp (1 / (σ * h)) - 1) ≤ 1 / Q := by
    have h1 : 1 / (σ * h) = Real.log (Q + 1) := by
      rw [hh_def]
      field_simp [hσ.ne', hlogQ1_pos.ne']
    rw [h1, Real.exp_log (by linarith : 0 < Q + 1), add_sub_cancel_right]
  have hexp_Hh : Real.exp (-b * (H * h) ^ 2) ≤ 1 / Q := by
    have hHh : Real.sqrt ((1 / b) * Real.log Q) ≤ (H : ℝ) * h :=
      calc Real.sqrt ((1 / b) * Real.log Q)
          = (1 / h) * Real.sqrt ((1 / b) * Real.log Q) * h := by field_simp [hh_pos.ne']
        _ ≤ (H : ℝ) * h := mul_le_mul_of_nonneg_right hH_grid hh_pos.le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hHh 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hb_sq : Real.log Q ≤ b * ((H : ℝ) * h) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq hb_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hb_pos.ne', one_mul] at hm
    rw [one_div, ← Real.exp_log hQ_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hF_ge : ∀ j : Fin 2,
      3 / 2 * γ ^ 2 ≤ approxConstant σ β h N H (noisySpectrogram σ β h f η) (p j) := fun j ↦ by
    let h0 : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    have h0_norm : noiseOpNorm N H h0 = 0 := by
      rw [noiseOpNorm_def]; simp only [h0, abs_zero, Finset.sum_const_zero]
      exact Finset.sup'_eq_of_forall _ _ fun _ _ ↦ rfl
    have herr : ‖tensorProd f 0 (p j + 0) -
          dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) (p j) 0‖ ≤
        D * ((1 / 2) ^ 2 * Real.exp (-a * m) +
          (1 / 2) ^ 2 * (1 / (Real.exp (1 / (σ * h)) - 1)) +
          (1 / 2) ^ 2 * Real.exp (-b * (H * h) ^ 2) +
          h * noiseOpNorm N H h0) :=
      prop_explicit_error_constants (σ := σ) (β := β) (r := r) (s := s) (h := h)
        (C₀ := 1 / 2) (m := m) (N := N) (p := p j) (ω := 0) (η := h0) hβ
        (by dsimp only [σ, β]; norm_num) (by dsimp only [σ, β]; norm_num)
        (by dsimp only [β]; norm_num) hr_pos
        (by rw [hr_def]; dsimp only [σ]; norm_num) hs_pos hh_pos hc_half hf_exp H hN_def
        (hp_mem j) ⟨le_rfl, hr_pos.le⟩
    rw [add_zero, h0_norm, mul_zero, add_zero] at herr
    have herr_Q : ‖tensorProd f 0 (p j) -
        dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) (p j) 0‖ ≤
        D * (3 / (4 * Q)) := by
      refine herr.trans (mul_le_mul_of_nonneg_left ?_ hD_pos.le)
      rw [show 3 / (4 * Q) =
        (1 / 2) ^ 2 * (1 / Q) + (1 / 2) ^ 2 * (1 / Q) + (1 / 2) ^ 2 * (1 / Q) by ring]
      linarith [hexp_am, hexp_h, hexp_Hh]
    have hDQ : D * (3 / (4 * Q)) ≤ ε / (16 * L ^ 2 * s) := by
      have heq : D * (3 / (4 * Q)) = 3 * ε / (64 * L ^ 2 * s) := by
        rw [hQ_def, hr_def]
        field_simp [hD_pos.ne', hL_pos.ne', hs_pos.ne', hε_pos.ne']
        ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos_prod : 0 < ε * L ^ 2 * s := by positivity
      linarith
    have hre_diff : |(tensorProd f 0 (p j)).re -
          (dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) (p j) 0).re| ≤
        ε / (16 * L ^ 2 * s) :=
      (Complex.abs_re_le_norm (_ - _)).trans (herr_Q.trans hDQ)
    have hf0_re_nonneg : 0 ≤ (tensorProd f 0 (p j)).re := by
      rw [tensorProd_zero, Complex.ofReal_re]
      exact sq_nonneg _
    have hnoiseless_ge : -(ε / (16 * L ^ 2 * s)) ≤
        (dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) (p j) 0).re := by
      have hsub := (abs_le.mp hre_diff).2
      linarith
    have hpj_abs : |p j| ≤ δ := (abs_le.mpr (hp_mem j)).trans hs_le_δ
    have hdual_pj : α₀ ≤ (dualTensorGaussian σ β 0 (p j)).re := hdual_ge (p j) hpj_abs
    have hre_split : approxConstant σ β h N H (noisySpectrogram σ β h f η) (p j) =
        (dualApproxSum σ β h N H (noisySpectrogram σ β h f h0) (p j) 0).re +
          (h * η₀) * (dualTensorGaussian σ β 0 (p j)).re :=
      approxConstant_single_origin_noise σ β h η₀ N H f (p j)
    have hnoise_ge : 3 ≤ (h * η₀) * (dualTensorGaussian σ β 0 (p j)).re := by
      have hprod : (h * η₀) * α₀ = 3 := by
        rw [hη₀_def, hs_def, hr_def]
        field_simp [hh_pos.ne', hD_pos.ne', hε_pos.ne', hα₀_pos.ne']
        ring
      calc (3 : ℝ) = (h * η₀) * α₀ := hprod.symm
        _ ≤ (h * η₀) * (dualTensorGaussian σ β 0 (p j)).re :=
          mul_le_mul_of_nonneg_left hdual_pj (by positivity)
    have hloss_le : ε / (16 * L ^ 2 * s) ≤ 1 / 4 := by
      have heq_loss : ε / (16 * L ^ 2 * s) = (3 * D / α₀) / L ^ 2 := by
        rw [hs_def]
        field_simp [hε_pos.ne', hL_pos.ne', hD_pos.ne', hα₀_pos.ne']
        ring
      rw [heq_loss, div_le_iff₀ (sq_pos_of_pos hL_pos)]
      have hm : 3 * D / α₀ ≤ (1 / 4) * (12 * D / α₀) := by ring_nf; exact le_rfl
      exact hm.trans (mul_le_mul_of_nonneg_left hL_sq_ge (by norm_num))
    rw [hre_split, hγ_def]
    linarith
  have hnot_condP : ¬ SatisfiesCondP f p γ := by
    intro hP
    have h0 := hP.2.2.2 0
    have hle := hf_half (p 0)
    rw [hγ_def] at h0
    linarith
  exact ⟨f, c, L, r, γ, s, ε, h, H, N, η, p, hf_ne, hf_exp, hf_L, hc_L,
    hr_pos, by rw [hr_def]; dsimp only [σ]; norm_num, hγ_pos,
    hs_pos, hh_pos, hε_pos, hε_def.le, hQ_def ▸ hQ_gt_one, hQ_def ▸ hh_grid,
    hQ_def ▸ hH_grid, hQ_def ▸ hN_grid, hη₀_def ▸ hη_norm,
    hp_mono, hp_mem, hp_step1, hp_step2, hF_ge, hnot_condP⟩

/-! ### 5. Discrepancy 5: Paley–Wiener Gabor Decay Factor Counterexample (`main.tex:1422`) -/

/-- **Counterexample to linear bandwidth scaling in Paley–Wiener Gabor decay**: replacing the
factor $\sqrt{a} = \|\mathbf{1}_{[-a/2, a/2]}\|_{L^2}$ by $a$ in Cauchy–Schwarz on
$PW_a^2(\mathbb{R})$ fails for $0 < a < 1$. With $a = \frac{1}{4}$, $\sigma = \frac{1}{10}$,
$x = t = 0$, and the continuous signal
$f = \mathcal{F}^{-1}(\mathbf{1}_{[-1/8, 1/8]}) \in PW_{1/4}^2(\mathbb{R})$,
$$a \, \|\widehat{f}\|_{L^2} \,
  \|\widehat{\varphi^\sigma}\|_{L^\infty[-a/2, a/2]}
  < |\mathcal{G}_\sigma f(0, 0)|.$$ -/
theorem erratum5_paleyWiener_factor_counterexample :
    let a : ℝ := 1 / 4
    let σ : ℝ := 1 / 10
    ∃ (f : ℝ → ℂ) (hf : MeasureTheory.IsPaleyWiener (a / 2) f),
      0 < a ∧ a < 1 ∧ 0 < σ ∧ Continuous f ∧ f ≠ 0 ∧
      a * ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f)‖ *
          linfNormOn (Set.Icc (0 - a / 2) (0 + a / 2)) (𝓕 (gaussianPhi σ)) <
        ‖gaborTransform σ f 0 0‖ := by
  intro a σ
  have ha : 0 < a := by dsimp only [a]; norm_num
  have ha1 : a < 1 := by dsimp only [a]; norm_num
  have hσ : 0 < σ := by dsimp only [σ]; norm_num
  let h : ℝ → ℂ := (Set.Icc (-(a / 2)) (a / 2)).indicator (fun _ ↦ (1 : ℂ))
  have hh₁ : Integrable h volume :=
    (Continuous.integrableOn_Icc continuous_const).integrable_indicator measurableSet_Icc
  have hh₂ : MemLp h 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr isCompact_Icc.measure_lt_top.ne)
  let f : ℝ → ℂ := 𝓕⁻ h
  have hf_cont : Continuous f := hh₁.continuous_fourierInv
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hh₂.toLp h)
  have hf_ae : (fLp : ℝ → ℂ) =ᵐ[volume] f := coeFn_fourierInv_toLp hh₁ hh₂
  have hf_mem : MemLp f 2 volume := (Lp.memLp fLp).ae_eq hf_ae
  have hf_toLp : hf_mem.toLp f = fLp := Lp.ext (hf_mem.coeFn_toLp.trans hf_ae.symm)
  have hfHat_eq : Lp.fourierTransformₗᵢ ℝ ℂ (hf_mem.toLp f) = hh₂.toLp h := by
    rw [hf_toLp]
    exact (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _
  have hf_pw : MeasureTheory.IsPaleyWiener (a / 2) f := by
    refine (MeasureTheory.isPaleyWiener_iff_lp hf_mem).mpr ?_
    rw [MeasureTheory.Lp.isPaleyWiener_iff, hfHat_eq]
    filter_upwards [hh₂.coeFn_toLp] with ξ hξ hgt
    rw [hξ]
    dsimp only [h]
    exact Set.indicator_of_notMem (fun hm ↦ not_le_of_gt hgt (abs_le.mpr hm)) _
  have hf0_eq : f 0 = ((a : ℝ) : ℂ) := by
    dsimp only [f]
    rw [Real.fourierInv_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul]
    dsimp only [h]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Complex.real_smul,
      Real.volume_real_Icc, max_eq_left (by linarith), mul_one]
    congr 1
    ring
  have hf_ne : f ≠ 0 := by
    intro h0
    have h_at_0 := congrFun h0 0
    rw [hf0_eq, Pi.zero_apply] at h_at_0
    exact Complex.ofReal_ne_zero.mpr ha.ne' h_at_0
  have hfHat_norm : ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf_pw.memLp_two.toLp f)‖ = 1 / 2 := by
    rw [show hf_pw.memLp_two.toLp f = hf_mem.toLp f from rfl, hfHat_eq]
    have hsq : ‖hh₂.toLp h‖ ^ 2 = 1 / 4 := by
      have hre : ‖hh₂.toLp h‖ ^ 2 = RCLike.re ⟪hh₂.toLp h, hh₂.toLp h⟫_ℂ :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (hh₂.toLp h)).symm
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
      have hcongr : (fun ξ : ℝ ↦
            RCLike.re ⟪(hh₂.toLp h : ℝ → ℂ) ξ, (hh₂.toLp h : ℝ → ℂ) ξ⟫_ℂ) =ᵐ[volume]
          (Set.Icc (-(a / 2)) (a / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hh₂.coeFn_toLp] with ξ hξ
        rw [hξ]
        by_cases hm : ξ ∈ Set.Icc (-(a / 2)) (a / 2)
        · rw [Set.indicator_of_mem hm]
          dsimp only [h]
          rw [Set.indicator_of_mem hm]
          simp
        · rw [Set.indicator_of_notMem hm]
          dsimp only [h]
          rw [Set.indicator_of_notMem hm]
          simp
      rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith), mul_one]
      dsimp only [a]
      norm_num
    have hnn := norm_nonneg (hh₂.toLp h)
    nlinarith
  let φLp := (memLp_two_gaussianPhi hσ).toLp (gaussianPhi σ)
  have hinner_eq : gaborTransform σ f 0 0 =
      ⟪Lp.fourierTransformₗᵢ ℝ ℂ φLp, hh₂.toLp h⟫_ℂ := by
    have h1 : gaborTransform σ f 0 0 = ⟪φLp, fLp⟫_ℂ := by
      rw [gaborTransform_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_gaussianPhi hσ).coeFn_toLp, hf_ae] with u hu1 hu2
      rw [hu1, hu2, RCLike.inner_apply, starRingEnd_apply]
      simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [h1, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map φLp fLp]
    dsimp only [fLp]
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]
  have hgab_re : (gaborTransform σ f 0 0).re =
      ∫ ξ in Set.Icc (-(a / 2)) (a / 2),
        σ * Real.sqrt (2 * Real.pi) * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) := by
    rw [hinner_eq, L2.inner_def, ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner _ _), ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    have hφHat : (Lp.fourierTransformₗᵢ ℝ ℂ φLp : ℝ → ℂ) =ᵐ[volume] 𝓕 (gaussianPhi σ) :=
      (integrable_gaussianPhi hσ).coeFn_fourier_toLp (memLp_two_gaussianPhi hσ)
    filter_upwards [hφHat, hh₂.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
    by_cases hm : ξ ∈ Set.Icc (-(a / 2)) (a / 2)
    · rw [Set.indicator_of_mem hm]
      dsimp only [h]
      rw [Set.indicator_of_mem hm, one_mul, fourierTransform_gaussianPhi hσ ξ,
        Complex.star_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
        Complex.conj_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]
      congr 2
      ring
    · rw [Set.indicator_of_notMem hm]
      dsimp only [h]
      rw [Set.indicator_of_notMem hm, zero_mul, map_zero]
  have hlow : ∀ ξ ∈ Set.Icc (-(a / 2)) (a / 2),
      (199 / 200 : ℝ) * (σ * Real.sqrt (2 * Real.pi)) ≤
        σ * Real.sqrt (2 * Real.pi) * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) := fun ξ hξ ↦ by
    have hξ_sq : ξ ^ 2 ≤ 1 / 64 := by
      have h1 : -(1 / 8 : ℝ) ≤ ξ := by dsimp only [a] at hξ; linarith [hξ.1]
      have h2 : ξ ≤ 1 / 8 := by dsimp only [a] at hξ; linarith [hξ.2]
      nlinarith
    have hpi_sq : Real.pi ^ 2 ≤ 16 := by
      have hp1 : 0 ≤ Real.pi := Real.pi_pos.le
      have hp2 : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    have hexp_arg : -(1 / 200 : ℝ) ≤ -2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 := by
      have hσ2 : σ ^ 2 = 1 / 100 := by dsimp only [σ]; norm_num
      have h_pi_nn : 0 ≤ 2 * Real.pi ^ 2 := by positivity
      have hprod : 2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2 ≤ 2 * 16 * (1 / 100) * (1 / 64) := by
        rw [hσ2]
        nlinarith [sq_nonneg ξ]
      linarith
    have hexp_ge : (199 / 200 : ℝ) ≤ Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) := by
      have h1 : (199 / 200 : ℝ) ≤ Real.exp (-(1 / 200 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 200 : ℝ))]
      exact h1.trans (Real.exp_le_exp.mpr hexp_arg)
    rw [mul_comm (199 / 200 : ℝ)]
    exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (199 / 200 : ℝ) * (σ * Real.sqrt (2 * Real.pi)))
      (Set.Icc (-(a / 2)) (a / 2)) volume :=
    Continuous.integrableOn_Icc continuous_const
  have hint_fn : IntegrableOn
      (fun ξ : ℝ ↦ σ * Real.sqrt (2 * Real.pi) * Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2))
      (Set.Icc (-(a / 2)) (a / 2)) volume :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hmono := setIntegral_mono_on hint_const hint_fn measurableSet_Icc hlow
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)] at hmono
  have hre_le_norm : (gaborTransform σ f 0 0).re ≤ ‖gaborTransform σ f 0 0‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hrhs_eq : a * ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf_pw.memLp_two.toLp f)‖ *
        linfNormOn (Set.Icc (0 - a / 2) (0 + a / 2)) (𝓕 (gaussianPhi σ)) =
      (1 / 8 : ℝ) * (σ * Real.sqrt (2 * Real.pi)) := by
    rw [hfHat_norm, linfNormOn_fourierTransform_gaussianPhi hσ ha.le 0]
    have hmax0 : max (0 : ℝ) (|(0 : ℝ)| - a / 2) = 0 := by
      rw [abs_zero]
      exact max_eq_left (by linarith)
    rw [hmax0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    dsimp only [a]
    ring
  have hpos_c : 0 < σ * Real.sqrt (2 * Real.pi) := by positivity
  have hlow_eq : (a / 2 - -(a / 2)) * ((199 / 200 : ℝ) * (σ * Real.sqrt (2 * Real.pi))) =
      (199 / 800 : ℝ) * (σ * Real.sqrt (2 * Real.pi)) := by
    dsimp only [a]
    ring
  refine ⟨f, hf_pw, ha, ha1, hσ, hf_cont, hf_ne, ?_⟩
  rw [hrhs_eq]
  nlinarith

end Papers.arxiv_2109_02494
end

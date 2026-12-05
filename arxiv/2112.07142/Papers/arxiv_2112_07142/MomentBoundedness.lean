module

/- Source paper attribution (adapted work):
Adapted by AI-generated Lean 4 formalization from: Ryo Ikehata,
"$L^{2}$-blowup estimates of the plate equation", arXiv:2112.07142
(https://arxiv.org/abs/2112.07142). Copyright © 2021 Ryo Ikehata.
Source distributed under Creative Commons Attribution 4.0 International
(CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
This adapted formalization is provided without warranties of any kind
(Section 5, Disclaimer of Warranties, CC BY 4.0) and does not imply
endorsement by the original author. -/

public import PaperLib.Analysis.PDE.BiharmonicWave.Basic
public import PaperLib.Analysis.PDE.BiharmonicWave.Energy
public import PaperLib.Analysis.PDE.BiharmonicWave.Multiplier
public import PaperLib.Analysis.PDE.BiharmonicWave.Solution

import PaperLib.Analysis.Fourier.WeightedMoment.Oscillatory
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Weighted-Moment $L^{2}$-Boundedness for the Whole-Space Plate Equation

This module formalizes the vanishing-moment Fourier decay lemma, the resulting global $L^{2}$
boundedness theorems in dimensions $n = 1, 2, 3, 4$, and the Section 1 derivative-type
vanishing-moment examples and concrete non-vacuity witnesses for the homogeneous biharmonic plate
equation $u_{tt} + \Delta^{2} u = 0$ on $\mathbb{R}^{n}$ (`arXiv:2112.07142`).

## Main declarations

* `lemma_five_one`: second-order angular-frequency Fourier remainder estimate for
  $f \in L^{1,\gamma}(\mathbb{R}^{n})$ ($\gamma \in (1, 2]$) with vanishing zeroth and first
  moments.
* `Papers.arxiv_2112_07142.theorem_one_three`: global-in-time $L^{2}$ bound
  $\|u(t)\|_{L^{2}} \le C(\|u_{0}\|_{L^{2}} + \|u_{1}\|_{L^{2}} + \|u_{1}\|_{L^{1,\gamma}})$ for
  $n \in \{3, 4\}$ under $\int u_{1} = 0$ with $\gamma \in (0, 1]$ ($n = 4$) or
  $\gamma \in (1/2, 1]$ ($n = 3$).
* `theorem_one_four`: global-in-time $L^{2}$ bound for $n \in \{1, 2\}$ under
  $\int u_{1} = 0$ and $\int x_{j} u_{1} = 0$ ($j = 1, \dots, n$) with $\gamma \in (1, 2]$ ($n = 2$)
  or $\gamma \in (3/2, 2]$ ($n = 1$).
* `vanishing_moments_odd_deriv_dim_one`: arbitrary odd test-function derivative
  $g' \in L^{2}(\mathbb{R}) \cap L^{1,2}(\mathbb{R})$ with vanishing zeroth and first moments.
* `Papers.arxiv_2112_07142.vanishing_moments_prod_deriv_dim_two`: arbitrary product derivative
  $(x_{1}, x_{2}) \mapsto g'(x_{1}) h'(x_{2})$ in $L^{2}(\mathbb{R}^{2}) \cap
  L^{1,2}(\mathbb{R}^{2})$ with vanishing zeroth and first moments.
* `Papers.arxiv_2112_07142.exists_nontrivial_theorem_one_three_witness`,
  `exists_nontrivial_theorem_one_four_witness`: concrete nonzero smooth-bump initial
  data and energy solutions satisfying the hypotheses and conclusions of both boundedness
  theorems in dimensions $n = 3, 4$ and $n = 1, 2$.

## Source correspondence

* `main.tex`:
  * Section 5, Lemma 5.1: `Papers.arxiv_2112_07142.lemma_five_one`.
  * Section 1 / Section 5, Theorem 1.3: `Papers.arxiv_2112_07142.theorem_one_three`.
  * Section 1 / Section 5, Theorem 1.4: `Papers.arxiv_2112_07142.theorem_one_four`.
  * Section 1, Examples (Eq. (1.4)):
    `Papers.arxiv_2112_07142.vanishing_moments_odd_deriv_dim_one`,
    `Papers.arxiv_2112_07142.vanishing_moments_prod_deriv_dim_two`, and
    `Papers.arxiv_2112_07142.exists_nontrivial_theorem_one_four_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_07142

open Filter MeasureTheory Metric Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Topology

/-! ### Vanishing-Moment Fourier Decay Lemma -/

/-- For $n \ge 1$ and $\gamma \in (1, 2]$, any real-valued $f \in L^{1,\gamma}(\mathbb{R}^{n})$
whose zeroth moment $\int f$ and coordinate first moments $\int x_{j} f(x)$ vanish satisfies
$\|\mathcal{F}_{\mathrm{ang}}(f)(\xi)\| \le C \|\xi\|^{\gamma} \|f\|_{1,\gamma}$ for all
$\xi \in \mathbb{R}^{n}$, for a constant $C > 0$ depending only on $\gamma$. -/
theorem lemma_five_one {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, MemWeightedL1 γ f →
        (∫ x, f x = 0) → (∀ j : Fin n, ∫ x, x j * f x = 0) →
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          ‖angFourier (fun x ↦ (f x : ℂ)) ξ‖ ≤ C * ‖ξ‖ ^ γ * weightedL1Norm γ f := by
  refine ⟨2, by norm_num, fun {n} _ {f} hf hP0 hP1 ξ ↦ ?_⟩
  exact norm_angFourier_ofReal_le_of_moments_zero hγ1.le hγ2 hf hP0 hP1 ξ

/-! ### Global $L^{2}$-Boundedness in Dimensions $n = 1, 2, 3, 4$ -/

private lemma toLp_ofReal_eq_toComplexLp {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (hu₁_2 : MemLp (fun x : E ↦ ((u₁ : E → ℝ) x : ℂ)) 2 volume) :
    hu₁_2.toLp (fun x : E ↦ ((u₁ : E → ℝ) x : ℂ)) = toComplexLp u₁ := by
  refine Lp.ext ?_
  filter_upwards [hu₁_2.coeFn_toLp, coeFn_toComplexLp u₁] with x hx1 hx2
  rw [hx1, hx2]

private lemma angFourierL2_toComplexLp_ae_eq {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {γ : ℝ} (u₁ : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)))
    (hu₁_w : MemWeightedL1 γ (u₁ : E → ℝ)) :
    (angFourierL2 (toComplexLp u₁) : E → ℂ) =ᵐ[volume]
      angFourier (fun x : E ↦ ((u₁ : E → ℝ) x : ℂ)) := by
  have hint : Integrable (fun x : E ↦ ((u₁ : E → ℝ) x : ℂ)) volume := hu₁_w.integrable.ofReal
  have hu₁_2r : MemLp (u₁ : E → ℝ) 2 volume := by
    have hvol : (volume : Measure E) ≤ (volume : Measure E).restrict ((⊤ : Opens E) : Set E) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    exact (Lp.memLp u₁).mono_measure hvol
  have hu₁_2 : MemLp (fun x : E ↦ ((u₁ : E → ℝ) x : ℂ)) 2 volume := hu₁_2r.ofReal
  rw [← toLp_ofReal_eq_toComplexLp u₁ hu₁_2]
  exact angFourierL2_toLp_ae_eq hint hu₁_2

private lemma norm_sq_plate_value_eq_integral_angFourierL2 {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (f : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    (2 * π) ^ Module.finrank ℝ E * ‖f‖ ^ 2 =
      ∫ ξ : E, ‖(angFourierL2 (toComplexLp f) : E → ℂ) ξ‖ ^ 2 := by
  rw [← norm_toComplexLp f, ← norm_sq_angFourierL2 (toComplexLp f),
    Lp.integral_norm_sq_eq_norm_sq]

private lemma plate_l2_bound_of_angFourier_bound
    {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hα : -(n : ℝ) < 2 * γ - 4) (M : ℝ) :
    ∃ C > 0, ∀ {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
      {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
      {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))},
      IsPlateEnergySolution u u₀ u₁ →
      MemWeightedL1 γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖angFourier (fun x ↦ ((u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ)) ξ‖ ≤
          M * ‖ξ‖ ^ γ * weightedL1Norm γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) →
      ∀ t : ℝ,
        ‖Wkp.value 2 (u t)‖ ≤
          C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
            weightedL1Norm γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1
  have hint_ball :
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ (2 * γ - 4)) B volume :=
    integrableOn_closedBall_norm_rpow hn hα 1
  let K : ℝ := ∫ ξ in B, ‖ξ‖ ^ (2 * γ - 4)
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_closedBall fun ξ _ ↦ by positivity
  let Csq : ℝ := max 2 (2 * M ^ 2 * K / (2 * π) ^ n)
  have hCsq_ge2 : 2 ≤ Csq := le_max_left _ _
  have hCsq_pos : 0 < Csq := lt_of_lt_of_le (by norm_num) hCsq_ge2
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun {u u₀ u₁} hu hu₁_w hF t ↦ ?_⟩
  let Ut := angFourierL2 (toComplexLp (Wkp.value 2 (u t)))
  let W₀ := angFourierL2 (toComplexLp (Wkp.value 2 u₀))
  let W₁ := angFourierL2 (toComplexLp u₁)
  let N₁ : ℝ := weightedL1Norm γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
  let g_in : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ M ^ 2 * N₁ ^ 2 * ‖ξ‖ ^ (2 * γ - 4)
  let g_out : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2
  let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    2 * ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 +
      2 * (B.indicator g_in ξ + Bᶜ.indicator g_out ξ)
  have hW₀_int :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp W₀).integrable_norm_pow two_ne_zero
  have hW₁_int : Integrable g_out volume :=
    (Lp.memLp W₁).integrable_norm_pow two_ne_zero
  have hg_in_int : Integrable (B.indicator g_in) volume :=
    IntegrableOn.integrable_indicator (hint_ball.const_mul (M ^ 2 * N₁ ^ 2))
      measurableSet_closedBall
  have hg_out_int : Integrable (Bᶜ.indicator g_out) volume :=
    (hW₁_int.integrableOn).integrable_indicator measurableSet_closedBall.compl
  have hdom_int : Integrable dom volume :=
    (hW₀_int.const_mul 2).add ((hg_in_int.add hg_out_int).const_mul 2)
  have hUt_int :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp Ut).integrable_norm_pow two_ne_zero
  have hfin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hfin
  have hnull : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ξ ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  have hmono_ae :
      ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤ dom ξ := by
    filter_upwards [angFourierL2_plateSolution_ae_eq_div hfin hu t,
      angFourierL2_toComplexLp_ae_eq u₁ hu₁_w, hnull] with ξ hUt hW₁ hξ0
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hcos_le :
        ‖((Real.cos (t * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            (W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤
          ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hsin_le :
        ‖((Real.sin (t * ‖ξ‖ ^ 2) / ‖ξ‖ ^ 2 : ℝ) : ℂ) *
            (W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤
          ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg ‖ξ‖), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)) (sq_nonneg _)
    have hsq_split : ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
        2 * ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 +
          2 * (‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2) ^ 2 := by
      have htri : ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤
          ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ +
            ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2 := by
        rw [hUt]
        exact (norm_add_le _ _).trans (add_le_add hcos_le hsin_le)
      have hsq : ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
          (‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ +
            ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2ab : (‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ +
            ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2) ^ 2 ≤
          2 * ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 +
            2 * (‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ -
          ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2)]
      exact hsq.trans h2ab
    have hbound_w1 :
        (‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2) ^ 2 ≤
          B.indicator g_in ξ + Bᶜ.indicator g_out ξ := by
      by_cases hξB : ξ ∈ B
      · rw [indicator_of_mem hξB, indicator_of_notMem (Set.notMem_compl_iff.mpr hξB), add_zero]
        have hFξ : ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤ M * ‖ξ‖ ^ γ * N₁ := by
          rw [hW₁]
          exact hF ξ
        have hrhs_sq :
            (‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2) ^ 2 ≤
              (M * ‖ξ‖ ^ γ * N₁ / ‖ξ‖ ^ 2) ^ 2 := by
          refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (sq_nonneg _)) ?_ 2
          exact div_le_div_of_nonneg_right hFξ (sq_nonneg _)
        have hpow_eq : (M * ‖ξ‖ ^ γ * N₁ / ‖ξ‖ ^ 2) ^ 2 = g_in ξ := by
          dsimp only [g_in]
          have hr_eq : (‖ξ‖ ^ γ) ^ 2 / (‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ (2 * γ - 4) := by
            rw [← Real.rpow_two (‖ξ‖ ^ γ), ← Real.rpow_mul hξ_pos.le,
              ← Real.rpow_two (‖ξ‖ ^ 2), ← Real.rpow_natCast ‖ξ‖ 2,
              ← Real.rpow_mul hξ_pos.le, ← Real.rpow_sub hξ_pos]
            congr 1
            ring
          calc (M * ‖ξ‖ ^ γ * N₁ / ‖ξ‖ ^ 2) ^ 2
              = (M ^ 2 * N₁ ^ 2) * ((‖ξ‖ ^ γ) ^ 2 / (‖ξ‖ ^ 2) ^ 2) := by ring
            _ = M ^ 2 * N₁ ^ 2 * ‖ξ‖ ^ (2 * γ - 4) := by rw [hr_eq]
        exact hrhs_sq.trans_eq hpow_eq
      · rw [indicator_of_notMem hξB, indicator_of_mem (Set.mem_compl hξB), zero_add]
        have h1lt : 1 < ‖ξ‖ := by
          simpa only [B, mem_closedBall_zero_iff, not_le] using hξB
        have h1sq : 1 ≤ ‖ξ‖ ^ 2 := by nlinarith
        have hdiv :
            ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ / ‖ξ‖ ^ 2 ≤
              ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ :=
          div_le_self (norm_nonneg _) h1sq
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (sq_nonneg _)) hdiv 2
    refine hsq_split.trans ?_
    dsimp only [dom]
    gcongr
  have hint_le :
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 ≤
        ∫ ξ : EuclideanSpace ℝ (Fin n), dom ξ :=
    integral_mono_ae hUt_int hdom_int hmono_ae
  have hdom_eval :
      ∫ ξ : EuclideanSpace ℝ (Fin n), dom ξ =
        2 * (∫ ξ : EuclideanSpace ℝ (Fin n), ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) +
          2 * (M ^ 2 * N₁ ^ 2 * K + ∫ ξ in Bᶜ, g_out ξ) := by
    have h1 :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          2 * ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) volume :=
      hW₀_int.const_mul 2
    have h2 :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          2 * (B.indicator g_in ξ + Bᶜ.indicator g_out ξ)) volume :=
      (hg_in_int.add hg_out_int).const_mul 2
    dsimp only [dom]
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_add hg_in_int hg_out_int, integral_indicator measurableSet_closedBall,
      integral_indicator measurableSet_closedBall.compl]
    dsimp only [g_in, K, B]
    rw [integral_const_mul]
  have hout_le :
      ∫ ξ in Bᶜ, g_out ξ ≤
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 :=
    setIntegral_le_integral hW₁_int (ae_of_all _ fun ξ ↦ sq_nonneg _)
  have hpl_t :
      (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
    simpa [finrank_euclideanSpace_fin] using
      norm_sq_plate_value_eq_integral_angFourierL2 (Wkp.value 2 (u t))
  have hpl_0 :
      (2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
    simpa [finrank_euclideanSpace_fin] using
      norm_sq_plate_value_eq_integral_angFourierL2 (Wkp.value 2 u₀)
  have hpl_1 :
      (2 * π) ^ n * ‖u₁‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(W₁ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := by
    simpa [finrank_euclideanSpace_fin] using norm_sq_plate_value_eq_integral_angFourierL2 u₁
  have hpi_pos : 0 < (2 * π) ^ n := pow_pos Real.two_pi_pos n
  have hpow_le : (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2 ≤
      2 * ((2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2) +
        2 * (M ^ 2 * N₁ ^ 2 * K + (2 * π) ^ n * ‖u₁‖ ^ 2) := by
    calc (2 * π) ^ n * ‖Wkp.value 2 (u t)‖ ^ 2
        = ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(Ut : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2 := hpl_t
      _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin n), dom ξ := hint_le
      _ = 2 * (∫ ξ : EuclideanSpace ℝ (Fin n), ‖(W₀ : EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ^ 2) +
            2 * (M ^ 2 * N₁ ^ 2 * K + ∫ ξ in Bᶜ, g_out ξ) := hdom_eval
      _ ≤ 2 * ((2 * π) ^ n * ‖Wkp.value 2 u₀‖ ^ 2) +
            2 * (M ^ 2 * N₁ ^ 2 * K + (2 * π) ^ n * ‖u₁‖ ^ 2) := by
          rw [← hpl_0]
          gcongr
          exact hout_le.trans_eq hpl_1.symm
  have hdiv_le : ‖Wkp.value 2 (u t)‖ ^ 2 ≤
      2 * ‖Wkp.value 2 u₀‖ ^ 2 + 2 * ‖u₁‖ ^ 2 + (2 * M ^ 2 * K / (2 * π) ^ n) * N₁ ^ 2 := by
    rw [← le_div_iff₀' hpi_pos] at hpow_le
    refine hpow_le.trans_eq ?_
    field_simp [hpi_pos.ne']
    ring
  have hCsq_le : ‖Wkp.value 2 (u t)‖ ^ 2 ≤ Csq * (‖Wkp.value 2 u₀‖ + ‖u₁‖ + N₁) ^ 2 := by
    have hcoeff : 2 * M ^ 2 * K / (2 * π) ^ n ≤ Csq := le_max_right _ _
    have ha : 0 ≤ ‖Wkp.value 2 u₀‖ := norm_nonneg _
    have hb : 0 ≤ ‖u₁‖ := norm_nonneg _
    have hc : 0 ≤ N₁ := weightedL1Norm_nonneg _ _ _
    have hsum_sq : ‖Wkp.value 2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + N₁ ^ 2 ≤
        (‖Wkp.value 2 u₀‖ + ‖u₁‖ + N₁) ^ 2 := by
      nlinarith
    calc ‖Wkp.value 2 (u t)‖ ^ 2
        ≤ 2 * ‖Wkp.value 2 u₀‖ ^ 2 + 2 * ‖u₁‖ ^ 2 + (2 * M ^ 2 * K / (2 * π) ^ n) * N₁ ^ 2 :=
          hdiv_le
      _ ≤ Csq * ‖Wkp.value 2 u₀‖ ^ 2 + Csq * ‖u₁‖ ^ 2 + Csq * N₁ ^ 2 := by
          gcongr
      _ = Csq * (‖Wkp.value 2 u₀‖ ^ 2 + ‖u₁‖ ^ 2 + N₁ ^ 2) := by ring
      _ ≤ Csq * (‖Wkp.value 2 u₀‖ + ‖u₁‖ + N₁) ^ 2 := by gcongr
  have hCsq_eq : Csq = (Real.sqrt Csq) ^ 2 := (Real.sq_sqrt hCsq_pos.le).symm
  rw [hCsq_eq, ← mul_pow] at hCsq_le
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (weightedL1Norm_nonneg _ _ _)))).1 hCsq_le

/-- Global $L^{2}$-boundedness of energy solutions to the biharmonic plate equation in dimensions
$n \in \{3, 4\}$: if $u_{1} \in L^{2} \cap L^{1,\gamma}$ with $\gamma \in (0, 1]$ ($n = 4$) or
$\gamma \in (1/2, 1]$ ($n = 3$) and $\int u_{1} = 0$, then
$\|u(t)\|_{L^{2}} \le C(\|u_{0}\|_{L^{2}} + \|u_{1}\|_{L^{2}} + \|u_{1}\|_{L^{1,\gamma}})$ for all
$t \in \mathbb{R}$, with $C > 0$ depending only on $n$ and $\gamma$. -/
theorem theorem_one_three {n : ℕ} (hn : n = 3 ∨ n = 4) {γ : ℝ}
    (hγ4 : n = 4 → 0 < γ ∧ γ ≤ 1) (hγ3 : n = 3 → 1 / 2 < γ ∧ γ ≤ 1) :
    ∃ C > 0, ∀ {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
      {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
      {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))},
      IsPlateEnergySolution u u₀ u₁ →
      MemWeightedL1 γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
      (∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) →
      ∀ t : ℝ,
        ‖Wkp.value 2 (u t)‖ ≤
          C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
            weightedL1Norm γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hγ0 : 0 ≤ γ := by
    rcases hn with rfl | rfl
    · linarith [(hγ3 rfl).1]
    · exact (hγ4 rfl).1.le
  have hγ1 : γ ≤ 1 := by
    rcases hn with rfl | rfl
    · exact (hγ3 rfl).2
    · exact (hγ4 rfl).2
  have hα : -(n : ℝ) < 2 * γ - 4 := by
    rcases hn with rfl | rfl
    · have h := (hγ3 rfl).1
      norm_num
      linarith
    · have h := (hγ4 rfl).1
      norm_num
      linarith
  obtain ⟨C, hCpos, hbound⟩ := plate_l2_bound_of_angFourier_bound hn1 hα 2
  refine ⟨C, hCpos, fun {u u₀ u₁} hu hu₁_w hP0 t ↦ hbound hu hu₁_w (fun ξ ↦ ?_) t⟩
  have hrem := norm_angFourier_ofReal_sub_integral_le hγ0 hγ1 hu₁_w ξ
  rwa [hP0, Complex.ofReal_zero, sub_zero] at hrem

/-- Global $L^{2}$-boundedness of energy solutions to the biharmonic plate equation in dimensions
$n \in \{1, 2\}$: if $u_{1} \in L^{2} \cap L^{1,\gamma}$ with $\gamma \in (1, 2]$ ($n = 2$) or
$\gamma \in (3/2, 2]$ ($n = 1$) and both $\int u_{1} = 0$ and $\int x_{j} u_{1}(x) = 0$ for all
$j$, then
$\|u(t)\|_{L^{2}} \le C(\|u_{0}\|_{L^{2}} + \|u_{1}\|_{L^{2}} + \|u_{1}\|_{L^{1,\gamma}})$ for all
$t \in \mathbb{R}$, with $C > 0$ depending only on $n$ and $\gamma$. -/
theorem theorem_one_four {n : ℕ} (hn : n = 1 ∨ n = 2) {γ : ℝ}
    (hγ2 : n = 2 → 1 < γ ∧ γ ≤ 2) (hγ1 : n = 1 → 3 / 2 < γ ∧ γ ≤ 2) :
    ∃ C > 0, ∀ {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
      {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
      {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))},
      IsPlateEnergySolution u u₀ u₁ →
      MemWeightedL1 γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
      (∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) →
      (∀ j : Fin n,
        ∫ x : EuclideanSpace ℝ (Fin n), x j * (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) →
      ∀ t : ℝ,
        ‖Wkp.value 2 (u t)‖ ≤
          C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
            weightedL1Norm γ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hγ_lo : 1 < γ := by
    rcases hn with rfl | rfl
    · linarith [(hγ1 rfl).1]
    · exact (hγ2 rfl).1
  have hγ_hi : γ ≤ 2 := by
    rcases hn with rfl | rfl
    · exact (hγ1 rfl).2
    · exact (hγ2 rfl).2
  have hα : -(n : ℝ) < 2 * γ - 4 := by
    rcases hn with rfl | rfl
    · have h := (hγ1 rfl).1
      norm_num
      linarith
    · have h := (hγ2 rfl).1
      norm_num
      linarith
  obtain ⟨M, _, hlem⟩ := lemma_five_one hγ_lo hγ_hi
  obtain ⟨C, hCpos, hbound⟩ := plate_l2_bound_of_angFourier_bound hn1 hα M
  refine ⟨C, hCpos, fun {u u₀ u₁} hu hu₁_w hP0 hP1 t ↦
    hbound hu hu₁_w (fun ξ ↦ hlem hn1 hu₁_w hP0 hP1 ξ) t⟩

/-! ### Vanishing-Moment Derivative Examples and Concrete Non-Vacuity Witnesses -/

private lemma memLp_and_memWeightedL1_of_continuous_hasCompactSupport
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {f : E → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) {γ : ℝ} (hγ : 0 ≤ γ) :
    MemLp f 2 volume ∧ MemWeightedL1 γ f volume := by
  refine ⟨hf_cont.memLp_of_hasCompactSupport hf_supp, ?_⟩
  rw [memWeightedL1_iff]
  refine ⟨hf_cont.integrable_of_hasCompactSupport hf_supp, ?_⟩
  have hcont_w : Continuous fun x : E ↦ ‖x‖ ^ γ * ‖f x‖ :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hγ).mul hf_cont.norm
  have hsupp_w : HasCompactSupport fun x : E ↦ ‖x‖ ^ γ * ‖f x‖ :=
    (hf_supp.norm).mul_left
  exact hcont_w.integrable_of_hasCompactSupport hsupp_w

private lemma integral_deriv_testFunction_real_eq_zero (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : ℝ, deriv (φ : ℝ → ℝ) x = 0 := by
  have hline : (fun x : ℝ ↦ deriv (φ : ℝ → ℝ) x) = fun x : ℝ ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    ext x
    rw [← TestFunction.lineDerivOp_one_apply_eq_deriv, TestFunction.lineDerivOp_apply]
  rw [hline]
  exact TestFunction.integral_lineDeriv_eq_zero φ 1

private lemma integral_mul_deriv_testFunction_real_eq_neg (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : ℝ, x * deriv (φ : ℝ → ℝ) x = -∫ x : ℝ, (φ : ℝ → ℝ) x := by
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
    (g := fun x : ℝ ↦ x) contDiffOn_id φ
  have hderiv_ψ : ∀ x : ℝ, deriv (ψ : ℝ → ℝ) x = (φ : ℝ → ℝ) x + x * deriv (φ : ℝ → ℝ) x := by
    intro x
    have hcoe : (ψ : ℝ → ℝ) = fun y : ℝ ↦ y * (φ : ℝ → ℝ) y := by
      simpa only [smul_eq_mul] using hψ
    have hφd : DifferentiableAt ℝ (φ : ℝ → ℝ) x :=
      (φ.contDiff.differentiable (by simp)) x
    have hd : HasDerivAt (fun y : ℝ ↦ y * (φ : ℝ → ℝ) y)
        (1 * (φ : ℝ → ℝ) x + x * deriv (φ : ℝ → ℝ) x) x :=
      (hasDerivAt_id x).mul hφd.hasDerivAt
    rw [hcoe, hd.deriv, one_mul]
  have hint_φ : Integrable (φ : ℝ → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hint_xdφ : Integrable (fun x : ℝ ↦ x * deriv (φ : ℝ → ℝ) x) volume :=
    (continuous_id.mul (φ.contDiff.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.deriv).mul_left
  have hzero : ∫ x : ℝ, deriv (ψ : ℝ → ℝ) x = 0 := integral_deriv_testFunction_real_eq_zero ψ
  simp_rw [hderiv_ψ] at hzero
  rw [integral_add hint_φ hint_xdφ] at hzero
  linarith

/-- Any odd smooth compactly supported test function `g : 𝓓((⊤ : Opens ℝ), ℝ)` yields an initial
velocity `x ↦ deriv g (x 0)` in `L² ∩ L^{1,2}` on `EuclideanSpace ℝ (Fin 1)` with vanishing zeroth
and first moments. -/
theorem vanishing_moments_odd_deriv_dim_one
    (g : 𝓓((⊤ : Opens ℝ), ℝ)) (hg : ∀ x : ℝ, g (-x) = -g x) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv (g : ℝ → ℝ) (x 0)) 2 volume ∧
      MemWeightedL1 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv (g : ℝ → ℝ) (x 0)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 1), deriv (g : ℝ → ℝ) (x 0) = 0) ∧
      (∀ j : Fin 1,
        ∫ x : EuclideanSpace ℝ (Fin 1), x j * deriv (g : ℝ → ℝ) (x 0) = 0) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ
  have hcont_dg : Continuous (deriv (g : ℝ → ℝ)) := g.contDiff.continuous_deriv (by simp)
  have hsupp_dg : HasCompactSupport (deriv (g : ℝ → ℝ)) := g.hasCompactSupport.deriv
  have hcont_u : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv (g : ℝ → ℝ) (x 0) :=
    hcont_dg.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hsupp_u : HasCompactSupport fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv (g : ℝ → ℝ) (x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ deriv (g : ℝ → ℝ) (x 0)) =
        deriv (g : ℝ → ℝ) ∘ e := rfl
    rw [heq]
    exact hsupp_dg.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  obtain ⟨hmem2, hmemw⟩ :=
    memLp_and_memWeightedL1_of_continuous_hasCompactSupport hcont_u hsupp_u (γ := 2) (by norm_num)
  have hint_g : ∫ x : ℝ, (g : ℝ → ℝ) x = 0 := by
    have hneg : ∫ x : ℝ, (g : ℝ → ℝ) (-x) = ∫ x : ℝ, (g : ℝ → ℝ) x :=
      integral_neg_eq_self (g : ℝ → ℝ) volume
    have hodd : ∫ x : ℝ, (g : ℝ → ℝ) (-x) = -∫ x : ℝ, (g : ℝ → ℝ) x := by
      simp_rw [hg, integral_neg]
    linarith
  refine ⟨hmem2, hmemw, ?_, fun j ↦ ?_⟩
  · have hproj := TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (ι := Fin 1) (deriv (g : ℝ → ℝ)) Set.univ 0
    simp only [Set.preimage_univ, setIntegral_univ] at hproj
    exact hproj.trans (integral_deriv_testFunction_real_eq_zero g)
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hproj := TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (ι := Fin 1) (fun t : ℝ ↦ t * deriv (g : ℝ → ℝ) t) Set.univ 0
    simp only [Set.preimage_univ, setIntegral_univ] at hproj
    have h1d : ∫ t : ℝ, t * deriv (g : ℝ → ℝ) t = 0 := by
      rw [integral_mul_deriv_testFunction_real_eq_neg g, hint_g, neg_zero]
    exact hproj.trans h1d

/-- For any pair of smooth compactly supported test functions `g, h : 𝓓((⊤ : Opens ℝ), ℝ)`, the
product derivative `(x ↦ deriv g (x 0) * deriv h (x 1))` on `EuclideanSpace ℝ (Fin 2)` lies in
`L² ∩ L^{1,2}` and has vanishing zeroth and coordinate first moments. -/
theorem vanishing_moments_prod_deriv_dim_two
    (g h : 𝓓((⊤ : Opens ℝ), ℝ)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦
        deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1)) 2 volume ∧
      MemWeightedL1 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦
        deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1)) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 2),
        deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1) = 0) ∧
      (∀ j : Fin 2,
        ∫ x : EuclideanSpace ℝ (Fin 2),
          x j * (deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1)) = 0) := by
  let ufun : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1)
  have hcont_dg : Continuous (deriv (g : ℝ → ℝ)) := g.contDiff.continuous_deriv (by simp)
  have hcont_dh : Continuous (deriv (h : ℝ → ℝ)) := h.contDiff.continuous_deriv (by simp)
  have hcont_u : Continuous ufun :=
    (hcont_dg.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
      (hcont_dh.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  let e₂ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he₂_mp : MeasurePreserving e₂ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hsupp_u : HasCompactSupport ufun := by
    obtain ⟨R₁, hR₁⟩ := g.hasCompactSupport.deriv.isCompact.isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := h.hasCompactSupport.deriv.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max R₁ 0 + max R₂ 0)) fun x hx ↦ ?_
    have hgx : deriv (g : ℝ → ℝ) (x 0) ≠ 0 := left_ne_zero_of_mul hx
    have hhx : deriv (h : ℝ → ℝ) (x 1) ≠ 0 := right_ne_zero_of_mul hx
    have hx0 : ‖x 0‖ ≤ max R₁ 0 :=
      (mem_closedBall_zero_iff.mp (hR₁ (subset_tsupport _ hgx))).trans (le_max_left _ _)
    have hx1 : ‖x 1‖ ≤ max R₂ 0 :=
      (mem_closedBall_zero_iff.mp (hR₂ (subset_tsupport _ hhx))).trans (le_max_left _ _)
    have hnorm : ‖x‖ ≤ max R₁ 0 + max R₂ 0 := by
      rw [PiLp.norm_eq_of_L2]
      calc √(∑ i : Fin 2, ‖x i‖ ^ 2)
          = √(‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by rw [Fin.sum_univ_two]
        _ ≤ √((max R₁ 0 + max R₂ 0) ^ 2) := Real.sqrt_le_sqrt (by
            nlinarith [le_max_right R₁ 0, le_max_right R₂ 0, norm_nonneg (x 0), norm_nonneg (x 1)])
        _ = max R₁ 0 + max R₂ 0 := Real.sqrt_sq (by positivity)
    exact mem_closedBall_zero_iff.mpr hnorm
  obtain ⟨hmem2, hmemw⟩ :=
    memLp_and_memWeightedL1_of_continuous_hasCompactSupport hcont_u hsupp_u (γ := 2) (by norm_num)
  have he₂_apply : ∀ x : EuclideanSpace ℝ (Fin 2), e₂ x = (x 0, x 1) := fun _ ↦ rfl
  refine ⟨hmem2, hmemw, ?_, fun j ↦ ?_⟩
  · have hcomp := he₂_mp.integral_comp'
        (fun p : ℝ × ℝ ↦ deriv (g : ℝ → ℝ) p.1 * deriv (h : ℝ → ℝ) p.2)
    have hprod : ∫ p : ℝ × ℝ, deriv (g : ℝ → ℝ) p.1 * deriv (h : ℝ → ℝ) p.2 =
        (∫ t : ℝ, deriv (g : ℝ → ℝ) t) * (∫ s : ℝ, deriv (h : ℝ → ℝ) s) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (deriv (g : ℝ → ℝ)) (deriv (h : ℝ → ℝ))
    rw [← hcomp] at hprod
    simp_rw [he₂_apply] at hprod
    rw [hprod, integral_deriv_testFunction_real_eq_zero g, zero_mul]
  · fin_cases j <;> dsimp
    · have hcomp := he₂_mp.integral_comp'
        (fun p : ℝ × ℝ ↦ (p.1 * deriv (g : ℝ → ℝ) p.1) * deriv (h : ℝ → ℝ) p.2)
      have hprod : ∫ p : ℝ × ℝ, (p.1 * deriv (g : ℝ → ℝ) p.1) * deriv (h : ℝ → ℝ) p.2 =
          (∫ t : ℝ, t * deriv (g : ℝ → ℝ) t) * (∫ s : ℝ, deriv (h : ℝ → ℝ) s) := by
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (fun t : ℝ ↦ t * deriv (g : ℝ → ℝ) t) (deriv (h : ℝ → ℝ))
      rw [← hcomp] at hprod
      simp_rw [he₂_apply] at hprod
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
            x 0 * (deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1))) =
          fun x : EuclideanSpace ℝ (Fin 2) ↦
            (x 0 * deriv (g : ℝ → ℝ) (x 0)) * deriv (h : ℝ → ℝ) (x 1) := by
        ext x; ring
      rw [heq, hprod, integral_deriv_testFunction_real_eq_zero h, mul_zero]
    · have hcomp := he₂_mp.integral_comp'
        (fun p : ℝ × ℝ ↦ deriv (g : ℝ → ℝ) p.1 * (p.2 * deriv (h : ℝ → ℝ) p.2))
      have hprod : ∫ p : ℝ × ℝ, deriv (g : ℝ → ℝ) p.1 * (p.2 * deriv (h : ℝ → ℝ) p.2) =
          (∫ t : ℝ, deriv (g : ℝ → ℝ) t) * (∫ s : ℝ, s * deriv (h : ℝ → ℝ) s) := by
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (deriv (g : ℝ → ℝ)) (fun s : ℝ ↦ s * deriv (h : ℝ → ℝ) s)
      rw [← hcomp] at hprod
      simp_rw [he₂_apply] at hprod
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
            x 1 * (deriv (g : ℝ → ℝ) (x 0) * deriv (h : ℝ → ℝ) (x 1))) =
          fun x : EuclideanSpace ℝ (Fin 2) ↦
            deriv (g : ℝ → ℝ) (x 0) * (x 1 * deriv (h : ℝ → ℝ) (x 1)) := by
        ext x; ring
      rw [heq, hprod, integral_deriv_testFunction_real_eq_zero g, zero_mul]

private lemma memLp_restr_top_of_memLp {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    {f : E → ℝ} (hf : MemLp f 2 (volume : Measure E)) :
    MemLp f 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma coeFn_toLp_restr_ae_eq {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    {f : E → ℝ} (hf : MemLp f 2 (volume : Measure E)) :
    ((memLp_restr_top_of_memLp hf).toLp f : E → ℝ) =ᵐ[volume] f := by
  have heq : ae (volume : Measure E) =
      ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  rw [Filter.EventuallyEq, heq]
  exact (memLp_restr_top_of_memLp hf).coeFn_toLp

private lemma memWeightedL1_of_ae_eq {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {γ : ℝ} {f g : E → ℝ} (hf : MemWeightedL1 γ f volume) (hfg : g =ᵐ[volume] f) :
    MemWeightedL1 γ g volume := by
  rw [memWeightedL1_iff] at hf ⊢
  refine ⟨hf.1.congr hfg.symm, hf.2.congr (hfg.symm.mono fun x hx ↦ ?_)⟩
  dsimp only
  rw [hx]

private lemma toLp_ne_zero_of_continuous {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {f : E → ℝ} (hf_cont : Continuous f) (hf_mem : MemLp f 2 volume)
    {x₀ : E} (hx₀ : f x₀ ≠ 0) :
    (memLp_restr_top_of_memLp hf_mem).toLp f ≠ 0 := by
  intro h0
  have hz :
      ((0 : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) : E → ℝ) =ᵐ[volume]
        0 := by
    have heq : ae (volume : Measure E) =
        ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [Filter.EventuallyEq, heq]
    exact Lp.coeFn_zero ℝ 2 _
  have hae : f =ᵐ[volume] (0 : E → ℝ) := by
    filter_upwards [coeFn_toLp_restr_ae_eq hf_mem, hz] with x hx1 hx2
    rw [← hx1, h0, hx2]
  have heq0 := (Continuous.ae_eq_iff_eq volume hf_cont continuous_const).1 hae
  exact hx₀ (congrFun heq0 x₀)

private lemma exists_nonzero_wkp_bump {n : ℕ} :
    ∃ u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2, u₀ ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ Set.mem_univ _⟩
  let u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2 :=
    Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ
  refine ⟨u₀, fun h0 ↦ ?_⟩
  have hval : Wkp.value 2 u₀ = 0 := by
    rw [h0, ← Wkp.valueL_apply, map_zero]
  rw [Wkp.value_ofTestFunctionₗ] at hval
  have hcoe :
      (testFunctionLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 φ :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] φ := by
    have heq : ae (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [Filter.EventuallyEq, heq]
    exact testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) 2 φ
  have hz :
      ((0 : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0 := by
    have heq : ae (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        ae ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [Filter.EventuallyEq, heq]
    exact Lp.coeFn_zero ℝ 2 _
  have hae : (φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hcoe, hz] with x hx1 hx2
    rw [← hx1, hval, hx2]
  have heq0 := (Continuous.ae_eq_iff_eq volume φ.continuous continuous_const).1 hae
  have hval0 := congrFun heq0 0
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  change b 0 = 0 at hval0
  linarith

private lemma exists_nontrivial_odd_bump_dim {n : ℕ} (hn : 1 ≤ n) :
    ∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        (∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_wkp_bump (n := n)
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x i₀ * b x
  have hf_cont : Continuous f :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀).mul b.continuous
  have hf_supp : HasCompactSupport f := b.hasCompactSupport.mul_left
  obtain ⟨hf_mem2, hf_memw⟩ :=
    memLp_and_memWeightedL1_of_continuous_hasCompactSupport hf_cont hf_supp zero_le_one
  let u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_restr_top_of_memLp hf_mem2).toLp f
  have hx₀ : f ((1 / 2 : ℝ) • EuclideanSpace.single i₀ 1) ≠ 0 := by
    dsimp only [f]
    have hnorm : ‖(1 / 2 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)‖ ≤ 1 := by
      rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
      norm_num
    rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm), mul_one, PiLp.smul_apply,
      PiLp.single_apply]
    simp
  have hu₁_ne : u₁ ≠ 0 := toLp_ne_zero_of_continuous hf_cont hf_mem2 hx₀
  have hcoe := coeFn_toLp_restr_ae_eq hf_mem2
  have hu₁_w : MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    memWeightedL1_of_ae_eq hf_memw hcoe
  have hf_int0 : ∫ x : EuclideanSpace ℝ (Fin n), f x = 0 := by
    have hneg : ∫ x : EuclideanSpace ℝ (Fin n), f (-x) = ∫ x : EuclideanSpace ℝ (Fin n), f x :=
      integral_neg_eq_self f volume
    have hodd : ∀ x : EuclideanSpace ℝ (Fin n), f (-x) = -f x := fun x ↦ by
      dsimp only [f]
      rw [PiLp.neg_apply, b.neg]
      ring
    simp_rw [hodd, integral_neg] at hneg
    linarith
  have hu₁_int0 : ∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
    (integral_congr_ae hcoe).trans hf_int0
  exact ⟨plateSolution u₀ u₁, u₀, u₁, plateSolution_isPlateEnergySolution u₀ u₁, hu₀, hu₁_ne,
    hu₁_w, hu₁_int0⟩

/-- **Non-vacuity witness for global $L^{2}$-boundedness in dimensions $n = 3, 4$**: there exist
explicit nonzero smooth-bump Cauchy data `(u₀, u₁)` with vanishing zeroth moment and global plate
energy solutions satisfying the uniform $L^{2}$ bound in both $n = 3$ and $n = 4$ (for
$\gamma = 1$). -/
theorem exists_nontrivial_theorem_one_three_witness :
    (∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
        (∫ x : EuclideanSpace ℝ (Fin 3), (u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0) ∧
        ∃ C > 0, ∀ t : ℝ,
          ‖Wkp.value 2 (u t)‖ ≤
            C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
              weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin 3) → ℝ))) ∧
    (∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 4))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 4))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 4))) : Set (EuclideanSpace ℝ (Fin 4))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        MemWeightedL1 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) ∧
        (∫ x : EuclideanSpace ℝ (Fin 4), (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ) x = 0) ∧
        ∃ C > 0, ∀ t : ℝ,
          ‖Wkp.value 2 (u t)‖ ≤
            C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
              weightedL1Norm 1 (u₁ : EuclideanSpace ℝ (Fin 4) → ℝ))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, u₀, u₁, hu, hu₀, hu₁, hw, hp0⟩ := exists_nontrivial_odd_bump_dim (n := 3) (by omega)
    obtain ⟨C, hCpos, hbound⟩ := theorem_one_three (n := 3) (Or.inl rfl) (γ := 1)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
    exact ⟨u, u₀, u₁, hu, hu₀, hu₁, hw, hp0, C, hCpos, hbound hu hw hp0⟩
  · obtain ⟨u, u₀, u₁, hu, hu₀, hu₁, hw, hp0⟩ := exists_nontrivial_odd_bump_dim (n := 4) (by omega)
    obtain ⟨C, hCpos, hbound⟩ := theorem_one_three (n := 4) (Or.inr rfl) (γ := 1)
      (fun _ ↦ ⟨zero_lt_one, le_rfl⟩) (fun h ↦ absurd h (by decide))
    exact ⟨u, u₀, u₁, hu, hu₀, hu₁, hw, hp0, C, hCpos, hbound hu hw hp0⟩

private lemma exists_nontrivial_vanishing_moments_witness_of_fun {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_mem2 : MemLp f 2 volume)
    (hf_memw : MemWeightedL1 2 f volume) (hf_p0 : ∫ x : EuclideanSpace ℝ (Fin n), f x = 0)
    (hf_p1 : ∀ j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), x j * f x = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : f x₀ ≠ 0)
    (hbound_thm :
      ∃ C > 0, ∀ {u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
        {u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2}
        {u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))},
        IsPlateEnergySolution u u₀ u₁ →
        MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) →
        (∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) →
        (∀ j : Fin n,
          ∫ x : EuclideanSpace ℝ (Fin n), x j * (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) →
        ∀ t : ℝ,
          ‖Wkp.value 2 (u t)‖ ≤
            C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
              weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ))) :
    ∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) ∧
        (∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) ∧
        (∀ j : Fin n,
          ∫ x : EuclideanSpace ℝ (Fin n), x j * (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0) ∧
        ∃ C > 0, ∀ t : ℝ,
          ‖Wkp.value 2 (u t)‖ ≤
            C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
              weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  obtain ⟨u₀, hu₀⟩ := exists_nonzero_wkp_bump (n := n)
  let u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_restr_top_of_memLp hf_mem2).toLp f
  have hu₁_ne : u₁ ≠ 0 := toLp_ne_zero_of_continuous hf_cont hf_mem2 hx₀
  have hcoe := coeFn_toLp_restr_ae_eq hf_mem2
  have hu₁_w : MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    memWeightedL1_of_ae_eq hf_memw hcoe
  have hu₁_p0 : ∫ x : EuclideanSpace ℝ (Fin n), (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
    (integral_congr_ae hcoe).trans hf_p0
  have hu₁_p1 : ∀ j : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin n), x j * (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
    fun j ↦ (integral_congr_ae (hcoe.mono fun x hx ↦ by dsimp only; rw [hx])).trans (hf_p1 j)
  obtain ⟨C, hCpos, hbound⟩ := hbound_thm
  exact ⟨plateSolution u₀ u₁, u₀, u₁, plateSolution_isPlateEnergySolution u₀ u₁, hu₀, hu₁_ne,
    hu₁_w, hu₁_p0, hu₁_p1, C, hCpos, hbound (plateSolution_isPlateEnergySolution u₀ u₁)
      hu₁_w hu₁_p0 hu₁_p1⟩

/-- **Non-vacuity witness for global $L^{2}$-boundedness in dimensions $n = 1, 2$**: explicit
nonzero smooth-bump odd-derivative and product-derivative test data feed into the vanishing-moment
examples and satisfy the uniform $L^{2}$ bound in both $n = 1$ and $n = 2$ (for $\gamma = 2$). -/
theorem exists_nontrivial_theorem_one_four_witness :
    (∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
        (∫ x : EuclideanSpace ℝ (Fin 1), (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0) ∧
        (∀ j : Fin 1,
          ∫ x : EuclideanSpace ℝ (Fin 1), x j * (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ) x = 0) ∧
        ∃ C > 0, ∀ t : ℝ,
          ‖Wkp.value 2 (u t)‖ ≤
            C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
              weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin 1) → ℝ))) ∧
    (∃ (u : ℝ → Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2)
      (u₀ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2 2)
      (u₁ : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))),
      IsPlateEnergySolution u u₀ u₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
        MemWeightedL1 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
        (∫ x : EuclideanSpace ℝ (Fin 2), (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0) ∧
        (∀ j : Fin 2,
          ∫ x : EuclideanSpace ℝ (Fin 2), x j * (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0) ∧
        ∃ C > 0, ∀ t : ℝ,
          ‖Wkp.value 2 (u t)‖ ≤
            C * (‖Wkp.value 2 u₀‖ + ‖u₁‖ +
              weightedL1Norm 2 (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ))) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let gfun : ℝ → ℝ := fun x ↦ x * b x
  have hg_smooth : ContDiff ℝ ∞ gfun := contDiff_id.mul b.contDiff
  have hg_supp : HasCompactSupport gfun := b.hasCompactSupport.mul_left
  let g : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨gfun, hg_smooth, hg_supp, fun _ _ ↦ Set.mem_univ _⟩
  have hg_odd : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
    change (-x) * b (-x) = -(x * b x)
    rw [b.neg]
    ring
  have hderiv0 : deriv (g : ℝ → ℝ) 0 = 1 := by
    have hev : (g : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [b.eventuallyEq_one] with x hx
      change x * b x = x
      rw [hx, Pi.one_apply, mul_one]
    rw [hev.deriv_eq, deriv_id (0 : ℝ)]
  refine ⟨?_, ?_⟩
  · let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ deriv (g : ℝ → ℝ) (x 0)
    obtain ⟨hf_mem2, hf_memw, hf_p0, hf_p1⟩ := vanishing_moments_odd_deriv_dim_one g hg_odd
    have hf_cont : Continuous f₁ :=
      (g.contDiff.continuous_deriv (by simp)).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    have hf0 : f₁ 0 ≠ 0 := by
      dsimp only [f₁]
      rw [PiLp.zero_apply, hderiv0]
      exact one_ne_zero
    exact exists_nontrivial_vanishing_moments_witness_of_fun hf_cont hf_mem2 hf_memw hf_p0 hf_p1
      hf0 (theorem_one_four (n := 1) (Or.inl rfl) (γ := 2)
        (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨by norm_num, le_rfl⟩))
  · let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ deriv (g : ℝ → ℝ) (x 0) * deriv (g : ℝ → ℝ) (x 1)
    obtain ⟨hf_mem2, hf_memw, hf_p0, hf_p1⟩ := vanishing_moments_prod_deriv_dim_two g g
    have hcont_dg : Continuous (deriv (g : ℝ → ℝ)) := g.contDiff.continuous_deriv (by simp)
    have hf_cont : Continuous f₂ :=
      (hcont_dg.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
        (hcont_dg.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    have hf0 : f₂ 0 ≠ 0 := by
      dsimp only [f₂]
      rw [PiLp.zero_apply, PiLp.zero_apply, hderiv0, mul_one]
      exact one_ne_zero
    exact exists_nontrivial_vanishing_moments_witness_of_fun hf_cont hf_mem2 hf_memw hf_p0 hf_p1
      hf0 (theorem_one_four (n := 2) (Or.inr rfl) (γ := 2)
        (fun _ ↦ ⟨by norm_num, le_rfl⟩) (fun h ↦ absurd h (by decide)))

end Papers.arxiv_2112_07142

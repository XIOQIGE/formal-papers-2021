module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08825.MetaDistribution

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Corollary 1: Convergence of the Repaired Beta Approximation (`cor:beta_approx`, eq. (12))

Complements `MetaDistribution.lean` for Corollary 1 (`cor:beta_approx`, eqs. (12)–(17)) of
`arXiv:2109.08825v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`tendsto_betaApproxPDFSeq_of_xi_eq_one`**: when `ξ = 1`, for **all** `λ > 0`, the Beta
   approximation sequence is stationary from `n = 0` and agrees identically with the self-consistent
   Beta fixed-point density `betaPDFReal a_lim b_lim`.
2. **`exists_subseq_tendsto_betaApproxPDFSeq`**: for **all** `λ > 0`, the interference coefficient
   pairs `(η_n^{(1)}, η_n^{(2)})` stay inside a compact invariant box `etaBox`, yielding a
   subsequence `φ` along which `(c_{φ(n)}^{(1)}, c_{φ(n)}^{(2)})` and `betaApproxPDFSeq ... (φ n)`
   converge pointwise everywhere on `ℝ` to a nondegenerate `betaPDFReal a_lim b_lim`.
3. **`exists_lam_pos_tendsto_betaApproxPDFSeq`**: for an explicit positive-density contraction
   regime `0 < λ < λ₀`, `etaBoxStep` is a `1/2`-contraction on `etaBox`, yielding full-sequence
   convergence `betaApproxPDFSeq ... n u → betaPDFReal a_lim b_lim u` for all `u : ℝ` to the
   unique fixed point of the Beta moment recursion.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-- **Corollary 1 exact convergence when `ξ = 1`**: for **all** `λ > 0` (`0 < θ, r, ρ`, `2 < α`,
`0 < p < 1`), `betaApproxEtaSeq` and `betaApproxPDFSeq` are constant for all `n : ℕ` and agree
with the self-consistent Beta fixed-point density `betaPDFReal a_lim b_lim`. -/
theorem tendsto_betaApproxPDFSeq_of_xi_eq_one {lam theta r alpha rho p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hp0 : 0 < p) (hp1 : p < 1) :
    let c1 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha 1 p) 1
    let c2 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha 1 p) 2
    let b := betaApproxBetaRepaired c1 c2
    let a := betaApproxAlpha c1 b
    0 < a ∧ 0 < b ∧ 0 < c1 ∧ c1 ^ 2 < c2 ∧ c2 < c1 ∧ c1 < 1 ∧
      c1 = betaApproxMoment theta r alpha rho lam (etaIterTerm alpha 1 p (betaMeasure a b)) 1 ∧
      c2 = betaApproxMoment theta r alpha rho lam (etaIterTerm alpha 1 p (betaMeasure a b)) 2 ∧
      (∀ n : ℕ, ∀ u : ℝ,
        betaApproxPDFSeq theta r alpha rho lam 1 p n u = betaPDFReal a b u) ∧
      (∀ u : ℝ, Tendsto (fun n : ℕ ↦ betaApproxPDFSeq theta r alpha rho lam 1 p n u)
        atTop (𝓝 (betaPDFReal a b u))) := by
  intro c1 c2 b a
  have h0 := betaApproxMeasureSeq_moments_and_density hlam htheta hr hrho halpha
    one_pos le_rfl hp0 hp1 0
  rcases h0 with ⟨_, _, _, hc1_pos, hc12, hc21, hc1_lt, ha_pos, hb_pos, hseq0, _, _⟩
  simp only [betaApproxEtaSeq_zero] at hc1_pos hc12 hc21 hc1_lt ha_pos hb_pos
  have heta_eq : ∀ {F : Measure ℝ} [IsProbabilityMeasure F] {k : ℕ} (hk : 1 ≤ k),
      etaIterTerm alpha 1 p F k = etaInitTermRepaired alpha 1 p k := by
    intro F _ k hk
    rw [etaIterTerm_apply, etaInitTermRepaired_eq_integral halpha hk]
    congr 1
    simp [integral_const]
  have heta_seq : ∀ n k : ℕ, 1 ≤ k →
      betaApproxEtaSeq theta r alpha rho lam 1 p n k = etaInitTermRepaired alpha 1 p k := by
    intro n k hk
    cases n with
    | zero => rw [betaApproxEtaSeq_zero]
    | succ n =>
      have hprob := (betaApproxMeasureSeq_moments_and_density hlam htheta hr hrho halpha
        one_pos le_rfl hp0 hp1 n).2.2.2.2.2.2.2.2.2.2.1
      rw [betaApproxEtaSeq_succ]
      exact heta_eq hk
  have hmom_const : ∀ n : ℕ, ∀ m ∈ Finset.Icc 1 2,
      betaApproxMoment theta r alpha rho lam (betaApproxEtaSeq theta r alpha rho lam 1 p n) m =
        betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha 1 p) m := by
    intro n m hm
    have hsum : ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) *
          betaApproxEtaSeq theta r alpha rho lam 1 p n k =
        ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * etaInitTermRepaired alpha 1 p k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [heta_seq n k (Finset.mem_Icc.mp hk).1]
    rw [betaApproxMoment_def, betaApproxMoment_def, hsum]
  have hpdf_const : ∀ n : ℕ, ∀ u : ℝ,
      betaApproxPDFSeq theta r alpha rho lam 1 p n u = betaPDFReal a b u := by
    intro n u
    rw [betaApproxPDFSeq_def]
    have h1 := hmom_const n 1 (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩)
    have h2 := hmom_const n 2 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
    dsimp only
    rw [h1, h2]
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha_pos hb_pos
  have hc1_fix : c1 =
      betaApproxMoment theta r alpha rho lam (etaIterTerm alpha 1 p (betaMeasure a b)) 1 := by
    dsimp only [c1]
    have hsum : ∑ k ∈ Finset.Icc 1 1, (Nat.choose 1 k : ℝ) * etaInitTermRepaired alpha 1 p k =
        ∑ k ∈ Finset.Icc 1 1, (Nat.choose 1 k : ℝ) *
          etaIterTerm alpha 1 p (betaMeasure a b) k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [heta_eq (Finset.mem_Icc.mp hk).1]
    rw [betaApproxMoment_def, betaApproxMoment_def, hsum]
  have hc2_fix : c2 =
      betaApproxMoment theta r alpha rho lam (etaIterTerm alpha 1 p (betaMeasure a b)) 2 := by
    dsimp only [c2]
    have hsum : ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) * etaInitTermRepaired alpha 1 p k =
        ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) *
          etaIterTerm alpha 1 p (betaMeasure a b) k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [heta_eq (Finset.mem_Icc.mp hk).1]
    rw [betaApproxMoment_def, betaApproxMoment_def, hsum]
  exact ⟨ha_pos, hb_pos, hc1_pos, hc12, hc21, hc1_lt, hc1_fix, hc2_fix, hpdf_const,
    fun u ↦ tendsto_const_nhds.congr fun n ↦ (hpdf_const n u).symm⟩

private def etaBox (alpha xi p : ℝ) : Set (ℝ × ℝ) :=
  let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
  let I2 := (1 - 2 / alpha) * I1
  { y : ℝ × ℝ |
    I1 * (p * xi) ≤ y.1 ∧ y.1 ≤ I1 * p ∧
      -I2 * p ^ 2 ≤ y.2 ∧ y.2 ≤ -I2 * (p * xi) ^ 2 ∧
      (I1 - p * I2) * (p * xi) ≤ y.1 + y.2 }

private lemma isCompact_etaBox (alpha xi p : ℝ) : IsCompact (etaBox alpha xi p) := by
  let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
  let I2 := (1 - 2 / alpha) * I1
  have hsub : etaBox alpha xi p ⊆
      Set.Icc (I1 * (p * xi)) (I1 * p) ×ˢ Set.Icc (-I2 * p ^ 2) (-I2 * (p * xi) ^ 2) := by
    intro y hy
    exact ⟨⟨hy.1, hy.2.1⟩, ⟨hy.2.2.1, hy.2.2.2.1⟩⟩
  have h1 : IsClosed {y : ℝ × ℝ | I1 * (p * xi) ≤ y.1} :=
    isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {y : ℝ × ℝ | y.1 ≤ I1 * p} :=
    isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {y : ℝ × ℝ | -I2 * p ^ 2 ≤ y.2} :=
    isClosed_le continuous_const continuous_snd
  have h4 : IsClosed {y : ℝ × ℝ | y.2 ≤ -I2 * (p * xi) ^ 2} :=
    isClosed_le continuous_snd continuous_const
  have h5 : IsClosed {y : ℝ × ℝ | (I1 - p * I2) * (p * xi) ≤ y.1 + y.2} :=
    isClosed_le continuous_const (continuous_fst.add continuous_snd)
  have hclosed : IsClosed (etaBox alpha xi p) :=
    h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsub

private lemma etaBox_radial_pos {alpha : ℝ} (halpha : 2 < alpha) :
    let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
    let I2 := (1 - 2 / alpha) * I1
    0 < I1 ∧ 0 < I2 ∧ I2 < I1 := by
  have hα0 : 0 < alpha := zero_lt_two.trans halpha
  have hδ1 : 2 / alpha < 1 := (div_lt_one hα0).mpr halpha
  have hsin : 0 < Real.sin (Real.pi * (2 / alpha)) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (div_pos two_pos hα0)) (mul_lt_of_lt_one_right Real.pi_pos hδ1)
  intro I1 I2
  have hI1 : 0 < I1 := by dsimp [I1]; positivity
  have hI2 : 0 < I2 := mul_pos (sub_pos.mpr hδ1) hI1
  have hI2_lt : I2 < I1 := by dsimp [I2]; nlinarith [div_pos two_pos hα0]
  exact ⟨hI1, hI2, hI2_lt⟩

private lemma etaBox_signs {alpha xi p : ℝ} (halpha : 2 < alpha) (hxi0 : 0 < xi)
    (hp0 : 0 < p) (hp1 : p < 1) {y : ℝ × ℝ} (hy : y ∈ etaBox alpha xi p) :
    0 < y.1 ∧ y.2 < 0 ∧ 0 < y.1 + y.2 := by
  obtain ⟨hI1, hI2, hI2_lt⟩ := etaBox_radial_pos halpha
  have hy1 : 0 < y.1 := lt_of_lt_of_le (by positivity) hy.1
  have hy2 : y.2 < 0 := lt_of_le_of_lt hy.2.2.2.1 (by
    have : 0 < (1 - 2 / alpha) * (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))) *
        (p * xi) ^ 2 := mul_pos hI2 (sq_pos_of_pos (mul_pos hp0 hxi0))
    linarith)
  have hgap : 0 < (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha))) -
      p * ((1 - 2 / alpha) * (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))))) *
      (p * xi) := by
    have h1 : p * ((1 - 2 / alpha) * (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha))))) <
        2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha))) := by
      nlinarith
    exact mul_pos (sub_pos.mpr h1) (mul_pos hp0 hxi0)
  exact ⟨hy1, hy2, lt_of_lt_of_le hgap hy.2.2.2.2⟩

private lemma etaInit_mem_etaBox {alpha xi p : ℝ} (halpha : 2 < alpha) (hxi0 : 0 < xi)
    (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    (etaInitTermRepaired alpha xi p 1, etaInitTermRepaired alpha xi p 2) ∈
      etaBox alpha xi p := by
  obtain ⟨hI1, hI2, _⟩ := etaBox_radial_pos halpha
  let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
  let I2 := (1 - 2 / alpha) * I1
  have he1 : etaInitTermRepaired alpha xi p 1 = I1 * (p * xi) := by
    simp [etaInitTermRepaired_apply, I1]
  have he2 : etaInitTermRepaired alpha xi p 2 = -I2 * (p * xi) ^ 2 := by
    rw [etaInitTermRepaired_apply, show (2 : ℕ) - 1 = 1 by rfl, Finset.prod_range_one]
    dsimp [I2, I1]; ring
  have hpxi_le : p * xi ≤ p := mul_le_of_le_one_right hp0.le hxi1
  have hpxi2_le : (p * xi) ^ 2 ≤ p ^ 2 := sq_le_sq' (by nlinarith) hpxi_le
  refine ⟨by rw [he1], by rw [he1]; exact mul_le_mul_of_nonneg_left hpxi_le hI1.le, ?_,
    by rw [he2], ?_⟩
  · rw [he2]; nlinarith [hI2, hpxi2_le]
  · rw [he1, he2]
    have hmul : (p * xi) ^ 2 ≤ p * (p * xi) := by nlinarith [hp0, hxi0, hxi1]
    nlinarith [hI2]

private lemma etaIterTerm_mem_etaBox {alpha xi p : ℝ} (halpha : 2 < alpha) (hxi0 : 0 < xi)
    (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : ∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1) :
    (etaIterTerm alpha xi p F 1, etaIterTerm alpha xi p F 2) ∈ etaBox alpha xi p := by
  obtain ⟨hI1, hI2, _⟩ := etaBox_radial_pos halpha
  let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
  let I2 := (1 - 2 / alpha) * I1
  have hJ1 : ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((1 : ℕ) : ℝ)) = I1 := by
    simpa [I1] using radialCoeff_eq_prod_sin halpha (k := 1) le_rfl
  have hJ2 : ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((2 : ℕ) : ℝ)) = I2 := by
    have hr2 := radialCoeff_eq_prod_sin halpha (k := 2) (by decide)
    rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.prod_range_one] at hr2
    dsimp [I2, I1]; norm_num at hr2 ⊢; linarith
  let q : ℝ → ℝ := fun t ↦ p * xi / (xi + (1 - xi) * p * t)
  have h1xi : 0 ≤ 1 - xi := sub_nonneg.mpr hxi1
  have hq_bd : ∀ᵐ t ∂F, p * xi ≤ q t ∧ q t ≤ p := by
    filter_upwards [hF] with t ht
    have hden_pos : 0 < xi + (1 - xi) * p * t := by
      have : 0 ≤ (1 - xi) * p * t := mul_nonneg (mul_nonneg h1xi hp0.le) ht.1; linarith
    have hden_le : xi + (1 - xi) * p * t ≤ 1 := by
      have hpt : p * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hp0.le).trans (by linarith)
      have h1 : (1 - xi) * p * t ≤ 1 - xi := by
        rw [mul_assoc]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpt h1xi
      linarith
    exact ⟨le_div_self (mul_nonneg hp0.le hxi0.le) hden_pos hden_le,
      (div_le_iff₀ hden_pos).mpr (by nlinarith [mul_nonneg (mul_nonneg h1xi hp0.le) ht.1])⟩
  have hq_meas : Measurable q :=
    measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))
  have hq_int : Integrable q F := (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable
    (hq_bd.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg ((mul_pos hp0 hxi0).le.trans ht.1)]; exact ht.2.trans hp1.le)
  have hq2_int : Integrable (fun t ↦ q t ^ 2) F := (integrable_const (1 : ℝ)).mono'
    (hq_meas.pow_const 2).aestronglyMeasurable (hq_bd.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hq1 : q t ≤ 1 := ht.2.trans hp1.le
      nlinarith [(mul_pos hp0 hxi0).le.trans ht.1])
  have hIq1_lo : p * xi ≤ ∫ t, q t ∂F := by
    simpa using integral_mono_ae (integrable_const (p * xi)) hq_int (hq_bd.mono fun _ ht ↦ ht.1)
  have hIq1_hi : ∫ t, q t ∂F ≤ p := by
    simpa using integral_mono_ae hq_int (integrable_const p) (hq_bd.mono fun _ ht ↦ ht.2)
  have hIq2_lo : (p * xi) ^ 2 ≤ ∫ t, q t ^ 2 ∂F := by
    simpa using integral_mono_ae (integrable_const ((p * xi) ^ 2)) hq2_int
      (hq_bd.mono fun _ ht ↦ sq_le_sq' (by nlinarith [ht.1, hp0, hxi0]) ht.1)
  have hIq2_hi : ∫ t, q t ^ 2 ∂F ≤ p ^ 2 := by
    simpa using integral_mono_ae hq2_int (integrable_const (p ^ 2))
      (hq_bd.mono fun _ ht ↦ sq_le_sq' (by nlinarith [ht.1, hp0, hxi0]) ht.2)
  have hIq2_le : ∫ t, q t ^ 2 ∂F ≤ p * ∫ t, q t ∂F := by
    rw [← integral_const_mul]
    exact integral_mono_ae hq2_int (hq_int.const_mul p)
      (hq_bd.mono fun _ ht ↦ by have := (mul_pos hp0 hxi0).le.trans ht.1; nlinarith [ht.2])
  have he1 : etaIterTerm alpha xi p F 1 = I1 * ∫ t, q t ∂F := by
    rw [etaIterTerm_apply, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul, hJ1]
    simp [q]
  have he2 : etaIterTerm alpha xi p F 2 = -I2 * ∫ t, q t ^ 2 ∂F := by
    rw [etaIterTerm_apply, show (-1 : ℝ) ^ (2 + 1) = -1 by norm_num, hJ2]
    dsimp only [q]; ring
  rw [he1, he2]
  refine ⟨mul_le_mul_of_nonneg_left hIq1_lo hI1.le,
    mul_le_mul_of_nonneg_left hIq1_hi hI1.le,
    by nlinarith [hI2, hIq2_hi], by nlinarith [hI2, hIq2_lo], ?_⟩
  have h1 : (I1 - p * I2) * (p * xi) ≤ (I1 - p * I2) * ∫ t, q t ∂F := by
    have : 0 ≤ I1 - p * I2 := by obtain ⟨_, _, h2lt⟩ := etaBox_radial_pos halpha; nlinarith
    exact mul_le_mul_of_nonneg_left hIq1_lo this
  nlinarith [hI2]

private noncomputable def etaMomentsToBeta (theta r alpha rho lam : ℝ) (y : ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let D := theta * r ^ alpha / rho
  let C := lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)
  let c1 := Real.exp (-D - C * y.1)
  let c2 := Real.exp (-(2 * D) - C * (2 * y.1 + y.2))
  let b := betaApproxBetaRepaired c1 c2
  let a := betaApproxAlpha c1 b
  (c1, c2, a, b)

private noncomputable def etaBoxStep (theta r alpha rho lam xi p : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let p4 := etaMomentsToBeta theta r alpha rho lam y
  let F := betaMeasure p4.2.2.1 p4.2.2.2
  (etaIterTerm alpha xi p F 1, etaIterTerm alpha xi p F 2)

private lemma betaApproxMoments_order_of_eta {theta r alpha rho lam : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) {eta : ℕ → ℝ} (h1 : 0 < eta 1)
    (h2 : eta 2 < 0) (h12 : 0 < eta 1 + eta 2) :
    let c1 := betaApproxMoment theta r alpha rho lam eta 1
    let c2 := betaApproxMoment theta r alpha rho lam eta 2
    0 < c1 ∧ c1 ^ 2 < c2 ∧ c2 < c1 ∧ c1 < 1 := by
  intro c1 c2
  set D : ℝ := theta * r ^ alpha / rho
  set C : ℝ := lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)
  have hD : 0 < D := by positivity
  have hC : 0 < C := by positivity
  have hc1_eq : c1 = Real.exp (-D - C * eta 1) := by
    simp only [c1, betaApproxMoment_apply, Nat.cast_one, one_mul, Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, D, C]
  have hc2_eq : c2 = Real.exp (-(2 * D) - C * (2 * eta 1 + eta 2)) := by
    have hs : ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) * eta k = 2 * eta 1 + eta 2 := by
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
      norm_num
    simp only [c2, betaApproxMoment_apply, Nat.cast_ofNat, hs, D, C]; ring_nf
  have hC2 := mul_neg_of_pos_of_neg hC h2
  have hC1 := mul_pos hC h1
  have hC12 := mul_pos hC h12
  refine ⟨hc1_eq ▸ Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [hc1_eq, hc2_eq, ← Real.exp_nat_mul]; apply Real.exp_lt_exp.mpr; push_cast; linarith
  · rw [hc1_eq, hc2_eq]; apply Real.exp_lt_exp.mpr; linarith
  · rw [hc1_eq, Real.exp_lt_one_iff]; linarith

private lemma etaMomentsToBeta_pos {lam theta r alpha rho xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℝ × ℝ} (hy : y ∈ etaBox alpha xi p) :
    let p4 := etaMomentsToBeta theta r alpha rho lam y
    0 < p4.1 ∧ p4.1 ^ 2 < p4.2.1 ∧ p4.2.1 < p4.1 ∧ p4.1 < 1 ∧
      0 < p4.2.2.1 ∧ 0 < p4.2.2.2 := by
  obtain ⟨hy1, hy2, hy12⟩ := etaBox_signs halpha hxi0 hp0 hp1 hy
  let eta : ℕ → ℝ := fun k ↦ if k = 1 then y.1 else y.2
  have hc1_eq : (etaMomentsToBeta theta r alpha rho lam y).1 =
      betaApproxMoment theta r alpha rho lam eta 1 := by
    simp [etaMomentsToBeta, betaApproxMoment_apply, eta]
  have hc2_eq : (etaMomentsToBeta theta r alpha rho lam y).2.1 =
      betaApproxMoment theta r alpha rho lam eta 2 := by
    have hs : ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) * eta k = 2 * y.1 + y.2 := by
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp [eta]
    simp [etaMomentsToBeta, betaApproxMoment_apply, hs]; ring_nf
  have hord := betaApproxMoments_order_of_eta (alpha := alpha) (eta := eta) hlam htheta hr hrho
    (by simpa [eta] using hy1) (by simpa [eta] using hy2) (by simpa [eta] using hy12)
  rw [← hc1_eq, ← hc2_eq] at hord
  rcases hord with ⟨hc1, hc12, hc21, hc1_lt⟩
  have hmm := betaApprox_moment_match hc1 hc12 hc21
  exact ⟨hc1, hc12, hc21, hc1_lt, hmm.1, hmm.2.1⟩

private lemma continuousAt_etaMomentsToBeta {lam theta r alpha rho xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℝ × ℝ} (hy : y ∈ etaBox alpha xi p) :
    ContinuousAt (etaMomentsToBeta theta r alpha rho lam) y := by
  obtain ⟨_, hc12, _, hc1_lt, _, _⟩ :=
    etaMomentsToBeta_pos hlam htheta hr hrho halpha hxi0 hp0 hp1 hy
  have hc1 : Continuous fun z : ℝ × ℝ ↦
      Real.exp (-(theta * r ^ alpha / rho) - lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) * z.1) :=
    by fun_prop
  have hc2 : Continuous fun z : ℝ × ℝ ↦
      Real.exp (-(2 * (theta * r ^ alpha / rho)) -
        lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) * (2 * z.1 + z.2)) := by
    fun_prop
  have hb : ContinuousAt (fun z : ℝ × ℝ ↦ betaApproxBetaRepaired
      (etaMomentsToBeta theta r alpha rho lam z).1
      (etaMomentsToBeta theta r alpha rho lam z).2.1) y := by
    simp only [betaApproxBetaRepaired_apply, etaMomentsToBeta]
    exact ContinuousAt.div ((continuous_const.sub hc1).continuousAt.mul
      (hc1.sub hc2).continuousAt) (hc2.sub (hc1.pow 2)).continuousAt (sub_pos.mpr hc12).ne'
  have ha : ContinuousAt (fun z : ℝ × ℝ ↦ betaApproxAlpha
      (etaMomentsToBeta theta r alpha rho lam z).1
      (betaApproxBetaRepaired (etaMomentsToBeta theta r alpha rho lam z).1
        (etaMomentsToBeta theta r alpha rho lam z).2.1)) y := by
    simp only [betaApproxAlpha_apply]
    exact ContinuousAt.div (hc1.continuousAt.mul hb)
      (continuous_const.sub hc1).continuousAt (sub_pos.mpr hc1_lt).ne'
  exact hc1.continuousAt.prodMk (hc2.continuousAt.prodMk (ha.prodMk hb))

private lemma etaMoments_of_seq_eq {theta r alpha rho lam xi p : ℝ} (n : ℕ) :
    let y : ℝ × ℝ :=
      (betaApproxEtaSeq theta r alpha rho lam xi p n 1,
        betaApproxEtaSeq theta r alpha rho lam xi p n 2)
    let p4 := etaMomentsToBeta theta r alpha rho lam y
    betaApproxMoment theta r alpha rho lam (betaApproxEtaSeq theta r alpha rho lam xi p n) 1 =
        p4.1 ∧
      betaApproxMoment theta r alpha rho lam (betaApproxEtaSeq theta r alpha rho lam xi p n) 2 =
        p4.2.1 ∧
      betaApproxPDFSeq theta r alpha rho lam xi p n = betaPDFReal p4.2.2.1 p4.2.2.2 := by
  intro y p4
  have hc1 : betaApproxMoment theta r alpha rho lam
      (betaApproxEtaSeq theta r alpha rho lam xi p n) 1 = p4.1 := by
    simp [p4, etaMomentsToBeta, betaApproxMoment_apply, y]
  have hc2 : betaApproxMoment theta r alpha rho lam
      (betaApproxEtaSeq theta r alpha rho lam xi p n) 2 = p4.2.1 := by
    have hs : ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) *
          betaApproxEtaSeq theta r alpha rho lam xi p n k = 2 * y.1 + y.2 := by
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp [y]
    simp [p4, etaMomentsToBeta, betaApproxMoment_apply, hs]; ring_nf
  refine ⟨hc1, hc2, ?_⟩
  ext u
  rw [betaApproxPDFSeq_def]
  dsimp only
  rw [hc1, hc2]
  rfl

private lemma etaIter_succ_eq_etaBoxStep {theta r alpha rho lam xi p : ℝ} (n : ℕ) :
    let y : ℝ × ℝ :=
      (betaApproxEtaSeq theta r alpha rho lam xi p n 1,
        betaApproxEtaSeq theta r alpha rho lam xi p n 2)
    (betaApproxEtaSeq theta r alpha rho lam xi p (n + 1) 1,
      betaApproxEtaSeq theta r alpha rho lam xi p (n + 1) 2) =
      etaBoxStep theta r alpha rho lam xi p y := by
  intro y
  obtain ⟨hc1, hc2, _⟩ := etaMoments_of_seq_eq (theta := theta) (r := r) (alpha := alpha)
    (rho := rho) (lam := lam) (xi := xi) (p := p) n
  have hm : betaApproxMeasureSeq theta r alpha rho lam xi p n =
      betaMeasure (etaMomentsToBeta theta r alpha rho lam y).2.2.1
        (etaMomentsToBeta theta r alpha rho lam y).2.2.2 := by
    cases n with
    | zero =>
      simp only [betaApproxMeasureSeq_zero, betaApproxInitMeasure_apply,
        ← betaApproxEtaSeq_zero theta r alpha rho lam xi p]
      dsimp only [etaMomentsToBeta, y] at hc1 hc2 ⊢
      rw [hc1, hc2]
    | succ m =>
      simp only [betaApproxMeasureSeq_succ, betaApproxStep_apply,
        ← betaApproxEtaSeq_succ theta r alpha rho lam xi p]
      dsimp only [etaMomentsToBeta, y] at hc1 hc2 ⊢
      rw [hc1, hc2]
  simp only [betaApproxEtaSeq_succ, hm, etaBoxStep]

private lemma integral_one_sub_pow_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    ∫ x, (1 - x) ^ j ∂betaMeasure a b =
      ∏ i ∈ Finset.range j, (1 - (a / (a + b)) / (1 + (i : ℝ) * (1 / (a + b)))) := by
  have hae : (fun x : ℝ ↦ (1 - x) ^ j) =ᵐ[betaMeasure a b]
      fun x : ℝ ↦ x ^ (0 : ℝ) * (1 - x) ^ (j : ℝ) := by
    refine (ae_mem_Ioo_betaMeasure a b).mono fun x _ ↦ ?_
    dsimp only
    rw [Real.rpow_zero, one_mul, Real.rpow_natCast]
  rw [integral_congr_ae hae,
    integral_rpow_mul_one_sub_rpow_betaMeasure ha hb (by linarith) (by positivity), add_zero]
  clear hae
  induction j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.prod_empty]
    have hbpos : ProbabilityTheory.beta a b ≠ 0 := by
      rw [ProbabilityTheory.beta]
      exact (div_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
        (Real.Gamma_pos_of_pos (add_pos ha hb))).ne'
    exact div_self hbpos
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hbj : b + (j : ℝ) ≠ 0 := by positivity
    have habj : a + (b + (j : ℝ)) ≠ 0 := by positivity
    have hstep : ProbabilityTheory.beta a (b + ((j + 1 : ℕ) : ℝ)) =
        (b + (j : ℝ)) / (a + (b + (j : ℝ))) * ProbabilityTheory.beta a (b + (j : ℝ)) := by
      rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring, ← add_assoc]
      exact ProbabilityTheory.beta_add_one_right hbj habj
    have hfac : (b + (j : ℝ)) / (a + (b + (j : ℝ))) =
        1 - (a / (a + b)) / (1 + (j : ℝ) * (1 / (a + b))) := by
      have hab : a + b ≠ 0 := by positivity
      have hden : 1 + (j : ℝ) * (1 / (a + b)) ≠ 0 := by positivity
      field_simp [hab, habj, hden]; ring
    rw [hstep, hfac]; ring

private lemma abs_prod_range_sub_prod_range_le {n : ℕ} {u v : ℕ → ℝ}
    (hu : ∀ i ∈ Finset.range n, 0 ≤ u i ∧ u i ≤ 1)
    (hv : ∀ i ∈ Finset.range n, 0 ≤ v i ∧ v i ≤ 1) :
    |∏ i ∈ Finset.range n, u i - ∏ i ∈ Finset.range n, v i| ≤
      ∑ i ∈ Finset.range n, |u i - v i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hun : 0 ≤ u n ∧ u n ≤ 1 := hu n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hvn : 0 ≤ v n ∧ v n ≤ 1 := hv n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hprod_v : |∏ i ∈ Finset.range n, v i| ≤ 1 := by
      have hp0 : 0 ≤ ∏ i ∈ Finset.range n, v i :=
        Finset.prod_nonneg fun i hi ↦ (hv i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
          (Finset.mem_range.mp hi)))).1
      have hp1 : ∏ i ∈ Finset.range n, v i ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi ↦ (hv i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
          (Finset.mem_range.mp hi)))).1) fun i hi ↦ (hv i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
          (Finset.mem_range.mp hi)))).2
      rw [abs_of_nonneg hp0]; exact hp1
    have ih' := ih (fun i hi ↦ hu i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
        (Finset.mem_range.mp hi))))
      (fun i hi ↦ hv i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    calc |(∏ i ∈ Finset.range n, u i) * u n - (∏ i ∈ Finset.range n, v i) * v n|
        = |((∏ i ∈ Finset.range n, u i) - ∏ i ∈ Finset.range n, v i) * u n +
            (∏ i ∈ Finset.range n, v i) * (u n - v n)| := by ring_nf
      _ ≤ |((∏ i ∈ Finset.range n, u i) - ∏ i ∈ Finset.range n, v i) * u n| +
            |(∏ i ∈ Finset.range n, v i) * (u n - v n)| := abs_add_le _ _
      _ = |∏ i ∈ Finset.range n, u i - ∏ i ∈ Finset.range n, v i| * |u n| +
            |∏ i ∈ Finset.range n, v i| * |u n - v n| := by rw [abs_mul, abs_mul]
      _ ≤ |∏ i ∈ Finset.range n, u i - ∏ i ∈ Finset.range n, v i| * 1 + 1 * |u n - v n| := by
          gcongr; rw [abs_of_nonneg hun.1]; exact hun.2
      _ ≤ (∑ i ∈ Finset.range n, |u i - v i|) + |u n - v n| := by linarith

private lemma abs_exp_sub_exp_le_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a := by
    intro a b hab hb
    have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    have h2 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
    have h3 : Real.exp b * (1 - (b - a)) ≤ Real.exp a := by
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
      rw [← Real.exp_add] at this
      simpa [sub_eq_add_neg, add_assoc] using this
    have h4 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    nlinarith
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith [hle u v huv hv]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hle v u hvu hu

private lemma etaMomentsToBeta_ratio_tau {theta r alpha rho lam xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hp0 : 0 < p) (hp1 : p < 1)
    {y : ℝ × ℝ} (hy : y ∈ etaBox alpha xi p) :
    let p4 := etaMomentsToBeta theta r alpha rho lam y
    let D := theta * r ^ alpha / rho
    let C := lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)
    let w := Real.exp (-D - C * (y.1 + y.2))
    p4.2.2.1 / (p4.2.2.1 + p4.2.2.2) = p4.1 ∧
      1 / (p4.2.2.1 + p4.2.2.2) = (w - p4.1) / (1 - w) := by
  intro p4 D C w
  obtain ⟨hy1, hy2, hy12⟩ := etaBox_signs halpha hxi0 hp0 hp1 hy
  obtain ⟨hc1_pos, hc12, hc21, hc1_lt, _, hb_pos⟩ :=
    etaMomentsToBeta_pos hlam htheta hr hrho halpha hxi0 hp0 hp1 hy
  have hD : 0 < D := by positivity
  have hC : 0 < C := by positivity
  have hw_lt : w < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1c : 1 - p4.1 ≠ 0 := (sub_pos.mpr hc1_lt).ne'
  have ha_eq : p4.2.2.1 = p4.1 * p4.2.2.2 / (1 - p4.1) := by
    dsimp [p4, etaMomentsToBeta]; exact betaApproxAlpha_apply _ _
  have hsum : p4.2.2.1 + p4.2.2.2 = p4.2.2.2 / (1 - p4.1) := by
    rw [ha_eq]; field_simp [h1c]; ring
  refine ⟨?_, ?_⟩
  · rw [hsum, ha_eq]; have hb0 : p4.2.2.2 ≠ 0 := hb_pos.ne'; field_simp [h1c, hb0]
  · have hvar : p4.2.1 - p4.1 ^ 2 ≠ 0 := (sub_pos.mpr hc12).ne'
    have hdiff : p4.1 - p4.2.1 ≠ 0 := (sub_pos.mpr hc21).ne'
    have hb_eq : p4.2.2.2 = (1 - p4.1) * (p4.1 - p4.2.1) / (p4.2.1 - p4.1 ^ 2) := by
      dsimp [p4, etaMomentsToBeta]; exact betaApproxBetaRepaired_apply _ _
    have hc2_w : p4.2.1 = p4.1 * w := by
      dsimp [p4, etaMomentsToBeta, w, D, C]; rw [← Real.exp_add]; congr 1; ring
    have hab_eq : 1 / (p4.2.2.1 + p4.2.2.2) = (p4.2.1 - p4.1 ^ 2) / (p4.1 - p4.2.1) := by
      rw [hsum, hb_eq]; field_simp [h1c, hvar, hdiff]
    have halg : (p4.1 * w - p4.1 ^ 2) / (p4.1 - p4.1 * w) = (w - p4.1) / (1 - w) := by
      have hne1 : p4.1 ≠ 0 := hc1_pos.ne'
      calc (p4.1 * w - p4.1 ^ 2) / (p4.1 - p4.1 * w)
          = (p4.1 * (w - p4.1)) / (p4.1 * (1 - w)) := by ring
        _ = (w - p4.1) / (1 - w) := mul_div_mul_left _ _ hne1
    rw [hab_eq, hc2_w]
    exact halg

private lemma etaMomentsToBeta_tau_lip {C D c1 c1' w w' : ℝ} {y y' : ℝ × ℝ}
    (hC : 0 < C) (hD : 0 < D) (hw0' : 0 ≤ w') (hw_le : w ≤ Real.exp (-D))
    (hw_le' : w' ≤ Real.exp (-D)) (hc1_pos' : 0 < c1') (hc1_lt' : c1' < 1)
    (hc1_lip : |c1 - c1'| ≤ C * dist y y') (hw_lip : |w - w'| ≤ 2 * C * dist y y') :
    let δ0 := 1 - Real.exp (-D)
    |(w - c1) / (1 - w) - (w' - c1') / (1 - w')| ≤ (3 / δ0 + 2 / δ0 ^ 2) * C * dist y y' := by
  intro δ0
  have hδ0 : 0 < δ0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hD))
  have h1mw : δ0 ≤ 1 - w := by dsimp [δ0]; linarith only [hw_le]
  have h1mw' : δ0 ≤ 1 - w' := by dsimp [δ0]; linarith only [hw_le']
  have h1w : 1 - w ≠ 0 := (lt_of_lt_of_le hδ0 h1mw).ne'
  have h1w' : 1 - w' ≠ 0 := (lt_of_lt_of_le hδ0 h1mw').ne'
  have hid : (w - c1) / (1 - w) - (w' - c1') / (1 - w') =
      ((w - w') - (c1 - c1')) / (1 - w) +
        (w' - c1') * (w - w') / ((1 - w) * (1 - w')) := by
    field_simp [h1w, h1w']; ring
  rw [hid]
  have hw1' : w' ≤ 1 := hw_le'.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD.le))
  have hwc : |w' - c1'| ≤ 1 := abs_le.mpr ⟨by linarith only [hw0', hc1_lt'],
    by linarith only [hw1', hc1_pos']⟩
  have hden1 : δ0 ≤ |1 - w| := by rw [abs_of_pos (lt_of_lt_of_le hδ0 h1mw)]; exact h1mw
  have hden2 : δ0 ^ 2 ≤ |(1 - w) * (1 - w')| := by
    rw [abs_of_pos (mul_pos (lt_of_lt_of_le hδ0 h1mw) (lt_of_lt_of_le hδ0 h1mw'))]
    exact (sq δ0 ▸ mul_le_mul h1mw h1mw' hδ0.le (lt_of_lt_of_le hδ0 h1mw).le)
  have hnum_le1 : |(w - w') - (c1 - c1')| ≤ 3 * C * dist y y' := by
    have htri := abs_sub (w - w') (c1 - c1')
    linarith only [htri, hw_lip, hc1_lip]
  have hnum_le2 : |w' - c1'| * |w - w'| ≤ 2 * C * dist y y' :=
    (mul_le_mul_of_nonneg_right hwc (abs_nonneg _)).trans (by linarith only [hw_lip])
  have h3C : 0 ≤ 3 * C * dist y y' := mul_nonneg (mul_nonneg (by norm_num) hC.le) dist_nonneg
  have h2C : 0 ≤ 2 * C * dist y y' := mul_nonneg (mul_nonneg (by norm_num) hC.le) dist_nonneg
  have hdiv1 : |(w - w') - (c1 - c1')| / |1 - w| ≤ (3 * C * dist y y') / δ0 :=
    div_le_div₀ h3C hnum_le1 hδ0 hden1
  have hdiv2 : (|w' - c1'| * |w - w'|) / |(1 - w) * (1 - w')| ≤
      (2 * C * dist y y') / δ0 ^ 2 :=
    div_le_div₀ h2C hnum_le2 (sq_pos_of_pos hδ0) hden2
  calc |((w - w') - (c1 - c1')) / (1 - w) +
          (w' - c1') * (w - w') / ((1 - w) * (1 - w'))|
      ≤ |((w - w') - (c1 - c1')) / (1 - w)| +
          |(w' - c1') * (w - w') / ((1 - w) * (1 - w'))| := abs_add_le _ _
    _ = |(w - w') - (c1 - c1')| / |1 - w| +
          (|w' - c1'| * |w - w'|) / |(1 - w) * (1 - w')| := by rw [abs_div, abs_div, abs_mul]
    _ ≤ (3 * C * dist y y') / δ0 + (2 * C * dist y y') / δ0 ^ 2 := add_le_add hdiv1 hdiv2
    _ = (3 / δ0 + 2 / δ0 ^ 2) * C * dist y y' := by ring

private lemma etaMomentsToBeta_param_lip {theta r alpha rho lam xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hp0 : 0 < p) (hp1 : p < 1)
    {y y' : ℝ × ℝ} (hy : y ∈ etaBox alpha xi p) (hy' : y' ∈ etaBox alpha xi p) :
    let p4 := etaMomentsToBeta theta r alpha rho lam y
    let p4' := etaMomentsToBeta theta r alpha rho lam y'
    let D := theta * r ^ alpha / rho
    let C := lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)
    let δ0 := 1 - Real.exp (-D)
    |p4.1 - p4'.1| + |1 / (p4.2.2.1 + p4.2.2.2) - 1 / (p4'.2.2.1 + p4'.2.2.2)| ≤
      (1 + (3 / δ0 + 2 / δ0 ^ 2)) * C * dist y y' := by
  intro p4 p4' D C δ0
  have hD : 0 < D := div_pos (mul_pos htheta (Real.rpow_pos_of_pos hr alpha)) hrho
  have hC : 0 < C := mul_pos (mul_pos (mul_pos hlam Real.pi_pos) (sq_pos_of_pos hr))
    (Real.rpow_pos_of_pos htheta (2 / alpha))
  obtain ⟨hy1, _, hy12⟩ := etaBox_signs halpha hxi0 hp0 hp1 hy
  obtain ⟨hy1', _, hy12'⟩ := etaBox_signs halpha hxi0 hp0 hp1 hy'
  obtain ⟨hc1_pos', _, _, hc1_lt', _, _⟩ :=
    etaMomentsToBeta_pos hlam htheta hr hrho halpha hxi0 hp0 hp1 hy'
  obtain ⟨_, htau_eq⟩ := etaMomentsToBeta_ratio_tau hlam htheta hr hrho halpha hxi0 hp0 hp1 hy
  obtain ⟨_, htau_eq'⟩ := etaMomentsToBeta_ratio_tau hlam htheta hr hrho halpha hxi0 hp0 hp1 hy'
  let w := Real.exp (-D - C * (y.1 + y.2))
  let w' := Real.exp (-D - C * (y'.1 + y'.2))
  have hw_le : w ≤ Real.exp (-D) := Real.exp_le_exp.mpr
    (by linarith only [mul_pos hC hy12])
  have hw_le' : w' ≤ Real.exp (-D) := Real.exp_le_exp.mpr
    (by linarith only [mul_pos hC hy12'])
  have hy1_dist : |y.1 - y'.1| ≤ dist y y' := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hy2_dist : |y.2 - y'.2| ≤ dist y y' := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hc1_lip : |p4.1 - p4'.1| ≤ C * dist y y' := by
    have h1 := abs_exp_sub_exp_le_of_nonpos (u := -D - C * y.1) (v := -D - C * y'.1)
      (by linarith only [hD, mul_pos hC hy1]) (by linarith only [hD, mul_pos hC hy1'])
    have heq : -D - C * y.1 - (-D - C * y'.1) = -C * (y.1 - y'.1) := by ring
    dsimp [p4, p4', etaMomentsToBeta, D, C]
    rw [heq, abs_mul, abs_neg, abs_of_pos hC] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hy1_dist hC.le)
  have hw_lip : |w - w'| ≤ 2 * C * dist y y' := by
    have h1 := abs_exp_sub_exp_le_of_nonpos (u := -D - C * (y.1 + y.2))
      (v := -D - C * (y'.1 + y'.2))
      (by linarith only [hD, mul_pos hC hy12]) (by linarith only [hD, mul_pos hC hy12'])
    have heq : -D - C * (y.1 + y.2) - (-D - C * (y'.1 + y'.2)) =
        -C * ((y.1 - y'.1) + (y.2 - y'.2)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hC] at h1
    have htri : |(y.1 - y'.1) + (y.2 - y'.2)| ≤ |y.1 - y'.1| + |y.2 - y'.2| := abs_add_le _ _
    have hbd : C * |(y.1 - y'.1) + (y.2 - y'.2)| ≤ C * (2 * dist y y') :=
      mul_le_mul_of_nonneg_left (htri.trans (by linarith only [hy1_dist, hy2_dist])) hC.le
    linarith only [h1, hbd]
  have htau_lip : |1 / (p4.2.2.1 + p4.2.2.2) - 1 / (p4'.2.2.1 + p4'.2.2.2)| ≤
      (3 / δ0 + 2 / δ0 ^ 2) * C * dist y y' := by
    rw [htau_eq, htau_eq']
    exact etaMomentsToBeta_tau_lip hC hD (Real.exp_pos _).le hw_le hw_le' hc1_pos' hc1_lt'
      hc1_lip hw_lip
  have hsum_lip := add_le_add hc1_lip htau_lip
  have hring : C * dist y y' + (3 / δ0 + 2 / δ0 ^ 2) * C * dist y y' =
      (1 + (3 / δ0 + 2 / δ0 ^ 2)) * C * dist y y' := by ring
  exact hsum_lip.trans_eq hring

private lemma betaIntegral_one_sub_pow_sub_le {a b a' b' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (j : ℕ) :
    let c1 := a / (a + b)
    let c1' := a' / (a' + b')
    let tau := 1 / (a + b)
    let tau' := 1 / (a' + b')
    |∫ x, (1 - x) ^ j ∂betaMeasure a b - ∫ x, (1 - x) ^ j ∂betaMeasure a' b'| ≤
      (j : ℝ) * |c1 - c1'| + (j : ℝ) ^ 2 * |tau - tau'| := by
  intro c1 c1' tau tau'
  have hc1_pos : 0 < c1 := by dsimp [c1]; positivity
  have hc1_pos' : 0 < c1' := by dsimp [c1']; positivity
  have hc1_lt : c1 < 1 := (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right a hb)
  have hc1_lt' : c1' < 1 := (div_lt_one (add_pos ha' hb')).mpr (lt_add_of_pos_right a' hb')
  have htau_pos : 0 < tau := by dsimp [tau]; positivity
  have htau_pos' : 0 < tau' := by dsimp [tau']; positivity
  rw [integral_one_sub_pow_betaMeasure ha hb j, integral_one_sub_pow_betaMeasure ha' hb' j]
  change |∏ i ∈ Finset.range j, (1 - c1 / (1 + (i : ℝ) * tau)) -
      ∏ i ∈ Finset.range j, (1 - c1' / (1 + (i : ℝ) * tau'))| ≤ _
  have hu : ∀ i ∈ Finset.range j,
      0 ≤ 1 - c1 / (1 + (i : ℝ) * tau) ∧ 1 - c1 / (1 + (i : ℝ) * tau) ≤ 1 := fun i _ ↦ by
    have hden : 1 ≤ 1 + (i : ℝ) * tau := le_add_of_nonneg_right (by positivity)
    have hle : c1 / (1 + (i : ℝ) * tau) ≤ c1 := div_le_self hc1_pos.le hden
    have hnn : 0 ≤ c1 / (1 + (i : ℝ) * tau) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hv : ∀ i ∈ Finset.range j,
      0 ≤ 1 - c1' / (1 + (i : ℝ) * tau') ∧ 1 - c1' / (1 + (i : ℝ) * tau') ≤ 1 := fun i _ ↦ by
    have hden : 1 ≤ 1 + (i : ℝ) * tau' := le_add_of_nonneg_right (by positivity)
    have hle : c1' / (1 + (i : ℝ) * tau') ≤ c1' := div_le_self hc1_pos'.le hden
    have hnn : 0 ≤ c1' / (1 + (i : ℝ) * tau') := by positivity
    exact ⟨by linarith, by linarith⟩
  refine (abs_prod_range_sub_prod_range_le hu hv).trans ?_
  have hterm : ∀ i ∈ Finset.range j,
      |(1 - c1 / (1 + (i : ℝ) * tau)) - (1 - c1' / (1 + (i : ℝ) * tau'))| ≤
        |c1 - c1'| + (j : ℝ) * |tau - tau'| := fun i hi ↦ by
    have hij : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
    have hden1 : 1 ≤ 1 + (i : ℝ) * tau := le_add_of_nonneg_right (by positivity)
    have hden2 : 1 ≤ 1 + (i : ℝ) * tau' := le_add_of_nonneg_right (by positivity)
    have hid : (1 - c1 / (1 + (i : ℝ) * tau)) - (1 - c1' / (1 + (i : ℝ) * tau')) =
        (c1' - c1) / (1 + (i : ℝ) * tau') +
          c1 * (i : ℝ) * (tau - tau') / ((1 + (i : ℝ) * tau) * (1 + (i : ℝ) * tau')) := by
      field_simp [(zero_lt_one.trans_le hden1).ne', (zero_lt_one.trans_le hden2).ne']; ring
    rw [hid]
    have hd1' : 1 ≤ |1 + (i : ℝ) * tau'| := by
      rw [abs_of_pos (zero_lt_one.trans_le hden2)]; exact hden2
    have hd2' : 1 ≤ |(1 + (i : ℝ) * tau) * (1 + (i : ℝ) * tau')| := by
      rw [abs_of_pos (mul_pos (zero_lt_one.trans_le hden1) (zero_lt_one.trans_le hden2))]; nlinarith
    calc |(c1' - c1) / (1 + (i : ℝ) * tau') +
            c1 * (i : ℝ) * (tau - tau') / ((1 + (i : ℝ) * tau) * (1 + (i : ℝ) * tau'))|
        ≤ |(c1' - c1) / (1 + (i : ℝ) * tau')| +
            |c1 * (i : ℝ) * (tau - tau') / ((1 + (i : ℝ) * tau) * (1 + (i : ℝ) * tau'))| :=
          abs_add_le _ _
      _ = |c1' - c1| / |1 + (i : ℝ) * tau'| +
            (|c1| * (i : ℝ) * |tau - tau'|) / |(1 + (i : ℝ) * tau) * (1 + (i : ℝ) * tau')| := by
          rw [abs_div, abs_div, abs_mul, abs_mul, Nat.abs_cast]
      _ ≤ |c1' - c1| / 1 + (1 * (j : ℝ) * |tau - tau'|) / 1 := by
          gcongr; rw [abs_of_pos hc1_pos]; exact hc1_lt.le
      _ = |c1 - c1'| + (j : ℝ) * |tau - tau'| := by rw [abs_sub_comm c1' c1]; simp
  calc ∑ i ∈ Finset.range j, |(1 - c1 / (1 + (i : ℝ) * tau)) - (1 - c1' / (1 + (i : ℝ) * tau'))|
      ≤ ∑ _ ∈ Finset.range j, (|c1 - c1'| + (j : ℝ) * |tau - tau'|) := Finset.sum_le_sum hterm
    _ = (j : ℝ) * |c1 - c1'| + (j : ℝ) ^ 2 * |tau - tau'| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma etaBox_series_setup {xi p : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) :
    let A0 := xi + (1 - xi) * p
    let rho0 := (1 - xi) * p / A0
    0 < A0 ∧ 0 ≤ rho0 ∧ rho0 < 1 ∧
      Summable (fun j : ℕ ↦ rho0 ^ j) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) * rho0 ^ j) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * rho0 ^ j) ∧
      Summable (fun j : ℕ ↦ (j : ℝ) ^ 3 * rho0 ^ j) := by
  intro A0 rho0
  have hA0 : 0 < A0 := by
    have : 0 ≤ (1 - xi) * p := mul_nonneg (sub_nonneg.mpr hxi1) hp0.le
    linarith
  have hrho0_nn : 0 ≤ rho0 := div_nonneg (mul_nonneg (sub_nonneg.mpr hxi1) hp0.le) hA0.le
  have hrho0_lt : rho0 < 1 := (div_lt_one hA0).mpr (by linarith)
  have hnorm_rho0 : ‖rho0‖ < 1 := by rw [Real.norm_of_nonneg hrho0_nn]; exact hrho0_lt
  have hrho_sum : Summable fun j : ℕ ↦ rho0 ^ j :=
    summable_geometric_of_abs_lt_one (by rw [abs_of_nonneg hrho0_nn]; exact hrho0_lt)
  have hs1 : Summable fun j : ℕ ↦ (j : ℝ) * rho0 ^ j := by
    simpa [Real.norm_of_nonneg hrho0_nn] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm_rho0).of_norm
  have hs2 : Summable fun j : ℕ ↦ (j : ℝ) ^ 2 * rho0 ^ j := by
    simpa [Real.norm_of_nonneg hrho0_nn] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hnorm_rho0).of_norm
  have hs3 : Summable fun j : ℕ ↦ (j : ℝ) ^ 3 * rho0 ^ j := by
    simpa [Real.norm_of_nonneg hrho0_nn] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 hnorm_rho0).of_norm
  exact ⟨hA0, hrho0_nn, hrho0_lt, hrho_sum, hs1, hs2, hs3⟩

private lemma betaIntegral_q_series {xi p aa bb : ℝ}
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (_hp1 : p < 1)
    (haa : 0 < aa) (hbb : 0 < bb) :
    let A0 := xi + (1 - xi) * p
    let rho0 := (1 - xi) * p / A0
    let q : ℝ → ℝ := fun t ↦ p * xi / (xi + (1 - xi) * p * t)
    (∫ t, q t ∂betaMeasure aa bb =
      (p * xi / A0) * ∑' j : ℕ, rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb) ∧
    (∫ t, q t ^ 2 ∂betaMeasure aa bb =
      (p * xi / A0) ^ 2 * ∑' j : ℕ, ((j : ℝ) + 1) * rho0 ^ j *
        ∫ t, (1 - t) ^ j ∂betaMeasure aa bb) := by
  intro A0 rho0 q
  obtain ⟨hA0, hrho0_nn, hrho0_lt, hrho_sum, hs1, _, _⟩ := etaBox_series_setup hxi0 hxi1 hp0
  have hq_series : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun j : ℕ ↦ (p * xi / A0) * (rho0 * (1 - t)) ^ j) (q t) ∧
      HasSum (fun j : ℕ ↦ (p * xi / A0) ^ 2 * (((j : ℝ) + 1) * (rho0 * (1 - t)) ^ j))
        (q t ^ 2) := fun t ht ↦ by
    have hnorm : ‖rho0 * (1 - t)‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2))]
      exact (mul_le_of_le_one_right hrho0_nn (by linarith [ht.1])).trans_lt hrho0_lt
    have hden_eq : xi + (1 - xi) * p * t = A0 * (1 - rho0 * (1 - t)) := by
      dsimp [A0, rho0]; field_simp [hA0.ne']; ring
    have h1r : 1 - rho0 * (1 - t) ≠ 0 := by
      have := hnorm; rw [Real.norm_eq_abs] at this; linarith [(abs_lt.mp this).2]
    have hq_eq : q t = (p * xi / A0) * (1 - rho0 * (1 - t))⁻¹ := by
      dsimp [q]; rw [hden_eq]; field_simp [hA0.ne', h1r]
    refine ⟨hq_eq ▸ (hasSum_geometric_of_norm_lt_one hnorm).mul_left _, ?_⟩
    rw [hq_eq, mul_pow]
    have hhas := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm
    have hfun : (fun j : ℕ ↦ ((j + 1).choose 1 : ℝ) * (rho0 * (1 - t)) ^ j) =
        fun j : ℕ ↦ ((j : ℝ) + 1) * (rho0 * (1 - t)) ^ j := by
      ext j; simp [Nat.choose_one_right]
    rw [hfun] at hhas
    simpa [inv_pow, one_div] using hhas.mul_left ((p * xi / A0) ^ 2)
  have hpxiA0 : 0 ≤ p * xi / A0 := div_nonneg (mul_nonneg hp0.le hxi0.le) hA0.le
  have hpxiA0_sq : 0 ≤ (p * xi / A0) ^ 2 := sq_nonneg _
  let _ := isProbabilityMeasureBeta haa hbb
  let F1 : ℕ → ℝ → ℝ := fun j t ↦ (p * xi / A0) * (rho0 * (1 - t)) ^ j
  let F2 : ℕ → ℝ → ℝ := fun j t ↦ (p * xi / A0) ^ 2 * (((j : ℝ) + 1) * (rho0 * (1 - t)) ^ j)
  have hF1_int : ∀ j : ℕ, Integrable (F1 j) (betaMeasure aa bb) := fun j ↦ by
    refine Integrable.of_bound ((measurable_const.mul ((measurable_const.mul
      (measurable_const.sub measurable_id)).pow_const j)).aestronglyMeasurable)
      ((p * xi / A0) * rho0 ^ j) ((ae_mem_Icc_betaMeasure aa bb).mono fun t ht ↦ ?_)
    dsimp only [F1]
    have hpow : (rho0 * (1 - t)) ^ j ≤ rho0 ^ j :=
      pow_le_pow_left₀ (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2))
        (mul_le_of_le_one_right hrho0_nn (by linarith [ht.1])) j
    have hnn : 0 ≤ (p * xi / A0) * (rho0 * (1 - t)) ^ j :=
      mul_nonneg hpxiA0 (pow_nonneg (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2)) j)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hpow hpxiA0
  have hF2_int : ∀ j : ℕ, Integrable (F2 j) (betaMeasure aa bb) := fun j ↦ by
    refine Integrable.of_bound ((measurable_const.mul (measurable_const.mul
      ((measurable_const.mul (measurable_const.sub measurable_id)).pow_const
        j))).aestronglyMeasurable) ((p * xi / A0) ^ 2 * (((j : ℝ) + 1) * rho0 ^ j))
      ((ae_mem_Icc_betaMeasure aa bb).mono fun t ht ↦ ?_)
    dsimp only [F2]
    have hpow : (rho0 * (1 - t)) ^ j ≤ rho0 ^ j :=
      pow_le_pow_left₀ (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2))
        (mul_le_of_le_one_right hrho0_nn (by linarith [ht.1])) j
    have hj1 : 0 ≤ (j : ℝ) + 1 := by positivity
    have hnn : 0 ≤ (p * xi / A0) ^ 2 * (((j : ℝ) + 1) * (rho0 * (1 - t)) ^ j) :=
      mul_nonneg hpxiA0_sq
        (mul_nonneg hj1 (pow_nonneg (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2)) j))
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hj1) hpxiA0_sq
  have hF1_sum : Summable fun j : ℕ ↦ ∫ t, ‖F1 j t‖ ∂betaMeasure aa bb := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (hrho_sum.mul_left (p * xi / A0))
    calc ∫ t, ‖F1 j t‖ ∂betaMeasure aa bb
        ≤ ∫ _, (p * xi / A0) * rho0 ^ j ∂betaMeasure aa bb := by
          refine integral_mono_ae (hF1_int j).norm (integrable_const _)
            ((ae_mem_Icc_betaMeasure aa bb).mono fun t ht ↦ ?_)
          dsimp only [F1]
          have hpow : (rho0 * (1 - t)) ^ j ≤ rho0 ^ j :=
            pow_le_pow_left₀ (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2))
              (mul_le_of_le_one_right hrho0_nn (by linarith [ht.1])) j
          have hnn : 0 ≤ (p * xi / A0) * (rho0 * (1 - t)) ^ j :=
            mul_nonneg hpxiA0 (pow_nonneg (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2)) j)
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left hpow hpxiA0
      _ = (p * xi / A0) * rho0 ^ j := by simp [integral_const]
  have hs_jp1 : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * rho0 ^ j := by
    have h : (fun j : ℕ ↦ ((j : ℝ) + 1) * rho0 ^ j) =
        fun j : ℕ ↦ (j : ℝ) * rho0 ^ j + rho0 ^ j := by ext j; ring
    rw [h]; exact hs1.add hrho_sum
  have hF2_sum : Summable fun j : ℕ ↦ ∫ t, ‖F2 j t‖ ∂betaMeasure aa bb := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (hs_jp1.mul_left ((p * xi / A0) ^ 2))
    calc ∫ t, ‖F2 j t‖ ∂betaMeasure aa bb
        ≤ ∫ _, (p * xi / A0) ^ 2 * (((j : ℝ) + 1) * rho0 ^ j) ∂betaMeasure aa bb := by
          refine integral_mono_ae (hF2_int j).norm (integrable_const _)
            ((ae_mem_Icc_betaMeasure aa bb).mono fun t ht ↦ ?_)
          dsimp only [F2]
          have hpow : (rho0 * (1 - t)) ^ j ≤ rho0 ^ j :=
            pow_le_pow_left₀ (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2))
              (mul_le_of_le_one_right hrho0_nn (by linarith [ht.1])) j
          have hj1 : 0 ≤ (j : ℝ) + 1 := by positivity
          have hnn : 0 ≤ (p * xi / A0) ^ 2 * (((j : ℝ) + 1) * (rho0 * (1 - t)) ^ j) :=
            mul_nonneg hpxiA0_sq
              (mul_nonneg hj1 (pow_nonneg (mul_nonneg hrho0_nn (sub_nonneg.mpr ht.2)) j))
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hj1) hpxiA0_sq
      _ = (p * xi / A0) ^ 2 * (((j : ℝ) + 1) * rho0 ^ j) := by simp [integral_const]
  refine ⟨?_, ?_⟩
  · have hts := integral_tsum_of_summable_integral_norm hF1_int hF1_sum
    rw [integral_congr_ae ((ae_mem_Icc_betaMeasure aa bb).mono fun t ht ↦
      (hq_series t ht).1.tsum_eq)] at hts
    rw [← hts]
    have hterm : (fun j : ℕ ↦ ∫ t, F1 j t ∂betaMeasure aa bb) =
        fun j : ℕ ↦ (p * xi / A0) * (rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb) := by
      ext j
      have : (fun t ↦ F1 j t) = fun t ↦ ((p * xi / A0) * rho0 ^ j) * (1 - t) ^ j := by
        ext t; dsimp [F1]; rw [mul_pow]; ring
      rw [this, integral_const_mul, mul_assoc]
    rw [hterm, tsum_mul_left]
  · have hts := integral_tsum_of_summable_integral_norm hF2_int hF2_sum
    rw [integral_congr_ae ((ae_mem_Icc_betaMeasure aa bb).mono fun t ht ↦
      (hq_series t ht).2.tsum_eq)] at hts
    rw [← hts]
    have hterm : (fun j : ℕ ↦ ∫ t, F2 j t ∂betaMeasure aa bb) =
        fun j : ℕ ↦ (p * xi / A0) ^ 2 *
          (((j : ℝ) + 1) * rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb) := by
      ext j
      have : (fun t ↦ F2 j t) =
          fun t ↦ ((p * xi / A0) ^ 2 * (((j : ℝ) + 1) * rho0 ^ j)) * (1 - t) ^ j := by
        ext t; dsimp [F2]; rw [mul_pow]; ring
      rw [this, integral_const_mul, mul_assoc]
    rw [hterm, tsum_mul_left]

private lemma betaMeasure_integral_one_sub_pow_bounds {aa bb : ℝ} (haa : 0 < aa) (hbb : 0 < bb)
    (j : ℕ) :
    0 ≤ ∫ t, (1 - t) ^ j ∂betaMeasure aa bb ∧ ∫ t, (1 - t) ^ j ∂betaMeasure aa bb ≤ 1 := by
  rw [integral_one_sub_pow_betaMeasure haa hbb j]
  have hfac : ∀ i ∈ Finset.range j,
      0 ≤ 1 - (aa / (aa + bb)) / (1 + (i : ℝ) * (1 / (aa + bb))) ∧
        1 - (aa / (aa + bb)) / (1 + (i : ℝ) * (1 / (aa + bb))) ≤ 1 := fun i _ ↦ by
    have hden : 1 ≤ 1 + (i : ℝ) * (1 / (aa + bb)) := le_add_of_nonneg_right (by positivity)
    have hle : (aa / (aa + bb)) / (1 + (i : ℝ) * (1 / (aa + bb))) ≤ aa / (aa + bb) :=
      div_le_self (by positivity) hden
    have hratio : aa / (aa + bb) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hnn : 0 ≤ (aa / (aa + bb)) / (1 + (i : ℝ) * (1 / (aa + bb))) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hp1 : ∏ i ∈ Finset.range j,
      (1 - (aa / (aa + bb)) / (1 + (i : ℝ) * (1 / (aa + bb)))) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ (hfac i hi).1) (fun i hi ↦ (hfac i hi).2)
  exact ⟨Finset.prod_nonneg fun i hi ↦ (hfac i hi).1, hp1⟩

private lemma etaBoxStep_comp1_lip {alpha xi p a b a' b' : ℝ}
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
    let A0 := xi + (1 - xi) * p
    let rho0 := (1 - xi) * p / A0
    let S1 := ∑' j : ℕ, (j : ℝ) * rho0 ^ j
    let S2 := ∑' j : ℕ, (j : ℝ) ^ 2 * rho0 ^ j
    let c1 := a / (a + b)
    let c1' := a' / (a' + b')
    let tau := 1 / (a + b)
    let tau' := 1 / (a' + b')
    |etaIterTerm alpha xi p (betaMeasure a b) 1 -
        etaIterTerm alpha xi p (betaMeasure a' b') 1| ≤
      I1 * (p * xi / A0) * (S1 + S2) * (|c1 - c1'| + |tau - tau'|) := by
  intro I1 A0 rho0 S1 S2 c1 c1' tau tau'
  obtain ⟨hI1, _, _⟩ := etaBox_radial_pos halpha
  obtain ⟨hA0, hrho0_nn, _, hrho_sum, hs1, hs2, _⟩ := etaBox_series_setup hxi0 hxi1 hp0
  have hdiff_sum : ∀ {aa bb : ℝ}, 0 < aa → 0 < bb →
      Summable fun j : ℕ ↦ rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb :=
    fun haa hbb ↦ Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (pow_nonneg hrho0_nn j)
        (betaMeasure_integral_one_sub_pow_bounds haa hbb j).1)
      (fun j ↦ mul_le_of_le_one_right (pow_nonneg hrho0_nn j)
        (betaMeasure_integral_one_sub_pow_bounds haa hbb j).2) hrho_sum
  have he1 : ∀ {aa bb : ℝ}, 0 < aa → 0 < bb →
      etaIterTerm alpha xi p (betaMeasure aa bb) 1 =
        I1 * ((p * xi / A0) * ∑' j : ℕ, rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb) :=
    fun haa hbb ↦ by
      rw [etaIterTerm_apply, radialCoeff_eq_prod_sin halpha (k := 1) le_rfl]
      simp only [Nat.sub_self, Finset.range_zero, Finset.prod_empty, one_mul, pow_one]
      rw [(betaIntegral_q_series hxi0 hxi1 hp0 hp1 haa hbb).1]
  rw [he1 ha hb, he1 ha' hb', ← mul_sub, ← mul_sub,
    ← (hdiff_sum ha hb).tsum_sub (hdiff_sum ha' hb'), abs_mul, abs_mul, abs_of_pos hI1,
    abs_of_nonneg (div_nonneg (mul_nonneg hp0.le hxi0.le) hA0.le)]
  have hpow_diff := fun j : ℕ ↦ betaIntegral_one_sub_pow_sub_le ha hb ha' hb' j
  have hterm_le : ∀ j : ℕ, ‖rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
      rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b'‖ ≤
        ((j : ℝ) * rho0 ^ j) * |c1 - c1'| + ((j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| := fun j ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hrho0_nn j)]
    calc rho0 ^ j * |∫ x, (1 - x) ^ j ∂betaMeasure a b - ∫ x, (1 - x) ^ j ∂betaMeasure a' b'|
        ≤ rho0 ^ j * ((j : ℝ) * |c1 - c1'| + (j : ℝ) ^ 2 * |tau - tau'|) :=
          mul_le_mul_of_nonneg_left (hpow_diff j) (pow_nonneg hrho0_nn j)
      _ = ((j : ℝ) * rho0 ^ j) * |c1 - c1'| + ((j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| := by ring
  have hmaj : Summable fun j : ℕ ↦
      ((j : ℝ) * rho0 ^ j) * |c1 - c1'| + ((j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| :=
    (hs1.mul_right _).add (hs2.mul_right _)
  have hnorm_sum : Summable fun j : ℕ ↦ ‖rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
      rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b'‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  have h_sub_nn : 0 ≤ ∑' j : ℕ, (((j : ℝ) * rho0 ^ j) * |c1 - c1'| +
      ((j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| -
      ‖rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
        rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b'‖) :=
    tsum_nonneg fun j ↦ sub_nonneg.mpr (hterm_le j)
  rw [hmaj.tsum_sub hnorm_sum, (hs1.mul_right _).tsum_add (hs2.mul_right _),
    tsum_mul_right, tsum_mul_right] at h_sub_nn
  have hnt := norm_tsum_le_tsum_norm hnorm_sum
  simp_rw [Real.norm_eq_abs] at hnt h_sub_nn
  have h_abs_tsum : |∑' j : ℕ, (rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
      rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b')| ≤ S1 * |c1 - c1'| + S2 * |tau - tau'| := by
    dsimp only [S1, S2]; linarith only [hnt, h_sub_nn]
  have hS1 : 0 ≤ S1 := tsum_nonneg fun _ ↦ by positivity
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ ↦ by positivity
  have hbd : S1 * |c1 - c1'| + S2 * |tau - tau'| ≤ (S1 + S2) * (|c1 - c1'| + |tau - tau'|) := by
    nlinarith [abs_nonneg (c1 - c1'), abs_nonneg (tau - tau')]
  calc I1 * (p * xi / A0 * |∑' j : ℕ, _|)
      ≤ I1 * (p * xi / A0 * ((S1 + S2) * (|c1 - c1'| + |tau - tau'|))) := by
        have hpxiA0 : 0 ≤ p * xi / A0 := div_nonneg (mul_nonneg hp0.le hxi0.le) hA0.le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_abs_tsum.trans hbd) hpxiA0)
          hI1.le
    _ = I1 * (p * xi / A0) * (S1 + S2) * (|c1 - c1'| + |tau - tau'|) := by ring

private lemma etaBoxStep_comp2_lip {alpha xi p a b a' b' : ℝ}
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
    let I2 := (1 - 2 / alpha) * I1
    let A0 := xi + (1 - xi) * p
    let rho0 := (1 - xi) * p / A0
    let S12 := ∑' j : ℕ, ((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j
    let S22 := ∑' j : ℕ, ((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j
    let c1 := a / (a + b)
    let c1' := a' / (a' + b')
    let tau := 1 / (a + b)
    let tau' := 1 / (a' + b')
    |etaIterTerm alpha xi p (betaMeasure a b) 2 -
        etaIterTerm alpha xi p (betaMeasure a' b') 2| ≤
      I2 * (p * xi / A0) ^ 2 * (S12 + S22) * (|c1 - c1'| + |tau - tau'|) := by
  intro I1 I2 A0 rho0 S12 S22 c1 c1' tau tau'
  obtain ⟨_, hI2, _⟩ := etaBox_radial_pos halpha
  obtain ⟨_, _, _, hrho_sum, hs1, hs2, hs3⟩ := etaBox_series_setup hxi0 hxi1 hp0
  have hs12 : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j := by
    have h : (fun j : ℕ ↦ ((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j) =
        fun j : ℕ ↦ (j : ℝ) ^ 2 * rho0 ^ j + (j : ℝ) * rho0 ^ j := by ext j; ring
    rw [h]; exact hs2.add hs1
  have hs22 : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j := by
    have h : (fun j : ℕ ↦ ((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j) =
        fun j : ℕ ↦ (j : ℝ) ^ 3 * rho0 ^ j + (j : ℝ) ^ 2 * rho0 ^ j := by ext j; ring
    rw [h]; exact hs3.add hs2
  have hs_jp1 : Summable fun j : ℕ ↦ ((j : ℝ) + 1) * rho0 ^ j := by
    have h : (fun j : ℕ ↦ ((j : ℝ) + 1) * rho0 ^ j) =
        fun j : ℕ ↦ (j : ℝ) * rho0 ^ j + rho0 ^ j := by ext j; ring
    rw [h]; exact hs1.add hrho_sum
  have hdiff_sum : ∀ {aa bb : ℝ}, 0 < aa → 0 < bb →
      Summable fun j : ℕ ↦ ((j : ℝ) + 1) * rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb :=
    fun haa hbb ↦ Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity)
        (betaMeasure_integral_one_sub_pow_bounds haa hbb j).1)
      (fun j ↦ mul_le_of_le_one_right (by positivity)
        (betaMeasure_integral_one_sub_pow_bounds haa hbb j).2) hs_jp1
  have he2 : ∀ {aa bb : ℝ}, 0 < aa → 0 < bb →
      etaIterTerm alpha xi p (betaMeasure aa bb) 2 = -I2 * ((p * xi / A0) ^ 2 *
        ∑' j : ℕ, ((j : ℝ) + 1) * rho0 ^ j * ∫ t, (1 - t) ^ j ∂betaMeasure aa bb) :=
    fun haa hbb ↦ by
      rw [etaIterTerm_apply, radialCoeff_eq_prod_sin halpha (k := 2) (by decide)]
      rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.prod_range_one]
      simp only [Nat.cast_zero, sub_zero, zero_add, div_one]
      rw [(betaIntegral_q_series hxi0 hxi1 hp0 hp1 haa hbb).2]
      dsimp only [I2, I1]; ring
  rw [he2 ha hb, he2 ha' hb', ← mul_sub, ← mul_sub,
    ← (hdiff_sum ha hb).tsum_sub (hdiff_sum ha' hb'), abs_mul, abs_mul, abs_neg, abs_of_pos hI2,
    abs_of_nonneg (sq_nonneg _)]
  have hpow_diff := fun j : ℕ ↦ betaIntegral_one_sub_pow_sub_le ha hb ha' hb' j
  have hterm_le : ∀ j : ℕ, ‖((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
      ((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b'‖ ≤
        (((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j) * |c1 - c1'| +
          (((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| := fun j ↦ by
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc ((j : ℝ) + 1) * rho0 ^ j * |∫ x, (1 - x) ^ j ∂betaMeasure a b -
          ∫ x, (1 - x) ^ j ∂betaMeasure a' b'|
        ≤ ((j : ℝ) + 1) * rho0 ^ j * ((j : ℝ) * |c1 - c1'| + (j : ℝ) ^ 2 * |tau - tau'|) :=
          mul_le_mul_of_nonneg_left (hpow_diff j) (by positivity)
      _ = (((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j) * |c1 - c1'| +
            (((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| := by ring
  have hmaj : Summable fun j : ℕ ↦
      (((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j) * |c1 - c1'| +
        (((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| :=
    (hs12.mul_right _).add (hs22.mul_right _)
  have hnorm_sum : Summable fun j : ℕ ↦
      ‖((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
        ((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b'‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  have h_sub_nn : 0 ≤ ∑' j : ℕ, ((((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j) * |c1 - c1'| +
      (((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j) * |tau - tau'| -
      ‖((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
        ((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b'‖) :=
    tsum_nonneg fun j ↦ sub_nonneg.mpr (hterm_le j)
  rw [hmaj.tsum_sub hnorm_sum, (hs12.mul_right _).tsum_add (hs22.mul_right _),
    tsum_mul_right, tsum_mul_right] at h_sub_nn
  have hnt := norm_tsum_le_tsum_norm hnorm_sum
  simp_rw [Real.norm_eq_abs] at hnt h_sub_nn
  have h_abs_tsum : |∑' j : ℕ, (((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a b -
      ((j : ℝ) + 1) * rho0 ^ j * ∫ x, (1 - x) ^ j ∂betaMeasure a' b')| ≤
        S12 * |c1 - c1'| + S22 * |tau - tau'| := by
    dsimp only [S12, S22]; linarith only [hnt, h_sub_nn]
  have hS12 : 0 ≤ S12 := tsum_nonneg fun _ ↦ by positivity
  have hS22 : 0 ≤ S22 := tsum_nonneg fun _ ↦ by positivity
  have hbd : S12 * |c1 - c1'| + S22 * |tau - tau'| ≤ (S12 + S22) * (|c1 - c1'| + |tau - tau'|) := by
    nlinarith [abs_nonneg (c1 - c1'), abs_nonneg (tau - tau')]
  calc I2 * ((p * xi / A0) ^ 2 * |∑' j : ℕ, _|)
      ≤ I2 * ((p * xi / A0) ^ 2 * ((S12 + S22) * (|c1 - c1'| + |tau - tau'|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_abs_tsum.trans hbd) (sq_nonneg _))
          hI2.le
    _ = I2 * (p * xi / A0) ^ 2 * (S12 + S22) * (|c1 - c1'| + |tau - tau'|) := by ring

private lemma etaBoxStep_lipschitz_exists_const {theta r alpha rho xi p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {y y' : ℝ × ℝ}, y ∈ etaBox alpha xi p → y' ∈ etaBox alpha xi p →
        dist (etaBoxStep theta r alpha rho lam xi p y)
          (etaBoxStep theta r alpha rho lam xi p y') ≤
          K * (lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)) * dist y y' := by
  obtain ⟨hI1, hI2, _⟩ := etaBox_radial_pos halpha
  let I1 := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
  let I2 := (1 - 2 / alpha) * I1
  let D := theta * r ^ alpha / rho
  have hD : 0 < D := by positivity
  let δ0 := 1 - Real.exp (-D)
  have hδ0 : 0 < δ0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hD))
  let A0 := xi + (1 - xi) * p
  have hA0 : 0 < A0 := by
    have : 0 ≤ (1 - xi) * p := mul_nonneg (sub_nonneg.mpr hxi1) hp0.le
    linarith
  let rho0 := (1 - xi) * p / A0
  let S1 := ∑' j : ℕ, (j : ℝ) * rho0 ^ j
  let S2 := ∑' j : ℕ, (j : ℝ) ^ 2 * rho0 ^ j
  let S12 := ∑' j : ℕ, ((j : ℝ) + 1) * (j : ℝ) * rho0 ^ j
  let S22 := ∑' j : ℕ, ((j : ℝ) + 1) * (j : ℝ) ^ 2 * rho0 ^ j
  have hS1 : 0 ≤ S1 := tsum_nonneg fun _ ↦ by positivity
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ ↦ by positivity
  have hS12 : 0 ≤ S12 := tsum_nonneg fun _ ↦ by positivity
  have hS22 : 0 ≤ S22 := tsum_nonneg fun _ ↦ by positivity
  let M_lip := 1 + (3 / δ0 + 2 / δ0 ^ 2)
  let M_ser1 := I1 * (p * xi / A0) * (S1 + S2)
  let M_ser2 := I2 * (p * xi / A0) ^ 2 * (S12 + S22)
  have hM_ser1 : 0 ≤ M_ser1 := by
    have hpxiA0 : 0 ≤ p * xi / A0 := div_nonneg (mul_nonneg hp0.le hxi0.le) hA0.le
    exact mul_nonneg (mul_nonneg hI1.le hpxiA0) (add_nonneg hS1 hS2)
  have hM_ser2 : 0 ≤ M_ser2 := by
    exact mul_nonneg (mul_nonneg hI2.le (sq_nonneg _)) (add_nonneg hS12 hS22)
  have hM_lip : 0 ≤ M_lip := by positivity
  refine ⟨(M_ser1 + M_ser2) * M_lip, mul_nonneg (add_nonneg hM_ser1 hM_ser2) hM_lip,
    fun {lam} hlam {y y'} hy hy' ↦ ?_⟩
  let C := lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)
  have hC : 0 ≤ C := by positivity
  let p4 := etaMomentsToBeta theta r alpha rho lam y
  let p4' := etaMomentsToBeta theta r alpha rho lam y'
  obtain ⟨_, _, _, _, ha_pos, hb_pos⟩ :=
    etaMomentsToBeta_pos hlam htheta hr hrho halpha hxi0 hp0 hp1 hy
  obtain ⟨_, _, _, _, ha_pos', hb_pos'⟩ :=
    etaMomentsToBeta_pos hlam htheta hr hrho halpha hxi0 hp0 hp1 hy'
  obtain ⟨hc1_eq_ratio, _⟩ :=
    etaMomentsToBeta_ratio_tau hlam htheta hr hrho halpha hxi0 hp0 hp1 hy
  obtain ⟨hc1_eq_ratio', _⟩ :=
    etaMomentsToBeta_ratio_tau hlam htheta hr hrho halpha hxi0 hp0 hp1 hy'
  have hcomb : |p4.2.2.1 / (p4.2.2.1 + p4.2.2.2) - p4'.2.2.1 / (p4'.2.2.1 + p4'.2.2.2)| +
      |1 / (p4.2.2.1 + p4.2.2.2) - 1 / (p4'.2.2.1 + p4'.2.2.2)| ≤ M_lip * C * dist y y' := by
    rw [hc1_eq_ratio, hc1_eq_ratio']
    exact etaMomentsToBeta_param_lip hlam htheta hr hrho halpha hxi0 hp0 hp1 hy hy'
  have hcomp1 : |(etaBoxStep theta r alpha rho lam xi p y).1 -
      (etaBoxStep theta r alpha rho lam xi p y').1| ≤ M_ser1 * M_lip * C * dist y y' := by
    have h0 := etaBoxStep_comp1_lip halpha hxi0 hxi1 hp0 hp1 ha_pos hb_pos ha_pos' hb_pos'
    exact h0.trans ((mul_le_mul_of_nonneg_left hcomb hM_ser1).trans_eq (by ring))
  have hcomp2 : |(etaBoxStep theta r alpha rho lam xi p y).2 -
      (etaBoxStep theta r alpha rho lam xi p y').2| ≤ M_ser2 * M_lip * C * dist y y' := by
    have h0 := etaBoxStep_comp2_lip halpha hxi0 hxi1 hp0 hp1 ha_pos hb_pos ha_pos' hb_pos'
    exact h0.trans ((mul_le_mul_of_nonneg_left hcomb hM_ser2).trans_eq (by ring))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le (hcomp1.trans ?_) (hcomp2.trans ?_)
  · have hnn : 0 ≤ M_ser2 * M_lip * C * dist y y' := by
      exact mul_nonneg (mul_nonneg (mul_nonneg hM_ser2 hM_lip) hC) dist_nonneg
    calc M_ser1 * M_lip * C * dist y y'
        ≤ M_ser1 * M_lip * C * dist y y' + M_ser2 * M_lip * C * dist y y' :=
          le_add_of_nonneg_right hnn
      _ = (M_ser1 + M_ser2) * M_lip * C * dist y y' := by ring
  · have hnn : 0 ≤ M_ser1 * M_lip * C * dist y y' := by
      exact mul_nonneg (mul_nonneg (mul_nonneg hM_ser1 hM_lip) hC) dist_nonneg
    calc M_ser2 * M_lip * C * dist y y'
        ≤ M_ser1 * M_lip * C * dist y y' + M_ser2 * M_lip * C * dist y y' :=
          le_add_of_nonneg_left hnn
      _ = (M_ser1 + M_ser2) * M_lip * C * dist y y' := by ring

private lemma tendsto_betaPDFReal_of_tendsto {a b : ℕ → ℝ} {aLim bLim : ℝ}
    (haLim : 0 < aLim) (hbLim : 0 < bLim)
    (ha : Tendsto a atTop (𝓝 aLim)) (hb : Tendsto b atTop (𝓝 bLim)) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ betaPDFReal (a n) (b n) u) atTop (𝓝 (betaPDFReal aLim bLim u)) := by
  by_cases hu : 0 < u ∧ u < 1
  · simp_rw [betaPDFReal, ite_eq_left hu]
    have hnum : Tendsto (fun n ↦ u ^ (a n - 1) * (1 - u) ^ (b n - 1)) atTop
        (𝓝 (u ^ (aLim - 1) * (1 - u) ^ (bLim - 1))) :=
      ((ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const)
        (Or.inl hu.1.ne')).tendsto.comp ha).mul
        ((ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const)
          (Or.inl (sub_pos.mpr hu.2).ne')).tendsto.comp hb)
    have hβ : ContinuousAt (fun x : ℝ × ℝ ↦ 1 / ProbabilityTheory.beta x.1 x.2)
        (aLim, bLim) := by
      have hcont : ContinuousOn (fun x : ℝ × ℝ ↦ 1 / ProbabilityTheory.beta x.1 x.2)
          (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).domRestrict
            (fun x : ℝ × ℝ ↦ 1 / ProbabilityTheory.beta x.1 x.2) =
            (fun q : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦
              1 / ProbabilityTheory.beta q.1.1 q.2.1) ∘
              fun x : ↥(Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦
                (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩) := rfl
        rw [heq]
        exact ProbabilityTheory.continuous_one_div_beta.comp
          ((continuous_subtype_val.fst.subtype_mk _).prodMk
            (continuous_subtype_val.snd.subtype_mk _))
      exact hcont.continuousAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨haLim, hbLim⟩)
    have hden : Tendsto (fun n ↦ (ProbabilityTheory.beta (a n) (b n))⁻¹) atTop
        (𝓝 (ProbabilityTheory.beta aLim bLim)⁻¹) := by
      simpa [one_div, Function.comp_def] using hβ.tendsto.comp (ha.prodMk_nhds hb)
    simpa [div_eq_mul_inv, mul_assoc] using hden.mul hnum
  · simp_rw [betaPDFReal, ite_eq_right hu]
    exact tendsto_const_nhds

private lemma etaSeq_mem_etaBox {lam theta r alpha rho xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (betaApproxEtaSeq theta r alpha rho lam xi p n 1,
      betaApproxEtaSeq theta r alpha rho lam xi p n 2) ∈ etaBox alpha xi p := by
  cases n with
  | zero =>
    simp only [betaApproxEtaSeq_zero]
    exact etaInit_mem_etaBox halpha hxi0 hxi1 hp0 hp1
  | succ m =>
    have hm := betaApproxMeasureSeq_moments_and_density hlam htheta hr hrho halpha
      hxi0 hxi1 hp0 hp1 m
    rcases hm with ⟨_, _, _, _, _, _, _, ha_m, hb_m, hseq_m, hprob_m, _⟩
    have hIcc : ∀ᵐ t ∂betaApproxMeasureSeq theta r alpha rho lam xi p m,
        t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hseq_m]; exact ae_mem_Icc_betaMeasure _ _
    simp only [betaApproxEtaSeq_succ]
    exact etaIterTerm_mem_etaBox halpha hxi0 hxi1 hp0 hp1 hIcc

/-- **Corollary 1 subsequential convergence (`cor:beta_approx`, eq. (12)) for all `λ > 0`**:
for every positive density `λ > 0` (`0 < θ, r, ρ`, `2 < α`, `0 < ξ ≤ 1`, `0 < p < 1`), the
iterates `(η_n^{(1)}, η_n^{(2)})` stay inside a compact invariant box and admit a subsequence `φ`
along which the moment parameters `(c_{φ(n)}^{(1)}, c_{φ(n)}^{(2)})` and Beta approximation PDFs
`betaApproxPDFSeq ... (φ n) u` converge pointwise everywhere on `ℝ` to a nondegenerate
`betaPDFReal a_lim b_lim u`. -/
theorem exists_subseq_tendsto_betaApproxPDFSeq {lam theta r alpha rho xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (φ : ℕ → ℕ) (c1_lim c2_lim : ℝ), StrictMono φ ∧
      0 < c1_lim ∧ c1_lim ^ 2 < c2_lim ∧ c2_lim < c1_lim ∧ c1_lim < 1 ∧
      let b_lim := betaApproxBetaRepaired c1_lim c2_lim
      let a_lim := betaApproxAlpha c1_lim b_lim
      0 < a_lim ∧ 0 < b_lim ∧
      (∀ u : ℝ, Tendsto (fun n : ℕ ↦ betaApproxPDFSeq theta r alpha rho lam xi p (φ n) u)
        atTop (𝓝 (betaPDFReal a_lim b_lim u))) ∧
      Tendsto (fun n : ℕ ↦ betaApproxMoment theta r alpha rho lam
        (betaApproxEtaSeq theta r alpha rho lam xi p (φ n)) 1) atTop (𝓝 c1_lim) ∧
      Tendsto (fun n : ℕ ↦ betaApproxMoment theta r alpha rho lam
        (betaApproxEtaSeq theta r alpha rho lam xi p (φ n)) 2) atTop (𝓝 c2_lim) := by
  let y : ℕ → ℝ × ℝ := fun n ↦
    (betaApproxEtaSeq theta r alpha rho lam xi p n 1,
      betaApproxEtaSeq theta r alpha rho lam xi p n 2)
  have hy_mem : ∀ n : ℕ, y n ∈ etaBox alpha xi p :=
    etaSeq_mem_etaBox hlam htheta hr hrho halpha hxi0 hxi1 hp0 hp1
  obtain ⟨yLim, hyLim, φ, hφ, hyφ⟩ := (isCompact_etaBox alpha xi p).tendsto_subseq hy_mem
  obtain ⟨hc1, hc12, hc21, hc1_lt, ha_pos, hb_pos⟩ :=
    etaMomentsToBeta_pos hlam htheta hr hrho halpha hxi0 hp0 hp1 hyLim
  let p4 := etaMomentsToBeta theta r alpha rho lam yLim
  have hp4_tend : Tendsto (fun n ↦ etaMomentsToBeta theta r alpha rho lam (y (φ n)))
      atTop (𝓝 p4) :=
    (continuousAt_etaMomentsToBeta hlam htheta hr hrho halpha hxi0 hp0 hp1 hyLim).tendsto.comp
      hyφ
  have hc1_tend : Tendsto (fun n ↦ betaApproxMoment theta r alpha rho lam
      (betaApproxEtaSeq theta r alpha rho lam xi p (φ n)) 1) atTop (𝓝 p4.1) := by
    have hfun : (fun n ↦ betaApproxMoment theta r alpha rho lam
        (betaApproxEtaSeq theta r alpha rho lam xi p (φ n)) 1) =
        fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y (φ n))).1 := by
      ext n; exact (etaMoments_of_seq_eq (φ n)).1
    rw [hfun]; exact continuous_fst.continuousAt.tendsto.comp hp4_tend
  have hc2_tend : Tendsto (fun n ↦ betaApproxMoment theta r alpha rho lam
      (betaApproxEtaSeq theta r alpha rho lam xi p (φ n)) 2) atTop (𝓝 p4.2.1) := by
    have hfun : (fun n ↦ betaApproxMoment theta r alpha rho lam
        (betaApproxEtaSeq theta r alpha rho lam xi p (φ n)) 2) =
        fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y (φ n))).2.1 := by
      ext n; exact (etaMoments_of_seq_eq (φ n)).2.1
    rw [hfun]; exact continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp4_tend)
  have ha_tend : Tendsto (fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y (φ n))).2.2.1)
      atTop (𝓝 p4.2.2.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp4_tend))
  have hb_tend : Tendsto (fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y (φ n))).2.2.2)
      atTop (𝓝 p4.2.2.2) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp4_tend))
  refine ⟨φ, p4.1, p4.2.1, hφ, hc1, hc12, hc21, hc1_lt, ha_pos, hb_pos, fun u ↦ ?_, hc1_tend,
    hc2_tend⟩
  have hpdf_eq : (fun n ↦ betaApproxPDFSeq theta r alpha rho lam xi p (φ n) u) =
      fun n ↦ betaPDFReal (etaMomentsToBeta theta r alpha rho lam (y (φ n))).2.2.1
        (etaMomentsToBeta theta r alpha rho lam (y (φ n))).2.2.2 u := by
    ext n; exact congrFun (etaMoments_of_seq_eq (φ n)).2.2 u
  rw [hpdf_eq]
  exact tendsto_betaPDFReal_of_tendsto ha_pos hb_pos ha_tend hb_tend u

/-- **Corollary 1 full contraction convergence (`cor:beta_approx`, eq. (12)) in the positive
spatial-density regime**: for any `0 < θ, r, ρ`, `2 < α`, `0 < ξ ≤ 1`, and `0 < p < 1`, there
exists `λ₀ > 0` such that for **every** `λ ∈ (0, λ₀)`, the full sequence `betaApproxPDFSeq`
converges pointwise everywhere on `ℝ` to the unique self-consistent Beta fixed-point density
`betaPDFReal a_lim b_lim` solving the Corollary 1 moment-matching equations (13)–(16). -/
theorem exists_lam_pos_tendsto_betaApproxPDFSeq {theta r alpha rho xi p : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ {lam : ℝ}, lam ∈ Set.Ioo (0 : ℝ) lam0 →
      ∃ c1_lim c2_lim : ℝ,
        0 < c1_lim ∧ c1_lim ^ 2 < c2_lim ∧ c2_lim < c1_lim ∧ c1_lim < 1 ∧
        let b_lim := betaApproxBetaRepaired c1_lim c2_lim
        let a_lim := betaApproxAlpha c1_lim b_lim
        0 < a_lim ∧ 0 < b_lim ∧
        c1_lim = betaApproxMoment theta r alpha rho lam
          (etaIterTerm alpha xi p (betaMeasure a_lim b_lim)) 1 ∧
        c2_lim = betaApproxMoment theta r alpha rho lam
          (etaIterTerm alpha xi p (betaMeasure a_lim b_lim)) 2 ∧
        (∀ u : ℝ, Tendsto (fun n : ℕ ↦ betaApproxPDFSeq theta r alpha rho lam xi p n u)
          atTop (𝓝 (betaPDFReal a_lim b_lim u))) ∧
        Tendsto (fun n : ℕ ↦ betaApproxMoment theta r alpha rho lam
          (betaApproxEtaSeq theta r alpha rho lam xi p n) 1) atTop (𝓝 c1_lim) ∧
        Tendsto (fun n : ℕ ↦ betaApproxMoment theta r alpha rho lam
          (betaApproxEtaSeq theta r alpha rho lam xi p n) 2) atTop (𝓝 c2_lim) := by
  obtain ⟨K, hK_nn, hK⟩ :=
    etaBoxStep_lipschitz_exists_const htheta hr hrho halpha hxi0 hxi1 hp0 hp1
  let G := Real.pi * r ^ 2 * theta ^ (2 / alpha)
  have hG : 0 < G := by positivity
  let lam0 := 1 / (2 * (K + 1) * G)
  have hlam0 : 0 < lam0 := by positivity
  refine ⟨lam0, hlam0, fun {lam} hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam.1
  have hcontr_const : K * (lam * G) ≤ (1 / 2 : ℝ) := by
    have hlt : lam * G < 1 / (2 * (K + 1)) := by
      have h1 := mul_lt_mul_of_pos_right hlam.2 hG
      have heq : lam0 * G = 1 / (2 * (K + 1)) := by
        dsimp [lam0]; field_simp [hG.ne', (by positivity : K + 1 ≠ 0)]
      exact h1.trans_eq heq
    have hmul : K * (lam * G) ≤ K * (1 / (2 * (K + 1))) :=
      mul_le_mul_of_nonneg_left hlt.le hK_nn
    have hfrac : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    exact hmul.trans hfrac
  let y : ℕ → ℝ × ℝ := fun n ↦
    (betaApproxEtaSeq theta r alpha rho lam xi p n 1,
      betaApproxEtaSeq theta r alpha rho lam xi p n 2)
  have hy_mem : ∀ n : ℕ, y n ∈ etaBox alpha xi p :=
    etaSeq_mem_etaBox hlam_pos htheta hr hrho halpha hxi0 hxi1 hp0 hp1
  have hstep_lip : ∀ {u v : ℝ × ℝ}, u ∈ etaBox alpha xi p → v ∈ etaBox alpha xi p →
      dist (etaBoxStep theta r alpha rho lam xi p u)
        (etaBoxStep theta r alpha rho lam xi p v) ≤ (1 / 2 : ℝ) * dist u v :=
    fun {u v} hu hv ↦ by
    have h1 := hK hlam_pos hu hv
    have hmul : K * (lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)) * dist u v ≤
        (1 / 2 : ℝ) * dist u v := by
      have hEq : lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) = lam * G := by dsimp [G]; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hcontr_const dist_nonneg
    exact h1.trans hmul
  have hdist_iter : ∀ n : ℕ, dist (y n) (y (n + 1)) ≤ dist (y 0) (y 1) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hy_s1 : y (n + 1) = etaBoxStep theta r alpha rho lam xi p (y n) :=
        etaIter_succ_eq_etaBoxStep n
      have hy_s2 : y (n + 2) = etaBoxStep theta r alpha rho lam xi p (y (n + 1)) :=
        etaIter_succ_eq_etaBoxStep (n + 1)
      rw [hy_s1, hy_s2]
      calc dist (etaBoxStep theta r alpha rho lam xi p (y n))
            (etaBoxStep theta r alpha rho lam xi p (y (n + 1)))
          ≤ (1 / 2 : ℝ) * dist (y n) (y (n + 1)) :=
            hstep_lip (hy_mem n) (hy_mem (n + 1))
        _ ≤ (1 / 2 : ℝ) * (dist (y 0) (y 1) * (1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = dist (y 0) (y 1) * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq y := cauchySeq_of_le_geometric (1 / 2) (dist (y 0) (y 1))
    (by norm_num) hdist_iter
  obtain ⟨yLim, hyLim_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hyLim_mem : yLim ∈ etaBox alpha xi p :=
    (isCompact_etaBox alpha xi p).isClosed.mem_of_tendsto hyLim_tend
      (Filter.Eventually.of_forall hy_mem)
  have hyLim_fix : yLim = etaBoxStep theta r alpha rho lam xi p yLim := by
    have h1 : Tendsto (fun n : ℕ ↦ y (n + 1)) atTop (𝓝 yLim) :=
      hyLim_tend.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ y (n + 1)) atTop
        (𝓝 (etaBoxStep theta r alpha rho lam xi p yLim)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (by simpa only [mul_zero] using
          (tendsto_iff_dist_tendsto_zero.mp hyLim_tend).const_mul (1 / 2 : ℝ))
      have hy_s1 : y (n + 1) = etaBoxStep theta r alpha rho lam xi p (y n) :=
        etaIter_succ_eq_etaBoxStep n
      rw [hy_s1]
      exact hstep_lip (hy_mem n) hyLim_mem
    exact tendsto_nhds_unique h1 h2
  obtain ⟨hc1, hc12, hc21, hc1_lt, ha_pos, hb_pos⟩ :=
    etaMomentsToBeta_pos hlam_pos htheta hr hrho halpha hxi0 hp0 hp1 hyLim_mem
  let p4 := etaMomentsToBeta theta r alpha rho lam yLim
  have hp4_tend : Tendsto (fun n ↦ etaMomentsToBeta theta r alpha rho lam (y n)) atTop (𝓝 p4) :=
    (continuousAt_etaMomentsToBeta hlam_pos htheta hr hrho halpha hxi0 hp0 hp1
      hyLim_mem).tendsto.comp hyLim_tend
  have hη1_eq : etaIterTerm alpha xi p (betaMeasure p4.2.2.1 p4.2.2.2) 1 = yLim.1 := by
    exact congrArg Prod.fst hyLim_fix.symm
  have hη2_eq : etaIterTerm alpha xi p (betaMeasure p4.2.2.1 p4.2.2.2) 2 = yLim.2 := by
    exact congrArg Prod.snd hyLim_fix.symm
  have hc1_fix : p4.1 = betaApproxMoment theta r alpha rho lam
      (etaIterTerm alpha xi p (betaMeasure p4.2.2.1 p4.2.2.2)) 1 := by
    rw [betaApproxMoment_apply]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
      hη1_eq]
    dsimp only [p4, etaMomentsToBeta]
  have hc2_fix : p4.2.1 = betaApproxMoment theta r alpha rho lam
      (etaIterTerm alpha xi p (betaMeasure p4.2.2.1 p4.2.2.2)) 2 := by
    have hs : ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) *
          etaIterTerm alpha xi p (betaMeasure p4.2.2.1 p4.2.2.2) k =
        2 * yLim.1 + yLim.2 := by
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
        hη1_eq, hη2_eq]
      norm_num
    rw [betaApproxMoment_apply, hs]
    dsimp only [p4, etaMomentsToBeta]; ring_nf
  have hc1_tend : Tendsto (fun n ↦ betaApproxMoment theta r alpha rho lam
      (betaApproxEtaSeq theta r alpha rho lam xi p n) 1) atTop (𝓝 p4.1) := by
    have hfun : (fun n ↦ betaApproxMoment theta r alpha rho lam
        (betaApproxEtaSeq theta r alpha rho lam xi p n) 1) =
        fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y n)).1 := by
      ext n; exact (etaMoments_of_seq_eq n).1
    rw [hfun]; exact continuous_fst.continuousAt.tendsto.comp hp4_tend
  have hc2_tend : Tendsto (fun n ↦ betaApproxMoment theta r alpha rho lam
      (betaApproxEtaSeq theta r alpha rho lam xi p n) 2) atTop (𝓝 p4.2.1) := by
    have hfun : (fun n ↦ betaApproxMoment theta r alpha rho lam
        (betaApproxEtaSeq theta r alpha rho lam xi p n) 2) =
        fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y n)).2.1 := by
      ext n; exact (etaMoments_of_seq_eq n).2.1
    rw [hfun]; exact continuous_fst.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp4_tend)
  have ha_tend : Tendsto (fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y n)).2.2.1)
      atTop (𝓝 p4.2.2.1) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp4_tend))
  have hb_tend : Tendsto (fun n ↦ (etaMomentsToBeta theta r alpha rho lam (y n)).2.2.2)
      atTop (𝓝 p4.2.2.2) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp hp4_tend))
  refine ⟨p4.1, p4.2.1, hc1, hc12, hc21, hc1_lt, ha_pos, hb_pos, hc1_fix, hc2_fix,
    fun u ↦ ?_, hc1_tend, hc2_tend⟩
  have hpdf_eq : (fun n ↦ betaApproxPDFSeq theta r alpha rho lam xi p n u) =
      fun n ↦ betaPDFReal (etaMomentsToBeta theta r alpha rho lam (y n)).2.2.1
        (etaMomentsToBeta theta r alpha rho lam (y n)).2.2.2 u := by
    ext n; exact congrFun (etaMoments_of_seq_eq n).2.2 u
  rw [hpdf_eq]
  exact tendsto_betaPDFReal_of_tendsto ha_pos hb_pos ha_tend hb_tend u

end Papers.arxiv_2109_08825

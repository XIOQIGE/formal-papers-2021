module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suchandan Kayal, N. Balakrishnan, "Weighted
   fractional generalized cumulative past entropy and its properties", arXiv:2106.10312 (v2),
   https://arxiv.org/abs/2106.10312. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_10312.AsymptoticsWeibull
public import «Papers».arxiv_2106_10312.Basic
public import «Papers».arxiv_2106_10312.Empirical
public import «Papers».arxiv_2106_10312.EmpiricalSpacings
public import PaperLib.InformationTheory.Entropy.CumulativePast.Empirical
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# General-CDF Empirical WFGCPE Asymptotic Normality (Theorem 3.3)

Central limit theorem and horizon-`⊤` moment identities for empirical weighted fractional
generalized cumulative past entropy (WFGCPE) when the weight equals the population density `ψ = k`,
from Section 3 of *Weighted Fractional Generalized Cumulative Past Entropy and Its Properties*
(`arXiv:2106.10312v2`, `manuscript.tex:730-739, 750-756`):
- **General-PDF empirical moments (`generalPdfEmpiricalMean`, `generalPdfEmpiricalVar`,
  `theorem_3_3_general_pdf_mean_eq`, `theorem_3_3_general_pdf_var_eq`)**: links the exact sample
  expectation `E[CPE_γ^k(K̂_{n+2})]` and covariance-corrected variance `Var[CPE_γ^k(K̂_{n+2})]` on
  `(0, ∞)` directly to the closed forms used in Theorem 3.3.
- **Theorem 3.3 (`theorem_3_3_general_pdf_clt`, `theorem_3_3_general_pdf_clt_empirical`)**: for
  i.i.d. observations from any nonnegative distribution with continuous CDF `K` and density `k`,
  `ψ(x) = k(x)`, and all `γ > 0`, `(CPE_γ^k(K̂_{n+2}) - E[CPE_γ^k(K̂_{n+2})]) /
  √Var[CPE_γ^k(K̂_{n+2})]` converges in distribution to `𝒩(0, 1)` via uniform spacings,
  Dirichlet/exponential representation, Lyapunov's CLT, SLLN, and Slutsky's theorem.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2106.10312v2`),
Example 3.3 (`manuscript.tex:730-739`, Eqs. 3.7--3.8) and Theorem 3.3 (`manuscript.tex:750-756`).

## Formalization notes

- **Formalization note 9 (`manuscript.tex:737`, Eq. 3.8)**: prints only the diagonal variance terms
  and omits the negative off-diagonal Beta-spacing covariances `-((N + 1)² (N + 2))⁻¹` in
  `Var[CPE_γ^k(K̂_N)]`; `generalPdfEmpiricalVar` and `theorem_3_3_general_pdf_var_eq` include all
  covariances so the Studentized statistic converges to `𝒩(0, 1)`.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2106_10312

/-! ### 1. Exact General-PDF Empirical Mean and Variance (Example 3.3) -/

/-- Exact expectation of empirical WFGCPE `CPE_γ^k(K̂_{n+2})` for continuous CDF `K` with PDF
`k = K'` and `ψ(x) = k(x)` (Example 3.3, Eq. 3.7, `manuscript.tex:733`). -/
def generalPdfEmpiricalMean (γ : ℝ) (n : ℕ) : ℝ :=
  let N : ℕ := n + 2; (Real.Gamma (γ + 1))⁻¹ * ∑ l ∈ Finset.Ico 1 N,
      ((N : ℝ) + 1)⁻¹ * (((l : ℝ) / N) * (-Real.log ((l : ℝ) / N)) ^ γ)

/-- Exact variance of empirical WFGCPE `CPE_γ^k(K̂_{n+2})` for continuous CDF `K` with PDF
`k = K'` and `ψ(x) = k(x)`, including off-diagonal covariances `-((N + 1)² (N + 2))⁻¹`
(repaired Example 3.3, `manuscript.tex:737`). -/
def generalPdfEmpiricalVar (γ : ℝ) (n : ℕ) : ℝ :=
  let N : ℕ := n + 2; ((Real.Gamma (γ + 1))⁻¹) ^ 2 * ((((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 2))⁻¹ *
      (((N : ℝ) + 1) * ∑ l ∈ Finset.Ico 1 N, (((l : ℝ) / N) * (-Real.log ((l : ℝ) / N)) ^ γ) ^ 2 -
        (∑ l ∈ Finset.Ico 1 N, ((l : ℝ) / N) * (-Real.log ((l : ℝ) / N)) ^ γ) ^ 2))

/-! ### 2. Uniform Spacings, Dirichlet Representation, and Theorem 3.3 -/

private lemma tendsto_nat_add_div_add (a b : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + a : ℕ) : ℝ) / ((n + b : ℕ) : ℝ)) atTop (𝓝 1) := by
  refine Tendsto.congr' (f₁ := fun n : ℕ ↦ 1 + ((a : ℝ) - (b : ℝ)) * (((n + b : ℕ) : ℝ))⁻¹)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_) ?_
  · have hb : ((n + b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hb ⊢; field_simp [hb]; ring
  · simpa using tendsto_const_nhds.add (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat b))).const_mul ((a : ℝ) - (b : ℝ)))

private def finPredLastEquiv (n : ℕ) :
    Fin (n + 2) ≃ {i : Fin (n + 3) // i ≠ Fin.last (n + 2)} where
  toFun j := ⟨Fin.castSucc j, Fin.castSucc_ne_last j⟩; invFun p := Fin.castPred p.1 p.2
  left_inv _ := Fin.castPred_castSucc; right_inv p := Subtype.ext (Fin.castSucc_castPred p.1 p.2)

private lemma hasLaw_uniform_spacings_eq_dirichlet (n : ℕ) :
    ((Measure.pi fun _ : Fin (n + 2) ↦ TauCeti.Probability.uniformMeasure 0 1).map
      (fun x (j : Fin (n + 2)) ↦ spacingLinEquiv (n + 2) (fun i ↦ TauCeti.orderStatistic i x) j)) =
    ((Measure.pi fun _ : Fin (n + 3) ↦ expMeasure 1).map
      (fun z (j : Fin (n + 2)) ↦ z (Fin.castSucc j) / ∑ i : Fin (n + 3), z i)) := by
  let m : ℕ := n + 2; let i₀ : Fin (n + 3) := Fin.last (n + 2); let a : Fin (n + 3) → ℝ := fun _ ↦ 1
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let S_m : Set (Fin m → ℝ) := {w | (∀ j, 0 < w j) ∧ ∑ j, w j < 1}
  have hlhs : ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x (j : Fin m) ↦ spacingLinEquiv m (fun i ↦ TauCeti.orderStatistic i x) j)) =
      (volume : Measure (Fin m → ℝ)).withDensity (S_m.indicator fun _ ↦ (m.factorial : ℝ≥0∞)) := by
    have hsp_m : Measurable (spacingLinEquiv m) := measurable_spacingLinEquiv m
    have hord_m : Measurable (fun (x : Fin m → ℝ) (i : Fin m) ↦ TauCeti.orderStatistic i x) := by
      fun_prop
    change ((Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
      ((spacingLinEquiv m) ∘ fun x i ↦ TauCeti.orderStatistic i x)) = _
    rw [← Measure.map_map hsp_m hord_m,
      TauCeti.Probability.map_orderStatistics_pi_uniformMeasure m, map_withDensity_spacingLinEquiv]
    refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
    have hiff : ((spacingLinEquiv m).symm w ∈
          {y : Fin m → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}) ↔ w ∈ S_m := by
      refine ⟨fun ⟨hmono, hoo⟩ ↦ ⟨(strictMono_pos_symm_spacingLinEquiv_iff m w).mp
          ⟨hmono, fun i ↦ (hoo i).1⟩, ?_⟩, fun ⟨hw, hsum⟩ ↦ ?_⟩
      · have hlast := (hoo (Fin.last (n + 1))).2
        rwa [spacingLinEquiv_symm_apply, show (Finset.univ.filter fun j : Fin m ↦
          j ≤ Fin.last (n + 1)) = Finset.univ from
            Finset.ext fun j ↦ by simp [Fin.le_last]] at hlast
      · obtain ⟨hmono, hpos⟩ := (strictMono_pos_symm_spacingLinEquiv_iff m w).mpr hw
        refine ⟨hmono, fun i ↦ ⟨hpos i, ?_⟩⟩; rw [spacingLinEquiv_symm_apply]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ ↦ (hw j).le).trans_lt hsum
    by_cases hw : w ∈ S_m
    · rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (fun h ↦ hw (hiff.mp h)), Set.indicator_of_notMem hw]
  let proj : EuclideanSpace ℝ (Fin (n + 3)) → (Fin m → ℝ) := fun p j ↦ p (Fin.castSucc j)
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun j ↦
    (continuous_apply (Fin.castSucc j)).measurable.comp
      (EuclideanSpace.equiv _ ℝ).continuous.measurable
  have hrhs_dir : ((Measure.pi fun _ : Fin (n + 3) ↦ expMeasure 1).map
        (fun z (j : Fin m) ↦ z (Fin.castSucc j) / ∑ i : Fin (n + 3), z i)) =
      (TauCeti.Probability.dirichletMeasure a).map proj := by
    rw [TauCeti.Probability.dirichletMeasure_of_pos (fun _ : Fin (n + 3) ↦ zero_lt_one),
      Measure.map_map hproj_meas TauCeti.Probability.measurable_dirichletNormalize]
    congr 1; ext z j; simp [proj, TauCeti.Probability.dirichletNormalize_apply]
  let e_arrow : ({i : Fin (n + 3) // i ≠ i₀} → ℝ) ≃ᵐ (Fin m → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finPredLastEquiv n)).symm
  have hrhs : (TauCeti.Probability.dirichletMeasure a).map proj =
      (volume : Measure (Fin m → ℝ)).withDensity (S_m.indicator fun _ ↦ (m.factorial : ℝ≥0∞)) := by
    rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
        (fun _ : Fin (n + 3) ↦ zero_lt_one) i₀, Measure.map_map hproj_meas
        TauCeti.Probability.measurable_dirichletChart,
      show proj ∘ TauCeti.Probability.dirichletChart i₀ = e_arrow from funext fun x ↦ funext fun j ↦
        TauCeti.Probability.dirichletChart_apply_of_ne i₀ x (Fin.castSucc_ne_last j),
      e_arrow.map_withDensity volume _,
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (finPredLastEquiv n)).symm.map_eq]
    refine withDensity_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
    have hsum_eq : ∑ p, e_arrow.symm w p = ∑ j, w j := by rw [← (finPredLastEquiv n).sum_comp]; rfl
    have hreg_iff : e_arrow.symm w ∈ TauCeti.Probability.dirichletChartRegion i₀ ↔ w ∈ S_m := by
      simp only [TauCeti.Probability.mem_dirichletChartRegion_iff, hsum_eq, S_m, Set.mem_ofPred_eq]
      refine and_congr_left' ⟨fun h j ↦ h ⟨Fin.castSucc j, Fin.castSucc_ne_last j⟩, fun h p ↦ ?_⟩
      rw [show p = ⟨Fin.castSucc (Fin.castPred p.1 p.2),
        Fin.castSucc_ne_last (Fin.castPred p.1 p.2)⟩ from
        Subtype.ext (Fin.castSucc_castPred p.1 p.2).symm]; exact h _
    by_cases hw : w ∈ S_m
    · have hγ_sum : Real.Gamma (∑ i : Fin (n + 3), a i) = (m.factorial : ℝ) := by
        rw [show ∑ i : Fin (n + 3), a i = ((m + 1 : ℕ) : ℝ) by
          simp [a, m, Finset.sum_const, Fintype.card_fin]; ring,
          Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
      rw [Set.indicator_of_mem hw, TauCeti.Probability.dirichletChartPDF_of_mem a (hreg_iff.mpr hw),
        hγ_sum]; simp [a]
    · rw [Set.indicator_of_notMem hw,
        TauCeti.Probability.dirichletChartPDF_of_notMem a (fun h ↦ hw (hreg_iff.mp h))]
  exact hlhs.trans (hrhs_dir.trans hrhs).symm

private lemma tendsto_riemannSum_Ioo_zero_one {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ l ∈ Finset.Ico 1 N, f ((l : ℝ) / N))
      atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, f u)) := by
  have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * f 0) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).mul_const (f 0)
  suffices hfull_lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ l ∈ Finset.range N, f ((l : ℝ) / N))
      atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, f u)) by
    have hrew : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ l ∈ Finset.Ico 1 N, f ((l : ℝ) / N)) =ᶠ[atTop]
        fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ l ∈ Finset.range N, f ((l : ℝ) / N) - (N : ℝ)⁻¹ * f 0 := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [show Finset.range N = insert 0 (Finset.Ico 1 N) from Finset.ext fun x ↦ by
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), Nat.cast_zero, zero_div, mul_add, add_sub_cancel_left]
    simpa only [sub_zero] using (hfull_lim.sub h0).congr' hrew.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    Metric.tendsto_nhds]
  intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (1 / δ))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt (hN₀.trans_le (Nat.cast_le.mpr hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt_δ : (N : ℝ)⁻¹ < δ := by
    have h1 := (le_max_right _ _).trans_lt (hN₀.trans_le (Nat.cast_le.mpr hN))
    rwa [one_div, inv_lt_comm₀ hδ_pos hNpos] at h1
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f volume a b :=
    fun {a b} ha hab hb ↦
      (hf.mono (Set.uIcc_subset_Icc ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)).intervalIntegrable
  let subI : ℕ → ℝ := fun l ↦ ∫ u in ((l : ℝ) / N)..(((l + 1 : ℕ) : ℝ) / N), f u
  have hsplit : ∀ k ≤ N, ∫ u in (0 : ℝ)..((k : ℝ) / N), f u = ∑ l ∈ Finset.range k, subI l := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (by positivity) ((div_le_one hNpos).mpr (Nat.cast_le.mpr (by omega))))
        (hint_sub (by positivity) (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
          hNpos.le) ((div_le_one hNpos).mpr (Nat.cast_le.mpr hk)))]
  have hfull := hsplit N le_rfl; rw [div_self hNpos.ne'] at hfull
  rw [Real.dist_eq, ← Real.norm_eq_abs, hfull, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ (ε / 2) * (N : ℝ)⁻¹) fun l hl ↦ ?_)).trans_lt ?_
  · have hln : l < N := Finset.mem_range.mp hl
    have hab : ((l : ℝ) / (N : ℝ)) ≤ (((l + 1 : ℕ) : ℝ) / (N : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hNpos.le
    have hdiff_ab : (((l + 1 : ℕ) : ℝ) / (N : ℝ)) - ((l : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
      push_cast; field_simp [hNpos.ne']; ring
    dsimp only [subI]
    rw [← show ∫ _ in ((l : ℝ) / N)..(((l + 1 : ℕ) : ℝ) / N), f ((l : ℝ) / N) =
          (N : ℝ)⁻¹ * f ((l : ℝ) / N) by
          rw [intervalIntegral.integral_const, hdiff_ab, smul_eq_mul],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub (by positivity) hab
          ((div_le_one hNpos).mpr (Nat.cast_le.mpr (by omega))))]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun u hu ↦ by
      rw [Set.uIoc_of_le hab] at hu; rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ ((l : ℝ) / N) ⟨by positivity, (div_le_one hNpos).mpr (Nat.cast_le.mpr hln.le)⟩
        u ⟨(by positivity : (0 : ℝ) ≤ (l : ℝ) / N).trans hu.1.le,
          hu.2.trans ((div_le_one hNpos).mpr (Nat.cast_le.mpr (by omega)))⟩ ?_).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2, hdiff_ab]
    rwa [hdiff_ab, abs_of_pos (inv_pos.mpr hNpos)] at hbd
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_comm ↑N ((ε / 2) * (↑N)⁻¹), mul_assoc, inv_mul_cancel₀ hNpos.ne', mul_one]
    exact half_lt_self hε

private lemma limiting_phi_var_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < ∫ u in Set.Ioo (0 : ℝ) 1,
      (u * (-Real.log u) ^ γ - ∫ v in Set.Ioo (0 : ℝ) 1, v * (-Real.log v) ^ γ) ^ 2 := by
  let φ : ℝ → ℝ := fun u ↦ u * (-Real.log u) ^ γ; let μ_φ : ℝ := ∫ v in Set.Ioo (0 : ℝ) 1, φ v
  have hcont : ContinuousOn φ (Set.Icc 0 1) := InformationTheory.continuousOn_mul_neg_log_rpow hγ
  have hint_g : IntegrableOn (fun u ↦ (φ u - μ_φ) ^ 2) (Set.Ioo 0 1) :=
    ((hcont.sub continuousOn_const).pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hφ_half : 0 < φ (1 / 2) := by
    have : 0 < -Real.log (1 / 2) := by
      rw [one_div, Real.log_inv, neg_neg]; exact Real.log_pos one_lt_two
    dsimp only [φ]; positivity
  have hlim1 : Tendsto φ (𝓝[<] 1) (𝓝 0) := by
    rw [← show φ 1 = 0 by simp [φ, Real.zero_rpow hγ.ne']]
    exact (hcont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))
  obtain ⟨u₀, hu₀_lt, hu₀_mem⟩ :=
    ((hlim1.eventually (gt_mem_nhds hφ_half)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ : ∃ u ∈ Set.Ioo (0 : ℝ) 1, (φ u - μ_φ) ^ 2 ≠ 0 := by
    by_cases h1 : φ (1 / 2) = μ_φ
    · exact ⟨u₀, hu₀_mem,
        pow_ne_zero 2 (sub_ne_zero.mpr (by rw [← h1]; exact (ne_of_gt hu₀_lt).symm))⟩
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, pow_ne_zero 2 (sub_ne_zero.mpr h1)⟩
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u ↦ sq_nonneg _) hint_g).mpr ?_
  have hg_cont : ContinuousAt (fun u ↦ (φ u - μ_φ) ^ 2) u₁ :=
    ((hcont.continuousAt (Icc_mem_nhds hu₁_mem.1 hu₁_mem.2)).sub continuousAt_const).pow 2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((hg_cont.eventually (lt_mem_nhds (lt_of_le_of_ne (sq_nonneg _) hu₁_ne.symm))).and
      (Ioo_mem_nhds hu₁_mem.1 hu₁_mem.2))
  have hg_meas : Measurable (fun u ↦ (φ u - μ_φ) ^ 2) := by
    dsimp only [φ]; exact ((measurable_id.mul ((Real.measurable_log.neg).pow_const γ)).sub
      measurable_const).pow_const 2
  rw [Measure.restrict_apply (hg_meas.stronglyMeasurable.measurableSet_support)]
  exact (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith) :
    0 < volume (Metric.ball u₁ r)).trans_le (measure_mono fun u hu ↦
      ⟨Function.mem_support.mpr (ne_of_gt (hr_sub hu).1), (hr_sub hu).2⟩)

private def generalPdfSpacingCoef (γ : ℝ) (n l : ℕ) : ℝ :=
  (Real.Gamma (γ + 1))⁻¹ * (((l : ℝ) / ((n + 2 : ℕ) : ℝ)) *
    (-Real.log ((l : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ γ)

private def generalPdfCenteredVec (γ : ℝ) (n : ℕ) (i : Fin (n + 3)) : ℝ :=
  if (i : ℕ) = 0 then 0 else if (i : ℕ) = n + 2 then 0 else generalPdfSpacingCoef γ n (i : ℕ)

private def generalPdfVarianceSum (γ : ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin (n + 3), (generalPdfCenteredVec γ n i - generalPdfEmpiricalMean γ n) ^ 2

private lemma sum_generalPdfCenteredVec_fun (γ : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin (n + 3), generalPdfCenteredVec γ n i * f (i : ℕ) =
      ∑ l ∈ Finset.Ico 1 (n + 2), generalPdfSpacingCoef γ n l * f l := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [generalPdfCenteredVec, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ,
    Fin.val_castSucc, Fin.succ_last, Nat.succ_eq_add_one, Fin.val_last, ↓reduceIte,
    zero_mul, zero_add]
  rw [ite_eq_right (by omega : n + 1 + 1 ≠ 0), zero_mul, add_zero,
    Fin.sum_univ_eq_sum_range (fun j ↦ (if j + 1 = 0 then 0
      else if j + 1 = n + 2 then 0 else generalPdfSpacingCoef γ n (j + 1)) * f (j + 1)) (n + 1),
    sum_Ico_one_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right (by omega), ite_eq_right (by have := Finset.mem_range.mp hj; omega)]

private lemma sum_generalPdfCenteredVec_eq (γ : ℝ) (n : ℕ) :
    ∑ i : Fin (n + 3), generalPdfCenteredVec γ n i =
      ∑ l ∈ Finset.Ico 1 (n + 2), generalPdfSpacingCoef γ n l := by
  simpa only [mul_one] using sum_generalPdfCenteredVec_fun γ n (fun _ ↦ (1 : ℝ))

private lemma sum_sq_generalPdfCenteredVec_eq (γ : ℝ) (n : ℕ) :
    ∑ i : Fin (n + 3), (generalPdfCenteredVec γ n i) ^ 2 =
      ∑ l ∈ Finset.Ico 1 (n + 2), (generalPdfSpacingCoef γ n l) ^ 2 := by
  simp_rw [show ∀ i : Fin (n + 3), (generalPdfCenteredVec γ n i) ^ 2 =
    generalPdfCenteredVec γ n i * generalPdfSpacingCoef γ n (i : ℕ) from
    fun i ↦ by dsimp only [generalPdfCenteredVec]; split_ifs <;> ring]
  exact (sum_generalPdfCenteredVec_fun γ n (generalPdfSpacingCoef γ n)).trans
    (Finset.sum_congr rfl fun l _ ↦ (sq _).symm)

private lemma generalPdfEmpiricalMean_eq_avg (γ : ℝ) (n : ℕ) :
    generalPdfEmpiricalMean γ n =
      ((n + 3 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 3), generalPdfCenteredVec γ n i := by
  rw [sum_generalPdfCenteredVec_eq]; dsimp only [generalPdfEmpiricalMean, generalPdfSpacingCoef]
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; ring

private lemma generalPdfVarianceSum_eq (γ : ℝ) (n : ℕ) :
    generalPdfVarianceSum γ n = ∑ l ∈ Finset.Ico 1 (n + 2), (generalPdfSpacingCoef γ n l) ^ 2 -
        ((n + 3 : ℕ) : ℝ)⁻¹ * (∑ l ∈ Finset.Ico 1 (n + 2), generalPdfSpacingCoef γ n l) ^ 2 := by
  dsimp only [generalPdfVarianceSum]; simp_rw [show ∀ i : Fin (n + 3),
      (generalPdfCenteredVec γ n i - generalPdfEmpiricalMean γ n) ^ 2 =
      (generalPdfCenteredVec γ n i) ^ 2 - 2 * generalPdfEmpiricalMean γ n *
        generalPdfCenteredVec γ n i + (generalPdfEmpiricalMean γ n) ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_sq_generalPdfCenteredVec_eq, sum_generalPdfCenteredVec_eq,
    generalPdfEmpiricalMean_eq_avg, sum_generalPdfCenteredVec_eq]
  field_simp [(by positivity : ((n + 3 : ℕ) : ℝ) ≠ 0)]; ring

private lemma generalPdfEmpiricalVar_eq_div (γ : ℝ) (n : ℕ) :
    generalPdfEmpiricalVar γ n =
      generalPdfVarianceSum γ n / (((n + 3 : ℕ) : ℝ) * ((n + 4 : ℕ) : ℝ)) := by
  rw [generalPdfVarianceSum_eq]
  dsimp only [generalPdfEmpiricalVar, generalPdfSpacingCoef]; simp_rw [mul_pow, ← Finset.mul_sum]
  push_cast
  field_simp [(by positivity : ((n + 3 : ℕ) : ℝ) ≠ 0), (by positivity : ((n + 4 : ℕ) : ℝ) ≠ 0)]
  ring

private lemma tendsto_generalPdfVarianceSum_div (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ generalPdfVarianceSum γ n / ((n + 2 : ℕ) : ℝ))
      atTop (𝓝 (((Real.Gamma (γ + 1))⁻¹) ^ 2 * ∫ u in Set.Ioo (0 : ℝ) 1,
          (u * (-Real.log u) ^ γ - ∫ v in Set.Ioo (0 : ℝ) 1, v * (-Real.log v) ^ γ) ^ 2)) := by
  let φ : ℝ → ℝ := fun u ↦ u * (-Real.log u) ^ γ; let μ_φ : ℝ := ∫ v in Set.Ioo (0 : ℝ) 1, φ v
  have hcont1 : ContinuousOn φ (Set.Icc 0 1) := InformationTheory.continuousOn_mul_neg_log_rpow hγ
  have hlim1 := (tendsto_riemannSum_Ioo_zero_one hcont1).comp (tendsto_add_atTop_nat 2)
  have hlim2 := (tendsto_riemannSum_Ioo_zero_one (hcont1.pow 2)).comp (tendsto_add_atTop_nat 2)
  have hrew : (fun n : ℕ ↦ generalPdfVarianceSum γ n / ((n + 2 : ℕ) : ℝ)) =
      fun n : ℕ ↦ ((Real.Gamma (γ + 1))⁻¹) ^ 2 *
        (((n + 2 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico 1 (n + 2), φ ((l : ℝ) / (n + 2 : ℕ)) ^ 2 -
          (((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) *
            (((n + 2 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.Ico 1 (n + 2), φ ((l : ℝ) / (n + 2 : ℕ))) ^ 2) := by
    ext n; rw [generalPdfVarianceSum_eq]; dsimp only [generalPdfSpacingCoef, φ]
    simp_rw [mul_pow, ← Finset.mul_sum]; field_simp [(by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0),
      (by positivity : ((n + 3 : ℕ) : ℝ) ≠ 0)]
  rw [hrew]; have hint_expand : ∫ u in Set.Ioo (0 : ℝ) 1, (φ u - μ_φ) ^ 2 =
      (∫ u in Set.Ioo (0 : ℝ) 1, φ u ^ 2) - 1 * μ_φ ^ 2 := by
    have hint2 : IntegrableOn (fun u ↦ φ u ^ 2) (Set.Ioo 0 1) :=
      (hcont1.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint1 : IntegrableOn φ (Set.Ioo 0 1) :=
      hcont1.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    change ∫ u in Set.Ioo (0 : ℝ) 1, (φ u - μ_φ) ^ 2 = _
    rw [show (fun u : ℝ ↦ (φ u - μ_φ) ^ 2) =
          ((fun u ↦ φ u ^ 2) - (fun u ↦ 2 * μ_φ * φ u)) + fun _ ↦ μ_φ ^ 2 from
        funext fun u ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring]
    erw [integral_add (hint2.sub (hint1.const_mul (2 * μ_φ)))
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      integral_sub hint2 (hint1.const_mul (2 * μ_φ)), integral_const_mul, setIntegral_const]
    simp only [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      smul_eq_mul, μ_φ]; ring
  rw [hint_expand]; exact ((hlim2.sub ((tendsto_nat_add_div_add 2 3).mul (hlim1.pow 2))).const_mul
    (((Real.Gamma (γ + 1))⁻¹) ^ 2))

private lemma generalPdf_wfCumPastEntropy_eq_spacing_sum (μ : Measure ℝ)
    {k : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hk_int : ∀ u v : ℝ, u ≤ v →
      IntegrableOn k (Set.Ioo u v) ∧ ∫ t in Set.Ioo u v, k t = cdf μ v - cdf μ u)
    (n : ℕ) (x : Fin (n + 2) → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (wfCumPastEntropy (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) k γ ⊤ -
        generalPdfEmpiricalMean γ n) / √(generalPdfEmpiricalVar γ n) =
    (∑ j : Fin (n + 1), generalPdfSpacingCoef γ n ((j : ℕ) + 1) *
        spacingLinEquiv (n + 2) (fun i ↦ TauCeti.orderStatistic i (fun m ↦ cdf μ (x m)))
          (Fin.succ j) - generalPdfEmpiricalMean γ n) /
      √(generalPdfEmpiricalVar γ n) := by
  let N : ℕ := n + 2
  have hemp := InformationTheory.weightedFracCumPastEntropy_empiricalCdfOfFintype_eq
    x hx (s := ⊤) (fun _ ↦ le_top) hγ fun l hl ↦ by
      have hl1 := (Finset.mem_Ico.mp hl).1; have hln := (Finset.mem_Ico.mp hl).2
      exact (hk_int _ _ (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega)))).1
  rw [wfCumPastEntropy_def, ← InformationTheory.weightedFracCumPastEntropy_def, hemp,
    Finset.mul_sum]
  congr 2; refine Finset.sum_bij (fun (l : {l : ℕ // l ∈ Finset.Ico 1 N}) _ ↦
      (⟨l.1 - 1, by have := Finset.mem_Ico.mp l.2; omega⟩ : Fin (n + 1)))
    (fun _ _ ↦ Finset.mem_univ _) (fun l₁ _ l₂ _ h ↦ by
      have := (Finset.mem_Ico.mp l₁.2).1; have := (Finset.mem_Ico.mp l₂.2).1
      exact Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun j _ ↦ ⟨⟨(j : ℕ) + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_attach _ _, Fin.ext (by dsimp)⟩) fun l _ ↦ ?_
  have hl1 := (Finset.mem_Ico.mp l.2).1; have hln := (Finset.mem_Ico.mp l.2).2
  set idx0 : Fin N := ⟨l.1 - 1, by omega⟩; set idx1 : Fin N := ⟨l.1, hln⟩
  rw [(hk_int (x (Tuple.sort x idx0)) (x (Tuple.sort x idx1))
    (Tuple.monotone_sort x (Fin.mk_le_mk.mpr (by omega)))).2]
  have hos : ∀ idx : Fin N,
      cdf μ (x (Tuple.sort x idx)) = TauCeti.orderStatistic idx (fun m ↦ cdf μ (x m)) :=
    fun idx ↦ by rw [← TauCeti.orderStatistic_def idx x]; exact
      (TauCeti.orderStatistic_comp_of_monotone (cdf μ) (monotone_cdf μ) idx x).symm
  rw [hos idx0, hos idx1]; dsimp only [idx0, idx1, generalPdfSpacingCoef]
  rw [show (⟨l.1, hln⟩ : Fin N) = ⟨(l.1 - 1) + 1, by omega⟩ from Fin.ext (by simp; omega)]
  change _ = _ * (spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i (fun m ↦ cdf μ (x m)))
    ⟨(l.1 - 1) + 1, by omega⟩)
  rw [spacingLinEquiv_apply_succ]; simp only [Nat.sub_add_cancel hl1]
  dsimp only [N]; push_cast; ring

/-- Exact horizon-`⊤` expectation identity bridging `∫ empiricalWfCumPastEntropy ∂P` on `(0, ∞)`
to `generalPdfEmpiricalMean γ n` under the assumptions of Theorem 3.3 (`manuscript.tex:733,751`). -/
theorem theorem_3_3_general_pdf_mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {k : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hindep : iIndepFun T P) (hident : ∀ j, IdentDistrib (T j) (T 0) P P)
    (hmeas : ∀ j, Measurable (T j)) (hsupp : (P.map (T 0)) (Set.Iic 0) = 0)
    (hcont : Continuous (cdf (P.map (T 0))))
    (hk_int : ∀ u v : ℝ, u ≤ v → IntegrableOn k (Set.Ioo u v) ∧
        ∫ t in Set.Ioo u v, k t = cdf (P.map (T 0)) v - cdf (P.map (T 0)) u)
    (n : ℕ) :
    ∫ ω, empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω) k γ ⊤ ∂P =
      generalPdfEmpiricalMean γ n := by
  let μ : Measure ℝ := P.map (T 0)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  have hlaw_T : HasLaw (fun ω (i : Fin (n + 2)) ↦ T i ω)
      (Measure.pi fun _ : Fin (n + 2) ↦ μ) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦
      ⟨(hmeas (i : ℕ)).aemeasurable, (hident (i : ℕ)).map_eq⟩
  let f : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ empiricalWfCumPastEntropy x k γ ⊤
  let g : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ (Real.Gamma (γ + 1))⁻¹ *
    ∑ l ∈ Finset.Ico 1 (n + 2), (((l : ℝ) / ((n + 2 : ℕ) : ℝ)) *
      (-Real.log ((l : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ γ) *
      (if hln : l < n + 2 then
        TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ cdf μ (x i)) -
          TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ cdf μ (x i))
      else 0)
  have hg_meas : Measurable g := Measurable.const_mul (Finset.measurable_sum _ fun l _ ↦
    Measurable.const_mul (by
      by_cases hln : l < n + 2
      · simp only [hln, ↓reduceDIte]
        have hc : Measurable (fun (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) ↦ cdf μ (x i)) :=
          Measurable.of_eval fun i ↦ (monotone_cdf μ).measurable.comp (measurable_pi_apply i)
        exact ((TauCeti.measurable_orderStatistic _).comp hc).sub
          ((TauCeti.measurable_orderStatistic _).comp hc)
      · simp [hln]) _) _
  have hae : f =ᵐ[Measure.pi fun _ : Fin (n + 2) ↦ μ] g :=
    example3_3_ae_expansion hsupp hk_int hγ
  have hf_aem : AEMeasurable f (Measure.pi fun _ : Fin (n + 2) ↦ μ) :=
    hg_meas.aemeasurable.congr hae.symm
  change ∫ ω, (f ∘ fun ω (i : Fin (n + 2)) ↦ T i ω) ω ∂P = _
  rw [hlaw_T.integral_comp hf_aem.aestronglyMeasurable,
    example3_3_general_pdf_mean hsupp hcont hk_int hγ]
  dsimp only [generalPdfEmpiricalMean]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; push_cast; ring

/-- Exact horizon-`⊤` variance identity bridging `Var[empiricalWfCumPastEntropy; P]` on `(0, ∞)`
to the covariance-repaired `generalPdfEmpiricalVar γ n` under the assumptions of Theorem 3.3
(`manuscript.tex:737,751`). -/
theorem theorem_3_3_general_pdf_var_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {k : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hindep : iIndepFun T P) (hident : ∀ j, IdentDistrib (T j) (T 0) P P)
    (hmeas : ∀ j, Measurable (T j)) (hsupp : (P.map (T 0)) (Set.Iic 0) = 0)
    (hcont : Continuous (cdf (P.map (T 0))))
    (hk_int : ∀ u v : ℝ, u ≤ v → IntegrableOn k (Set.Ioo u v) ∧
        ∫ t in Set.Ioo u v, k t = cdf (P.map (T 0)) v - cdf (P.map (T 0)) u)
    (n : ℕ) :
    Var[fun ω ↦ empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω) k γ ⊤; P] =
      generalPdfEmpiricalVar γ n := by
  let μ : Measure ℝ := P.map (T 0)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  have hlaw_T : HasLaw (fun ω (i : Fin (n + 2)) ↦ T i ω)
      (Measure.pi fun _ : Fin (n + 2) ↦ μ) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦
      ⟨(hmeas (i : ℕ)).aemeasurable, (hident (i : ℕ)).map_eq⟩
  let f : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ empiricalWfCumPastEntropy x k γ ⊤
  let g : (Fin (n + 2) → ℝ) → ℝ := fun x ↦ (Real.Gamma (γ + 1))⁻¹ *
    ∑ l ∈ Finset.Ico 1 (n + 2), (((l : ℝ) / ((n + 2 : ℕ) : ℝ)) *
      (-Real.log ((l : ℝ) / ((n + 2 : ℕ) : ℝ))) ^ γ) *
      (if hln : l < n + 2 then
        TauCeti.orderStatistic ⟨l, hln⟩ (fun i ↦ cdf μ (x i)) -
          TauCeti.orderStatistic ⟨l - 1, by omega⟩ (fun i ↦ cdf μ (x i))
      else 0)
  have hg_meas : Measurable g := Measurable.const_mul (Finset.measurable_sum _ fun l _ ↦
    Measurable.const_mul (by
      by_cases hln : l < n + 2
      · simp only [hln, ↓reduceDIte]
        have hc : Measurable (fun (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) ↦ cdf μ (x i)) :=
          Measurable.of_eval fun i ↦ (monotone_cdf μ).measurable.comp (measurable_pi_apply i)
        exact ((TauCeti.measurable_orderStatistic _).comp hc).sub
          ((TauCeti.measurable_orderStatistic _).comp hc)
      · simp [hln]) _) _
  have hae : f =ᵐ[Measure.pi fun _ : Fin (n + 2) ↦ μ] g :=
    example3_3_ae_expansion hsupp hk_int hγ
  have hf_aem : AEMeasurable f (Measure.pi fun _ : Fin (n + 2) ↦ μ) :=
    hg_meas.aemeasurable.congr hae.symm
  change Var[f ∘ fun ω (i : Fin (n + 2)) ↦ T i ω; P] = _
  rw [← variance_map (hlaw_T.map_eq.symm ▸ hf_aem) hlaw_T.aemeasurable, hlaw_T.map_eq,
    example3_3_general_pdf_variance_repaired hsupp hcont hk_int hγ]
  let N : ℕ := n + 2
  let s : Finset ℕ := Finset.Ico 1 N
  let a : ℕ → ℝ := fun l ↦ ((l : ℝ) / (N : ℝ)) * (-Real.log ((l : ℝ) / (N : ℝ))) ^ γ
  have hdiag : ∑ l ∈ s, ((N : ℝ) / ((1 + (N : ℝ)) ^ 2 * (2 + (N : ℝ)))) *
        ((l : ℝ) / (N : ℝ)) ^ 2 * (-Real.log ((l : ℝ) / (N : ℝ))) ^ (2 * γ) =
      (((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 2))⁻¹ * ((N : ℝ) * ∑ l ∈ s, a l ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← rpow_two_mul_gamma_eq (n := N) (Finset.mem_Ico.mp hl).2 γ]
    dsimp only [a]; rw [mul_pow]; ring
  have hdouble : ∑ l₁ ∈ s, ∑ l₂ ∈ s.erase l₁,
        (-1 / ((1 + (N : ℝ)) ^ 2 * (2 + (N : ℝ)))) * a l₁ * a l₂ =
      (((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 2))⁻¹ * (∑ l ∈ s, a l ^ 2 - (∑ l ∈ s, a l) ^ 2) := by
    have hsum_er : ∑ l₁ ∈ s, a l₁ * (∑ l₂ ∈ s.erase l₁, a l₂) =
        (∑ l ∈ s, a l) ^ 2 - ∑ l ∈ s, a l ^ 2 := by
      have h1 : ∀ l₁ ∈ s, a l₁ * (∑ l₂ ∈ s.erase l₁, a l₂) =
          a l₁ * (∑ l₂ ∈ s, a l₂) - a l₁ ^ 2 := fun l₁ hl₁ ↦ by
        rw [← Finset.add_sum_erase s a hl₁]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hsum_er]; ring
  change ((Real.Gamma (γ + 1))⁻¹) ^ 2 * ((∑ l ∈ s, ((N : ℝ) / ((1 + (N : ℝ)) ^ 2 *
      (2 + (N : ℝ)))) * ((l : ℝ) / (N : ℝ)) ^ 2 * (-Real.log ((l : ℝ) / (N : ℝ))) ^ (2 * γ)) +
    ∑ l₁ ∈ s, ∑ l₂ ∈ s.erase l₁,
      (-1 / ((1 + (N : ℝ)) ^ 2 * (2 + (N : ℝ)))) * a l₁ * a l₂) = generalPdfEmpiricalVar γ n
  rw [hdiag, hdouble, ← mul_add]; dsimp only [generalPdfEmpiricalVar, N, s, a]
  congr 2; push_cast; ring

/-- **Theorem 3.3 (`manuscript.tex:750-756`)**: for an i.i.d. sample `T_0, T_1, ...` from a
nonnegative population with continuous CDF `K = cdf μ`, density `k` (`∫_{Ioo u v} k = K(v) - K(u)`),
weight `ψ(x) = k(x)`, and ANY `γ > 0`, the standardized empirical WFGCPE
`(CPE_γ^k(K̂_{n+2}) - generalPdfEmpiricalMean γ n) / √(generalPdfEmpiricalVar γ n)` converges in
distribution as `n → ∞` to the standard Gaussian law `𝒩(0, 1)`. -/
theorem theorem_3_3_general_pdf_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {k : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hindep : iIndepFun T P) (hident : ∀ j, IdentDistrib (T j) (T 0) P P)
    (hmeas : ∀ j, Measurable (T j)) (hsupp : (P.map (T 0)) (Set.Iic 0) = 0)
    (hcont : Continuous (cdf (P.map (T 0))))
    (hk_int : ∀ u v : ℝ, u ≤ v → IntegrableOn k (Set.Ioo u v) ∧
        ∫ t in Set.Ioo u v, k t = cdf (P.map (T 0)) v - cdf (P.map (T 0)) u) :
    TendstoInDistribution (fun n ω ↦ (wfCumPastEntropy
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) :
            Measure ℝ) k γ ⊤ - generalPdfEmpiricalMean γ n) /
          √(generalPdfEmpiricalVar γ n))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let μ : Measure ℝ := P.map (T 0)
  have hgam : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  have _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  set σ_lim := ((Real.Gamma (γ + 1))⁻¹) ^ 2 * ∫ u in Set.Ioo (0 : ℝ) 1,
      (u * (-Real.log u) ^ γ - ∫ v in Set.Ioo (0 : ℝ) 1, v * (-Real.log v) ^ γ) ^ 2
  have hlim_pos : 0 < σ_lim := mul_pos (sq_pos_of_pos (inv_pos.mpr hgam)) (limiting_phi_var_pos hγ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_generalPdfVarianceSum_div γ hγ).eventually (lt_mem_nhds (half_lt_self hlim_pos)))
  let B : ℕ → ℝ := generalPdfVarianceSum γ; let μ_n : ℕ → ℝ := generalPdfEmpiricalMean γ
  let a_n : (n : ℕ) → Fin (n + 3) → ℝ := generalPdfCenteredVec γ
  have hB_ge : ∀ n ≥ N₀, (σ_lim / 2) * ((n + 2 : ℕ) : ℝ) ≤ B n :=
    fun n hn ↦ ((lt_div_iff₀ (by positivity)).mp (hN₀ n hn)).le
  have hB_pos : ∀ n ≥ N₀, 0 < B n := fun n hn ↦ lt_of_lt_of_le (by positivity) (hB_ge n hn)
  have hvar_pos : ∀ n ≥ N₀, 0 < generalPdfEmpiricalVar γ n := fun n hn ↦ by
    rw [generalPdfEmpiricalVar_eq_div]; exact div_pos (hB_pos n hn) (by positivity)
  set M_w : ℝ := (Real.Gamma (γ + 1))⁻¹ * (γ / Real.exp 1) ^ γ; have hM_w : 0 < M_w := by positivity
  have ha_mem : ∀ n (i : Fin (n + 3)), a_n n i ∈ Set.Icc (0 : ℝ) M_w := fun n i ↦ by
    dsimp only [a_n, generalPdfCenteredVec]; split_ifs with hi0 hil
    · exact ⟨le_rfl, hM_w.le⟩
    · exact ⟨le_rfl, hM_w.le⟩
    · dsimp only [generalPdfSpacingCoef, M_w]
      have hu1 : (i : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
          ((Nat.cast_le (α := ℝ)).mpr (by have := i.isLt; omega))
      have hlog_nn : 0 ≤ -Real.log ((i : ℝ) / ((n + 2 : ℕ) : ℝ)) :=
        neg_nonneg.mpr (Real.log_nonpos (by positivity) hu1)
      exact ⟨by positivity, mul_le_mul_of_nonneg_left
        (InformationTheory.mul_neg_log_rpow_le_const (by positivity) hu1 hγ)
        (inv_nonneg.mpr hgam.le)⟩
  have habar_mem : ∀ n, μ_n n ∈ Set.Icc (0 : ℝ) M_w := fun n ↦ by
    dsimp only [μ_n]; rw [generalPdfEmpiricalMean_eq_avg]
    have hN3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨mul_nonneg (inv_nonneg.mpr hN3.le) (Finset.sum_nonneg fun i _ ↦ (ha_mem n i).1),
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (ha_mem n i).2)
        (inv_nonneg.mpr hN3.le)).trans_eq (by rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN3.ne'])⟩
  have hdiff_abs : ∀ n (i : Fin (n + 3)), |a_n n i - μ_n n| ≤ M_w := fun n i ↦
    abs_le.mpr ⟨by linarith [(ha_mem n i).1, (habar_mem n).2],
      by linarith [(ha_mem n i).2, (habar_mem n).1]⟩
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let μInf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let E : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hE_indep : iIndepFun E μInf :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hE_law : ∀ j : ℕ, HasLaw (E j) (expMeasure 1) μInf := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) j).hasLaw
  let Num : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ if 0 < B n then
    (∑ i : Fin (n + 3), (a_n n i - μ_n n) * (E (i : ℕ) ω - 1)) / √(B n) else 0
  let X_num : (n : ℕ) → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ if hj : j < n + 3 then
      if 0 < B n then ((a_n n ⟨j, hj⟩ - μ_n n) / √(B n)) * (E j ω - 1) else 0 else 0
  have hX_meas : ∀ n, ∀ j < n + 3, AEStronglyMeasurable (X_num n j) μInf := fun n j hj ↦ by
    simp only [X_num, hj, ↓reduceDIte]; split_ifs <;> fun_prop
  have hX_int : ∀ n, ∀ j < n + 3, Integrable (fun ω ↦ |X_num n j ω| ^ ((2 : ℝ) + 1)) μInf :=
    fun n j hj ↦ by
      simp only [X_num, hj, ↓reduceDIte]; split_ifs with hB
      · simpa only [inv_one] using integrable_abs_sub_inv_rpow_three_comp one_pos (hE_law j) _
      · simp [Real.zero_rpow (by norm_num : (2 : ℝ) + 1 ≠ 0)]
  have hX_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 3),
      ∫ ω, |X_num n j ω| ^ ((2 : ℝ) + 1) ∂μInf) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 28 * ((n + 3 : ℕ) : ℝ) * M_w ^ 3 /
        ((σ_lim / 2) * ((n + 2 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
      rw [show (fun n : ℕ ↦ 28 * ((n + 3 : ℕ) : ℝ) * M_w ^ 3 /
            ((σ_lim / 2) * ((n + 2 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) = fun n : ℕ ↦
          (28 * M_w ^ 3 / (σ_lim / 2) ^ ((3 : ℝ) / 2)) *
            (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) from by
        ext n; have hN2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        rw [Real.mul_rpow (by positivity) hN2.le, Real.rpow_neg hN2.le,
          show ((n + 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^
            (1 / 2 : ℝ) by rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hN2,
              Real.rpow_one]]
        field_simp [hN2.ne', (Real.rpow_pos_of_pos (by positivity : 0 < σ_lim / 2) _).ne',
          (Real.rpow_pos_of_pos hN2 _).ne']]
      simpa using ((tendsto_const_nhds.mul (tendsto_nat_add_div_add 3 2)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
    refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_ hdom
    filter_upwards [eventually_ge_atTop N₀] with n hn; have hB := hB_pos n hn
    have hsqrt_pos : 0 < √(B n) := Real.sqrt_pos.mpr hB
    refine (Finset.sum_le_sum (g := fun _ ↦ 28 * M_w ^ 3 /
        ((σ_lim / 2) * ((n + 2 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) fun j hj ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    have hjlt : j < n + 3 := Finset.mem_range.mp hj
    simp only [X_num, hjlt, ↓reduceDIte, ite_eq_left hB]
    have hmom := integral_abs_sub_inv_rpow_three_comp_le one_pos (hE_law j)
      ((a_n n ⟨j, hjlt⟩ - μ_n n) / √(B n)); rw [inv_one, mul_one] at hmom
    have hcj_le : |(a_n n ⟨j, hjlt⟩ - μ_n n) / √(B n)| ≤ M_w / √(B n) := by
      rw [abs_div, abs_of_pos hsqrt_pos]
      exact div_le_div_of_nonneg_right (hdiff_abs n _) hsqrt_pos.le
    exact hmom.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcj_le 3)
      (by positivity)).trans ((by
        rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((B n) ^ (1 / 2 : ℝ)) 3,
          ← Real.rpow_mul hB.le, show (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 2 by norm_num]; ring :
        28 * (M_w / √(B n)) ^ 3 = 28 * M_w ^ 3 / (B n) ^ ((3 : ℝ) / 2)).trans_le
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 28 * M_w ^ 3)
          (Real.rpow_pos_of_pos (by positivity : 0 < (σ_lim / 2) * ((n + 2 : ℕ) : ℝ))
            ((3 : ℝ) / 2))
          (Real.rpow_le_rpow (by positivity : 0 ≤ (σ_lim / 2) * ((n + 2 : ℕ) : ℝ))
            (hB_ge n hn) (by norm_num)))))
  have hX_indep : ∀ n, iIndepFun ((Finset.range (n + 3)).restrict (X_num n)) μInf := fun n ↦
    ((hE_indep.precomp Subtype.val_injective).comp (fun (i : Finset.range (n + 3)) x ↦
      if 0 < B n then ((a_n n ⟨i.1, Finset.mem_range.mp i.2⟩ - μ_n n) / √(B n)) * (x - 1) else 0)
      (fun _ ↦ by fun_prop)).congr fun i ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [Finset.restrict, Function.comp_apply, X_num]
        simp only [Finset.mem_range.mp i.2, ↓reduceDIte]
  have hX_mean : ∀ n, ∀ j < n + 3, ∫ ω, X_num n j ω ∂μInf = 0 := fun n j hj ↦ by
    simp only [X_num, hj, ↓reduceDIte]; split_ifs with hB
    · simpa only [inv_one] using integral_sub_inv_comp_eq_zero one_pos (hE_law j) _
    · exact integral_zero _ _
  have hX_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 3), ∫ ω, X_num n j ω ^ 2 ∂μInf)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop N₀] with n hn
    have hB := hB_pos n hn
    have hterm : ∀ j ∈ Finset.range (n + 3), ∫ ω, X_num n j ω ^ 2 ∂μInf = (if hj : j < n + 3 then
          (a_n n ⟨j, hj⟩ - μ_n n) ^ 2 else 0) / B n := fun j hj ↦ by
      have hjlt : j < n + 3 := Finset.mem_range.mp hj
      simp only [X_num, hjlt, ↓reduceDIte, ite_eq_left hB]
      have h := integral_sq_sub_inv_comp_eq one_pos (hE_law j) ((a_n n ⟨j, hjlt⟩ - μ_n n) / √(B n))
      rwa [inv_one, one_pow, inv_one, mul_one, div_pow, Real.sq_sqrt hB.le] at h
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Fin.sum_univ_eq_sum_range
        (fun j ↦ (if hj : j < n + 3 then
          (generalPdfCenteredVec γ n ⟨j, hj⟩ - generalPdfEmpiricalMean γ n) ^ 2 else 0)) (n + 3),
      show (∑ i : Fin (n + 3), (if hj : (i : ℕ) < n + 3 then
          (generalPdfCenteredVec γ n ⟨i, hj⟩ - generalPdfEmpiricalMean γ n) ^ 2 else 0)) =
        generalPdfVarianceSum γ n from (Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]).trans rfl,
      div_self hB.ne', NNReal.coe_one]
  have hnum_clt_raw := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov zero_lt_one
    hX_meas hX_int hX_lyap hX_indep hX_mean hX_var (HasLaw.id (μ := gaussianReal 0 1))
  have hnum_eq : (fun n ω ↦ ∑ j ∈ Finset.range (n + 3), X_num n j ω) = Num := by
    ext n ω; dsimp only [Num, X_num]; split_ifs with hB
    · rw [Finset.sum_fin_eq_sum_range, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj, mul_div_right_comm]
    · simp
  rw [hnum_eq] at hnum_clt_raw
  let scale_n : ℕ → ℝ := fun n ↦ if 0 < B n then
    ((n + 3 : ℕ) : ℝ) * √(generalPdfEmpiricalVar γ n / B n) else 1
  have hscale_lim : Tendsto scale_n atTop (𝓝 1) := by
    refine (by simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp (tendsto_nat_add_div_add 3 4) :
        Tendsto (fun n : ℕ ↦ √(((n + 3 : ℕ) : ℝ) / ((n + 4 : ℕ) : ℝ))) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn; have hB := hB_pos n hn; dsimp only [scale_n]
    have hN3_pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    rw [ite_eq_left hB, generalPdfEmpiricalVar_eq_div, div_div_cancel_left₀ hB.ne',
      Real.sqrt_div hN3_pos.le, Real.sqrt_inv, Real.sqrt_mul hN3_pos.le]
    field_simp [(Real.sqrt_pos.mpr hN3_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((n + 4 : ℕ) : ℝ))).ne']
    rw [Real.sq_sqrt hN3_pos.le]
  let Den : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦
    (((n + 3 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 3), E i ω) * scale_n n
  have hslln := ProbabilityTheory.strong_law_ae E ((hE_law 0).integrable (by
      convert TauCeti.Probability.integrable_pow_expMeasure one_pos 1 using 1; ext x; simp))
    (fun _ _ h ↦ hE_indep.indepFun h) fun j ↦ ⟨(measurable_pi_apply j).aemeasurable,
      (measurable_pi_apply 0).aemeasurable, (hE_law j).map_eq.trans (hE_law 0).map_eq.symm⟩
  have hden_aestr : ∀ n, AEStronglyMeasurable (Den n) μInf := fun _ ↦ by fun_prop
  have hden_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μInf.real {ω | ε ≤ |Den n ω - 1|})
      atTop (𝓝 0) := fun ε hε ↦ by
    have hden_ae : ∀ᵐ ω ∂μInf, Tendsto (fun n ↦ Den n ω) atTop (𝓝 1) := by
      filter_upwards [hslln] with ω hω
      rw [show ∫ x, E 0 x ∂μInf = 1 by rw [(hE_law 0).integral_eq,
        TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]] at hω
      simpa only [Den, Function.comp_def, smul_eq_mul, mul_one] using
        (hω.comp (tendsto_add_atTop_nat 3)).mul hscale_lim
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        ((tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_ae hden_aestr hden_ae)) ε hε)
  have h1_nn : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
  have hquot_clt := ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std zero_lt_one
    hnum_clt_raw (h1_nn.symm ▸ HasLaw.id (μ := gaussianReal 0 1))
    (HasLaw.id (μ := gaussianReal 0 1)) (fun n ↦ (hden_aestr n).aemeasurable) hden_prob
  have hae_nonneg : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ i : Fin (n + 2), 0 ≤ T (i : ℕ) ω := fun n ↦
    (ae_all_iff.mpr fun i ↦ by
      rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_)
        (by rw [← Measure.map_apply (hmeas (i : ℕ)) measurableSet_Iic,
          (hident (i : ℕ)).map_eq]; exact hsupp)
      change ¬ 0 ≤ T (i : ℕ) ω at hω; push Not at hω
      exact Set.mem_preimage.mpr (Set.mem_Iic.mpr hω.le))
  have hsp_meas : ∀ n : ℕ, Measurable (fun ω (j : Fin (n + 2)) ↦ spacingLinEquiv (n + 2)
        (fun i ↦ TauCeti.orderStatistic i (fun m ↦ cdf μ (T (m : ℕ) ω))) j) := fun n ↦
    (measurable_spacingLinEquiv (n + 2)).comp (by fun_prop)
  let phi_quot : (n : ℕ) → (Fin (n + 2) → ℝ) → ℝ := fun n w ↦
    (∑ j : Fin (n + 1), generalPdfSpacingCoef γ n ((j : ℕ) + 1) * w (Fin.succ j) - μ_n n) /
      √(generalPdfEmpiricalVar γ n)
  have hphi_meas : ∀ n, Measurable (phi_quot n) := fun n ↦ by dsimp only [phi_quot]; fun_prop
  let f_emp : ℕ → Ω → ℝ := fun n ω ↦ (wfCumPastEntropy
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 2) ↦ T i ω) : Measure ℝ)
    k γ ⊤ - μ_n n) / √(generalPdfEmpiricalVar γ n)
  change TendstoInDistribution f_emp atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)
  have hrep : ∀ n ≥ N₀, ∃ (G_n : Ω → ℝ), AEMeasurable G_n P ∧ f_emp n =ᵐ[P] G_n ∧
      P.map G_n = μInf.map (fun ω ↦ Num n ω / Den n ω) := by
    intro n hn; let N : ℕ := n + 2; have hB := hB_pos n hn; have hV := hvar_pos n hn
    let U_fin : Fin N → Ω → ℝ := fun i ω ↦ cdf μ (T (i : ℕ) ω)
    have hU_indep : iIndepFun U_fin P := (hindep.precomp (Fin.val_injective (n := N))).comp
        (fun _ ↦ cdf μ) (fun _ ↦ (monotone_cdf μ).measurable)
    have hU_law : ∀ i : Fin N, HasLaw (U_fin i) (TauCeti.Probability.uniformMeasure 0 1) P :=
      fun i ↦ ⟨(monotone_cdf μ).measurable.aemeasurable.comp_aemeasurable
        (hmeas (i : ℕ)).aemeasurable, by
          change P.map (cdf μ ∘ T (i : ℕ)) = _
          rw [← Measure.map_map (monotone_cdf μ).measurable (hmeas (i : ℕ)),
            (hident (i : ℕ)).map_eq, Measure.cdf_map_eq_volume_restrict μ,
            TauCeti.Probability.uniformMeasure_eq_smul]
          norm_num; exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm⟩
    have hU_sp : P.map (fun ω (j : Fin N) ↦
          spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i (fun m ↦ U_fin m ω)) j) =
        (Measure.pi fun _ : Fin (n + 3) ↦ expMeasure 1).map
          (fun z (j : Fin N) ↦ z (Fin.castSucc j) / ∑ i : Fin (n + 3), z i) := by
      have hsp_m : Measurable (fun (x : Fin N → ℝ) (j : Fin N) ↦
          spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i x) j) :=
        (measurable_spacingLinEquiv N).comp (by fun_prop)
      change P.map ((fun (x : Fin N → ℝ) (j : Fin N) ↦
          spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i x) j) ∘ (fun ω m ↦ U_fin m ω)) = _
      rw [← Measure.map_map hsp_m (by fun_prop), (hU_indep.hasLaw_pi hU_law).map_eq]
      exact hasLaw_uniform_spacings_eq_dirichlet n
    refine ⟨phi_quot n ∘ (fun ω (j : Fin N) ↦
        spacingLinEquiv N (fun i ↦ TauCeti.orderStatistic i (fun m ↦ U_fin m ω)) j),
      ((hphi_meas n).comp (hsp_meas n)).aemeasurable, (hae_nonneg n).mono fun ω hω ↦
        generalPdf_wfCumPastEntropy_eq_spacing_sum μ hγ hk_int n (fun i ↦ T (i : ℕ) ω) hω, ?_⟩
    rw [← Measure.map_map (hphi_meas n) (hsp_meas n), hU_sp,
      Measure.map_map (hphi_meas n) (by fun_prop)]
    have hE_pi : HasLaw (fun ω (i : Fin (n + 3)) ↦ E (i : ℕ) ω)
        (Measure.pi fun _ : Fin (n + 3) ↦ expMeasure 1) μInf :=
      (hE_indep.precomp Fin.val_injective).hasLaw_pi (fun i ↦ hE_law (i : ℕ))
    rw [← hE_pi.map_eq, Measure.map_map ((hphi_meas n).comp (by fun_prop)) (by fun_prop)]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.mpr fun i : Fin (n + 3) ↦ ((hE_law (i : ℕ)).ae_iff
      measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_expMeasure 1)] with ω hω
    have hsum_pos : 0 < ∑ i : Fin (n + 3), E (i : ℕ) ω :=
      Finset.sum_pos (fun i _ ↦ hω i) Finset.univ_nonempty
    simp only [Function.comp_apply, phi_quot, Num, Den, scale_n, ite_eq_left hB,
      Fin.val_castSucc, Fin.val_succ]
    set S := ∑ i : Fin (n + 3), E (i : ℕ) ω
    rw [(Fin.sum_univ_eq_sum_range (fun i ↦ E i ω) (n + 3)).symm]
    have hsum_vec : ∑ j : Fin (n + 1), generalPdfSpacingCoef γ n ((j : ℕ) + 1) *
        (E ((j : ℕ) + 1) ω / S) = (∑ i : Fin (n + 3), a_n n i * E (i : ℕ) ω) / S := by
      simp_rw [mul_div_assoc']; rw [← Finset.sum_div,
        sum_generalPdfCenteredVec_fun γ n (fun m ↦ E m ω), sum_Ico_one_eq_sum_range]
      congr 1; exact Fin.sum_univ_eq_sum_range
        (fun j ↦ generalPdfSpacingCoef γ n (j + 1) * E (j + 1) ω) (n + 1)
    have hcent_sum : ∑ i : Fin (n + 3), (a_n n i - μ_n n) * (E (i : ℕ) ω - 1) =
        (∑ i : Fin (n + 3), a_n n i * E (i : ℕ) ω) - μ_n n * S := by
      have hzero : ∑ i : Fin (n + 3), (a_n n i - μ_n n) = 0 := by
        dsimp only [μ_n, a_n]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, generalPdfEmpiricalMean_eq_avg,
          mul_inv_cancel_left₀ (by positivity : ((n + 3 : ℕ) : ℝ) ≠ 0), sub_self]
      rw [show (∑ i : Fin (n + 3), (a_n n i - μ_n n) * (E (i : ℕ) ω - 1)) =
          (∑ i : Fin (n + 3), (a_n n i - μ_n n) * E (i : ℕ) ω) -
          ∑ i : Fin (n + 3), (a_n n i - μ_n n) by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
        hzero, sub_zero]; simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_vec, hcent_sum, Real.sqrt_div (le_of_lt (hvar_pos n hn)) _]
    field_simp [hsum_pos.ne', (Real.sqrt_pos.mpr hB).ne', (Real.sqrt_pos.mpr hV).ne',
      (by positivity : ((n + 3 : ℕ) : ℝ) ≠ 0)]
    change _ = S * _ / S; rw [mul_div_cancel_left₀ _ hsum_pos.ne']
  refine ⟨fun n ↦ ((hphi_meas n).comp (hsp_meas n)).aemeasurable.congr
      ((hae_nonneg n).mono fun _ h ↦
        (generalPdf_wfCumPastEntropy_eq_spacing_sum μ hγ hk_int n _ h).symm),
    aemeasurable_id, hquot_clt.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn; obtain ⟨_, _, hG_ae, hG_map⟩ := hrep n hn
  exact ProbabilityMeasure.toMeasure_injective
    (by dsimp only [ProbabilityMeasure.coe_mk]; rw [Measure.map_congr hG_ae, hG_map])

/-- Moment-normalized formulation of **Theorem 3.3 (`manuscript.tex:750-756`)**, directly expressing
the centering expectation `∫ empiricalWfCumPastEntropy ∂P` and variance
`Var[empiricalWfCumPastEntropy; P]` on `(0, ∞)`. -/
theorem theorem_3_3_general_pdf_clt_empirical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {k : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hindep : iIndepFun T P) (hident : ∀ j, IdentDistrib (T j) (T 0) P P)
    (hmeas : ∀ j, Measurable (T j)) (hsupp : (P.map (T 0)) (Set.Iic 0) = 0)
    (hcont : Continuous (cdf (P.map (T 0))))
    (hk_int : ∀ u v : ℝ, u ≤ v → IntegrableOn k (Set.Ioo u v) ∧
        ∫ t in Set.Ioo u v, k t = cdf (P.map (T 0)) v - cdf (P.map (T 0)) u) :
    TendstoInDistribution (fun n ω ↦
          (empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω) k γ ⊤ -
            ∫ ω', empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω') k γ ⊤ ∂P) /
          √(Var[fun ω' ↦ empiricalWfCumPastEntropy (fun i : Fin (n + 2) ↦ T i ω') k γ ⊤; P]))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hclt := theorem_3_3_general_pdf_clt hγ hindep hident hmeas hsupp hcont hk_int
  refine hclt.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp_rw [theorem_3_3_general_pdf_mean_eq hγ hindep hident hmeas hsupp hcont hk_int n,
    theorem_3_3_general_pdf_var_eq hγ hindep hident hmeas hsupp hcont hk_int n,
    empiricalWfCumPastEntropy_def]

end Papers.arxiv_2106_10312

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Li Wang, Yusha Liu,
   Lu Gan, Lajos Hanzo, "Joint Training of the Superimposed Direct and Reflected Links in
   Reconfigurable Intelligent Surface Assisted Multiuser Communications", arXiv:2105.14484 (v1),
   https://arxiv.org/abs/2105.14484. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_14484.ChannelDistributions
public import Papers.arxiv_2105_14484.RandomTrainingSISO

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration

/-!
# Random RIS SISO Asymptotics: True `O(N)` Bound, Optimal Power, and Corollary 2-1 Disproof

Continuation of `Papers/arxiv_2105_14484/RandomTrainingSISO.lean` and
`Papers/arxiv_2105_14484/RandomTrainingSISOBounds.lean` covering the linear-in-`N` upper bound,
optimal RIS power, and asymptotic refutation of Corollary 2-1 in `arXiv:2105.14484v1`
(Section 4.2.1):

1. **True `O(N)` upper bound**: `sisoRandomTrainingPower_le_linear`, establishing
   `sisoRandomTrainingPower ≤ P * Q * (N * ρ_r^2 + ρ_d^2)` for all `1 ≤ N, 1 ≤ Q, 0 ≤ P`.
2. **Optimal RIS power (`bare_jrnl.tex:313`)**: `sisoOptimalPower`,
   `sisoOptimalPower_eq_integral`, and `sisoOptimalPower_tendsto_asymptotic`, showing
   `P_{u,optimal} / N^2 → P * (π / 4) * ρ_r^2` as `N → ∞`.
3. **Disproof of Corollary 2-1 (`eq4-28`, `bare_jrnl.tex:315-319`)**:
   `disproof_corollary_2_1`, proving under standard Lean axioms that both
   `P_u / P_{u,optimal} → 0` and `P_u / N^2 → 0`, refuting the claimed positive limits `g(Q)^2`
   and `P * (π / 4) * ρ_r^2 * g(Q)^2`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2105.14484v1`):
  - True `O(N)` bound, optimal power (`bare_jrnl.tex:313`), and Corollary 2-1 (`eq4-28`):
    `sisoRandomTrainingPower_le_linear`, `sisoOptimalPower`, `sisoOptimalPower_eq_integral`,
    `sisoOptimalPower_tendsto_asymptotic`, `disproof_corollary_2_1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_14484

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

private lemma ae_norm_eq_one_of_hasLaw' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : HasLaw f unitPhaseMeasure μ) : ∀ᵐ ω ∂μ, ‖f ω‖ = 1 := by
  have hae1 : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
  rw [← hf.map_eq,
    ae_map_iff hf.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae1
  exact hae1

private lemma normSq_sum_eq_sum_sq_add_cross' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, f i) =
      (∑ i ∈ s, ‖f i‖ ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, (f i * star (f j)).re := by
  rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (‖∑ i ∈ s, f i‖ ^ 2 : ℝ)]
  have hc : ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) = (∑ i ∈ s, f i) * star (∑ j ∈ s, f j) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hc, Finset.sum_mul, Complex.re_sum]
  simp_rw [star_sum, Finset.mul_sum, Complex.re_sum]
  have hsplit (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, (f i * star (f j)).re) =
        ‖f i‖ ^ 2 + ∑ j ∈ s.erase i, (f i * star (f j)).re := by
    rw [← Finset.add_sum_erase s (fun j ↦ (f i * star (f j)).re) hi]
    congr 1
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

private lemma integrable_star_complex' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) : Integrable (fun ω ↦ star (f ω)) μ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf

private lemma integral_four_add' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂μ =
      ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ + ∫ ω, f₄ ω ∂μ := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-! ### 6. True `O(N)` Bound, Optimal RIS Power, and Refutation of Corollary 2-1 -/

/-- **True `O(N)` linear-in-`N` upper bound**: for all `N, 1 ≤ Q, 0 ≤ P`,
`sisoRandomTrainingPower ≤ P * Q * (N * ρ_r ^ 2 + ρ_d ^ 2)`. -/
theorem sisoRandomTrainingPower_le_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hQ : 1 ≤ Q) {P ρ_r ρ_d : ℝ} (hP : 0 ≤ P)
    {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ) :
    sisoRandomTrainingPower μ hQ P h_r h_d φ ≤ P * (Q : ℝ) * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2) := by
  have _ : IsProbabilityMeasure μ := hModel.isProbability
  let S : Fin Q → Ω → ℝ := fun q ω ↦ ‖(∑ n : Fin N, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2
  have hae_phi (q : Fin Q) (n : Fin N) : ∀ᵐ ω ∂μ, ‖φ q n ω‖ = 1 :=
    ae_norm_eq_one_of_hasLaw' (hModel.law_phi q n)
  have hhr_sq (n : Fin N) : Integrable (fun ω ↦ ‖h_r n ω‖ ^ 2) μ :=
    (hModel.law_hr n).integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)
  have hhr_n (n : Fin N) : Integrable (fun ω ↦ ‖h_r n ω‖) μ :=
    (hModel.law_hr n).integrable_fun_comp (integrable_norm_scaledComplexGaussianMeasure ρ_r)
  have hhd_sq : Integrable (fun ω ↦ ‖h_d ω‖ ^ 2) μ :=
    hModel.law_hd.integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
  have hhd_int : Integrable h_d μ :=
    hModel.law_hd.integrable_fun_comp (integrable_id_scaledComplexGaussianMeasure ρ_d)
  have hS_int (q : Fin Q) : Integrable (S q) μ := by
    have hae_q : ∀ᵐ ω ∂μ, ∀ n : Fin N, ‖φ q n ω‖ = 1 := ae_all_iff.mpr fun n ↦ hae_phi q n
    have hdom : Integrable (fun ω ↦
        ((N + 1 : ℕ) : ℝ) * ((∑ n : Fin N, ‖h_r n ω‖ ^ 2) + ‖h_d ω‖ ^ 2)) μ :=
      ((integrable_finsetSum Finset.univ fun n _ ↦ hhr_sq n).add hhd_sq).const_mul _
    have hS_meas : AEStronglyMeasurable (S q) μ := by
      have hm : AEStronglyMeasurable (fun ω ↦ ∑ n : Fin N, φ q n ω * star (h_r n ω)) μ :=
        Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
          (hModel.law_phi q n).aemeasurable.aestronglyMeasurable.mul
            (hModel.law_hr n).aemeasurable.aestronglyMeasurable.star
      exact ((hm.add hModel.law_hd.aemeasurable.aestronglyMeasurable.star).norm).pow 2
    refine hdom.mono' hS_meas ?_
    filter_upwards [hae_q] with ω hω
    dsimp only [S]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖(∑ n : Fin N, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ≤
        (∑ n : Fin N, ‖h_r n ω‖) + ‖h_d ω‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [norm_mul, hω n, one_mul, norm_star]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    let c : Fin (N + 1) → ℝ := Fin.cons ‖h_d ω‖ (fun n ↦ ‖h_r n ω‖)
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1)))) (f := c)
    simp only [Finset.card_fin, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, c] at hcs
    change _ ≤ ((N + 1 : ℕ) : ℝ) * ((∑ n : Fin N, ‖h_r n ω‖ ^ 2) + ‖h_d ω‖ ^ 2)
    linarith [add_comm ‖h_d ω‖ (∑ n : Fin N, ‖h_r n ω‖),
      add_comm (‖h_d ω‖ ^ 2) (∑ n : Fin N, ‖h_r n ω‖ ^ 2)]
  have hS_val (q : Fin Q) : ∫ ω, S q ω ∂μ = (N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 := by
    let T : Fin N → Ω → ℂ := fun n ω ↦ φ q n ω * star (h_r n ω)
    have hae_fam : ∀ i : SisoRandomVarIndex N Q,
        AEMeasurable (sisoRandomVarFamily h_r h_d φ i) μ := fun i ↦ by
      rcases i with n | ⟨⟨⟩ | ⟨q', n⟩⟩
      · rw [sisoRandomVarFamily_apply_inl]; exact (hModel.law_hr n).aemeasurable
      · rw [sisoRandomVarFamily_apply_inr_inl]; exact hModel.law_hd.aemeasurable
      · rw [sisoRandomVarFamily_apply_inr_inr]; exact (hModel.law_phi q' n).aemeasurable
    have hT_meas (n : Fin N) : AEStronglyMeasurable (T n) μ :=
      (hModel.law_phi q n).aemeasurable.aestronglyMeasurable.mul
        (hModel.law_hr n).aemeasurable.aestronglyMeasurable.star
    have hT_int (n : Fin N) : Integrable (T n) μ := by
      refine (hhr_n n).mono' (hT_meas n) ?_
      filter_upwards [hae_phi q n] with ω hω
      dsimp only [T]; rw [norm_mul, hω, one_mul, norm_star]
    have hT_sq_int (n : Fin N) : Integrable (fun ω ↦ ‖T n ω‖ ^ 2) μ := by
      refine (hhr_sq n).congr ?_
      filter_upwards [hae_phi q n] with ω hω
      dsimp only [T]; rw [norm_mul, hω, one_mul, norm_star]
    have hT_sq_val (n : Fin N) : ∫ ω, ‖T n ω‖ ^ 2 ∂μ = ρ_r ^ 2 := by
      have hae : (fun ω ↦ ‖T n ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖h_r n ω‖ ^ 2 := by
        filter_upwards [hae_phi q n] with ω hω
        dsimp only [T]; rw [norm_mul, hω, one_mul, norm_star]
      rw [integral_congr_ae hae,
        show (fun ω ↦ ‖h_r n ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h_r n from rfl,
        (hModel.law_hr n).integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
          (continuous_norm.pow 2).measurable.aestronglyMeasurable,
        integral_norm_sq_scaledComplexGaussianMeasure]
    have hT_mean (n : Fin N) : ∫ ω, T n ω ∂μ = 0 := by
      have hne : (Sum.inr (.inr (q, n)) : SisoRandomVarIndex N Q) ≠ .inl n := by simp
      have hind : φ q n ⟂ᵢ[μ] fun ω ↦ star (h_r n ω) := by
        have h1 := (hModel.indep.indepFun hne).comp measurable_id continuous_star.measurable
        simpa only [sisoRandomVarFamily_apply_inr_inr, sisoRandomVarFamily_apply_inl,
          Function.comp_def, id_eq] using h1
      rw [hind.integral_fun_mul_eq_mul_integral
          (hModel.law_phi q n).aemeasurable.aestronglyMeasurable
          (hModel.law_hr n).aemeasurable.aestronglyMeasurable.star,
        (hModel.law_phi q n).integral_eq, integral_id_unitPhaseMeasure, zero_mul]
    have hT_ind (n n' : Fin N) (hne : n ≠ n') : T n ⟂ᵢ[μ] T n' := by
      let S1 : Finset (SisoRandomVarIndex N Q) := {.inl n, .inr (.inr (q, n))}
      let S2 : Finset (SisoRandomVarIndex N Q) := {.inl n', .inr (.inr (q, n'))}
      have hdis : Disjoint S1 S2 := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        simp only [S1, Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hne]
      have hc1 : (fun v : S1 → ℂ ↦
            v ⟨.inr (.inr (q, n)), by simp [S1]⟩ * star (v ⟨.inl n, by simp [S1]⟩)) ∘
            (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i.1 ω) = T n := by
        funext ω; simp [T, sisoRandomVarFamily_apply_inl, sisoRandomVarFamily_apply_inr_inr]
      have hc2 : (fun v : S2 → ℂ ↦
            v ⟨.inr (.inr (q, n')), by simp [S2]⟩ * star (v ⟨.inl n', by simp [S2]⟩)) ∘
            (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i.1 ω) = T n' := by
        funext ω; simp [T, sisoRandomVarFamily_apply_inl, sisoRandomVarFamily_apply_inr_inr]
      have hcomp := (hModel.indep.indepFun_finset₀ S1 S2 hdis hae_fam).comp
        (by fun_prop : Measurable fun v : S1 → ℂ ↦
          v ⟨.inr (.inr (q, n)), by simp [S1]⟩ * star (v ⟨.inl n, by simp [S1]⟩))
        (by fun_prop : Measurable fun v : S2 → ℂ ↦
          v ⟨.inr (.inr (q, n')), by simp [S2]⟩ * star (v ⟨.inl n', by simp [S2]⟩))
      rwa [hc1, hc2] at hcomp
    have hT_hd_ind (n : Fin N) : T n ⟂ᵢ[μ] h_d := by
      let S1 : Finset (SisoRandomVarIndex N Q) := {.inl n, .inr (.inr (q, n))}
      let S2 : Finset (SisoRandomVarIndex N Q) := {.inr (.inl ())}
      have hdis : Disjoint S1 S2 := by
        rw [Finset.disjoint_iff_ne]
        intro a ha b hb
        simp only [S1, Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [S2, Finset.mem_singleton] at hb
        rcases ha with rfl | rfl <;> rw [hb] <;> simp
      have hc1 : (fun v : S1 → ℂ ↦
            v ⟨.inr (.inr (q, n)), by simp [S1]⟩ * star (v ⟨.inl n, by simp [S1]⟩)) ∘
            (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i.1 ω) = T n := by
        funext ω; simp [T, sisoRandomVarFamily_apply_inl, sisoRandomVarFamily_apply_inr_inr]
      have hc2 : (fun v : S2 → ℂ ↦ v ⟨.inr (.inl ()), by simp [S2]⟩) ∘
            (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i.1 ω) = h_d := by
        funext ω; simp [sisoRandomVarFamily_apply_inr_inl]
      have hcomp := (hModel.indep.indepFun_finset₀ S1 S2 hdis hae_fam).comp
        (by fun_prop : Measurable fun v : S1 → ℂ ↦
          v ⟨.inr (.inr (q, n)), by simp [S1]⟩ * star (v ⟨.inl n, by simp [S1]⟩))
        (measurable_pi_apply ⟨.inr (.inl ()), by simp [S2]⟩)
      rwa [hc1, hc2] at hcomp
    have hT_cross (n n' : Fin N) (hne : n ≠ n') :
        Integrable (fun ω ↦ (T n ω * star (T n' ω)).re) μ ∧
          ∫ ω, (T n ω * star (T n' ω)).re ∂μ = 0 := by
      have hind : T n ⟂ᵢ[μ] fun ω ↦ star (T n' ω) :=
        (hT_ind n n' hne).comp measurable_id continuous_star.measurable
      have hmul : Integrable (fun ω ↦ T n ω * star (T n' ω)) μ :=
        hind.integrable_mul (hT_int n) (integrable_star_complex' (hT_int n'))
      refine ⟨hmul.re, ?_⟩
      change ∫ ω, RCLike.re (T n ω * star (T n' ω)) ∂μ = 0
      rw [integral_re hmul, hind.integral_fun_mul_eq_mul_integral (hT_meas n)
        (hT_meas n').star, hT_mean n, zero_mul, RCLike.re_to_complex, Complex.zero_re]
    have hTd_cross (n : Fin N) :
        Integrable (fun ω ↦ (T n ω * h_d ω).re) μ ∧ ∫ ω, (T n ω * h_d ω).re ∂μ = 0 := by
      have hmul : Integrable (fun ω ↦ T n ω * h_d ω) μ :=
        (hT_hd_ind n).integrable_mul (hT_int n) hhd_int
      refine ⟨hmul.re, ?_⟩
      change ∫ ω, RCLike.re (T n ω * h_d ω) ∂μ = 0
      rw [integral_re hmul, (hT_hd_ind n).integral_fun_mul_eq_mul_integral (hT_meas n)
        hModel.law_hd.aemeasurable.aestronglyMeasurable, hT_mean n, zero_mul,
        RCLike.re_to_complex, Complex.zero_re]
    have hS_exp (ω : Ω) :
        S q ω =
          (∑ n : Fin N, ‖T n ω‖ ^ 2) +
            (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, (T n ω * star (T n' ω)).re) +
            (2 * ∑ n : Fin N, (T n ω * h_d ω).re) + ‖h_d ω‖ ^ 2 := by
      dsimp only [S]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      have hcross : ((∑ n : Fin N, T n ω) * (starRingEnd ℂ) (star (h_d ω))).re =
          ∑ n : Fin N, (T n ω * h_d ω).re := by
        rw [Complex.star_def, Complex.conj_conj, Finset.sum_mul, Complex.re_sum]
      change Complex.normSq (∑ n : Fin N, T n ω) + Complex.normSq (star (h_d ω)) +
          2 * ((∑ n : Fin N, T n ω) * (starRingEnd ℂ) (star (h_d ω))).re = _
      rw [normSq_sum_eq_sum_sq_add_cross' Finset.univ (fun n ↦ T n ω),
        Complex.normSq_eq_norm_sq (star (h_d ω)), norm_star, hcross]
      ring
    have hi1 : Integrable (fun ω ↦ ∑ n : Fin N, ‖T n ω‖ ^ 2) μ :=
      integrable_finsetSum Finset.univ fun n _ ↦ hT_sq_int n
    have hi2 : Integrable (fun ω ↦ ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
        (T n ω * star (T n' ω)).re) μ :=
      integrable_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum (Finset.univ.erase n) fun n' hn' ↦
          (hT_cross n n' (Finset.ne_of_mem_erase hn').symm).1
    have hi3 : Integrable (fun ω ↦ 2 * ∑ n : Fin N, (T n ω * h_d ω).re) μ :=
      (integrable_finsetSum Finset.univ fun n _ ↦ (hTd_cross n).1).const_mul 2
    rw [funext hS_exp, integral_four_add' hi1 hi2 hi3 hhd_sq,
      integral_finsetSum Finset.univ fun n _ ↦ hT_sq_int n,
      integral_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum (Finset.univ.erase n) fun n' hn' ↦
          (hT_cross n n' (Finset.ne_of_mem_erase hn').symm).1,
      integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ (hTd_cross n).1]
    simp_rw [hT_sq_val]
    have hsum_cross0 :
        ∑ n : Fin N, ∫ ω, ∑ n' ∈ Finset.univ.erase n, (T n ω * star (T n' ω)).re ∂μ = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [integral_finsetSum (Finset.univ.erase n) fun n' hn' ↦
        (hT_cross n n' (Finset.ne_of_mem_erase hn').symm).1]
      exact Finset.sum_eq_zero fun n' hn' ↦
        (hT_cross n n' (Finset.ne_of_mem_erase hn').symm).2
    have hsum_td0 : ∑ n : Fin N, ∫ ω, (T n ω * h_d ω).re ∂μ = 0 :=
      Finset.sum_eq_zero fun n _ ↦ (hTd_cross n).2
    have hhd_val : ∫ ω, ‖h_d ω‖ ^ 2 ∂μ = ρ_d ^ 2 := by
      rw [show (fun ω ↦ ‖h_d ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h_d from rfl,
        hModel.law_hd.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
          (continuous_norm.pow 2).measurable.aestronglyMeasurable,
        integral_norm_sq_scaledComplexGaussianMeasure]
    rw [hsum_cross0, hsum_td0, hhd_val]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_zero, add_zero]
  have hgain_meas : AEStronglyMeasurable (fun ω ↦ sisoMaxChannelGain hQ (fun n ↦ h_r n ω)
      (h_d ω) (fun q n ↦ φ q n ω)) μ :=
    (measurable_sisoMaxChannelGain hQ).comp_aemeasurable
      ((aemeasurable_pi_iff.mpr fun n ↦ (hModel.law_hr n).aemeasurable).prodMk
        (hModel.law_hd.aemeasurable.prodMk (aemeasurable_pi_iff.mpr fun q ↦
          aemeasurable_pi_iff.mpr fun n ↦ (hModel.law_phi q n).aemeasurable)))
      |>.aestronglyMeasurable
  have hpt_le (ω : Ω) :
      sisoMaxChannelGain hQ (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω) ≤ ∑ q : Fin Q, S q ω := by
    rw [sisoMaxChannelGain_def]
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    exact Finset.single_le_sum (f := fun r ↦ S r ω) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
  have hgain_int : Integrable (fun ω ↦ sisoMaxChannelGain hQ (fun n ↦ h_r n ω) (h_d ω)
      (fun q n ↦ φ q n ω)) μ :=
    (integrable_finsetSum Finset.univ fun q _ ↦ hS_int q).mono' hgain_meas
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sisoMaxChannelGain_nonneg hQ _ _ _)]
        exact hpt_le ω)
  have hmono := integral_mono hgain_int (integrable_finsetSum Finset.univ fun q _ ↦ hS_int q) hpt_le
  rw [integral_finsetSum Finset.univ fun q _ ↦ hS_int q] at hmono
  simp_rw [hS_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hmono
  rw [sisoRandomTrainingPower_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono hP

/-- Theoretical optimal SISO average received power (`bare_jrnl.tex:313`). -/
def sisoOptimalPower (P : ℝ) (N : ℕ) (ρ_r ρ_d : ℝ) : ℝ :=
  P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
    (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d +
    (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2)

/-- Unfolding formula for `sisoOptimalPower`. -/
theorem sisoOptimalPower_def (P : ℝ) (N : ℕ) (ρ_r ρ_d : ℝ) :
    sisoOptimalPower P N ρ_r ρ_d =
      P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
        (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d +
        (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2) := by rfl

/-- Exact integral characterization of `sisoOptimalPower`:
`sisoOptimalPower P N ρ_r ρ_d = P * E[(∑ n, ‖h_r n‖ + ‖h_d‖)^2]`. -/
theorem sisoOptimalPower_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hN : 1 ≤ N) (P : ℝ) {ρ_r ρ_d : ℝ} (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d)
    {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ) :
    sisoOptimalPower P N ρ_r ρ_d =
      P * ∫ ω, ((∑ n : Fin N, ‖h_r n ω‖) + ‖h_d ω‖) ^ 2 ∂μ := by
  have _ : IsProbabilityMeasure μ := hModel.isProbability
  have hhr_sq (n : Fin N) : Integrable (fun ω ↦ ‖h_r n ω‖ ^ 2) μ :=
    (hModel.law_hr n).integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)
  have hhr_n (n : Fin N) : Integrable (fun ω ↦ ‖h_r n ω‖) μ :=
    (hModel.law_hr n).integrable_fun_comp (integrable_norm_scaledComplexGaussianMeasure ρ_r)
  have hhd_sq : Integrable (fun ω ↦ ‖h_d ω‖ ^ 2) μ :=
    hModel.law_hd.integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
  have hhd_n : Integrable (fun ω ↦ ‖h_d ω‖) μ :=
    hModel.law_hd.integrable_fun_comp (integrable_norm_scaledComplexGaussianMeasure ρ_d)
  have hhr_n_meas (n : Fin N) : AEStronglyMeasurable (fun ω ↦ ‖h_r n ω‖) μ :=
    (hModel.law_hr n).aemeasurable.aestronglyMeasurable.norm
  have hhd_n_meas : AEStronglyMeasurable (fun ω ↦ ‖h_d ω‖) μ :=
    hModel.law_hd.aemeasurable.aestronglyMeasurable.norm
  have hhr_ind (n n' : Fin N) (hne : n ≠ n') :
      (fun ω ↦ ‖h_r n ω‖) ⟂ᵢ[μ] fun ω ↦ ‖h_r n' ω‖ := by
    have hne' : (Sum.inl n : SisoRandomVarIndex N Q) ≠ .inl n' := by simp [hne]
    have h1 := (hModel.indep.indepFun hne').comp continuous_norm.measurable
      continuous_norm.measurable
    simpa only [sisoRandomVarFamily_apply_inl, Function.comp_def] using h1
  have hhd_ind (n : Fin N) : (fun ω ↦ ‖h_r n ω‖) ⟂ᵢ[μ] fun ω ↦ ‖h_d ω‖ := by
    have hne' : (Sum.inl n : SisoRandomVarIndex N Q) ≠ .inr (.inl ()) := by simp
    have h1 := (hModel.indep.indepFun hne').comp continuous_norm.measurable
      continuous_norm.measurable
    simpa only [sisoRandomVarFamily_apply_inl, sisoRandomVarFamily_apply_inr_inl,
      Function.comp_def] using h1
  have hhr_sq_val (n : Fin N) : ∫ ω, ‖h_r n ω‖ ^ 2 ∂μ = ρ_r ^ 2 := by
    rw [show (fun ω ↦ ‖h_r n ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h_r n from rfl,
      (hModel.law_hr n).integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
        (continuous_norm.pow 2).measurable.aestronglyMeasurable,
      integral_norm_sq_scaledComplexGaussianMeasure]
  have hhr_n_val (n : Fin N) : ∫ ω, ‖h_r n ω‖ ∂μ = (Real.sqrt Real.pi / 2) * ρ_r := by
    rw [show (fun ω ↦ ‖h_r n ω‖) = norm ∘ h_r n from rfl,
      (hModel.law_hr n).integral_comp continuous_norm.aestronglyMeasurable,
      integral_norm_scaledComplexGaussianMeasure, abs_of_nonneg hρr]
  have hhd_sq_val : ∫ ω, ‖h_d ω‖ ^ 2 ∂μ = ρ_d ^ 2 := by
    rw [show (fun ω ↦ ‖h_d ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h_d from rfl,
      hModel.law_hd.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
        (continuous_norm.pow 2).measurable.aestronglyMeasurable,
      integral_norm_sq_scaledComplexGaussianMeasure]
  have hhd_n_val : ∫ ω, ‖h_d ω‖ ∂μ = (Real.sqrt Real.pi / 2) * ρ_d := by
    rw [show (fun ω ↦ ‖h_d ω‖) = norm ∘ h_d from rfl,
      hModel.law_hd.integral_comp continuous_norm.aestronglyMeasurable,
      integral_norm_scaledComplexGaussianMeasure, abs_of_nonneg hρd]
  have hexp (ω : Ω) : ((∑ n : Fin N, ‖h_r n ω‖) + ‖h_d ω‖) ^ 2 =
      (∑ n : Fin N, ‖h_r n ω‖ ^ 2) +
        (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖h_r n ω‖ * ‖h_r n' ω‖) +
        (2 * ∑ n : Fin N, ‖h_r n ω‖ * ‖h_d ω‖) + ‖h_d ω‖ ^ 2 := by
    have hsum_sq : (∑ n : Fin N, ‖h_r n ω‖) ^ 2 =
        (∑ n : Fin N, ‖h_r n ω‖ ^ 2) +
          ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖h_r n ω‖ * ‖h_r n' ω‖ := by
      rw [sq, Finset.sum_mul]
      have hsplit (n : Fin N) :
          (‖h_r n ω‖ * ∑ n' : Fin N, ‖h_r n' ω‖) =
            ‖h_r n ω‖ ^ 2 + ∑ n' ∈ Finset.univ.erase n, ‖h_r n ω‖ * ‖h_r n' ω‖ := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
          (fun n' ↦ ‖h_r n ω‖ * ‖h_r n' ω‖) (Finset.mem_univ n), sq]
      rw [Finset.sum_congr rfl fun n _ ↦ hsplit n, Finset.sum_add_distrib]
    rw [add_sq, hsum_sq, mul_assoc 2, Finset.sum_mul]
  have hi1 : Integrable (fun ω ↦ ∑ n : Fin N, ‖h_r n ω‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun n _ ↦ hhr_sq n
  have hi2 : Integrable (fun ω ↦ ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
      ‖h_r n ω‖ * ‖h_r n' ω‖) μ :=
    integrable_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum (Finset.univ.erase n) fun n' hn' ↦
        (hhr_ind n n' (Finset.ne_of_mem_erase hn').symm).integrable_mul (hhr_n n) (hhr_n n')
  have hi3 : Integrable (fun ω ↦ 2 * ∑ n : Fin N, ‖h_r n ω‖ * ‖h_d ω‖) μ :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      (hhd_ind n).integrable_mul (hhr_n n) hhd_n).const_mul 2
  rw [sisoOptimalPower_def]
  congr 1
  rw [funext hexp, integral_four_add' hi1 hi2 hi3 hhd_sq,
    integral_finsetSum Finset.univ fun n _ ↦ hhr_sq n,
    integral_finsetSum Finset.univ
      (f := fun n (ω : Ω) ↦ ∑ n' ∈ Finset.univ.erase n, ‖h_r n ω‖ * ‖h_r n' ω‖)
      fun n _ ↦ integrable_finsetSum (Finset.univ.erase n) fun n' hn' ↦
        (hhr_ind n n' (Finset.ne_of_mem_erase hn').symm).integrable_mul (hhr_n n) (hhr_n n'),
    integral_const_mul,
    integral_finsetSum Finset.univ (f := fun n (ω : Ω) ↦ ‖h_r n ω‖ * ‖h_d ω‖) fun n _ ↦
      (hhd_ind n).integrable_mul (hhr_n n) hhd_n]
  simp_rw [hhr_sq_val, hhd_sq_val]
  have hcross_rr (n : Fin N) :
      ∫ ω, ∑ n' ∈ Finset.univ.erase n, ‖h_r n ω‖ * ‖h_r n' ω‖ ∂μ =
        ((N : ℝ) - 1) * ((Real.sqrt Real.pi / 2) * ρ_r) ^ 2 := by
    rw [integral_finsetSum (Finset.univ.erase n)
      (f := fun n' (ω : Ω) ↦ ‖h_r n ω‖ * ‖h_r n' ω‖) fun n' hn' ↦
        (hhr_ind n n' (Finset.ne_of_mem_erase hn').symm).integrable_mul (hhr_n n) (hhr_n n')]
    have hterm : ∑ n' ∈ Finset.univ.erase n, ∫ ω, ‖h_r n ω‖ * ‖h_r n' ω‖ ∂μ =
        ∑ _n' ∈ Finset.univ.erase n, ((Real.sqrt Real.pi / 2) * ρ_r) ^ 2 := by
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [(hhr_ind n n' (Finset.ne_of_mem_erase hn').symm).integral_fun_mul_eq_mul_integral
        (hhr_n_meas n) (hhr_n_meas n'), hhr_n_val n, hhr_n_val n', sq]
    rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  have hcross_rd :
      ∑ n : Fin N, ∫ ω, ‖h_r n ω‖ * ‖h_d ω‖ ∂μ =
        (N : ℝ) * ((Real.sqrt Real.pi / 2) * ρ_r) * ((Real.sqrt Real.pi / 2) * ρ_d) := by
    have hterm : ∑ n : Fin N, ∫ ω, ‖h_r n ω‖ * ‖h_d ω‖ ∂μ =
        ∑ _n : Fin N, ((Real.sqrt Real.pi / 2) * ρ_r) * ((Real.sqrt Real.pi / 2) * ρ_d) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [(hhd_ind n).integral_fun_mul_eq_mul_integral (hhr_n_meas n) hhd_n_meas,
        hhr_n_val n, hhd_n_val]
    rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hcross_rr]
  rw [hcross_rd]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h1 : Real.pi / 2 = (Real.sqrt Real.pi / 2) * Real.sqrt Real.pi := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt Real.pi_pos.le]
  have h2 : Real.pi / 4 = (Real.sqrt Real.pi / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  rw [h1, h2]
  ring

/-- Asymptotic quadratic growth of optimal RIS power:
`sisoOptimalPower P N ρ_r ρ_d / N^2 → P * (π / 4) * ρ_r^2` as `N → ∞`. -/
theorem sisoOptimalPower_tendsto_asymptotic (P ρ_r ρ_d : ℝ) :
    Tendsto (fun N : ℕ ↦ sisoOptimalPower P N ρ_r ρ_d / (N : ℝ) ^ 2) atTop
      (𝓝 (P * (Real.pi / 4) * ρ_r ^ 2)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (P * ρ_r ^ 2 + P * (Real.pi / 2) * ρ_r * ρ_d -
      P * (Real.pi / 4) * ρ_r ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun N : ℕ ↦ (P * ρ_d ^ 2) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, inv_pow, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_const_nhds (x := P * ρ_d ^ 2)).mul ((tendsto_const_div_atTop_nhds_zero_nat 1).pow 2)
  have hev : ∀ᶠ N : ℕ in atTop,
      sisoOptimalPower P N ρ_r ρ_d / (N : ℝ) ^ 2 =
        P * (Real.pi / 4) * ρ_r ^ 2 +
          (P * ρ_r ^ 2 + P * (Real.pi / 2) * ρ_r * ρ_d - P * (Real.pi / 4) * ρ_r ^ 2) / (N : ℝ) +
          (P * ρ_d ^ 2) / (N : ℝ) ^ 2 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sisoOptimalPower_def]; field_simp [hN0]; ring
  rw [tendsto_congr' hev]
  simpa only [add_zero] using ((tendsto_const_nhds.add h1).add h2)

/-- Refutation of Corollary 2-1 (`eq4-28`, `bare_jrnl.tex:315-319`): for every `2 ≤ Q`,
`0 < P`, `0 < ρ_r`, `0 ≤ ρ_d`, and every sequence of standing models indexed by `N`, both
`P_u / P_{u,optimal}` and `P_u / N^2` tend to `0` as `N → ∞`, refuting the claimed limits `g(Q)^2`
and `P * (π / 4) * ρ_r^2 * g(Q)^2`. -/
theorem disproof_corollary_2_1.{u} {Q : ℕ} (hQ : 2 ≤ Q) {P ρ_r ρ_d : ℝ} (hP : 0 < P)
    (hρr : 0 < ρ_r) (hρd : 0 ≤ ρ_d)
    (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    (h_r : ∀ N, Fin N → Ω N → ℂ) (h_d : ∀ N, Ω N → ℂ)
    (φ : ∀ N, Fin Q → Fin N → Ω N → ℂ)
    (hModel : ∀ N, 1 ≤ N → IsStandingSisoRandomModel (μ N) N Q ρ_r ρ_d (h_r N) (h_d N) (φ N)) :
    let hQ1 : 1 ≤ Q := le_trans (by decide) hQ
    Tendsto (fun N ↦ sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) /
        sisoOptimalPower P N ρ_r ρ_d) atTop (𝓝 0) ∧
      ¬ Tendsto (fun N ↦ sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) /
          sisoOptimalPower P N ρ_r ρ_d) atTop (𝓝 (randomTrainingGainCoeff Q ^ 2)) ∧
      Tendsto (fun N ↦ sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) / (N : ℝ) ^ 2)
          atTop (𝓝 0) ∧
      ¬ Tendsto (fun N ↦ sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) / (N : ℝ) ^ 2)
          atTop (𝓝 (P * (Real.pi / 4) * ρ_r ^ 2 * randomTrainingGainCoeff Q ^ 2)) := by
  intro hQ1
  have hN2_tend :
      Tendsto (fun N : ℕ ↦
          sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) / (N : ℝ) ^ 2)
        atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ ↦
        (P * (Q : ℝ) * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2)) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (P * (Q : ℝ) * ρ_r ^ 2) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Tendsto (fun N : ℕ ↦ (P * (Q : ℝ) * ρ_d ^ 2) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, one_mul, inv_pow, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
          (tendsto_const_nhds (x := P * (Q : ℝ) * ρ_d ^ 2)).mul
            ((tendsto_const_div_atTop_nhds_zero_nat 1).pow 2)
      have hev : ∀ᶠ N : ℕ in atTop,
          (P * (Q : ℝ) * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2)) / (N : ℝ) ^ 2 =
            (P * (Q : ℝ) * ρ_r ^ 2) / (N : ℝ) + (P * (Q : ℝ) * ρ_d ^ 2) / (N : ℝ) ^ 2 := by
        refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0]
      rw [tendsto_congr' hev]
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.eventually_atTop.mpr ⟨1, fun N _ ↦
        div_nonneg (sisoRandomTrainingPower_nonneg (μ N) hQ1 hP.le _ _ _) (sq_nonneg _)⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ div_le_div_of_nonneg_right
        (sisoRandomTrainingPower_le_linear hQ1 hP.le (hModel N hN))
        (sq_nonneg _)⟩)
  have hopt := sisoOptimalPower_tendsto_asymptotic P ρ_r ρ_d
  have hlim_pos : 0 < P * (Real.pi / 4) * ρ_r ^ 2 := by positivity
  have hopt_ne : ∀ N : ℕ, 1 ≤ N → sisoOptimalPower P N ρ_r ρ_d ≠ 0 := by
    intro N hN
    rw [sisoOptimalPower_def]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hratio_tend :
      Tendsto (fun N : ℕ ↦ sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) /
          sisoOptimalPower P N ρ_r ρ_d) atTop (𝓝 0) := by
    have hev : ∀ᶠ N : ℕ in atTop,
        sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) /
            sisoOptimalPower P N ρ_r ρ_d =
          (sisoRandomTrainingPower (μ N) hQ1 P (h_r N) (h_d N) (φ N) / (N : ℝ) ^ 2) /
            (sisoOptimalPower P N ρ_r ρ_d / (N : ℝ) ^ 2) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0, hopt_ne N hN]
    rw [tendsto_congr' hev]
    simpa only [Pi.div_def, zero_div] using hN2_tend.div hopt hlim_pos.ne'
  have hg_pos : 0 < randomTrainingGainCoeff Q ^ 2 := pow_pos (randomTrainingGainCoeff_pos hQ) 2
  have hlim2_pos : 0 < P * (Real.pi / 4) * ρ_r ^ 2 * randomTrainingGainCoeff Q ^ 2 :=
    mul_pos hlim_pos hg_pos
  exact ⟨hratio_tend, fun hbad ↦ hg_pos.ne' (tendsto_nhds_unique hratio_tend hbad).symm,
    hN2_tend, fun hbad ↦ hlim2_pos.ne' (tendsto_nhds_unique hN2_tend hbad).symm⟩

end Papers.arxiv_2105_14484

end

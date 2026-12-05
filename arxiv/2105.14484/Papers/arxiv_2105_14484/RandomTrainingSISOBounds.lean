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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Random RIS SISO Bounds: Elementwise NQ Theorem and Disproofs of Proposition 2 / (4-24)

Continuation of `Papers/arxiv_2105_14484/RandomTrainingSISO.lean` for `arXiv:2105.14484v1`
(Section 4.2.1 and Appendix B): elementwise `NQ`-slot training (`argMaxSqOnElem`,
`elementwise_nq_training_power_eq`) and formal disproofs of Proposition 2 (`eq4-23`) and
Appendix B (`eq4-24`) (`prop2RhsBound`, `disproof_proposition_2`, `disproof_eq4_24`).
See `Papers/arxiv_2105_14484/RandomTrainingSISOAsymptotics.lean` for Section 6 (`O(N)` bound,
optimal power, and Corollary 2-1 disproof).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_14484

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

private lemma ae_norm_eq_one_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : HasLaw f unitPhaseMeasure μ) : ∀ᵐ ω ∂μ, ‖f ω‖ = 1 := by
  have hae1 : ∀ᵐ z ∂unitPhaseMeasure, ‖z‖ = 1 := ae_norm_eq_one_unitPhaseMeasure
  rwa [← hf.map_eq,
    ae_map_iff hf.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)] at hae1

private lemma normSq_sum_eq_sum_sq_add_cross {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ) : Complex.normSq (∑ i ∈ s, f i) =
      (∑ i ∈ s, ‖f i‖ ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, (f i * star (f j)).re := by
  rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (‖∑ i ∈ s, f i‖ ^ 2 : ℝ),
    show ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) = (∑ i ∈ s, f i) * star (∑ j ∈ s, f j) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
    Finset.sum_mul, Complex.re_sum]
  simp_rw [star_sum, Finset.mul_sum, Complex.re_sum]
  have hsplit (i : ι) (hi : i ∈ s) : (∑ j ∈ s, (f i * star (f j)).re) =
      ‖f i‖ ^ 2 + ∑ j ∈ s.erase i, (f i * star (f j)).re := by
    rw [← Finset.add_sum_erase s (fun j ↦ (f i * star (f j)).re) hi]; congr 1
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

private lemma integrable_star_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) : Integrable (fun ω ↦ star (f ω)) μ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf

private lemma integral_three_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω ∂μ = ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private lemma integral_four_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω ∂μ =
      ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + ∫ ω, f₃ ω ∂μ + ∫ ω, f₄ ω ∂μ := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-! ### 4. Elementwise `NQ`-Slot Training Theorem (`bare_jrnl.tex:311`, `eq4-25`, `eq4-26`) -/

/-- Canonical deterministic slot index `q_hat_n : Fin Q` maximizing the single-element squared gain
`‖φ q * star h_r + star h_d‖ ^ 2` (`eq4-25`). -/
def argMaxSqOnElem {Q : ℕ} (hQ : 1 ≤ Q) (h_r h_d : ℂ) (φ : Fin Q → ℂ) : Fin Q :=
  let val : Fin Q → ℝ := fun q ↦ ‖φ q * star h_r + star h_d‖ ^ 2
  let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val
  (Finset.univ.filter (fun q ↦ val q = m)).min' (by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hQ⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin Q)).Nonempty) val
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩)

/-- Unfolding formula for `argMaxSqOnElem`. -/
theorem argMaxSqOnElem_def {Q : ℕ} (hQ : 1 ≤ Q) (h_r h_d : ℂ) (φ : Fin Q → ℂ) :
    argMaxSqOnElem hQ h_r h_d φ =
      let val : Fin Q → ℝ := fun q ↦ ‖φ q * star h_r + star h_d‖ ^ 2
      let m : ℝ := Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val
      (Finset.univ.filter (fun q ↦ val q = m)).min' (by
        obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup'
          (⟨⟨0, hQ⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin Q)).Nonempty) val
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩) := by rfl

/-- Joint Borel measurability of `argMaxSqOnElem` on `ℂ × ℂ × (Fin Q → ℂ)`. -/
@[fun_prop]
theorem measurable_argMaxSqOnElem {Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun p : ℂ × ℂ × (Fin Q → ℂ) ↦ argMaxSqOnElem hQ p.1 p.2.1 p.2.2) := by
  refine measurable_to_countable' fun q ↦ ?_
  let val : (ℂ × ℂ × (Fin Q → ℂ)) → Fin Q → ℝ :=
    fun p r ↦ ‖p.2.2 r * star p.1 + star p.2.1‖ ^ 2
  let m : (ℂ × ℂ × (Fin Q → ℂ)) → ℝ :=
    fun p ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (val p)
  have hval : ∀ r : Fin Q, Measurable (fun p ↦ val p r) := fun r ↦ by fun_prop
  have hm : Measurable m :=
    measurable_finset_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ _ fun r _ ↦ hval r
  have hpre :
      (fun p : ℂ × ℂ × (Fin Q → ℂ) ↦ argMaxSqOnElem hQ p.1 p.2.1 p.2.2) ⁻¹' {q} =
        {p | val p q = m p} ∩ ⋂ r ∈ Finset.univ.filter (· < q), {p | val p r ≠ m p} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [argMaxSqOnElem_def, Finset.min'_eq_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hqm, hmin⟩ ↦ ⟨hqm, fun r hr hrm ↦ not_lt.mpr (hmin r hrm) hr⟩,
      fun ⟨hqm, hlt⟩ ↦ ⟨hqm, fun r hrm ↦ by by_contra hr; exact hlt r (not_le.mp hr) hrm⟩⟩
  rw [hpre]
  exact (measurableSet_eq_fun (hval q) hm).inter
    (Finset.measurableSet_biInter _ fun r _ ↦ (measurableSet_eq_fun (hval r) hm).compl)

private lemma argMaxSqOnElem_eq_argMaxRe {Q : ℕ} (hQ : 1 ≤ Q) {z_r z_d : ℂ} (hr : z_r ≠ 0)
    (hd : z_d ≠ 0) {φ : Fin Q → ℂ} (hφ : ∀ q : Fin Q, ‖φ q‖ = 1) :
    argMaxSqOnElem hQ z_r z_d φ =
      argMaxRe hQ (fun q ↦ star (φ q) * unitDir (z_r * star z_d)) := by
  let val : Fin Q → ℝ := fun q ↦ ‖φ q * star z_r + star z_d‖ ^ 2
  let g : Fin Q → ℝ := fun q ↦ (star (φ q) * unitDir (z_r * star z_d)).re
  have hpos : 0 < 2 * ‖z_r‖ * ‖z_d‖ := mul_pos (mul_pos two_pos (norm_pos_iff.mpr hr))
    (norm_pos_iff.mpr hd)
  have hval_eq (q : Fin Q) : val q = ‖z_r‖ ^ 2 + ‖z_d‖ ^ 2 + (2 * ‖z_r‖ * ‖z_d‖) * g q := by
    dsimp only [val, g]; rw [norm_sq_phase_mul_add (hφ q), mul_assoc, mul_assoc]
  have hsup : Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val =
      ‖z_r‖ ^ 2 + ‖z_d‖ ^ 2 + (2 * ‖z_r‖ * ‖z_d‖) *
        Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ g := by
    rw [show val = fun q ↦ (‖z_r‖ ^ 2 + ‖z_d‖ ^ 2) + (2 * ‖z_r‖ * ‖z_d‖) * g q from
      funext hval_eq]
    exact sup'_const_add_mul_nonneg ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ _ hpos.le g
  have hfilt : Finset.univ.filter (fun q ↦ val q =
      Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ val) =
      Finset.univ.filter (fun q ↦ g q = Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ g) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval_eq, hsup]
    exact ⟨fun h ↦ mul_left_cancel₀ hpos.ne' (by linarith), fun h ↦ by rw [h]⟩
  rw [argMaxSqOnElem_def, argMaxRe_def, Finset.min'_eq_iff]
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun q ↦ g q = Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ g))
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.exists_mem_eq_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ g).choose_spec.2.symm⟩⟩
  refine ⟨by rw [hfilt]; exact hmem, fun q hq ↦ ?_⟩
  rw [hfilt] at hq; exact Finset.min'_le _ q hq

private lemma measurable_elemAlign {Q : ℕ} (hQ : 1 ≤ Q) :
    Measurable (fun p : ℂ × ℂ × (Fin Q → ℂ) ↦
      p.2.2 (argMaxSqOnElem hQ p.1 p.2.1 p.2.2) * star p.1) := by
  rw [show (fun p : ℂ × ℂ × (Fin Q → ℂ) ↦ p.2.2 (argMaxSqOnElem hQ p.1 p.2.1 p.2.2) * star p.1) =
      fun p ↦ ∑ q : Fin Q, if q = argMaxSqOnElem hQ p.1 p.2.1 p.2.2 then p.2.2 q * star p.1 else 0
    from funext fun p ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun q _ ↦
    Measurable.ite (measurableSet_eq_fun measurable_const (measurable_argMaxSqOnElem hQ))
      (by fun_prop) measurable_const

/-- **Positive `NQ`-slot elementwise training theorem (`bare_jrnl.tex:311`, `eq4-25`, `eq4-26`)**:
when each of the `N` reflecting elements is trained over `Q` independent phase slots while others
are muted, the resulting phase choices achieve the exact Proposition-2 RHS expression whenever
`1 ≤ N`, `1 ≤ Q`, `0 ≤ ρ_r`, and `0 < ρ_d` (positivity of `ρ_d` is required so `h_d ≠ 0` a.s.
aligns all elements coherently; if `ρ_d = 0`, `argMaxSqOnElem` degenerates to constant `0` and
the `(N - 1) N` cross terms vanish). -/
theorem elementwise_nq_training_power_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q) (P : ℝ) {ρ_r ρ_d : ℝ} (hρr : 0 ≤ ρ_r)
    (hρd : 0 < ρ_d) {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ}
    (hModel : IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ) :
    let q_hat : Fin N → Ω → Fin Q :=
      fun n ω ↦ argMaxSqOnElem hQ (h_r n ω) (h_d ω) (fun q ↦ φ q n ω)
    P * ∫ ω, ‖(∑ n : Fin N, φ (q_hat n ω) n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2 ∂μ =
      P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
        (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d * randomTrainingGainCoeff Q +
        (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2 * randomTrainingGainCoeff Q ^ 2) := by
  intro q_hat
  let F : ℂ × (Fin N → ℂ × (Fin Q → ℂ)) → ℝ := fun p ↦
    ‖(∑ n : Fin N, (p.2 n).2 (argMaxSqOnElem hQ (p.2 n).1 p.1 (p.2 n).2) * star (p.2 n).1) +
      star p.1‖ ^ 2
  have hF_meas : Measurable F := by
    have hterm : ∀ n : Fin N, Measurable (fun p : ℂ × (Fin N → ℂ × (Fin Q → ℂ)) ↦
        (p.2 n).2 (argMaxSqOnElem hQ (p.2 n).1 p.1 (p.2 n).2) * star (p.2 n).1) := fun n ↦
      (measurable_elemAlign hQ).comp ((measurable_fst.comp ((measurable_pi_apply n).comp
        measurable_snd)).prodMk (measurable_fst.prodMk
          (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))))
    exact ((Finset.measurable_sum Finset.univ fun n _ ↦ hterm n).add
      (continuous_star.measurable.comp measurable_fst)).norm.pow_const 2
  rw [show (∫ ω, ‖(∑ n : Fin N, φ (q_hat n ω) n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2 ∂μ) =
      ∫ ω, F (h_d ω, fun n ↦ (h_r n ω, fun q ↦ φ q n ω)) ∂μ from rfl,
    integral_model_eq_elemSplit hModel F hF_meas.aestronglyMeasurable]
  congr 1
  let ν_elem : Measure (ℂ × (Fin Q → ℂ)) :=
    (scaledComplexGaussianMeasure ρ_r).prod (Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure)
  let ν_vec : Measure (Fin N → ℂ × (Fin Q → ℂ)) := Measure.pi fun _ : Fin N ↦ ν_elem
  have _ : IsProbabilityMeasure ν_elem := Measure.prod.instIsProbabilityMeasure _ _
  have _ : IsProbabilityMeasure ν_vec := Measure.pi.instIsProbabilityMeasure _
  have hF_int : Integrable F (elemSplitSisoTarget N Q ρ_r ρ_d) := by
    rw [elemSplitSisoTarget_def]
    have hae_phi : ∀ᵐ p ∂((scaledComplexGaussianMeasure ρ_d).prod ν_vec),
        ∀ n : Fin N, ∀ q : Fin Q, ‖(p.2 n).2 q‖ = 1 :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun q ↦ ae_norm_eq_one_of_hasLaw
        (((measurePreserving_eval (fun _ : Fin Q ↦ unitPhaseMeasure) q).comp
          measurePreserving_snd).comp
          ((measurePreserving_eval (fun _ : Fin N ↦ ν_elem) n).comp measurePreserving_snd)).hasLaw
    have hsum : Integrable (fun p : ℂ × (Fin N → ℂ × (Fin Q → ℂ)) ↦
        ∑ n : Fin N, ‖(p.2 n).1‖ ^ 2) ((scaledComplexGaussianMeasure ρ_d).prod ν_vec) :=
      integrable_finsetSum Finset.univ fun n _ ↦
        ((measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin N ↦ ν_elem) n)).comp
          measurePreserving_snd).integrable_comp_of_integrable
          (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)
    have hd : Integrable (fun p : ℂ × (Fin N → ℂ × (Fin Q → ℂ)) ↦ ‖p.1‖ ^ 2)
        ((scaledComplexGaussianMeasure ρ_d).prod ν_vec) :=
      measurePreserving_fst.integrable_comp_of_integrable
        (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
    refine ((hsum.add hd).const_mul ((N + 1 : ℕ) : ℝ)).mono' hF_meas.aestronglyMeasurable ?_
    filter_upwards [hae_phi] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖(∑ n : Fin N, (p.2 n).2 (argMaxSqOnElem hQ (p.2 n).1 p.1 (p.2 n).2) *
          star (p.2 n).1) + star p.1‖ ≤ (∑ n : Fin N, ‖(p.2 n).1‖) + ‖p.1‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_mul, hp n _, one_mul, norm_star])
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
      (f := Fin.cons ‖p.1‖ (fun n : Fin N ↦ ‖(p.2 n).1‖))
    simp only [Finset.card_fin, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hcs
    change _ ≤ ((N + 1 : ℕ) : ℝ) * ((∑ n : Fin N, ‖(p.2 n).1‖ ^ 2) + ‖p.1‖ ^ 2)
    linarith [add_comm ‖p.1‖ (∑ n : Fin N, ‖(p.2 n).1‖),
      add_comm (‖p.1‖ ^ 2) (∑ n : Fin N, ‖(p.2 n).1‖ ^ 2)]
  rw [elemSplitSisoTarget_def] at hF_int ⊢
  rw [integral_prod _ hF_int]
  have hinner : ∀ z_d : ℂ, z_d ≠ 0 →
      ∫ v : Fin N → ℂ × (Fin Q → ℂ), F (z_d, v) ∂ν_vec =
        (N : ℝ) * ρ_r ^ 2 + ‖z_d‖ ^ 2 +
          2 * (N : ℝ) * ((Real.sqrt Real.pi / 2) * ρ_r) * ‖z_d‖ * randomTrainingGainCoeff Q +
          (N : ℝ) * ((N : ℝ) - 1) *
            ((Real.sqrt Real.pi / 2) * ρ_r * randomTrainingGainCoeff Q) ^ 2 := by
    intro z_d hzd
    let u_d : ℂ := unitDir z_d
    have hu_d : ‖u_d‖ = 1 := norm_unitDir z_d
    have hz_d_star : star z_d = (‖z_d‖ : ℂ) * star u_d := by
      calc star z_d = star ((‖z_d‖ : ℂ) * u_d) := by rw [norm_mul_unitDir]
        _ = (‖z_d‖ : ℂ) * star u_d := by simp [Complex.conj_ofReal]
    let g1 : ℂ × (Fin Q → ℂ) → ℂ :=
      fun p ↦ p.2 (argMaxSqOnElem hQ p.1 z_d p.2) * star p.1 * u_d
    have hg1_meas : Measurable g1 :=
      ((measurable_elemAlign hQ).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul measurable_const
    let X : Fin N → (Fin N → ℂ × (Fin Q → ℂ)) → ℂ := fun n v ↦ g1 (v n)
    have hX_meas (n : Fin N) : Measurable (X n) := hg1_meas.comp (measurable_pi_apply n)
    have hae_v : ∀ᵐ v ∂ν_vec, ∀ n : Fin N, ∀ q : Fin Q, ‖(v n).2 q‖ = 1 :=
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun q ↦ ae_norm_eq_one_of_hasLaw
        ((measurePreserving_eval (fun _ : Fin Q ↦ unitPhaseMeasure) q).comp
          (measurePreserving_snd.comp (measurePreserving_eval _ n))).hasLaw
    have hmp_r (n : Fin N) : MeasurePreserving (fun v : Fin N → ℂ × (Fin Q → ℂ) ↦ (v n).1)
        ν_vec (scaledComplexGaussianMeasure ρ_r) :=
      measurePreserving_fst.comp (measurePreserving_eval (fun _ : Fin N ↦ ν_elem) n)
    have hae_X_norm (n : Fin N) : ∀ᵐ v ∂ν_vec, ‖X n v‖ = ‖(v n).1‖ := by
      filter_upwards [hae_v] with v hv
      dsimp only [X, g1]; rw [norm_mul, norm_mul, hv n _, one_mul, norm_star, hu_d, mul_one]
    have hF_eq (v : Fin N → ℂ × (Fin Q → ℂ)) :
        F (z_d, v) =
          (∑ n : Fin N, ‖X n v‖ ^ 2) +
            (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, (X n v * star (X n' v)).re) +
            2 * ‖z_d‖ * (∑ n : Fin N, (X n v).re) + ‖z_d‖ ^ 2 := by
      have hmul_uu : star u_d * u_d = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hu_d]; norm_num
      have hsum_eq : (∑ n : Fin N, (v n).2 (argMaxSqOnElem hQ (v n).1 z_d (v n).2) *
            star (v n).1) + star z_d =
          star u_d * ((∑ n : Fin N, X n v) + (‖z_d‖ : ℂ)) := by
        rw [mul_add, Finset.mul_sum, hz_d_star, mul_comm (‖z_d‖ : ℂ) (star u_d)]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        calc (v n).2 (argMaxSqOnElem hQ (v n).1 z_d (v n).2) * star (v n).1
            = ((v n).2 (argMaxSqOnElem hQ (v n).1 z_d (v n).2) * star (v n).1) *
                (star u_d * u_d) := by rw [hmul_uu, mul_one]
          _ = star u_d * X n v := by dsimp only [X, g1]; ring
      have hcross : ((∑ n : Fin N, X n v) * (starRingEnd ℂ) (‖z_d‖ : ℂ)).re =
          ‖z_d‖ * ∑ n : Fin N, (X n v).re := by
        rw [Complex.conj_ofReal, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_comm, Complex.re_ofReal_mul]
      dsimp only [F]
      rw [hsum_eq, norm_mul, norm_star, hu_d, one_mul, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add, normSq_sum_eq_sum_sq_add_cross, Complex.normSq_ofReal, ← sq, hcross]
      ring
    have hX_int (n : Fin N) : Integrable (X n) ν_vec :=
      ((hmp_r n).integrable_comp_of_integrable
        (integrable_norm_scaledComplexGaussianMeasure ρ_r)).mono' (hX_meas n).aestronglyMeasurable
        (by filter_upwards [hae_X_norm n] with v hv; change ‖X n v‖ ≤ ‖(v n).1‖; exact hv.le)
    have hX_sq_int (n : Fin N) : Integrable (fun v ↦ ‖X n v‖ ^ 2) ν_vec :=
      ((hmp_r n).integrable_comp_of_integrable
        (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)).congr
        (by filter_upwards [hae_X_norm n] with v hv; change ‖(v n).1‖ ^ 2 = ‖X n v‖ ^ 2; rw [hv])
    have hX_indep : iIndepFun X ν_vec :=
      iIndepFun_pi (X := fun _ ↦ g1) fun _ ↦ hg1_meas.aemeasurable
    have hX_mean (n : Fin N) :
        ∫ v, X n v ∂ν_vec =
          (((Real.sqrt Real.pi / 2) * ρ_r * randomTrainingGainCoeff Q : ℝ) : ℂ) := by
      have hcomp : ∫ v, X n v ∂ν_vec = ∫ p : ℂ × (Fin Q → ℂ), g1 p ∂ν_elem :=
        (measurePreserving_eval (fun _ : Fin N ↦ ν_elem) n).hasLaw.integral_comp
          hg1_meas.aestronglyMeasurable
      rw [hcomp]
      have hg1_int : Integrable g1 ν_elem := by
        have hdom := (measurePreserving_fst (μ := scaledComplexGaussianMeasure ρ_r)
          (ν := Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure)).integrable_comp_of_integrable
          (integrable_norm_scaledComplexGaussianMeasure ρ_r)
        have hae_p : ∀ᵐ p : ℂ × (Fin Q → ℂ) ∂ν_elem, ∀ q : Fin Q, ‖p.2 q‖ = 1 :=
          ae_all_iff.mpr fun q ↦ ae_norm_eq_one_of_hasLaw
            ((measurePreserving_eval (fun _ : Fin Q ↦ unitPhaseMeasure) q).comp
              measurePreserving_snd).hasLaw
        refine hdom.mono' hg1_meas.aestronglyMeasurable ?_
        filter_upwards [hae_p] with p hp
        change ‖g1 p‖ ≤ ‖p.1‖
        dsimp only [g1]; rw [norm_mul, norm_mul, hp _, one_mul, norm_star, hu_d, mul_one]
      dsimp only [ν_elem] at hg1_int ⊢
      rw [integral_prod g1 hg1_int]
      by_cases hρr0 : ρ_r = 0
      · subst hρr0
        have hr0 : (fun z_r : ℂ ↦ ∫ ψ : Fin Q → ℂ, g1 (z_r, ψ)
              ∂(Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure)) =ᵐ[
            scaledComplexGaussianMeasure 0] fun _ ↦ (0 : ℂ) := by
          rw [scaledComplexGaussianMeasure_zero]
          filter_upwards [(ae_dirac_iff (measurableSet_singleton 0)).mpr rfl] with z_r hz_r
          simp [Set.mem_singleton_iff.mp hz_r, g1]
        rw [integral_congr_ae hr0, integral_zero]; simp
      · have hinner_r :
            (fun z_r : ℂ ↦ ∫ ψ : Fin Q → ℂ, g1 (z_r, ψ)
                ∂(Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure)) =ᵐ[scaledComplexGaussianMeasure ρ_r]
              fun z_r ↦ ((‖z_r‖ * randomTrainingGainCoeff Q : ℝ) : ℂ) := by
          filter_upwards [ae_ne_zero_scaledComplexGaussianMeasure hρr0] with z_r hzr
          let μ_ψ : Measure (Fin Q → ℂ) := Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure
          have hae_ψ : ∀ᵐ ψ ∂μ_ψ, ∀ q : Fin Q, ‖ψ q‖ = 1 :=
            ae_all_iff.mpr fun q ↦ ae_norm_eq_one_of_hasLaw
              (measurePreserving_eval (fun _ : Fin Q ↦ unitPhaseMeasure) q).hasLaw
          let w : ℂ := unitDir (z_r * star z_d)
          have hw_norm : ‖w‖ = 1 := norm_unitDir _
          have hz_r_eq : star z_r * u_d = (‖z_r‖ : ℂ) * star w := by
            have h1 : w = unitDir z_r * star u_d := by
              dsimp only [w, u_d]
              have hprod : z_r * star z_d ≠ 0 := mul_ne_zero hzr (star_ne_zero.mpr hzd)
              rw [unitDir_def, unitDir_def, unitDir_def,
                ite_eq_right_iff.mpr fun h ↦ absurd h hprod,
                ite_eq_right_iff.mpr fun h ↦ absurd h hzr,
                ite_eq_right_iff.mpr fun h ↦ absurd h hzd, norm_mul, norm_star]
              push_cast; rw [Complex.star_def, map_div₀, Complex.conj_ofReal]; ring
            calc star z_r * u_d = star ((‖z_r‖ : ℂ) * unitDir z_r) * u_d := by rw [norm_mul_unitDir]
              _ = (‖z_r‖ : ℂ) * (star (unitDir z_r) * u_d) := by
                  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
              _ = (‖z_r‖ : ℂ) * star w := by rw [h1, star_mul, star_star]; ring
          have hrew_g1 : (fun ψ : Fin Q → ℂ ↦ g1 (z_r, ψ)) =ᵐ[μ_ψ] fun ψ ↦ (‖z_r‖ : ℂ) *
              star (star (ψ (argMaxRe hQ (fun q ↦ star (ψ q) * w))) * w) := by
            filter_upwards [hae_ψ] with ψ hψ
            dsimp only [g1]; rw [argMaxSqOnElem_eq_argMaxRe hQ hzr hzd hψ]
            change ψ (argMaxRe hQ fun q ↦ star (ψ q) * w) * star z_r * u_d = _
            rw [mul_assoc, hz_r_eq, star_mul, star_star]; ring
          rw [integral_congr_ae hrew_g1, integral_const_mul]
          let rot : (Fin Q → ℂ) → (Fin Q → ℂ) := fun ψ q ↦ star (ψ q) * w
          have hrot_int :
              Integrable (fun ψ : Fin Q → ℂ ↦ rot ψ (argMaxRe hQ (rot ψ))) μ_ψ := by
            refine Integrable.of_bound ?_ 1 ?_
            · have hsum_m : Measurable (fun ψ : Fin Q → ℂ ↦
                  ∑ q : Fin Q, if q = argMaxRe hQ (rot ψ) then star (ψ q) * w else 0) :=
                Finset.measurable_sum Finset.univ fun q _ ↦
                  Measurable.ite (measurableSet_eq_fun measurable_const
                    ((measurable_argMaxRe hQ).comp (by fun_prop : Measurable rot)))
                    (by fun_prop) measurable_const
              rw [show (fun ψ : Fin Q → ℂ ↦ rot ψ (argMaxRe hQ (rot ψ))) =
                fun ψ ↦ ∑ q : Fin Q, if q = argMaxRe hQ (rot ψ) then star (ψ q) * w else 0 from
                funext fun ψ ↦ by simp [rot]]
              exact hsum_m.aestronglyMeasurable
            · filter_upwards [hae_ψ] with ψ hψ
              dsimp only [rot]; rw [norm_mul, norm_star, hψ _, hw_norm, mul_one]
          have hint_rot : ∫ ψ : Fin Q → ℂ, rot ψ (argMaxRe hQ (rot ψ)) ∂μ_ψ =
              (randomTrainingGainCoeff Q : ℂ) := by
            have hindep : iIndepFun (fun q (ψ : Fin Q → ℂ) ↦ ψ q) μ_ψ :=
              iIndepFun_pi fun _ ↦ aemeasurable_id
            have hlaw : ∀ q : Fin Q, HasLaw (fun ψ : Fin Q → ℂ ↦ ψ q) unitPhaseMeasure μ_ψ :=
              fun q ↦ (measurePreserving_eval (fun _ : Fin Q ↦ unitPhaseMeasure) q).hasLaw
            rw [← integral_re_add_im hrot_int]
            simp only [RCLike.re_to_complex, RCLike.im_to_complex]
            have hre_val : ∫ ψ : Fin Q → ℂ, (rot ψ (argMaxRe hQ (rot ψ))).re ∂μ_ψ =
                randomTrainingGainCoeff Q := by
              rw [show (fun ψ : Fin Q → ℂ ↦ (rot ψ (argMaxRe hQ (rot ψ))).re) =
                fun ψ ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
                  (fun q ↦ (star (ψ q) * w).re) from funext fun ψ ↦ argMaxRe_re_eq_sup' hQ (rot ψ)]
              exact integral_max_re_star_mul_iid_unitPhaseMeasure hQ hindep hlaw hw_norm
            rw [hre_val, integral_im_star_mul_argMaxRe_iid_eq_zero hQ hindep hlaw hw_norm]; simp
          rw [show ∫ ψ : Fin Q → ℂ, star (rot ψ (argMaxRe hQ (rot ψ))) ∂μ_ψ =
                star (∫ ψ : Fin Q → ℂ, rot ψ (argMaxRe hQ (rot ψ)) ∂μ_ψ) from integral_conj,
            hint_rot, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rw [integral_congr_ae hinner_r,
          show ∫ z_r : ℂ, ((‖z_r‖ * randomTrainingGainCoeff Q : ℝ) : ℂ)
                ∂scaledComplexGaussianMeasure ρ_r =
              ((∫ z_r : ℂ, ‖z_r‖ * randomTrainingGainCoeff Q
                ∂scaledComplexGaussianMeasure ρ_r : ℝ) : ℂ) from integral_ofReal,
          integral_mul_const, integral_norm_scaledComplexGaussianMeasure, abs_of_nonneg hρr]
    have hX_sq_mean (n : Fin N) : ∫ v, ‖X n v‖ ^ 2 ∂ν_vec = ρ_r ^ 2 := by
      rw [integral_congr_ae (by filter_upwards [hae_X_norm n] with v hv; rw [hv]),
        show (fun v : Fin N → ℂ × (Fin Q → ℂ) ↦ ‖(v n).1‖ ^ 2) =
          (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ (fun v ↦ (v n).1) from rfl,
        (hmp_r n).hasLaw.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
          (continuous_norm.pow 2).measurable.aestronglyMeasurable,
        integral_norm_sq_scaledComplexGaussianMeasure]
    have hX_cross_int (n n' : Fin N) (hne : n ≠ n') :
        Integrable (fun v ↦ (X n v * star (X n' v)).re) ν_vec :=
      (((hX_indep.indepFun hne).comp measurable_id continuous_star.measurable).integrable_mul
        (hX_int n) (integrable_star_complex (hX_int n'))).re
    have hX_cross_mean (n n' : Fin N) (hne : n ≠ n') :
        ∫ v, (X n v * star (X n' v)).re ∂ν_vec =
          ((Real.sqrt Real.pi / 2) * ρ_r * randomTrainingGainCoeff Q) ^ 2 := by
      have hind : X n ⟂ᵢ[ν_vec] fun v ↦ star (X n' v) :=
        (hX_indep.indepFun hne).comp measurable_id continuous_star.measurable
      have hmul_int : Integrable (fun v ↦ X n v * star (X n' v)) ν_vec :=
        hind.integrable_mul (hX_int n) (integrable_star_complex (hX_int n'))
      change ∫ v, RCLike.re (X n v * star (X n' v)) ∂ν_vec = _
      rw [integral_re hmul_int, hind.integral_fun_mul_eq_mul_integral
        (hX_meas n).aestronglyMeasurable
        (continuous_star.measurable.comp (hX_meas n')).aestronglyMeasurable,
        show ∫ v, star (X n' v) ∂ν_vec = star (∫ v, X n' v ∂ν_vec) from integral_conj,
        hX_mean n, hX_mean n', Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, sq]
    have hX_re_int (n : Fin N) : Integrable (fun v ↦ (X n v).re) ν_vec := (hX_int n).re
    have hX_re_mean (n : Fin N) :
        ∫ v, (X n v).re ∂ν_vec = (Real.sqrt Real.pi / 2) * ρ_r * randomTrainingGainCoeff Q := by
      change ∫ v, RCLike.re (X n v) ∂ν_vec = _
      rw [integral_re (hX_int n), hX_mean n, RCLike.re_to_complex, Complex.ofReal_re]
    have hi1 : Integrable (fun v ↦ ∑ n : Fin N, ‖X n v‖ ^ 2) ν_vec :=
      integrable_finsetSum Finset.univ fun n _ ↦ hX_sq_int n
    have hi2 : Integrable (fun v ↦ ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
        (X n v * star (X n' v)).re) ν_vec :=
      integrable_finsetSum Finset.univ fun n _ ↦ integrable_finsetSum (Finset.univ.erase n)
        fun n' hn' ↦ hX_cross_int n n' (Finset.ne_of_mem_erase hn').symm
    have hi3 : Integrable (fun v ↦ 2 * ‖z_d‖ * (∑ n : Fin N, (X n v).re)) ν_vec :=
      (integrable_finsetSum Finset.univ fun n _ ↦ hX_re_int n).const_mul _
    rw [funext hF_eq, integral_four_add hi1 hi2 hi3 (integrable_const _),
      integral_finsetSum Finset.univ fun n _ ↦ hX_sq_int n,
      integral_finsetSum Finset.univ fun n _ ↦ integrable_finsetSum (Finset.univ.erase n)
        fun n' hn' ↦ hX_cross_int n n' (Finset.ne_of_mem_erase hn').symm,
      integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hX_re_int n,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [hX_sq_mean, hX_re_mean]
    have hterm (n : Fin N) :
        ∫ v, ∑ n' ∈ Finset.univ.erase n, (X n v * star (X n' v)).re ∂ν_vec =
          ((N : ℝ) - 1) * ((Real.sqrt Real.pi / 2) * ρ_r * randomTrainingGainCoeff Q) ^ 2 := by
      rw [integral_finsetSum (Finset.univ.erase n) fun n' hn' ↦
          hX_cross_int n n' (Finset.ne_of_mem_erase hn').symm,
        Finset.sum_congr rfl fun n' hn' ↦ hX_cross_mean n n' (Finset.ne_of_mem_erase hn').symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ n),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  let c₀ : ℝ := (N : ℝ) * ρ_r ^ 2 +
    (N : ℝ) * ((N : ℝ) - 1) * ((Real.sqrt Real.pi / 2) * ρ_r * randomTrainingGainCoeff Q) ^ 2
  let c₁ : ℝ := 2 * (N : ℝ) * ((Real.sqrt Real.pi / 2) * ρ_r) * randomTrainingGainCoeff Q
  have hae_outer : (fun z_d : ℂ ↦ ∫ v : Fin N → ℂ × (Fin Q → ℂ), F (z_d, v) ∂ν_vec) =ᵐ[
        scaledComplexGaussianMeasure ρ_d] fun z_d ↦ c₀ + ‖z_d‖ ^ 2 + c₁ * ‖z_d‖ := by
    filter_upwards [ae_ne_zero_scaledComplexGaussianMeasure hρd.ne'] with z_d hzd
    rw [hinner z_d hzd]; dsimp [c₀, c₁]; ring
  rw [integral_congr_ae hae_outer,
    integral_three_add (integrable_const _) (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
      ((integrable_norm_scaledComplexGaussianMeasure ρ_d).const_mul _),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_norm_sq_scaledComplexGaussianMeasure,
    integral_norm_scaledComplexGaussianMeasure, abs_of_pos hρd]
  have h1 : Real.pi / 2 = (Real.sqrt Real.pi / 2) * Real.sqrt Real.pi := by
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt Real.pi_pos.le]
  have h2 : Real.pi / 4 = (Real.sqrt Real.pi / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num
  dsimp only [c₀, c₁]; rw [h1, h2]; ring

/-! ### 5. Disproofs of Proposition 2 (`eq4-23`) and `eq4-24` -/

/-- The `O(N^2)` RHS expression claimed as an upper bound in Proposition 2 (`eq4-23`). -/
def prop2RhsBound (P : ℝ) (N Q : ℕ) (ρ_r ρ_d : ℝ) : ℝ :=
  P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
    (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d * randomTrainingGainCoeff Q +
    (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2 * randomTrainingGainCoeff Q ^ 2)

/-- Unfolding formula for `prop2RhsBound`. -/
theorem prop2RhsBound_def (P : ℝ) (N Q : ℕ) (ρ_r ρ_d : ℝ) :
    prop2RhsBound P N Q ρ_r ρ_d =
      P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
        (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d * randomTrainingGainCoeff Q +
        (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2 *
          randomTrainingGainCoeff Q ^ 2) := by rfl

private lemma integral_two_phase_sum_gain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {h_r : Fin 2 → Ω → ℂ} {φ : Fin 2 → Fin 2 → Ω → ℂ}
    (hh_r : ∀ n : Fin 2, HasLaw (h_r n) (scaledComplexGaussianMeasure 1) μ)
    (hφ : ∀ q n : Fin 2, HasLaw (φ q n) unitPhaseMeasure μ) (hH_ind : h_r 0 ⟂ᵢ[μ] h_r 1)
    (hφ_ind : ∀ q : Fin 2, φ q 0 ⟂ᵢ[μ] φ q 1)
    (hψ_ind : (fun ω ↦ φ 0 0 ω * star (φ 0 1 ω)) ⟂ᵢ[μ] fun ω ↦ φ 1 0 ω * star (φ 1 1 ω))
    (hHΨ_ind : (fun ω ↦ (h_r 0 ω, h_r 1 ω)) ⟂ᵢ[μ]
      fun ω ↦ ![φ 0 0 ω * star (φ 0 1 ω), φ 1 0 ω * star (φ 1 1 ω)]) :
    let S : Fin 2 → Ω → ℂ := fun q ω ↦ φ q 0 ω * star (h_r 0 ω) + φ q 1 ω * star (h_r 1 ω)
    let M2 : Ω → ℝ := fun ω ↦ max (‖S 0 ω‖ ^ 2) (‖S 1 ω‖ ^ 2)
    Integrable M2 μ ∧ ∫ ω, M2 ω ∂μ = 2 + 2 / Real.pi := by
  intro S M2
  have hae_phi (q n : Fin 2) : ∀ᵐ ω ∂μ, ‖φ q n ω‖ = 1 := ae_norm_eq_one_of_hasLaw (hφ q n)
  have hr_sq (n : Fin 2) : Integrable (fun ω ↦ ‖h_r n ω‖ ^ 2) μ :=
    (hh_r n).integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure 1)
  have hS_sq_int (q : Fin 2) : Integrable (fun ω ↦ ‖S q ω‖ ^ 2) μ := by
    refine ((hr_sq 0).add (hr_sq 1)).const_mul 2 |>.mono'
      ((((((hφ q 0).aemeasurable.aestronglyMeasurable.mul
        (hh_r 0).aemeasurable.aestronglyMeasurable.star).add
        ((hφ q 1).aemeasurable.aestronglyMeasurable.mul
          (hh_r 1).aemeasurable.aestronglyMeasurable.star)).norm).pow 2)) ?_
    filter_upwards [hae_phi q 0, hae_phi q 1] with ω hp0 hp1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖S q ω‖ ≤ ‖h_r 0 ω‖ + ‖h_r 1 ω‖ :=
      (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul, hp0, one_mul, norm_star]) (by rw [norm_mul, hp1, one_mul, norm_star]))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    change _ ≤ 2 * (‖h_r 0 ω‖ ^ 2 + ‖h_r 1 ω‖ ^ 2)
    nlinarith [sq_nonneg (‖h_r 0 ω‖ - ‖h_r 1 ω‖)]
  have hM2_int : Integrable M2 μ :=
    ((hS_sq_int 0).add (hS_sq_int 1)).mono'
      ((hS_sq_int 0).aestronglyMeasurable.sup (hS_sq_int 1).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [M2]; rw [Real.norm_of_nonneg (le_max_iff.mpr (Or.inl (sq_nonneg _)))]
        exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _)))
  let ψ : Fin 2 → Ω → ℂ := fun q ω ↦ φ q 0 ω * star (φ q 1 ω)
  have hψ_law (q : Fin 2) : HasLaw (ψ q) unitPhaseMeasure μ := by
    have hm : Measurable (fun p : ℂ × ℂ ↦ p.1 * star p.2) := by fun_prop
    refine (HasLaw.mk hm.aemeasurable ?_).comp ((hφ_ind q).hasLaw_prod (hφ q 0) (hφ q 1))
    ext s hs
    rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
    have hae : ∀ᵐ x ∂unitPhaseMeasure, unitPhaseMeasure
        (Prod.mk x ⁻¹' ((fun p : ℂ × ℂ ↦ p.1 * star p.2) ⁻¹' s)) = unitPhaseMeasure s := by
      filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with x hx
      have hmap : unitPhaseMeasure.map (fun y : ℂ ↦ x * star y) = unitPhaseMeasure := by
        rw [show (fun y : ℂ ↦ x * star y) = fun y ↦ star y * x from funext fun _ ↦ mul_comm _ _]
        exact map_mul_star_unitPhaseMeasure hx
      nth_rw 2 [← hmap]
      rw [Measure.map_apply (by fun_prop : Measurable fun y : ℂ ↦ x * star y) hs]; rfl
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  let P2 : Measure (Fin 2 → ℂ) := Measure.pi (fun _ : Fin 2 ↦ unitPhaseMeasure)
  have _ : IsProbabilityMeasure P2 := Measure.pi.instIsProbabilityMeasure _
  have hΨ_law : HasLaw (fun ω ↦ ![ψ 0 ω, ψ 1 ω]) P2 μ := by
    have hm : AEMeasurable (fun ω ↦ ![ψ 0 ω, ψ 1 ω]) μ :=
      (by fun_prop : Measurable fun p : ℂ × ℂ ↦ ![p.1, p.2]).comp_aemeasurable
        ((hψ_law 0).aemeasurable.prodMk (hψ_law 1).aemeasurable)
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply_of_aemeasurable hm (.univ_pi hs),
      show (fun ω ↦ ![ψ 0 ω, ψ 1 ω]) ⁻¹' (Set.univ.pi s) = (ψ 0 ⁻¹' s 0) ∩ (ψ 1 ⁻¹' s 1) by
        ext ω; simp [Fin.forall_fin_two],
      hψ_ind.measure_inter_preimage_eq_mul (s 0) (s 1) (hs 0) (hs 1), Fin.prod_univ_two]
    congr 1 <;> rw [← (hψ_law _).map_eq,
      Measure.map_apply_of_aemeasurable (hψ_law _).aemeasurable (hs _)]
  let G2 : Measure (ℂ × ℂ) := stdComplexGaussianMeasure.prod stdComplexGaussianMeasure
  have hjoint := hHΨ_ind.hasLaw_prod (hH_ind.hasLaw_prod
    (by simpa only [scaledComplexGaussianMeasure_one] using hh_r 0)
    (by simpa only [scaledComplexGaussianMeasure_one] using hh_r 1)) hΨ_law
  let g : (ℂ × ℂ) × (Fin 2 → ℂ) → ℝ := fun ⟨h, p⟩ ↦ ‖h.1‖ * ‖h.2‖ *
    max ((star (p 0) * unitDir (h.1 * star h.2)).re) ((star (p 1) * unitDir (h.1 * star h.2)).re)
  have hM2_ae : M2 =ᵐ[μ] fun ω ↦
      ‖h_r 0 ω‖ ^ 2 + ‖h_r 1 ω‖ ^ 2 + 2 * g ((h_r 0 ω, h_r 1 ω), ![ψ 0 ω, ψ 1 ω]) := by
    filter_upwards [hae_phi 0 0, hae_phi 0 1, hae_phi 1 0, hae_phi 1 1] with ω hp00 hp01 hp10 hp11
    have hSq (q : Fin 2) : ‖S q ω‖ ^ 2 = ‖h_r 0 ω‖ ^ 2 + ‖h_r 1 ω‖ ^ 2 + 2 * (‖h_r 0 ω‖ *
        ‖h_r 1 ω‖ * (star (ψ q ω) * unitDir (h_r 0 ω * star (h_r 1 ω))).re) := by
      have hq (i : Fin 2) : ‖φ q i ω‖ = 1 := by fin_cases q <;> fin_cases i <;> assumption
      have hu1 : φ q 1 ω * star (φ q 1 ω) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', hq 1]; norm_num
      have hmul : S q ω = φ q 1 ω * (ψ q ω * star (h_r 0 ω) + star (h_r 1 ω)) := by
        dsimp only [S, ψ]
        calc φ q 0 ω * star (h_r 0 ω) + φ q 1 ω * star (h_r 1 ω)
            = φ q 0 ω * (φ q 1 ω * star (φ q 1 ω)) * star (h_r 0 ω) +
                φ q 1 ω * star (h_r 1 ω) := by rw [hu1, mul_one]
          _ = _ := by ring
      have hψq : ‖ψ q ω‖ = 1 := by dsimp only [ψ]; rw [norm_mul, norm_star, hq 0, hq 1, mul_one]
      rw [hmul, norm_mul, hq 1, one_mul, norm_sq_phase_mul_add hψq]; ring
    dsimp only [M2]
    rw [hSq 0, hSq 1, max_add_add_left, ← mul_max_of_nonneg _ _ two_pos.le,
      ← mul_max_of_nonneg _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    simp [g]
  have hg_meas : Measurable g := by
    change Measurable (fun x : (ℂ × ℂ) × (Fin 2 → ℂ) ↦ ‖x.1.1‖ * ‖x.1.2‖ * max
      ((star (x.2 0) * unitDir (x.1.1 * star x.1.2)).re)
      ((star (x.2 1) * unitDir (x.1.1 * star x.1.2)).re))
    have hud : Measurable (fun x : (ℂ × ℂ) × (Fin 2 → ℂ) ↦ unitDir (x.1.1 * star x.1.2)) := by
      have hm_ud : Measurable unitDir := by
        rw [show unitDir = fun w : ℂ ↦ if w = 0 then 1 else w / (‖w‖ : ℂ) from funext unitDir_def]
        exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      exact hm_ud.comp (by fun_prop)
    refine (by fun_prop : Measurable fun x : (ℂ × ℂ) × (Fin 2 → ℂ) ↦ ‖x.1.1‖ * ‖x.1.2‖).mul
      (Measurable.max ?_ ?_) <;>
      refine Complex.continuous_re.measurable.comp (Measurable.mul ?_ hud)
    · exact continuous_star.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)
    · exact continuous_star.measurable.comp ((measurable_pi_apply 1).comp measurable_snd)
  have hg_int : Integrable g (G2.prod P2) := by
    have hae_P2 (q : Fin 2) : ∀ᵐ p : Fin 2 → ℂ ∂P2, ‖p q‖ = 1 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ unitPhaseMeasure) q).quasiMeasurePreserving.ae
        ae_norm_eq_one_unitPhaseMeasure
    refine ((integrable_norm_stdComplexGaussianMeasure.mul_prod
      integrable_norm_stdComplexGaussianMeasure).comp_fst P2).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd.ae (hae_P2 0)).and
      (Measure.quasiMeasurePreserving_snd.ae (hae_P2 1))] with x ⟨hx0, hx1⟩
    have hbd (q : Fin 2) (hq : ‖x.2 q‖ = 1) :
        |(star (x.2 q) * unitDir (x.1.1 * star x.1.2)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hq, norm_unitDir, mul_one])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_le.mpr
      ⟨le_max_of_le_left (abs_le.mp (hbd 0 hx0)).1,
        max_le (abs_le.mp (hbd 0 hx0)).2 (abs_le.mp (hbd 1 hx1)).2⟩)
  have hg_val : ∫ x, g x ∂(G2.prod P2) = 1 / Real.pi := by
    rw [integral_prod g hg_int]
    have hinner : ∀ h : ℂ × ℂ, ∫ p : Fin 2 → ℂ, g (h, p) ∂P2 =
        (‖h.1‖ * ‖h.2‖) * (4 / Real.pi ^ 2) := fun h ↦ by
      have hsup (p : Fin 2 → ℂ) : max ((star (p 0) * unitDir (h.1 * star h.2)).re)
          ((star (p 1) * unitDir (h.1 * star h.2)).re) = Finset.univ.sup'
            ⟨(0 : Fin 2), Finset.mem_univ _⟩ (fun q ↦ (star (p q) * unitDir (h.1 * star h.2)).re) :=
        le_antisymm (max_le (Finset.le_sup' (fun q : Fin 2 ↦ (star (p q) *
            unitDir (h.1 * star h.2)).re) (Finset.mem_univ 0))
          (Finset.le_sup' (fun q : Fin 2 ↦ (star (p q) * unitDir (h.1 * star h.2)).re)
            (Finset.mem_univ 1)))
          (Finset.sup'_le _ _ fun q _ ↦ by fin_cases q <;> simp)
      dsimp only [g]; rw [integral_const_mul]; congr 1; simp_rw [hsup]
      have hindep : iIndepFun (fun q (p : Fin 2 → ℂ) ↦ p q) P2 :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      rw [integral_max_re_star_mul_iid_unitPhaseMeasure (by decide : 1 ≤ 2) hindep
        (fun q ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ unitPhaseMeasure) q).hasLaw)
        (norm_unitDir _), randomTrainingGainCoeff_two]
    simp_rw [hinner]
    rw [integral_mul_const, integral_prod_mul (fun z : ℂ ↦ ‖z‖) (fun z : ℂ ↦ ‖z‖),
      integral_norm_stdComplexGaussianMeasure]
    field_simp [Real.pi_ne_zero]; rw [Real.sq_sqrt Real.pi_nonneg]; ring
  have h_val (n : Fin 2) : ∫ ω, ‖h_r n ω‖ ^ 2 ∂μ = 1 := by
    rw [show (fun ω ↦ ‖h_r n ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h_r n from rfl,
      (hh_r n).integral_comp (by fun_prop), integral_norm_sq_scaledComplexGaussianMeasure, one_pow]
  refine ⟨hM2_int, ?_⟩
  rw [integral_congr_ae hM2_ae,
    integral_three_add (hr_sq 0) (hr_sq 1) ((hjoint.integrable_fun_comp hg_int).const_mul 2),
    integral_const_mul, h_val 0, h_val 1,
    show ∫ ω, g ((h_r 0 ω, h_r 1 ω), ![ψ 0 ω, ψ 1 ω]) ∂μ = 1 / Real.pi by
      rw [← hg_val, ← hjoint.integral_comp hg_meas.aestronglyMeasurable]; rfl]
  ring

/-- Refutation of Proposition 2 (`eq4-23`, `bare_jrnl.tex:305-307`): the `O(N^2)` upper
bound `prop2RhsBound` is false under the full standing hypotheses `IsStandingSisoRandomModel`,
refuted at `(N, Q, P, ρ_r, ρ_d) = (2, 2, 1, 1, 1 / 10)`. -/
theorem disproof_proposition_2 :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        {N Q : ℕ}, 2 ≤ N → ∀ (hQ : 2 ≤ Q), ∀ {P ρ_r ρ_d : ℝ},
        0 < P → 0 < ρ_r → 0 < ρ_d →
        ∀ {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ},
        IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ →
        sisoRandomTrainingPower μ (le_trans (by decide) hQ) P h_r h_d φ ≤
          prop2RhsBound P N Q ρ_r ρ_d) := by
  intro hall
  have hc : (0 : ℝ) < 1 / 10 := by norm_num
  let μ := canonicalSisoMeasure 2 2 1 (1 / 10)
  let h_r : Fin 2 → (SisoRandomVarIndex 2 2 → ℂ) → ℂ := fun n ω ↦ ω (.inl n)
  let h_d : (SisoRandomVarIndex 2 2 → ℂ) → ℂ := fun ω ↦ ω (.inr (.inl ()))
  let φ : Fin 2 → Fin 2 → (SisoRandomVarIndex 2 2 → ℂ) → ℂ :=
    fun q n ω ↦ ω (.inr (.inr (q, n)))
  have hModel := isStandingSisoRandomModel_canonical 2 2 1 (1 / 10)
  have _ : IsProbabilityMeasure μ := hModel.isProbability
  have hbad := hall (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) one_pos one_pos hc hModel
  let S : Fin 2 → (SisoRandomVarIndex 2 2 → ℂ) → ℂ :=
    fun q ω ↦ φ q 0 ω * star (h_r 0 ω) + φ q 1 ω * star (h_r 1 ω)
  let q_hat : (SisoRandomVarIndex 2 2 → ℂ) → Fin 2 := fun ω ↦
    argMaxRe (by decide : 1 ≤ 2) (fun q ↦ ((‖S q ω‖ ^ 2 : ℝ) : ℂ))
  let M2 : (SisoRandomVarIndex 2 2 → ℂ) → ℝ := fun ω ↦ max (‖S 0 ω‖ ^ 2) (‖S 1 ω‖ ^ 2)
  have hS_meas (q : Fin 2) : Measurable (S q) := by fun_prop
  have hq_meas : Measurable q_hat :=
    (measurable_argMaxRe (by decide : 1 ≤ 2)).comp (measurable_pi_iff.mpr fun q ↦ by fun_prop)
  let S_hat : (SisoRandomVarIndex 2 2 → ℂ) → ℂ := fun ω ↦ S (q_hat ω) ω
  have hS_hat_meas : Measurable S_hat := by
    rw [show S_hat = fun ω ↦ ∑ q : Fin 2, if q = q_hat ω then S q ω else 0 from
      funext fun ω ↦ by simp [S_hat]]
    exact Finset.measurable_sum Finset.univ fun q _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_const hq_meas) (hS_meas q) measurable_const
  have hM2_eq (ω : SisoRandomVarIndex 2 2 → ℂ) : M2 ω = ‖S_hat ω‖ ^ 2 := by
    have hle (q : Fin 2) : ‖S q ω‖ ^ 2 ≤ ‖S_hat ω‖ ^ 2 := by
      simpa only [Complex.ofReal_re] using
        le_re_argMaxRe (by decide : 1 ≤ 2) (fun r ↦ ((‖S r ω‖ ^ 2 : ℝ) : ℂ)) q
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    obtain ⟨q, hq⟩ : ∃ q : Fin 2, q_hat ω = q := ⟨q_hat ω, rfl⟩
    fin_cases q <;> simp [S_hat, hq, M2]
  have hmeas_fam : ∀ i : SisoRandomVarIndex 2 2,
      Measurable (sisoRandomVarFamily h_r h_d φ i) := fun i ↦ by
    rcases i with n | ⟨⟨⟩ | ⟨q, n⟩⟩
    · rw [sisoRandomVarFamily_apply_inl]; exact measurable_pi_apply _
    · rw [sisoRandomVarFamily_apply_inr_inl]; exact measurable_pi_apply _
    · rw [sisoRandomVarFamily_apply_inr_inr]; exact measurable_pi_apply _
  have hind : S_hat ⟂ᵢ[μ] h_d := by
    let T1 : Finset (SisoRandomVarIndex 2 2) :=
      {.inl 0, .inl 1, .inr (.inr (0, 0)), .inr (.inr (0, 1)), .inr (.inr (1, 0)),
        .inr (.inr (1, 1))}
    let T2 : Finset (SisoRandomVarIndex 2 2) := {.inr (.inl ())}
    let f1 : (T1 → ℂ) → ℂ := fun v ↦
      let s0 := v ⟨.inr (.inr (0, 0)), by decide⟩ * star (v ⟨.inl 0, by decide⟩) +
        v ⟨.inr (.inr (0, 1)), by decide⟩ * star (v ⟨.inl 1, by decide⟩)
      let s1 := v ⟨.inr (.inr (1, 0)), by decide⟩ * star (v ⟨.inl 0, by decide⟩) +
        v ⟨.inr (.inr (1, 1)), by decide⟩ * star (v ⟨.inl 1, by decide⟩)
      let idx := argMaxRe (by decide : 1 ≤ 2)
        (fun q : Fin 2 ↦ ((if q = 0 then ‖s0‖ ^ 2 else ‖s1‖ ^ 2 : ℝ) : ℂ))
      if idx = 0 then s0 else s1
    have hf1 : Measurable f1 := by
      have hm_idx : Measurable (fun v : T1 → ℂ ↦
          argMaxRe (by decide : 1 ≤ 2) (fun q : Fin 2 ↦
            ((if q = 0 then ‖v ⟨.inr (.inr (0, 0)), by decide⟩ * star (v ⟨.inl 0, by decide⟩) +
                v ⟨.inr (.inr (0, 1)), by decide⟩ * star (v ⟨.inl 1, by decide⟩)‖ ^ 2
              else ‖v ⟨.inr (.inr (1, 0)), by decide⟩ * star (v ⟨.inl 0, by decide⟩) +
                v ⟨.inr (.inr (1, 1)), by decide⟩ * star (v ⟨.inl 1, by decide⟩)‖ ^ 2 : ℝ) : ℂ))) :=
        (measurable_argMaxRe (by decide : 1 ≤ 2)).comp (measurable_pi_iff.mpr fun q ↦ by
          by_cases hq0 : q = 0 <;> simp only [hq0, ite_true, ite_false] <;> fun_prop)
      refine Measurable.ite (measurableSet_eq_fun hm_idx measurable_const) ?_ ?_ <;> fun_prop
    have hc1 : f1 ∘ (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i.1 ω) = S_hat := by
      funext ω
      have hvec : (fun q : Fin 2 ↦ ((if q = 0 then ‖S 0 ω‖ ^ 2 else ‖S 1 ω‖ ^ 2 : ℝ) : ℂ)) =
          fun q ↦ ((‖S q ω‖ ^ 2 : ℝ) : ℂ) := funext fun q ↦ by fin_cases q <;> rfl
      dsimp only [Function.comp_apply, S_hat, q_hat, f1]
      simp only [sisoRandomVarFamily_apply_inl, sisoRandomVarFamily_apply_inr_inr]
      change (if argMaxRe (by decide : 1 ≤ 2) (fun q ↦ ((if q = 0 then ‖S 0 ω‖ ^ 2
          else ‖S 1 ω‖ ^ 2 : ℝ) : ℂ)) = 0 then S 0 ω else S 1 ω) = S _ ω
      rw [hvec]
      generalize argMaxRe (by decide : 1 ≤ 2) (fun q ↦ ((‖S q ω‖ ^ 2 : ℝ) : ℂ)) = q
      fin_cases q <;> rfl
    have hc2 : (fun v : T2 → ℂ ↦ v ⟨.inr (.inl ()), by decide⟩) ∘
        (fun ω i ↦ sisoRandomVarFamily h_r h_d φ i.1 ω) = h_d :=
      funext fun ω ↦ by simp [sisoRandomVarFamily_apply_inr_inl, h_d]
    have hind_comp := (hModel.indep.indepFun_finset T1 T2 (by decide) hmeas_fam).comp hf1
      (measurable_pi_apply (⟨.inr (.inl ()), by decide⟩ : T2))
    rwa [hc1, hc2] at hind_comp
  have hM2_pair : Integrable M2 μ ∧ ∫ ω, M2 ω ∂μ = 2 + 2 / Real.pi := by
    have hHΨ_ind : (fun ω ↦ (h_r 0 ω, h_r 1 ω)) ⟂ᵢ[μ]
        fun ω ↦ ![φ 0 0 ω * star (φ 0 1 ω), φ 1 0 ω * star (φ 1 1 ω)] := by
      let T1 : Finset (SisoRandomVarIndex 2 2) := {.inl 0, .inl 1}
      let T2 : Finset (SisoRandomVarIndex 2 2) :=
        {.inr (.inr (0, 0)), .inr (.inr (0, 1)), .inr (.inr (1, 0)), .inr (.inr (1, 1))}
      have hcomp := (hModel.indep.indepFun_finset T1 T2 (by decide) hmeas_fam).comp
        (by fun_prop : Measurable fun v : T1 → ℂ ↦ (v ⟨.inl 0, by decide⟩, v ⟨.inl 1, by decide⟩))
        (by fun_prop : Measurable fun v : T2 → ℂ ↦
          ![v ⟨.inr (.inr (0, 0)), by decide⟩ * star (v ⟨.inr (.inr (0, 1)), by decide⟩),
            v ⟨.inr (.inr (1, 0)), by decide⟩ * star (v ⟨.inr (.inr (1, 1)), by decide⟩)])
      rwa [show _ ∘ _ = fun ω ↦ (h_r 0 ω, h_r 1 ω) from
            funext fun ω ↦ by simp [sisoRandomVarFamily_apply_inl, h_r],
          show _ ∘ _ = fun ω ↦ ![φ 0 0 ω * star (φ 0 1 ω), φ 1 0 ω * star (φ 1 1 ω)] from
            funext fun ω ↦ by simp [sisoRandomVarFamily_apply_inr_inr, φ]] at hcomp
    have hψ_ind : (fun ω ↦ φ 0 0 ω * star (φ 0 1 ω)) ⟂ᵢ[μ]
        fun ω ↦ φ 1 0 ω * star (φ 1 1 ω) := by
      let T1 : Finset (SisoRandomVarIndex 2 2) := {.inr (.inr (0, 0)), .inr (.inr (0, 1))}
      let T2 : Finset (SisoRandomVarIndex 2 2) := {.inr (.inr (1, 0)), .inr (.inr (1, 1))}
      have hcomp := (hModel.indep.indepFun_finset T1 T2 (by decide) hmeas_fam).comp
        (by fun_prop : Measurable fun v : T1 → ℂ ↦
          v ⟨.inr (.inr (0, 0)), by decide⟩ * star (v ⟨.inr (.inr (0, 1)), by decide⟩))
        (by fun_prop : Measurable fun v : T2 → ℂ ↦
          v ⟨.inr (.inr (1, 0)), by decide⟩ * star (v ⟨.inr (.inr (1, 1)), by decide⟩))
      rwa [show _ ∘ _ = fun ω ↦ φ 0 0 ω * star (φ 0 1 ω) from
            funext fun ω ↦ by simp [sisoRandomVarFamily_apply_inr_inr, φ],
          show _ ∘ _ = fun ω ↦ φ 1 0 ω * star (φ 1 1 ω) from
            funext fun ω ↦ by simp [sisoRandomVarFamily_apply_inr_inr, φ]] at hcomp
    have hH_ind : h_r 0 ⟂ᵢ[μ] h_r 1 := by
      simpa only [sisoRandomVarFamily_apply_inl] using
        hModel.indep.indepFun (by decide : (.inl 0 : SisoRandomVarIndex 2 2) ≠ .inl 1)
    have hφ_ind (q : Fin 2) : φ q 0 ⟂ᵢ[μ] φ q 1 := by
      simpa only [sisoRandomVarFamily_apply_inr_inr] using
        hModel.indep.indepFun (by intro h; simp at h :
          (.inr (.inr (q, 0)) : SisoRandomVarIndex 2 2) ≠ .inr (.inr (q, 1)))
    exact integral_two_phase_sum_gain hModel.law_hr hModel.law_phi hH_ind hφ_ind hψ_ind hHΨ_ind
  obtain ⟨hM2_int, hM2_val⟩ := hM2_pair
  have hS_hat_sq_int : Integrable (fun ω ↦ ‖S_hat ω‖ ^ 2) μ :=
    hM2_int.congr (Filter.Eventually.of_forall hM2_eq)
  have hS_hat_int : Integrable S_hat μ :=
    (hM2_int.add (integrable_const (1 : ℝ))).mono' hS_hat_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        change ‖S_hat ω‖ ≤ M2 ω + 1; rw [hM2_eq ω]; nlinarith [sq_nonneg (‖S_hat ω‖ - 1)])
  have hhd_sq_int : Integrable (fun ω ↦ ‖h_d ω‖ ^ 2) μ :=
    hModel.law_hd.integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure (1 / 10))
  have hhd_int : Integrable h_d μ :=
    hModel.law_hd.integrable_fun_comp (integrable_id_scaledComplexGaussianMeasure (1 / 10))
  have hcross_int : Integrable (fun ω ↦ 2 * (S_hat ω * h_d ω).re) μ :=
    ((hind.integrable_mul hS_hat_int hhd_int).re).const_mul 2
  have hpt_le (ω : SisoRandomVarIndex 2 2 → ℂ) :
      ‖S_hat ω‖ ^ 2 + ‖h_d ω‖ ^ 2 + 2 * (S_hat ω * h_d ω).re ≤
        sisoMaxChannelGain (by decide : 1 ≤ 2) (fun n ↦ h_r n ω) (h_d ω)
          (fun q n ↦ φ q n ω) := by
    have hle := Finset.le_sup'
      (fun q : Fin 2 ↦ ‖(∑ n : Fin 2, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2)
      (Finset.mem_univ (q_hat ω))
    have hexp : ‖S_hat ω + star (h_d ω)‖ ^ 2 =
        ‖S_hat ω‖ ^ 2 + ‖h_d ω‖ ^ 2 + 2 * (S_hat ω * h_d ω).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.star_def,
        Complex.normSq_conj, Complex.conj_conj]
    rw [← hexp]
    simpa only [sisoMaxChannelGain_def, S_hat, S, Fin.sum_univ_two] using hle
  have hgain_int : Integrable (fun ω ↦ sisoMaxChannelGain (by decide : 1 ≤ 2)
      (fun n ↦ h_r n ω) (h_d ω) (fun q n ↦ φ q n ω)) μ := by
    have hae_phi (q n : Fin 2) : ∀ᵐ ω ∂μ, ‖φ q n ω‖ = 1 :=
      ae_norm_eq_one_of_hasLaw (hModel.law_phi q n)
    have hhr_sq (n : Fin 2) : Integrable (fun ω ↦ ‖h_r n ω‖ ^ 2) μ :=
      (hModel.law_hr n).integrable_fun_comp (integrable_norm_sq_scaledComplexGaussianMeasure 1)
    have harg_meas : Measurable (fun ω : SisoRandomVarIndex 2 2 → ℂ ↦
        ((fun n ↦ h_r n ω), h_d ω, fun q n ↦ φ q n ω)) :=
      (measurable_pi_iff.mpr fun n ↦
        measurable_pi_apply (Sum.inl n : SisoRandomVarIndex 2 2)).prodMk
        ((measurable_pi_apply (Sum.inr (.inl ()) : SisoRandomVarIndex 2 2)).prodMk
          (measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun n ↦
            measurable_pi_apply (Sum.inr (.inr (q, n)) : SisoRandomVarIndex 2 2)))
    refine (((hhr_sq 0).add (hhr_sq 1)).add hhd_sq_int).const_mul 3 |>.mono'
      ((measurable_sisoMaxChannelGain (by decide : 1 ≤ 2)).comp harg_meas).aestronglyMeasurable ?_
    filter_upwards [hae_phi 0 0, hae_phi 0 1, hae_phi 1 0, hae_phi 1 1] with
          ω hp00 hp01 hp10 hp11
    rw [Real.norm_of_nonneg (sisoMaxChannelGain_nonneg (by decide : 1 ≤ 2) _ _ _),
      sisoMaxChannelGain_def]
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    have hq (i : Fin 2) : ‖φ q i ω‖ = 1 := by fin_cases q <;> fin_cases i <;> assumption
    have hle : ‖(∑ n : Fin 2, φ q n ω * star (h_r n ω)) + star (h_d ω)‖ ≤
        ‖h_r 0 ω‖ + ‖h_r 1 ω‖ + ‖h_d ω‖ := by
      rw [Fin.sum_univ_two]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (by rw [norm_mul, hq 0, one_mul, norm_star])
          (by rw [norm_mul, hq 1, one_mul, norm_star]))) (by simp))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    change _ ≤ 3 * (‖h_r 0 ω‖ ^ 2 + ‖h_r 1 ω‖ ^ 2 + ‖h_d ω‖ ^ 2)
    nlinarith [sq_nonneg (‖h_r 0 ω‖ - ‖h_r 1 ω‖), sq_nonneg (‖h_r 0 ω‖ - ‖h_d ω‖),
      sq_nonneg (‖h_r 1 ω‖ - ‖h_d ω‖)]
  have hLHS_ge : 2 + 1 / 100 + 2 / Real.pi ≤
      sisoRandomTrainingPower μ (by decide : 1 ≤ 2) 1 h_r h_d φ := by
    have hlow_int : Integrable (fun ω ↦ ‖S_hat ω‖ ^ 2 + ‖h_d ω‖ ^ 2 +
        2 * (S_hat ω * h_d ω).re) μ := (hS_hat_sq_int.add hhd_sq_int).add hcross_int
    have hmono := integral_mono hlow_int hgain_int hpt_le
    have hcross_zero : ∫ ω, 2 * (S_hat ω * h_d ω).re ∂μ = 0 := by
      have hmul_int : Integrable (fun ω ↦ S_hat ω * h_d ω) μ :=
        hind.integrable_mul hS_hat_int hhd_int
      rw [integral_const_mul, show (fun ω ↦ (S_hat ω * h_d ω).re) =
            fun ω ↦ RCLike.re (S_hat ω * h_d ω) from rfl, integral_re hmul_int,
        hind.integral_fun_mul_eq_mul_integral hS_hat_meas.aestronglyMeasurable
          (measurable_pi_apply _).aestronglyMeasurable,
        hModel.law_hd.integral_eq, integral_id_scaledComplexGaussianMeasure, mul_zero,
        RCLike.re_to_complex, Complex.zero_re, mul_zero]
    have hhd_val : ∫ ω, ‖h_d ω‖ ^ 2 ∂μ = 1 / 100 := by
      rw [show (fun ω ↦ ‖h_d ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h_d from rfl,
        hModel.law_hd.integral_comp (by fun_prop), integral_norm_sq_scaledComplexGaussianMeasure]
      norm_num
    rw [integral_three_add hS_hat_sq_int hhd_sq_int hcross_int,
      show ∫ ω, ‖S_hat ω‖ ^ 2 ∂μ = 2 + 2 / Real.pi by simp_rw [← hM2_eq]; exact hM2_val,
      hhd_val, hcross_zero, add_zero] at hmono
    rw [sisoRandomTrainingPower_def, one_mul]; linarith
  have hRHS_eq : prop2RhsBound 1 2 2 1 (1 / 10) =
      2 + 1 / 100 + 4 / (10 * Real.pi) + 8 / Real.pi ^ 3 := by
    rw [prop2RhsBound_def, randomTrainingGainCoeff_two]; field_simp [Real.pi_ne_zero]; ring
  have hlt : prop2RhsBound 1 2 2 1 (1 / 10) < 2 + 1 / 100 + 2 / Real.pi := by
    rw [hRHS_eq]
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hdiff : 2 / Real.pi - (4 / (10 * Real.pi) + 8 / Real.pi ^ 3) =
        (8 * Real.pi ^ 2 - 40) / (5 * Real.pi ^ 3) := by field_simp [Real.pi_ne_zero]; ring
    have hpos : 0 < (8 * Real.pi ^ 2 - 40) / (5 * Real.pi ^ 3) :=
      div_pos (by linarith) (mul_pos (by norm_num) (pow_pos Real.pi_pos 3))
    linarith
  linarith

/-- Refutation of Appendix B intermediate inequality `eq4-24` (`bare_jrnl.tex:813`):
under `N = 2, Q = 2, ρ_r = 1, ρ_d = 1 / 10`, the LHS `E[max_q ‖...‖^2]` strictly exceeds the
elementwise RHS `E[‖∑ n, φ (q_hat n) n * star (h_r n) + star h_d‖^2]`. -/
theorem disproof_eq4_24 :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
        {N Q : ℕ}, 2 ≤ N → ∀ (hQ : 2 ≤ Q), ∀ {ρ_r ρ_d : ℝ},
        0 < ρ_r → 0 < ρ_d →
        ∀ {h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {φ : Fin Q → Fin N → Ω → ℂ},
        IsStandingSisoRandomModel μ N Q ρ_r ρ_d h_r h_d φ →
        let q_hat : Fin N → Ω → Fin Q :=
          fun n ω ↦ argMaxSqOnElem (le_trans (by decide) hQ) (h_r n ω) (h_d ω) (fun q ↦ φ q n ω)
        ∫ ω, sisoMaxChannelGain (le_trans (by decide) hQ) (fun n ↦ h_r n ω) (h_d ω)
            (fun q n ↦ φ q n ω) ∂μ ≤
          ∫ ω, ‖(∑ n : Fin N, φ (q_hat n ω) n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2 ∂μ) := by
  intro hall
  refine disproof_proposition_2 fun {Ω} _ μ {N Q} hN hQ {P ρ_r ρ_d} hP hρr hρd h_r h_d φ hModel ↦ ?_
  have h1 := hall hN hQ hρr hρd hModel
  have hrhs := elementwise_nq_training_power_eq (le_trans (by decide) hN)
    (le_trans (by decide) hQ) P hρr.le hρd hModel
  dsimp only at h1 hrhs
  rw [sisoRandomTrainingPower_def, prop2RhsBound_def, ← hrhs]
  exact mul_le_mul_of_nonneg_left h1 hP.le

end Papers.arxiv_2105_14484

end

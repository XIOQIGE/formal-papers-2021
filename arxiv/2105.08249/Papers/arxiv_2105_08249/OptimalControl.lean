module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bokalo, O. Sus, "Optimal Control
   Problems for Evolutionary Variational Inequalities with Volterra type Operators",
   arXiv:2105.08249, https://arxiv.org/abs/2105.08249. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08249.ControlSpace
public import Papers.arxiv_2105_08249.InitialValueProblem

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.WeakStarCompactness
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Papers.arxiv_2105_08249.SubdifferentialEvolution
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Optimal Control for Evolutionary Variational Inequalities with Volterra Operators

Formalizes Sections 4 and 5 of M. Bokalo and O. Sus, *Optimal Control Problems for Evolutionary
Variational Inequalities with Volterra type Operators* (`arXiv:2105.08249`), proving Theorem 3
on the existence of an optimal control completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08249.stateTrajectory`: unique continuous `H`-valued state trajectory
  `y(u) ∈ C([0, T]; H)` solving `P(Φ, 𝓑, f + C u, y₀)`.
* `Papers.arxiv_2105_08249.stateTrajectory_solves_and_energy_estimate`: exact characterization
  and uniform a priori energy estimate for `stateTrajectory`.
* `Papers.arxiv_2105_08249.exists_optimalControl`: **Theorem 3** for an
  arbitrary reflexive control Banach space `U`.
* `exists_optimalControl_weightedControlSpace`: **Theorem 3** specialized directly to the
  paper's weighted control Hilbert space
  `U = L^2_ω(0, T; H*)` (`WeightedControlSpace H_ctrl T ω`).
* `Papers.arxiv_2105_08249.exists_joint_nonvacuous_optimalControl`: joint intended-domain
  non-vacuity witness instantiating the full hypothesis bundle of Theorem 3 on the
  infinite-dimensional evolution triple `ℓ²(ℕ) ↪ ℓ²(ℕ)` (`diagCompactEmbedding`), the nonlinear
  obstacle potential `lpTwoObstaclePotential p`, a nonzero Volterra integral operator, and a
  nontrivial weighted control space with strictly positive optimal cost.

## Source correspondence

* Section 4 (`y(u)`, `\label{Equation21}`–`\label{Equation23}`):
  `stateTrajectory`, `stateTrajectory_solves_and_energy_estimate`.
* Sections 4–5: `exists_optimalControl`,
  `exists_optimalControl_weightedControlSpace`, `exists_joint_nonvacuous_optimalControl`.

## Formalization Notes

Condition `(𝒜₄)` in Section 3 (`arXiv:2105.08249`) states that `𝓑` is a bounded linear operator,
whereas Remark 3 asserts that nonlinear Nemytskii–Volterra operators satisfy `(𝒜₄)`. Theorem 3 is
proved under `IsVolterraLipschitz` (omitting unused linearity), which holds for both linear integral
operators and nonlinear Carathéodory Nemytskii–Volterra operators; see
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2105_08249

section StateMapping

variable {V H U : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The unique continuous `H`-valued state trajectory `y(u) ∈ C([0, T]; H)` associated to a control
`u ∈ U` by solving the initial value problem `P(Φ, 𝓑, f + C u, y₀)`. -/
def stateTrajectory
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : U →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ) (u : U) : C(Icc (0 : ℝ) T, H) :=
  (existsUnique_isVolterraInclusionSol_and_energy_estimate hrefl hT hι hconv hlsc hcoerc hvol
    (f + C u) hy₀).choose.toContinuousMap hT
    (one_lt_two.trans_le (isCoercivePotential_iff.mp hcoerc).2.1)

/-- The `W_p^1(0, T; V)` solution associated to `u` together with its continuous `H`-trace,
`H^1(0, T; H)` time derivative `v`, `L^2(0, T; H)` subdifferential selection `g`, and the explicit
energy estimate. -/
theorem stateTrajectory_solves_and_energy_estimate
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : U →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ) (u : U) :
    let hp : 1 < p := one_lt_two.trans_le (isCoercivePotential_iff.mp hcoerc).2.1
    let yC := stateTrajectory hrefl hT hι hconv hlsc hcoerc hvol C f hy₀ u
    ∃ y : Wp1Evolution ι T p,
      y.toContinuousMap hT hp = yC ∧
      IsVolterraInclusionSol hT ι Φ p B (fun t ↦ ι.gelfandDual ((f + C u) t)) (ι y₀) y ∧
      MemLp (y.value : ℝ → V) ∞ (volume.restrict (Ioo (0 : ℝ) T)) ∧
      ∃ v g : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)),
        (∀ t : Icc (0 : ℝ) T, yC t = ι y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v s) ∧
        ((y.timeDeriv : ℝ → StrongDual ℝ V) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ ι.gelfandDual (v t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          ι.gelfandDual (g t) ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ (y.value t) ∧
          v t + g t + B yC t = (f + C u) t) ∧
        ‖yC‖ ^ 2 +
          (eLpNorm (fun t ↦ ‖y.value t‖ ^ p) ∞ (volume.restrict (Ioo (0 : ℝ) T))).toReal +
          ∫ t in Ioo (0 : ℝ) T, ‖v t‖ ^ 2 ≤
          energyBoundConst K L T *
            (‖ι y₀‖ ^ 2 + (Φ y₀).toReal + ∫ t in Ioo (0 : ℝ) T, ‖(f + C u) t‖ ^ 2) := by
  have hex := existsUnique_isVolterraInclusionSol_and_energy_estimate
    hrefl hT hι hconv hlsc hcoerc hvol (f + C u) hy₀
  refine ⟨hex.choose, rfl, hex.choose_spec.1, hex.choose_spec.2.2.1, ?_⟩
  rcases hex.choose_spec.2.2.2 with ⟨v, g, hv_int, hv_deriv, hg_eq, henergy⟩
  exact ⟨v, g, hv_int, hv_deriv, hg_eq, henergy⟩

end StateMapping

section OptimalControlHelpers

private lemma lp_two_norm_sq_eq_integral_Ioo {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    (u : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖u‖ ^ 2 = ∫ t in Ioo (0 : ℝ) T, ‖u t‖ ^ 2 := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h1 : ‖u‖ ^ 2 = ENNReal.toReal (∫⁻ t in Ioo (0 : ℝ) T, ‖u t‖ₑ ^ (2 : ℝ)) := by
    rw [Lp.norm_def, ← ENNReal.toReal_pow,
      ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top u)) _]
    · rw [← ENNReal.rpow_natCast,
        eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
        eLpNorm', ← ENNReal.rpow_mul, one_div, h_two]
      norm_num
    · have hlt : eLpNorm u 2 (volume.restrict (Ioo (0 : ℝ) T)) < ⊤ := Lp.eLpNorm_lt_top u
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable u),
        eLpNorm', h_two] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt |>.ne
  rw [h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable u).norm.pow 2)]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [← Real.rpow_natCast _ 2, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ofReal_norm]
  norm_cast

private lemma weak_subseq_of_reflexive_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {u : ℕ → E} {M : ℝ} (hu_bdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ u₀ : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E u₀)) := by
  have hcomp : IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) M) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M
  obtain ⟨_, ⟨u₀, -, rfl⟩, φ, hφ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp)
      (fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hu_bdd n)))
  exact ⟨u₀, φ, hφ, hlim⟩

private lemma tendsto_weak_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C : E →L[ℝ] F) {u : ℕ → E} {u₀ : E}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ F (C (u k))) atTop (𝓝 (toWeakSpace ℝ F (C u₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro ℓ
  simpa only [ContinuousLinearMap.comp_apply] using hu (ℓ.comp C)

private lemma memLp_comp_projIcc_aux {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    (w : C(Icc (0 : ℝ) T, H)) :
    MemLp (fun t ↦ w (projIcc 0 T hT.le t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  MemLp.of_bound (w.continuous.comp continuous_projIcc).aestronglyMeasurable ‖w‖
    (Eventually.of_forall fun _ ↦ w.norm_coe_le_norm _)

private lemma norm_Lp_from_pow_eLpNorm_top {V : Type*} [NormedAddCommGroup V]
    {T p M : ℝ} (hp : 1 < p) (hT : 0 < T)
    {y : Lp V (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))}
    (hy_top : MemLp (y : ℝ → V) ∞ (volume.restrict (Ioo 0 T)))
    (hpow_le : (eLpNorm (fun t ↦ ‖y t‖ ^ p) ∞ (volume.restrict (Ioo 0 T))).toReal ≤ M)
    (hM_nn : 0 ≤ M) :
    ‖y‖ ≤ T ^ (1 / p) * M ^ (1 / p) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow_meas : AEStronglyMeasurable (fun t ↦ ‖y t‖ ^ p) μ :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable y).norm
  have hpow_lt : eLpNorm (fun t ↦ ‖y t‖ ^ p) ∞ μ < ⊤ := by
    have h1 := hy_top.eLpNorm_lt_top
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable y),
      eLpNormEssSup_lt_top_iff_isBoundedUnder] at h1
    obtain ⟨C, hC⟩ := h1
    have hbd_ae : ∀ᵐ t ∂μ, ‖‖y t‖ ^ p‖ ≤ (C : ℝ) ^ p := by
      filter_upwards [hC] with t (ht : ‖y t‖₊ ≤ C)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) ht hp0.le
    exact (eLpNorm_le_of_ae_bound (p := ∞) hpow_meas hbd_ae).trans_lt (by simp)
  have hae : ∀ᵐ t ∂μ, ‖y t‖ ≤ M ^ (1 / p) := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun t ↦ ‖y t‖ ^ p) (μ := μ)] with t ht
    rw [← eLpNorm_exponent_top hpow_meas] at ht
    have hpow_t : ‖y t‖ ^ p ≤ M := by
      have hcoe : (‖‖y t‖ ^ p‖₊ : ℝ) ≤ M :=
        (ENNReal.toReal_mono hpow_lt.ne ht).trans hpow_le
      rwa [coe_nnNorm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] at hcoe
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow_t
      (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hbd := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) (Lp.aestronglyMeasurable y) hae
  rw [ENNReal.toReal_ofReal hp0.le, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    inv_eq_one_div, ENNReal.ofReal_rpow_of_nonneg hT.le (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)] at hbd
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
  rwa [← Lp.norm_def, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hT.le _)
    (Real.rpow_nonneg hM_nn _))] at hle

private lemma bddBelow_cost_and_minimizing_seq {U H : Type*}
    [NormedAddCommGroup U] [TopologicalSpace H] {T : ℝ}
    {G : C(Icc (0 : ℝ) T, H) → ℝ} (hG_bdd : BddBelow (range G))
    {μ : ℝ} (hμ : 0 < μ) (stateOf : U → C(Icc (0 : ℝ) T, H))
    {U_ad : Set U} (hU_ne : U_ad.Nonempty) :
    let J := costFunctional G μ stateOf
    BddBelow (J '' U_ad) ∧
      ∃ uSeq : ℕ → U, (∀ k, uSeq k ∈ U_ad) ∧
        Tendsto (fun k ↦ J (uSeq k)) atTop (𝓝 (sInf (J '' U_ad))) := by
  intro J
  obtain ⟨m_G, hm_G⟩ := hG_bdd
  have hJ_bdd : BddBelow (J '' U_ad) := by
    refine ⟨m_G, ?_⟩
    rintro _ ⟨u, -, rfl⟩
    have hm : m_G ≤ G (stateOf u) := hm_G (mem_range_self _)
    have hmu : 0 ≤ μ * ‖u‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
    change m_G ≤ G (stateOf u) + μ * ‖u‖ ^ 2
    linarith
  have hJ_ne : (J '' U_ad).Nonempty := hU_ne.image J
  have hex_k (k : ℕ) : ∃ u ∈ U_ad, J u < sInf (J '' U_ad) + 1 / ((k : ℝ) + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
      Real.lt_sInf_add_pos hJ_ne (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨u, hu, hlt⟩
  choose uSeq hu_mem hu_lt using hex_k
  refine ⟨hJ_bdd, uSeq, hu_mem, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (fun k ↦ csInf_le hJ_bdd (mem_image_of_mem J (hu_mem k)))
    (fun k ↦ (hu_lt k).le)

private lemma memLp_volterra_aux {H : Type*} [NormedAddCommGroup H]
    {T L : ℝ} {hT : 0 < T} {B : C(Icc (0 : ℝ) T, H) → ℝ → H}
    (hvol : IsVolterraLipschitz hT B L) (w : C(Icc (0 : ℝ) T, H)) :
    MemLp (B w) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  rcases isVolterraLipschitz_iff.mp hvol with ⟨hL, -, hB_meas, -⟩
  refine MemLp.of_bound (hB_meas w) (L * T * ‖w‖) ?_
  filter_upwards [hvol.ae_norm_le_integral w, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  have hint_le : ∫ s in (0 : ℝ)..t, ‖w (projIcc 0 T hT.le s)‖ ≤ T * ‖w‖ := by
    refine (intervalIntegral.integral_mono_on htIoo.1.le
      ((w.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 t)
      intervalIntegrable_const fun _ _ ↦ w.norm_coe_le_norm _).trans ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right htIoo.2.le (norm_nonneg w)
  exact ht.trans ((mul_le_mul_of_nonneg_left hint_le hL).trans_eq (mul_assoc L T ‖w‖).symm)

private lemma rpow_norm_sq_le_liminf_of_tendsto_toWeakSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E} {u₀ : E}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    ‖u₀‖ ^ 2 ≤ liminf (fun k ↦ ‖u k‖ ^ 2) atTop := by
  simpa only [Real.rpow_two] using
    TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace one_le_two hlim

private lemma unique_subdiff_volterra_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T L : ℝ} (hT : 0 < T) {ψ : H → EReal} {y₀ : H}
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    {h₀ : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {y₁ y₂ : C(Icc (0 : ℝ) T, H)}
    {v₁ v₂ g₁ g₂ : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hy₁ : ∀ t : Icc (0 : ℝ) T, y₁ t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v₁ s)
    (hy₂ : ∀ t : Icc (0 : ℝ) T, y₂ t = y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v₂ s)
    (hg₁ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g₁ t ∈ TauCeti.subdifferential (innerₗ H) ψ (y₁ (projIcc 0 T hT.le t)) ∧
      v₁ t + g₁ t + B y₁ t = h₀ t)
    (hg₂ : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g₂ t ∈ TauCeti.subdifferential (innerₗ H) ψ (y₂ (projIcc 0 T hT.le t)) ∧
      v₂ t + g₂ t + B y₂ t = h₀ t) :
    y₁ = y₂ := by
  let μ_t := volume.restrict (Ioo (0 : ℝ) T)
  have hL : 0 ≤ L := (isVolterraLipschitz_iff.mp hvol).1
  have hBLip := (isVolterraLipschitz_iff.mp hvol).2.2.2
  have hmem₁ := memLp_volterra_aux hvol y₁
  have hmem₂ := memLp_volterra_aux hvol y₂
  let h₁ : Lp H 2 μ_t := h₀ - hmem₁.toLp (B y₁)
  let h₂ : Lp H 2 μ_t := h₀ - hmem₂.toLp (B y₂)
  have heq₁ : ∀ᵐ t ∂μ_t,
      g₁ t ∈ TauCeti.subdifferential (innerₗ H) ψ (y₁ (projIcc 0 T hT.le t)) ∧
      v₁ t + g₁ t = h₁ t := by
    filter_upwards [hg₁, Lp.coeFn_sub h₀ (hmem₁.toLp _), hmem₁.coeFn_toLp]
      with t ⟨hgt, hveq⟩ hsub hbt
    refine ⟨hgt, ?_⟩
    rw [hsub, Pi.sub_apply, hbt, ← hveq]; abel
  have heq₂ : ∀ᵐ t ∂μ_t,
      g₂ t ∈ TauCeti.subdifferential (innerₗ H) ψ (y₂ (projIcc 0 T hT.le t)) ∧
      v₂ t + g₂ t = h₂ t := by
    filter_upwards [hg₂, Lp.coeFn_sub h₀ (hmem₂.toLp _), hmem₂.coeFn_toLp]
      with t ⟨hgt, hveq⟩ hsub hbt
    refine ⟨hgt, ?_⟩
    rw [hsub, Pi.sub_apply, hbt, ← hveq]; abel
  let φg : ℝ → ℝ :=
    fun s ↦ ‖y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)‖ ^ 2
  have hφg_cont : Continuous φg :=
    (((y₁.continuous.comp continuous_projIcc).sub
      (y₂.continuous.comp continuous_projIcc)).norm).pow 2
  have hφg_nn (s : ℝ) : 0 ≤ φg s := sq_nonneg _
  have hφg_bdd (s : ℝ) (_ : s ∈ Ioc (0 : ℝ) T) : φg s ≤ ‖y₁ - y₂‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((y₁ - y₂).norm_coe_le_norm _) 2
  have hgron_const : 0 ≤ L * (1 + T ^ 2) := mul_nonneg hL (by positivity)
  have hφg_gron : ∀ t ∈ Ioc (0 : ℝ) T,
      φg t ≤ 0 + L * (1 + T ^ 2) * ∫ s in Ioo (0 : ℝ) t, φg s := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have hstab := subdiff_evolution_stability hT hy₁ hy₂ heq₁ heq₂ ⟨t, htIcc⟩
    have ht_proj : projIcc 0 T hT.le t = ⟨t, htIcc⟩ := projIcc_of_mem hT.le htIcc
    have hsub_t : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
    have hdy_mem : MemLp (fun s ↦ y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)) 2 μ_t :=
      (memLp_comp_projIcc_aux hT y₁).sub (memLp_comp_projIcc_aux hT y₂)
    have hint_lhs : IntegrableOn (fun s ↦ 2 * ⟪h₁ s - h₂ s,
        y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ) (Ioo 0 t) :=
      Integrable.const_mul ((((Lp.memLp h₁).sub (Lp.memLp h₂)).integrable_inner (𝕜 := ℝ)
        hdy_mem).mono_measure (Measure.restrict_mono hsub_t le_rfl)) 2
    let C_rhs : ℝ := L * T * ∫ s in Ioo (0 : ℝ) t, φg s
    have hint_h : IntegrableOn φg (Ioo (0 : ℝ) t) :=
      hφg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun s ↦ L * φg s + C_rhs) (Ioo (0 : ℝ) t) :=
      (hint_h.const_mul L).add (integrableOn_const measure_Ioo_lt_top.ne)
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
        2 * ⟪h₁ s - h₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ ≤
          L * φg s + C_rhs := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t (Lp.coeFn_sub h₀ (hmem₁.toLp _)),
        ae_restrict_of_ae_restrict_of_subset hsub_t (Lp.coeFn_sub h₀ (hmem₂.toLp _)),
        ae_restrict_of_ae_restrict_of_subset hsub_t hmem₁.coeFn_toLp,
        ae_restrict_of_ae_restrict_of_subset hsub_t hmem₂.coeFn_toLp,
        ae_restrict_of_ae_restrict_of_subset hsub_t (hBLip y₁ y₂),
        ae_restrict_mem measurableSet_Ioo] with s hl₁ hl₂ hb₁ hb₂ hlip hsIoo
      have hdiff_s : h₁ s - h₂ s = -(B y₁ s - B y₂ s) := by
        change (h₀ - hmem₁.toLp (B y₁)) s - (h₀ - hmem₂.toLp (B y₂)) s = _
        rw [hl₁, hl₂, Pi.sub_apply, Pi.sub_apply, hb₁, hb₂]
        abel
      have hinner : ⟪h₁ s - h₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ ≤
          ‖B y₁ s - B y₂ s‖ * ‖y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)‖ := by
        rw [hdiff_s, inner_neg_left]
        exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      let I_s : ℝ := ∫ r in Ioo (0 : ℝ) s,
        ‖y₁ (projIcc 0 T hT.le r) - y₂ (projIcc 0 T hT.le r)‖
      have hB_norm : ‖B y₁ s - B y₂ s‖ ≤ L * I_s := by
        rwa [intervalIntegral.integral_of_le hsIoo.1.le, integral_Ioc_eq_integral_Ioo] at hlip
      have hIs_sq : I_s ^ 2 ≤ T * ∫ r in Ioo (0 : ℝ) t, φg r := by
        have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) s)) :=
          isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
        have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
        have hmem_s' : MemLp (fun r ↦
            ‖y₁ (projIcc 0 T hT.le r) - y₂ (projIcc 0 T hT.le r)‖)
            2 (volume.restrict (Ioo (0 : ℝ) s)) :=
          MemLp.of_bound
            ((((y₁.continuous.comp continuous_projIcc).sub
              (y₂.continuous.comp continuous_projIcc)).norm).aestronglyMeasurable)
            ‖y₁ - y₂‖
            (Eventually.of_forall fun _ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (y₁ - y₂).norm_coe_le_norm _)
        have hcs := hmem_s'.integral_norm_le_mul_eLpNorm one_le_two
        have hvol_s : (volume.restrict (Ioo (0 : ℝ) s)).real univ = s := by
          rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hsIoo.1.le, sub_zero]
        have heLp_sq : (eLpNorm (fun r ↦
            ‖y₁ (projIcc 0 T hT.le r) - y₂ (projIcc 0 T hT.le r)‖)
            2 (volume.restrict (Ioo (0 : ℝ) s))).toReal ^ 2 =
            ∫ r in Ioo (0 : ℝ) s, φg r := by
          rw [hmem_s'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
            ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
          norm_num [φg]
        have hcs' : I_s ≤ ∫ r in Ioo (0 : ℝ) s,
            ‖‖y₁ (projIcc 0 T hT.le r) - y₂ (projIcc 0 T hT.le r)‖‖ :=
          setIntegral_mono_on (hmem_s'.integrable one_le_two) (hmem_s'.integrable one_le_two).norm
            measurableSet_Ioo fun _ _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hcs2 : I_s ^ 2 ≤ s * ∫ r in Ioo (0 : ℝ) s, φg r := by
          have hmul := hcs'.trans hcs
          rw [← ENNReal.toReal_rpow, ← measureReal_def, hvol_s] at hmul
          have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hmul 2
          rw [mul_pow, heLp_sq, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hsIoo.1.le] at hsq
          norm_num at hsq; linarith
        have hmono : ∫ r in Ioo (0 : ℝ) s, φg r ≤ ∫ r in Ioo (0 : ℝ) t, φg r :=
          setIntegral_mono_set (hφg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (Eventually.of_forall hφg_nn) (Eventually.of_forall (Ioo_subset_Ioo_right hsIoo.2.le))
        exact hcs2.trans (mul_le_mul (hsIoo.2.le.trans ht.2) hmono (integral_nonneg hφg_nn) hT.le)
      have h2ab : 2 * (I_s *
          ‖y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)‖) ≤
          I_s ^ 2 + φg s := by
        dsimp only [φg]; nlinarith [sq_nonneg
          (I_s - ‖y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)‖)]
      calc 2 * ⟪h₁ s - h₂ s, y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ
          ≤ 2 * (L * I_s * ‖y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)‖) := by
            have h1 := mul_le_mul_of_nonneg_right hB_norm (norm_nonneg
              (y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)))
            linarith
        _ = L * (2 * (I_s * ‖y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)‖)) := by ring
        _ ≤ L * (I_s ^ 2 + φg s) := mul_le_mul_of_nonneg_left h2ab hL
        _ ≤ L * ((T * ∫ r in Ioo (0 : ℝ) t, φg r) + φg s) :=
            mul_le_mul_of_nonneg_left (by linarith) hL
        _ = L * φg s + C_rhs := by dsimp only [C_rhs]; ring
    have hmono := setIntegral_mono_ae_restrict hint_lhs hint_rhs hpt_ae
    have hint_eval : ∫ s in Ioo (0 : ℝ) t, (L * φg s + C_rhs) ≤
        L * (1 + T ^ 2) * ∫ s in Ioo (0 : ℝ) t, φg s := by
      rw [integral_add (hint_h.const_mul L) (integrableOn_const measure_Ioo_lt_top.ne),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioo_of_le ht.1.le,
        sub_zero, smul_eq_mul]
      have htr : t * C_rhs ≤ T * C_rhs :=
        mul_le_mul_of_nonneg_right ht.2
          (mul_nonneg (mul_nonneg hL hT.le) (integral_nonneg hφg_nn))
      calc L * (∫ s in Ioo (0 : ℝ) t, φg s) + t * C_rhs
          ≤ L * (∫ s in Ioo (0 : ℝ) t, φg s) + T * C_rhs := add_le_add_right htr _
        _ = L * (1 + T ^ 2) * ∫ s in Ioo (0 : ℝ) t, φg s := by dsimp only [C_rhs]; ring
    have hstab' : φg t ≤ 2 * ∫ s in Ioo (0 : ℝ) t, ⟪h₁ s - h₂ s,
        y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ := by
      dsimp only [φg]; rw [ht_proj]
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at hstab
      linarith
    have hmono' : 2 * ∫ s in Ioo (0 : ℝ) t, ⟪h₁ s - h₂ s,
        y₁ (projIcc 0 T hT.le s) - y₂ (projIcc 0 T hT.le s)⟫_ℝ ≤
        ∫ s in Ioo (0 : ℝ) t, (L * φg s + C_rhs) := by
      simpa only [integral_const_mul] using hmono
    linarith
  have hgron := ProbabilityTheory.gronwall_linear_Ioc le_rfl hgron_const
    hφg_cont.aestronglyMeasurable (fun s _ ↦ hφg_nn s) hφg_bdd hφg_gron
  ext ⟨t, ht⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have h0l : y₁ ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ := by simpa using hy₁ ⟨0, ht⟩
    have h0s : y₂ ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ := by simpa using hy₂ ⟨0, ht⟩
    rw [h0l, h0s]
  · have hht0 : φg t ≤ 0 := by simpa only [zero_mul] using hgron t ⟨ht_pos, ht.2⟩
    have hsq0 : ‖y₁ ⟨t, ht⟩ - y₂ ⟨t, ht⟩‖ ^ 2 ≤ 0 := by
      simpa only [φg, projIcc_of_mem hT.le ht] using hht0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

private lemma norm_volterra_Lp_sub_le {H : Type*} [NormedAddCommGroup H]
    {T L : ℝ} {hT : 0 < T} {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (w₁ w₂ : C(Icc (0 : ℝ) T, H)) :
    ‖(memLp_volterra_aux hvol w₁).toLp (B w₁) - (memLp_volterra_aux hvol w₂).toLp (B w₂)‖ ≤
      Real.sqrt T * (L * T * ‖w₁ - w₂‖) := by
  let μ_t := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ_t := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hL : 0 ≤ L := (isVolterraLipschitz_iff.mp hvol).1
  have hBLip := (isVolterraLipschitz_iff.mp hvol).2.2.2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [lp_two_norm_sq_eq_integral_Ioo]
  have hmem₁ := memLp_volterra_aux hvol w₁
  have hmem₂ := memLp_volterra_aux hvol w₂
  have hae : ∀ᵐ t ∂μ_t, ‖(hmem₁.toLp (B w₁) - hmem₂.toLp (B w₂)) t‖ ^ 2 ≤
      (L * T * ‖w₁ - w₂‖) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (hmem₁.toLp (B w₁)) (hmem₂.toLp (B w₂)),
      hmem₁.coeFn_toLp, hmem₂.coeFn_toLp, hBLip w₁ w₂,
      ae_restrict_mem measurableSet_Ioo] with t hsub hk₁ hk₂ hlip htIoo
    have hint_le : ∫ s in (0 : ℝ)..t,
          ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ ≤ T * ‖w₁ - w₂‖ := by
      refine (intervalIntegral.integral_mono_on htIoo.1.le
        ((((w₁.continuous.comp continuous_projIcc).sub
          (w₂.continuous.comp continuous_projIcc)).norm).intervalIntegrable 0 t)
        intervalIntegrable_const fun _ _ ↦ (w₁ - w₂).norm_coe_le_norm _).trans ?_
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right htIoo.2.le (norm_nonneg _)
    have hbt : ‖(hmem₁.toLp (B w₁) - hmem₂.toLp (B w₂)) t‖ ≤ L * T * ‖w₁ - w₂‖ := by
      rw [hsub, Pi.sub_apply, hk₁, hk₂]
      exact hlip.trans ((mul_le_mul_of_nonneg_left hint_le hL).trans_eq (mul_assoc _ _ _).symm)
    exact pow_le_pow_left₀ (norm_nonneg _) hbt 2
  calc ∫ t in Ioo (0 : ℝ) T, ‖(hmem₁.toLp (B w₁) - hmem₂.toLp (B w₂)) t‖ ^ 2
      ≤ ∫ _ in Ioo (0 : ℝ) T, (L * T * ‖w₁ - w₂‖) ^ 2 :=
        integral_mono_ae (Lp.memLp _).norm.integrable_sq (integrable_const _) hae
    _ = T * (L * T * ‖w₁ - w₂‖) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
    _ = (Real.sqrt T * (L * T * ‖w₁ - w₂‖)) ^ 2 := by
        rw [mul_pow (Real.sqrt T), Real.sq_sqrt hT.le]

private lemma norm_volterra_Lp_le {H : Type*} [NormedAddCommGroup H]
    {T L : ℝ} {hT : 0 < T} {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (w : C(Icc (0 : ℝ) T, H)) :
    ‖(memLp_volterra_aux hvol w).toLp (B w)‖ ≤ Real.sqrt T * (L * T * ‖w‖) := by
  have h0 : B 0 =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] 0 := (isVolterraLipschitz_iff.mp hvol).2.1
  have hB0 : (memLp_volterra_aux hvol 0).toLp (B 0) = 0 :=
    Lp.ext ((memLp_volterra_aux hvol 0).coeFn_toLp.trans
      (h0.trans (Lp.coeFn_zero (E := H) (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) T))).symm))
  simpa only [hB0, sub_zero] using norm_volterra_Lp_sub_le hvol w 0

private lemma exists_uniform_bounds_of_bounded_controls {V H U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hreflV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : U →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ)
    {u : ℕ → U} {M_u : ℝ} (hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ M_u) :
    ∃ (yW : ℕ → Wp1Evolution ι T p)
      (vSeq gSeq : ℕ → Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
      (M_yC M_yV M_v M_g : ℝ),
      (∀ k : ℕ,
        (yW k).toContinuousMap hT (one_lt_two.trans_le (isCoercivePotential_iff.mp hcoerc).2.1) =
          stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u k)) ∧
      (∀ (k : ℕ) (t : Icc (0 : ℝ) T),
        stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u k) t =
          ι y₀ + ∫ s in (0 : ℝ)..(t : ℝ), vSeq k s) ∧
      (∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        ι.gelfandDual (gSeq k t) ∈
          TauCeti.subdifferential (topDualPairing ℝ V).flip Φ ((yW k).value t) ∧
        vSeq k t + gSeq k t +
          B (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u k)) t =
          (f + C (u k)) t) ∧
      (∀ k : ℕ, ‖stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u k)‖ ≤ M_yC) ∧
      (∀ k : ℕ, ‖(yW k).value‖ ≤ M_yV) ∧
      (∀ k : ℕ, ‖vSeq k‖ ≤ M_v) ∧
      (∀ k : ℕ, ‖gSeq k‖ ≤ M_g) := by
  let μ_t := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ_t := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hι_inj : Function.Injective ι := (isEvolutionTriple_iff.mp hι).1
  rcases isCoercivePotential_iff.mp hcoerc with ⟨-, hp2, hK, -, -⟩
  have hp1 : 1 < p := one_lt_two.trans_le hp2
  let hspec (k : ℕ) :=
    stateTrajectory_solves_and_energy_estimate hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u k)
  let yW : ℕ → Wp1Evolution ι T p := fun k ↦ (hspec k).choose
  let vSeq : ℕ → Lp H 2 μ_t := fun k ↦ (hspec k).choose_spec.2.2.2.choose
  let gSeq : ℕ → Lp H 2 μ_t := fun k ↦ (hspec k).choose_spec.2.2.2.choose_spec.choose
  let yCSeq : ℕ → C(Icc (0 : ℝ) T, H) :=
    fun k ↦ stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u k)
  have hyW_toC (k : ℕ) : (yW k).toContinuousMap hT hp1 = yCSeq k := (hspec k).choose_spec.1
  have hyW_top (k : ℕ) := (hspec k).choose_spec.2.2.1
  have hv_int_eq (k : ℕ) := (hspec k).choose_spec.2.2.2.choose_spec.choose_spec.1
  have hy_sub_ae (k : ℕ) := (hspec k).choose_spec.2.2.2.choose_spec.choose_spec.2.2.1
  have henergy (k : ℕ) := (hspec k).choose_spec.2.2.2.choose_spec.choose_spec.2.2.2
  have hΦy0_nn : 0 ≤ (Φ y₀).toReal := EReal.toReal_nonneg <| by
    have h1 := hilbertExtension_nonneg (ι := ι) hcoerc (ι y₀)
    rwa [hilbertExtension_apply_of_inj hι_inj] at h1
  let M_C : ℝ := ‖C‖ * M_u
  have hCu_norm (k : ℕ) : ‖C (u k)‖ ≤ M_C :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu_bdd k) (norm_nonneg C))
  have hfCu_int (k : ℕ) : ∫ t in Ioo (0 : ℝ) T, ‖(f + C (u k)) t‖ ^ 2 ≤
      2 * ‖f‖ ^ 2 + 2 * M_C ^ 2 := by
    rw [← lp_two_norm_sq_eq_integral_Ioo]
    have htri : ‖f + C (u k)‖ ≤ ‖f‖ + M_C :=
      (norm_add_le _ _).trans (add_le_add le_rfl (hCu_norm k))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖f‖ - M_C)]
  let E_max : ℝ :=
    energyBoundConst K L T * (‖ι y₀‖ ^ 2 + (Φ y₀).toReal + (2 * ‖f‖ ^ 2 + 2 * M_C ^ 2))
  have hEmax_nn : 0 ≤ E_max := by
    have hpos := energyBoundConst_pos (L := L) hK hT
    have hf_nn : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
    have hMC_nn : 0 ≤ M_C ^ 2 := sq_nonneg _
    positivity
  have henergy_k (k : ℕ) :
      ‖yCSeq k‖ ^ 2 + (eLpNorm (fun t ↦ ‖(yW k).value t‖ ^ p) ∞ μ_t).toReal +
        ∫ t in Ioo (0 : ℝ) T, ‖vSeq k t‖ ^ 2 ≤ E_max := by
    have hE := henergy k
    have hc_pos := (energyBoundConst_pos (L := L) hK hT).le
    have hk := hfCu_int k
    dsimp only [E_max]
    nlinarith
  have hyC_bdd (k : ℕ) : ‖yCSeq k‖ ≤ Real.sqrt E_max := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : 0 ≤ (eLpNorm (fun t ↦ ‖(yW k).value t‖ ^ p) ∞ μ_t).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ∫ t in Ioo (0 : ℝ) T, ‖vSeq k t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [henergy_k k]
  have hyV_Lp_bdd (k : ℕ) : ‖(yW k).value‖ ≤ T ^ (1 / p) * E_max ^ (1 / p) := by
    refine norm_Lp_from_pow_eLpNorm_top hp1 hT (hyW_top k) ?_ hEmax_nn
    have h1 : 0 ≤ ‖yCSeq k‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ∫ t in Ioo (0 : ℝ) T, ‖vSeq k t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [henergy_k k]
  have hv_bdd (k : ℕ) : ‖vSeq k‖ ≤ Real.sqrt E_max := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [lp_two_norm_sq_eq_integral_Ioo]
    have h1 : 0 ≤ ‖yCSeq k‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (eLpNorm (fun t ↦ ‖(yW k).value t‖ ^ p) ∞ μ_t).toReal := ENNReal.toReal_nonneg
    linarith [henergy_k k]
  have hL : 0 ≤ L := (isVolterraLipschitz_iff.mp hvol).1
  let M_g : ℝ := ‖f‖ + M_C + Real.sqrt E_max + Real.sqrt T * (L * T * Real.sqrt E_max)
  have hg_bdd (k : ℕ) : ‖gSeq k‖ ≤ M_g := by
    let BLpk : Lp H 2 μ_t := (memLp_volterra_aux hvol (yCSeq k)).toLp (B (yCSeq k))
    have hgeq : gSeq k = f + C (u k) - vSeq k - BLpk := by
      refine Lp.ext ?_
      have hB_mem := memLp_volterra_aux hvol (yCSeq k)
      filter_upwards [hy_sub_ae k, Lp.coeFn_sub (f + C (u k) - vSeq k) BLpk,
        Lp.coeFn_sub (f + C (u k)) (vSeq k), hB_mem.coeFn_toLp]
        with t ⟨_, hveq⟩ hsub1 hsub2 hblp
      simp only [hsub1, hsub2, Pi.sub_apply, BLpk, hblp]
      rw [← hveq]; abel
    have hB_bd : ‖BLpk‖ ≤ Real.sqrt T * (L * T * Real.sqrt E_max) :=
      (norm_volterra_Lp_le hvol (yCSeq k)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hyC_bdd k) (by positivity))
          (Real.sqrt_nonneg _))
    rw [hgeq]
    calc ‖f + C (u k) - vSeq k - BLpk‖
        ≤ ‖f + C (u k) - vSeq k‖ + ‖BLpk‖ := norm_sub_le _ _
      _ ≤ ‖f + C (u k)‖ + ‖vSeq k‖ + ‖BLpk‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖f‖ + ‖C (u k)‖) + ‖vSeq k‖ + ‖BLpk‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ M_g := add_le_add (add_le_add (add_le_add le_rfl (hCu_norm k)) (hv_bdd k)) hB_bd
  exact ⟨yW, vSeq, gSeq, Real.sqrt E_max, T ^ (1 / p) * E_max ^ (1 / p), Real.sqrt E_max, M_g,
    hyW_toC, hv_int_eq, hy_sub_ae, hyC_bdd, hyV_Lp_bdd, hv_bdd, hg_bdd⟩

private lemma exists_limit_triple_of_bounded_controls {V H U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {T p L : ℝ} (hT : 0 < T) (hp1 : 1 < p) {ι : V →L[ℝ] H} (hι_comp : IsCompactOperator ι)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : U →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) (y₀ : V)
    {u : ℕ → U} {uStar : U}
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U uStar)))
    {yW : ℕ → Wp1Evolution ι T p}
    {yCSeq : ℕ → C(Icc (0 : ℝ) T, H)}
    {vSeq gSeq : ℕ → Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {M_yV M_v M_g : ℝ}
    (hyW_toC : ∀ k : ℕ, (yW k).toContinuousMap hT hp1 = yCSeq k)
    (hv_int_eq : ∀ (k : ℕ) (t : Icc (0 : ℝ) T),
      yCSeq k t = ι y₀ + ∫ s in (0 : ℝ)..(t : ℝ), vSeq k s)
    (hy_sub_ae : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      vSeq k t + gSeq k t + B (yCSeq k) t = (f + C (u k)) t)
    (hyV_Lp_bdd : ∀ k : ℕ, ‖(yW k).value‖ ≤ M_yV)
    (hv_bdd : ∀ k : ℕ, ‖vSeq k‖ ≤ M_v)
    (hg_bdd : ∀ k : ℕ, ‖gSeq k‖ ≤ M_g) :
    ∃ (φ : ℕ → ℕ) (yC_lim : C(Icc (0 : ℝ) T, H))
      (v_lim g_lim : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))),
      StrictMono φ ∧
      Tendsto (fun k ↦ yCSeq (φ k)) atTop (𝓝 yC_lim) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (gSeq (φ k))) atTop (𝓝 (toWeakSpace ℝ _ g_lim)) ∧
      (∀ t : Icc (0 : ℝ) T, yC_lim t = ι y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v_lim s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        v_lim t + g_lim t + B yC_lim t = (f + C uStar) t) := by
  let μ_t := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ_t := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le⟩
  have hyW_weakDeriv (k : ℕ) :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
        (fun t ↦ ContinuousLinearMap.id ℝ H (ι ((yW k).value t))) (vSeq k) 1 := by
    have hv_int : IntegrableOn (vSeq k : ℝ → H) (Ioo (0 : ℝ) T) :=
      (Lp.memLp (vSeq k)).integrable one_le_two
    have hw0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
        (fun t ↦ ι y₀ + ∫ s in (0 : ℝ)..t, vSeq k s) (vSeq k) 1 := by
      simpa only [Pi.add_def, zero_add] using
        (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)
          (v := (1 : ℝ)) (ι y₀)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hv_int)
    refine hw0.congr_ae ?_
    filter_upwards [(yW k).value_ae_eq_toContinuousMap hT hp1, ae_restrict_mem measurableSet_Ioo]
      with t ht htIoo
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
    rw [ContinuousLinearMap.id_apply, ht, hyW_toC k, projIcc_of_mem hT.le htIcc]
    exact (hv_int_eq k ⟨t, htIcc⟩).symm
  have hofReal2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := ENNReal.ofReal_ofNat 2
  let vSeq2 : ℕ → Lp H (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) T)) := hofReal2 ▸ vSeq
  have hv_bdd2 : ∀ k : ℕ, ‖vSeq2 k‖ ≤ M_v := by
    intro k
    dsimp only [vSeq2]
    generalize ENNReal.ofReal 2 = r2 at hofReal2
    subst hofReal2
    exact hv_bdd k
  have hyW_weakDeriv2 (k : ℕ) :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
        (fun t ↦ ContinuousLinearMap.id ℝ H (ι ((yW k).value t))) (vSeq2 k) 1 := by
    dsimp only [vSeq2]
    generalize ENNReal.ofReal 2 = r2 at hofReal2
    subst hofReal2
    exact hyW_weakDeriv k
  obtain ⟨φ₂, _, yC_lim, hφ₂_mono, _, hyC_tendsto⟩ :=
    exists_subseq_tendsto_compLp_and_continuous_of_hasWeakLineDerivOn
      (q := p) (r := 2) (ι₁ := ι) (ι₂ := ContinuousLinearMap.id ℝ H)
      (u := fun k ↦ (yW k).value) (v := vSeq2) (w := yCSeq)
      hp1 one_lt_two hT hι_comp
      (fun _ _ h ↦ h : Function.Injective (ContinuousLinearMap.id ℝ H)) hyV_Lp_bdd hv_bdd2
      (fun k ↦ by
        filter_upwards [(yW k).value_ae_eq_toContinuousMap hT hp1] with t ht
        rw [ContinuousLinearMap.id_apply, ht, hyW_toC k])
      hyW_weakDeriv2
  obtain ⟨v_lim, -, φ₃, hφ₃_mono, hv_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun k ↦ hv_bdd (φ₂ k))
  obtain ⟨g_lim, -, φ₄, hφ₄_mono, hg_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun k ↦ hg_bdd (φ₂ (φ₃ k)))
  let φ : ℕ → ℕ := fun k ↦ φ₂ (φ₃ (φ₄ k))
  have hφ_mono : StrictMono φ := (hφ₂_mono.comp hφ₃_mono).comp hφ₄_mono
  have hCu_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ_t) (C (u (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 2 μ_t) (C uStar))) :=
    tendsto_weak_comp_clm C (hu_weak.comp hφ_mono.tendsto_atTop)
  have hyC_sub : Tendsto (fun k ↦ yCSeq (φ k)) atTop (𝓝 yC_lim) :=
    hyC_tendsto.1.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop
  have hv_weak_sub :
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ_t) (vSeq (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 2 μ_t) v_lim)) :=
    hv_weak.comp hφ₄_mono.tendsto_atTop
  let BLp : ℕ → Lp H 2 μ_t := fun k ↦ (memLp_volterra_aux hvol (yCSeq (φ k))).toLp (B (yCSeq (φ k)))
  let BLim : Lp H 2 μ_t := (memLp_volterra_aux hvol yC_lim).toLp (B yC_lim)
  have hL : 0 ≤ L := (isVolterraLipschitz_iff.mp hvol).1
  have hB_strong : Tendsto BLp atTop (𝓝 BLim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_volterra_Lp_sub_le hvol (yCSeq (φ k)) yC_lim) ?_
    simpa only [mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hyC_sub).const_mul (L * T)).const_mul (Real.sqrt T)
  have hlim_eq : v_lim + g_lim + BLim = f + C uStar := by
    refine sub_eq_zero.mp (toWeakSpace ℝ (Lp H 2 μ_t) |>.injective ?_)
    have hweak_zero : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ_t)
        (vSeq (φ k) + gSeq (φ k) + BLp k - (f + C (u (φ k))))) atTop (𝓝 0) := by
      refine Tendsto.congr (fun k ↦ ?_) (tendsto_const_nhds (x := (0 : WeakSpace ℝ (Lp H 2 μ_t))))
      have h0 : vSeq (φ k) + gSeq (φ k) + BLp k - (f + C (u (φ k))) = 0 := by
        refine Lp.ext ?_
        have hmem_k := memLp_volterra_aux hvol (yCSeq (φ k))
        filter_upwards [hy_sub_ae (φ k), Lp.coeFn_sub (vSeq (φ k) + gSeq (φ k) + BLp k)
            (f + C (u (φ k))),
          Lp.coeFn_add (vSeq (φ k) + gSeq (φ k)) (BLp k),
          Lp.coeFn_add (vSeq (φ k)) (gSeq (φ k)),
          hmem_k.coeFn_toLp,
          Lp.coeFn_zero (E := H) (p := 2) (μ := μ_t)] with t hveq hsub hadd1 hadd2 hblp hzero
        simp only [hsub, Pi.sub_apply, hadd1, Pi.add_apply, hadd2,
          BLp, hblp, hzero] at hveq ⊢
        rw [hveq, sub_self]
        rfl
      rw [h0, map_zero]
    have hweak_lim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ_t)
        (vSeq (φ k) + gSeq (φ k) + BLp k - (f + C (u (φ k))))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 2 μ_t) (v_lim + g_lim + BLim - (f + C uStar)))) := by
      have hB_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 μ_t) (BLp k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp H 2 μ_t) BLim)) :=
        ((toWeakSpaceCLM ℝ (Lp H 2 μ_t)).continuous.tendsto BLim).comp hB_strong
      have hsum1 := (hv_weak_sub.add hg_weak).add hB_weak
      have hsum2 := (tendsto_const_nhds (x := toWeakSpace ℝ (Lp H 2 μ_t) f)).add hCu_weak
      simpa only [map_add, map_sub] using hsum1.sub hsum2
    simpa only [map_zero] using tendsto_nhds_unique hweak_lim hweak_zero
  have hyC_lim_int (t : Icc (0 : ℝ) T) :
      yC_lim t = ι y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v_lim s := by
    refine eq_add_of_sub_eq' (ext_inner_right ℝ fun z ↦ ?_)
    have hχ : MemLp ((Ioo (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ z)) 2 μ_t :=
      (memLp_const z).indicator measurableSet_Ioo.nullMeasurableSet
    have hlhs : Tendsto (fun k ↦ ⟪yCSeq (φ k) t - ι y₀, z⟫_ℝ) atTop
        (𝓝 ⟪yC_lim t - ι y₀, z⟫_ℝ) :=
      Filter.Tendsto.inner (𝕜 := ℝ)
        ((((ContinuousMap.evalCLM ℝ t).continuous.tendsto yC_lim).comp hyC_sub).sub
          tendsto_const_nhds)
        (tendsto_const_nhds (x := z))
    have hinner_eval (w : Lp H 2 μ_t) :
        ⟪w, hχ.toLp _⟫_ℝ = ⟪∫ s in (0 : ℝ)..(t : ℝ), w s, z⟫_ℝ := by
      rw [L2.inner_toLp,
        integral_congr_ae (g := (Ioo (0 : ℝ) (t : ℝ)).indicator (fun r ↦ ⟪w r, z⟫_ℝ))
          (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioo (0 : ℝ) (t : ℝ) <;> simp [hs]),
        integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo le_rfl t.2.2),
        integral_inner_left (IntegrableOn.mono_set ((Lp.memLp w).integrable one_le_two)
          (Ioo_subset_Ioo le_rfl t.2.2)) z,
        intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
    have hrhs := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv_weak_sub
      (innerSLFlip ℝ (hχ.toLp _))
    change Tendsto (fun k ↦ ⟪vSeq (φ k), hχ.toLp _⟫_ℝ) atTop (𝓝 ⟪v_lim, hχ.toLp _⟫_ℝ) at hrhs
    rw [hinner_eval v_lim] at hrhs
    refine tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ ?_)
    rw [hinner_eval (vSeq (φ k)), hv_int_eq (φ k) t, add_sub_cancel_left]
  refine ⟨φ, yC_lim, v_lim, g_lim, hφ_mono, hyC_sub, hg_weak, hyC_lim_int, ?_⟩
  have hae_eq : (v_lim + g_lim + BLim : Lp H 2 μ_t) =ᵐ[μ_t] (f + C uStar : Lp H 2 μ_t) :=
    EventuallyEq.of_eq (congrArg (fun w : Lp H 2 μ_t ↦ (w : ℝ → H)) hlim_eq)
  have hmem_l := memLp_volterra_aux hvol yC_lim
  filter_upwards [Lp.coeFn_add (v_lim + g_lim) BLim, Lp.coeFn_add v_lim g_lim,
    hmem_l.coeFn_toLp, hae_eq] with t hadd1 hadd2 hbl heqt
  rw [← hbl]
  change v_lim t + g_lim t + BLim t = (f + C uStar) t
  rw [← Pi.add_apply, ← hadd2, ← Pi.add_apply, ← hadd1]
  exact heqt

private lemma exists_subseq_stateTrajectory_tendsto {V H U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hreflV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : U →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ)
    {u : ℕ → U} {uStar : U} {M_u : ℝ}
    (hu_bdd : ∀ k : ℕ, ‖u k‖ ≤ M_u)
    (hu_weak : Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U uStar))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u (φ k)))
        atTop (𝓝 (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ uStar)) := by
  let μ_t := volume.restrict (Ioo (0 : ℝ) T)
  have : SeparableSpace H := hι.separableSpace
  have hι_inj : Function.Injective ι := (isEvolutionTriple_iff.mp hι).1
  have hp1 : 1 < p := one_lt_two.trans_le (isCoercivePotential_iff.mp hcoerc).2.1
  obtain ⟨yW, vSeq, gSeq, _, _, _, _, hyW_toC, hv_int_eq,
      hy_sub_ae, _, hyV_Lp_bdd, hv_bdd, hg_bdd⟩ :=
    exists_uniform_bounds_of_bounded_controls hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ hu_bdd
  obtain ⟨φ, yC_lim, v_lim, g_lim, hφ_mono, hyC_sub, hg_weak, hyC_lim_int, hyC_lim_ae⟩ :=
    exists_limit_triple_of_bounded_controls hT hp1 (isEvolutionTriple_iff.mp hι).2.2
      hvol C f y₀ hu_weak hyW_toC hv_int_eq (fun k ↦ (hy_sub_ae k).mono fun _ h ↦ h.2)
      hyV_Lp_bdd hv_bdd hg_bdd
  let ψ : H → EReal := hilbertExtension ι Φ
  have hmax : MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ H) ψ) :=
    isMaximalMonotone_subdifferential_hilbertExtension hreflV hι_inj hconv hlsc hcoerc
  have hg_mem_seq (k : ℕ) : ∀ᵐ t ∂μ_t,
      gSeq (φ k) t ∈ TauCeti.subdifferential (innerₗ H) ψ
        (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ (u (φ k))
          (projIcc 0 T hT.le t)) := by
    filter_upwards [hy_sub_ae (φ k), (yW (φ k)).value_ae_eq_toContinuousMap hT hp1]
      with t ⟨hgt, _⟩ hyt
    rw [← hyW_toC (φ k), ← hyt, mem_subdifferential_hilbertExtension_iff hι_inj]
    exact hgt
  have hg_lim_mem :=
    ae_mem_of_tendsto_weak_and_strong_maximalMonotone hT hmax hyC_sub hg_weak hg_mem_seq
  refine ⟨φ, hφ_mono, ?_⟩
  have hy_lim_eq : yC_lim =
      stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ uStar := by
    obtain ⟨yStar, hToC, -, -, vStar, gStar, hvStar_int, -, hyStar_ae, -⟩ :=
      stateTrajectory_solves_and_energy_estimate hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ uStar
    have hyC_star_eq : ∀ᵐ t ∂μ_t,
        gStar t ∈ TauCeti.subdifferential (innerₗ H) ψ
          (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ uStar
            (projIcc 0 T hT.le t)) ∧
        vStar t + gStar t +
          B (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀ uStar) t =
          (f + C uStar) t := by
      filter_upwards [hyStar_ae, yStar.value_ae_eq_toContinuousMap hT hp1] with t ⟨hgt, hveq⟩ hyt
      rw [← mem_subdifferential_hilbertExtension_iff hι_inj, hyt, hToC] at hgt
      exact ⟨hgt, hveq⟩
    have hyC_lim_eq : ∀ᵐ t ∂μ_t,
        g_lim t ∈ TauCeti.subdifferential (innerₗ H) ψ (yC_lim (projIcc 0 T hT.le t)) ∧
        v_lim t + g_lim t + B yC_lim t = (f + C uStar) t := by
      filter_upwards [hg_lim_mem, hyC_lim_ae] with t h1 h2
      exact ⟨h1, h2⟩
    exact unique_subdiff_volterra_hilbert hT hvol hyC_lim_int hvStar_int hyC_lim_eq hyC_star_eq
  exact hy_lim_eq ▸ hyC_sub

end OptimalControlHelpers

/-! ### Theorem 3: Existence of Optimal Controls -/

section Theorem3

/-- **Theorem 3 (`\label{th3}`, general reflexive control space `U`)**:
Let `V ↪ H ↪ V'` be an evolution triple with `V` separable and reflexive, `Φ : V → EReal` satisfy
`(𝒜₁)`–`(𝒜₃)` (`p ≥ 2`), `𝓑` satisfy `(𝒜₄)`, `U` be a reflexive Banach space, `U_ad ⊆ U` be
nonempty, closed, and convex, `C : U →L[ℝ] L²(0, T; H)`, `f ∈ L²(0, T; H)`, `y₀ ∈ dom(Φ)`,
`G : C([0, T]; H) → ℝ` be lower semicontinuous and bounded below, and `μ > 0`.
Then the optimal control problem `J(u) = G(y(u)) + μ ‖u‖²` attains its infimum on `U_ad`. -/
theorem exists_optimalControl {V H U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hreflV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hreflU : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : U →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ)
    {U_ad : Set U} (hU_ne : U_ad.Nonempty) (hU_closed : IsClosed U_ad) (hU_conv : Convex ℝ U_ad)
    {G : C(Icc (0 : ℝ) T, H) → ℝ} (hG_lsc : LowerSemicontinuous G) (hG_bdd : BddBelow (range G))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ uStar : U,
      IsOptimalControl U_ad
        (costFunctional G μ
          (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀)) uStar := by
  let stateOf := stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀
  let J := costFunctional G μ stateOf
  obtain ⟨hJ_bdd, uSeq, hu_mem, hu_min⟩ :=
    bddBelow_cost_and_minimizing_seq hG_bdd hμ stateOf hU_ne
  obtain ⟨m_G, hm_G⟩ := hG_bdd
  obtain ⟨R_J, hR_J⟩ :=
    eventually_atTop.mp (hu_min.eventually_le_const (lt_add_one (sInf (J '' U_ad))))
  let B_J : ℝ := max (sInf (J '' U_ad) + 1)
    ((Finset.range (R_J + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos R_J)⟩ fun k ↦ J (uSeq k))
  have hJ_bdd_seq (k : ℕ) : J (uSeq k) ≤ B_J := by
    rcases le_or_gt R_J k with hk | hk
    · exact (hR_J k hk).trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun j ↦ J (uSeq j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
  let M_u : ℝ := Real.sqrt (max ((B_J - m_G) / μ) 0)
  have hu_bdd (k : ℕ) : ‖uSeq k‖ ≤ M_u := by
    have hm : m_G ≤ G (stateOf (uSeq k)) := hm_G (mem_range_self _)
    have hJk : G (stateOf (uSeq k)) + μ * ‖uSeq k‖ ^ 2 ≤ B_J := hJ_bdd_seq k
    have hsq : ‖uSeq k‖ ^ 2 ≤ (B_J - m_G) / μ := (le_div_iff₀' hμ).mpr (by linarith)
    exact Real.le_sqrt_of_sq_le (hsq.trans (le_max_left _ _))
  obtain ⟨uStar, φ₁, hφ₁_mono, hu_weak⟩ := weak_subseq_of_reflexive_bounded hreflU hu_bdd
  have huStar_mem : uStar ∈ U_ad :=
    TauCeti.isWeakSeqClosed_iff.mp (hU_closed.isWeakSeqClosed_of_convex hU_conv)
      (fun k ↦ hu_mem (φ₁ k)) hu_weak
  obtain ⟨φ₂, hφ₂_mono, hyC_to_state⟩ :=
    exists_subseq_stateTrajectory_tendsto hreflV hT hι hconv hlsc hcoerc hvol C f hy₀
      (fun k ↦ hu_bdd (φ₁ k)) hu_weak
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hu_weak_sub :
      Tendsto (fun k ↦ toWeakSpace ℝ U (uSeq (φ k))) atTop (𝓝 (toWeakSpace ℝ U uStar)) :=
    hu_weak.comp hφ₂_mono.tendsto_atTop
  have hu_lsc_seq : ‖uStar‖ ^ 2 ≤ liminf (fun k ↦ ‖uSeq (φ k)‖ ^ 2) atTop :=
    rpow_norm_sq_le_liminf_of_tendsto_toWeakSpace hu_weak_sub
  have hJ_lim_sub : Tendsto (fun k ↦ J (uSeq (φ k))) atTop (𝓝 (sInf (J '' U_ad))) :=
    hu_min.comp hφ_mono.tendsto_atTop
  have hJ_le : J uStar ≤ sInf (J '' U_ad) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hG_ev : ∀ᶠ k in atTop, G (stateOf uStar) - ε / 2 < G (stateOf (uSeq (φ k))) :=
      hyC_to_state.eventually (hG_lsc (stateOf uStar) (G (stateOf uStar) - ε / 2) (by linarith))
    have hu_bdd_lim : Filter.IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖uSeq (φ k)‖ ^ 2) :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ sq_nonneg _)⟩
    have hu_ev : ∀ᶠ k in atTop, ‖uStar‖ ^ 2 - ε / (2 * μ) < ‖uSeq (φ k)‖ ^ 2 :=
      eventually_lt_of_lt_liminf
        ((sub_lt_self (‖uStar‖ ^ 2) (by positivity : (0 : ℝ) < ε / (2 * μ))).trans_le hu_lsc_seq)
        hu_bdd_lim
    have hJ_ev : ∀ᶠ k in atTop, J uStar - ε ≤ J (uSeq (φ k)) := by
      filter_upwards [hG_ev, hu_ev] with k hGk huk
      have hmul : μ * ‖uStar‖ ^ 2 - ε / 2 ≤ μ * ‖uSeq (φ k)‖ ^ 2 := by
        have h1 := mul_lt_mul_of_pos_left huk hμ
        have h2 : μ * (ε / (2 * μ)) = ε / 2 := by field_simp [hμ.ne']
        linarith
      change G (stateOf uStar) + μ * ‖uStar‖ ^ 2 - ε ≤
        G (stateOf (uSeq (φ k))) + μ * ‖uSeq (φ k)‖ ^ 2
      linarith
    have hlim_le : J uStar - ε ≤ sInf (J '' U_ad) :=
      ge_of_tendsto hJ_lim_sub hJ_ev
    linarith
  refine ⟨uStar, isOptimalControl_iff_eq_sInf.mpr ⟨huStar_mem, hJ_bdd, ?_⟩⟩
  exact le_antisymm hJ_le (csInf_le hJ_bdd (mem_image_of_mem J huStar_mem))

/-- **Theorem 3 (`\label{th3}`, weighted control space `U = L^2_ω(0, T; H*)`)**:
Specializes `exists_optimalControl` directly to the weighted Hilbert space of controls
`WeightedControlSpace H_ctrl T ω = L²_ω(0, T; H_ctrl)`. -/
theorem exists_optimalControl_weightedControlSpace {V H H_ctrl : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H_ctrl] [InnerProductSpace ℝ H_ctrl] [CompleteSpace H_ctrl]
    (hreflV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ω : ℝ → ℝ}
    {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (C : WeightedControlSpace H_ctrl T ω →L[ℝ] Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ)
    {U_ad : Set (WeightedControlSpace H_ctrl T ω)}
    (hU_ne : U_ad.Nonempty) (hU_closed : IsClosed U_ad) (hU_conv : Convex ℝ U_ad)
    {G : C(Icc (0 : ℝ) T, H) → ℝ} (hG_lsc : LowerSemicontinuous G) (hG_bdd : BddBelow (range G))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ uStar : WeightedControlSpace H_ctrl T ω,
      IsOptimalControl U_ad
        (costFunctional G μ
          (stateTrajectory hreflV hT hι hconv hlsc hcoerc hvol C f hy₀)) uStar :=
  exists_optimalControl hreflV TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hT hι hconv hlsc hcoerc hvol C f hy₀ hU_ne hU_closed hU_conv hG_lsc hG_bdd hμ

end Theorem3

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

private lemma indicator_single_memLp_weighted :
    MemLp ((Ioo (0 : ℝ) 1).indicator fun _ : ℝ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 2
      (weightedControlMeasure 1 (fun _ ↦ 1)) := by
  have hfin : weightedControlMeasure 1 (fun _ ↦ 1) (Ioo (0 : ℝ) 1) ≠ ⊤ := by
    rw [weightedControlMeasure_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_self]
    simp [Real.volume_Ioo]
  exact memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet _ (Or.inr hfin)

private lemma norm_indicator_single_weighted :
    ‖indicator_single_memLp_weighted.toLp _‖ = 1 := by
  let u₀ := indicator_single_memLp_weighted.toLp _
  have hsq : ‖u₀‖ ^ 2 = 1 := by
    rw [weightedControlSpace_norm_sq_eq_integral continuousOn_const (fun _ _ ↦ zero_le_one)]
    have hcoe := (ae_eq_weightedControlMeasure_iff (T := 1) (ω := fun _ ↦ (1 : ℝ))
      continuousOn_const (fun _ _ ↦ zero_lt_one)).mp indicator_single_memLp_weighted.coeFn_toLp
    have hae : (fun t ↦ (1 : ℝ) * ‖u₀ t‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      rw [ht, indicator_of_mem htIoo, lp.norm_single (by norm_num), norm_one]
      norm_num
    rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
    norm_num
  nlinarith [norm_nonneg u₀]

private def nonVacuousVolterraOp
    (w : C(Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℝ) 2)) (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∫ s in (0 : ℝ)..t, ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (w (projIcc 0 1 zero_le_one s))

private lemma isVolterraLipschitz_nonVacuousVolterraOp :
    IsVolterraLipschitz zero_lt_one nonVacuousVolterraOp 1 :=
  isVolterraLipschitz_integralOp (H := lp (fun _ : ℕ ↦ ℝ) 2) zero_lt_one zero_le_one
    (fun _ _ ↦ ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (fun _ ↦ continuous_const) (fun _ ↦ continuous_const)
    (fun _ _ ↦ ContinuousLinearMap.norm_id_le (𝕜 := ℝ))

private lemma nonVacuousVolterraOp_nontrivial :
    nonVacuousVolterraOp (ContinuousMap.const _ (lp.single 2 0 (1 : ℝ))) 1 ≠ 0 := by
  have h1 : nonVacuousVolterraOp (ContinuousMap.const _ (lp.single 2 0 (1 : ℝ))) 1 =
      lp.single 2 0 (1 : ℝ) := by
    simp [nonVacuousVolterraOp]
  rw [h1]
  intro h0
  have h0' := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0
  simp at h0'

private def nonVacuousTerminalCost
    (z : C(Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℝ) 2)) : ℝ :=
  ‖z ⟨1, right_mem_Icc.mpr zero_le_one⟩ - lp.single 2 0 (1 : ℝ)‖ ^ 2

private lemma lowerSemicontinuous_nonVacuousTerminalCost :
    LowerSemicontinuous nonVacuousTerminalCost :=
  ((((ContinuousMap.evalCLM ℝ (M := lp (fun _ : ℕ ↦ ℝ) 2)
    (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1)).continuous.sub
    continuous_const).norm).pow 2).lowerSemicontinuous

private lemma bddBelow_nonVacuousTerminalCost :
    BddBelow (range nonVacuousTerminalCost) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩

/-- **Joint intended-domain non-vacuity witness for Theorem 3**:
Instantiates every hypothesis of `exists_optimalControl_weightedControlSpace` simultaneously on the
infinite-dimensional evolution triple `ℓ²(ℕ) ↪ ℓ²(ℕ)` (`diagCompactEmbedding`, proved not
finite-dimensional), the nonlinear obstacle potential `lpTwoObstaclePotential 2`, a nonzero Volterra
integral operator `B w t = ∫₀^t w(s) ds`, a nontrivial weighted control space
`WeightedControlSpace (ℓ²(ℕ)) 1 (fun _ ↦ 1)` with admissible set `U_ad` equal to a shifted closed
ball avoiding `0`, and quadratic terminal cost `G(z) = ‖z(1) - y_T‖²`, yielding an optimal control
`u*` with strictly positive optimal cost `J(u*) > 0`. -/
theorem exists_joint_nonvacuous_optimalControl :
    have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := separableSpace_lpTwoNat
    have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ effDomain (lpTwoObstaclePotential 2) :=
      (effDomain_lpTwoObstaclePotential 2).symm ▸ zero_mem_lpTwoNonnegCone
    ∃ (C : WeightedControlSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 (fun _ ↦ 1) →L[ℝ]
        Lp (lp (fun _ : ℕ ↦ ℝ) 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
      (B : C(Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℝ) 2) → ℝ → lp (fun _ : ℕ ↦ ℝ) 2)
      (hvol : IsVolterraLipschitz zero_lt_one B 1)
      (U_ad : Set (WeightedControlSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 (fun _ ↦ 1)))
      (G : C(Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℝ) 2) → ℝ)
      (uStar : WeightedControlSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 (fun _ ↦ 1)),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsEvolutionTriple diagCompactEmbedding ∧
      IsConvexPotential (lpTwoObstaclePotential 2) ∧
      IsLscPotential (lpTwoObstaclePotential 2) ∧
      IsCoercivePotential (lpTwoObstaclePotential 2) 2 1 ∧
      B (ContinuousMap.const _ (lp.single 2 0 (1 : ℝ))) 1 ≠ 0 ∧
      IsOptimalControl U_ad
        (costFunctional G 1
          (stateTrajectory surjective_inclusionInDoubleDual_lpTwoNat zero_lt_one
            isEvolutionTriple_diagCompactEmbedding
            (isConvexPotential_lpTwoObstaclePotential one_le_two)
            (isLscPotential_lpTwoObstaclePotential zero_le_two)
            (isCoercivePotential_lpTwoObstaclePotential le_rfl)
            hvol C 0 h0_mem))
        uStar ∧
      0 < costFunctional G 1
        (stateTrajectory surjective_inclusionInDoubleDual_lpTwoNat zero_lt_one
          isEvolutionTriple_diagCompactEmbedding
          (isConvexPotential_lpTwoObstaclePotential one_le_two)
          (isLscPotential_lpTwoObstaclePotential zero_le_two)
          (isCoercivePotential_lpTwoObstaclePotential le_rfl)
          hvol C 0 h0_mem)
        uStar := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := separableSpace_lpTwoNat
  have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ effDomain (lpTwoObstaclePotential 2) :=
    (effDomain_lpTwoObstaclePotential 2).symm ▸ zero_mem_lpTwoNonnegCone
  let u₀ : WeightedControlSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 (fun _ ↦ 1) :=
    indicator_single_memLp_weighted.toLp _
  let U_ad : Set (WeightedControlSpace (lp (fun _ : ℕ ↦ ℝ) 2) 1 (fun _ ↦ 1)) :=
    Metric.closedBall u₀ (1 / 2 : ℝ)
  obtain ⟨uStar, huStar⟩ := exists_optimalControl_weightedControlSpace
    surjective_inclusionInDoubleDual_lpTwoNat zero_lt_one isEvolutionTriple_diagCompactEmbedding
    (isConvexPotential_lpTwoObstaclePotential one_le_two)
    (isLscPotential_lpTwoObstaclePotential zero_le_two)
    (isCoercivePotential_lpTwoObstaclePotential le_rfl)
    isVolterraLipschitz_nonVacuousVolterraOp 0 0 h0_mem
    ⟨u₀, Metric.mem_closedBall_self (by positivity)⟩ Metric.isClosed_closedBall
    (convex_closedBall u₀ (1 / 2)) lowerSemicontinuous_nonVacuousTerminalCost
    bddBelow_nonVacuousTerminalCost zero_lt_one
  refine ⟨0, nonVacuousVolterraOp, isVolterraLipschitz_nonVacuousVolterraOp, U_ad,
    nonVacuousTerminalCost, uStar, not_finiteDimensional_lpTwoNat,
    isEvolutionTriple_diagCompactEmbedding,
    isConvexPotential_lpTwoObstaclePotential one_le_two,
    isLscPotential_lpTwoObstaclePotential zero_le_two,
    isCoercivePotential_lpTwoObstaclePotential le_rfl,
    nonVacuousVolterraOp_nontrivial, huStar, ?_⟩
  have huStar_dist : ‖uStar - u₀‖ ≤ 1 / 2 := by
    simpa [U_ad, Metric.mem_closedBall, dist_eq_norm] using huStar.1
  have huStar_norm : 1 / 2 ≤ ‖uStar‖ := by
    have htri : ‖u₀‖ ≤ ‖uStar‖ + ‖uStar - u₀‖ := by
      simpa only [norm_sub_rev u₀ uStar] using norm_le_insert' u₀ uStar
    rw [norm_indicator_single_weighted] at htri
    linarith
  rw [costFunctional_apply, one_mul]
  have hG_nn : 0 ≤ nonVacuousTerminalCost
      (stateTrajectory surjective_inclusionInDoubleDual_lpTwoNat zero_lt_one
        isEvolutionTriple_diagCompactEmbedding
        (isConvexPotential_lpTwoObstaclePotential one_le_two)
        (isLscPotential_lpTwoObstaclePotential zero_le_two)
        (isCoercivePotential_lpTwoObstaclePotential le_rfl)
        isVolterraLipschitz_nonVacuousVolterraOp 0 0
        h0_mem uStar) := sq_nonneg _
  linarith [show (1 / 4 : ℝ) ≤ ‖uStar‖ ^ 2 by nlinarith]

end JointNonVacuity

end Papers.arxiv_2105_08249

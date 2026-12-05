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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_08249.EvolutionTriple
public import Papers.arxiv_2105_08249.HilbertExtension

import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2105_08249.SubdifferentialEvolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Initial Value Problem for Evolutionary Subdifferential Inclusions with Volterra Operators

Formalizes Section 3 of M. Bokalo and O. Sus, *Optimal Control Problems for Evolutionary
Variational Inequalities with Volterra type Operators* (`arXiv:2105.08249`) completely under
standard Lean axioms:

* Zero belongs to `∂Φ(0)` under coercivity `(𝒜₃)`.
* Linear integral Volterra operators and Carathéodory
  Nemytskii–Volterra operators satisfy `(𝒜₄)`, together
  with a non-vacuity witness and an explicit nonlinear counterexample showing that the Nemytskii
  example does not satisfy the linearity clause originally stated in `(𝒜₄)`.
* Equivalence between indicator-extended subdifferential inclusions and evolutionary variational
  inequalities over a convex constraint set `K ⊆ V`.
* Uniqueness of weak solutions in `W_p^1(0, T; V)` for all `1 < p`.
* Existence, uniqueness, `L^∞(0, T; V) ∩ H^1(0, T; H)` regularity, `L^2(0, T; H)` subdifferential
  selection, and explicit energy estimate.

## Main declarations

* `Papers.arxiv_2105_08249.zero_mem_subdifferential_zero_of_isCoercivePotential`
* `Papers.arxiv_2105_08249.isVolterraLipschitz_integralOp`
* `Papers.arxiv_2105_08249.isVolterraLipschitz_nemytskiiVolterra`
* `Papers.arxiv_2105_08249.exists_nontrivial_isVolterraLipschitz`
* `Papers.arxiv_2105_08249.exists_nemytskiiVolterra_not_additive`
* `Papers.arxiv_2105_08249.mem_subdifferential_add_indicator_iff`
* `Papers.arxiv_2105_08249.variationalInequality_of_isVolterraInclusionSol`
* `Papers.arxiv_2105_08249.unique_isVolterraInclusionSol`
* `Papers.arxiv_2105_08249.existsUnique_isVolterraInclusionSol_and_energy_estimate`
* `Papers.arxiv_2105_08249.existsUnique_isVolterraInclusionSol`

## Source correspondence

* Section 3: `zero_mem_subdifferential_zero_of_isCoercivePotential`.
* Section 3:
  `isVolterraLipschitz_integralOp`, `isVolterraLipschitz_nemytskiiVolterra`,
  `exists_nontrivial_isVolterraLipschitz`, `exists_nemytskiiVolterra_not_additive`.
* Section 3: `mem_subdifferential_add_indicator_iff`,
  `variationalInequality_of_isVolterraInclusionSol`.
* Section 3: `unique_isVolterraInclusionSol`.
* Section 3:
  `existsUnique_isVolterraInclusionSol_and_energy_estimate`,
  `existsUnique_isVolterraInclusionSol`.

## Formalization Notes

Condition `(𝒜₄)` in Section 3 (`arXiv:2105.08249`) requires the Volterra operator to be linear,
whereas Remark 3 asserts that nonlinear Nemytskii–Volterra operators satisfy `(𝒜₄)`.
`exists_nemytskiiVolterra_not_additive` witnesses a Nemytskii–Volterra operator satisfying every
hypothesis of Remark 3 and `IsVolterraLipschitz` that fails to be additive even a.e. on `(0, 1)`;
see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2105_08249

/-! ### Zero Membership in `∂Φ(0)` Under Coercivity -/

section ZeroSubdifferential

/-- Under coercivity condition `(𝒜₃)`, `(0, 0)` lies in the graph of the subdifferential `∂Φ`,
that is, `0 ∈ ∂Φ(0)`. -/
theorem zero_mem_subdifferential_zero_of_isCoercivePotential {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Φ : V → EReal} {p K : ℝ} (hcoerc : IsCoercivePotential Φ p K) :
    (0 : StrongDual ℝ V) ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ 0 := by
  rcases isCoercivePotential_iff.mp hcoerc with ⟨hbot, -, hK, hΦ0, hgrow⟩
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hbot 0, by rw [hΦ0]; exact EReal.zero_ne_top, fun w ↦ ?_⟩
  simp only [hΦ0, LinearMap.flip_apply, topDualPairing_apply, zero_apply, EReal.coe_zero, add_zero]
  rcases eq_or_ne (Φ w) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · exact (EReal.coe_le_coe_iff.mpr
      (mul_nonneg hK.le (Real.rpow_nonneg (norm_nonneg w) p))).trans (hgrow w hne)

end ZeroSubdifferential

/-! ### Volterra Operator Examples and Linearity Counterexample -/

section VolterraExamples

private lemma aestronglyMeasurable_caratheodory {α H : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup H] {F : α → H → H} {C : ℝ≥0}
    (hF_meas : ∀ v : H, AEStronglyMeasurable (fun x ↦ F x v) μ)
    (hF_lip : ∀ᵐ x ∂μ, LipschitzWith C (F x))
    {z : α → H} (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun x ↦ F x (z x)) μ := by
  classical
  let g : α → H := hz.mk z
  have hg_sm : StronglyMeasurable g := hz.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc α H := hg_sm.approx
  have hFs_meas (n : ℕ) : AEStronglyMeasurable (fun x ↦ F x (s n x)) μ := by
    have heq : (fun x ↦ F x (s n x)) =
        ∑ c ∈ (s n).range, (s n ⁻¹' {c}).indicator (fun y ↦ F y c) := by
      ext x
      rw [Finset.sum_apply, Finset.sum_eq_single (s n x)]
      · simp
      · intro c _ hne
        simp [indicator_of_notMem, Ne.symm hne]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self (s n) x) hnot
    rw [heq]
    exact Finset.aestronglyMeasurable_sum (s n).range fun c _ ↦
      (hF_meas c).indicator ((s n).measurableSet_fiber c)
  refine aestronglyMeasurable_of_tendsto_ae atTop hFs_meas ?_
  filter_upwards [hz.ae_eq_mk, hF_lip] with x hxg hlip
  rw [hxg]
  exact (hlip.continuous.tendsto (g x)).comp (hg_sm.tendsto_approx x)

/-- A linear Volterra integral operator with separately continuous, uniformly bounded operator
kernel `k : ℝ → ℝ → H →L[ℝ] H` satisfies the Volterra Lipschitz condition `(𝒜₄)`. -/
theorem isVolterraLipschitz_integralOp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (k : ℝ → ℝ → H →L[ℝ] H)
    (hk_cont_left : ∀ s : ℝ, Continuous (fun t ↦ k t s))
    (hk_cont_right : ∀ t : ℝ, Continuous (fun s ↦ k t s))
    (hk_bound : ∀ t s : ℝ, ‖k t s‖ ≤ L) :
    IsVolterraLipschitz hT
      (fun (w : C(Icc (0 : ℝ) T, H)) (t : ℝ) ↦
        ∫ s in (0 : ℝ)..t, k t s (w (projIcc 0 T hT.le s))) L := by
  rw [isVolterraLipschitz_iff]
  refine ⟨hL, ?_, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · exact Eventually.of_forall fun t ↦ by simp
  · have hcont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, k t s (w (projIcc 0 T hT.le s))) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      let F : ℝ → ℝ → H := fun t s ↦ k t s (w (projIcc 0 T hT.le s))
      have hF_bd (t s : ℝ) : ‖F t s‖ ≤ L * ‖w‖ :=
        ((k t s).le_opNorm _).trans
          (mul_le_mul (hk_bound t s) (w.norm_coe_le_norm _) (norm_nonneg _) hL)
      have hF_int (t a b : ℝ) : IntervalIntegrable (F t) volume a b :=
        ((hk_cont_right t).clm_apply (w.continuous.comp continuous_projIcc)).intervalIntegrable a b
      have hterm1 : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t₀, (F t s - F t₀ s)) (𝓝 t₀) (𝓝 0) := by
        have hlim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t₀, F t s) (𝓝 t₀)
            (𝓝 (∫ s in (0 : ℝ)..t₀, F t₀ s)) := by
          simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
          refine Tendsto.smul tendsto_const_nhds ?_
          refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L * ‖w‖)
            (Eventually.of_forall fun t ↦
              ((hk_cont_right t).clm_apply
                (w.continuous.comp continuous_projIcc)).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ hF_bd t s)
            (integrableOn_const measure_Ioc_lt_top.ne)
            (Eventually.of_forall fun s ↦
              (((hk_cont_left s).clm_apply continuous_const).tendsto t₀))
        have hsub := hlim.sub (tendsto_const_nhds (x := ∫ s in (0 : ℝ)..t₀, F t₀ s))
        rw [sub_self] at hsub
        exact hsub.congr fun t ↦ (intervalIntegral.integral_sub (hF_int t 0 t₀)
          (hF_int t₀ 0 t₀)).symm
      have hterm2 : Tendsto (fun t ↦ ∫ s in t₀..t, F t s) (𝓝 t₀) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun t ↦ (L * ‖w‖) * |t - t₀|) (fun t ↦ ?_) ?_
        · exact (intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hF_bd t s).trans_eq
            (by rw [abs_sub_comm, mul_comm])
        · simpa only [Pi.sub_apply, id_eq, sub_self, abs_zero, mul_zero] using
            ((continuous_id.sub (continuous_const (y := t₀))).abs.tendsto t₀).const_mul (L * ‖w‖)
      have hsum := (hterm1.add hterm2).add_const (∫ s in (0 : ℝ)..t₀, F t₀ s)
      rw [zero_add, zero_add] at hsum
      refine hsum.congr fun t ↦ ?_
      rw [intervalIntegral.integral_sub (hF_int t 0 t₀) (hF_int t₀ 0 t₀),
        sub_add_eq_add_sub,
        intervalIntegral.integral_add_adjacent_intervals (hF_int t 0 t₀) (hF_int t t₀ t),
        sub_add_cancel]
    exact hcont.aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have hint1 : IntervalIntegrable (fun s ↦ k t s (w₁ (projIcc 0 T hT.le s))) volume 0 t :=
      ((hk_cont_right t).clm_apply (w₁.continuous.comp continuous_projIcc)).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s ↦ k t s (w₂ (projIcc 0 T hT.le s))) volume 0 t :=
      ((hk_cont_right t).clm_apply (w₂.continuous.comp continuous_projIcc)).intervalIntegrable 0 t
    have hnorm_int : IntervalIntegrable
        (fun s ↦ L * ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖) volume 0 t :=
      (((w₁.continuous.comp continuous_projIcc).sub
        (w₂.continuous.comp continuous_projIcc)).norm.const_mul L).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_sub hint1 hint2]
    calc ‖∫ s in (0 : ℝ)..t,
            (k t s (w₁ (projIcc 0 T hT.le s)) - k t s (w₂ (projIcc 0 T hT.le s)))‖
        ≤ ∫ s in (0 : ℝ)..t,
            ‖k t s (w₁ (projIcc 0 T hT.le s)) - k t s (w₂ (projIcc 0 T hT.le s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1.le
      _ ≤ ∫ s in (0 : ℝ)..t, L * ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ := by
          refine intervalIntegral.integral_mono_on ht.1.le (hint1.sub hint2).norm hnorm_int
            fun s _ ↦ ?_
          rw [← map_sub]
          exact ((k t s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hk_bound t s) (norm_nonneg _))
      _ = L * ∫ s in (0 : ℝ)..t, ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ :=
          intervalIntegral.integral_const_mul L _

/-- A Carathéodory nonlinear Nemytskii–Volterra operator
`w ↦ (t ↦ B_out t (∫ s in 0..t, b_in t s (w s)))` with outer Carathéodory map `B_out` on
`(0, T) × H` (`L₁`-Lipschitz) and inner Carathéodory kernel `b_in` on
`{(t, s) | 0 < t < T, 0 < s < t}` (`L₂`-Lipschitz) satisfies the Volterra Lipschitz condition
`(𝒜₄)` with constant `L₁ * L₂`. -/
theorem isVolterraLipschitz_nemytskiiVolterra {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T)
    {L₁ L₂ : ℝ≥0} (B_out : ℝ → H → H) (b_in : ℝ → ℝ → H → H)
    (hB_meas : ∀ v : H, AEStronglyMeasurable (fun t ↦ B_out t v) (volume.restrict (Ioo (0 : ℝ) T)))
    (hB0 : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), B_out t 0 = 0)
    (hBLip : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), LipschitzWith L₁ (B_out t))
    (hb_meas : ∀ v : H, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ b_in p.1 p.2 v)
      (volume.restrict {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Ioo (0 : ℝ) p.1}))
    (hb0 : ∀ᵐ p : ℝ × ℝ ∂volume.restrict
      {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Ioo (0 : ℝ) p.1}, b_in p.1 p.2 0 = 0)
    (hbLip : ∀ᵐ p : ℝ × ℝ ∂volume.restrict
      {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Ioo (0 : ℝ) p.1}, LipschitzWith L₂ (b_in p.1 p.2)) :
    IsVolterraLipschitz hT
      (fun (w : C(Icc (0 : ℝ) T, H)) (t : ℝ) ↦
        B_out t (∫ s in (0 : ℝ)..t, b_in t s (w (projIcc 0 T hT.le s))))
      ((L₁ : ℝ) * (L₂ : ℝ)) := by
  let dom : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Ioo (0 : ℝ) p.1}
  have hdom_open : IsOpen dom :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst))
  have hdom_meas : MeasurableSet dom := hdom_open.measurableSet
  have hdom_sub : dom ⊆ Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T := fun p hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.trans hp.1.2⟩
  have hdom_fin : volume dom < ⊤ :=
    (measure_mono hdom_sub).trans_lt (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
  have : IsFiniteMeasure (volume.restrict dom) := isFiniteMeasure_restrict.2 hdom_fin.ne
  have hslice_ae {P : ℝ × ℝ → Prop} (hP : ∀ᵐ p ∂volume.restrict dom, P p) :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t), P (t, s) := by
    rw [ae_restrict_iff' hdom_meas, Measure.volume_eq_prod] at hP
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [Measure.ae_ae_of_ae_prod hP] with t ht htIoo
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ht] with s hs hsIoo
    exact hs ⟨htIoo, hsIoo⟩
  have hG_int (w : C(Icc (0 : ℝ) T, H)) :
      Integrable (dom.indicator fun p : ℝ × ℝ ↦ b_in p.1 p.2 (w (projIcc 0 T hT.le p.2)))
        volume := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ b_in p.1 p.2 (w (projIcc 0 T hT.le p.2))) (volume.restrict dom) :=
      aestronglyMeasurable_caratheodory hb_meas hbLip
        (w.continuous.comp (continuous_projIcc.comp continuous_snd)).aestronglyMeasurable
    have hbd : ∀ᵐ p ∂volume.restrict dom,
        ‖b_in p.1 p.2 (w (projIcc 0 T hT.le p.2))‖ ≤ (L₂ : ℝ) * ‖w‖ := by
      filter_upwards [hb0, hbLip] with p hp0 hplip
      have h1 : ‖b_in p.1 p.2 (w (projIcc 0 T hT.le p.2)) - b_in p.1 p.2 0‖ ≤
          (L₂ : ℝ) * ‖w (projIcc 0 T hT.le p.2) - 0‖ := by
        simpa only [dist_eq_norm] using hplip.dist_le_mul _ 0
      rw [hp0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) L₂.2)
    exact (integrable_indicator_iff hdom_meas).mpr (Integrable.of_bound hmeas ((L₂ : ℝ) * ‖w‖) hbd)
  have hG_slice_int (w : C(Icc (0 : ℝ) T, H)) :
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        IntervalIntegrable (fun s ↦ b_in t s (w (projIcc 0 T hT.le s))) volume 0 t := by
    have hprod : Integrable
        (dom.indicator fun p : ℝ × ℝ ↦ b_in p.1 p.2 (w (projIcc 0 T hT.le p.2)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact hG_int w
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hprod.prod_right_ae] with t ht htIoo
    have heq : (fun s ↦ dom.indicator (fun p : ℝ × ℝ ↦ b_in p.1 p.2 (w (projIcc 0 T hT.le p.2)))
        (t, s)) = (Ioo (0 : ℝ) t).indicator (fun s ↦ b_in t s (w (projIcc 0 T hT.le s))) := by
      ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · have hmem : (t, s) ∈ dom := ⟨htIoo, hs⟩
        simp [hs, hmem]
      · have hnot : (t, s) ∉ dom := fun h ↦ hs h.2
        simp [hs, hnot]
    rw [heq, integrable_indicator_iff measurableSet_Ioo] at ht
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le htIoo.1.le).mpr ht
  rw [isVolterraLipschitz_iff]
  refine ⟨mul_nonneg L₁.2 L₂.2, ?_, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · filter_upwards [hB0, hslice_ae hb0, ae_restrict_mem measurableSet_Ioo] with t ht0 htb0 htIoo
    have hint0 : ∫ s in (0 : ℝ)..t, b_in t s 0 = 0 := by
      rw [intervalIntegral.integral_of_le htIoo.1.le, integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae htb0
    simpa only [ContinuousMap.zero_apply, hint0] using ht0
  · have hint_meas : AEStronglyMeasurable
        (fun t ↦ ∫ s in (0 : ℝ)..t, b_in t s (w (projIcc 0 T hT.le s)))
        (volume.restrict (Ioo (0 : ℝ) T)) := by
      have hprod_meas : AEStronglyMeasurable
          (dom.indicator fun p : ℝ × ℝ ↦ b_in p.1 p.2 (w (projIcc 0 T hT.le p.2)))
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        rw [← Measure.volume_eq_prod]
        exact (hG_int w).aestronglyMeasurable
      refine hprod_meas.integral_prod_right'.restrict.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t htIoo
      have heq : (fun s ↦ dom.indicator (fun p : ℝ × ℝ ↦ b_in p.1 p.2 (w (projIcc 0 T hT.le p.2)))
          (t, s)) = (Ioo (0 : ℝ) t).indicator (fun s ↦ b_in t s (w (projIcc 0 T hT.le s))) := by
        ext s
        by_cases hs : s ∈ Ioo (0 : ℝ) t
        · have hmem : (t, s) ∈ dom := ⟨htIoo, hs⟩
          simp [hs, hmem]
        · have hnot : (t, s) ∉ dom := fun h ↦ hs h.2
          simp [hs, hnot]
      rw [heq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le htIoo.1.le]
    exact aestronglyMeasurable_caratheodory hB_meas hBLip hint_meas
  · filter_upwards [hBLip, hslice_ae hbLip, hG_slice_int w₁, hG_slice_int w₂,
      ae_restrict_mem measurableSet_Ioo] with t htlip hblip hint1 hint2 htIoo
    have hnorm_int : IntervalIntegrable
        (fun s ↦ (L₂ : ℝ) * ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖) volume 0 t :=
      (((w₁.continuous.comp continuous_projIcc).sub
        (w₂.continuous.comp continuous_projIcc)).norm.const_mul (L₂ : ℝ)).intervalIntegrable 0 t
    have hae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t),
        ‖b_in t s (w₁ (projIcc 0 T hT.le s)) - b_in t s (w₂ (projIcc 0 T hT.le s))‖ ≤
          (L₂ : ℝ) * ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hblip.mono fun s hs ↦ by simpa only [dist_eq_norm] using hs.dist_le_mul _ _
    calc ‖B_out t (∫ s in (0 : ℝ)..t, b_in t s (w₁ (projIcc 0 T hT.le s))) -
            B_out t (∫ s in (0 : ℝ)..t, b_in t s (w₂ (projIcc 0 T hT.le s)))‖
        ≤ (L₁ : ℝ) * ‖(∫ s in (0 : ℝ)..t, b_in t s (w₁ (projIcc 0 T hT.le s))) -
            (∫ s in (0 : ℝ)..t, b_in t s (w₂ (projIcc 0 T hT.le s)))‖ := by
          simpa only [dist_eq_norm] using htlip.dist_le_mul _ _
      _ = (L₁ : ℝ) * ‖∫ s in (0 : ℝ)..t,
            (b_in t s (w₁ (projIcc 0 T hT.le s)) - b_in t s (w₂ (projIcc 0 T hT.le s)))‖ := by
          rw [← intervalIntegral.integral_sub hint1 hint2]
      _ ≤ (L₁ : ℝ) * ∫ s in (0 : ℝ)..t,
            ‖b_in t s (w₁ (projIcc 0 T hT.le s)) - b_in t s (w₂ (projIcc 0 T hT.le s))‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm htIoo.1.le) L₁.2
      _ ≤ (L₁ : ℝ) * ∫ s in (0 : ℝ)..t,
            (L₂ : ℝ) * ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ L₁.2
          rw [intervalIntegral.integral_of_le htIoo.1.le,
            intervalIntegral.integral_of_le htIoo.1.le]
          exact setIntegral_mono_ae_restrict
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le htIoo.1.le).mp (hint1.sub hint2).norm)
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le htIoo.1.le).mp hnorm_int) hae_Ioc
      _ = ((L₁ : ℝ) * (L₂ : ℝ)) *
            ∫ s in (0 : ℝ)..t, ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ := by
          rw [intervalIntegral.integral_const_mul, mul_assoc]

/-- Non-vacuity witness for `IsVolterraLipschitz`: the Volterra integration operator on `ℝ` over
`[0, 1]` satisfies `IsVolterraLipschitz` with constant `1` and acts nontrivially on the constant
function `1`. -/
theorem exists_nontrivial_isVolterraLipschitz :
    ∃ (B : C(Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ),
      IsVolterraLipschitz zero_lt_one B 1 ∧ B 1 1 ≠ 0 := by
  let k : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun w t ↦ ∫ s in (0 : ℝ)..t, k t s (w (projIcc 0 1 zero_le_one s)), ?_, ?_⟩
  · simpa [k] using isVolterraLipschitz_integralOp (H := ℝ) zero_lt_one zero_le_one k
      (fun _ ↦ continuous_const) (fun _ ↦ continuous_const) (fun _ _ ↦ by simp [k])
  · simp [k]

/-- Counterexample witnessing that a Carathéodory Nemytskii–Volterra operator satisfying every
hypothesis of the nonlinear example (`B_out t v = |v|`, `b_in t s v = v` on `[0, 1]`, `L₁ = L₂ = 1`)
satisfies `IsVolterraLipschitz` with constant `1` but fails to be additive even a.e. on `(0, 1)`. -/
theorem exists_nemytskiiVolterra_not_additive :
    ∃ (B : C(Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ),
      IsVolterraLipschitz zero_lt_one B 1 ∧
      ∃ (w₁ w₂ : C(Icc (0 : ℝ) 1, ℝ)),
        ¬ (B (w₁ + w₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ B w₁ t + B w₂ t) := by
  let B_out : ℝ → ℝ → ℝ := fun _ v ↦ |v|
  let b_in : ℝ → ℝ → ℝ → ℝ := fun _ _ v ↦ v
  let B : C(Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun w t ↦ B_out t (∫ s in (0 : ℝ)..t, b_in t s (w (projIcc 0 1 zero_le_one s)))
  have hvol : IsVolterraLipschitz zero_lt_one B 1 := by
    have h1 := isVolterraLipschitz_nemytskiiVolterra (H := ℝ) (L₁ := 1) (L₂ := 1) zero_lt_one
      B_out b_in (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦ abs_zero)
      (Eventually.of_forall fun _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [B_out, Real.dist_eq, NNReal.coe_one, one_mul] using
          abs_abs_sub_abs_le_abs_sub x y)
      (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ LipschitzWith.id)
    simpa only [NNReal.coe_one, mul_one] using h1
  refine ⟨B, hvol, 1, -1, fun hae ↦ ?_⟩
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    have h0 : B (1 + -1) t = 0 := by simp [B, B_out, b_in]
    have h1 : B 1 t = t := by simp [B, B_out, b_in, abs_of_pos htIoo.1]
    have h2 : B (-1) t = t := by simp [B, B_out, b_in, abs_of_pos htIoo.1]
    rw [h0, h1, h2] at ht
    linarith [htIoo.1]
  have hzero : volume (Ioo (0 : ℝ) 1) = 0 := by
    have h := ae_iff.mp hfalse
    simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using h
  rw [Real.volume_Ioo] at hzero
  norm_num at hzero

end VolterraExamples

/-! ### Equivalence with Evolutionary Variational Inequalities -/

section VariationalInequality

/-- Subdifferential characterization of a convex differentiable functional restricted by the
indicator of a convex set `K ⊆ V`: for `u ∈ K` and `HasFDerivAt Φ₀ Au u`,
`ξ ∈ ∂(Φ₀ + I_K)(u)` if and only if `ξ(v - u) ≤ Au(v - u)` for every `v ∈ K`. -/
theorem mem_subdifferential_add_indicator_iff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} [DecidablePred (· ∈ K)] (hK : Convex ℝ K) {Φ₀ : V → ℝ}
    (hΦ₀ : ConvexOn ℝ K Φ₀) {u : V} (hu : u ∈ K) {Au ξ : StrongDual ℝ V}
    (hderiv : HasFDerivAt Φ₀ Au u) :
    ξ ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip
        (fun v ↦ if v ∈ K then (Φ₀ v : EReal) else ⊤) u ↔
      ∀ v ∈ K, ξ (v - u) ≤ Au (v - u) := by
  have hline (v : V) : HasDerivAt (fun t : ℝ ↦ Φ₀ (u + t • (v - u))) (Au (v - u)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u
    have hderiv0 : HasFDerivAt Φ₀ Au ((fun t : ℝ ↦ u + t • (v - u)) 0) := by
      simpa only [zero_smul, add_zero] using hderiv
    exact hderiv0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope (v : V) :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (Φ₀ (u + t • (v - u)) - Φ₀ u)) (𝓝[>] (0 : ℝ))
        (𝓝 (Au (v - u))) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp ((hline v).hasDerivWithinAt (s := univ))
    have hmono := hs.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun t ht ↦
      ⟨mem_univ t, ne_of_gt ht⟩)
    exact hmono.congr fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
  rw [TauCeti.mem_subdifferential_ite_iff _ hu]
  constructor
  · intro hineq v hv
    refine ge_of_tendsto (hslope v) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : u + t • (v - u) = (1 - t) • u + t • v := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hmem : u + t • (v - u) ∈ K := by
      rw [hcomb]
      exact hK hu hv (by linarith [ht.2]) ht.1.le (by ring)
    have hle := hineq (u + t • (v - u)) hmem
    simp only [add_sub_cancel_left, map_smul, LinearMap.smul_apply, LinearMap.flip_apply,
      topDualPairing_apply, smul_eq_mul] at hle
    have hdiv : ξ (v - u) ≤ (Φ₀ (u + t • (v - u)) - Φ₀ u) / t :=
      (le_div_iff₀ ht.1).mpr (by linarith)
    rwa [div_eq_inv_mul] at hdiv
  · intro hvi w hw
    simp only [LinearMap.flip_apply, topDualPairing_apply]
    have hconv_le : Au (w - u) ≤ Φ₀ w - Φ₀ u := by
      refine le_of_tendsto (hslope w) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : u + t • (w - u) = (1 - t) • u + t • w := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hc := hΦ₀.2 hu hw (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
      rw [← hcomb, smul_eq_mul, smul_eq_mul] at hc
      have h1 : Φ₀ (u + t • (w - u)) - Φ₀ u ≤ t * (Φ₀ w - Φ₀ u) := by linarith
      calc t⁻¹ * (Φ₀ (u + t • (w - u)) - Φ₀ u)
          ≤ t⁻¹ * (t * (Φ₀ w - Φ₀ u)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.1.le)
        _ = Φ₀ w - Φ₀ u := inv_mul_cancel_left₀ ht.1.ne' _
    linarith [hvi w hw]

/-- Any weak solution of the evolutionary subdifferential inclusion for an indicator-restricted
convex Fréchet-differentiable potential `Φ₀ + I_K` satisfies `y(0) = y₀`, `y(t) ∈ K` a.e., and
the evolutionary variational inequality
`(y'(t) + A(y(t)) + 𝓑(y)(t))(v - y(t)) ≥ f(t)(v - y(t))` for all `v ∈ K` and a.e. `t ∈ (0, T)`. -/
theorem variationalInequality_of_isVolterraInclusionSol {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T p : ℝ} (hT : 0 < T) (hp : 1 < p) {ι : V →L[ℝ] H}
    {K : Set V} [DecidablePred (· ∈ K)] (hK : Convex ℝ K) {Φ₀ : V → ℝ} (hΦ₀ : ConvexOn ℝ K Φ₀)
    {A : V → StrongDual ℝ V} (hderiv : ∀ u ∈ K, HasFDerivAt Φ₀ (A u) u)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} {f : ℝ → StrongDual ℝ V} {y₀ : H}
    {y : Wp1Evolution ι T p}
    (hy : IsVolterraInclusionSol hT ι
      (fun v ↦ if v ∈ K then (Φ₀ v : EReal) else ⊤) p B f y₀ y) :
    y.toContinuousMap hT hp ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        y.value t ∈ K ∧
          ∀ v ∈ K,
            f t (v - y.value t) ≤
              (y.timeDeriv t + A (y.value t) +
                ι.gelfandDual (B (y.toContinuousMap hT hp) t)) (v - y.value t) := by
  rcases isVolterraInclusionSol_iff.mp hy with ⟨yC, hyC_ae, hyC0, -, g, -, hg⟩
  have hyC_eq : y.toContinuousMap hT hp = yC := (y.toContinuousMap_eq_iff hT hp yC).mpr hyC_ae
  refine ⟨hyC_eq.symm ▸ hyC0, ?_⟩
  filter_upwards [hg] with t ⟨ht_sub, ht_eq⟩
  have hmem : y.value t ∈ K := by
    by_contra hnot
    have htop := TauCeti.ne_top_of_mem_subdifferential _ ht_sub
    simp [hnot] at htop
  refine ⟨hmem, fun v hv ↦ ?_⟩
  have hvi := (mem_subdifferential_add_indicator_iff hK hΦ₀ hmem (hderiv _ hmem)).mp ht_sub v hv
  have hgt : g t = f t - y.timeDeriv t - ι.gelfandDual (B yC t) := by
    rw [← ht_eq]; abel
  rw [hyC_eq]
  have hgt' : g t (v - y.value t) =
      f t (v - y.value t) - y.timeDeriv t (v - y.value t) -
        ι.gelfandDual (B yC t) (v - y.value t) := by
    rw [hgt]; simp
  simp only [add_apply]
  linarith

end VariationalInequality

/-! ### Uniqueness in `W_p^1(0, T; V)` -/

section Uniqueness

private lemma cauchySchwarz_integral_norm_sq {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} (hT : 0 < T) (wC : C(Icc (0 : ℝ) T, H)) {r t : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (htT : t ≤ T) :
    (∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖) ^ 2 ≤
      T * ∫ s in Ioo (0 : ℝ) t, ‖wC (projIcc 0 T hT.le s)‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) r)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hcont : Continuous (fun s ↦ ‖wC (projIcc 0 T hT.le s)‖) :=
    (wC.continuous.comp continuous_projIcc).norm
  have hmem_r : MemLp (fun s ↦ ‖wC (projIcc 0 T hT.le s)‖) 2 (volume.restrict (Ioo (0 : ℝ) r)) :=
    MemLp.of_bound hcont.aestronglyMeasurable ‖wC‖ (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact wC.norm_coe_le_norm _)
  have hcs := hmem_r.integral_norm_le_mul_eLpNorm one_le_two
  have hvol_r : (volume.restrict (Ioo (0 : ℝ) r)).real univ = r := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le hr0, sub_zero]
  have heLp_sq : (eLpNorm (fun s ↦ ‖wC (projIcc 0 T hT.le s)‖) 2
      (volume.restrict (Ioo (0 : ℝ) r))).toReal ^ 2 =
      ∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖ ^ 2 := by
    rw [hmem_r.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hcs' : ∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖ ≤
      ∫ s in Ioo (0 : ℝ) r, ‖‖wC (projIcc 0 T hT.le s)‖‖ :=
    setIntegral_mono_on (hmem_r.integrable one_le_two) (hmem_r.integrable one_le_two).norm
      measurableSet_Ioo fun _ _ ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hcs2 : (∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖) ^ 2 ≤
      r * ∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖ ^ 2 := by
    have hmul := hcs'.trans hcs
    rw [← ENNReal.toReal_rpow, ← measureReal_def, hvol_r] at hmul
    have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hmul 2
    rw [mul_pow, heLp_sq, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0] at hsq
    norm_num at hsq
    linarith
  have hmono : ∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖ ^ 2 ≤
      ∫ s in Ioo (0 : ℝ) t, ‖wC (projIcc 0 T hT.le s)‖ ^ 2 :=
    setIntegral_mono_set ((hcont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall (Ioo_subset_Ioo_right hrt))
  exact hcs2.trans (mul_le_mul (hrt.trans htT) hmono (integral_nonneg fun _ ↦ sq_nonneg _) hT.le)

/-- **Uniqueness of solutions to `P(Φ, 𝓑, f, y₀)` in `W_p^1(0, T; V)` (`1 < p`)**: for an injective
embedding `ι : V →L[ℝ] H`, any potential `Φ : V → EReal`, and a Volterra-Lipschitz operator `B`,
the evolutionary subdifferential inclusion `y' + ∂Φ(y) + B(y) ∋ f` with `y(0) = y₀` has at most
one solution in `W_p^1(0, T; V)`. -/
theorem unique_isVolterraInclusionSol {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T p L : ℝ} (hT : 0 < T) (hp : 1 < p) {ι : V →L[ℝ] H} (hι : Function.Injective ι)
    {Φ : V → EReal}
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    {f : ℝ → StrongDual ℝ V} {y₀ : H}
    {y₁ y₂ : Wp1Evolution ι T p}
    (hy₁ : IsVolterraInclusionSol hT ι Φ p B f y₀ y₁)
    (hy₂ : IsVolterraInclusionSol hT ι Φ p B f y₀ y₂) :
    y₁ = y₂ := by
  rcases isVolterraInclusionSol_iff.mp hy₁ with ⟨y₁C', hy₁C_ae, hy₁_init, -, g₁, -, hg₁⟩
  rcases isVolterraInclusionSol_iff.mp hy₂ with ⟨y₂C', hy₂C_ae, hy₂_init, -, g₂, -, hg₂⟩
  rcases isVolterraLipschitz_iff.mp hvol with ⟨hL, -, -, hBLip⟩
  let y₁C : C(Icc (0 : ℝ) T, H) := y₁.toContinuousMap hT hp
  let y₂C : C(Icc (0 : ℝ) T, H) := y₂.toContinuousMap hT hp
  have hy₁C_eq : y₁C = y₁C' := (y₁.toContinuousMap_eq_iff hT hp y₁C').mpr hy₁C_ae
  have hy₂C_eq : y₂C = y₂C' := (y₂.toContinuousMap_eq_iff hT hp y₂C').mpr hy₂C_ae
  rw [← hy₁C_eq] at hy₁_init hg₁
  rw [← hy₂C_eq] at hy₂_init hg₂
  let wC : C(Icc (0 : ℝ) T, H) := y₁C - y₂C
  have hwC0 : wC ⟨0, left_mem_Icc.mpr hT.le⟩ = 0 := by simp [wC, hy₁_init, hy₂_init]
  let h : ℝ → ℝ := fun t ↦ ‖wC (projIcc 0 T hT.le t)‖ ^ 2
  have hh_cont : Continuous h := ((wC.continuous.comp continuous_projIcc).norm).pow 2
  have hh_nn (t : ℝ) : 0 ≤ h t := sq_nonneg _
  have hh_bdd (t : ℝ) (_ : t ∈ Ioc (0 : ℝ) T) : h t ≤ ‖wC‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (wC.norm_coe_le_norm _) 2
  have hL_const : 0 ≤ L * (1 + T ^ 2) := mul_nonneg hL (by positivity)
  have hh_gronwall : ∀ t ∈ Ioc (0 : ℝ) T, h t ≤ 0 + L * (1 + T ^ 2) * ∫ r in Ioo 0 t, h r := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have henergy := Wp1Evolution.norm_sq_sub_norm_sq_eq_integral_diff hT hp y₁ y₂
      ⟨0, left_mem_Icc.mpr hT.le⟩ ⟨t, htIcc⟩
    have hht : h t = 2 * ∫ r in (0 : ℝ)..t, (y₁.timeDeriv r - y₂.timeDeriv r)
        (y₁.value r - y₂.value r) := by
      have h0val : ‖y₁C ⟨0, left_mem_Icc.mpr hT.le⟩ - y₂C ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 = 0 := by
        rw [hy₁_init, hy₂_init, sub_self, norm_zero, zero_pow two_ne_zero]
      dsimp only [h]
      rw [projIcc_of_mem hT.le htIcc]
      change ‖y₁C ⟨t, htIcc⟩ - y₂C ⟨t, htIcc⟩‖ ^ 2 = _
      linarith [henergy, h0val]
    rw [zero_add, hht, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    have hint_lhs : IntegrableOn
        (fun r ↦ 2 * (y₁.timeDeriv r - y₂.timeDeriv r) (y₁.value r - y₂.value r))
        (Ioo (0 : ℝ) t) volume := by
      have hsub : IntegrableOn (fun r ↦ 2 * (y₁.sub y₂).timeDeriv r ((y₁.sub y₂).value r))
          (Ioo (0 : ℝ) t) volume :=
        (((y₁.sub y₂).integrableOn_timeDeriv_apply_value hp).mono_set
          (Ioo_subset_Ioo_right ht.2)).const_mul 2
      refine hsub.congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
          (Lp.coeFn_sub y₁.timeDeriv y₂.timeDeriv),
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2)
          (Lp.coeFn_sub y₁.value y₂.value)] with r hd hv
      simp only [Wp1Evolution.sub_timeDeriv, Wp1Evolution.sub_value, hd, hv, Pi.sub_apply]
    let C_rhs : ℝ := L * T * ∫ s in Ioo (0 : ℝ) t, h s
    have hint_rhs : IntegrableOn (fun r ↦ L * h r + C_rhs) (Ioo (0 : ℝ) t) volume :=
      ((hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul L).add
        (integrableOn_const measure_Ioo_lt_top.ne)
    have hpt_ae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) t),
        2 * (y₁.timeDeriv r - y₂.timeDeriv r) (y₁.value r - y₂.value r) ≤ L * h r + C_rhs := by
      have hsub_Ioo : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hg₁,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo hg₂,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo (hBLip y₁C y₂C),
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo (y₁.value_ae_eq_toContinuousMap hT hp),
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo (y₂.value_ae_eq_toContinuousMap hT hp),
        ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hB_r hv1 hv2 hr_mem
      have hmono : 0 ≤ (g₁ r - g₂ r) (y₁.value r - y₂.value r) := by
        have hm := TauCeti.apply_le_apply_of_mem_subdifferential (B := (topDualPairing ℝ V).flip)
          hr2.1 hr1.1
        simp only [LinearMap.flip_apply, topDualPairing_apply, sub_apply] at hm ⊢
        linarith
      have heq_deriv : y₁.timeDeriv r - y₂.timeDeriv r =
          -(g₁ r - g₂ r) - ι.gelfandDual (B y₁C r - B y₂C r) := by
        have h1 : y₁.timeDeriv r = f r - g₁ r - ι.gelfandDual (B y₁C r) := by rw [← hr1.2]; abel
        have h2 : y₂.timeDeriv r = f r - g₂ r - ι.gelfandDual (B y₂C r) := by rw [← hr2.2]; abel
        rw [h1, h2, map_sub]; abel
      have hpair : (y₁.timeDeriv r - y₂.timeDeriv r) (y₁.value r - y₂.value r) =
          -(g₁ r - g₂ r) (y₁.value r - y₂.value r) -
            ⟪B y₁C r - B y₂C r, wC (projIcc 0 T hT.le r)⟫_ℝ := by
        rw [heq_deriv, sub_apply, neg_apply, ContinuousLinearMap.gelfandDual_apply, map_sub ι,
          hv1, hv2]
        rfl
      have hinner_le : -⟪B y₁C r - B y₂C r, wC (projIcc 0 T hT.le r)⟫_ℝ ≤
          ‖B y₁C r - B y₂C r‖ * ‖wC (projIcc 0 T hT.le r)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      let I_r : ℝ := ∫ s in Ioo (0 : ℝ) r, ‖wC (projIcc 0 T hT.le s)‖
      have hB_norm : ‖B y₁C r - B y₂C r‖ ≤ L * I_r := by
        rw [intervalIntegral.integral_of_le hr_mem.1.le, integral_Ioc_eq_integral_Ioo] at hB_r
        exact hB_r.trans_eq (congrArg (L * ·) (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
          rfl))
      have hIr_sq : I_r ^ 2 ≤ T * ∫ s in Ioo (0 : ℝ) t, h s :=
        cauchySchwarz_integral_norm_sq hT wC hr_mem.1.le hr_mem.2.le ht.2
      have h2ab : 2 * (I_r * ‖wC (projIcc 0 T hT.le r)‖) ≤ I_r ^ 2 + h r := by
        dsimp only [h]; nlinarith [sq_nonneg (I_r - ‖wC (projIcc 0 T hT.le r)‖)]
      calc 2 * (y₁.timeDeriv r - y₂.timeDeriv r) (y₁.value r - y₂.value r)
          ≤ 2 * (L * I_r * ‖wC (projIcc 0 T hT.le r)‖) := by
            have h1 : (y₁.timeDeriv r - y₂.timeDeriv r) (y₁.value r - y₂.value r) ≤
                L * I_r * ‖wC (projIcc 0 T hT.le r)‖ := by
              linarith [mul_le_mul_of_nonneg_right hB_norm (norm_nonneg (wC (projIcc 0 T hT.le r)))]
            linarith
        _ = L * (2 * (I_r * ‖wC (projIcc 0 T hT.le r)‖)) := by ring
        _ ≤ L * (I_r ^ 2 + h r) := mul_le_mul_of_nonneg_left h2ab hL
        _ ≤ L * ((T * ∫ s in Ioo (0 : ℝ) t, h s) + h r) :=
            mul_le_mul_of_nonneg_left (by linarith) hL
        _ = L * h r + C_rhs := by dsimp only [C_rhs]; ring
    have hint_mono := setIntegral_mono_ae_restrict hint_lhs hint_rhs hpt_ae
    have hint_rhs_eval : ∫ r in Ioo (0 : ℝ) t, (L * h r + C_rhs) ≤
        L * (1 + T ^ 2) * ∫ r in Ioo (0 : ℝ) t, h r := by
      have hint_h : IntegrableOn h (Ioo (0 : ℝ) t) volume :=
        hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [integral_add (hint_h.const_mul L) (integrableOn_const measure_Ioo_lt_top.ne),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioo_of_le ht.1.le,
        sub_zero, smul_eq_mul]
      have htr : t * C_rhs ≤ T * C_rhs :=
        mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (mul_nonneg hL hT.le) (integral_nonneg hh_nn))
      calc L * (∫ r in Ioo (0 : ℝ) t, h r) + t * C_rhs
          ≤ L * (∫ r in Ioo (0 : ℝ) t, h r) + T * C_rhs := add_le_add_right htr _
        _ = L * (1 + T ^ 2) * ∫ r in Ioo (0 : ℝ) t, h r := by dsimp only [C_rhs]; ring
    exact (integral_const_mul (2 : ℝ) _).symm.trans_le (hint_mono.trans hint_rhs_eval)
  have hgron := ProbabilityTheory.gronwall_linear_Ioc le_rfl hL_const
    hh_cont.aestronglyMeasurable (fun t _ ↦ hh_nn t) hh_bdd hh_gronwall
  have hwC_zero : wC = 0 := by
    ext ⟨t, ht⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact hwC0
    · have hht0 : h t ≤ 0 := by simpa only [zero_mul] using hgron t ⟨ht_pos, ht.2⟩
      have hsq0 : ‖wC ⟨t, ht⟩‖ ^ 2 ≤ 0 := by
        simpa only [h, projIcc_of_mem hT.le ht] using hht0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  exact Wp1Evolution.toContinuousMap_injective hT hp hι (sub_eq_zero.mp hwC_zero)

end Uniqueness

/-! ### Existence, Regularity, and Energy Estimate for `P(Φ, 𝓑, f, y₀)` -/

section ExistenceAndEnergy

private lemma memLp_volterra_of_isVolterraLipschitz {H : Type*} [NormedAddCommGroup H]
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
      intervalIntegrable_const fun s _ ↦ w.norm_coe_le_norm _).trans ?_
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right htIoo.2.le (norm_nonneg w)
  exact ht.trans ((mul_le_mul_of_nonneg_left hint_le hL).trans_eq (mul_assoc L T ‖w‖).symm)

private lemma exists_hilbert_volterra_fixedPoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    {T L : ℝ} (hT : 0 < T) {ψ : H → EReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_nn : ∀ x : H, 0 ≤ ψ x) (hψ_zero : ψ 0 = 0)
    {y₀H : H} (hy₀H : ψ y₀H ≠ ⊤)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∃ (yC : C(Icc (0 : ℝ) T, H)) (v g : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))),
      yC ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀H ∧
      (∀ t : Icc (0 : ℝ) T, yC t = y₀H + ∫ s in (0 : ℝ)..(t : ℝ), v s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        g t ∈ TauCeti.subdifferential (innerₗ H) ψ (yC (projIcc 0 T hT.le t)) ∧
        v t + g t + B yC t = f t) ∧
      (∀ t : Icc (0 : ℝ) T,
        ψ (yC t) ≤
          (((ψ y₀H).toReal +
            (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) T, ‖f s - B yC s‖ ^ 2 : ℝ) : EReal)) ∧
      ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤
        2 * (ψ y₀H).toReal + ∫ s in Ioo (0 : ℝ) T, ‖f s - B yC s‖ ^ 2 := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  rcases isVolterraLipschitz_iff.mp hvol with ⟨hL, -, -, hBLip⟩
  let BLp : C(Icc (0 : ℝ) T, H) → Lp H 2 μ := fun w ↦
    (memLp_volterra_of_isVolterraLipschitz hvol w).toLp (B w)
  have hex (w : C(Icc (0 : ℝ) T, H)) :=
    exists_subdiff_evolution_sol hT hψ_prop hψ_conv hψ_lsc hψ_nn hψ_zero hy₀H (f - BLp w)
  let S : C(Icc (0 : ℝ) T, H) → C(Icc (0 : ℝ) T, H) := fun w ↦ (hex w).choose
  let vOf : C(Icc (0 : ℝ) T, H) → Lp H 2 μ := fun w ↦ (hex w).choose_spec.choose
  let gOf : C(Icc (0 : ℝ) T, H) → Lp H 2 μ := fun w ↦ (hex w).choose_spec.choose_spec.choose
  have hS_spec (w : C(Icc (0 : ℝ) T, H)) := (hex w).choose_spec.choose_spec.choose_spec
  have hS_step (w₁ w₂ : C(Icc (0 : ℝ) T, H)) (t : Icc (0 : ℝ) T) :
      ‖S w₁ t - S w₂ t‖ ≤
        (2 * L * T) * ∫ r in (0 : ℝ)..(t : ℝ),
          ‖w₁ (projIcc 0 T hT.le r) - w₂ (projIcc 0 T hT.le r)‖ := by
    let φ : ℝ → ℝ := fun u ↦ ‖S w₁ (projIcc 0 T hT.le u) - S w₂ (projIcc 0 T hT.le u)‖
    have hφ_cont : Continuous φ :=
      ((S w₁).continuous.comp continuous_projIcc).sub
        ((S w₂).continuous.comp continuous_projIcc) |>.norm
    obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, t.2.1⟩ hφ_cont.continuousOn
    have hu₀_Icc : u₀ ∈ Icc (0 : ℝ) T := ⟨hu₀_mem.1, hu₀_mem.2.trans t.2.2⟩
    let m : ℝ := φ u₀
    have hm_nn : 0 ≤ m := norm_nonneg _
    let I_t : ℝ := ∫ r in (0 : ℝ)..(t : ℝ), ‖w₁ (projIcc 0 T hT.le r) - w₂ (projIcc 0 T hT.le r)‖
    have hIt_nn : 0 ≤ I_t := intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ norm_nonneg _
    have hstab := subdiff_evolution_stability hT (hS_spec w₁).2.1 (hS_spec w₂).2.1
      (hS_spec w₁).2.2.1 (hS_spec w₂).2.2.1 ⟨u₀, hu₀_Icc⟩
    have hm_eq : ‖S w₁ ⟨u₀, hu₀_Icc⟩ - S w₂ ⟨u₀, hu₀_Icc⟩‖ = m := by
      simp only [m, φ, projIcc_of_mem hT.le hu₀_Icc]
    rw [hm_eq] at hstab
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hdy_mem : MemLp (fun s ↦ S w₁ (projIcc 0 T hT.le s) - S w₂ (projIcc 0 T hT.le s)) 2 μ :=
      MemLp.of_bound (((S w₁).continuous.comp continuous_projIcc).sub
        ((S w₂).continuous.comp continuous_projIcc)).aestronglyMeasurable ‖S w₁ - S w₂‖
        (Eventually.of_forall fun _ ↦ (S w₁ - S w₂).norm_coe_le_norm _)
    have hint_lhs : IntervalIntegrable
        (fun s ↦ ⟪(f - BLp w₁) s - (f - BLp w₂) s,
          S w₁ (projIcc 0 T hT.le s) - S w₂ (projIcc 0 T hT.le s)⟫_ℝ) volume 0 u₀ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (IntegrableOn.congr_set_ae
          (((Lp.memLp (f - BLp w₁)).sub (Lp.memLp (f - BLp w₂))).integrable_inner (𝕜 := ℝ)
            hdy_mem)
          Ioo_ae_eq_Ioc.symm)).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hT.le]; exact hu₀_Icc))
    have hae_sub : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) u₀),
        ⟪(f - BLp w₁) s - (f - BLp w₂) s,
          S w₁ (projIcc 0 T hT.le s) - S w₂ (projIcc 0 T hT.le s)⟫_ℝ ≤ (L * I_t) * m := by
      have hae_Ioo : ∀ᵐ s ∂μ,
          ((f - BLp w₁) s - (f - BLp w₂) s = -(B w₁ s - B w₂ s)) ∧
          ‖B w₁ s - B w₂ s‖ ≤
            L * ∫ r in (0 : ℝ)..s, ‖w₁ (projIcc 0 T hT.le r) - w₂ (projIcc 0 T hT.le r)‖ := by
        filter_upwards [Lp.coeFn_sub f (BLp w₁), Lp.coeFn_sub f (BLp w₂),
          (memLp_volterra_of_isVolterraLipschitz hvol w₁).coeFn_toLp,
          (memLp_volterra_of_isVolterraLipschitz hvol w₂).coeFn_toLp, hBLip w₁ w₂]
          with s hf1 hf2 hb1 hb2 hlip
        refine ⟨?_, hlip⟩
        simp only [hf1, hf2, Pi.sub_apply, BLp, hb1, hb2]; abel
      have h1 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) u₀),
          ((f - BLp w₁) s - (f - BLp w₂) s = -(B w₁ s - B w₂ s)) ∧
          ‖B w₁ s - B w₂ s‖ ≤
            L * ∫ r in (0 : ℝ)..s, ‖w₁ (projIcc 0 T hT.le r) - w₂ (projIcc 0 T hT.le r)‖ := by
        rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := u₀))]
        exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hu₀_Icc.2) hae_Ioo
      filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with s ⟨hs_eq, hs_lip⟩ hsIcc
      have hφs : φ s ≤ m := hu₀_max ⟨hsIcc.1, hsIcc.2.trans hu₀_mem.2⟩
      have hI_le : ∫ r in (0 : ℝ)..s, ‖w₁ (projIcc 0 T hT.le r) - w₂ (projIcc 0 T hT.le r)‖ ≤
          I_t :=
        intervalIntegral.integral_mono_interval le_rfl hsIcc.1 (hsIcc.2.trans hu₀_mem.2)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((((w₁.continuous.comp continuous_projIcc).sub
            (w₂.continuous.comp continuous_projIcc)).norm).intervalIntegrable 0 t)
      calc ⟪(f - BLp w₁) s - (f - BLp w₂) s,
              S w₁ (projIcc 0 T hT.le s) - S w₂ (projIcc 0 T hT.le s)⟫_ℝ
          = -⟪B w₁ s - B w₂ s, S w₁ (projIcc 0 T hT.le s) - S w₂ (projIcc 0 T hT.le s)⟫_ℝ := by
            rw [hs_eq, inner_neg_left]
        _ ≤ ‖B w₁ s - B w₂ s‖ * φ s := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (L * I_t) * m :=
            mul_le_mul (hs_lip.trans (mul_le_mul_of_nonneg_left hI_le hL)) hφs (norm_nonneg _)
              (mul_nonneg hL hIt_nn)
    have hstab2 : (1 / 2 : ℝ) * m ^ 2 ≤ (L * T * I_t) * m := by
      have hmono := intervalIntegral.integral_mono_ae_restrict hu₀_mem.1 hint_lhs
        intervalIntegrable_const hae_sub
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hu₀_le : u₀ * ((L * I_t) * m) ≤ T * ((L * I_t) * m) :=
        mul_le_mul_of_nonneg_right hu₀_Icc.2 (by positivity)
      linarith
    have hm_le : m ≤ (2 * L * T) * I_t := by
      rcases hm_nn.eq_or_lt with hm0 | hm_pos
      · rw [← hm0]; positivity
      · nlinarith
    have ht_le : ‖S w₁ t - S w₂ t‖ ≤ m := by
      have hmax : φ t.1 ≤ φ u₀ := hu₀_max ⟨t.2.1, le_rfl⟩
      simpa only [m, φ, projIcc_of_mem hT.le t.2] using hmax
    exact ht_le.trans hm_le
  let K_pic : ℝ := 2 * L * T
  have hK_nn : 0 ≤ K_pic := by positivity
  let wSeq : ℕ → C(Icc (0 : ℝ) T, H) := fun n ↦ S^[n] 0
  let M : ℝ := ‖S 0‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hpicard : ∀ (n : ℕ) (t : Icc (0 : ℝ) T),
      ‖wSeq (n + 1) t - wSeq n t‖ ≤ M * (K_pic * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero =>
      intro t
      simpa [wSeq, M] using (S 0).norm_coe_le_norm t
    | succ n ih =>
      intro t
      rw [show wSeq (n + 2) t - wSeq (n + 1) t = S (wSeq (n + 1)) t - S (wSeq n) t by
        simp only [wSeq, Function.iterate_succ_apply']]
      let c : ℝ := M * K_pic ^ n / (n.factorial : ℝ)
      have hint_mono : ∫ r in (0 : ℝ)..(t : ℝ),
            ‖wSeq (n + 1) (projIcc 0 T hT.le r) - wSeq n (projIcc 0 T hT.le r)‖ ≤
          ∫ r in (0 : ℝ)..(t : ℝ), c * r ^ n :=
        intervalIntegral.integral_mono_on t.2.1
          ((((wSeq (n + 1)).continuous.comp continuous_projIcc).sub
            ((wSeq n).continuous.comp continuous_projIcc)).norm.intervalIntegrable 0 t)
          ((continuous_const.mul (continuous_pow n) :
            Continuous fun r : ℝ ↦ c * r ^ n).intervalIntegrable 0 t)
          fun r hr ↦ by
            have hr_Icc : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans t.2.2⟩
            rw [projIcc_of_mem hT.le hr_Icc]
            exact (ih ⟨r, hr_Icc⟩).trans_eq (by dsimp only [c]; rw [mul_pow]; ring)
      refine (hS_step (wSeq (n + 1)) (wSeq n) t).trans <|
        (mul_le_mul_of_nonneg_left hint_mono hK_nn).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      dsimp only [c, K_pic]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
      ring
  have hdist (n : ℕ) : dist (wSeq n) (wSeq (n + 1)) ≤ M * (K_pic * T) ^ n / (n.factorial : ℝ) := by
    rw [dist_comm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    exact fun t ↦ (hpicard n t).trans <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hK_nn t.2.1) (mul_le_mul_of_nonneg_left t.2.2 hK_nn) n)
      hM_nn) (Nat.cast_nonneg _)
  obtain ⟨yC, hyC_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist
    (by simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (K_pic * T)).mul_left M))
  have hS_lip : LipschitzWith (Real.toNNReal (K_pic * T)) S :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (mul_nonneg hK_nn hT.le),
        ContinuousMap.norm_le _ (by positivity)]
      intro t
      rw [ContinuousMap.sub_apply]
      refine (hS_step w₁ w₂ t).trans ?_
      have hint_le : ∫ r in (0 : ℝ)..(t : ℝ),
            ‖w₁ (projIcc 0 T hT.le r) - w₂ (projIcc 0 T hT.le r)‖ ≤ T * ‖w₁ - w₂‖ := by
        refine (intervalIntegral.integral_mono_on t.2.1
          ((((w₁.continuous.comp continuous_projIcc).sub
            (w₂.continuous.comp continuous_projIcc)).norm).intervalIntegrable 0 t)
          intervalIntegrable_const fun r _ ↦ (w₁ - w₂).norm_coe_le_norm _).trans ?_
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left hint_le hK_nn).trans_eq (mul_assoc K_pic T _).symm
  have hSyC : S yC = yC := tendsto_nhds_unique ((hS_lip.continuous.tendsto yC).comp hyC_lim)
    ((hyC_lim.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp [wSeq, Function.iterate_succ_apply'])
  have hspec : S yC ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀H ∧
      (∀ t : Icc (0 : ℝ) T, S yC t = y₀H + ∫ s in (0 : ℝ)..(t : ℝ), vOf yC s) ∧
      (∀ᵐ t ∂μ, gOf yC t ∈ TauCeti.subdifferential (innerₗ H) ψ (S yC (projIcc 0 T hT.le t)) ∧
        vOf yC t + gOf yC t = (f - BLp yC) t) ∧
      (∀ t : Icc (0 : ℝ) T, ψ (S yC t) ≤
        (((ψ y₀H).toReal + (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) T, ‖(f - BLp yC) s‖ ^ 2 : ℝ) : EReal)) ∧
      ∫ s in Ioo (0 : ℝ) T, ‖vOf yC s‖ ^ 2 ≤
        2 * (ψ y₀H).toReal + ∫ s in Ioo (0 : ℝ) T, ‖(f - BLp yC) s‖ ^ 2 := hS_spec yC
  rcases hspec with ⟨hy0, hy_int, hy_ae, hψ_bd, hv_bd⟩
  rw [hSyC] at hy0 hy_int hy_ae hψ_bd
  have hsq_eq : ∫ s in Ioo (0 : ℝ) T, ‖(f - BLp yC) s‖ ^ 2 =
      ∫ s in Ioo (0 : ℝ) T, ‖f s - B yC s‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (BLp yC),
      (memLp_volterra_of_isVolterraLipschitz hvol yC).coeFn_toLp] with s hsub hb
    simp only [hsub, Pi.sub_apply, BLp, hb]
  rw [hsq_eq] at hψ_bd hv_bd
  refine ⟨yC, vOf yC, gOf yC, hy0, hy_int, ?_, hψ_bd, hv_bd⟩
  filter_upwards [hy_ae, Lp.coeFn_sub f (BLp yC),
    (memLp_volterra_of_isVolterraLipschitz hvol yC).coeFn_toLp] with t ⟨hg_mem, hveq⟩ hsub hb
  refine ⟨hg_mem, ?_⟩
  rw [hsub, Pi.sub_apply] at hveq
  dsimp only [BLp] at hveq
  rw [hb] at hveq
  rw [hveq, sub_add_cancel]

private lemma gronwall_energy_bounds_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T L : ℝ} (hT : 0 < T) {ψ : H → EReal}
    (hψ_prop : TauCeti.IsProper ψ) (hψ_nn : ∀ x : H, 0 ≤ ψ x) (hψ_zero : ψ 0 = 0)
    {y₀H : H} {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {yC : C(Icc (0 : ℝ) T, H)} {v g : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hy0 : yC ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀H)
    (hy_int : ∀ t : Icc (0 : ℝ) T, yC t = y₀H + ∫ s in (0 : ℝ)..(t : ℝ), v s)
    (hy_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      g t ∈ TauCeti.subdifferential (innerₗ H) ψ (yC (projIcc 0 T hT.le t)) ∧
      v t + g t + B yC t = f t)
    (hψ_bd : ∀ t : Icc (0 : ℝ) T,
      ψ (yC t) ≤
        (((ψ y₀H).toReal +
          (1 / 2 : ℝ) * ∫ s in Ioo (0 : ℝ) T, ‖f s - B yC s‖ ^ 2 : ℝ) : EReal))
    (hv_bd : ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤
      2 * (ψ y₀H).toReal + ∫ s in Ioo (0 : ℝ) T, ‖f s - B yC s‖ ^ 2) :
    let C_exp := Real.exp ((1 + L * (1 + T ^ 2)) * T)
    let E₀ := ‖y₀H‖ ^ 2 + (ψ y₀H).toReal + ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2
    ‖yC‖ ^ 2 ≤ C_exp * E₀ ∧
    (∀ t : Icc (0 : ℝ) T, ψ (yC t) ≤ (((1 + L ^ 2 * T ^ 3 * C_exp) * E₀ : ℝ) : EReal)) ∧
    ∫ s in Ioo (0 : ℝ) T, ‖v s‖ ^ 2 ≤ 2 * (1 + L ^ 2 * T ^ 3 * C_exp) * E₀ := by
  intro C_exp E₀
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hL : 0 ≤ L := (isVolterraLipschitz_iff.mp hvol).1
  have h0_sub : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) ψ 0 := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hψ_prop.ne_bot 0, by rw [hψ_zero]; exact EReal.zero_ne_top, fun w ↦ ?_⟩
    simpa only [hψ_zero, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero] using
      hψ_nn w
  let h : ℝ → ℝ := fun t ↦ ‖yC (projIcc 0 T hT.le t)‖ ^ 2
  have hh_cont : Continuous h := ((yC.continuous.comp continuous_projIcc).norm).pow 2
  have hh_nn (t : ℝ) : 0 ≤ h t := sq_nonneg _
  have hh_bdd (t : ℝ) (_ : t ∈ Ioc (0 : ℝ) T) : h t ≤ ‖yC‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (yC.norm_coe_le_norm _) 2
  let C_init : ℝ := ‖y₀H‖ ^ 2 + ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2
  have hC_init_nn : 0 ≤ C_init := add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  let α : ℝ := 1 + L * (1 + T ^ 2)
  have hα_nn : 0 ≤ α := by positivity
  have hh_gron : ∀ t ∈ Ioc (0 : ℝ) T, h t ≤ C_init + α * ∫ s in Ioo 0 t, h s := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioc_subset_Icc_self ht
    have hen := norm_sq_sub_norm_sq_eq_two_mul_integral_inner hT y₀H (Lp.memLp v) htIcc
    have hyC_t : y₀H + ∫ s in (0 : ℝ)..t, v s = yC ⟨t, htIcc⟩ := (hy_int ⟨t, htIcc⟩).symm
    rw [hyC_t] at hen
    have hht : h t - ‖y₀H‖ ^ 2 =
        2 * ∫ s in Ioo (0 : ℝ) t, ⟪v s, yC (projIcc 0 T hT.le s)⟫_ℝ := by
      dsimp only [h]
      rw [projIcc_of_mem hT.le htIcc, hen, intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [projIcc_of_mem hT.le hsIcc, hy_int ⟨s, hsIcc⟩]
    have hsub_t : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
    have hyC_mem : MemLp (fun s ↦ yC (projIcc 0 T hT.le s)) 2 μ :=
      MemLp.of_bound (yC.continuous.comp continuous_projIcc).aestronglyMeasurable ‖yC‖
        (Eventually.of_forall fun _ ↦ yC.norm_coe_le_norm _)
    have hint_v : IntegrableOn (fun s ↦ ⟪v s, yC (projIcc 0 T hT.le s)⟫_ℝ) (Ioo (0 : ℝ) T) :=
      (Lp.memLp v).integrable_inner (𝕜 := ℝ) hyC_mem
    have hint_lhs : IntegrableOn (fun s ↦ 2 * ⟪v s, yC (projIcc 0 T hT.le s)⟫_ℝ) (Ioo 0 t) :=
      (hint_v.mono_set hsub_t).const_mul 2
    let C_rhs : ℝ := L * T * ∫ r in Ioo (0 : ℝ) t, h r
    have hint_f2_all : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ioo (0 : ℝ) T) :=
      (Lp.memLp f).norm.integrable_sq
    have hint_f2 : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ioo (0 : ℝ) t) := hint_f2_all.mono_set hsub_t
    have hint_h : IntegrableOn h (Ioo (0 : ℝ) t) :=
      hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun s ↦ ‖f s‖ ^ 2 + (1 + L) * h s + C_rhs) (Ioo 0 t) :=
      (hint_f2.add (hint_h.const_mul (1 + L))).add (integrableOn_const measure_Ioo_lt_top.ne)
    have hpt_ae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
        2 * ⟪v s, yC (projIcc 0 T hT.le s)⟫_ℝ ≤ ‖f s‖ ^ 2 + (1 + L) * h s + C_rhs := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t hy_ae,
        ae_restrict_of_ae_restrict_of_subset hsub_t (hvol.ae_norm_le_integral yC),
        ae_restrict_mem measurableSet_Ioo] with s ⟨hg_mem, hveq⟩ hB_bd hs_mem
      have hmono : 0 ≤ ⟪g s, yC (projIcc 0 T hT.le s)⟫_ℝ := by
        have hm := MonotoneOperator.isSetMonotone_subdifferential ψ hg_mem h0_sub
        simpa only [sub_zero, real_inner_comm] using hm
      have hv_sub : v s = f s - g s - B yC s := by rw [← hveq]; abel
      have hf_in : 2 * ⟪f s, yC (projIcc 0 T hT.le s)⟫_ℝ ≤ ‖f s‖ ^ 2 + h s := by
        dsimp only [h]
        nlinarith [abs_real_inner_le_norm (f s) (yC (projIcc 0 T hT.le s)),
          le_abs_self ⟪f s, yC (projIcc 0 T hT.le s)⟫_ℝ,
          sq_nonneg (‖f s‖ - ‖yC (projIcc 0 T hT.le s)‖)]
      let I_s : ℝ := ∫ r in Ioo (0 : ℝ) s, ‖yC (projIcc 0 T hT.le r)‖
      have hB_norm : ‖B yC s‖ ≤ L * I_s := by
        rwa [intervalIntegral.integral_of_le hs_mem.1.le, integral_Ioc_eq_integral_Ioo] at hB_bd
      have hIs_sq : I_s ^ 2 ≤ T * ∫ r in Ioo (0 : ℝ) t, h r :=
        cauchySchwarz_integral_norm_sq hT yC hs_mem.1.le hs_mem.2.le ht.2
      have hB_in : -2 * ⟪B yC s, yC (projIcc 0 T hT.le s)⟫_ℝ ≤ L * h s + C_rhs := by
        have h1 : -⟪B yC s, yC (projIcc 0 T hT.le s)⟫_ℝ ≤
            L * I_s * ‖yC (projIcc 0 T hT.le s)‖ :=
          ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
            (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _))
        have h2 : 2 * (I_s * ‖yC (projIcc 0 T hT.le s)‖) ≤ I_s ^ 2 + h s := by
          dsimp only [h]; nlinarith [sq_nonneg (I_s - ‖yC (projIcc 0 T hT.le s)‖)]
        have h3 : L * (2 * (I_s * ‖yC (projIcc 0 T hT.le s)‖)) ≤
            L * ((T * ∫ r in Ioo (0 : ℝ) t, h r) + h s) :=
          mul_le_mul_of_nonneg_left (by linarith) hL
        dsimp only [C_rhs]
        linarith
      rw [hv_sub, inner_sub_left, inner_sub_left]
      linarith
    have hmono := setIntegral_mono_ae_restrict hint_lhs hint_rhs hpt_ae
    rw [integral_const_mul] at hmono
    have hrhs_eq : ∫ x in Ioo (0 : ℝ) t, (‖f x‖ ^ 2 + (1 + L) * h x + C_rhs) =
        (∫ x in Ioo (0 : ℝ) t, ‖f x‖ ^ 2) + (1 + L) * (∫ x in Ioo (0 : ℝ) t, h x) + t * C_rhs := by
      have h1 := integral_add (μ := volume.restrict (Ioo (0 : ℝ) t))
        (hint_f2.add (hint_h.const_mul (1 + L)))
        (integrableOn_const (C := C_rhs) measure_Ioo_lt_top.ne)
      have h2 := integral_add (μ := volume.restrict (Ioo (0 : ℝ) t))
        hint_f2 (hint_h.const_mul (1 + L))
      simp only [Pi.add_apply] at h1 h2
      rw [h1, h2, integral_const_mul, setIntegral_const, Real.volume_real_Ioo_of_le ht.1.le,
        sub_zero, smul_eq_mul]
    rw [hrhs_eq] at hmono
    have hf_mono : ∫ s in Ioo (0 : ℝ) t, ‖f s‖ ^ 2 ≤ ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2 :=
      setIntegral_mono_set hint_f2_all
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_t)
    have htC : t * C_rhs ≤ T * C_rhs :=
      mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (mul_nonneg hL hT.le) (integral_nonneg hh_nn))
    have hlin : (1 + L) * (∫ s in Ioo (0 : ℝ) t, h s) + T * C_rhs =
        α * ∫ s in Ioo (0 : ℝ) t, h s := by dsimp only [α, C_rhs]; ring
    dsimp only [C_init]
    linarith
  have hgron := ProbabilityTheory.gronwall_linear_Ioc hC_init_nn hα_nn
    hh_cont.aestronglyMeasurable (fun t _ ↦ hh_nn t) hh_bdd hh_gron
  have hψy0_nn : 0 ≤ (ψ y₀H).toReal := EReal.toReal_nonneg (hψ_nn y₀H)
  have hC_init_le : C_init ≤ E₀ := by dsimp only [C_init, E₀]; linarith
  have hE₀_nn : 0 ≤ E₀ := by linarith
  have hyC_sq_pt (t : Icc (0 : ℝ) T) : ‖yC t‖ ^ 2 ≤ C_exp * E₀ := by
    rcases t.2.1.eq_or_lt with ht0 | ht_pos
    · have ht_eq : t = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext ht0.symm
      rw [ht_eq, hy0]
      have h1 : (1 : ℝ) ≤ C_exp := Real.one_le_exp (mul_nonneg hα_nn hT.le)
      have h2 : ‖y₀H‖ ^ 2 ≤ E₀ := by
        dsimp only [E₀]
        linarith [integral_nonneg (μ := μ) fun s ↦ sq_nonneg ‖f s‖]
      nlinarith
    · have hg := hgron t.1 ⟨ht_pos, t.2.2⟩
      rw [show h t.1 = ‖yC t‖ ^ 2 by simp only [h, projIcc_of_mem hT.le t.2]] at hg
      have hexp : Real.exp (α * t.1) ≤ C_exp :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hα_nn)
      calc ‖yC t‖ ^ 2 ≤ C_init * Real.exp (α * t.1) := hg
        _ ≤ E₀ * C_exp := mul_le_mul hC_init_le hexp (Real.exp_pos _).le hE₀_nn
        _ = C_exp * E₀ := mul_comm _ _
  have hyC_norm_sq : ‖yC‖ ^ 2 ≤ C_exp * E₀ := by
    have h1 : ‖yC‖ ≤ Real.sqrt (C_exp * E₀) := by
      rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
      exact fun t ↦ Real.le_sqrt_of_sq_le (hyC_sq_pt t)
    calc ‖yC‖ ^ 2 ≤ (Real.sqrt (C_exp * E₀)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C_exp * E₀ := Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le hE₀_nn)
  have hforcing_bd : ∫ s in Ioo (0 : ℝ) T, ‖f s - B yC s‖ ^ 2 ≤
      2 * (∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2) + 2 * L ^ 2 * T ^ 3 * C_exp * E₀ := by
    have hB_mem := memLp_volterra_of_isVolterraLipschitz hvol yC
    have hpt : ∀ᵐ s ∂μ, ‖f s - B yC s‖ ^ 2 ≤ 2 * ‖f s‖ ^ 2 + 2 * (L * T * ‖yC‖) ^ 2 := by
      filter_upwards [hvol.ae_norm_le_integral yC, ae_restrict_mem measurableSet_Ioo]
        with s hs hsIoo
      have hB_le : ‖B yC s‖ ≤ L * T * ‖yC‖ := by
        have hint : ∫ r in (0 : ℝ)..s, ‖yC (projIcc 0 T hT.le r)‖ ≤ T * ‖yC‖ := by
          refine (intervalIntegral.integral_mono_on hsIoo.1.le
            ((yC.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 s)
            intervalIntegrable_const fun _ _ ↦ yC.norm_coe_le_norm _).trans ?_
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right hsIoo.2.le (norm_nonneg _)
        exact hs.trans ((mul_le_mul_of_nonneg_left hint hL).trans_eq (mul_assoc _ _ _).symm)
      have hB_sq : ‖B yC s‖ ^ 2 ≤ (L * T * ‖yC‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB_le 2
      nlinarith [norm_sub_sq_real (f s) (B yC s), norm_add_sq_real (f s) (B yC s),
        sq_nonneg ‖f s + B yC s‖]
    have hmono := integral_mono_ae ((Lp.memLp f).sub hB_mem).norm.integrable_sq
      (((Lp.memLp f).norm.integrable_sq.const_mul 2).add (integrable_const _)) hpt
    simp only [Pi.sub_apply, Pi.add_apply] at hmono
    rw [integral_add ((Lp.memLp f).norm.integrable_sq.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, measureReal_restrict_apply_univ,
      Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul] at hmono
    have hT_le : T * (2 * (L * T * ‖yC‖) ^ 2) ≤ 2 * L ^ 2 * T ^ 3 * C_exp * E₀ := by
      have hrew : T * (2 * (L * T * ‖yC‖) ^ 2) = (2 * L ^ 2 * T ^ 3) * ‖yC‖ ^ 2 := by ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left hyC_norm_sq (by positivity)).trans_eq (by ring)
    linarith
  have hE₀_parts : (ψ y₀H).toReal + ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2 ≤ E₀ := by
    dsimp only [E₀]; linarith [sq_nonneg ‖y₀H‖]
  refine ⟨hyC_norm_sq, fun t ↦ (hψ_bd t).trans (EReal.coe_le_coe_iff.mpr ?_), ?_⟩
  · nlinarith
  · nlinarith

/-- **Existence, uniqueness, regularity, and energy estimate for `P(Φ, 𝓑, f, y₀)`**:
for a separable reflexive Banach space `V`, real Hilbert space `H`, evolution triple
`ι : V →L[ℝ] H`, potential `Φ : V → EReal` satisfying `(𝒜₁)`–`(𝒜₃)`, Volterra-Lipschitz operator
`B` satisfying `(𝒜₄)`, forcing `f ∈ L^2(0, T; H)`, and initial datum `y₀ ∈ dom(Φ)`, the initial
value problem `y' + ∂Φ(y) + B(y) ∋ f`, `y(0) = ι y₀` admits a unique weak solution
`y ∈ W_p^1(0, T; V)`, which moreover lies in `L^∞(0, T; V) ∩ H^1(0, T; H)` with an `L^2(0, T; H)`
subdifferential selection `g` and satisfies the explicit energy estimate with constant
`energyBoundConst K L T`. -/
theorem existsUnique_isVolterraInclusionSol_and_energy_estimate {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ) :
    ∃ y : Wp1Evolution ι T p,
      IsVolterraInclusionSol hT ι Φ p B (fun t ↦ ι.gelfandDual (f t)) (ι y₀) y ∧
      (∀ y' : Wp1Evolution ι T p,
        IsVolterraInclusionSol hT ι Φ p B (fun t ↦ ι.gelfandDual (f t)) (ι y₀) y' → y' = y) ∧
      MemLp (y.value : ℝ → V) ∞ (volume.restrict (Ioo (0 : ℝ) T)) ∧
      ∃ (v g : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T))),
        let yC := y.toContinuousMap hT (one_lt_two.trans_le (isCoercivePotential_iff.mp hcoerc).2.1)
        (∀ t : Icc (0 : ℝ) T, yC t = ι y₀ + ∫ s in (0 : ℝ)..(t : ℝ), v s) ∧
        ((y.timeDeriv : ℝ → StrongDual ℝ V) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ ι.gelfandDual (v t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          ι.gelfandDual (g t) ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ (y.value t) ∧
          v t + g t + B yC t = f t) ∧
        ‖yC‖ ^ 2 +
          (eLpNorm (fun t ↦ ‖y.value t‖ ^ p) ∞ (volume.restrict (Ioo (0 : ℝ) T))).toReal +
          ∫ t in Ioo (0 : ℝ) T, ‖v t‖ ^ 2 ≤
          energyBoundConst K L T *
            (‖ι y₀‖ ^ 2 + (Φ y₀).toReal + ∫ t in Ioo (0 : ℝ) T, ‖f t‖ ^ 2) := by
  let μ := volume.restrict (Ioo (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : SeparableSpace H := hι.separableSpace
  have hι_inj : Function.Injective ι := (isEvolutionTriple_iff.mp hι).1
  rcases isCoercivePotential_iff.mp hcoerc with ⟨-, hp2, hK, -, hgrow⟩
  have hp1 : 1 < p := one_lt_two.trans_le hp2
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let ψ : H → EReal := hilbertExtension ι Φ
  have hψ_prop : TauCeti.IsProper ψ := isProper_hilbertExtension hι_inj hcoerc
  have hψ_conv : Convex ℝ {q : H × ℝ | ψ q.1 ≤ q.2} :=
    convex_epigraph_hilbertExtension hι_inj hconv
  have hψ_lsc : LowerSemicontinuous ψ :=
    lowerSemicontinuous_hilbertExtension hrefl hι_inj hconv hlsc hcoerc
  have hψ_nn : ∀ x : H, 0 ≤ ψ x := hilbertExtension_nonneg hcoerc
  have hψ_zero : ψ 0 = 0 := hilbertExtension_zero hι_inj hcoerc
  have hψ_y₀_eq : ψ (ι y₀) = Φ y₀ := hilbertExtension_apply_of_inj hι_inj Φ y₀
  have hψ_y₀ : ψ (ι y₀) ≠ ⊤ := hψ_y₀_eq ▸ mem_effDomain_iff.mp hy₀
  obtain ⟨yC, v, g, hy0, hy_int, hy_ae, hψ_bd, hv_bd⟩ :=
    exists_hilbert_volterra_fixedPoint hT hψ_prop hψ_conv hψ_lsc hψ_nn hψ_zero hψ_y₀ hvol f
  obtain ⟨hyC_sq, hψ_energy, hv_energy⟩ :=
    gronwall_energy_bounds_hilbert hT hψ_prop hψ_nn hψ_zero hvol f hy0 hy_int hy_ae hψ_bd hv_bd
  rw [hψ_y₀_eq] at hyC_sq hψ_energy hv_energy
  let C_exp : ℝ := Real.exp ((1 + L * (1 + T ^ 2)) * T)
  let E₀ : ℝ := ‖ι y₀‖ ^ 2 + (Φ y₀).toReal + ∫ s in Ioo (0 : ℝ) T, ‖f s‖ ^ 2
  have hE₀_nn : 0 ≤ E₀ := add_nonneg
    (add_nonneg (sq_nonneg _) (EReal.toReal_nonneg (hψ_y₀_eq ▸ hψ_nn (ι y₀))))
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hL : 0 ≤ L := (isVolterraLipschitz_iff.mp hvol).1
  let B_V : ℝ := K⁻¹ * (1 + L ^ 2 * T ^ 3 * C_exp) * E₀
  have hBV_nn : 0 ≤ B_V := by positivity
  have hyC_range (t : Icc (0 : ℝ) T) : ∃ x : V, ι x = yC t := by
    by_contra hnot
    have htop := hilbertExtension_of_notMem_range Φ (by simpa [Set.mem_range] using hnot)
    have hle := hψ_energy t
    change hilbertExtension ι Φ (yC t) ≤ _ at hle
    rw [htop] at hle
    exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _)).not_ge hle
  let yV : ℝ → V := fun t ↦ (hyC_range (projIcc 0 T hT.le t)).choose
  have hlift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ι (yV t) = yC ⟨t, ht⟩ := by
    simpa only [yV, projIcc_of_mem hT.le ht] using (hyC_range ⟨t, ht⟩).choose_spec
  have hyV_pow_bd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖yV t‖ ^ p ≤ B_V := by
    have hΦ_le : Φ (yV t) ≤ (((1 + L ^ 2 * T ^ 3 * C_exp) * E₀ : ℝ) : EReal) := by
      have h1 := hψ_energy ⟨t, ht⟩
      dsimp only [ψ] at h1
      rwa [← hlift t ht, hilbertExtension_apply_of_inj hι_inj] at h1
    have hK_le : K * ‖yV t‖ ^ p ≤ (1 + L ^ 2 * T ^ 3 * C_exp) * E₀ :=
      EReal.coe_le_coe_iff.mp
        ((hgrow (yV t) (ne_top_of_le_ne_top (EReal.coe_ne_top _) hΦ_le)).trans hΦ_le)
    calc ‖yV t‖ ^ p = K⁻¹ * (K * ‖yV t‖ ^ p) := (inv_mul_cancel_left₀ hK.ne' _).symm
      _ ≤ K⁻¹ * ((1 + L ^ 2 * T ^ 3 * C_exp) * E₀) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = B_V := by dsimp only [B_V]; ring
  have hyV_norm_bd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖yV t‖ ≤ B_V ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (hyV_pow_bd t ht)
      (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
  have hyV_top : MemLp yV ∞ μ :=
    memLp_top_lift_of_continuous_comp_eq hrefl hι_inj hT hlift hyV_norm_bd
  have hyV_p : MemLp yV (ENNReal.ofReal p) μ := hyV_top.mono_exponent le_top
  have hp'_le_two : ENNReal.ofReal (p / (p - 1)) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hvDual_2 : MemLp (fun t ↦ ι.gelfandDual (v t)) 2 μ := ι.gelfandDual.comp_memLp v
  have hvDual_p' : MemLp (fun t ↦ ι.gelfandDual (v t)) (ENNReal.ofReal (p / (p - 1))) μ :=
    hvDual_2.mono_exponent hp'_le_two
  have hgDual_p' : MemLp (fun t ↦ ι.gelfandDual (g t)) (ENNReal.ofReal (p / (p - 1))) μ :=
    (ι.gelfandDual.comp_memLp g).mono_exponent hp'_le_two
  let y : Wp1Evolution ι T p :=
    { value := hyV_p.toLp yV
      timeDeriv := hvDual_p'.toLp (fun t ↦ ι.gelfandDual (v t))
      hasWeakDeriv := by
        have hv_int : IntegrableOn (v : ℝ → H) (Ioo (0 : ℝ) T) := (Lp.memLp v).integrable one_le_two
        have hw0 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
            (fun t ↦ ι y₀ + ∫ s in (0 : ℝ)..t, v s) v 1 := by
          simpa only [Pi.add_def, zero_add] using
            (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)
              (v := (1 : ℝ)) (ι y₀)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hv_int)
        refine ((hw0.clm_comp ι.gelfandDual).congr_ae ?_).congr_ae_deriv
          hvDual_p'.coeFn_toLp.symm
        filter_upwards [hyV_p.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
        have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
        rw [ht, hlift t htIcc, hy_int ⟨t, htIcc⟩] }
  have hy_ae_yC : (fun t ↦ ι (y.value t)) =ᵐ[μ] fun t ↦ yC (projIcc 0 T hT.le t) := by
    filter_upwards [hyV_p.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
    rw [ht, hlift t htIcc, projIcc_of_mem hT.le htIcc]
  have hy_toC : y.toContinuousMap hT hp1 = yC := (y.toContinuousMap_eq_iff hT hp1 yC).mpr hy_ae_yC
  have hsub_ae : ∀ᵐ t ∂μ,
      ι.gelfandDual (g t) ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ (y.value t) ∧
      v t + g t + B yC t = f t := by
    filter_upwards [hy_ae, hyV_p.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with t ⟨hg_mem, hveq⟩ hyt htIoo
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
    rw [projIcc_of_mem hT.le htIcc, ← hlift t htIcc, ← hyt,
      mem_subdifferential_hilbertExtension_iff hι_inj] at hg_mem
    exact ⟨hg_mem, hveq⟩
  have hsol : IsVolterraInclusionSol hT ι Φ p B (fun t ↦ ι.gelfandDual (f t)) (ι y₀) y := by
    rw [isVolterraInclusionSol_iff]
    refine ⟨yC, hy_ae_yC, hy0, hsub_ae.mono fun t ht ↦ mem_subdiffDomain_iff.mpr ⟨_, ht.1⟩,
      fun t ↦ ι.gelfandDual (g t), hgDual_p', ?_⟩
    filter_upwards [hsub_ae, hvDual_p'.coeFn_toLp] with t ⟨hg_mem, hveq⟩ htd
    refine ⟨hg_mem, ?_⟩
    change y.timeDeriv t + _ + _ = _
    rw [htd, ← map_add, ← map_add, hveq]
  have hval_top : MemLp (y.value : ℝ → V) ∞ μ := hyV_top.ae_eq hyV_p.coeFn_toLp.symm
  have hess_le : (eLpNorm (fun t ↦ ‖y.value t‖ ^ p) ∞ μ).toReal ≤ B_V := by
    have hpow_meas : AEStronglyMeasurable (fun t ↦ ‖y.value t‖ ^ p) μ :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable y.value).norm
    have h1 : eLpNorm (fun t ↦ ‖y.value t‖ ^ p) ∞ μ ≤ ENNReal.ofReal B_V := by
      have hbd := MeasureTheory.eLpNorm_le_of_ae_bound (p := ∞) hpow_meas (C := B_V) <| by
        filter_upwards [hyV_p.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
        rw [ht, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact hyV_pow_bd t (Ioo_subset_Icc_self htIoo)
      simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hbd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hBV_nn)
  refine ⟨y, hsol, fun y' hy' ↦ unique_isVolterraInclusionSol hT hp1 hι_inj hvol hy' hsol,
    hval_top, v, g, ?_, hvDual_p'.coeFn_toLp, ?_, ?_⟩
  · simpa only [hy_toC] using hy_int
  · simpa only [hy_toC] using hsub_ae
  · rw [hy_toC, energyBoundConst_def]
    have hsum : C_exp * E₀ + B_V + 2 * (1 + L ^ 2 * T ^ 3 * C_exp) * E₀ =
        (C_exp + (2 + K⁻¹) * (1 + L ^ 2 * T ^ 3 * C_exp)) * E₀ := by dsimp only [B_V]; ring
    linarith

/-- Existence and uniqueness of the weak solution in `W_p^1(0, T; V)` to `P(Φ, 𝓑, f, y₀)` under
conditions `(𝒜₁)`–`(𝒜₄)`, `f ∈ L^2(0, T; H)`, and `y₀ ∈ dom(Φ)`. -/
theorem existsUnique_isVolterraInclusionSol {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {T p K L : ℝ} (hT : 0 < T) {ι : V →L[ℝ] H} (hι : IsEvolutionTriple ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K)
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hvol : IsVolterraLipschitz hT B L)
    (f : Lp H 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {y₀ : V} (hy₀ : y₀ ∈ effDomain Φ) :
    ∃! y : Wp1Evolution ι T p,
      IsVolterraInclusionSol hT ι Φ p B (fun t ↦ ι.gelfandDual (f t)) (ι y₀) y := by
  obtain ⟨y, hsol, huniq, -⟩ :=
    existsUnique_isVolterraInclusionSol_and_energy_estimate hrefl hT hι hconv hlsc hcoerc hvol f hy₀
  exact ⟨y, hsol, huniq⟩

end ExistenceAndEnergy

end Papers.arxiv_2105_08249

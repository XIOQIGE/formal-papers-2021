module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov, "Picard
   approximation of a singular backward stochastic nonlinear Volterra integral equation",
   arXiv:2109.08950, https://arxiv.org/abs/2109.08950. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08950.Defs
public import PaperLib.Probability.VariationalSPDE.CylindricalWiener

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Refutations of Section 3 Lemmas and Main Theorem (`arXiv:2109.08950`)

This module formalizes the refutations (under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`) of the remaining Section 3 claims in `main.tex`
(`arXiv:2109.08950`):

* **Lemma 3.1 (`\label{lem2}`, `\eqref{11}`, `main.tex:419-428`)**:
  `lemma_3_1_counterexample_a_zero`, `not_lemma_3_1_a_zero` (`a = 0, f = 0, g = 0, \xi = v_0`),
  `lemma_3_1_counterexample_a_pos`, and `not_lemma_3_1` (`a = 1, b = 1, c = 1, \xi = 0,
  f \equiv v_0, g = 0, \rho = \mathrm{id}, \alpha = 3/4, T = 2^{-8}`), showing failure of
  `\eqref{11}` for every `IsPicardSequence` (with an existence witness) under `H1`, `H11`, `H3`,
  and Carathéodory hypotheses.
* **Lemma 3.2 (`\label{lem3}`, `\eqref{19}`, `main.tex:474-481`)**:
  `lemma_3_2_counterexample` and `not_lemma_3_2`, refuting `\eqref{19}` for
  `f(t, s, \omega, x, y) = x, g = 0, \xi = v_0, \rho = \mathrm{id}, a = b = c = 1, \alpha = 3/4,
  T = 2^{-14}` at `j = 1, k = 1, t = 0`.
* **Lemma 3.3 (`\label{lem4}`, `main.tex:504-510`)**:
  `lemma_3_3_counterexample_a_zero`, `not_lemma_3_3_constC4_pos` (`a = 0`, where `C_4 = 0`),
  `lemma_3_3_counterexample_a_pos`, and `not_lemma_3_3` (`a = b = c = 1, f(x) = x, g = 0,
  \rho = \mathrm{id}, \alpha = 3/4, T = 2^{-8}, \xi = 10 v_0`, yielding `C_4(0) T < 2^{-22} <
  (64/63)^2 \cdot 100 \cdot 2^{-24} \le \tilde{\varphi}_{1,1}(0)`).
* **Lemma 3.4 (`\label{lem5}`, `main.tex:527-532`)**:
  `lemma_3_4_literal` proves the literal `T_0 \le T` statement at `T_0 = T`, while
  `lemma_3_4_strict_counterexample` and `not_lemma_3_4_strict` refute the intended strict
  `T_0 < T` version (`a = 0, b = c = 1, f(x) = x, g = 0, \xi = v_0`).
* **Theorem 3.1 (`main.tex:586-588`)**:
  `theorem_3_1_counterexample` and `not_theorem_3_1`, refuting mild-solution existence under all
  standing hypotheses via `f(t, s, \omega, x, y) = \mathbf{1}_{t \le T/2} v_0`, `g = 0, \xi = 0`,
  because `IsInSpaceM` forces `t \mapsto \mathbf{E}[x(t)]` to be continuous on `[0, T]` whereas
  the mild-solution formula forces a nonzero jump discontinuity at `t = T/2`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2109_08950

/-! ### Private Wiener-basis witness, analytic integrals, and Picard determinacy helpers -/

section PrivateHelpers

private noncomputable def unitHilbertBasisReal : HilbertBasis Unit ℝ ℝ :=
  (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis

private lemma unitHilbertBasisReal_apply (k : Unit) : unitHilbertBasisReal k = (1 : ℝ) := by
  change (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis k = 1
  rw [OrthonormalBasis.coe_toHilbertBasis, OrthonormalBasis.singleton_apply]

private lemma id_real_ne_zero : ContinuousLinearMap.id ℝ ℝ ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun (congrArg DFunLike.coe h) 1)

private lemma exists_traceClassWienerBasis_real :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (w : ℝ≥0 → Ω → ℝ),
      IsTraceClassWienerBasis ℱ P β unitHilbertBasisReal (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ :=
    ProbabilityTheory.exists_isNormalCylindricalBrownian Unit
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨Ω, mΩ, hNontriv, P, ℱ, β, fun t ω ↦ β () t ω, ?_⟩
  rw [isTraceClassWienerBasis_iff]
  refine ⟨hβ, fun _ ↦ zero_le_one, (hasSum_fintype _).summable, fun _ _ ↦ rfl, fun k ↦ ?_,
    fun _ _ ↦ rfl, fun k ↦ ?_,
    (hβ.isCylindricalPreBrownian.isFilteredPreBrownianReal ()).isFilteredQWiener_id_real,
    fun t u ↦ Filter.Eventually.of_forall fun ω ↦ ?_⟩
  · simp [unitHilbertBasisReal_apply]
  · simp [unitHilbertBasisReal_apply]
  · simp [unitHilbertBasisReal_apply, mul_comm]

private lemma with_wiener_basis {G : Prop}
    (h : ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] [Nontrivial Ω] (P : @Measure Ω mΩ)
      [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
      (β : Unit → ℝ≥0 → Ω → ℝ) (w : ℝ≥0 → Ω → ℝ),
      IsTraceClassWienerBasis ℱ P β unitHilbertBasisReal (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w → G) : G := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, w, hW⟩ := exists_traceClassWienerBasis_real
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  exact h Ω P ℱ β w hW

private lemma stronglyMeasurable_ite_le_aux {Ω H : Type*} (m₁ : MeasurableSpace Ω)
    [NormedAddCommGroup H] (t u : ℝ≥0) (c : H) :
    StronglyMeasurable[Subtype.instMeasurableSpace.prod m₁]
      (fun p : Set.Iic u × Ω ↦ if t ≤ p.1.1 then c else 0) := by
  let _ : MeasurableSpace Ω := m₁
  exact StronglyMeasurable.ite
    ((measurableSet_Ici (a := t)).preimage (measurable_subtype_coe.comp measurable_fst))
    stronglyMeasurable_const stronglyMeasurable_const

private lemma isStronglyProgressiveOn_ite_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] (ℱ : Filtration ℝ≥0 mΩ) (T t : ℝ≥0) (c : H) :
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T (fun s (_ : Ω) ↦ if t ≤ s then c else 0) := by
  rw [ProbabilityTheory.isStronglyProgressiveOn_iff]
  exact fun u _ ↦ stronglyMeasurable_ite_le_aux (ℱ u) t u c

private lemma isStronglyProgressiveOn_zero_comp {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (T t : ℝ≥0) (Q_sqrt : U →L[ℝ] U) :
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s (_ : Ω) ↦ if t ≤ s then (0 : U →L[ℝ] H) ∘L Q_sqrt else 0) := by
  simpa only [ContinuousLinearMap.zero_comp, ite_self] using
    ProbabilityTheory.isStronglyProgressiveOn_const ℱ T (0 : U →L[ℝ] H)

private lemma isCaratheodory_const_t {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (ξ : Ω → H)
    (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    (f₀ : ℝ≥0 → H) (hf₀_sm : StronglyMeasurable (fun r : ℝ ↦ f₀ r.toNNReal)) :
    IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ (fun t _ _ _ _ ↦ f₀ t) (fun _ _ _ _ ↦ 0) where
  xi_meas := hξ_meas
  xi_memLp := hξ_lp
  f_prog t _ _ _ := isStronglyProgressiveOn_ite_le ℱ T t (f₀ t)
  f_time_meas _ _ _ := hf₀_sm.comp_measurable measurable_fst
  f_cont _ _ _ _ _ _ := continuous_const
  g_prog t _ _ := isStronglyProgressiveOn_zero_comp ℱ T t Q_sqrt
  g_hs _ _ _ _ _ _ _ := by
    rw [ContinuousLinearMap.zero_comp]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  g_cont _ _ _ _ _ _ := continuous_const

private lemma isCaratheodory_linear_x {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (ξ : Ω → H)
    (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P) :
    IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ (fun _ _ _ x _ ↦ x) (fun _ _ _ _ ↦ 0) where
  xi_meas := hξ_meas
  xi_memLp := hξ_lp
  f_prog t _ x₀ _ := isStronglyProgressiveOn_ite_le ℱ T t x₀
  f_time_meas _ _ _ := stronglyMeasurable_const
  f_cont _ _ _ _ _ _ := continuous_fst
  g_prog t _ _ := isStronglyProgressiveOn_zero_comp ℱ T t Q_sqrt
  g_hs _ _ _ _ _ _ _ := by
    rw [ContinuousLinearMap.zero_comp]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  g_cont _ _ _ _ _ _ := continuous_const

private lemma assumptionH1_const_t {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (f₀ : ℝ≥0 → H) :
    AssumptionH1 ℱ P Q_sqrt T (fun t _ _ _ _ ↦ f₀ t) (fun _ _ _ _ ↦ 0) where
  f0_prog s _ := isStronglyProgressiveOn_ite_le ℱ T s (f₀ s)
  f0_ae_int := Filter.Eventually.of_forall fun _ _ _ ↦
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  f0_int := integrable_const _
  g0_prog s _ := isStronglyProgressiveOn_zero_comp ℱ T s Q_sqrt
  g0_hs _ _ _ _ _ _ := by
    rw [ContinuousLinearMap.zero_comp]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  g0_ae_int := Filter.Eventually.of_forall fun _ _ _ ↦ by simp [l2ZeroNorm_zero]
  g0_int := by simp [l2ZeroNorm_zero]

private lemma assumptionH1_zero_at_zero {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H) (hf0 : ∀ s u ω, f s u ω 0 0 = 0) :
    AssumptionH1 ℱ P Q_sqrt T f (fun _ _ _ _ ↦ 0) where
  f0_prog s _ := by
    simpa only [hf0, ite_self] using ProbabilityTheory.isStronglyProgressiveOn_const ℱ T (0 : H)
  f0_ae_int := Filter.Eventually.of_forall fun _ _ _ ↦ by simp [hf0]
  f0_int := by simp [hf0]
  g0_prog s _ := isStronglyProgressiveOn_zero_comp ℱ T s Q_sqrt
  g0_hs _ _ _ _ _ _ := by
    rw [ContinuousLinearMap.zero_comp]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  g0_ae_int := Filter.Eventually.of_forall fun _ _ _ ↦ by simp [l2ZeroNorm_zero]
  g0_int := by simp [l2ZeroNorm_zero]

private lemma assumptionH3_id {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H) {a : ℝ} (ha : 0 ≤ a)
    (hf_lip : ∀ t ≤ T, ∀ s, t ≤ s → s ≤ T → ∀ ω : Ω, ∀ x x' : H, ∀ y y' : U →L[ℝ] H,
      ‖f t s ω x y - f t s ω x' y'‖ ^ 2 ≤ ‖x - x'‖ ^ 2 + l2ZeroNorm Q_sqrt (y - y') ^ 2) :
    AssumptionH3 P Q_sqrt T f (fun _ _ _ _ ↦ 0) id a 1 1 where
  c_nonneg := zero_le_one
  a_nonneg := ha
  b_nonneg := zero_le_one
  rho_concave := concaveOn_id (convex_Ici 0)
  rho_monotone := monotone_id.monotoneOn _
  rho_nonneg _ hu := hu
  rho_zero := rfl
  rho_pos _ hu := hu
  rho_osgood δ hδ := by
    have heq : (fun ε : ℝ ↦ Real.log δ - Real.log ε) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ u in ε..δ, (id u)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [show (fun u : ℝ ↦ (id u)⁻¹) = fun u : ℝ ↦ u⁻¹ from rfl,
        integral_inv_of_pos hε hδ, Real.log_div hδ.ne' (Set.mem_Ioi.mp hε).ne']
    refine Tendsto.congr' heq ?_
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  rho_linear_growth u _ := by simp [ha]
  f_lip t ht s hts hsT x x' y y' := Filter.Eventually.of_forall fun ω ↦ by
    simpa only [id_eq, one_mul] using hf_lip t ht s hts hsT ω x x' y y'
  g_lip _ _ _ _ _ _ _ := Filter.Eventually.of_forall fun _ ↦ by simp [l2ZeroNorm_zero]

private lemma integrableOn_sub_rpow_Icc {α : ℝ} (hα : 0 < α) {t T : ℝ≥0} (ht : t ≤ T) :
    IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1)) (Set.Icc (t : ℝ) T) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1)) volume (t : ℝ) T := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (T : ℝ) - (t : ℝ))
      (by linarith : -1 < α - 1)).comp_sub_right (t : ℝ)
    simpa [zero_add, sub_add_cancel] using h0
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (NNReal.coe_le_coe.mpr ht)).mp hint).congr_set_ae Ioc_ae_eq_Icc.symm

private lemma integral_sub_rpow_Icc {α : ℝ} (hα : 0 < α) {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) = ((T : ℝ) - (t : ℝ)) ^ α / α := by
  have htt : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htt,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (α - 1)) (t : ℝ),
    sub_self, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
    Real.zero_rpow hα.ne', sub_zero]

private lemma double_setIntegral_const_Icc {t T : ℝ≥0} (ht : t ≤ T) (c : ℝ) :
    (∫ s in Set.Icc (t : ℝ) T, ∫ _ in Set.Icc s T, c) =
      c * (((T : ℝ) - (t : ℝ)) ^ 2 / 2) := by
  have htt : (t : ℝ) ≤ T := NNReal.coe_le_coe.mpr ht
  have hinner (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) T) :
      (∫ _ in Set.Icc s T, c) = c * ((T : ℝ) - s) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs.2, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le htt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) (T : ℝ), sub_self,
    show (fun x : ℝ ↦ x) = (fun x : ℝ ↦ x ^ (1 : ℝ)) from
      funext fun x ↦ (Real.rpow_one x).symm,
    integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma wienerIntegral_ae_eq_zero_of_adapted_diff
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P)
    {e : HilbertBasis κ ℝ U} {T t : ℝ≥0} (ht : t ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hΦ_zero : ∀ s ≤ t, ∀ ω, Φ s ω = 0)
    {Z : Ω → H} (hZ_meas : StronglyMeasurable[ℱ t] Z) (hZ_ae : Z =ᵐ[P] I T) :
    Z =ᵐ[P] 0 := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hIt_sq : ∫ ω, ‖I t ω‖ ^ 2 ∂P = 0 := by
    rw [hI.integral_norm_sq_eq ht]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hcongr : (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        ∫ _ in Set.Icc (0 : ℝ) t, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [hΦ_zero s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω,
          ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
    dsimp only; rw [hcongr]; simp
  have hIt_zero : I t =ᵐ[P] 0 := by
    have hint := (hI.hasContinuousSupMoment.memLp_eval ht).norm.integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hIt_sq] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hmart := hI.mart_min hβ
  have hZ_int : Integrable Z P :=
    ((hI.hasContinuousSupMoment.memLp_eval le_rfl).integrable one_le_two).congr hZ_ae.symm
  have hZ_set (A : Set Ω) (hA : MeasurableSet[ℱ t] A) :
      ∫ ω in A, Z ω ∂(P.trim (ℱ.le t)) = 0 := by
    rw [← setIntegral_trim (ℱ.le t) hZ_meas hA, setIntegral_congr_ae (ℱ.le t A hA)
      (hZ_ae.mono fun ω hω _ ↦ hω)]
    have hm := hmart.setIntegral_eq ht hA
    simp only [min_self, min_eq_left ht] at hm
    rw [← hm, setIntegral_congr_ae (ℱ.le t A hA) (hIt_zero.mono fun ω hω _ ↦ hω)]; simp
  exact (hZ_meas.ae_eq_trim_iff (ℱ.le t) stronglyMeasurable_zero).mp
    ((hZ_int.trim (ℱ.le t) hZ_meas).ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ ↦
      hZ_set A hA)

private lemma picard_det_ae_eq
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] [MeasurableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {T : ℝ≥0} {α : ℝ} {v₀ : H} {F : ℝ≥0 → ℝ≥0 → H → H} {det : ℕ → ℝ≥0 → H}
    (hdet_cont : ∀ j, ContinuousOn (det j) (Set.Icc 0 T)) (hdet0 : ∀ t ≤ T, det 0 t = v₀)
    (hdet_succ : ∀ j, ∀ t ≤ T, det (j + 1) t = v₀ + ∫ s in Set.Icc (t : ℝ) T,
      (s - (t : ℝ)) ^ (α - 1) • F t s.toNNReal (det j s.toNNReal))
    {xSeq : ℕ → ℝ≥0 → Ω → H} {ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hP : IsPicardSequence ℱ P β e Q_sqrt T α (fun _ ↦ v₀)
      (fun t s _ x _ ↦ F t s x) (fun _ _ _ _ ↦ 0) xSeq ySeq) :
    ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → xSeq j t ω = det j t := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ≥0) T)
  rw [isPicardSequence_iff] at hP
  rcases hP with ⟨hM, hx0, _, hstep⟩
  have hpt_to_all (j : ℕ) (hpt : ∀ t ≤ T, xSeq j t =ᵐ[P] fun _ ↦ det j t) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → xSeq j t ω = det j t := by
    filter_upwards [ae_all_iff.mpr fun n ↦ hpt (q n).1 (q n).2.2] with ω hω t ht
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hq_dense ⟨t, zero_le, ht⟩)
    have hlim1 : Tendsto (fun k ↦ xSeq j (u k).1 ω) atTop (𝓝 (xSeq j t ω)) :=
      (((isInSpaceM_iff.mp (hM j)).2.1 ω).domRestrict.tendsto ⟨t, zero_le, ht⟩).comp hu_lim
    have hlim2 : Tendsto (fun k ↦ det j (u k).1) atTop (𝓝 (det j t)) :=
      (((hdet_cont j).domRestrict).tendsto ⟨t, zero_le, ht⟩).comp hu_lim
    have heq : (fun k ↦ xSeq j (u k).1 ω) = fun k ↦ det j (u k).1 := by
      ext k; obtain ⟨n, hn⟩ := hu_mem k; rw [← hn]; exact hω n
    rw [heq] at hlim1
    exact tendsto_nhds_unique hlim1 hlim2
  intro j
  induction j with
  | zero => exact hpt_to_all 0 fun t ht ↦ (hx0 t ht).mono fun ω hω ↦ hω.trans (hdet0 t ht).symm
  | succ j ih =>
    refine hpt_to_all (j + 1) fun t ht ↦ ?_
    obtain ⟨_, I, hI, hIeq⟩ := hstep (j + 1) (Nat.succ_pos j) t ht
    have hZ_meas : StronglyMeasurable[ℱ t] (fun ω ↦ xSeq (j + 1) t ω - det (j + 1) t) :=
      ((isInSpaceM_iff.mp (hM (j + 1))).1 t zero_le ht).sub stronglyMeasurable_const
    have hZ_ae : (fun ω ↦ xSeq (j + 1) t ω - det (j + 1) t) =ᵐ[P] I T := by
      filter_upwards [ih, hIeq] with ω hω hωeq
      have hcongr : ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) •
            F t s.toNNReal (xSeq j s.toNNReal ω) =
          ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) •
            F t s.toNNReal (det j s.toNNReal) :=
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [hω s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
      simp only [Nat.add_sub_cancel] at hωeq; rw [hωeq, hcongr, ← hdet_succ j t ht]; abel
    have hΦ_zero : ∀ s ≤ t, ∀ ω, (if s ∈ Set.Ioc t T then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
        ((0 + ySeq (j + 1) t s ω) ∘L Q_sqrt) else (0 : U →L[ℝ] H)) = 0 := fun s hs _ ↦ by
      have hnot : s ∉ Set.Ioc t T := fun h ↦ not_lt_of_ge hs h.1
      simp [hnot]
    filter_upwards [wienerIntegral_ae_eq_zero_of_adapted_diff hW.normal_cyl ht hI hΦ_zero
      hZ_meas hZ_ae] with ω hω
    exact sub_eq_zero.mp hω

private lemma exists_picardSequence_of_det
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w)
    {T : ℝ≥0} {α : ℝ} {v₀ : H} (F : ℝ≥0 → ℝ≥0 → H → H) (det : ℕ → ℝ≥0 → H)
    (hdet_cont : ∀ j, ContinuousOn (det j) (Set.Icc 0 T)) (hdet0 : ∀ t ≤ T, det 0 t = v₀)
    (hdet_int : ∀ j, ∀ t ≤ T, IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) •
      F t s.toNNReal (det j s.toNNReal)) (Set.Icc (t : ℝ) T))
    (hdet_succ : ∀ j, ∀ t ≤ T, det (j + 1) t = v₀ + ∫ s in Set.Icc (t : ℝ) T,
      (s - (t : ℝ)) ^ (α - 1) • F t s.toNNReal (det j s.toNNReal)) :
    IsPicardSequence ℱ P β e Q_sqrt T α (fun _ ↦ v₀)
      (fun t s _ x _ ↦ F t s x) (fun _ _ _ _ ↦ 0)
      (fun j t _ ↦ det j t) (fun _ _ _ _ ↦ 0) := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  rw [isPicardSequence_iff]
  refine ⟨fun j ↦ ?_, fun t ht ↦ Filter.Eventually.of_forall fun _ ↦ hdet0 t ht,
    fun _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl, fun j hj t ht ↦ ?_⟩
  · rw [isInSpaceM_iff]
    refine ⟨fun _ _ _ ↦ stronglyMeasurable_const, fun _ ↦ hdet_cont j, memLp_const _,
      fun s _ _ ↦ isStronglyProgressiveOn_zero_comp ℱ T s Q_sqrt,
      fun _ _ _ _ _ _ _ ↦ by
        rw [ContinuousLinearMap.zero_comp]; exact ContinuousLinearMap.isHilbertSchmidt_zero,
      by simp [l2ZeroNorm_zero]⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    refine ⟨Filter.Eventually.of_forall fun _ ↦ by simpa using hdet_int m t ht, 0, ?_,
      Filter.Eventually.of_forall fun _ ↦ by simpa using hdet_succ m t ht⟩
    have hzero : (fun s ω ↦ if s ∈ Set.Ioc t T then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
        (((0 : U →L[ℝ] H) + 0) ∘L Q_sqrt) else 0) = (0 : ℝ≥0 → Ω → (U →L[ℝ] H)) := by
      ext s ω u; simp
    rw [hzero]
    exact ProbabilityTheory.isCylindricalHSWienerIntegral_zero
      hW.normal_cyl.isCylindricalPreBrownian e T

private noncomputable def iterBetaCoeff (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => iterBetaCoeff α m * ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ ((m : ℝ) * α)

private noncomputable def detPolyCoeff (α : ℝ) (T : ℝ≥0) (j : ℕ) (t : ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range (j + 1), iterBetaCoeff α m * ((T : ℝ) - (t : ℝ)) ^ ((m : ℝ) * α)

private lemma intervalIntegrable_unit_beta {α : ℝ} (hα : 0 < α) (m : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) * (1 - u) ^ ((m : ℝ) * α)) volume 0 1 := by
  have hrpow := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
    (by linarith : -1 < α - 1)
  cases m with
  | zero => simpa using hrpow
  | succ m =>
    exact hrpow.mul_continuousOn ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * α))

private lemma iterBetaCoeff_one {α : ℝ} (hα : 0 < α) : iterBetaCoeff α 1 = 1 / α := by
  simp only [iterBetaCoeff, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one, one_mul]
  rw [integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
    Real.zero_rpow hα.ne', Real.one_rpow, sub_zero]

private lemma iterBetaCoeff_two_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (α ^ 2 * (α + 1))⁻¹ ≤ iterBetaCoeff α 2 := by
  have h1 : iterBetaCoeff α 2 = (1 / α) * ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ α := by
    rw [iterBetaCoeff, iterBetaCoeff_one hα0]; simp
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) * (1 - u)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).mul_continuousOn
      (continuousOn_const.sub continuousOn_id)
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) * (1 - u) ^ α) volume 0 1 := by
    simpa using intervalIntegrable_unit_beta hα0 1
  have hmono : (∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u)) ≤
      ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ α :=
    intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun u hu ↦
      mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (sub_nonneg.mpr hu.2)
        (by linarith [hu.1]) hα1) (Real.rpow_nonneg hu.1 _)
  have hsub : (∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u)) = (α * (α + 1))⁻¹ := by
    have heq : Set.EqOn (fun u : ℝ ↦ u ^ (α - 1) * (1 - u))
        (fun u : ℝ ↦ u ^ (α - 1) - u ^ α) (Set.Ioc 0 1) := fun u hu ↦ by
      dsimp only; rw [mul_sub, mul_one, ← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α)),
      integral_rpow (Or.inl (by linarith : -1 < α - 1)),
      integral_rpow (Or.inl (by linarith : -1 < α)), sub_add_cancel,
      Real.zero_rpow hα0.ne', Real.zero_rpow (by linarith : α + 1 ≠ 0),
      Real.one_rpow, Real.one_rpow]
    simp only [sub_zero]; field_simp [hα0.ne', (by linarith : α + 1 ≠ 0)]; ring
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left (hsub.symm.trans_le hmono) (one_div_nonneg.mpr hα0.le)
  have hcalc : 1 / α * (α * (α + 1))⁻¹ = (α ^ 2 * (α + 1))⁻¹ := by
    field_simp [hα0.ne', (by linarith : α + 1 ≠ 0)]
  exact hcalc.symm.trans_le hmul

private lemma detPolyCoeff_continuousOn {α : ℝ} (hα : 0 < α) (T : ℝ≥0) (j : ℕ) :
    ContinuousOn (detPolyCoeff α T j) (Set.Icc 0 T) := by
  refine continuousOn_finsetSum _ fun m _ ↦ ContinuousOn.mul continuousOn_const ?_
  cases m with
  | zero => simpa using continuousOn_const
  | succ m =>
    exact (continuousOn_const.sub NNReal.continuous_coe.continuousOn).rpow_const
      fun _ _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * α)

private lemma integral_sub_rpow_mul_term {α : ℝ} (hα : 0 < α) {t T : ℝ≥0} (ht : t ≤ T) (m : ℕ) :
    (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) * ((T : ℝ) - s) ^ ((m : ℝ) * α)) =
      ((T : ℝ) - (t : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * α) *
        ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ ((m : ℝ) * α) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [sub_self, Real.zero_rpow (by positivity : ((m + 1 : ℕ) : ℝ) * α ≠ 0), zero_mul,
      Set.Icc_self, setIntegral_measure_zero _ (measure_singleton _)]
  · set L : ℝ := (T : ℝ) - (t : ℝ)
    have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) * ((T : ℝ) - s) ^ ((m : ℝ) * α)) hL.ne' (t : ℝ)
      (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, zero_add, mul_one, show L + (t : ℝ) = (T : ℝ) by dsimp [L]; ring] at hcomp
    have heq : Set.EqOn
        (fun u : ℝ ↦ (L * u + (t : ℝ) - (t : ℝ)) ^ (α - 1) *
          ((T : ℝ) - (L * u + (t : ℝ))) ^ ((m : ℝ) * α))
        (fun u : ℝ ↦ L ^ (α - 1 + (m : ℝ) * α) * (u ^ (α - 1) * (1 - u) ^ ((m : ℝ) * α)))
        (Set.Ioc 0 1) := fun u hu ↦ by
      dsimp only
      rw [show L * u + (t : ℝ) - (t : ℝ) = L * u by ring,
        show (T : ℝ) - (L * u + (t : ℝ)) = L * (1 - u) by dsimp [L]; ring,
        Real.mul_rpow hL.le hu.1.le, Real.mul_rpow hL.le (sub_nonneg.mpr hu.2), Real.rpow_add hL]
      ring
    have hunit : (∫ u in (0 : ℝ)..1, (L * u + (t : ℝ) - (t : ℝ)) ^ (α - 1) *
          ((T : ℝ) - (L * u + (t : ℝ))) ^ ((m : ℝ) * α)) =
        L ^ (α - 1 + (m : ℝ) * α) *
          ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ ((m : ℝ) * α) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc heq,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    rw [hcomp] at hunit
    have hmul := congrArg (L * ·) hunit
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht), hmul, ← mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; congr 1; push_cast; ring

private lemma detPolyCoeff_succ {α : ℝ} (hα : 0 < α) (T : ℝ≥0) (j : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    1 + ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) * detPolyCoeff α T j s.toNNReal =
      detPolyCoeff α T (j + 1) t := by
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1)) volume (t : ℝ) T := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (T : ℝ) - (t : ℝ))
      (by linarith : -1 < α - 1)).comp_sub_right (t : ℝ)
    simpa [zero_add, sub_add_cancel] using h
  have hint (m : ℕ) :
      IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) *
        (iterBetaCoeff α m * ((T : ℝ) - s) ^ ((m : ℝ) * α))) (Set.Icc (t : ℝ) T) := by
    have hintI : IntervalIntegrable (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) *
        (iterBetaCoeff α m * ((T : ℝ) - s) ^ ((m : ℝ) * α))) volume (t : ℝ) T := by
      cases m with
      | zero => simpa using hrpow.mul_const (iterBetaCoeff α 0)
      | succ m =>
        exact hrpow.mul_continuousOn (continuousOn_const.mul
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * α)))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (NNReal.coe_le_coe.mpr ht)).mp hintI).congr_set_ae Ioc_ae_eq_Icc.symm
  have hcongr : (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) *
        detPolyCoeff α T j s.toNNReal) =
      ∫ s in Set.Icc (t : ℝ) T, ∑ m ∈ Finset.range (j + 1),
        (s - (t : ℝ)) ^ (α - 1) * (iterBetaCoeff α m * ((T : ℝ) - s) ^ ((m : ℝ) * α)) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      simp [detPolyCoeff, Real.coe_toNNReal s (le_trans NNReal.zero_le_coe hs.1), Finset.mul_sum]
  rw [hcongr, integral_finsetSum _ fun m _ ↦ hint m]
  have hterm (m : ℕ) : (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) *
        (iterBetaCoeff α m * ((T : ℝ) - s) ^ ((m : ℝ) * α))) =
      iterBetaCoeff α (m + 1) * ((T : ℝ) - (t : ℝ)) ^ (((m + 1 : ℕ) : ℝ) * α) := by
    have heq : (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) *
          (iterBetaCoeff α m * ((T : ℝ) - s) ^ ((m : ℝ) * α))) =
        fun s : ℝ ↦ iterBetaCoeff α m *
          ((s - (t : ℝ)) ^ (α - 1) * ((T : ℝ) - s) ^ ((m : ℝ) * α)) := funext fun _ ↦ by ring
    rw [heq, integral_const_mul, integral_sub_rpow_mul_term hα ht m]
    simp only [iterBetaCoeff]; ring
  simp_rw [hterm]
  conv_rhs => rw [detPolyCoeff, Finset.sum_range_succ']
  have hβ0 : iterBetaCoeff α 0 = 1 := rfl
  simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one, hβ0]; ring

private lemma detPoly_picard_package {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {β : Unit → ℝ≥0 → Ω → ℝ} {w : ℝ≥0 → Ω → ℝ}
    (hW : IsTraceClassWienerBasis ℱ P β unitHilbertBasisReal (fun _ ↦ 1)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w)
    (T : ℝ≥0) {α : ℝ} (hα : 0 < α) (v₀ : H) :
    let det : ℕ → ℝ≥0 → H := fun j t ↦ detPolyCoeff α T j t • v₀
    IsPicardSequence ℱ P β unitHilbertBasisReal (ContinuousLinearMap.id ℝ ℝ) T α
      (fun _ ↦ v₀) (fun _ _ _ x _ ↦ x) (fun _ _ _ _ ↦ 0) (fun j t _ ↦ det j t) 0 ∧
    (∀ xSeq ySeq,
      IsPicardSequence ℱ P β unitHilbertBasisReal (ContinuousLinearMap.id ℝ ℝ) T α
        (fun _ ↦ v₀) (fun _ _ _ x _ ↦ x) (fun _ _ _ _ ↦ 0) xSeq ySeq →
      ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → xSeq j t ω = det j t) := by
  intro det
  have hcont (j : ℕ) : ContinuousOn (det j) (Set.Icc 0 T) :=
    (detPolyCoeff_continuousOn hα T j).smul continuousOn_const
  have h0 (t : ℝ≥0) (_ : t ≤ T) : det 0 t = v₀ := by simp [det, detPolyCoeff, iterBetaCoeff]
  have hint (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • det j s.toNNReal)
        (Set.Icc (t : ℝ) T) := by
    have hsub : ContinuousOn (fun s : ℝ ↦ detPolyCoeff α T j s.toNNReal) (Set.Icc (t : ℝ) T) :=
      (detPolyCoeff_continuousOn hα T j).comp continuous_real_toNNReal.continuousOn
        fun s hs ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hrpow : IntervalIntegrable (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1)) volume (t : ℝ) T := by
      have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := (T : ℝ) - (t : ℝ))
        (by linarith : -1 < α - 1)).comp_sub_right (t : ℝ)
      simpa [zero_add, sub_add_cancel] using h0
    have hintR := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (NNReal.coe_le_coe.mpr ht)).mp (hrpow.mul_continuousOn
        (by simpa [Set.uIcc_of_le (NNReal.coe_le_coe.mpr ht)] using hsub))).congr_set_ae
      Ioc_ae_eq_Icc.symm
    exact (hintR.smul_const v₀).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [det, smul_smul])
  have hsucc (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      det (j + 1) t = v₀ + ∫ s in Set.Icc (t : ℝ) T,
        (s - (t : ℝ)) ^ (α - 1) • det j s.toNNReal := by
    have hcon : (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • det j s.toNNReal) =
        fun s : ℝ ↦ ((s - (t : ℝ)) ^ (α - 1) * detPolyCoeff α T j s.toNNReal) • v₀ :=
      funext fun s ↦ by simp [det, smul_smul]
    rw [hcon, integral_smul_const]
    conv_rhs => lhs; rw [← one_smul ℝ v₀]
    rw [← add_smul, detPolyCoeff_succ hα T j ht]
  exact ⟨exists_picardSequence_of_det hW (fun _ _ x ↦ x) det hcont h0 hint hsucc,
    fun xSeq ySeq hP ↦ picard_det_ae_eq hW hcont h0 hsucc hP⟩

private lemma phiTilde_det_eq_of_ae {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H]
    {T t : ℝ≥0} {xSeq : ℕ → ℝ≥0 → Ω → H} (j k : ℕ) {det_j det_jk : ℝ≥0 → H}
    (hae_j : ∀ᵐ ω ∂P, ∀ s ≤ T, xSeq j s ω = det_j s)
    (hae_jk : ∀ᵐ ω ∂P, ∀ s ≤ T, xSeq (j + k) s ω = det_jk s) :
    phiTilde P T xSeq j k t =
      (sSup ((fun s : ℝ≥0 ↦ ‖det_jk s - det_j s‖) '' Set.Icc t T)) ^ 2 := by
  rw [phiTilde_def, xSupSqNorm_def]
  have hcongr : (fun ω : Ω ↦
        (sSup ((fun s : ℝ≥0 ↦ ‖xSeq (j + k) s ω - xSeq j s ω‖) '' Set.Icc t T)) ^ 2) =ᵐ[P]
      fun _ ↦ (sSup ((fun s : ℝ≥0 ↦ ‖det_jk s - det_j s‖) '' Set.Icc t T)) ^ 2 := by
    filter_upwards [hae_j, hae_jk] with ω hωj hωjk
    have himg : ((fun s : ℝ≥0 ↦ ‖xSeq (j + k) s ω - xSeq j s ω‖) '' Set.Icc t T) =
        ((fun s : ℝ≥0 ↦ ‖det_jk s - det_j s‖) '' Set.Icc t T) := by
      ext r; simp only [Set.mem_image, Set.mem_Icc]
      constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by rw [hωjk s hs.2, hωj s hs.2]⟩
    rw [himg]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

private lemma phiTilde_det_ge_sq_at {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H]
    {T t s : ℝ≥0} (hts : t ≤ s) (hsT : s ≤ T)
    {xSeq : ℕ → ℝ≥0 → Ω → H} (j k : ℕ) {det_j det_jk : ℝ≥0 → H}
    (hcont_j : ContinuousOn det_j (Set.Icc t T)) (hcont_jk : ContinuousOn det_jk (Set.Icc t T))
    (hae_j : ∀ᵐ ω ∂P, ∀ r ≤ T, xSeq j r ω = det_j r)
    (hae_jk : ∀ᵐ ω ∂P, ∀ r ≤ T, xSeq (j + k) r ω = det_jk r) :
    ‖det_jk s - det_j s‖ ^ 2 ≤ phiTilde P T xSeq j k t := by
  rw [phiTilde_det_eq_of_ae j k hae_j hae_jk]
  have hbdd : BddAbove ((fun r : ℝ≥0 ↦ ‖det_jk r - det_j r‖) '' Set.Icc t T) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_norm.comp_continuousOn (hcont_jk.sub hcont_j))).bddAbove
  exact pow_le_pow_left₀ (norm_nonneg _) (le_csSup hbdd ⟨s, ⟨hts, hsT⟩, rfl⟩) 2

private lemma detPolyCoeff_two_sub_one (α : ℝ) (T t : ℝ≥0) :
    detPolyCoeff α T 2 t - detPolyCoeff α T 1 t =
      iterBetaCoeff α 2 * ((T : ℝ) - (t : ℝ)) ^ (2 * α) := by
  simp only [detPolyCoeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show ((2 : ℕ) : ℝ) * α = 2 * α by norm_num]; ring

private lemma detPolyCoeff_one_sub_zero {α : ℝ} (hα : 0 < α) (T t : ℝ≥0) :
    detPolyCoeff α T 1 t - detPolyCoeff α T 0 t = ((T : ℝ) - (t : ℝ)) ^ α / α := by
  simp only [detPolyCoeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iterBetaCoeff_one hα, Nat.cast_one, one_mul]; ring

private lemma linear_x_det_phiTilde_ge {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T t : ℝ≥0} (ht : t ≤ T) (v₀ : H) {xSeq : ℕ → ℝ≥0 → Ω → H}
    (hae1 : ∀ᵐ ω ∂P, ∀ r ≤ T, xSeq 1 r ω = detPolyCoeff (3 / 4) T 1 r • v₀)
    (hae2 : ∀ᵐ ω ∂P, ∀ r ≤ T, xSeq 2 r ω = detPolyCoeff (3 / 4) T 2 r • v₀) :
    ((64 / 63 : ℝ) * ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) * ‖v₀‖) ^ 2 ≤
      phiTilde P T xSeq 1 1 t := by
  have hge := phiTilde_det_ge_sq_at le_rfl ht 1 1
    (((detPolyCoeff_continuousOn (α := 3 / 4) (by norm_num) T 1).smul
      (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ v₀) (Set.Icc 0 T))).mono
        (Set.Icc_subset_Icc_left zero_le))
    (((detPolyCoeff_continuousOn (α := 3 / 4) (by norm_num) T 2).smul
      (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ v₀) (Set.Icc 0 T))).mono
        (Set.Icc_subset_Icc_left zero_le))
    hae1 hae2
  have hbeta : (64 / 63 : ℝ) ≤ iterBetaCoeff (3 / 4) 2 := by
    have hb := iterBetaCoeff_two_ge (α := 3 / 4) (by norm_num) (by norm_num)
    norm_num at hb; exact hb
  have hdiff_nonneg : 0 ≤ (T : ℝ) - (t : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)
  have hnorm : ‖detPolyCoeff (3 / 4) T 2 t • v₀ - detPolyCoeff (3 / 4) T 1 t • v₀‖ =
      iterBetaCoeff (3 / 4) 2 * ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) * ‖v₀‖ := by
    rw [← sub_smul, detPolyCoeff_two_sub_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (le_trans (by norm_num) hbeta) (Real.rpow_nonneg hdiff_nonneg _))]
    norm_num
  have hle : (64 / 63 : ℝ) * ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) * ‖v₀‖ ≤
      ‖detPolyCoeff (3 / 4) T 2 t • v₀ - detPolyCoeff (3 / 4) T 1 t • v₀‖ := by
    rw [hnorm]; gcongr
  exact (pow_le_pow_left₀ (by positivity) hle 2).trans hge

private lemma two_mul_T8_div_le :
    (2 * ((1 / 256 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1) ≤ 1 / 256 := by
  have h1 : 2 * ((1 / 256 : ℝ≥0) : ℝ) ≤ (1 / 8 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2 := (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num :
      ((1 / 8 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = 1 / 512)
  rw [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, div_le_iff₀ (by norm_num)]; linarith

private lemma two_mul_T14_div_le :
    (2 * ((1 / 16384 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1) ≤
      1 / 256000 := by
  have h1 : 2 * ((1 / 16384 : ℝ≥0) : ℝ) ≤ (1 / 80 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2 := (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num :
      ((1 / 80 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = 1 / 512000)
  rw [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, div_le_iff₀ (by norm_num)]; linarith

private lemma assumptionH11_T8 : AssumptionH11 (1 / 256 : ℝ≥0) (3 / 4) 1 := by
  rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T8_div_le]

private lemma assumptionH11_T14 : AssumptionH11 (1 / 16384 : ℝ≥0) (3 / 4) 1 := by
  rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T14_div_le]

private lemma constC1_const_f_eq {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α a : ℝ) (c₀ : H) :
    constC1 P Q_sqrt T α (fun _ _ _ _ _ ↦ c₀) (fun _ _ _ _ ↦ 0) a 0 =
      16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) *
          ((2 * ‖c₀‖ ^ 2 + 2 * a) * ((T : ℝ) ^ 2 / 2)) +
        2 * (2 * a * ((T : ℝ) ^ 2 / 2)) := by
  rw [constC1_def]
  have hd1 := double_setIntegral_const_Icc (zero_le : (0 : ℝ≥0) ≤ T) (2 * ‖c₀‖ ^ 2 + 2 * a)
  have hd2 := double_setIntegral_const_Icc (zero_le : (0 : ℝ≥0) ≤ T) (2 * a + 2 * (0 : ℝ) ^ 2)
  simp only [l2ZeroNorm_zero, NNReal.coe_zero, sub_zero] at *
  rw [hd1, hd2, integral_const, integral_const, probReal_univ, one_smul, one_smul]; ring

private lemma exp_constC2_T8_lt :
    Real.exp (constC2 (1 / 256 : ℝ≥0) (3 / 4) 1 * ((1 / 256 : ℝ≥0) : ℝ)) < 3 := by
  have hpow : (((1 / 256 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) = 1 / 4096 := by
    rw [show ((1 / 256 : ℝ≥0) : ℝ) = (1 / 16 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlt : constC2 (1 / 256 : ℝ≥0) (3 / 4) 1 * ((1 / 256 : ℝ≥0) : ℝ) < 1 := by
    rw [constC2_def, hpow]; norm_num
  exact (Real.exp_le_exp_of_le hlt.le).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

private lemma constC3_T8_le : constC3 (1 / 256 : ℝ≥0) (3 / 4) 0 ≤ 9 / 128 := by
  rw [constC3_def, NNReal.coe_zero, sub_zero]
  have h := two_mul_T8_div_le; norm_num at h ⊢; linarith

private lemma constC3_T14_lt : constC3 (1 / 16384 : ℝ≥0) (3 / 4) 0 < 1 / 4096 := by
  rw [constC3_def, NNReal.coe_zero, sub_zero]
  have h := two_mul_T14_div_le; norm_num at h ⊢; linarith

private lemma linear_x_standing_hypotheses {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (v₀ : H) {a : ℝ} (ha : 0 ≤ a) :
    IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T (fun _ ↦ v₀)
      (fun _ _ _ (x : H) _ ↦ x) (fun _ _ _ _ ↦ 0) ∧
    AssumptionH1 ℱ P Q_sqrt T (fun _ _ _ (x : H) _ ↦ x) (fun _ _ _ _ ↦ 0) ∧
    AssumptionH3 P Q_sqrt T (fun _ _ _ (x : H) _ ↦ x) (fun _ _ _ _ ↦ 0) id a 1 1 :=
  ⟨isCaratheodory_linear_x ℱ P Q_sqrt T (fun _ ↦ v₀) stronglyMeasurable_const (memLp_const v₀),
   assumptionH1_zero_at_zero ℱ P Q_sqrt T (fun _ _ _ (x : H) _ ↦ x) fun _ _ _ ↦ rfl,
   assumptionH3_id P Q_sqrt T (fun _ _ _ (x : H) _ ↦ x) ha
     fun _ _ _ _ _ _ _ _ (y y' : U →L[ℝ] H) ↦
       le_add_of_nonneg_right (sq_nonneg (l2ZeroNorm Q_sqrt (y - y')))⟩

end PrivateHelpers

/-! ### Refutation of Lemma 3.1 -/

section Lemma31

/-- Counterexample witness in the `a = 0` regime where `constC1` vanishes while the first Picard
iterate has strictly positive running-supremum squared norm. -/
theorem lemma_3_1_counterexample_a_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : v₀ ≠ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ a = 0 ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      (∃ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq) ∧
      (∀ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq →
        constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g a 0 *
          Real.exp (constC2 T α b * ((T : ℝ) - 0)) = 0 ∧ 0 < xSupSqNorm P 0 T (xSeq 1)) := by
  refine with_wiener_basis fun Ω _ _ P _ ℱ β w hW ↦ ?_
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4; let ξ : Ω → H := fun _ ↦ v₀
  let f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H := fun _ _ _ _ _ ↦ 0
  let g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) := fun _ _ _ _ ↦ 0
  let det : ℕ → ℝ≥0 → H := fun _ _ ↦ v₀
  have hcont (j : ℕ) : ContinuousOn (det j) (Set.Icc 0 T) := continuousOn_const
  have h0 (t : ℝ≥0) (_ : t ≤ T) : det 0 t = v₀ := rfl
  have hint (_ : ℕ) (t : ℝ≥0) (_ : t ≤ T) :
      IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • (0 : H)) (Set.Icc (t : ℝ) T) := by simp
  have hsucc (_ : ℕ) (t : ℝ≥0) (_ : t ≤ T) :
      det 1 t = v₀ + ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • (0 : H) := by simp [det]
  have hex := exists_picardSequence_of_det hW (fun _ _ _ ↦ 0) det hcont h0 hint hsucc
  refine ⟨Ω, ‹_›, ‹_›, P, ℱ, β, unitHilbertBasisReal, w, T, α, ξ, f, g, id, 0, 1, 1, hW,
    ⟨by norm_num, by norm_num⟩, by norm_num [T], rfl, zero_lt_one, zero_lt_one,
    isCaratheodory_const_t ℱ P _ T ξ stronglyMeasurable_const (memLp_const v₀)
      (fun _ ↦ 0) stronglyMeasurable_const,
    assumptionH1_zero_at_zero ℱ P _ T f fun _ _ _ ↦ rfl, assumptionH11_T8,
    assumptionH3_id P _ T f le_rfl (fun _ _ _ _ _ _ _ _ _ _ ↦ by
      simp only [f, sub_self, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ⟨_, _, hex⟩, fun xSeq ySeq hP ↦ ⟨?_, ?_⟩⟩
  · dsimp only [f, g]; rw [constC1_const_f_eq]; simp
  · rw [xSupSqNorm_def]
    have hcongr : (fun ω : Ω ↦
          (sSup ((fun s : ℝ≥0 ↦ ‖xSeq 1 s ω‖) '' Set.Icc 0 T)) ^ 2) =ᵐ[P] fun _ ↦ ‖v₀‖ ^ 2 := by
      filter_upwards [picard_det_ae_eq hW hcont h0 hsucc hP 1] with ω hω
      have himg : ((fun s : ℝ≥0 ↦ ‖xSeq 1 s ω‖) '' Set.Icc 0 T) = {‖v₀‖} := by
        ext r; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨s, hs, hr⟩ ↦ hr ▸ by rw [hω s hs.2],
          fun hr ↦ ⟨0, ⟨le_rfl, zero_le⟩, hr ▸ by rw [hω 0 zero_le]⟩⟩
      rw [himg, csSup_singleton]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv₀)

/-- Counterexample witness with strictly positive `a, b, c`, constant unit drift `f ≡ v₀`,
`g = 0`, `ξ = 0`, where every Picard sequence violates the exponential `constC1` bound at `j = 1`,
`t = 0`. -/
theorem lemma_3_1_counterexample_a_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : ‖v₀‖ = 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      (∃ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq) ∧
      (∀ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq →
        constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g a 0 *
          Real.exp (constC2 T α b * ((T : ℝ) - 0)) < xSupSqNorm P 0 T (xSeq 1)) := by
  refine with_wiener_basis fun Ω _ _ P _ ℱ β w hW ↦ ?_
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4; let ξ : Ω → H := 0
  let f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H := fun _ _ _ _ _ ↦ v₀
  let g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) := fun _ _ _ _ ↦ 0
  let det : ℕ → ℝ≥0 → H
    | 0, _ => 0
    | _ + 1, t => (((T : ℝ) - (t : ℝ)) ^ α / α) • v₀
  have hcont (j : ℕ) : ContinuousOn (det j) (Set.Icc 0 T) := by
    cases j with
    | zero => exact continuousOn_const
    | succ _ =>
      exact ContinuousOn.smul (ContinuousOn.div
        ((continuousOn_const.sub NNReal.continuous_coe.continuousOn).rpow_const
          fun _ _ ↦ Or.inr (by norm_num [α])) continuousOn_const (by norm_num [α]))
        continuousOn_const
  have h0 (t : ℝ≥0) (_ : t ≤ T) : det 0 t = 0 := rfl
  have hint (_ : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • v₀) (Set.Icc (t : ℝ) T) :=
    (integrableOn_sub_rpow_Icc (by norm_num [α]) ht).smul_const v₀
  have hsucc (_ : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      det 1 t = 0 + ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • v₀ := by
    rw [zero_add, integral_smul_const, integral_sub_rpow_Icc (by norm_num [α]) ht]
  have hex := exists_picardSequence_of_det hW (fun _ _ _ ↦ v₀) det hcont h0 hint
    (fun j t ht ↦ by simpa using hsucc j t ht)
  refine ⟨Ω, ‹_›, ‹_›, P, ℱ, β, unitHilbertBasisReal, w, T, α, ξ, f, g, id, 1, 1, 1, hW,
    ⟨by norm_num, by norm_num⟩, by norm_num [T], zero_lt_one, zero_lt_one, zero_lt_one,
    isCaratheodory_const_t ℱ P _ T ξ stronglyMeasurable_zero MemLp.zero
      (fun _ ↦ v₀) stronglyMeasurable_const,
    assumptionH1_const_t ℱ P _ T (fun _ ↦ v₀), assumptionH11_T8,
    assumptionH3_id P _ T f zero_le_one (fun _ _ _ _ _ _ _ _ _ _ ↦ by
      simp only [f, sub_self, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ⟨_, _, hex⟩, fun xSeq ySeq hP ↦ ?_⟩
  have hC1_eq := constC1_const_f_eq (P := P) (ContinuousLinearMap.id ℝ ℝ) T α 1 v₀
  have hC1_le : constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 < 1 / 16384 := by
    rw [show f = (fun _ _ _ _ _ ↦ v₀) from rfl, show g = (fun _ _ _ _ ↦ 0) from rfl, hC1_eq,
      hv₀, one_pow]
    have hdiv := two_mul_T8_div_le; norm_num [T, α] at hdiv ⊢; nlinarith
  have hRHS : constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 *
      Real.exp (constC2 T α 1 * ((T : ℝ) - 0)) < 3 / 16384 := by
    have hm1 := mul_le_mul_of_nonneg_right hC1_le.le
      (Real.exp_pos (constC2 T α 1 * ((T : ℝ) - 0))).le
    have hexp : Real.exp (constC2 T α 1 * ((T : ℝ) - 0)) < 3 := by
      simpa [sub_zero, T, α] using exp_constC2_T8_lt
    exact hm1.trans_lt ((mul_lt_mul_of_pos_left hexp (by norm_num : (0 : ℝ) < 1 / 16384)).trans_eq
      (by norm_num))
  have hLHS : 3 / 16384 < xSupSqNorm P 0 T (xSeq 1) := by
    rw [xSupSqNorm_def]
    have hae := picard_det_ae_eq hW hcont h0 (fun j t ht ↦ by simpa using hsucc j t ht) hP 1
    have hcongr : (fun ω : Ω ↦
          (sSup ((fun s : ℝ≥0 ↦ ‖xSeq 1 s ω‖) '' Set.Icc 0 T)) ^ 2) =ᵐ[P]
        fun _ ↦ (sSup ((fun s : ℝ≥0 ↦ ‖det 1 s‖) '' Set.Icc 0 T)) ^ 2 := by
      filter_upwards [hae] with ω hω
      have himg : ((fun s : ℝ≥0 ↦ ‖xSeq 1 s ω‖) '' Set.Icc 0 T) =
          ((fun s : ℝ≥0 ↦ ‖det 1 s‖) '' Set.Icc 0 T) := by
        ext r; simp only [Set.mem_image, Set.mem_Icc]
        constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by rw [hω s hs.2]⟩
      rw [himg]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    have hbdd : BddAbove ((fun s : ℝ≥0 ↦ ‖det 1 s‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn (hcont 1))).bddAbove
    have h0_le : ‖det 1 0‖ ^ 2 ≤ (sSup ((fun s : ℝ≥0 ↦ ‖det 1 s‖) '' Set.Icc 0 T)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩) 2
    have hval : ‖det 1 0‖ = (1 / 64 : ℝ) / (3 / 4 : ℝ) := by
      have hpow : ((T : ℝ) - 0) ^ (3 / 4 : ℝ) = 1 / 64 := by
        rw [show ((T : ℝ) - 0) = (1 / 4 : ℝ) ^ (4 : ℕ) by norm_num [T],
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      simp only [det, NNReal.coe_zero, norm_smul, Real.norm_eq_abs, hv₀, mul_one, α]
      rw [hpow, abs_of_nonneg (by positivity)]
    exact (by norm_num : (3 / 16384 : ℝ) < ((1 / 64 : ℝ) / (3 / 4 : ℝ)) ^ 2).trans_le
      (hval ▸ h0_le)
  exact hRHS.trans hLHS

/-- Negation of the Picard `xSupSqNorm` energy bound in the `a = 0` regime. -/
theorem not_lemma_3_1_a_zero :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g →
          AssumptionH1 ℱ P Q_sqrt T f g → AssumptionH11 T α c →
          AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq → ∀ j : ℕ, 1 ≤ j →
            ∀ t : ℝ≥0, t ≤ T → xSupSqNorm P t T (xSeq j) ≤
              constC1 P Q_sqrt T α f g a t * Real.exp (constC2 T α b * ((T : ℝ) - (t : ℝ))) := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, _, _, _,
    hCar, hH1, hH11, hH3, ⟨xSeq, ySeq, hPicard⟩, hbad⟩ :=
    lemma_3_1_counterexample_a_zero (1 : ℝ) one_ne_zero
  let _ : MeasurableSpace Ω := mΩ
  have hle := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero T α ξ f g ρ a b c hα hT hCar hH1 hH11 hH3
    xSeq ySeq hPicard 1 le_rfl 0 zero_le
  simp only [NNReal.coe_zero] at hle
  obtain ⟨h0, hpos⟩ := hbad xSeq ySeq hPicard
  linarith

/-- Negation of the Picard `xSupSqNorm` energy bound under all standing hypotheses including
`0 < a`, `0 < b`, `0 < c`, `AssumptionH11`, `IsCaratheodoryBSVIECoeffs`, and `Q ≠ 0`. -/
theorem not_lemma_3_1 :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < a → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq → ∀ j : ℕ, 1 ≤ j →
            ∀ t : ℝ≥0, t ≤ T → xSupSqNorm P t T (xSeq j) ≤
              constC1 P Q_sqrt T α f g a t * Real.exp (constC2 T α b * ((T : ℝ) - (t : ℝ))) := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, ha, hb, hc,
    hCar, hH1, hH11, hH3, ⟨xSeq, ySeq, hPicard⟩, hbad⟩ :=
    lemma_3_1_counterexample_a_pos (1 : ℝ) (by simp)
  let _ : MeasurableSpace Ω := mΩ
  have hle := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero T α ξ f g ρ a b c hα hT ha hb hc hCar hH1
    hH11 hH3 xSeq ySeq hPicard 1 le_rfl 0 zero_le
  exact (hbad xSeq ySeq hPicard).not_ge hle

end Lemma31

/-! ### Refutation of Lemma 3.2 -/

section Lemma32

/-- Counterexample witness with linear drift `f(t, s, ω, x, y) = x`, `g = 0`, `ξ = v₀`
(`v₀ ≠ 0`), `ρ = id`, `a = b = c = 1`, `α = 3/4`, and `T = 2⁻¹⁴`, where every standing hypothesis
holds and every Picard sequence violates the inductive `phiTilde` inequality at `j = k = 1`,
`t = 0`. -/
theorem lemma_3_2_counterexample {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : v₀ ≠ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      (∃ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq) ∧
      (∀ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq →
        constC3 T α 0 * ∫ s in Set.Icc (0 : ℝ) T, ρ (phiTilde P T xSeq 0 1 s.toNNReal) <
          phiTilde P T xSeq 1 1 0) := by
  refine with_wiener_basis fun Ω _ _ P _ ℱ β w hW ↦ ?_
  let T : ℝ≥0 := 1 / 16384; let α : ℝ := 3 / 4
  obtain ⟨hCar, hH1, hH3⟩ :=
    linear_x_standing_hypotheses ℱ P (ContinuousLinearMap.id ℝ ℝ) T v₀ zero_le_one
  have hpkg := detPoly_picard_package hW T (by norm_num : (0 : ℝ) < α) v₀
  refine ⟨Ω, ‹_›, ‹_›, P, ℱ, β, unitHilbertBasisReal, w, T, α, fun _ ↦ v₀,
    fun _ _ _ x _ ↦ x, fun _ _ _ _ ↦ 0, id, 1, 1, 1, hW, ⟨by norm_num, by norm_num⟩,
    by norm_num [T], zero_lt_one, zero_lt_one, zero_lt_one, hCar, hH1, assumptionH11_T14, hH3,
    ⟨_, _, hpkg.1⟩, fun xSeq ySeq hP ↦ ?_⟩
  have hae := hpkg.2 xSeq ySeq hP
  have hv_sq : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hphi01 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) :
      phiTilde P T xSeq 0 1 s.toNNReal =
        (((T : ℝ) - s) ^ (3 / 2 : ℝ) / (9 / 16 : ℝ)) * ‖v₀‖ ^ 2 := by
    have hs_le : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    rw [phiTilde_det_eq_of_ae 0 1 (hae 0) (hae 1)]
    have hcont : ContinuousOn
        (fun r : ℝ≥0 ↦ ‖detPolyCoeff α T 1 r • v₀ - detPolyCoeff α T 0 r • v₀‖)
        (Set.Icc s.toNNReal T) :=
      continuous_norm.comp_continuousOn
        ((((detPolyCoeff_continuousOn (by norm_num : (0 : ℝ) < α) T 1).smul
            (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ v₀) (Set.Icc 0 T))).sub
          ((detPolyCoeff_continuousOn (by norm_num : (0 : ℝ) < α) T 0).smul
            (continuousOn_const : ContinuousOn (fun _ : ℝ≥0 ↦ v₀) (Set.Icc 0 T)))).mono
          (Set.Icc_subset_Icc_left (zero_le : 0 ≤ s.toNNReal)))
    have hbdd : BddAbove
        ((fun r : ℝ≥0 ↦ ‖detPolyCoeff α T 1 r • v₀ - detPolyCoeff α T 0 r • v₀‖) ''
          Set.Icc s.toNNReal T) := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    have hsup_eq : sSup
        ((fun r : ℝ≥0 ↦ ‖detPolyCoeff α T 1 r • v₀ - detPolyCoeff α T 0 r • v₀‖) ''
          Set.Icc s.toNNReal T) = (((T : ℝ) - s) ^ α / α) * ‖v₀‖ := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨s.toNNReal, le_rfl, hs_le⟩) ?_) ?_
      · rintro _ ⟨r, hr, rfl⟩
        dsimp only
        have hr2 : (r : ℝ) ≤ T := NNReal.coe_le_coe.mpr hr.2
        rw [← sub_smul, detPolyCoeff_one_sub_zero (by norm_num : (0 : ℝ) < α) T r, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr2) _)
            (by norm_num [α]))]
        have hr1 : s ≤ (r : ℝ) := by
          simpa [Real.coe_toNNReal s hs.1] using NNReal.coe_le_coe.mpr hr.1
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (sub_nonneg.mpr hr2) (by linarith) (by norm_num [α]))
          (by norm_num [α])) (norm_nonneg _)
      · have hmem := le_csSup hbdd ⟨s.toNNReal, ⟨le_rfl, hs_le⟩, rfl⟩
        dsimp only at hmem
        rwa [← sub_smul, detPolyCoeff_one_sub_zero (by norm_num : (0 : ℝ) < α) T s.toNNReal,
          norm_smul, Real.norm_eq_abs, Real.coe_toNNReal s hs.1,
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
            (by norm_num [α]))] at hmem
    rw [hsup_eq, mul_pow, div_pow, ← Real.rpow_natCast (((T : ℝ) - s) ^ α) 2,
      ← Real.rpow_mul (sub_nonneg.mpr hs.2)]
    norm_num [α]
  have hRHS : constC3 T α 0 * ∫ s in Set.Icc (0 : ℝ) T, id (phiTilde P T xSeq 0 1 s.toNNReal) <
      ((T : ℝ) ^ (3 : ℕ)) * ‖v₀‖ ^ 2 := by
    have hcongr : (∫ s in Set.Icc (0 : ℝ) T, id (phiTilde P T xSeq 0 1 s.toNNReal)) =
        ((16 / 9 : ℝ) * ‖v₀‖ ^ 2) * ∫ s in Set.Icc (0 : ℝ) T, ((T : ℝ) - s) ^ (3 / 2 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      dsimp only [id_eq]; rw [hphi01 s hs]; ring
    have hint_sub : (∫ s in Set.Icc (0 : ℝ) T, ((T : ℝ) - s) ^ (3 / 2 : ℝ)) =
        (2 / 5 : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le NNReal.zero_le_coe,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (T : ℝ),
        sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
        Real.zero_rpow (by norm_num), sub_zero]
      ring
    have hT52 : (T : ℝ) ^ (5 / 2 : ℝ) = (1 / 128 : ℝ) ^ (5 : ℕ) := by
      rw [show (T : ℝ) = (1 / 128 : ℝ) ^ (2 : ℕ) by norm_num [T],
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hT3 : (T : ℝ) ^ (3 : ℕ) = (1 / 16384 : ℝ) ^ (3 : ℕ) := by norm_num [T]
    have hprod_lt : constC3 T α 0 * (((16 / 9 : ℝ) * ‖v₀‖ ^ 2) *
        ((2 / 5 : ℝ) * (1 / 128 : ℝ) ^ (5 : ℕ))) <
        (1 / 4096 : ℝ) * (((16 / 9 : ℝ) * ‖v₀‖ ^ 2) * ((2 / 5 : ℝ) * (1 / 128 : ℝ) ^ (5 : ℕ))) :=
      mul_lt_mul_of_pos_right constC3_T14_lt (by positivity)
    have hnum_v := mul_lt_mul_of_pos_right
      (by norm_num : (1 / 4096 : ℝ) * ((16 / 9 : ℝ) * ((2 / 5 : ℝ) * (1 / 128 : ℝ) ^ (5 : ℕ))) <
        (1 / 16384 : ℝ) ^ (3 : ℕ)) hv_sq
    rw [hcongr, hint_sub, hT52, hT3]; linarith
  have hLHS : ((T : ℝ) ^ (3 : ℕ)) * ‖v₀‖ ^ 2 < phiTilde P T xSeq 1 1 0 := by
    have hge := linear_x_det_phiTilde_ge (zero_le : (0 : ℝ≥0) ≤ T) v₀ (hae 1) (hae 2)
    have hpow : (((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 = (T : ℝ) ^ (3 : ℕ) := by
      rw [NNReal.coe_zero, sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul NNReal.zero_le_coe,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq : ((64 / 63 : ℝ) * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ) * ‖v₀‖) ^ 2 =
        (64 / 63 : ℝ) ^ 2 * (T : ℝ) ^ (3 : ℕ) * ‖v₀‖ ^ 2 := by rw [mul_pow, mul_pow, hpow]
    have hTpos : (0 : ℝ) < (T : ℝ) ^ (3 : ℕ) := by norm_num [T]
    have hgt : ((T : ℝ) ^ (3 : ℕ)) * ‖v₀‖ ^ 2 <
        (64 / 63 : ℝ) ^ 2 * (T : ℝ) ^ (3 : ℕ) * ‖v₀‖ ^ 2 := by nlinarith [mul_pos hTpos hv_sq]
    exact hgt.trans_le (hsq ▸ hge)
  exact hRHS.trans hLHS

/-- Negation of the inductive `phiTilde` comparison inequality under all standing hypotheses. -/
theorem not_lemma_3_2 :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < a → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq →
            ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → ∀ t : ℝ≥0, t ≤ T → phiTilde P T xSeq j k t ≤
              constC3 T α t *
                ∫ s in Set.Icc (t : ℝ) T, ρ (phiTilde P T xSeq (j - 1) k s.toNNReal) := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, ha, hb, hc,
    hCar, hH1, hH11, hH3, ⟨xSeq, ySeq, hPicard⟩, hbad⟩ :=
    lemma_3_2_counterexample (1 : ℝ) one_ne_zero
  let _ : MeasurableSpace Ω := mΩ
  have hle := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero T α ξ f g ρ a b c hα hT ha hb hc hCar hH1
    hH11 hH3 xSeq ySeq hPicard 1 1 le_rfl le_rfl 0 zero_le
  exact (hbad xSeq ySeq hPicard).not_ge hle

end Lemma32

/-! ### Refutation of Lemma 3.3 -/

section Lemma33

/-- Counterexample witness with `a = 0` where `constC4` vanishes identically while
`phiTilde P T xSeq 1 1 T₀ > 0` for every `T₀ < T` and every Picard sequence. -/
theorem lemma_3_3_counterexample_a_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : v₀ ≠ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ a = 0 ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      (∀ t : ℝ≥0, constC4 P (ContinuousLinearMap.id ℝ ℝ) T α f g ρ a b t = 0) ∧
      (∃ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq) ∧
      (∀ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq →
        ∀ T₀ : ℝ≥0, T₀ < T → 0 < phiTilde P T xSeq 1 1 T₀) := by
  refine with_wiener_basis fun Ω _ _ P _ ℱ β w hW ↦ ?_
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4
  obtain ⟨hCar, hH1, hH3⟩ :=
    linear_x_standing_hypotheses ℱ P (ContinuousLinearMap.id ℝ ℝ) T v₀ le_rfl
  have hpkg := detPoly_picard_package hW T (by norm_num : (0 : ℝ) < α) v₀
  refine ⟨Ω, ‹_›, ‹_›, P, ℱ, β, unitHilbertBasisReal, w, T, α, fun _ ↦ v₀,
    fun _ _ _ x _ ↦ x, fun _ _ _ _ ↦ 0, id, 0, 1, 1, hW, ⟨by norm_num, by norm_num⟩,
    by norm_num [T], rfl, zero_lt_one, zero_lt_one, hCar, hH1, assumptionH11_T8, hH3,
    fun _ ↦ by simp [constC4_def, constC1_def, l2ZeroNorm_zero], ⟨_, _, hpkg.1⟩, ?_⟩
  intro xSeq ySeq hP T₀ hT₀
  have hae := hpkg.2 xSeq ySeq hP
  have hge := linear_x_det_phiTilde_ge hT₀.le v₀ (hae 1) (hae 2)
  have hL : (0 : ℝ) < (T : ℝ) - (T₀ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hT₀)
  have hpos : 0 < ((64 / 63 : ℝ) * ((T : ℝ) - (T₀ : ℝ)) ^ (3 / 2 : ℝ) * ‖v₀‖) ^ 2 :=
    sq_pos_of_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hL _))
      (norm_pos_iff.mpr hv₀))
  exact hpos.trans_le hge

/-- Counterexample witness with `a = b = c = 1`, linear drift `f(x) = x`, `g = 0`, `ρ = id`,
`α = 3/4`, `T = 2⁻⁸`, and `ξ = 10 • v₀` (`‖v₀‖ = 1`), giving
`constC4(0) * T < 2⁻²² < (64/63)² * 100 * 2⁻²⁴ ≤ phiTilde P T xSeq 1 1 0`. -/
theorem lemma_3_3_counterexample_a_pos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : ‖v₀‖ = 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      (∃ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq) ∧
      (∀ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq →
        constC4 P (ContinuousLinearMap.id ℝ ℝ) T α f g ρ a b 0 * ((T : ℝ) - 0) <
          (2 : ℝ) ^ (-22 : ℤ) ∧
        (2 : ℝ) ^ (-22 : ℤ) < (64 / 63 : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (-24 : ℤ) ∧
        (64 / 63 : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (-24 : ℤ) ≤ phiTilde P T xSeq 1 1 0) := by
  refine with_wiener_basis fun Ω _ _ P _ ℱ β w hW ↦ ?_
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4; let ξ₀ : H := (10 : ℝ) • v₀
  let f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H := fun _ _ _ x _ ↦ x
  let g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) := fun _ _ _ _ ↦ 0
  obtain ⟨hCar, hH1, hH3⟩ :=
    linear_x_standing_hypotheses ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ₀ zero_le_one
  have hpkg := detPoly_picard_package hW T (by norm_num : (0 : ℝ) < α) ξ₀
  refine ⟨Ω, ‹_›, ‹_›, P, ℱ, β, unitHilbertBasisReal, w, T, α, fun _ ↦ ξ₀, f, g, id, 1, 1, 1,
    hW, ⟨by norm_num, by norm_num⟩, by norm_num [T], zero_lt_one, zero_lt_one, zero_lt_one, hCar,
    hH1, assumptionH11_T8, hH3, ⟨_, _, hpkg.1⟩, fun xSeq ySeq hP ↦ ?_⟩
  have hae := hpkg.2 xSeq ySeq hP
  have hC1_eq := constC1_const_f_eq (P := P) (ContinuousLinearMap.id ℝ ℝ) T α 1 (0 : H)
  have heq : constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 =
      constC1 P (ContinuousLinearMap.id ℝ ℝ) T α (fun _ _ _ _ _ ↦ (0 : H)) g 1 0 := by
    rw [constC1_def, constC1_def]
  have hC1_le : constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 ≤ 33 / 1048576 := by
    rw [heq, hC1_eq]; have hdiv := two_mul_T8_div_le; norm_num [T, α] at hdiv ⊢; nlinarith
  have hC1_nonneg : 0 ≤ constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 := by
    rw [heq, hC1_eq]; dsimp only [T, α]; positivity
  have hC4_lt : constC4 P (ContinuousLinearMap.id ℝ ℝ) T α f g id 1 1 0 * ((T : ℝ) - 0) <
      (2 : ℝ) ^ (-22 : ℤ) := by
    rw [constC4_def, id_eq, sub_zero]
    have hexp : Real.exp (constC2 T α 1 * (T : ℝ)) < 3 := by simpa [T, α] using exp_constC2_T8_lt
    have h4 : 4 * constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 *
        Real.exp (constC2 T α 1 * (T : ℝ)) < 4 * (33 / 1048576 : ℝ) * 3 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1_le (by norm_num : (0 : ℝ) ≤ 4))
        (Real.exp_pos (constC2 T α 1 * (T : ℝ))).le).trans_lt
        (mul_lt_mul_of_pos_left hexp (by norm_num : (0 : ℝ) < 4 * (33 / 1048576)))
    have hpos4 : 0 ≤ 4 * constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 *
        Real.exp (constC2 T α 1 * (T : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hC1_nonneg) (Real.exp_pos _).le
    have h34 : constC3 T α 0 * (4 * constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 *
        Real.exp (constC2 T α 1 * (T : ℝ))) < (9 / 128 : ℝ) * (4 * (33 / 1048576 : ℝ) * 3) :=
      (mul_le_mul_of_nonneg_right constC3_T8_le hpos4).trans_lt
        (mul_lt_mul_of_pos_left h4 (by norm_num : (0 : ℝ) < 9 / 128))
    have hmul : constC3 T α 0 * (4 * constC1 P (ContinuousLinearMap.id ℝ ℝ) T α f g 1 0 *
        Real.exp (constC2 T α 1 * (T : ℝ))) * (T : ℝ) <
        (9 / 128 : ℝ) * (4 * (33 / 1048576 : ℝ) * 3) * (1 / 256 : ℝ) := by
      rw [show (T : ℝ) = 1 / 256 by norm_num [T]]; exact mul_lt_mul_of_pos_right h34 (by norm_num)
    exact hmul.trans (by norm_num)
  refine ⟨hC4_lt, by norm_num, ?_⟩
  have hge := linear_x_det_phiTilde_ge (zero_le : (0 : ℝ≥0) ≤ T) ξ₀ (hae 1) (hae 2)
  have hξ_norm : ‖ξ₀‖ = 10 := by simp [ξ₀, norm_smul, hv₀]
  have hT_pow : ((T : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ (-24 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul NNReal.zero_le_coe,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [T]
  have heq_sq : ((64 / 63 : ℝ) * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ) * ‖ξ₀‖) ^ 2 =
      (64 / 63 : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (-24 : ℤ) := by
    rw [NNReal.coe_zero, sub_zero, mul_pow, mul_pow, hξ_norm, hT_pow]; ring
  exact heq_sq ▸ hge

/-- Negation of strict positivity of `constC4` under the standing hypotheses allowing `a = 0`. -/
theorem not_lemma_3_3_constC4_pos :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ t : ℝ≥0, t ≤ T → 0 < constC4 P Q_sqrt T α f g ρ a b t := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, _, hb, hc,
    hCar, hH1, hH11, hH3, hC4, _⟩ := lemma_3_3_counterexample_a_zero (1 : ℝ) one_ne_zero
  let _ : MeasurableSpace Ω := mΩ
  have hpos := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero T α ξ f g ρ a b c hα hT hb hc hCar hH1
    hH11 hH3 0 zero_le
  linarith [hC4 0]

/-- Negation of the linear `constC4 * (T - t)` bound on `phiTilde` under all standing hypotheses
including `0 < a`, `0 < b`, `0 < c`, `AssumptionH11`, `IsCaratheodoryBSVIECoeffs`, and `Q ≠ 0`. -/
theorem not_lemma_3_3 :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < a → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq →
            ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → ∀ t : ℝ≥0, t ≤ T → phiTilde P T xSeq j k t ≤
              constC4 P Q_sqrt T α f g ρ a b t * ((T : ℝ) - (t : ℝ)) := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, ha, hb, hc,
    hCar, hH1, hH11, hH3, ⟨xSeq, ySeq, hPicard⟩, hbad⟩ :=
    lemma_3_3_counterexample_a_pos (1 : ℝ) (by simp)
  let _ : MeasurableSpace Ω := mΩ
  have hle := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero T α ξ f g ρ a b c hα hT ha hb hc hCar hH1
    hH11 hH3 xSeq ySeq hPicard 1 1 le_rfl le_rfl 0 zero_le
  simp only [NNReal.coe_zero, sub_zero] at hle
  obtain ⟨h1, h2, h3⟩ := hbad xSeq ySeq hPicard
  simp only [sub_zero] at h1
  exact ((h1.trans h2).trans_le h3).not_ge hle

end Lemma33

/-! ### Literal proof and strict refutation of Lemma 3.4 -/

section Lemma34

/-- Literal comparison statement at the degenerate choice `T₀ = T`: every term in the comparison
chain vanishes identically for every Picard sequence. -/
theorem lemma_3_4_literal
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {Q_sqrt : U →L[ℝ] U} {T : ℝ≥0} {α : ℝ} {ξ : Ω → H}
    {f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H} {g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)}
    {xSeq : ℕ → ℝ≥0 → Ω → H} {ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hPicard : IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq)
    (C₃ C₄ : ℝ) (ρ : ℝ → ℝ) :
    ∃ T₀ : ℝ≥0, T₀ ≤ T ∧ ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → ∀ t ∈ Set.Icc T₀ T,
      0 ≤ phiTilde P T xSeq j k t ∧
      phiTilde P T xSeq j k t ≤ phiSeq C₃ C₄ ρ T j t ∧
      (∀ m : ℕ, 1 ≤ m → m + 1 ≤ j →
        phiSeq C₃ C₄ ρ T (m + 1) t ≤ phiSeq C₃ C₄ ρ T m t) := by
  rw [isPicardSequence_iff] at hPicard
  rcases hPicard with ⟨_, hx0, _, hstep⟩
  have hterm (n : ℕ) : xSeq n T =ᵐ[P] ξ := by
    cases n with
    | zero => exact hx0 T le_rfl
    | succ n =>
      obtain ⟨_, I, hI, hIeq⟩ := hstep (n + 1) (Nat.succ_pos n) T le_rfl
      simp only [Nat.add_sub_cancel] at hI hIeq
      have hΦ0 : (fun s ω ↦ if s ∈ Set.Ioc T T then ((s : ℝ) - (T : ℝ)) ^ (α - 1) •
          ((g T s ω (xSeq n s ω) + ySeq (n + 1) T s ω) ∘L Q_sqrt) else 0) = 0 := by
        ext s ω u; simp
      rw [hΦ0] at hI
      filter_upwards [hIeq, hI.ae_eq_zero_of_zero le_rfl] with ω hω hω0
      rw [hω, Set.Icc_self, setIntegral_measure_zero _ (measure_singleton _), add_zero, hω0,
        Pi.zero_apply, add_zero]
  refine ⟨T, le_rfl, fun j k hj _ t ht ↦ ?_⟩
  have hteq : t = T := le_antisymm ht.2 ht.1
  have hphi_zero : phiTilde P T xSeq j k T = 0 := by
    rw [phiTilde_def, xSupSqNorm_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hterm (j + k), hterm j] with ω h1 h2
    simp only [Set.Icc_self, Set.image_singleton, csSup_singleton, h1, h2, sub_self, norm_zero]
    norm_num
  rw [hteq, hphi_zero, phiSeq_terminal C₃ C₄ ρ T hj]
  refine ⟨le_rfl, le_rfl, fun m hm _ ↦ ?_⟩
  rw [phiSeq_terminal C₃ C₄ ρ T hm, phiSeq_terminal C₃ C₄ ρ T (by omega)]

/-- Counterexample witness for the strict `T₀ < T` monotone comparison inequality: with `a = 0`,
`b = c = 1`, linear drift `f(x) = x`, `g = 0`, and `ξ = v₀` (`v₀ ≠ 0`), `φ₁(t) = 0` identically
while `phiTilde P T xSeq 1 1 T₀ > 0` for every `T₀ < T`. -/
theorem lemma_3_4_strict_counterexample {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : v₀ ≠ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ a = 0 ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      (∀ C₃ : ℝ, ∀ t₀ t : ℝ≥0,
        phiSeq C₃ (constC4 P (ContinuousLinearMap.id ℝ ℝ) T α f g ρ a b t₀) ρ T 1 t = 0) ∧
      (∃ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq) ∧
      (∀ xSeq ySeq, IsPicardSequence ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g xSeq ySeq →
        ∀ T₀ : ℝ≥0, T₀ < T → 0 < phiTilde P T xSeq 1 1 T₀) := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, ha, hb, hc,
    hCar, hH1, hH11, hH3, hC4, hex, hpos⟩ := lemma_3_3_counterexample_a_zero v₀ hv₀
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, ha, hb, hc,
    hCar, hH1, hH11, hH3, fun _ t₀ _ ↦ by rw [phiSeq_one, hC4 t₀, zero_mul], hex, hpos⟩

/-- Negation of the strict (`∃ T₀ < T`) Picard comparison chain bound. -/
theorem not_lemma_3_4_strict :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq →
            ∃ T₀ : ℝ≥0, T₀ < T ∧ ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → ∀ t ∈ Set.Icc T₀ T,
              phiTilde P T xSeq j k t ≤
                phiSeq (constC3 T α 0) (constC4 P Q_sqrt T α f g ρ a b 0) ρ T j t := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, _, hb, hc,
    hCar, hH1, hH11, hH3, hphi, ⟨xSeq, ySeq, hPicard⟩, hpos⟩ :=
    lemma_3_4_strict_counterexample (1 : ℝ) one_ne_zero
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨T₀, hT₀, hbound⟩ := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1)
    (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero
    T α ξ f g ρ a b c hα hT hb hc hCar hH1 hH11 hH3 xSeq ySeq hPicard
  have hle := hbound 1 1 le_rfl le_rfl T₀ ⟨le_rfl, hT₀.le⟩
  rw [hphi (constC3 T α 0) 0 T₀] at hle
  exact (hpos xSeq ySeq hPicard T₀ hT₀).not_ge hle

end Lemma34

/-! ### Refutation of Theorem 3.1 -/

section Theorem31

/-- Counterexample witness refuting existence of a nonlinear singular BSVIE mild solution under
all standing hypotheses (`IsCaratheodoryBSVIECoeffs`, `AssumptionH1`, `AssumptionH11`,
`AssumptionH3`, `1/2 < α < 1`, `0 < T`, `a = b = c = 1`, `ρ = id`) via the piecewise-in-`t`
drift `f(t, s, ω, x, y) = if t ≤ T/2 then v₀ else 0`, `g = 0`, `ξ = 0`. -/
theorem theorem_3_1_counterexample {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v₀ : H) (hv₀ : v₀ ≠ 0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : Unit → ℝ≥0 → Ω → ℝ) (e : HilbertBasis Unit ℝ ℝ)
      (w : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
      (f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H) (g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H))
      (ρ : ℝ → ℝ) (a b c : ℝ), IsTraceClassWienerBasis ℱ P β e (fun _ ↦ 1)
        (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) w ∧
      (1 / 2 < α ∧ α < 1) ∧ 0 < T ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      IsCaratheodoryBSVIECoeffs ℱ P (ContinuousLinearMap.id ℝ ℝ) T ξ f g ∧
      AssumptionH1 ℱ P (ContinuousLinearMap.id ℝ ℝ) T f g ∧ AssumptionH11 T α c ∧
      AssumptionH3 P (ContinuousLinearMap.id ℝ ℝ) T f g ρ a b c ∧
      ∀ (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (ℝ →L[ℝ] H)),
        ¬ IsNonlinearBSVIEMildSolution ℱ P β e (ContinuousLinearMap.id ℝ ℝ) T α ξ f g x y := by
  refine with_wiener_basis fun Ω _ _ P _ ℱ β w hW ↦ ?_
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4; let ξ : Ω → H := 0
  let f₀ : ℝ≥0 → H := fun t ↦ if (t : ℝ) ≤ (T : ℝ) / 2 then v₀ else 0
  let f : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) → H := fun t _ _ _ _ ↦ f₀ t
  let g : ℝ≥0 → ℝ≥0 → Ω → H → (ℝ →L[ℝ] H) := fun _ _ _ _ ↦ 0
  have hf₀_sm : StronglyMeasurable (fun r : ℝ ↦ f₀ r.toNNReal) :=
    StronglyMeasurable.ite (measurableSet_Iic.preimage
      (NNReal.continuous_coe.comp continuous_real_toNNReal).measurable)
      stronglyMeasurable_const stronglyMeasurable_const
  refine ⟨Ω, ‹_›, ‹_›, P, ℱ, β, unitHilbertBasisReal, w, T, α, ξ, f, g, id, 1, 1, 1, hW,
    ⟨by norm_num, by norm_num⟩, by norm_num [T], zero_lt_one, zero_lt_one, zero_lt_one,
    isCaratheodory_const_t ℱ P _ T ξ stronglyMeasurable_zero MemLp.zero f₀ hf₀_sm,
    assumptionH1_const_t ℱ P _ T f₀, assumptionH11_T8,
    assumptionH3_id P _ T f zero_le_one (fun _ _ _ _ _ _ _ _ _ _ ↦ by
      simp only [f, sub_self, norm_zero, zero_pow two_ne_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)),
    fun x y hsol ↦ ?_⟩
  rw [isNonlinearBSVIEMildSolution_iff] at hsol; rcases hsol with ⟨hM, hEq⟩
  rw [isInSpaceM_iff] at hM; rcases hM with ⟨hx_meas, hx_cont, hx_lp, _, _, _⟩
  let bound : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T)
  have hcont_mean : ContinuousOn (fun t : ℝ ↦ ∫ ω, x t.toNNReal ω ∂P) (Set.Icc (0 : ℝ) T) :=
    MeasureTheory.continuousOn_of_dominated (bound := bound)
      (fun t ht ↦ ((hx_meas t.toNNReal zero_le (Real.toNNReal_le_iff_le_coe.mpr ht.2)).mono
        (ℱ.le _)).aestronglyMeasurable)
      (fun t ht ↦ Filter.Eventually.of_forall fun ω ↦ le_csSup
        ((isCompact_Icc.image_of_continuousOn
          (continuous_norm.comp_continuousOn (hx_cont ω))).bddAbove)
        ⟨t.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩, rfl⟩)
      (hx_lp.integrable one_le_two)
      (Filter.Eventually.of_forall fun ω ↦ (hx_cont ω).comp continuous_real_toNNReal.continuousOn
        fun t ht ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩)
  let G : ℝ → H := fun t ↦ if t ≤ (T : ℝ) / 2 then (((T : ℝ) - t) ^ α / α) • v₀ else 0
  have hmean_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ ω, x t.toNNReal ω ∂P) = G t := by
    intro t ht
    have ht_le : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    obtain ⟨_, I, hI, hIeq⟩ := hEq t.toNNReal ht_le
    have hdet_eq : (∫ s in Set.Icc (t.toNNReal : ℝ) T,
          (s - (t.toNNReal : ℝ)) ^ (α - 1) • f₀ t.toNNReal) = G t := by
      rw [integral_smul_const, integral_sub_rpow_Icc (by norm_num [α]) ht_le, ht_coe]
      dsimp only [f₀, G]; rw [ht_coe]; split_ifs <;> simp
    have hcongr : (fun ω : Ω ↦ x t.toNNReal ω) =ᵐ[P] fun ω ↦ G t + I T ω := by
      filter_upwards [hIeq] with ω hω
      simpa only [ξ, Pi.zero_apply, zero_add, f, hdet_eq] using hω
    have hI_int : Integrable (I T) P :=
      (hI.hasContinuousSupMoment.memLp_eval le_rfl).integrable one_le_two
    rw [integral_congr_ae hcongr, integral_add (integrable_const (G t)) hI_int,
      integral_const, probReal_univ, one_smul, hI.integral_eq_zero le_rfl, add_zero]
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) T) :=
    hcont_mean.congr fun t ht ↦ (hmean_eq t ht).symm
  have ht0_mem : (T : ℝ) / 2 ∈ Set.Icc (0 : ℝ) T :=
    ⟨by positivity, by linarith [(NNReal.zero_le_coe : (0 : ℝ) ≤ T)]⟩
  let seq : ℕ → ℝ := fun n ↦ (T : ℝ) / 2 + ((T : ℝ) / 2) / ((n : ℝ) + 2)
  have hT_pos : (0 : ℝ) < T := by norm_num [T]
  have hseq_mem (n : ℕ) : seq n ∈ Set.Icc (0 : ℝ) T := by
    have hdiv_le : ((T : ℝ) / 2) / ((n : ℝ) + 2) ≤ (T : ℝ) / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by positivity, by dsimp [seq]; linarith⟩
  have hseq_gt (n : ℕ) : (T : ℝ) / 2 < seq n := by
    have : 0 < ((T : ℝ) / 2) / ((n : ℝ) + 2) := by positivity
    dsimp [seq]; linarith
  have hseq_tend : Tendsto seq atTop (𝓝 ((T : ℝ) / 2)) := by
    simpa [seq] using tendsto_const_nhds.add ((tendsto_const_nhds (x := (T : ℝ) / 2)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim_G : Tendsto (G ∘ seq) atTop (𝓝 (G ((T : ℝ) / 2))) :=
    (hG_cont.continuousWithinAt ht0_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Filter.Eventually.of_forall hseq_mem))
  have hG_seq : (G ∘ seq) = fun _ ↦ 0 := by
    ext n; dsimp [G]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hseq_gt n))
  have hG0 : G ((T : ℝ) / 2) = 0 := tendsto_nhds_unique (hG_seq ▸ hlim_G) tendsto_const_nhds
  have hG_ne : G ((T : ℝ) / 2) ≠ 0 := by
    dsimp [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact smul_ne_zero (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num [α])).ne' hv₀
  exact hG_ne hG0

/-- Negation of mild-solution existence for nonlinear singular BSVIEs under all standing
hypotheses (`IsCaratheodoryBSVIECoeffs`, `AssumptionH1`, `AssumptionH11`, `AssumptionH3`,
`1/2 < α < 1`, `0 < T`, `0 < a, 0 < b, 0 < c`, `IsTraceClassWienerBasis`, `Q ≠ 0`). -/
theorem not_theorem_3_1 :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω]
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        [TopologicalSpace.SeparableSpace U] [MeasurableSpace U] [Nontrivial U]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] [Nontrivial H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (eig : κ → ℝ)
        (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < a → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∃ (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y := by
  intro hall
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, e, w, T, α, ξ, f, g, ρ, a, b, c, hW, hα, hT, ha, hb, hc,
    hCar, hH1, hH11, hH3, hnosol⟩ := theorem_3_1_counterexample (1 : ℝ) one_ne_zero
  let _ : MeasurableSpace Ω := mΩ
  obtain ⟨x, y, hsol⟩ := hall Ω Unit ℝ ℝ mΩ P ℱ β e (fun _ ↦ 1) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) w hW id_real_ne_zero T α ξ f g ρ a b c hα hT ha hb hc hCar hH1
    hH11 hH3
  exact hnosol x y hsol

end Theorem31

end Papers.arxiv_2109_08950

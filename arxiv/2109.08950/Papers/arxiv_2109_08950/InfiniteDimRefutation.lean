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
public import Papers.arxiv_2109_08950.NonVacuity
public import Papers.arxiv_2109_08950.LinearRefutation

import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Infinite-Dimensional Refutations of Singular BSVIE Claims (`arXiv:2109.08950`)

Refutes Lemma 2.1, Lemma 3.1 (`\eqref{12}` `y`-bound and `\eqref{11}` `x`-bound), Lemmas 3.2–3.4,
and Theorem 3.1 on `lp (fun _ : ℕ ↦ ℝ) 2`, strictly under standard Lean axioms.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2109_08950

private abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

section Helpers

private lemma with_ell2_wiener_basis {G : Prop}
    (h : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [Nonempty Ω] (P : @Measure Ω mΩ)
      [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (mU : MeasurableSpace L2)
      [BorelSpace L2] [Nontrivial L2] (β : ℕ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis ℕ ℝ L2)
      (eig : ℕ → ℝ) (Q Q_sqrt : L2 →L[ℝ] L2) (w : ℝ≥0 → Ω → L2),
      @IsTraceClassWienerBasis Ω L2 ℕ mΩ _ _ mU ℱ P β e eig Q Q_sqrt w →
      Q ≠ 0 → 0 < eig 0 → G) : G := by
  obtain ⟨Ω, mΩ, _, P, ℱ, mU, hB, β, e, eig, Q, Q_sqrt, w, hW, hQ, heig, -, -⟩ :=
    exists_traceClassWienerBasis_ell2
  let _ : MeasurableSpace Ω := mΩ; let _ : MeasurableSpace L2 := mU
  let _ : BorelSpace L2 := hB; let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  have _ : Nontrivial L2 := ⟨⟨e 0, 0, fun h0 ↦ by simpa [h0] using e.orthonormal.1 0⟩⟩
  exact h Ω mΩ P ℱ mU β e eig Q Q_sqrt w hW hQ heig

private lemma isProg_ite_le {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    (ℱ : Filtration ℝ≥0 mΩ) (T t : ℝ≥0) (c : H) :
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s (_ : Ω) ↦ if t ≤ s then c else 0) := by
  rw [ProbabilityTheory.isStronglyProgressiveOn_iff]; intro u _; let _ : MeasurableSpace Ω := ℱ u
  exact StronglyMeasurable.ite ((measurableSet_Ici (a := t)).preimage
    (measurable_subtype_coe.comp measurable_fst)) stronglyMeasurable_const stronglyMeasurable_const

private lemma integral_sub_rpow_Icc {α : ℝ} (hα : 0 < α) {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) = ((T : ℝ) - (t : ℝ)) ^ α / α := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (α - 1)) (t : ℝ), sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma double_setIntegral_const_Icc {t T : ℝ≥0} (ht : t ≤ T) (c : ℝ) :
    (∫ s in Set.Icc (t : ℝ) T, ∫ _ in Set.Icc s T, c) =
      c * (((T : ℝ) - (t : ℝ)) ^ 2 / 2) := by
  have h1 (s : ℝ) (hs : s ∈ Set.Icc (t : ℝ) T) :
      (∫ _ in Set.Icc s T, c) = c * ((T : ℝ) - s) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs.2, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Icc h1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht),
      intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) (T : ℝ), sub_self,
    show (fun x : ℝ ↦ x) = (fun x : ℝ ↦ x ^ (1 : ℝ)) from funext fun x ↦ (Real.rpow_one x).symm,
    integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma constC1_const_f_eq {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α a : ℝ) (c₀ : H) :
    constC1 P Q_sqrt T α (fun _ _ _ _ _ ↦ c₀) 0 a 0 =
      16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) *
          ((2 * ‖c₀‖ ^ 2 + 2 * a) * ((T : ℝ) ^ 2 / 2)) + 2 * (2 * a * ((T : ℝ) ^ 2 / 2)) := by
  rw [constC1_def]
  have hd1 := double_setIntegral_const_Icc (zero_le : (0 : ℝ≥0) ≤ T) (2 * ‖c₀‖ ^ 2 + 2 * a)
  have hd2 := double_setIntegral_const_Icc (zero_le : (0 : ℝ≥0) ≤ T) (2 * a + 2 * (0 : ℝ) ^ 2)
  simp only [Pi.zero_apply, l2ZeroNorm_zero, NNReal.coe_zero, sub_zero] at *
  rw [hd1, hd2, integral_const, integral_const, probReal_univ, one_smul, one_smul]; ring

private lemma two_mul_T8_div_le :
    (2 * ((1 / 256 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1) ≤ 1 / 256 := by
  have h1 : 2 * ((1 / 256 : ℝ≥0) : ℝ) ≤ (1 / 8 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2 := (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num :
      ((1 / 8 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = 1 / 512)
  rw [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, div_le_iff₀ (by norm_num)]; linarith

private lemma two_mul_T14_div_le :
    (2 * ((1 / 16384 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1) ≤ 1 / 256000 := by
  have h1 : 2 * ((1 / 16384 : ℝ≥0) : ℝ) ≤ (1 / 80 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2 := (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num :
      ((1 / 80 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = 1 / 512000)
  rw [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, div_le_iff₀ (by norm_num)]; linarith

private lemma exp_constC2_T8_lt :
    Real.exp (constC2 (1 / 256 : ℝ≥0) (3 / 4) 1 * ((1 / 256 : ℝ≥0) : ℝ)) < 3 := by
  have hpow : (((1 / 256 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) = 1 / 4096 := by
    rw [show ((1 / 256 : ℝ≥0) : ℝ) = (1 / 16 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlt : constC2 (1 / 256 : ℝ≥0) (3 / 4) 1 * ((1 / 256 : ℝ≥0) : ℝ) < 1 := by
    rw [constC2_def, hpow]; norm_num
  exact (Real.exp_le_exp_of_le hlt.le).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

private lemma assumptionH3_id {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : Measure Ω) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) {a : ℝ} (ha : 0 ≤ a)
    (hf_lip : ∀ t ≤ T, ∀ s, t ≤ s → s ≤ T → ∀ ω : Ω, ∀ x x' : H, ∀ y y' : U →L[ℝ] H,
      ‖f t s ω x y - f t s ω x' y'‖ ^ 2 ≤ ‖x - x'‖ ^ 2 + l2ZeroNorm Q_sqrt (y - y') ^ 2)
    (hg_lip : ∀ t ≤ T, ∀ s, t ≤ s → s ≤ T → ∀ ω : Ω, ∀ x x' : H,
      l2ZeroNorm Q_sqrt (g t s ω x - g t s ω x') ^ 2 ≤ ‖x - x'‖ ^ 2) :
    AssumptionH3 P Q_sqrt T f g id a 1 1 where
  c_nonneg := zero_le_one; a_nonneg := ha; b_nonneg := zero_le_one
  rho_concave := concaveOn_id (convex_Ici 0); rho_monotone := monotone_id.monotoneOn _
  rho_nonneg _ hu := hu; rho_zero := rfl; rho_pos _ hu := hu
  rho_osgood δ hδ := by
    have heq : (fun ε : ℝ ↦ Real.log δ - Real.log ε) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ u in ε..δ, (id u)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [show (fun u : ℝ ↦ (id u)⁻¹) = fun u : ℝ ↦ u⁻¹ from rfl, integral_inv_of_pos hε hδ,
        Real.log_div hδ.ne' (Set.mem_Ioi.mp hε).ne']
    exact Tendsto.congr' heq (by simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  rho_linear_growth u _ := by simp [ha]
  f_lip t ht s hts hsT x x' y y' := Eventually.of_forall fun ω ↦ by
    simpa only [id_eq, one_mul] using hf_lip t ht s hts hsT ω x x' y y'
  g_lip t ht s hts hsT x x' := Eventually.of_forall fun ω ↦ by
    simpa only [id_eq] using hg_lip t ht s hts hsT ω x x'

private lemma const_t_standing_hyps {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (f₀ : ℝ≥0 → H)
    (hf₀_sm : StronglyMeasurable (fun r : ℝ ↦ f₀ r.toNNReal)) :
    let f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H := fun t _ _ _ _ ↦ f₀ t
    IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T 0 f 0 ∧ AssumptionH1 ℱ P Q_sqrt T f 0 ∧
      AssumptionH3 P Q_sqrt T f 0 id 1 1 1 := by
  intro f
  have hgp : ∀ t : ℝ≥0, ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s (_ : Ω) ↦ if t ≤ s then (0 : U →L[ℝ] H) ∘L Q_sqrt else 0) := fun _ ↦ by
    simpa only [ContinuousLinearMap.zero_comp, ite_self] using
      ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
  refine ⟨⟨stronglyMeasurable_zero, MemLp.zero, fun t _ _ _ ↦ isProg_ite_le ℱ T t (f₀ t),
      fun _ _ _ ↦ hf₀_sm.comp_measurable measurable_fst, fun _ _ _ _ _ _ ↦ continuous_const,
      fun t _ _ ↦ hgp t, fun _ _ _ _ _ _ _ ↦ by
        simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
        exact ContinuousLinearMap.isHilbertSchmidt_zero,
      fun _ _ _ _ _ _ ↦ continuous_const⟩,
    ⟨fun s _ ↦ isProg_ite_le ℱ T s (f₀ s),
      Eventually.of_forall fun _ _ _ ↦ by
        dsimp only [f]; exact integrableOn_const (hs := measure_Icc_lt_top.ne),
      by dsimp only [f]; exact integrable_const _, fun s _ ↦ hgp s, fun _ _ _ _ _ _ ↦ by
        simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
        exact ContinuousLinearMap.isHilbertSchmidt_zero,
      Eventually.of_forall fun _ _ _ ↦ by simp [l2ZeroNorm_zero], by simp [l2ZeroNorm_zero]⟩,
    assumptionH3_id P Q_sqrt T f 0 zero_le_one
      (fun _ _ _ _ _ _ _ _ _ _ ↦ by
        simp only [f, sub_self, norm_zero, zero_pow two_ne_zero]; positivity)
      (fun _ _ _ _ _ _ _ _ ↦ by simp [l2ZeroNorm_zero])⟩

end Helpers

section Lemma21InfiniteDim

/-- Universal refutation of Lemma 2.1 (`\label{lem1}`, `\eqref{ineq1}`) restricted to
infinite-dimensional separable Hilbert spaces `U` and `H`. -/
theorem not_lemma_2_1_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) (t : ℝ≥0), 0 < T → 1 / 2 < α → α < 1 →
          IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ f g → t ≤ T →
          ∀ (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y →
            spaceMSqNorm P Q_sqrt t T x y ≤ linearBSVIERHS P Q_sqrt T α ξ f g t := by
  intro hall
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  obtain ⟨T, α, ξ, f, g, t, hT, hα1, hα2, htT, hadm, ⟨x, y, hsol⟩, hgt⟩ :=
    not_lemma_2_1_of_basis (H := L2) hW
  exact (hgt x y hsol).not_ge (hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α ξ f g t hT hα1 hα2 hadm htT x y hsol)

/-- Universal refutation of Lemma 2.1 (`\label{lem1}`, `\eqref{ineq1}`) restricted to
infinite-dimensional separable Hilbert spaces even in the homogeneous case `f = 0, g = 0`. -/
theorem not_lemma_2_1_zero_f_g_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (t : ℝ≥0), 0 < T → 1 / 2 < α → α < 1 →
          IsLinearBSVIEAdmissible ℱ P Q_sqrt T ξ 0 0 → t ≤ T →
          ∀ (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ 0 0 x y →
            spaceMSqNorm P Q_sqrt t T x y ≤ linearBSVIERHS P Q_sqrt T α ξ 0 0 t := by
  intro hall
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  obtain ⟨T, α, ξ, hT, hα1, hα2, hadm, ⟨x, y, hsol⟩, hgt⟩ :=
    not_lemma_2_1_zero_f_g (H := L2) hW heig
  exact (hgt x y hsol).not_ge (hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α ξ 0 hT hα1 hα2 hadm zero_le x y hsol)

end Lemma21InfiniteDim

section Lemma31InfiniteDim

private lemma smulRight_e_hs_sq {U H κ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis κ ℝ U) (k₀ : κ) (v₀ : H) :
    ((innerSL ℝ (e k₀)).smulRight v₀).hilbertSchmidtNorm ^ 2 = ‖v₀‖ ^ 2 := by
  classical
  have hhs : ((innerSL ℝ (e k₀)).smulRight v₀).IsHilbertSchmidt := by
    rw [show (innerSL ℝ (e k₀)).smulRight v₀ =
        ∑ k ∈ ({k₀} : Finset κ), (innerSL ℝ (e k)).smulRight v₀ by simp]
    exact ProbabilityTheory.finiteRank_isHilbertSchmidt e {k₀} fun _ ↦ v₀
  rw [← hhs.tsum_norm_sq_apply e, tsum_eq_single k₀]
  · rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      e.orthonormal.1 k₀, one_pow, one_smul]
  · intro k hk
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, e.orthonormal.2 hk.symm,
      zero_smul, norm_zero, zero_pow two_ne_zero]

/-- Independent refutation of the second inequality `\eqref{12}` of Lemma 3.1 (`main.tex:425-427`)
under ALL standing hypotheses including infinite-dimensional `U, H`, `0 < a, b, c`, `Q ≠ 0`,
`AssumptionH1`, `AssumptionH11`, `AssumptionH3`, and `IsCaratheodoryBSVIECoeffs`. -/
theorem not_lemma_3_1_y_bound :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < a → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∀ (xSeq : ℕ → ℝ≥0 → Ω → H) (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq → ∀ j : ℕ, 1 ≤ j →
            ∀ t : ℝ≥0, t ≤ T → yEnergyNormSq P Q_sqrt t T (ySeq j) ≤
              (varpi T α c)⁻¹ * constC1 P Q_sqrt T α f g a t *
                (1 + constC2 T α b * ((T : ℝ) - (t : ℝ)) *
                  Real.exp (constC2 T α b * ((T : ℝ) - (t : ℝ)))) := by
  intro hall
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4; let v₀ : L2 := (10 : ℝ) • e 0
  let ξ : Ω → L2 := fun _ ↦ v₀; let f : ℝ≥0 → ℝ≥0 → Ω → L2 → (L2 →L[ℝ] L2) → L2 := 0
  let g : ℝ≥0 → ℝ≥0 → Ω → L2 → (L2 →L[ℝ] L2) := fun _ _ _ x ↦
    (Real.sqrt (eig 0))⁻¹ • ((innerSL ℝ (e 0)).smulRight x)
  let g₀ : L2 →L[ℝ] L2 := g 0 0 (Classical.arbitrary Ω) v₀
  have hl2_g (x : L2) : l2ZeroNorm Q_sqrt (g 0 0 (Classical.arbitrary Ω) x) ^ 2 = ‖x‖ ^ 2 := by
    have hq : ((innerSL ℝ (e 0)).smulRight x) ∘L Q_sqrt =
        Real.sqrt (eig 0) • ((innerSL ℝ (e 0)).smulRight x) := by
      ext u; simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      have hsym : ⟪e 0, Q_sqrt u⟫_ℝ = ⟪Q_sqrt (e 0), u⟫_ℝ := (hW.Q_sqrt_symmetric (e 0) u).symm
      rw [hsym, hW.Q_sqrt_apply_basis, real_inner_smul_left, smul_smul]
    have hcomp : g 0 0 (Classical.arbitrary Ω) x ∘L Q_sqrt = (innerSL ℝ (e 0)).smulRight x := by
      rw [ContinuousLinearMap.smul_comp, hq, smul_smul,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr heig).ne', one_smul]
    rw [l2ZeroNorm_def, hcomp, smulRight_e_hs_sq]
  have hCar : IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g :=
    ⟨stronglyMeasurable_const, memLp_const v₀,
      fun _ _ _ _ ↦ by simpa only [f, Pi.zero_apply, ite_self] using
        ProbabilityTheory.isStronglyProgressiveOn_const ℱ T (0 : L2),
      fun _ _ _ ↦ stronglyMeasurable_zero, fun _ _ _ _ _ _ ↦ continuous_const,
      fun t _ x₀ ↦ isProg_ite_le ℱ T t ((g 0 0 (Classical.arbitrary Ω) x₀) ∘L Q_sqrt),
      fun _ _ _ _ _ _ _ ↦ hW.isHilbertSchmidt_comp_Q_sqrt _,
      fun _ _ _ _ _ _ ↦ ((Real.sqrt (eig 0))⁻¹ •
        ContinuousLinearMap.smulRightL ℝ L2 L2 (innerSL ℝ (e 0))).continuous⟩
  have hH1 : AssumptionH1 ℱ P Q_sqrt T f g := by
    have hg0 : ∀ s u ω, g s u ω 0 = 0 := fun _ _ _ ↦ by simp [g]
    refine ⟨fun _ _ ↦ by simpa only [f, Pi.zero_apply, ite_self] using
        ProbabilityTheory.isStronglyProgressiveOn_const ℱ T (0 : L2),
      Eventually.of_forall fun _ _ _ ↦ by simp [f], by simp [f],
      fun _ _ ↦ by simpa only [hg0, ContinuousLinearMap.zero_comp, ite_self] using
        ProbabilityTheory.isStronglyProgressiveOn_const ℱ T (0 : L2 →L[ℝ] L2),
      fun _ _ _ _ _ _ ↦ by simp [hg0, ContinuousLinearMap.isHilbertSchmidt_zero],
      Eventually.of_forall fun _ _ _ ↦ by simp [hg0, l2ZeroNorm_zero], by simp [hg0,
        l2ZeroNorm_zero]⟩
  have hH11 : AssumptionH11 T α 1 := by
    rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T8_div_le]
  have hH3 : AssumptionH3 P Q_sqrt T f g id 1 1 1 :=
    assumptionH3_id P Q_sqrt T f g zero_le_one
      (fun _ _ _ _ _ _ _ _ _ _ ↦ by
        simp only [f, Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero]; positivity)
      (fun _ _ _ _ _ _ x x' ↦ by
        have hsub : g 0 0 (Classical.arbitrary Ω) x - g 0 0 (Classical.arbitrary Ω) x' =
            g 0 0 (Classical.arbitrary Ω) (x - x') := by ext u; simp [g, ← smul_sub]
        dsimp only [g] at hsub ⊢; rw [hsub, hl2_g (x - x')])
  let xSeq : ℕ → ℝ≥0 → Ω → L2 := fun _ _ _ ↦ v₀
  let ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (L2 →L[ℝ] L2) := fun j _ _ _ ↦ if j = 0 then 0 else -g₀
  have hPicard : IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq := by
    rw [isPicardSequence_iff]
    refine ⟨fun j ↦ ?_, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
      fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl, fun j hj t _ ↦ ?_⟩
    · rw [isInSpaceM_iff]
      refine ⟨fun _ _ _ ↦ stronglyMeasurable_const, fun _ ↦ continuousOn_const, ?_,
        fun s _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ hW.isHilbertSchmidt_comp_Q_sqrt _, ?_⟩
      · change MemLp (fun _ : Ω ↦ sSup ((fun _ ↦ ‖v₀‖) '' Set.Icc 0 T)) 2 P; exact memLp_const _
      · by_cases hj0 : j = 0
        · simp only [ySeq, hj0, ↓reduceIte, ContinuousLinearMap.zero_comp, ite_self]
          exact ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
        · simpa [ySeq, hj0] using isProg_ite_le ℱ T s ((-g₀) ∘L Q_sqrt)
      · by_cases hj0 : j = 0
        · exact (integrable_zero _ _ _).congr (Eventually.of_forall fun p ↦ by
            simp [ySeq, hj0, l2ZeroNorm_zero])
        · have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ≤ p.1.2} :=
            measurableSet_le (measurable_fst.comp measurable_fst)
              (measurable_snd.comp measurable_fst)
          exact ((integrable_const (l2ZeroNorm Q_sqrt (-g₀) ^ 2)).indicator hset).congr
            (Eventually.of_forall fun p ↦ by
              by_cases hp : p.1.1 ≤ p.1.2 <;> simp [ySeq, hj0, hp])
    · refine ⟨Eventually.of_forall fun _ ↦ by simp [f], 0, ?_, Eventually.of_forall fun _ ↦ ?_⟩
      · have hj0 : j ≠ 0 := by omega
        have h0 : (fun s ω ↦ if s ∈ Set.Ioc t T then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
            ((g t s ω (xSeq (j - 1) s ω) + ySeq j t s ω) ∘L Q_sqrt) else 0) = 0 := by
          ext s ω u; by_cases hs : s ∈ Set.Ioc t T
          · simp [ySeq, hj0, g, g₀, xSeq, hs]
          · simp [hs]
        rw [h0]
        exact ProbabilityTheory.isCylindricalHSWienerIntegral_zero
          hW.normal_cyl.isCylindricalPreBrownian e T
      · simp [f, ξ, xSeq]
  have hle := hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α ξ f g id 1 1 1 ⟨by norm_num, by norm_num⟩ (by norm_num [T])
    zero_lt_one zero_lt_one zero_lt_one hCar hH1 hH11 hH3 xSeq ySeq hPicard 1 le_rfl 0 zero_le
  have hy_eq : yEnergyNormSq P Q_sqrt 0 T (ySeq 1) = 100 * ((T : ℝ) ^ 2 / 2) := by
    have hv : ‖v₀‖ = 10 := by simp [v₀, norm_smul, e.orthonormal.1 0]
    have hg₀ : l2ZeroNorm Q_sqrt (-g₀) ^ 2 = 100 := by
      rw [← neg_one_smul ℝ g₀, l2ZeroNorm_smul, abs_neg, abs_one, one_mul]
      change l2ZeroNorm Q_sqrt (g 0 0 (Classical.arbitrary Ω) v₀) ^ 2 = 100
      rw [hl2_g v₀, hv]; norm_num
    rw [yEnergyNormSq_def]
    simp only [ySeq, one_ne_zero, ↓reduceIte, hg₀]
    rw [double_setIntegral_const_Icc (zero_le : (0 : ℝ≥0) ≤ T), NNReal.coe_zero, sub_zero,
      integral_const, probReal_univ, one_smul]
  have heq_C1 : constC1 P Q_sqrt T α f g 1 0 =
      constC1 P Q_sqrt T α (fun _ _ _ _ _ ↦ (0 : L2)) 0 1 0 := by
    rw [constC1_def, constC1_def]; simp [f, g, l2ZeroNorm_zero]
  have hC1_le : constC1 P Q_sqrt T α f g 1 0 ≤ (33 / 8 : ℝ) * ((T : ℝ) ^ 2 / 2) := by
    rw [heq_C1, constC1_const_f_eq]; have hdiv :=
      two_mul_T8_div_le; norm_num [T, α] at hdiv ⊢; nlinarith
  have hC1_nn : 0 ≤ constC1 P Q_sqrt T α f g 1 0 := by
    rw [heq_C1, constC1_const_f_eq]; dsimp only [T, α]; positivity
  have hvarpi : (1 / 2 : ℝ) < varpi T α 1 := by rw [varpi_def]; linarith [two_mul_T8_div_le]
  have hinv_lt : (varpi T α 1)⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
  have hexp_lt : Real.exp (constC2 T α 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ))) < 3 := by
    simpa [NNReal.coe_zero, sub_zero, T, α] using exp_constC2_T8_lt
  have hC2T : constC2 T α 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) < 1 := by
    have hpow : (((1 / 256 : ℝ≥0) : ℝ)) ^ (2 * (3 / 4 : ℝ)) = 1 / 4096 := by
      rw [show ((1 / 256 : ℝ≥0) : ℝ) = (1 / 16 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [NNReal.coe_zero, sub_zero, constC2_def]; dsimp only [T, α]; rw [hpow]; norm_num
  have hC2T_nn : 0 ≤ constC2 T α 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) := by
    rw [NNReal.coe_zero, sub_zero, constC2_def]; dsimp only [T, α]; positivity
  have hexp_prod : 1 + constC2 T α 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) *
      Real.exp (constC2 T α 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ))) < 4 := by
    have hlt3 := mul_le_mul_of_nonneg_right hC2T.le
      (Real.exp_pos (constC2 T α 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)))).le
    rw [one_mul] at hlt3; linarith
  have h1 := mul_le_mul hinv_lt.le hC1_le hC1_nn (by norm_num)
  have h2 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 hexp_prod (by positivity) (by positivity)
  have hTpos : (0 : ℝ) < (T : ℝ) ^ 2 / 2 := by norm_num [T]
  nlinarith

/-- Universal refutation of `\eqref{11}` in Lemma 3.1 restricted to infinite-dimensional
separable Hilbert spaces `U` and `H` under `0 < a, 0 < b, 0 < c`. -/
theorem not_lemma_3_1_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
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
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4
  obtain ⟨hCar, hH1, hH3⟩ :=
    const_t_standing_hyps ℱ P Q_sqrt T (fun _ ↦ e 0) stronglyMeasurable_const
  have hH11 : AssumptionH11 T α 1 := by
    rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T8_div_le]
  let x1 : ℝ≥0 → Ω → L2 := fun t _ ↦ ((max ((T : ℝ) - (t : ℝ)) 0) ^ α / α) • e 0
  let xSeq : ℕ → ℝ≥0 → Ω → L2 := fun j ↦ if j = 0 then 0 else x1
  let ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (L2 →L[ℝ] L2) := 0
  have hmild := deterministicTScaling_mildSolution hW T (by norm_num : 1 / 2 < α) (e 0)
  have hPicard : IsPicardSequence ℱ P β e Q_sqrt T α 0 (fun _ _ _ _ _ ↦ e 0) 0 xSeq ySeq := by
    rw [isPicardSequence_iff]
    refine ⟨fun j ↦ ?_, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
      fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl, fun j hj t ht ↦ ?_⟩
    · by_cases hj0 : j = 0
      · have hne : (Set.Icc (0 : ℝ≥0) T).Nonempty := ⟨0, le_rfl, zero_le⟩
        rw [isInSpaceM_iff]; simp only [xSeq, hj0, ↓reduceIte, ySeq, Pi.zero_apply]
        exact ⟨fun _ _ _ ↦ stronglyMeasurable_zero, fun _ ↦ continuousOn_const,
          by simp [hne.image_const],
          fun _ _ _ ↦ by simpa only [ContinuousLinearMap.zero_comp, ite_self] using
            ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0,
          fun _ _ _ _ _ _ _ ↦ by
            rw [ContinuousLinearMap.zero_comp]; exact ContinuousLinearMap.isHilbertSchmidt_zero,
          by simp [l2ZeroNorm_zero]⟩
      · simpa only [xSeq, hj0, ↓reduceIte, ySeq, Pi.zero_apply] using
          (isLinearBSVIEMildSolution_iff.mp hmild).1
    · obtain ⟨h1, I, hI, h2⟩ := (isLinearBSVIEMildSolution_iff.mp hmild).2 t ht
      have hj0 : j ≠ 0 := by omega
      refine ⟨h1, I, by simpa [ySeq] using hI, ?_⟩
      filter_upwards [h2] with ω hω; simpa [xSeq, hj0] using hω
  have hle := hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α 0 (fun _ _ _ _ _ ↦ e 0) 0 id 1 1 1 ⟨by norm_num, by norm_num⟩
    (by norm_num [T]) zero_lt_one zero_lt_one zero_lt_one hCar hH1 hH11 hH3 xSeq ySeq hPicard
    1 le_rfl 0 zero_le
  have hC1_le : constC1 P Q_sqrt T α (fun _ _ _ _ _ ↦ e 0) 0 1 0 < 1 / 16384 := by
    rw [constC1_const_f_eq, e.orthonormal.1 0, one_pow]
    have hdiv := two_mul_T8_div_le; norm_num [T, α] at hdiv ⊢; nlinarith
  have hexp : Real.exp (constC2 T α 1 * ((T : ℝ) - 0)) < 3 := by
    simpa [sub_zero, T, α] using exp_constC2_T8_lt
  have hRHS := (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hC1_le.le hexp (by positivity)
    (by norm_num)).trans (by norm_num : (1 / 16384 : ℝ) * 3 < 1 / 2304)
  have hLHS : (1 / 2304 : ℝ) ≤ xSupSqNorm P 0 T (xSeq 1) := by
    have hcont : ContinuousOn (fun s : ℝ≥0 ↦ ‖x1 s (Classical.arbitrary Ω)‖) (Set.Icc 0 T) :=
      continuous_norm.comp_continuousOn
        ((isInSpaceM_iff.mp ((isPicardSequence_iff.mp hPicard).1 1)).2.1 (Classical.arbitrary Ω))
    have h0_val : ‖x1 0 (Classical.arbitrary Ω)‖ = 1 / 48 := by
      have hpow : (T : ℝ) ^ (3 / 4 : ℝ) = 1 / 64 := by
        rw [show (T : ℝ) = (1 / 4 : ℝ) ^ (4 : ℕ) by norm_num [T],
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      simp only [x1, NNReal.coe_zero, sub_zero, max_eq_left T.coe_nonneg, α, hpow, norm_smul,
        e.orthonormal.1 0, mul_one, Real.norm_eq_abs]; norm_num
    rw [xSupSqNorm_def, show (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖xSeq 1 s ω‖) '' Set.Icc 0 T) ^ 2) =
      fun _ ↦ sSup ((fun s : ℝ≥0 ↦ ‖x1 s (Classical.arbitrary Ω)‖) '' Set.Icc 0 T) ^ 2 from rfl,
      integral_const, probReal_univ, one_smul]
    have h0_le := le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
    dsimp only at h0_le; rw [h0_val] at h0_le
    nlinarith [pow_le_pow_left₀ (by norm_num) h0_le 2]
  simp only [NNReal.coe_zero] at hle; linarith

end Lemma31InfiniteDim

section Section3InfiniteDim

private noncomputable def beta2Val : ℝ :=
  (4 / 3 : ℝ) * ∫ u in (0 : ℝ)..1, u ^ ((3 / 4 : ℝ) - 1) * (1 - u) ^ (3 / 4 : ℝ)

private lemma beta2Val_ge : (64 / 63 : ℝ) ≤ beta2Val := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((3 / 4 : ℝ) - 1) * (1 - u)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
      (continuousOn_const.sub continuousOn_id)
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((3 / 4 : ℝ) - 1) * (1 - u) ^ (3 / 4 : ℝ))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num))
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun u hu ↦
    mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (sub_nonneg.mpr hu.2)
      (by linarith [hu.1]) (by norm_num)) (Real.rpow_nonneg hu.1 _)
  have hsub : (∫ u in (0 : ℝ)..1, u ^ ((3 / 4 : ℝ) - 1) * (1 - u)) = 16 / 21 := by
    have heq : Set.EqOn (fun u : ℝ ↦ u ^ ((3 / 4 : ℝ) - 1) * (1 - u))
        (fun u : ℝ ↦ u ^ ((3 / 4 : ℝ) - 1) - u ^ (3 / 4 : ℝ)) (Set.Ioc 0 1) := fun u hu ↦ by
      dsimp only; rw [mul_sub, mul_one, ← Real.rpow_add_one hu.1.ne', sub_add_cancel]
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
      integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.one_rpow, Real.one_rpow]
    norm_num
  rw [beta2Val]; linarith

private lemma integral_sub_rpow_mul_rpow {t T : ℝ≥0} (ht : t ≤ T) :
    (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * ((T : ℝ) - s) ^ (3 / 4 : ℝ)) =
      ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) * ((3 / 4 : ℝ) * beta2Val) := by
  rw [show (3 / 4 : ℝ) * beta2Val = ∫ u in (0 : ℝ)..1, u ^ ((3 / 4 : ℝ) - 1) * (1 - u) ^ (3 / 4 : ℝ)
    from by rw [beta2Val]; ring]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [sub_self, Real.zero_rpow (by norm_num), zero_mul, Set.Icc_self,
      setIntegral_measure_zero _ (measure_singleton _)]
  · set L : ℝ := (T : ℝ) - (t : ℝ); have hL : 0 < L := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    have hcomp := intervalIntegral.integral_comp_mul_add (fun s : ℝ ↦
      (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * ((T : ℝ) - s) ^ (3 / 4 : ℝ))
      hL.ne' (t : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, zero_add, mul_one, show L + (t : ℝ) = (T : ℝ) by dsimp [L]; ring] at hcomp
    have heq : Set.EqOn (fun u : ℝ ↦ (L * u + (t : ℝ) - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
          ((T : ℝ) - (L * u + (t : ℝ))) ^ (3 / 4 : ℝ))
        (fun u : ℝ ↦ L ^ ((3 / 4 : ℝ) - 1 + (3 / 4 : ℝ)) *
          (u ^ ((3 / 4 : ℝ) - 1) * (1 - u) ^ (3 / 4 : ℝ))) (Set.Ioc 0 1) := fun u hu ↦ by
      dsimp only; rw [show L * u + (t : ℝ) - (t : ℝ) = L * u by ring,
        show (T : ℝ) - (L * u + (t : ℝ)) = L * (1 - u) by dsimp [L]; ring,
        Real.mul_rpow hL.le hu.1.le, Real.mul_rpow hL.le (sub_nonneg.mpr hu.2),
          Real.rpow_add hL]; ring
    have hunit : (∫ u in (0 : ℝ)..1, (L * u + (t : ℝ) - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
          ((T : ℝ) - (L * u + (t : ℝ))) ^ (3 / 4 : ℝ)) =
        L ^ ((3 / 4 : ℝ) - 1 + (3 / 4 : ℝ)) *
          ∫ u in (0 : ℝ)..1, u ^ ((3 / 4 : ℝ) - 1) * (1 - u) ^ (3 / 4 : ℝ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    rw [hcomp] at hunit; have hmul := congrArg (L * ·) hunit
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht),
      hmul, ← mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]; norm_num

private noncomputable def satCap (T : ℝ≥0) (M s : ℝ) : ℝ :=
  M * (1 + (max ((T : ℝ) - s) 0) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ))

private noncomputable def satCapF {Ω : Type*} (e : HilbertBasis ℕ ℝ L2) (T : ℝ≥0) (M : ℝ) :
    ℝ≥0 → ℝ≥0 → Ω → L2 → (L2 →L[ℝ] L2) → L2 :=
  fun _ s _ x _ ↦ min ‖x‖ (satCap T M s) • e 0

private noncomputable def satCapX {Ω : Type*} (e : HilbertBasis ℕ ℝ L2) (T : ℝ≥0) (M : ℝ) :
    ℕ → ℝ≥0 → Ω → L2
  | 0, _, _ => M • e 0
  | 1, t, _ => satCap T M t • e 0
  | _ + 2, t, _ => (satCap T M t + M * beta2Val * (max ((T : ℝ) - t) 0) ^ (3 / 2 : ℝ)) • e 0

private lemma satCap_picard_witness {Ω : Type} {mΩ : MeasurableSpace Ω} [Nonempty Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {mU : MeasurableSpace L2} [BorelSpace L2] {β : ℕ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis ℕ ℝ L2} {eig : ℕ → ℝ} {Q Q_sqrt : L2 →L[ℝ] L2} {w : ℝ≥0 → Ω → L2}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (T : ℝ≥0) {M a : ℝ} (hM : 0 < M)
    (ha : 0 ≤ a) :
    IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T (fun _ ↦ M • e 0) (satCapF e T M) 0 ∧
      AssumptionH1 ℱ P Q_sqrt T (satCapF e T M) 0 ∧
      AssumptionH3 P Q_sqrt T (satCapF e T M) 0 id a 1 1 ∧
      IsPicardSequence ℱ P β e Q_sqrt T (3 / 4) (fun _ ↦ M • e 0) (satCapF e T M) 0
        (satCapX e T M) 0 ∧
      ∀ t : ℝ≥0, t ≤ T → ((64 / 63 : ℝ) * M * ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 ≤
        phiTilde P T (satCapX e T M) 1 1 t := by
  let _ : IsProbabilityMeasure P := hW.normal_cyl.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  have hβ_nn : 0 ≤ beta2Val := le_trans (by norm_num) beta2Val_ge
  have hcap_nn (s : ℝ) : 0 ≤ satCap T M s := mul_nonneg hM.le (add_nonneg zero_le_one
    (div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (by norm_num)))
  have hcap_cont : Continuous (satCap T M) := continuous_const.mul (continuous_const.add
    ((((continuous_const.sub continuous_id).max continuous_const).rpow_const
      fun _ ↦ Or.inr (by norm_num)).div_const _))
  have hf_lip (s : ℝ≥0) (x x' : L2) :
      ‖min ‖x‖ (satCap T M s) • e 0 - min ‖x'‖ (satCap T M s) • e 0‖ ^ 2 ≤ ‖x - x'‖ ^ 2 := by
    have hdiff : ‖min ‖x‖ (satCap T M s) • e 0 - min ‖x'‖ (satCap T M s) • e 0‖ =
        |min ‖x‖ (satCap T M s) - min ‖x'‖ (satCap T M s)| := by
      rw [← sub_smul, norm_smul, e.orthonormal.1 0, mul_one, Real.norm_eq_abs]
    have hmin : |min ‖x‖ (satCap T M s) - min ‖x'‖ (satCap T M s)| ≤ |‖x‖ - ‖x'‖| := by
      rcases le_total ‖x‖ (satCap T M s) with h1 | h1 <;>
        rcases le_total ‖x'‖ (satCap T M s) with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · simp [min_eq_right h1, min_eq_right h2]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdiff ▸ hmin.trans (abs_norm_sub_norm_le x x')) 2
  have hgp (t : ℝ≥0) : ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s (_ : Ω) ↦ if t ≤ s then (0 : L2 →L[ℝ] L2) ∘L Q_sqrt else 0) := by
    simpa [ContinuousLinearMap.zero_comp] using
      ProbabilityTheory.isStronglyProgressiveOn_const ℱ T 0
  have hCar : IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T (fun _ ↦ M • e 0) (satCapF e T M) 0 :=
    ⟨stronglyMeasurable_const, memLp_const _,
      fun t _ x₀ _ ↦ by
        rw [ProbabilityTheory.isStronglyProgressiveOn_iff]; intro u _
        let _ : MeasurableSpace Ω := ℱ u
        exact StronglyMeasurable.ite ((measurableSet_Ici (a := t)).preimage
          (measurable_subtype_coe.comp measurable_fst))
          (((continuous_const.min (hcap_cont.comp NNReal.continuous_coe)).smul
            continuous_const).stronglyMeasurable.comp_measurable
              (measurable_subtype_coe.comp measurable_fst)) stronglyMeasurable_const,
      fun _ _ _ ↦ ((continuous_const.min (hcap_cont.comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).smul
          continuous_const).measurable.comp measurable_snd |>.stronglyMeasurable,
      fun _ _ _ _ _ _ ↦ ((continuous_norm.min continuous_const).smul continuous_const).comp
        continuous_fst,
      fun t _ _ ↦ hgp t, fun _ _ _ _ _ _ _ ↦ by
        simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
        exact ContinuousLinearMap.isHilbertSchmidt_zero,
      fun _ _ _ _ _ _ ↦ continuous_const⟩
  have hH1 : AssumptionH1 ℱ P Q_sqrt T (satCapF e T M) 0 := by
    have hf0 : ∀ s u (ω : Ω), satCapF e T M s u ω 0 0 = 0 := fun s u _ ↦ by
      simp [satCapF, min_eq_left (hcap_nn (u : ℝ))]
    refine ⟨fun _ _ ↦ by
        simpa [hf0] using ProbabilityTheory.isStronglyProgressiveOn_const ℱ T (0 : L2),
      Eventually.of_forall fun _ _ _ ↦ by simp [hf0], by simp [hf0], fun s _ ↦ hgp s,
      fun _ _ _ _ _ _ ↦ by
        simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
        exact ContinuousLinearMap.isHilbertSchmidt_zero,
      Eventually.of_forall fun _ _ _ ↦ by simp [l2ZeroNorm_zero], by simp [l2ZeroNorm_zero]⟩
  have hH3 : AssumptionH3 P Q_sqrt T (satCapF e T M) 0 id a 1 1 :=
    assumptionH3_id P Q_sqrt T (satCapF e T M) 0 ha
      (fun _ _ s _ _ _ x x' y y' ↦ (hf_lip s x x').trans (le_add_of_nonneg_right (sq_nonneg _)))
      (fun _ _ _ _ _ _ _ _ ↦ by simp [l2ZeroNorm_zero])
  have hf_xSeq (j : ℕ) (t : ℝ≥0) (ω : Ω) (y : L2 →L[ℝ] L2) (s : ℝ)
      (hs : s ∈ Set.Icc (0 : ℝ) T) :
      satCapF e T M t s.toNNReal ω (satCapX e T M j s.toNNReal ω) y =
        (if j = 0 then M else satCap T M s) • e 0 := by
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
    cases j with
    | zero =>
      simp only [satCapF, satCapX, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos hM,
        e.orthonormal.1 0, mul_one, hs_coe, satCap]
      rw [min_eq_left (le_mul_of_one_le_right hM.le (le_add_of_nonneg_right
        (div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (by norm_num))))]
    | succ j => cases j with
      | zero =>
        simp only [satCapF, satCapX, Nat.succ_ne_zero, ↓reduceIte, hs_coe, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (hcap_nn s), e.orthonormal.1 0, mul_one, min_self]
      | succ k =>
        have hge : satCap T M s ≤
            satCap T M s + M * beta2Val * (max ((T : ℝ) - s) 0) ^ (3 / 2 : ℝ) :=
          le_add_of_nonneg_right (mul_nonneg (mul_nonneg hM.le hβ_nn)
            (Real.rpow_nonneg (le_max_right _ _) _))
        simp only [satCapF, satCapX, Nat.succ_ne_zero, ↓reduceIte, hs_coe, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ((hcap_nn s).trans hge), e.orthonormal.1 0, mul_one,
          min_eq_right hge]
  have hrpow_int (t : ℝ≥0) (ht : t ≤ T) :
      IntervalIntegrable (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1)) volume (t : ℝ) T := by
    simpa [zero_add, sub_add_cancel] using (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := (T : ℝ) - (t : ℝ)) (by norm_num)).comp_sub_right (t : ℝ)
  have hPicard : IsPicardSequence ℱ P β e Q_sqrt T (3 / 4) (fun _ ↦ M • e 0) (satCapF e T M) 0
      (satCapX e T M) 0 := by
    rw [isPicardSequence_iff]
    refine ⟨fun j ↦ ?_, fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
      fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl, fun j hj t ht ↦ ?_⟩
    · have hsat_omega (k : ℕ) (s : ℝ≥0) (ω : Ω) :
          satCapX e T M k s ω = satCapX e T M k s (Classical.arbitrary Ω) := by
        rcases k with _ | _ | _ <;> rfl
      have hcont : ContinuousOn (fun s ↦ satCapX e T M j s (Classical.arbitrary Ω))
          (Set.Icc 0 T) := by
        cases j with
        | zero => exact continuousOn_const
        | succ j => cases j with
          | zero =>
            exact ((hcap_cont.comp NNReal.continuous_coe).smul continuous_const).continuousOn
          | succ _ => exact (((hcap_cont.comp NNReal.continuous_coe).add (continuous_const.mul
              (((continuous_const.sub NNReal.continuous_coe).max continuous_const).rpow_const
                fun _ ↦ Or.inr (by norm_num)))).smul continuous_const).continuousOn
      rw [isInSpaceM_iff]
      refine ⟨fun s _ _ ↦ by
          rw [show satCapX e T M j s =
            fun _ ↦ satCapX e T M j s (Classical.arbitrary Ω) from
            funext fun ω ↦ hsat_omega j s ω]
          exact stronglyMeasurable_const,
        fun ω ↦ hcont.congr fun s _ ↦ hsat_omega j s ω, ?_,
        fun s _ _ ↦ hgp s, fun _ _ _ _ _ _ _ ↦ by
          simp only [Pi.zero_apply, ContinuousLinearMap.zero_comp]
          exact ContinuousLinearMap.isHilbertSchmidt_zero, by simp [l2ZeroNorm_zero]⟩
      simp_rw [hsat_omega]
      change MemLp (fun _ : Ω ↦ sSup ((fun s ↦ ‖satCapX e T M j s (Classical.arbitrary Ω)‖) ''
        Set.Icc 0 T)) 2 P; exact memLp_const _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hsub : ContinuousOn (fun s : ℝ ↦ if m = 0 then M else satCap T M s)
          (Set.Icc (t : ℝ) T) := by
        by_cases hm : m = 0
        · simp [hm, continuousOn_const]
        · simp [hm, hcap_cont.continuousOn]
      have hintR : IntegrableOn (fun s : ℝ ↦
          (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * (if m = 0 then M else satCap T M s))
          (Set.Icc (t : ℝ) T) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr ht)).mp
          ((hrpow_int t ht).mul_continuousOn (by
            simpa [Set.uIcc_of_le (NNReal.coe_le_coe.mpr ht)] using hsub))).congr_set_ae
            Ioc_ae_eq_Icc.symm
      have hcon (ω : Ω) : Set.EqOn (fun s : ℝ ↦ ((s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
            (if m = 0 then M else satCap T M s)) • e 0)
          (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) • satCapF e T M t s.toNNReal ω
            (satCapX e T M m s.toNNReal ω) (0 : L2 →L[ℝ] L2))
          (Set.Icc (t : ℝ) T) := fun s hs ↦ by
        simpa [satCapF, smul_smul] using congrArg ((s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) • ·)
          (hf_xSeq m t ω (0 : L2 →L[ℝ] L2) s ⟨t.coe_nonneg.trans hs.1, hs.2⟩).symm
      refine ⟨Eventually.of_forall fun ω ↦ MeasureTheory.IntegrableOn.congr_fun
          (hintR.smul_const (e 0)) (fun s hs ↦ by simpa [smul_smul] using hcon ω hs)
          measurableSet_Icc, 0, ?_, Eventually.of_forall fun ω ↦ ?_⟩
      · simp only [Pi.zero_apply, add_zero, ContinuousLinearMap.zero_comp, smul_zero, ite_self]
        exact ProbabilityTheory.isCylindricalHSWienerIntegral_zero
          hW.normal_cyl.isCylindricalPreBrownian e T
      · simp only [Nat.add_sub_cancel, Pi.zero_apply, add_zero]
        rw [← setIntegral_congr_fun measurableSet_Icc (hcon ω), integral_smul_const, ← add_smul]
        have h_eval1 : ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * M =
            M * (((T : ℝ) - (t : ℝ)) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ)) := by
          simp_rw [mul_comm _ M]; rw [integral_const_mul, integral_sub_rpow_Icc (by norm_num) ht]
        have hmax : max ((T : ℝ) - (t : ℝ)) 0 = (T : ℝ) - (t : ℝ) :=
          max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))
        cases m with
        | zero =>
          simp only [↓reduceIte, h_eval1]; dsimp [satCapX, satCap]; rw [hmax]; congr 1; ring
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hint_a : IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * M)
              (Set.Icc (t : ℝ) T) :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr ht)).mp
              ((hrpow_int t ht).mul_const M)).congr_set_ae Ioc_ae_eq_Icc.symm
          have hint_b : IntegrableOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
              (M / (3 / 4 : ℝ) * ((T : ℝ) - s) ^ (3 / 4 : ℝ))) (Set.Icc (t : ℝ) T) :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_le_coe.mpr ht)).mp
              ((hrpow_int t ht).mul_continuousOn (continuousOn_const.mul
                ((continuousOn_const.sub continuousOn_id).rpow_const
                  fun _ _ ↦ Or.inr (by norm_num))))).congr_set_ae Ioc_ae_eq_Icc.symm
          have hsplit : Set.EqOn (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * satCap T M s)
              (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) * M +
                (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
                  (M / (3 / 4 : ℝ) * ((T : ℝ) - s) ^ (3 / 4 : ℝ))) (Set.Icc (t : ℝ) T) :=
                    fun s hs ↦ by
            dsimp only [satCap]; rw [max_eq_left (sub_nonneg.mpr hs.2)]; ring
          rw [setIntegral_congr_fun measurableSet_Icc hsplit, integral_add hint_a hint_b, h_eval1]
          have h_eval2 : ∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
                (M / (3 / 4 : ℝ) * ((T : ℝ) - s) ^ (3 / 4 : ℝ)) =
              M * beta2Val * ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [show (fun s : ℝ ↦ (s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
                (M / (3 / 4 : ℝ) * ((T : ℝ) - s) ^ (3 / 4 : ℝ))) =
              fun s : ℝ ↦ (M / (3 / 4 : ℝ)) * ((s - (t : ℝ)) ^ ((3 / 4 : ℝ) - 1) *
                ((T : ℝ) - s) ^ (3 / 4 : ℝ)) from funext fun _ ↦ by ring,
              integral_const_mul, integral_sub_rpow_mul_rpow ht]
            ring
          rw [h_eval2]; cases k <;> simp only [satCapX, satCap, hmax] <;> congr 1 <;> ring
  refine ⟨hCar, hH1, hH3, hPicard, fun t ht ↦ ?_⟩
  rw [phiTilde_def, xSupSqNorm_def]
  have hdiff (s : ℝ≥0) (hs : s ≤ T) :
      ‖satCapX e T M 2 s (Classical.arbitrary Ω) - satCapX e T M 1 s (Classical.arbitrary Ω)‖ =
        M * beta2Val * ((T : ℝ) - (s : ℝ)) ^ (3 / 2 : ℝ) := by
    dsimp only [satCapX]; rw [← sub_smul, add_sub_cancel_left,
      max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)), norm_smul, e.orthonormal.1 0,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hM.le hβ_nn)
        (Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)) _))]
  have hcont : ContinuousOn (fun s : ℝ≥0 ↦ ‖satCapX e T M 2 s (Classical.arbitrary Ω) -
      satCapX e T M 1 s (Classical.arbitrary Ω)‖) (Set.Icc t T) :=
    (continuousOn_const.mul ((continuousOn_const.sub NNReal.continuous_coe.continuousOn).rpow_const
      fun _ _ ↦ Or.inr (by norm_num))).congr fun s hs ↦ hdiff s hs.2
  have hm := le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨t, ⟨le_rfl, ht⟩, rfl⟩
  dsimp only at hm; rw [hdiff t ht, mul_comm M beta2Val] at hm
  have hr : 0 ≤ ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht)) _
  have hle_pt : (64 / 63 : ℝ) * M * ((T : ℝ) - (t : ℝ)) ^ (3 / 2 : ℝ) ≤
      sSup ((fun s : ℝ≥0 ↦ ‖satCapX e T M 2 s (Classical.arbitrary Ω) -
        satCapX e T M 1 s (Classical.arbitrary Ω)‖) '' Set.Icc t T) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right beta2Val_ge hM.le) hr).trans hm
  rw [show (fun ω : Ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖satCapX e T M 2 s ω - satCapX e T M 1 s ω‖) ''
      Set.Icc t T) ^ 2) = fun _ ↦ sSup ((fun s : ℝ≥0 ↦
        ‖satCapX e T M 2 s (Classical.arbitrary Ω) -
          satCapX e T M 1 s (Classical.arbitrary Ω)‖) '' Set.Icc t T) ^ 2 from rfl,
    integral_const, probReal_univ, one_smul]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hM.le) hr) hle_pt 2

/-- Universal refutation of Lemma 3.2 (`\label{lem3}`, `\eqref{19}`) restricted to
infinite-dimensional separable Hilbert spaces `U` and `H`. -/
theorem not_lemma_3_2_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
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
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  let T : ℝ≥0 := 1 / 16384; let α : ℝ := 3 / 4
  obtain ⟨hCar, hH1, hH3, hPicard, hge⟩ := satCap_picard_witness hW T zero_lt_one zero_le_one
  have hH11 : AssumptionH11 T α 1 := by
    rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T14_div_le]
  have hle := hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α _ (satCapF e T 1) 0 id 1 1 1 ⟨by norm_num, by norm_num⟩ (by norm_num [T])
    zero_lt_one zero_lt_one zero_lt_one hCar hH1 hH11 hH3 (satCapX e T 1) 0 hPicard 1 1
    le_rfl le_rfl 0 zero_le
  have hphi01 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T) :
      phiTilde P T (satCapX e T 1) 0 1 s.toNNReal = ((T : ℝ) - s) ^ (3 / 2 : ℝ) / (9 / 16 : ℝ) := by
    rw [phiTilde_def, xSupSqNorm_def]
    have hterm (r : ℝ≥0) (hr : r ≤ T) :
        ‖satCapX e T 1 1 r (Classical.arbitrary Ω) - satCapX e T 1 0 r (Classical.arbitrary Ω)‖ =
          ((T : ℝ) - (r : ℝ)) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ) := by
      dsimp only [satCapX, satCap]; rw [← sub_smul, one_mul, add_sub_cancel_left,
        max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr)), norm_smul, e.orthonormal.1 0,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr)) _) (by norm_num))]
    have hcont : ContinuousOn (fun r : ℝ≥0 ↦ ‖satCapX e T 1 1 r (Classical.arbitrary Ω) -
        satCapX e T 1 0 r (Classical.arbitrary Ω)‖) (Set.Icc s.toNNReal T) :=
      (((continuousOn_const.sub NNReal.continuous_coe.continuousOn).rpow_const
        fun _ _ ↦ Or.inr (by norm_num)).div_const _).congr fun r hr ↦ hterm r hr.2
    have hsup : sSup ((fun r : ℝ≥0 ↦ ‖satCapX e T 1 1 r (Classical.arbitrary Ω) -
        satCapX e T 1 0 r (Classical.arbitrary Ω)‖) '' Set.Icc s.toNNReal T) =
        ((T : ℝ) - s) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ) := by
      refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨s.toNNReal, le_rfl,
          Real.toNNReal_le_iff_le_coe.mpr hs.2⟩) ?_) ?_
      · rintro _ ⟨r, hr, rfl⟩; dsimp only; rw [hterm r hr.2]
        have hr1 : s ≤ (r : ℝ) := by
          simpa [Real.coe_toNNReal s hs.1] using NNReal.coe_le_coe.mpr hr.1
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2)) (by linarith) (by norm_num)) (by norm_num)
      · have hm := le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
          ⟨s.toNNReal, ⟨le_rfl, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, rfl⟩
        dsimp only at hm; rwa [hterm s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2),
          Real.coe_toNNReal s hs.1] at hm
    simp only [Nat.zero_add, show (fun ω : Ω ↦ sSup ((fun r : ℝ≥0 ↦
        ‖satCapX e T 1 1 r ω - satCapX e T 1 0 r ω‖) '' Set.Icc s.toNNReal T) ^ 2) =
      fun _ ↦ sSup ((fun r : ℝ≥0 ↦ ‖satCapX e T 1 1 r (Classical.arbitrary Ω) -
        satCapX e T 1 0 r (Classical.arbitrary Ω)‖) '' Set.Icc s.toNNReal T) ^ 2 from rfl,
      hsup, integral_const, probReal_univ, one_smul, div_pow,
      ← Real.rpow_natCast (((T : ℝ) - s) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (sub_nonneg.mpr hs.2)]
    norm_num
  have hRHS : constC3 T α 0 * ∫ s in Set.Icc (0 : ℝ) T,
      id (phiTilde P T (satCapX e T 1) 0 1 s.toNNReal) < (T : ℝ) ^ (3 : ℕ) := by
    have hcongr : (∫ s in Set.Icc (0 : ℝ) T, id (phiTilde P T (satCapX e T 1) 0 1 s.toNNReal)) =
        (16 / 9 : ℝ) * ∫ s in Set.Icc (0 : ℝ) T, ((T : ℝ) - s) ^ (3 / 2 : ℝ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      dsimp only [id_eq]; rw [hphi01 s hs]; ring
    have hint_sub : (∫ s in Set.Icc (0 : ℝ) T, ((T : ℝ) - s) ^ (3 / 2 : ℝ)) =
        (2 / 5 : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le NNReal.zero_le_coe,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (T : ℝ), sub_self,
        sub_zero, integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
          sub_zero]; norm_num
    have hT52 : (T : ℝ) ^ (5 / 2 : ℝ) = (1 / 128 : ℝ) ^ (5 : ℕ) := by
      rw [show (T : ℝ) = (1 / 128 : ℝ) ^ (2 : ℕ) by norm_num [T],
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hC3 : constC3 T α 0 < 1 / 4096 := by
      rw [constC3_def, NNReal.coe_zero, sub_zero]
      have h := two_mul_T14_div_le; norm_num [T, α] at h ⊢; linarith
    have hprod := mul_lt_mul_of_pos_right hC3
      (by positivity : 0 < (16 / 9 : ℝ) * ((2 / 5 : ℝ) * (1 / 128 : ℝ) ^ (5 : ℕ)))
    rw [hcongr, hint_sub, hT52]; norm_num [T] at hprod ⊢; linarith
  have hLHS : (T : ℝ) ^ (3 : ℕ) < phiTilde P T (satCapX e T 1) 1 1 0 := by
    have hpow : (((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 = (T : ℝ) ^ (3 : ℕ) := by
      rw [NNReal.coe_zero, sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul NNReal.zero_le_coe,
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hsq : ((64 / 63 : ℝ) * 1 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 =
        (64 / 63 : ℝ) ^ 2 * (T : ℝ) ^ (3 : ℕ) := by rw [mul_pow, hpow]; ring
    have hgt : (T : ℝ) ^ (3 : ℕ) < (64 / 63 : ℝ) ^ 2 * (T : ℝ) ^ (3 : ℕ) := by
      have : (0 : ℝ) < (T : ℝ) ^ (3 : ℕ) := by norm_num [T]
      nlinarith
    exact hgt.trans_le (hsq ▸ hge 0 zero_le)
  simp only [NNReal.coe_zero, Nat.sub_self] at hle; linarith

/-- Universal refutation of Lemma 3.3 restricted to infinite-dimensional
separable Hilbert spaces `U` and `H` under `0 < a, 0 < b, 0 < c`. -/
theorem not_lemma_3_3_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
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
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4
  obtain ⟨hCar, hH1, hH3, hPicard, hge⟩ :=
    satCap_picard_witness hW T (by norm_num : (0 : ℝ) < 10) zero_le_one
  have hH11 : AssumptionH11 T α 1 := by
    rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T8_div_le]
  have hle := hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α _ (satCapF e T 10) 0 id 1 1 1 ⟨by norm_num, by norm_num⟩ (by norm_num [T])
    zero_lt_one zero_lt_one zero_lt_one hCar hH1 hH11 hH3 (satCapX e T 10) 0 hPicard 1 1
    le_rfl le_rfl 0 zero_le
  have hC1_eq : constC1 P Q_sqrt T α (satCapF e T 10) 0 1 0 =
      constC1 P Q_sqrt T α (fun _ _ _ _ _ ↦ (0 : L2)) 0 1 0 := by
    have hzero : ∀ s u (ω : Ω), satCapF e T 10 s u ω 0 0 = 0 := fun s u _ ↦ by
      have hnn : 0 ≤ satCap T 10 (u : ℝ) := mul_nonneg (by norm_num) (add_nonneg zero_le_one
        (div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (by norm_num)))
      simp [satCapF, min_eq_left hnn]
    simp [constC1_def, hzero]
  have hC1_le : constC1 P Q_sqrt T α (satCapF e T 10) 0 1 0 ≤ 33 / 1048576 := by
    rw [hC1_eq, constC1_const_f_eq]; have hdiv :=
      two_mul_T8_div_le; norm_num [T, α] at hdiv ⊢; nlinarith
  have hC1_nn : 0 ≤ constC1 P Q_sqrt T α (satCapF e T 10) 0 1 0 := by
    rw [hC1_eq, constC1_const_f_eq]; dsimp only [T, α]; positivity
  have hC3 : constC3 T α 0 ≤ 9 / 128 := by
    rw [constC3_def, NNReal.coe_zero, sub_zero]
    have h := two_mul_T8_div_le; norm_num [T, α] at h ⊢; linarith
  have hC4_lt : constC4 P Q_sqrt T α (satCapF e T 10) 0 id 1 1 0 * ((T : ℝ) - 0) <
      (2 : ℝ) ^ (-22 : ℤ) := by
    rw [constC4_def, id_eq, sub_zero]
    have h4 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC1_le (by norm_num : (0 : ℝ) ≤ 4))
      (Real.exp_pos _).le).trans_lt
      (mul_lt_mul_of_pos_left (by simpa [T, α] using exp_constC2_T8_lt) (by norm_num))
    have h34 := (mul_le_mul_of_nonneg_right hC3 (mul_nonneg (mul_nonneg (by norm_num) hC1_nn)
      (Real.exp_pos _).le)).trans_lt (mul_lt_mul_of_pos_left h4 (by norm_num))
    have hmul := mul_lt_mul_of_pos_right h34 (by norm_num : (0 : ℝ) < (T : ℝ))
    norm_num [T] at hmul ⊢; linarith
  have hT_pow : (((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ (-24 : ℤ) := by
    rw [NNReal.coe_zero, sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul NNReal.zero_le_coe,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num [T]
  have hsq : ((64 / 63 : ℝ) * 10 * ((T : ℝ) - ((0 : ℝ≥0) : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 =
      (64 / 63 : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (-24 : ℤ) := by rw [mul_pow, hT_pow]; ring
  have hge0 := hge 0 zero_le
  rw [hsq] at hge0
  simp only [NNReal.coe_zero, sub_zero] at hle hC4_lt
  dsimp only [T, α] at hle
  norm_num at hle hge0 hC4_lt
  linarith

/-- Universal refutation of strict Lemma 3.4 (`\label{lem5}`, `∃ T₀ < T`) restricted to
infinite-dimensional separable Hilbert spaces `U` and `H` (allowing `a = 0`). -/
theorem not_lemma_3_4_strict_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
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
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4
  obtain ⟨hCar, hH1, hH3, hPicard, hge⟩ := satCap_picard_witness hW T zero_lt_one le_rfl
  have hH11 : AssumptionH11 T α 1 := by
    rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T8_div_le]
  obtain ⟨T₀, hT₀, hbound⟩ := hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α _ (satCapF e T 1) 0 id 0 1 1 ⟨by norm_num, by norm_num⟩ (by norm_num [T])
    zero_lt_one zero_lt_one hCar hH1 hH11 hH3 (satCapX e T 1) 0 hPicard
  have hle := hbound 1 1 le_rfl le_rfl T₀ ⟨le_rfl, hT₀.le⟩
  have hC4 : constC4 P Q_sqrt T α (satCapF e T 1) 0 id 0 1 0 = 0 := by
    have hzero : ∀ s u (ω : Ω), satCapF e T 1 s u ω 0 0 = 0 := fun s u _ ↦ by
      have hnn : 0 ≤ satCap T 1 (u : ℝ) := mul_nonneg zero_le_one (add_nonneg zero_le_one
        (div_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (by norm_num)))
      simp [satCapF, min_eq_left hnn]
    simp [hzero, constC4_def, constC1_def, l2ZeroNorm_zero]
  rw [phiSeq_one, hC4, zero_mul] at hle
  have hpos : 0 < ((64 / 63 : ℝ) * 1 * ((T : ℝ) - (T₀ : ℝ)) ^ (3 / 2 : ℝ)) ^ 2 :=
    sq_pos_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr
      (NNReal.coe_lt_coe.mpr hT₀)) _))
  linarith [hge T₀ hT₀.le]

/-- Universal refutation of Theorem 3.1 (`main.tex:586-588`) restricted to infinite-dimensional
separable Hilbert spaces `U` and `H`. -/
theorem not_theorem_3_1_infiniteDimensional :
    ¬ ∀ (Ω κ U H : Type) (mΩ : MeasurableSpace Ω) [Nontrivial Ω] [NormedAddCommGroup U]
        [InnerProductSpace ℝ U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
        [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (P : @Measure Ω mΩ)
        (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U)
        (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U) (w : ℝ≥0 → Ω → U),
        ¬ FiniteDimensional ℝ U → ¬ FiniteDimensional ℝ H →
        IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w → Q ≠ 0 → (∃ k₀ : κ, 0 < eig k₀) →
        ∀ (T : ℝ≥0) (α : ℝ) (ξ : Ω → H) (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
          (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) (ρ : ℝ → ℝ) (a b c : ℝ),
          (1 / 2 < α ∧ α < 1) → 0 < T → 0 < a → 0 < b → 0 < c →
          IsCaratheodoryBSVIECoeffs ℱ P Q_sqrt T ξ f g → AssumptionH1 ℱ P Q_sqrt T f g →
          AssumptionH11 T α c → AssumptionH3 P Q_sqrt T f g ρ a b c →
          ∃ (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)),
            IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y := by
  intro hall
  refine with_ell2_wiener_basis fun Ω mΩ _ _ P _ ℱ mU _ _ β e eig Q Q_sqrt w hW hQ heig ↦ ?_
  have _ : TopologicalSpace.SeparableSpace L2 := separableSpace_lp_nat_real
  let T : ℝ≥0 := 1 / 256; let α : ℝ := 3 / 4
  let f₀ : ℝ≥0 → L2 := fun t ↦ if (t : ℝ) ≤ (T : ℝ) / 2 then e 0 else 0
  have hf₀_sm : StronglyMeasurable (fun r : ℝ ↦ f₀ r.toNNReal) :=
    StronglyMeasurable.ite (measurableSet_Iic.preimage
      (NNReal.continuous_coe.comp continuous_real_toNNReal).measurable)
      stronglyMeasurable_const stronglyMeasurable_const
  obtain ⟨hCar, hH1, hH3⟩ := const_t_standing_hyps ℱ P Q_sqrt T f₀ hf₀_sm
  have hH11 : AssumptionH11 T α 1 := by
    rw [assumptionH11_iff, varpi_def]; linarith [two_mul_T8_div_le]
  obtain ⟨x, y, hsol⟩ := hall Ω ℕ L2 L2 mΩ P ℱ β e eig Q Q_sqrt w
    not_finiteDimensional_lp_nat_real not_finiteDimensional_lp_nat_real
    hW hQ ⟨0, heig⟩ T α 0 (fun t _ _ _ _ ↦ f₀ t) 0 id 1 1 1 ⟨by norm_num, by norm_num⟩
    (by norm_num [T]) zero_lt_one zero_lt_one zero_lt_one hCar hH1 hH11 hH3
  rw [isNonlinearBSVIEMildSolution_iff] at hsol; rcases hsol with ⟨hM, hEq⟩
  rw [isInSpaceM_iff] at hM; rcases hM with ⟨hx_meas, hx_cont, hx_lp, _, _, _⟩
  have hcont_mean : ContinuousOn (fun t : ℝ ↦ ∫ ω, x t.toNNReal ω ∂P) (Set.Icc (0 : ℝ) T) :=
    MeasureTheory.continuousOn_of_dominated
      (bound := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc 0 T))
      (fun t ht ↦ ((hx_meas t.toNNReal zero_le (Real.toNNReal_le_iff_le_coe.mpr ht.2)).mono
        (ℱ.le _)).aestronglyMeasurable)
      (fun t ht ↦ Eventually.of_forall fun ω ↦ le_csSup ((isCompact_Icc.image_of_continuousOn
        (continuous_norm.comp_continuousOn (hx_cont ω))).bddAbove)
        ⟨t.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩, rfl⟩)
      (hx_lp.integrable one_le_two)
      (Eventually.of_forall fun ω ↦ (hx_cont ω).comp continuous_real_toNNReal.continuousOn
        fun t ht ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩)
  let G : ℝ → L2 := fun t ↦ if t ≤ (T : ℝ) / 2 then (((T : ℝ) - t) ^ α / α) • e 0 else 0
  have hmean_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, (∫ ω, x t.toNNReal ω ∂P) = G t := fun t ht ↦ by
    have ht_le : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
    have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
    obtain ⟨_, I, hI, hIeq⟩ := hEq t.toNNReal ht_le
    have hdet_eq : (∫ s in Set.Icc (t.toNNReal : ℝ) T,
        (s - (t.toNNReal : ℝ)) ^ (α - 1) • f₀ t.toNNReal) = G t := by
      rw [integral_smul_const, integral_sub_rpow_Icc (by norm_num [α]) ht_le, ht_coe]
      dsimp only [f₀, G]; rw [ht_coe]; split_ifs <;> simp
    have hcongr : (fun ω : Ω ↦ x t.toNNReal ω) =ᵐ[P] fun ω ↦ G t + I T ω :=
      hIeq.mono fun ω hω ↦ by simpa only [Pi.zero_apply, zero_add, hdet_eq] using hω
    rw [integral_congr_ae hcongr, integral_add (integrable_const (G t))
      ((hI.hasContinuousSupMoment.memLp_eval le_rfl).integrable one_le_two),
      integral_const, probReal_univ, one_smul, hI.integral_eq_zero le_rfl, add_zero]
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) T) :=
    hcont_mean.congr fun t ht ↦ (hmean_eq t ht).symm
  let seq : ℕ → ℝ := fun n ↦ (T : ℝ) / 2 + ((T : ℝ) / 2) / ((n : ℝ) + 2)
  have hseq_mem (n : ℕ) : seq n ∈ Set.Icc (0 : ℝ) T := by
    have hdiv : ((T : ℝ) / 2) / ((n : ℝ) + 2) ≤ (T : ℝ) / 2 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by positivity, by dsimp [seq]; linarith⟩
  have hseq_gt (n : ℕ) : (T : ℝ) / 2 < seq n := by
    have : 0 < ((T : ℝ) / 2) / ((n : ℝ) + 2) := by norm_num [T]; positivity
    dsimp [seq]; linarith
  have hseq_tend : Tendsto seq atTop (𝓝 ((T : ℝ) / 2)) := by
    simpa [seq] using tendsto_const_nhds.add ((tendsto_const_nhds (x := (T : ℝ) / 2)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim_G : Tendsto (G ∘ seq) atTop (𝓝 (G ((T : ℝ) / 2))) :=
    (hG_cont.continuousWithinAt ⟨by positivity, by linarith [T.coe_nonneg]⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
        (Eventually.of_forall hseq_mem))
  have hG_seq : (G ∘ seq) = fun _ ↦ 0 := by
    ext n; dsimp only [Function.comp_apply, G]
    split_ifs with h
    · exact absurd h (not_le_of_gt (hseq_gt n))
    · rfl
  have hG0 : G ((T : ℝ) / 2) = 0 := tendsto_nhds_unique (hG_seq ▸ hlim_G) tendsto_const_nhds
  have hG_ne : G ((T : ℝ) / 2) ≠ 0 := by
    dsimp [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact smul_ne_zero (div_pos (Real.rpow_pos_of_pos (by norm_num [T]) _) (by norm_num [α])).ne'
      (fun h ↦ by simpa [h] using e.orthonormal.1 0)
  exact hG_ne hG0

end Section3InfiniteDim

end Papers.arxiv_2109_08950

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu,
   "Privacy-Utility Trade-Offs Against Limited Adversaries", arXiv:2106.14643 (v1),
   https://arxiv.org/abs/2106.14643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2106_14643.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Difference-of-Convex Decomposition and CCCP Optimization

Formalization of Section 4.2 (Theorem 2, Lemma 3, and Algorithm 1) of Duan–Xu–Yan–Topcu
(`arXiv:2106.14643v1`) under standard Lean axioms.

## Main declarations

- DC decomposition (Theorem 2): `dcFirstTerm`, `dcSecondTerm`, `dcFirstTermMatrix`,
  `dcSecondTermMatrix`, `dcFirstTermMatrix_channelMatrix`, `dcSecondTermMatrix_channelMatrix`,
  `adLeakageReal_eq_dc_sub`, `dcFirstTerm_convex_channelMix`, `dcSecondTerm_convex_channelMix`,
  `dcFirstTermMatrix_convexOn`, `dcSecondTermMatrix_convexOn`.
- Matrix gradient of the second DC term (Lemma 3): `klSecondMatrixW`, `klSecondGradMatrix`,
  `matrixFrobInnerCLM`, `isOpen_posDenomSet`, `posDenom_of_pos_entries`,
  `hasFDerivAt_dcSecondTermMatrix`, `hasFDerivAt_dcSecondTermMatrix_of_pos`,
  `hasGradientAt_dcSecondTermMatrix`.
- CCCP surrogate, monotonic descent, and stopping loop (Algorithm 1): `channelEuclidean`,
  `frobeniusChannelDist`, `cccpSurrogate`, `cccpSurrogate_convex_channelMix`,
  `adLeakageReal_eq_cccpSurrogate_self`, `adLeakageReal_le_cccpSurrogate_of_posDenom`,
  `adLeakageReal_le_cccpSurrogate`, `cccp_step_descent`, `exists_cccpStep`, `cccpStep`,
  `cccpStep_isFeasible`, `cccpStep_isMinOn`, `cccpStep_descent`, `cccpLoop`, `cccpRun`,
  `cccpLoop_isFeasible`, `cccpRun_isFeasible`, `CCCPVisitedPosDenom`,
  `cccpVisitedPosDenom_of_invariant`, `cccpLoop_descent_of_pos`, `cccpRun_descent_of_pos`,
  `witness_cccpRun_descent`.

## Source correspondence

In `main.tex` (`arXiv:2106.14643v1`):
- Section 4.2, Theorem 2: `adLeakageReal_eq_dc_sub`,
  `dcFirstTerm_convex_channelMix`, `dcSecondTerm_convex_channelMix`, `dcFirstTermMatrix_convexOn`,
  `dcSecondTermMatrix_convexOn`.
- Section 4.2, Lemma 3 (`\eqref{eq:gradient}`, `\eqref{eq:gradientcolumn}`): `klSecondMatrixW`,
  `klSecondGradMatrix`, `hasFDerivAt_dcSecondTermMatrix`, `hasGradientAt_dcSecondTermMatrix`.
- Section 4.2, Algorithm 1: `cccpSurrogate`, `adLeakageReal_le_cccpSurrogate`,
  `cccp_step_descent`, `exists_cccpStep`, `cccpStep`, `cccpLoop`, `cccpRun`,
  `CCCPVisitedPosDenom`, `cccpRun_descent_of_pos`, `witness_cccpRun_descent`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2106_14643

noncomputable section

/-! ### Shared support, convexity, continuity, and tangent helpers -/

section SharedHelpers

/-- If a finite real sum is strictly positive, at least one summand is strictly positive. -/
lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : 0 < ∑ i ∈ s, f i) :
    ∃ i ∈ s, 0 < f i := by
  by_contra hno
  push Not at hno
  linarith [Finset.sum_nonpos hno]

/-- Under `Assump2c pXY phatXY`, nonzero true `(X, Z)` mass implies nonzero biased `(X, Z)` mass
and nonzero biased `X` and `Z` marginals. -/
lemma jointXZ_ne_zero_implies_assump2 {X Y Z : Type*} [Finite X] [Finite Y]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z)
    {x : X} {z : Z} (hxz : jointXZ pXY m (x, z) ≠ 0) :
    jointXZ phatXY m (x, z) ≠ 0 ∧ margX phatXY x ≠ 0 ∧ margZ phatXY m z ≠ 0 := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [jointXZ_apply] at hxz
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxz
  have hphat : phatXY (x, y) ≠ 0 := h2c x y (left_ne_zero_of_mul hy)
  have hterm : phatXY (x, y) * m y z ≠ 0 := mul_ne_zero hphat (right_ne_zero_of_mul hy)
  have hxz_hat : jointXZ phatXY m (x, z) ≠ 0 := fun h0 ↦ by
    rw [jointXZ_apply] at h0
    exact hterm (Finset.sum_eq_zero_iff.1 h0 y (Finset.mem_univ y))
  have hx_hat : margX phatXY x ≠ 0 := fun h0 ↦ by
    rw [margX_apply] at h0
    exact hphat (Finset.sum_eq_zero_iff.1 h0 y (Finset.mem_univ y))
  have hz_hat : margZ phatXY m z ≠ 0 := fun h0 ↦ by
    rw [margZ_apply_eq_sum_jointXZ] at h0
    exact hxz_hat (Finset.sum_eq_zero_iff.1 h0 x (Finset.mem_univ x))
  exact ⟨hxz_hat, hx_hat, hz_hat⟩

private lemma pmf_ac_of_support {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hsupp : ∀ a, q a = 0 → p a = 0) :
    p.toMeasure ≪ q.toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hq0 : q.toMeasure {a} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 ha)) hs
  rw [q.toMeasure_apply_singleton _ (measurableSet_singleton _)] at hq0
  rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _), hsupp a hq0]

private lemma toReal_klDiv_pmf_prod_eq_sum {X Z : Type*} [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p q : PMF (X × Z)) (hsupp : ∀ x z, q (x, z) = 0 → p (x, z) = 0) :
    (klDiv p.toMeasure q.toMeasure).toReal =
      ∑ x : X, ∑ z : Z, (p (x, z)).toReal * Real.log ((p (x, z)).toReal / (q (x, z)).toReal) := by
  have hac := pmf_ac_of_support p q fun ⟨x, z⟩ ↦ hsupp x z
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hp0 : p (x, z) = 0
  · simp [Measure.real, p.toMeasure_apply_singleton _ (measurableSet_singleton _), hp0]
  · have hq0 : q (x, z) ≠ 0 := fun h ↦ hp0 (hsupp x z h)
    have hqm : q.toMeasure {(x, z)} ≠ 0 := by
      rwa [q.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (x, z) hqm (measure_ne_top _ _),
      Measure.real, Measure.real, p.toMeasure_apply_singleton _ (measurableSet_singleton _),
      q.toMeasure_apply_singleton _ (measurableSet_singleton _)]

private lemma klDiv_pmf_ne_top {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) (hsupp : ∀ a, q a = 0 → p a = 0) :
    klDiv p.toMeasure q.toMeasure ≠ ∞ :=
  klDiv_ne_top (pmf_ac_of_support p q hsupp) Integrable.of_finite

private lemma mul_log_div_convex_comb {a b u₁ v₁ u₂ v₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (h₁ : v₁ = 0 → u₁ = 0) (h₂ : v₂ = 0 → u₂ = 0) :
    (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) ≤
      a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rcases hv₁.eq_or_lt with rfl | hv₁_pos
  · simp [h₁ rfl, mul_div_mul_left _ _ hb_pos.ne']; linarith
  rcases hv₂.eq_or_lt with rfl | hv₂_pos
  · simp [h₂ rfl, mul_div_mul_left _ _ ha_pos.ne']; linarith
  let fA : Bool → ℝ := fun t ↦ if t then a * u₁ else b * u₂
  let fB : Bool → ℝ := fun t ↦ if t then a * v₁ else b * v₂
  have hle := InformationTheory.sum_mul_log_div_le (s := Finset.univ) Finset.univ_nonempty
    (a := fA) (b := fB) (fun t _ ↦ by cases t <;> dsimp [fA] <;> positivity)
    (fun t _ ↦ by cases t <;> dsimp [fB] <;> positivity)
  simp only [Fintype.sum_bool, fA, fB, ite_true, Bool.false_eq_true, ite_false] at hle
  rw [mul_div_mul_left _ _ ha_pos.ne', mul_div_mul_left _ _ hb_pos.ne'] at hle
  linarith

/-- Continuity of `t ↦ (∑ i, α i * t i) * log (∑ i, β i * t i)` on the nonnegative orthant
whenever `0 ≤ α`, `0 ≤ β`, and `0 < α i → 0 < β i`. -/
lemma continuousOn_linear_mul_log_nonneg {ι : Type*} [Fintype ι] (α β : ι → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) (hsupp : ∀ i, 0 < α i → 0 < β i) :
    ContinuousOn (fun t : ι → ℝ ↦ (∑ i : ι, α i * t i) * Real.log (∑ i : ι, β i * t i))
      {t : ι → ℝ | ∀ i, 0 ≤ t i} := by
  classical
  have hK : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ι, α i ≤ K * β i := by
    let S : Finset ι := Finset.univ.filter (fun i ↦ 0 < β i)
    by_cases hS : S.Nonempty
    · refine ⟨S.sup' hS (fun i ↦ α i / β i), ?_, fun i ↦ ?_⟩
      · obtain ⟨i₀, hi₀⟩ := hS
        exact le_trans (div_nonneg (hα i₀) (hβ i₀)) (Finset.le_sup' (fun i ↦ α i / β i) hi₀)
      · by_cases hi : 0 < β i
        · exact (div_le_iff₀ hi).1 (Finset.le_sup' (fun j ↦ α j / β j)
            (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
        · have hβ0 : β i = 0 := le_antisymm (not_lt.1 hi) (hβ i)
          have hα0 : α i = 0 := le_antisymm (not_lt.1 fun ha ↦ hi (hsupp i ha)) (hα i)
          simp [hα0, hβ0]
    · refine ⟨0, le_rfl, fun i ↦ ?_⟩
      have hi : ¬ 0 < β i := fun h ↦ hS ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩⟩
      have hβ0 : β i = 0 := le_antisymm (not_lt.1 hi) (hβ i)
      have hα0 : α i = 0 := le_antisymm (not_lt.1 fun ha ↦ hi (hsupp i ha)) (hα i)
      simp [hα0, hβ0]
  obtain ⟨K, _, hK_le⟩ := hK
  intro t₀ ht₀
  let A : (ι → ℝ) → ℝ := fun t ↦ ∑ i : ι, α i * t i
  let B : (ι → ℝ) → ℝ := fun t ↦ ∑ i : ι, β i * t i
  have hA_cont : Continuous A := by dsimp [A]; fun_prop
  have hB_cont : Continuous B := by dsimp [B]; fun_prop
  by_cases hB0 : B t₀ = 0
  · have hAle : ∀ t, (∀ i, 0 ≤ t i) → A t ≤ K * B t := fun t ht ↦ by
      dsimp [A, B]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (hK_le i) (ht i)).trans_eq
        (by ring)
    have hA0 : A t₀ = 0 := by
      have hnn : 0 ≤ A t₀ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (ht₀ i)
      have hle := hAle t₀ ht₀
      rw [hB0, mul_zero] at hle; linarith
    change Filter.Tendsto (fun t ↦ A t * Real.log (B t)) _ (𝓝 (A t₀ * Real.log (B t₀)))
    rw [hA0, zero_mul]
    have hml : Continuous fun t : ι → ℝ ↦ K * |B t * Real.log (B t)| :=
      continuous_const.mul (Real.continuous_mul_log.comp hB_cont).abs
    have h0 : K * |B t₀ * Real.log (B t₀)| = 0 := by simp [hB0]
    have hlim : Filter.Tendsto (fun t : ι → ℝ ↦ K * |B t * Real.log (B t)|)
        (nhdsWithin t₀ {t | ∀ i, 0 ≤ t i}) (𝓝 0) :=
      h0 ▸ hml.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : ∀ i, 0 ≤ t i)
    have hAnn : 0 ≤ A t := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (ht i)
    have hBnn : 0 ≤ B t := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ i) (ht i)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hAnn, abs_of_nonneg hBnn]
    calc A t * |Real.log (B t)| ≤ (K * B t) * |Real.log (B t)| :=
          mul_le_mul_of_nonneg_right (hAle t ht) (abs_nonneg _)
      _ = K * (B t * |Real.log (B t)|) := by ring
  · exact (hA_cont.continuousAt.mul (hB_cont.continuousAt.log hB0)).continuousWithinAt

/-- Extension of convexity from the strictly positive orthant to the nonnegative orthant via
continuity along inward rays `z + (n + 1)⁻¹ • ones`. -/
lemma convexOn_nonneg_of_convexOn_pos {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (coord : E → ι → ℝ)
    (hcoord_add : ∀ x y i, coord (x + y) i = coord x i + coord y i)
    (hcoord_smul : ∀ (c : ℝ) x i, coord (c • x) i = c * coord x i)
    (ones : E) (hones : ∀ i, coord ones i = 1)
    {f : E → ℝ} (hf_cont : ContinuousOn f {x : E | ∀ i, 0 ≤ coord x i})
    (hf_conv : ConvexOn ℝ {x : E | ∀ i, 0 < coord x i} f) :
    ConvexOn ℝ {x : E | ∀ i, 0 ≤ coord x i} f := by
  refine ⟨fun x hx y hy a b ha hb _ i ↦ by
    rw [hcoord_add, hcoord_smul, hcoord_smul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  let seq : E → ℕ → E := fun z n ↦ z + ((n + 1 : ℝ)⁻¹) • ones
  have hseq_pos : ∀ z, (∀ i, 0 ≤ coord z i) → ∀ n : ℕ,
      seq z n ∈ {w : E | ∀ i, 0 < coord w i} := fun z hz n i ↦ by
    dsimp [seq]; rw [hcoord_add, hcoord_smul, hones, mul_one]
    exact add_pos_of_nonneg_of_pos (hz i) (inv_pos.2 (by positivity))
  have hseq_lim : ∀ z, Filter.Tendsto (seq z) Filter.atTop (𝓝 z) := fun z ↦ by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • ones) Filter.atTop (𝓝 (0 : E)) := by
      simpa using (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds)).smul_const ones
    simpa [seq] using tendsto_const_nhds.add h0
  have hmix_eq : ∀ n : ℕ, a • seq x n + b • seq y n = seq (a • x + b • y) n := fun n ↦ by
    dsimp [seq]; rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hf_seq : ∀ z, (∀ i, 0 ≤ coord z i) →
      Filter.Tendsto (fun n : ℕ ↦ f (seq z n)) Filter.atTop (𝓝 (f z)) := fun z hz ↦
    (hf_cont z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hseq_lim z) (Filter.Eventually.of_forall fun n i ↦ (hseq_pos z hz n i).le))
  have hmem0 : ∀ i, 0 ≤ coord (a • x + b • y) i := fun i ↦ by
    rw [hcoord_add, hcoord_smul, hcoord_smul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hlhs : Filter.Tendsto (fun n : ℕ ↦ f (a • seq x n + b • seq y n)) Filter.atTop
      (𝓝 (f (a • x + b • y))) := by
    simp_rw [hmix_eq]; exact hf_seq _ hmem0
  have hrhs := ((hf_seq x hx).const_mul a).add ((hf_seq y hy).const_mul b)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n ↦
    hf_conv.2 (hseq_pos x hx n) (hseq_pos y hy n) ha hb hab)

private lemma mul_log_div_tangent_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hsupp : b₂ = 0 → a₂ = 0) :
    a₁ * Real.log (a₁ / b₁) + (a₂ - a₁) * (Real.log (a₁ / b₁) + 1) - (b₂ - b₁) * (a₁ / b₁) ≤
      a₂ * Real.log (a₂ / b₂) := by
  have hlhs : a₁ * Real.log (a₁ / b₁) + (a₂ - a₁) * (Real.log (a₁ / b₁) + 1) -
      (b₂ - b₁) * (a₁ / b₁) = a₂ * Real.log (a₁ / b₁) + a₂ - b₂ * (a₁ / b₁) := by
    have hb₁' : b₁ ≠ 0 := hb₁.ne'
    field_simp; ring
  rw [hlhs]
  rcases ha₂.eq_or_lt with rfl | ha₂_pos
  · simp only [zero_mul, zero_add, zero_sub, zero_div, Real.log_zero, neg_nonpos]
    exact mul_nonneg hb₂ (div_nonneg ha₁.le hb₁.le)
  · have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ fun h ↦ ha₂_pos.ne' (hsupp h.symm)
    have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos ha₁ hb₁) (div_pos ha₂_pos hb₂_pos))
    rw [Real.log_div (div_pos ha₁ hb₁).ne' (div_pos ha₂_pos hb₂_pos).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha₂_pos.le
    have ha₂' : a₂ ≠ 0 := ha₂_pos.ne'; have hb₂' : b₂ ≠ 0 := hb₂_pos.ne'
    have hcancel : a₂ * ((a₁ / b₁) / (a₂ / b₂) - 1) = b₂ * (a₁ / b₁) - a₂ := by field_simp
    linarith [hmul, hcancel]

/-- Joint convexity of `(klDiv (jointXZ pXY m).toMeasure (q m).toMeasure).toReal` under convex
channel mixtures when `q` preserves mixtures and dominates `jointXZ pXY m`. -/
lemma klDiv_pmf_convex_channelMix {X Y Z : Type*} [Finite X] [Finite Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z)
    (q : DiscreteChannel Y Z → PMF (X × Z))
    (hq_mix : (q (channelMix hab m₁ m₂)).toMeasure =
      a • (q m₁).toMeasure + b • (q m₂).toMeasure)
    (hfin : ∀ m, ∀ x z, q m (x, z) = 0 → jointXZ pXY m (x, z) = 0) :
    (klDiv (jointXZ pXY (channelMix hab m₁ m₂)).toMeasure
        (q (channelMix hab m₁ m₂)).toMeasure).toReal ≤
      (a : ℝ) * (klDiv (jointXZ pXY m₁).toMeasure (q m₁).toMeasure).toReal +
        (b : ℝ) * (klDiv (jointXZ pXY m₂).toMeasure (q m₂).toMeasure).toReal := by
  have hkl : klDiv (jointXZ pXY (channelMix hab m₁ m₂)).toMeasure
      (q (channelMix hab m₁ m₂)).toMeasure ≤
      a * klDiv (jointXZ pXY m₁).toMeasure (q m₁).toMeasure +
        b * klDiv (jointXZ pXY m₂).toMeasure (q m₂).toMeasure := by
    rw [jointXZ_channelMix, PMF.toMeasure_mix, hq_mix]; exact klDiv_smul_add_smul_le_add hab
  have hnt : ∀ m, klDiv (jointXZ pXY m).toMeasure (q m).toMeasure ≠ ∞ := fun m ↦
    klDiv_pmf_ne_top _ _ fun ⟨x, z⟩ ↦ hfin m x z
  have htop : (a : ℝ≥0∞) * klDiv (jointXZ pXY m₁).toMeasure (q m₁).toMeasure +
      (b : ℝ≥0∞) * klDiv (jointXZ pXY m₂).toMeasure (q m₂).toMeasure ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (hnt m₁),
      ENNReal.mul_ne_top ENNReal.coe_ne_top (hnt m₂)⟩
  have htr := ENNReal.toReal_mono htop hkl
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hnt m₁))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hnt m₂)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal] at htr

end SharedHelpers

/-! ### DC decomposition of information leakage -/

section DCDecomposition

variable {X Y Z : Type*}

/-- First convex term `KL(p_{X,Z} || \hat{p}_X \hat{p}_Z)` in the difference-of-convex
decomposition of limited-adversary information leakage. -/
def dcFirstTerm (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : ℝ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  exact (klDiv (jointXZ pXY m).toMeasure (jointProdXZ phatXY phatXY m).toMeasure).toReal

/-- Definitional unfolding of `dcFirstTerm`. -/
lemma dcFirstTerm_def (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    dcFirstTerm pXY phatXY m = by
      let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
      exact (klDiv (jointXZ pXY m).toMeasure (jointProdXZ phatXY phatXY m).toMeasure).toReal := rfl

/-- Second convex term `KL(p_{X,Z} || \hat{p}_{X,Z})` in the difference-of-convex decomposition
of limited-adversary information leakage. -/
def dcSecondTerm (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : ℝ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  exact (klDiv (jointXZ pXY m).toMeasure (jointXZ phatXY m).toMeasure).toReal

/-- Definitional unfolding of `dcSecondTerm`. -/
lemma dcSecondTerm_def (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    dcSecondTerm pXY phatXY m = by
      let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
      exact (klDiv (jointXZ pXY m).toMeasure (jointXZ phatXY m).toMeasure).toReal := rfl

/-- Explicit double-sum formula for `dcFirstTerm` under `Assump2c pXY phatXY`. -/
theorem dcFirstTerm_eq_sum [Fintype X] [Finite Y] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    dcFirstTerm pXY phatXY m = ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
      Real.log ((jointXZ pXY m (x, z)).toReal /
        ((margX phatXY x).toReal * (margZ phatXY m z).toReal)) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  rw [dcFirstTerm_def, toReal_klDiv_pmf_prod_eq_sum]
  · simp_rw [toReal_jointProdXZ_apply]
  · intro x z hq; by_contra hp
    have h := jointXZ_ne_zero_implies_assump2 h2c m hp
    rw [jointProdXZ_apply, mul_eq_zero] at hq
    exact hq.elim h.2.1 h.2.2

/-- Explicit double-sum formula for `dcSecondTerm` under `Assump2c pXY phatXY`. -/
theorem dcSecondTerm_eq_sum [Fintype X] [Finite Y] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    dcSecondTerm pXY phatXY m = ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
      Real.log ((jointXZ pXY m (x, z)).toReal / (jointXZ phatXY m (x, z)).toReal) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  rw [dcSecondTerm_def, toReal_klDiv_pmf_prod_eq_sum]
  intro x z hq; by_contra hp
  exact (jointXZ_ne_zero_implies_assump2 h2c m hp).1 hq

/-- Matrix extension of the first DC term `KL(p_{X,Z} || \hat{p}_X \hat{p}_Z)` on `M : Y → Z → ℝ`.
-/
def dcFirstTermMatrix [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (M : Y → Z → ℝ) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointMatrix pXY * Matrix.of M) x z *
    Real.log ((jointMatrix pXY * Matrix.of M) x z /
      ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z))

/-- Definitional unfolding of `dcFirstTermMatrix`. -/
lemma dcFirstTermMatrix_def [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (M : Y → Z → ℝ) :
    dcFirstTermMatrix pXY phatXY M = ∑ x : X, ∑ z : Z, (jointMatrix pXY * Matrix.of M) x z *
      Real.log ((jointMatrix pXY * Matrix.of M) x z /
        ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z)) := rfl

/-- Matrix extension of the second DC term `KL(p_{X,Z} || \hat{p}_{X,Z})` on `M : Y → Z → ℝ`. -/
def dcSecondTermMatrix [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (M : Y → Z → ℝ) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointMatrix pXY * Matrix.of M) x z *
    Real.log ((jointMatrix pXY * Matrix.of M) x z / (jointMatrix phatXY * Matrix.of M) x z)

/-- Definitional unfolding of `dcSecondTermMatrix`. -/
lemma dcSecondTermMatrix_def [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (M : Y → Z → ℝ) :
    dcSecondTermMatrix pXY phatXY M = ∑ x : X, ∑ z : Z, (jointMatrix pXY * Matrix.of M) x z *
      Real.log ((jointMatrix pXY * Matrix.of M) x z / (jointMatrix phatXY * Matrix.of M) x z) :=
  rfl

/-- Agreement of `dcFirstTermMatrix` with `dcFirstTerm` on `channelMatrix m`. -/
@[simp]
theorem dcFirstTermMatrix_channelMatrix [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    dcFirstTermMatrix pXY phatXY (fun y z ↦ (m y z).toReal) = dcFirstTerm pXY phatXY m := by
  rw [dcFirstTermMatrix_def, dcFirstTerm_eq_sum h2c]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hm : (Matrix.of fun y z ↦ (m y z).toReal) = channelMatrix m := by ext y z; rfl
  simp_rw [hm, jointMatrix_mul_channelMatrix, ← toReal_margZ_apply]

/-- Agreement of `dcSecondTermMatrix` with `dcSecondTerm` on `channelMatrix m`. -/
@[simp]
theorem dcSecondTermMatrix_channelMatrix [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    dcSecondTermMatrix pXY phatXY (fun y z ↦ (m y z).toReal) = dcSecondTerm pXY phatXY m := by
  rw [dcSecondTermMatrix_def, dcSecondTerm_eq_sum h2c]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hm : (Matrix.of fun y z ↦ (m y z).toReal) = channelMatrix m := by ext y z; rfl
  simp_rw [hm, jointMatrix_mul_channelMatrix]

/-- Difference-of-convex decomposition of limited-adversary information leakage:
`adLeakageReal pXY phatXY m = dcFirstTerm pXY phatXY m - dcSecondTerm pXY phatXY m`. -/
theorem adLeakageReal_eq_dc_sub [Fintype X] [Finite Y] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (m : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY m = dcFirstTerm pXY phatXY m - dcSecondTerm pXY phatXY m := by
  have h2ab := assump2c_implies_assump2a_and_assump2b h1 h2c
  rw [adLeakageReal_def, adOptPriorCostReal_def, priorCostReal_def, adPostCostReal_def,
    dcFirstTerm_eq_sum h2c, dcSecondTerm_eq_sum h2c, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmargX : (margX pXY x).toReal = ∑ z : Z, (jointXZ pXY m (x, z)).toReal := by
    rw [← map_fst_jointXZ pXY m, PMF.map_fst_apply_fintype,
      ENNReal.toReal_sum fun z _ ↦ (jointXZ pXY m).apply_ne_top (x, z)]
  have hneg : -((∑ z : Z, (jointXZ pXY m (x, z)).toReal) * Real.log (margX phatXY x).toReal) =
      ∑ z : Z, -((jointXZ pXY m (x, z)).toReal * Real.log (margX phatXY x).toReal) := by
    rw [Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hmargX, neg_mul, hneg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [hxz]
  · have hsup := jointXZ_ne_zero_implies_assump2 h2c m hxz
    have ha := ENNReal.toReal_pos hxz ((jointXZ pXY m).apply_ne_top (x, z))
    have hpx := (assump2b_iff phatXY).1 h2ab.2 x
    have hpz := ENNReal.toReal_pos hsup.2.2 ((margZ phatXY m).apply_ne_top z)
    have hq := ENNReal.toReal_pos hsup.1 ((jointXZ phatXY m).apply_ne_top (x, z))
    rw [Real.log_div ha.ne' (mul_pos hpx hpz).ne', Real.log_mul hpx.ne' hpz.ne',
      Real.log_div ha.ne' hq.ne', Real.log_div hpz.ne' hq.ne']
    ring

/-- Convexity of `dcFirstTerm pXY phatXY` under convex channel mixtures. -/
theorem dcFirstTerm_convex_channelMix [Finite X] [Finite Y] [Finite Z]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY)
    {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    dcFirstTerm pXY phatXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * dcFirstTerm pXY phatXY m₁ + (b : ℝ) * dcFirstTerm pXY phatXY m₂ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  refine klDiv_pmf_convex_channelMix pXY hab m₁ m₂ (jointProdXZ phatXY phatXY) ?_
    fun m x z hq ↦ ?_
  · have hpmf : jointProdXZ phatXY phatXY (channelMix hab m₁ m₂) =
        (jointProdXZ phatXY phatXY m₁).mix hab (jointProdXZ phatXY phatXY m₂) := by
      ext ⟨x, z⟩; simp only [jointProdXZ_apply, margZ_channelMix, PMF.mix_apply, mul_add]; ring
    rw [hpmf, PMF.toMeasure_mix]
  · by_contra hp; have h := jointXZ_ne_zero_implies_assump2 h2c m hp
    rw [jointProdXZ_apply, mul_eq_zero] at hq; exact hq.elim h.2.1 h.2.2

/-- Convexity of `dcSecondTerm pXY phatXY` under convex channel mixtures. -/
theorem dcSecondTerm_convex_channelMix [Finite X] [Finite Y] [Finite Z]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY)
    {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    dcSecondTerm pXY phatXY (channelMix hab m₁ m₂) ≤
      (a : ℝ) * dcSecondTerm pXY phatXY m₁ + (b : ℝ) * dcSecondTerm pXY phatXY m₂ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  refine klDiv_pmf_convex_channelMix pXY hab m₁ m₂ (jointXZ phatXY)
    (by rw [jointXZ_channelMix, PMF.toMeasure_mix]) fun m x z hq ↦ ?_
  by_contra hp; exact (jointXZ_ne_zero_implies_assump2 h2c m hp).1 hq

private lemma matrix_mul_of_smul_add [Fintype Y] (q : PMF (X × Y))
    (M₁ M₂ : Y → Z → ℝ) (a b : ℝ) (x : X) (z : Z) :
    (jointMatrix q * Matrix.of (a • M₁ + b • M₂)) x z =
      a * (jointMatrix q * Matrix.of M₁) x z + b * (jointMatrix q * Matrix.of M₂) x z := by
  simp only [Matrix.mul_apply, jointMatrix_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_ <;> ring

/-- Convexity of `dcFirstTermMatrix pXY phatXY` on the nonnegative matrix cone. -/
theorem dcFirstTermMatrix_convexOn [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) :
    ConvexOn ℝ {M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z} (dcFirstTermMatrix pXY phatXY) := by
  have h2ab := assump2c_implies_assump2a_and_assump2b h1 h2c
  refine ⟨fun M₁ hM₁ M₂ hM₂ a b ha hb _ y z ↦
    add_nonneg (mul_nonneg ha (hM₁ y z)) (mul_nonneg hb (hM₂ y z)),
    fun M₁ hM₁ M₂ hM₂ a b ha hb hab ↦ ?_⟩
  rw [dcFirstTermMatrix_def, dcFirstTermMatrix_def, dcFirstTermMatrix_def, smul_eq_mul,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hlinQ : (margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * (a • M₁ + b • M₂) y z =
      a * ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M₁ y z) +
        b * ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M₂ y z) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_ <;> ring
  rw [matrix_mul_of_smul_add pXY, hlinQ]
  have hsupp : ∀ M : Y → Z → ℝ, (∀ y z, 0 ≤ M y z) →
      (margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z = 0 →
        (jointMatrix pXY * Matrix.of M) x z = 0 := fun M hM hq ↦ by
    rw [mul_eq_zero, or_iff_right ((assump2b_iff phatXY).1 h2ab.2 x).ne'] at hq
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hM y' z)).1 hq y (Finset.mem_univ y)
    rw [mul_eq_zero, or_iff_right ((assump2a_iff phatXY).1 h2ab.1 y).ne'] at hy0
    simp [hy0]
  exact mul_log_div_convex_comb ha hb hab
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₁ y z))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₂ y z))
    (mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₁ y z)))
    (mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₂ y z)))
    (hsupp M₁ hM₁) (hsupp M₂ hM₂)

/-- Convexity of `dcSecondTermMatrix pXY phatXY` on the nonnegative matrix cone. -/
theorem dcSecondTermMatrix_convexOn [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY) :
    ConvexOn ℝ {M : Y → Z → ℝ | ∀ y z, 0 ≤ M y z} (dcSecondTermMatrix pXY phatXY) := by
  refine ⟨fun M₁ hM₁ M₂ hM₂ a b ha hb _ y z ↦
    add_nonneg (mul_nonneg ha (hM₁ y z)) (mul_nonneg hb (hM₂ y z)),
    fun M₁ hM₁ M₂ hM₂ a b ha hb hab ↦ ?_⟩
  rw [dcSecondTermMatrix_def, dcSecondTermMatrix_def, dcSecondTermMatrix_def, smul_eq_mul,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [matrix_mul_of_smul_add pXY, matrix_mul_of_smul_add phatXY]
  have hsupp : ∀ M : Y → Z → ℝ, (∀ y z, 0 ≤ M y z) →
      (jointMatrix phatXY * Matrix.of M) x z = 0 → (jointMatrix pXY * Matrix.of M) x z = 0 :=
    fun M hM hq ↦ by
      rw [Matrix.mul_apply] at hq ⊢
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (hM y' z)).1 hq y (Finset.mem_univ y)
      rcases mul_eq_zero.1 hy0 with hphat | hMyz
      · have hp0 : (pXY (x, y)).toReal = 0 := by
          by_contra hp
          exact ((assump2c_iff pXY phatXY).1 h2c x y
            (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp))).ne' hphat
        simp [hp0]
      · simp [hMyz]
  exact mul_log_div_convex_comb ha hb hab
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₁ y z))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₂ y z))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₁ y z))
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM₂ y z))
    (hsupp M₁ hM₁) (hsupp M₂ hM₂)

end DCDecomposition

/-! ### Matrix gradient of the second DC term -/

section SecondTermGradient

variable {X Y Z : Type*}

/-- Componentwise ratio matrix `W = (P M) ⊘ (\hat{P} M)` used in the gradient of
`dcSecondTermMatrix`. -/
def klSecondMatrixW [Fintype Y] (pXY phatXY : PMF (X × Y))
    (M : Matrix Y Z ℝ) : Matrix X Z ℝ :=
  Matrix.of fun x z ↦ (jointMatrix pXY * M) x z / (jointMatrix phatXY * M) x z

/-- Definitional unfolding of `klSecondMatrixW`. -/
lemma klSecondMatrixW_def [Fintype Y] (pXY phatXY : PMF (X × Y))
    (M : Matrix Y Z ℝ) :
    klSecondMatrixW pXY phatXY M =
      Matrix.of fun x z ↦ (jointMatrix pXY * M) x z / (jointMatrix phatXY * M) x z := rfl

/-- Entrywise evaluation of `klSecondMatrixW`. -/
@[simp, grind =]
theorem klSecondMatrixW_apply [Fintype Y] (pXY phatXY : PMF (X × Y))
    (M : Matrix Y Z ℝ) (x : X) (z : Z) :
    klSecondMatrixW pXY phatXY M x z =
      (jointMatrix pXY * M) x z / (jointMatrix phatXY * M) x z := rfl

/-- Explicit gradient matrix `Pᵀ (log W + 1) - \hat{P}ᵀ W` of `dcSecondTermMatrix`. -/
def klSecondGradMatrix [Fintype X] [Fintype Y] (pXY phatXY : PMF (X × Y))
    (M : Matrix Y Z ℝ) : Matrix Y Z ℝ :=
  (jointMatrix pXY)ᵀ * Matrix.of (fun x z ↦ Real.log (klSecondMatrixW pXY phatXY M x z) + 1) -
    (jointMatrix phatXY)ᵀ * klSecondMatrixW pXY phatXY M

/-- Definitional unfolding of `klSecondGradMatrix`. -/
lemma klSecondGradMatrix_def [Fintype X] [Fintype Y] (pXY phatXY : PMF (X × Y))
    (M : Matrix Y Z ℝ) :
    klSecondGradMatrix pXY phatXY M =
      (jointMatrix pXY)ᵀ * Matrix.of (fun x z ↦ Real.log (klSecondMatrixW pXY phatXY M x z) + 1) -
        (jointMatrix phatXY)ᵀ * klSecondMatrixW pXY phatXY M := rfl

/-- Entrywise formula for `klSecondGradMatrix`. -/
theorem klSecondGradMatrix_apply [Fintype X] [Fintype Y] (pXY phatXY : PMF (X × Y))
    (M : Matrix Y Z ℝ) (y : Y) (z : Z) :
    klSecondGradMatrix pXY phatXY M y z =
      ∑ x : X, ((pXY (x, y)).toReal * (Real.log (klSecondMatrixW pXY phatXY M x z) + 1) -
        (phatXY (x, y)).toReal * klSecondMatrixW pXY phatXY M x z) := by
  rw [klSecondGradMatrix_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.transpose_apply, jointMatrix_apply]

/-- Continuous linear functional `H ↦ ∑ y, ∑ z, G y z * H y z` representing a matrix gradient
`G : Matrix Y Z ℝ` on `Y → Z → ℝ`. -/
def matrixFrobInnerCLM [Fintype Y] [Fintype Z] (G : Matrix Y Z ℝ) : (Y → Z → ℝ) →L[ℝ] ℝ :=
  ∑ y : Y, ∑ z : Z, (G y z) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z ↦ ℝ) z).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ Z → ℝ) y))

/-- Definitional unfolding of `matrixFrobInnerCLM`. -/
lemma matrixFrobInnerCLM_def [Fintype Y] [Fintype Z] (G : Matrix Y Z ℝ) :
    matrixFrobInnerCLM G = ∑ y : Y, ∑ z : Z, (G y z) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z ↦ ℝ) z).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ Z → ℝ) y)) := rfl

/-- Evaluation of `matrixFrobInnerCLM G` at `H : Y → Z → ℝ`. -/
@[simp, grind =]
theorem matrixFrobInnerCLM_apply [Fintype Y] [Fintype Z] (G : Matrix Y Z ℝ) (H : Y → Z → ℝ) :
    matrixFrobInnerCLM G H = ∑ y : Y, ∑ z : Z, G y z * H y z := by
  simp [matrixFrobInnerCLM_def]

/-- Openness of the positive-denominator locus `{M : Y → Z → ℝ | ∀ x z, 0 < (P M)_{xz} ∧
0 < (\hat{P} M)_{xz}}`. -/
theorem isOpen_posDenomSet [Finite X] [Fintype Y] [Finite Z] (pXY phatXY : PMF (X × Y)) :
    IsOpen {M : Y → Z → ℝ |
      ∀ x z, 0 < (jointMatrix pXY * Matrix.of M) x z ∧
        0 < (jointMatrix phatXY * Matrix.of M) x z} := by
  have hcont : ∀ (q : PMF (X × Y)) (x : X) (z : Z),
      Continuous (fun M : Y → Z → ℝ ↦ (jointMatrix q * Matrix.of M) x z) := fun q x z ↦ by
    simp_rw [Matrix.mul_apply, Matrix.of_apply]; fun_prop
  have heq : {M : Y → Z → ℝ | ∀ x z, 0 < (jointMatrix pXY * Matrix.of M) x z ∧
      0 < (jointMatrix phatXY * Matrix.of M) x z} =
      (⋂ x : X, ⋂ z : Z, {M | 0 < (jointMatrix pXY * Matrix.of M) x z}) ∩
      (⋂ x : X, ⋂ z : Z, {M | 0 < (jointMatrix phatXY * Matrix.of M) x z}) := by
    ext M; simp [forall_and]
  rw [heq]
  exact (isOpen_iInter_of_finite fun x ↦ isOpen_iInter_of_finite fun z ↦
    isOpen_lt continuous_const (hcont pXY x z)).inter
    (isOpen_iInter_of_finite fun x ↦ isOpen_iInter_of_finite fun z ↦
      isOpen_lt continuous_const (hcont phatXY x z))

/-- Under `Assump1 pXY` and `Assump2c pXY phatXY`, every entrywise strictly positive matrix lies
in the positive-denominator locus. -/
theorem posDenom_of_pos_entries [Fintype Y] {pXY phatXY : PMF (X × Y)}
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) {M : Y → Z → ℝ} (hM : ∀ y z, 0 < M y z) :
    ∀ x z, 0 < (jointMatrix pXY * Matrix.of M) x z ∧
      0 < (jointMatrix phatXY * Matrix.of M) x z := by
  intro x z
  have hx : 0 < (margX pXY x).toReal := (assump1_iff pXY).1 h1 |>.1 x
  rw [toReal_margX_apply] at hx
  obtain ⟨y₀, _, hy₀⟩ := exists_pos_of_sum_pos hx
  have hy₀_hat : 0 < (phatXY (x, y₀)).toReal := (assump2c_iff pXY phatXY).1 h2c x y₀ hy₀
  refine ⟨?_, ?_⟩ <;> rw [Matrix.mul_apply] <;> simp_rw [jointMatrix_apply, Matrix.of_apply]
  · exact lt_of_lt_of_le (mul_pos hy₀ (hM y₀ z)) (Finset.single_le_sum
      (f := fun y ↦ (pXY (x, y)).toReal * M y z)
      (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM y z).le) (Finset.mem_univ y₀))
  · exact lt_of_lt_of_le (mul_pos hy₀_hat (hM y₀ z)) (Finset.single_le_sum
      (f := fun y ↦ (phatXY (x, y)).toReal * M y z)
      (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM y z).le) (Finset.mem_univ y₀))

private lemma hasFDerivAt_matrixMulEntry [Fintype Y]
    (q : PMF (X × Y)) (x : X) (z : Z) (M : Y → Z → ℝ) :
    HasFDerivAt (fun N : Y → Z → ℝ ↦ (jointMatrix q * Matrix.of N) x z)
      (∑ y : Y, (q (x, y)).toReal •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z ↦ ℝ) z).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ Z → ℝ) y))) M := by
  let L : (Y → Z → ℝ) →L[ℝ] ℝ := ∑ y : Y, (q (x, y)).toReal •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z ↦ ℝ) z).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ Z → ℝ) y))
  have heq : (fun N : Y → Z → ℝ ↦ (jointMatrix q * Matrix.of N) x z) = ⇑L := by
    funext N; simp [L, Matrix.mul_apply, jointMatrix_apply]
  rw [heq]
  exact L.hasFDerivAt

/-- Fréchet derivative of `dcSecondTermMatrix pXY phatXY` on the open positive-denominator locus.
-/
theorem hasFDerivAt_dcSecondTermMatrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY phatXY : PMF (X × Y)) {M : Y → Z → ℝ}
    (hpos : ∀ x z, 0 < (jointMatrix pXY * Matrix.of M) x z ∧
      0 < (jointMatrix phatXY * Matrix.of M) x z) :
    HasFDerivAt (dcSecondTermMatrix pXY phatXY)
      (matrixFrobInnerCLM (klSecondGradMatrix pXY phatXY (Matrix.of M))) M := by
  have hterm : ∀ x z, HasFDerivAt
      (fun N : Y → Z → ℝ ↦ (jointMatrix pXY * Matrix.of N) x z *
        Real.log ((jointMatrix pXY * Matrix.of N) x z / (jointMatrix phatXY * Matrix.of N) x z))
      (∑ y : Y,
        ((pXY (x, y)).toReal * (Real.log (klSecondMatrixW pXY phatXY (Matrix.of M) x z) + 1) -
          (phatXY (x, y)).toReal * klSecondMatrixW pXY phatXY (Matrix.of M) x z) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z ↦ ℝ) z).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y ↦ Z → ℝ) y))) M := by
    intro x z
    let f : (Y → Z → ℝ) → ℝ := fun N ↦ (jointMatrix pXY * Matrix.of N) x z
    let g : (Y → Z → ℝ) → ℝ := fun N ↦ (jointMatrix phatXY * Matrix.of N) x z
    have hf := hasFDerivAt_matrixMulEntry pXY x z M
    have hg := hasFDerivAt_matrixMulEntry phatXY x z M
    have hfx : 0 < f M := (hpos x z).1; have hgx : 0 < g M := (hpos x z).2
    have hev : (fun N : Y → Z → ℝ ↦ f N * Real.log (f N / g N)) =ᶠ[𝓝 M]
        fun N ↦ f N * Real.log (f N) - f N * Real.log (g N) := by
      filter_upwards [(isOpen_posDenomSet pXY phatXY).mem_nhds hpos] with N hN
      rw [Real.log_div (hN x z).1.ne' (hN x z).2.ne', mul_sub]
    refine (((hf.mul (hf.log hfx.ne')).sub (hf.mul (hg.log hgx.ne'))).congr_of_eventuallyEq
      hev).congr_fderiv ?_
    ext H
    simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, smul_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      klSecondMatrixW_apply]
    change f M * ((f M)⁻¹ * ∑ y : Y, (pXY (x, y)).toReal * H y z) +
        Real.log (f M) * ∑ y : Y, (pXY (x, y)).toReal * H y z -
        (f M * ((g M)⁻¹ * ∑ y : Y, (phatXY (x, y)).toReal * H y z) +
          Real.log (g M) * ∑ y : Y, (pXY (x, y)).toReal * H y z) =
      ∑ y : Y, ((pXY (x, y)).toReal * (Real.log (f M / g M) + 1) -
        (phatXY (x, y)).toReal * (f M / g M)) * H y z
    have hf' : f M ≠ 0 := hfx.ne'; have hg' : g M ≠ 0 := hgx.ne'
    have h1 : f M * ((f M)⁻¹ * ∑ y : Y, (pXY (x, y)).toReal * H y z) =
        ∑ y : Y, (pXY (x, y)).toReal * H y z := by
      rw [← mul_assoc, mul_inv_cancel₀ hf', one_mul]
    have h2 : f M * ((g M)⁻¹ * ∑ y : Y, (phatXY (x, y)).toReal * H y z) =
        (f M / g M) * ∑ y : Y, (phatXY (x, y)).toReal * H y z := by
      rw [← mul_assoc, ← div_eq_mul_inv]
    rw [h1, h2, Real.log_div hf' hg']
    have hrhs : ∑ y : Y, ((pXY (x, y)).toReal * (Real.log (f M) - Real.log (g M) + 1) -
          (phatXY (x, y)).toReal * (f M / g M)) * H y z =
        (Real.log (f M) - Real.log (g M) + 1) * (∑ y : Y, (pXY (x, y)).toReal * H y z) -
          (f M / g M) * (∑ y : Y, (phatXY (x, y)).toReal * H y z) := by
      have hterm_eq : ∀ y : Y,
          ((pXY (x, y)).toReal * (Real.log (f M) - Real.log (g M) + 1) -
            (phatXY (x, y)).toReal * (f M / g M)) * H y z =
          ((pXY (x, y)).toReal * H y z) * (Real.log (f M) - Real.log (g M) + 1) -
            ((phatXY (x, y)).toReal * H y z) * (f M / g M) := fun y ↦ by ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hrhs]; ring
  refine (HasFDerivAt.fun_sum fun x _ ↦ HasFDerivAt.fun_sum fun z _ ↦ hterm x z).congr_fderiv ?_
  ext H
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, matrixFrobInnerCLM_apply, klSecondGradMatrix_apply, Finset.sum_mul]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]

/-- Fréchet derivative of `dcSecondTermMatrix` at any entrywise positive matrix `M` under
`Assump1 pXY` and `Assump2c pXY phatXY`. -/
theorem hasFDerivAt_dcSecondTermMatrix_of_pos [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    {M : Y → Z → ℝ} (hM : ∀ y z, 0 < M y z) :
    HasFDerivAt (dcSecondTermMatrix pXY phatXY)
      (matrixFrobInnerCLM (klSecondGradMatrix pXY phatXY (Matrix.of M))) M :=
  hasFDerivAt_dcSecondTermMatrix pXY phatXY (posDenom_of_pos_entries h1 h2c hM)

/-- Gradient of `dcSecondTermMatrix` on `EuclideanSpace ℝ (Y × Z)` at any positive-denominator
point. -/
theorem hasGradientAt_dcSecondTermMatrix [Fintype X] [Fintype Y] [Fintype Z]
    (pXY phatXY : PMF (X × Y)) {M : EuclideanSpace ℝ (Y × Z)}
    (hpos : ∀ x z, 0 < (jointMatrix pXY * Matrix.of (fun y z ↦ M (y, z))) x z ∧
      0 < (jointMatrix phatXY * Matrix.of (fun y z ↦ M (y, z))) x z) :
    HasGradientAt (fun N : EuclideanSpace ℝ (Y × Z) ↦
        dcSecondTermMatrix pXY phatXY (fun y z ↦ N (y, z)))
      (WithLp.toLp 2 fun yz : Y × Z ↦
        klSecondGradMatrix pXY phatXY (Matrix.of (fun y z ↦ M (y, z))) yz.1 yz.2) M := by
  let L : EuclideanSpace ℝ (Y × Z) →L[ℝ] (Y → Z → ℝ) :=
    { toFun := fun N y z ↦ N (y, z)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun y ↦ continuous_pi fun z ↦
        PiLp.continuous_apply 2 (fun _ : Y × Z ↦ ℝ) (y, z) }
  have hcomp := (hasFDerivAt_dcSecondTermMatrix pXY phatXY hpos).comp M L.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext H
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixFrobInnerCLM_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ mul_comm _ _

end SecondTermGradient

/-! ### CCCP surrogate, majorization, monotonic descent, and stopping rule -/

section CCCPAlgorithm

variable {X Y Z : Type*}

/-- Euclidean matrix embedding `EuclideanSpace ℝ (Y × Z)` of a discrete channel `m`. -/
def channelEuclidean (m : DiscreteChannel Y Z) :
    EuclideanSpace ℝ (Y × Z) :=
  WithLp.toLp 2 fun yz : Y × Z ↦ (m yz.1 yz.2).toReal

/-- Definitional unfolding of `channelEuclidean`. -/
lemma channelEuclidean_def (m : DiscreteChannel Y Z) :
    channelEuclidean m = WithLp.toLp 2 fun yz : Y × Z ↦ (m yz.1 yz.2).toReal := rfl

/-- Coordinate evaluation of `channelEuclidean m` at `(y, z)`. -/
@[simp, grind =]
theorem channelEuclidean_apply (m : DiscreteChannel Y Z) (yz : Y × Z) :
    channelEuclidean m yz = (m yz.1 yz.2).toReal := rfl

/-- Frobenius norm distance `‖M₁ - M₂‖_F` between two discrete channels `m₁, m₂`. -/
def frobeniusChannelDist [Fintype Y] [Fintype Z] (m₁ m₂ : DiscreteChannel Y Z) : ℝ :=
  ‖channelEuclidean m₁ - channelEuclidean m₂‖

/-- Definitional unfolding of `frobeniusChannelDist`. -/
lemma frobeniusChannelDist_def [Fintype Y] [Fintype Z] (m₁ m₂ : DiscreteChannel Y Z) :
    frobeniusChannelDist m₁ m₂ = ‖channelEuclidean m₁ - channelEuclidean m₂‖ := rfl

/-- Squared Frobenius channel distance equals the sum of squared entrywise differences. -/
theorem frobeniusChannelDist_sq_eq_sum [Fintype Y] [Fintype Z] (m₁ m₂ : DiscreteChannel Y Z) :
    frobeniusChannelDist m₁ m₂ ^ 2 =
      ∑ y : Y, ∑ z : Z, ((m₁ y z).toReal - (m₂ y z).toReal) ^ 2 := by
  rw [frobeniusChannelDist_def, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

/-- `frobeniusChannelDist m m = 0`. -/
@[simp, grind =]
theorem frobeniusChannelDist_self [Fintype Y] [Fintype Z] (m : DiscreteChannel Y Z) :
    frobeniusChannelDist m m = 0 := by
  simp [frobeniusChannelDist_def]

/-- Symmetry of `frobeniusChannelDist`. -/
theorem frobeniusChannelDist_comm [Fintype Y] [Fintype Z] (m₁ m₂ : DiscreteChannel Y Z) :
    frobeniusChannelDist m₁ m₂ = frobeniusChannelDist m₂ m₁ := by
  simp [frobeniusChannelDist_def, norm_sub_rev]

/-- Nonnegativity of `frobeniusChannelDist`. -/
theorem frobeniusChannelDist_nonneg [Fintype Y] [Fintype Z] (m₁ m₂ : DiscreteChannel Y Z) :
    0 ≤ frobeniusChannelDist m₁ m₂ := norm_nonneg _

/-- Triangle inequality for `frobeniusChannelDist`. -/
theorem frobeniusChannelDist_triangle [Fintype Y] [Fintype Z] (m₁ m₂ m₃ : DiscreteChannel Y Z) :
    frobeniusChannelDist m₁ m₃ ≤ frobeniusChannelDist m₁ m₂ + frobeniusChannelDist m₂ m₃ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Identity of indiscernibles for `frobeniusChannelDist`. -/
@[simp, grind =]
theorem frobeniusChannelDist_eq_zero_iff [Fintype Y] [Fintype Z] {m₁ m₂ : DiscreteChannel Y Z} :
    frobeniusChannelDist m₁ m₂ = 0 ↔ m₁ = m₂ := by
  rw [frobeniusChannelDist_def, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ funext fun y ↦ PMF.ext fun z ↦ ?_, fun h ↦ by subst h; rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' ((m₁ y).apply_ne_top z) ((m₂ y).apply_ne_top z)).1
    (by simpa using congrArg (fun v ↦ v (y, z)) h)

/-- Convex majorant surrogate obtained by linearizing `dcSecondTerm` at `mk`. -/
def cccpSurrogate [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (mk m : DiscreteChannel Y Z) : ℝ :=
  dcFirstTerm pXY phatXY m -
    (dcSecondTerm pXY phatXY mk + ∑ y : Y, ∑ z : Z,
      klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * ((m y z).toReal - (mk y z).toReal))

/-- Definitional unfolding of `cccpSurrogate`. -/
lemma cccpSurrogate_def [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (mk m : DiscreteChannel Y Z) :
    cccpSurrogate pXY phatXY mk m = dcFirstTerm pXY phatXY m -
      (dcSecondTerm pXY phatXY mk + ∑ y : Y, ∑ z : Z,
        klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
          ((m y z).toReal - (mk y z).toReal)) :=
  rfl

/-- Convexity of the CCCP surrogate `m ↦ cccpSurrogate pXY phatXY mk m` under channel mixtures. -/
theorem cccpSurrogate_convex_channelMix [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h2c : Assump2c pXY phatXY)
    (mk : DiscreteChannel Y Z) {a b : ℝ≥0} (hab : a + b = 1) (m₁ m₂ : DiscreteChannel Y Z) :
    cccpSurrogate pXY phatXY mk (channelMix hab m₁ m₂) ≤
      (a : ℝ) * cccpSurrogate pXY phatXY mk m₁ + (b : ℝ) * cccpSurrogate pXY phatXY mk m₂ := by
  have hdc := dcFirstTerm_convex_channelMix h2c hab m₁ m₂
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hlin : ∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
      ((channelMix hab m₁ m₂ y z).toReal - (mk y z).toReal) =
      (a : ℝ) * (∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
        ((m₁ y z).toReal - (mk y z).toReal)) +
      (b : ℝ) * (∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
        ((m₂ y z).toReal - (mk y z).toReal)) := by
    have hmix : ∀ y z, (channelMix hab m₁ m₂ y z).toReal - (mk y z).toReal =
        (a : ℝ) * ((m₁ y z).toReal - (mk y z).toReal) +
          (b : ℝ) * ((m₂ y z).toReal - (mk y z).toReal) := fun y z ↦ by
      rw [channelMix_apply, PMF.mix_apply,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₁ y).apply_ne_top z))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₂ y).apply_ne_top z)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      linear_combination (mk y z).toReal * hab_r
    simp_rw [hmix, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  rw [cccpSurrogate_def, cccpSurrogate_def, cccpSurrogate_def, hlin]
  linear_combination hdc + dcSecondTerm pXY phatXY mk * hab_r

/-- Exact tangency equality `adLeakageReal pXY phatXY mk = cccpSurrogate pXY phatXY mk mk`. -/
theorem adLeakageReal_eq_cccpSurrogate_self [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    (mk : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY mk = cccpSurrogate pXY phatXY mk mk := by
  rw [adLeakageReal_eq_dc_sub h1 h2c, cccpSurrogate_def]; simp

/-- Majorization of `adLeakageReal` by `cccpSurrogate` at any base channel `mk` with positive
joint denominators. -/
theorem adLeakageReal_le_cccpSurrogate_of_posDenom [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    {mk : DiscreteChannel Y Z}
    (hpos : ∀ x z, 0 < (jointMatrix pXY * channelMatrix mk) x z ∧
      0 < (jointMatrix phatXY * channelMatrix mk) x z)
    (m : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY m ≤ cccpSurrogate pXY phatXY mk m := by
  rw [adLeakageReal_eq_dc_sub h1 h2c, cccpSurrogate_def, dcSecondTerm_eq_sum h2c,
    dcSecondTerm_eq_sum h2c]
  suffices htan :
      ∑ x : X, ∑ z : Z, (jointXZ pXY mk (x, z)).toReal *
          Real.log ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal) +
        ∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
          ((m y z).toReal - (mk y z).toReal) ≤
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        Real.log ((jointXZ pXY m (x, z)).toReal / (jointXZ phatXY m (x, z)).toReal) by
    linarith
  have hgrad_eq :
      ∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
          ((m y z).toReal - (mk y z).toReal) =
      ∑ x : X, ∑ z : Z,
        (((jointXZ pXY m (x, z)).toReal - (jointXZ pXY mk (x, z)).toReal) *
          (Real.log ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal) + 1) -
        ((jointXZ phatXY m (x, z)).toReal - (jointXZ phatXY mk (x, z)).toReal) *
          ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal)) := by
    simp_rw [klSecondGradMatrix_apply, klSecondMatrixW_apply, jointMatrix_mul_channelMatrix,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    have hterm : ∀ y : Y,
        ((pXY (x, y)).toReal *
          (Real.log ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal) + 1) -
          (phatXY (x, y)).toReal *
            ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal)) *
          ((m y z).toReal - (mk y z).toReal) =
        ((pXY (x, y)).toReal * ((m y z).toReal - (mk y z).toReal)) *
          (Real.log ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal) + 1) -
          ((phatXY (x, y)).toReal * ((m y z).toReal - (mk y z).toReal)) *
            ((jointXZ pXY mk (x, z)).toReal / (jointXZ phatXY mk (x, z)).toReal) := fun y ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hdiff (q : PMF (X × Y)) :
        ∑ y : Y, (q (x, y)).toReal * ((m y z).toReal - (mk y z).toReal) =
          (jointXZ q m (x, z)).toReal - (jointXZ q mk (x, z)).toReal := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, toReal_jointXZ_apply]
    rw [hdiff pXY, hdiff phatXY]
  rw [hgrad_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have h1' := (hpos x z).1; have h2' := (hpos x z).2
  rw [jointMatrix_mul_channelMatrix] at h1' h2'
  have hle := mul_log_div_tangent_le h1' h2' (ENNReal.toReal_nonneg (a := jointXZ pXY m (x, z)))
    (ENNReal.toReal_nonneg (a := jointXZ phatXY m (x, z))) fun hq0 ↦ by
      have hqm0 : jointXZ phatXY m (x, z) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 hq0 |>.resolve_right
          ((jointXZ phatXY m).apply_ne_top (x, z))
      by_contra hp
      exact (jointXZ_ne_zero_implies_assump2 h2c m fun h ↦ hp (by simp [h])).1 hqm0
  linarith

/-- Majorization of `adLeakageReal` by `cccpSurrogate` when `mk` has strictly positive entries. -/
theorem adLeakageReal_le_cccpSurrogate [Fintype X] [Fintype Y] [Fintype Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    {mk : DiscreteChannel Y Z} (hmk : ∀ y z, 0 < (mk y z).toReal) (m : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY m ≤ cccpSurrogate pXY phatXY mk m := by
  refine adLeakageReal_le_cccpSurrogate_of_posDenom h1 h2c ?_ m
  simpa only [show Matrix.of (fun y z ↦ channelMatrix mk y z) = channelMatrix mk by ext y z; rfl]
    using posDenom_of_pos_entries h1 h2c (M := fun y z ↦ channelMatrix mk y z) hmk

/-- Monotonic descent for any feasible minimizer of the CCCP linearized subproblem. -/
theorem cccp_step_descent [Fintype X] [Fintype Y] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) {d : Y → Z → ℝ} {δ : ℝ}
    {mk mNext : DiscreteChannel Y Z}
    (hpos : ∀ x z, 0 < (jointMatrix pXY * channelMatrix mk) x z ∧
      0 < (jointMatrix phatXY * channelMatrix mk) x z)
    (hfeas_k : IsFeasibleMapping pXY d δ mk)
    (hmin : ∀ m, IsFeasibleMapping pXY d δ m →
      dcFirstTerm pXY phatXY mNext - ∑ y : Y, ∑ z : Z,
        klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (mNext y z).toReal ≤
      dcFirstTerm pXY phatXY m - ∑ y : Y, ∑ z : Z,
        klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (m y z).toReal) :
    adLeakageReal pXY phatXY mNext ≤ adLeakageReal pXY phatXY mk := by
  have hsurr : cccpSurrogate pXY phatXY mk mNext ≤ cccpSurrogate pXY phatXY mk mk := by
    have hm := hmin mk hfeas_k
    have hsub : ∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
        ((mNext y z).toReal - (mk y z).toReal) =
        (∑ y : Y, ∑ z : Z,
          klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (mNext y z).toReal) -
        (∑ y : Y, ∑ z : Z,
          klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (mk y z).toReal) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    simp only [cccpSurrogate_def, sub_self, mul_zero, Finset.sum_const_zero, add_zero, hsub]
    linarith
  calc adLeakageReal pXY phatXY mNext
      ≤ cccpSurrogate pXY phatXY mk mNext :=
        adLeakageReal_le_cccpSurrogate_of_posDenom h1 h2c hpos mNext
    _ ≤ cccpSurrogate pXY phatXY mk mk := hsurr
    _ = adLeakageReal pXY phatXY mk := (adLeakageReal_eq_cccpSurrogate_self h1 h2c mk).symm

/-- Existence of a feasible minimizer for each CCCP subproblem, proved by compactness of the
feasible simplex row polytope and continuity of the convex surrogate objective. -/
theorem exists_cccpStep [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (mk : DiscreteChannel Y Z) :
    ∃ mNext : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ mNext ∧
      ∀ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m →
        dcFirstTerm pXY phatXY mNext - ∑ y : Y, ∑ z : Z,
          klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (mNext y z).toReal ≤
        dcFirstTerm pXY phatXY m - ∑ y : Y, ∑ z : Z,
          klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (m y z).toReal := by
  classical
  have h2ab := assump2c_implies_assump2a_and_assump2b h1 h2c
  let C : Set (Y → Z → ℝ) :=
    {M : Y → Z → ℝ | IsSimplexRowMatrix M ∧
      ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z ≤ δ}
  have heval_cont : ∀ y z, Continuous (fun M : Y → Z → ℝ ↦ M y z) := fun y z ↦
    (continuous_apply z).comp (continuous_apply y)
  have hC_closed : IsClosed C := by
    have h1c : IsClosed (⋂ y : Y, ⋂ z : Z, {M : Y → Z → ℝ | 0 ≤ M y z}) :=
      isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
        isClosed_le continuous_const (heval_cont y z)
    have h2' : IsClosed (⋂ y : Y, {M : Y → Z → ℝ | ∑ z : Z, M y z = 1}) :=
      isClosed_iInter fun y ↦ isClosed_eq
        (continuous_finsetSum Finset.univ fun z _ ↦ heval_cont y z) continuous_const
    have h3c : IsClosed {M : Y → Z → ℝ |
        ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z ≤ δ} :=
      isClosed_le (continuous_finsetSum Finset.univ fun y _ ↦
        continuous_finsetSum Finset.univ fun z _ ↦
          (continuous_const.mul (heval_cont y z)).mul continuous_const) continuous_const
    have heq : C = ((⋂ y : Y, ⋂ z : Z, {M : Y → Z → ℝ | 0 ≤ M y z}) ∩
        (⋂ y : Y, {M : Y → Z → ℝ | ∑ z : Z, M y z = 1})) ∩
        {M : Y → Z → ℝ | ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * M y z * d y z ≤ δ} := by
      ext M; simp [C, isSimplexRowMatrix_def, and_assoc]
    rw [heq]; exact (h1c.inter h2').inter h3c
  have hC_comp : IsCompact C := isCompact_Icc.of_isClosed_subset hC_closed fun M ⟨hsim, _⟩ ↦
    ⟨hsim.1, fun y z ↦
      (Finset.single_le_sum (fun z' _ ↦ hsim.1 y z') (Finset.mem_univ z)).trans_eq (hsim.2 y)⟩
  obtain ⟨m₀, hm₀⟩ := hfeas
  have hC_ne : C.Nonempty := ⟨fun y z ↦ channelMatrix m₀ y z,
    isSimplexRowMatrix_channelMatrix m₀, by simpa [isFeasibleMapping_def, expectedDistortion_def]
      using hm₀⟩
  let Φ : (Y → Z → ℝ) → ℝ := fun M ↦ dcFirstTermMatrix pXY phatXY M -
    ∑ y : Y, ∑ z : Z, klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * M y z
  have hΦ_cont : ContinuousOn Φ C := by
    let eHomeo : (Y → Z → ℝ) ≃ₜ (Y × Z → ℝ) :=
      { toFun := Function.uncurry, invFun := Function.curry
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_pi fun ⟨y, z⟩ ↦ heval_cont y z
        continuous_invFun := continuous_pi fun y ↦ continuous_pi fun z ↦ continuous_apply (y, z) }
    have he : ∀ (M : Y → Z → ℝ) (y : Y) (z' : Z), eHomeo M (y, z') = M y z' := fun _ _ _ ↦ rfl
    have hsub : eHomeo '' C ⊆ {t : Y × Z → ℝ | ∀ yz, 0 ≤ t yz} := by
      rintro t ⟨M, hM, rfl⟩ ⟨y, z'⟩; exact hM.1.1 y z'
    have hterm_cont : ∀ (x : X) (z : Z),
        ContinuousOn (fun M : Y → Z → ℝ ↦ (jointMatrix pXY * Matrix.of M) x z *
          Real.log ((jointMatrix pXY * Matrix.of M) x z /
            ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z))) C := by
      intro x z
      let α : Y × Z → ℝ := fun yz ↦ if yz.2 = z then (pXY (x, yz.1)).toReal else 0
      let β₂ : Y × Z → ℝ := fun yz ↦
        if yz.2 = z then (margX phatXY x).toReal * (margY phatXY yz.1).toReal else 0
      have hc₁ := (continuousOn_linear_mul_log_nonneg α α
        (fun ⟨y, z'⟩ ↦ by dsimp [α]; split_ifs <;> positivity)
        (fun ⟨y, z'⟩ ↦ by dsimp [α]; split_ifs <;> positivity)
        (fun _ h ↦ h)).comp eHomeo.continuous.continuousOn (fun M hM ↦ hsub ⟨M, hM, rfl⟩)
      have hc₂ := (continuousOn_linear_mul_log_nonneg α β₂
        (fun ⟨y, z'⟩ ↦ by dsimp [α]; split_ifs <;> positivity)
        (fun ⟨y, z'⟩ ↦ by dsimp [β₂]; split_ifs <;> positivity)
        (fun ⟨y, z'⟩ h ↦ by
          dsimp [α, β₂] at h ⊢; split_ifs at h ⊢ with hz'
          · exact mul_pos ((assump2b_iff phatXY).1 h2ab.2 x) ((assump2a_iff phatXY).1 h2ab.1 y)
          · exact False.elim (lt_irrefl (0 : ℝ) h))).comp eHomeo.continuous.continuousOn
          (fun M hM ↦ hsub ⟨M, hM, rfl⟩)
      refine (hc₁.sub hc₂).congr fun M hM ↦ ?_
      have hsumA : ∑ yz : Y × Z, α yz * eHomeo M yz = (jointMatrix pXY * Matrix.of M) x z := by
        rw [Fintype.sum_prod_type, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single z]
        · simp only [α, he, ↓reduceIte]; rfl
        · intro z' _ hz'; simp [α, hz']
        · intro hz; exact absurd (Finset.mem_univ z) hz
      have hsumB₂ : ∑ yz : Y × Z, β₂ yz * eHomeo M yz =
          (margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single z]
        · simp only [β₂, he, ↓reduceIte]; ring
        · intro z' _ hz'; simp [β₂, hz']
        · intro hz; exact absurd (Finset.mem_univ z) hz
      change (jointMatrix pXY * Matrix.of M) x z * Real.log ((jointMatrix pXY * Matrix.of M) x z /
          ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z)) =
        (∑ yz : Y × Z, α yz * eHomeo M yz) * Real.log (∑ yz : Y × Z, α yz * eHomeo M yz) -
          (∑ yz : Y × Z, α yz * eHomeo M yz) * Real.log (∑ yz : Y × Z, β₂ yz * eHomeo M yz)
      rw [hsumA, hsumB₂]
      have hA_nn : 0 ≤ (jointMatrix pXY * Matrix.of M) x z := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM.1.1 y z)
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · rw [← hA0, zero_mul, zero_mul, zero_mul, sub_zero]
      · have hA_sum_pos : 0 < ∑ y : Y, (pXY (x, y)).toReal * M y z := by
          simpa only [Matrix.mul_apply, jointMatrix_apply, Matrix.of_apply] using hA_pos
        obtain ⟨y, _, hy⟩ := exists_pos_of_sum_pos hA_sum_pos
        have hB_pos : 0 < (margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z :=
          mul_pos ((assump2b_iff phatXY).1 h2ab.2 x) <| lt_of_lt_of_le
            (mul_pos ((assump2a_iff phatXY).1 h2ab.1 y)
              (pos_of_mul_pos_right hy ENNReal.toReal_nonneg))
            (Finset.single_le_sum (fun y' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hM.1.1 y' z))
              (Finset.mem_univ y))
        rw [Real.log_div hA_pos.ne' hB_pos.ne', mul_sub]
    have hdc_cont : ContinuousOn (dcFirstTermMatrix pXY phatXY) C := by
      rw [show dcFirstTermMatrix pXY phatXY = fun M ↦ ∑ x : X, ∑ z : Z,
          (jointMatrix pXY * Matrix.of M) x z * Real.log ((jointMatrix pXY * Matrix.of M) x z /
            ((margX phatXY x).toReal * ∑ y : Y, (margY phatXY y).toReal * M y z)) from
        funext (dcFirstTermMatrix_def pXY phatXY)]
      exact continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun z _ ↦ hterm_cont x z
    exact hdc_cont.sub (Continuous.continuousOn (continuous_finsetSum _ fun y _ ↦
      continuous_finsetSum _ fun z _ ↦ continuous_const.mul (heval_cont y z)))
  obtain ⟨Mstar, hMstar_mem, hMstar_min⟩ := hC_comp.exists_isMinOn hC_ne hΦ_cont
  let mNext := channelOfMatrix Mstar hMstar_mem.1
  have hmNext_eq : ∀ y z, (mNext y z).toReal = Mstar y z :=
    toReal_channelOfMatrix_apply Mstar hMstar_mem.1
  have hmNext_feas : IsFeasibleMapping pXY d δ mNext := by
    rw [isFeasibleMapping_def, expectedDistortion_def]
    simp_rw [hmNext_eq]; exact hMstar_mem.2
  refine ⟨mNext, hmNext_feas, fun m hm ↦ ?_⟩
  have hle := hMstar_min ⟨isSimplexRowMatrix_channelMatrix m, by
    simpa [isFeasibleMapping_def, expectedDistortion_def] using hm⟩
  have hmNext_mat : (fun y z ↦ (mNext y z).toReal) = Mstar := funext₂ hmNext_eq
  dsimp only [Φ] at hle
  rw [← dcFirstTermMatrix_channelMatrix h2c mNext, ← dcFirstTermMatrix_channelMatrix h2c m,
    hmNext_mat]
  simp_rw [← hmNext_eq, channelMatrix_apply] at hle
  exact hle

/-- One CCCP subproblem minimization step chosen from `exists_cccpStep`. -/
def cccpStep [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (mk : DiscreteChannel Y Z) : DiscreteChannel Y Z :=
  Classical.choose (exists_cccpStep pXY phatXY h1 h2c d δ hfeas mk)

/-- Feasibility of `cccpStep`. -/
theorem cccpStep_isFeasible [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (mk : DiscreteChannel Y Z) :
    IsFeasibleMapping pXY d δ (cccpStep pXY phatXY h1 h2c d δ hfeas mk) :=
  (Classical.choose_spec (exists_cccpStep pXY phatXY h1 h2c d δ hfeas mk)).1

/-- Optimality of `cccpStep` over the feasible set. -/
theorem cccpStep_isMinOn [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (mk m : DiscreteChannel Y Z) (hm : IsFeasibleMapping pXY d δ m) :
    dcFirstTerm pXY phatXY (cccpStep pXY phatXY h1 h2c d δ hfeas mk) - ∑ y : Y, ∑ z : Z,
      klSecondGradMatrix pXY phatXY (channelMatrix mk) y z *
        ((cccpStep pXY phatXY h1 h2c d δ hfeas mk) y z).toReal ≤
    dcFirstTerm pXY phatXY m - ∑ y : Y, ∑ z : Z,
      klSecondGradMatrix pXY phatXY (channelMatrix mk) y z * (m y z).toReal :=
  (Classical.choose_spec (exists_cccpStep pXY phatXY h1 h2c d δ hfeas mk)).2 m hm

/-- Single-step monotonic descent of `cccpStep` when `mk` is feasible and lies in the
positive-denominator locus. -/
theorem cccpStep_descent [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (mk : DiscreteChannel Y Z)
    (hpos : ∀ x z, 0 < (jointMatrix pXY * channelMatrix mk) x z ∧
      0 < (jointMatrix phatXY * channelMatrix mk) x z)
    (hmk : IsFeasibleMapping pXY d δ mk) :
    adLeakageReal pXY phatXY (cccpStep pXY phatXY h1 h2c d δ hfeas mk) ≤
      adLeakageReal pXY phatXY mk :=
  cccp_step_descent h1 h2c hpos hmk (cccpStep_isMinOn pXY phatXY h1 h2c d δ hfeas mk)

/-- Recursive CCCP iteration loop with Frobenius convergence tolerance `ε` and iteration bound
`maxIter`. -/
def cccpLoop [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter : ℕ) : ℕ → DiscreteChannel Y Z → DiscreteChannel Y Z
  | k, mk =>
    let mNext := cccpStep pXY phatXY h1 h2c d δ hfeas mk
    if frobeniusChannelDist mNext mk ≤ ε ∨ maxIter < k then mNext
    else cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter (k + 1) mNext
termination_by k _ => maxIter + 1 - k
decreasing_by
  rename_i hcond
  simp only [not_or, not_le, not_lt] at hcond
  omega

/-- Full CCCP algorithm starting from `m₀` at iteration index `k = 0`. -/
def cccpRun [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter : ℕ) (m₀ : DiscreteChannel Y Z) : DiscreteChannel Y Z :=
  cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter 0 m₀

/-- Definitional unfolding of `cccpRun`. -/
lemma cccpRun_def [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter : ℕ) (m₀ : DiscreteChannel Y Z) :
    cccpRun pXY phatXY h1 h2c d δ hfeas ε maxIter m₀ =
      cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter 0 m₀ := rfl

/-- Feasibility of the output of `cccpLoop` for any initial channel. -/
theorem cccpLoop_isFeasible [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter k : ℕ) (mk : DiscreteChannel Y Z) :
    IsFeasibleMapping pXY d δ (cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter k mk) := by
  fun_induction cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter k mk with
  | case1 k mk mNext hcond => exact cccpStep_isFeasible pXY phatXY h1 h2c d δ hfeas mk
  | case2 k mk mNext hcond ih => exact ih

/-- Feasibility of the output of `cccpRun`. -/
theorem cccpRun_isFeasible [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter : ℕ) (m₀ : DiscreteChannel Y Z) :
    IsFeasibleMapping pXY d δ (cccpRun pXY phatXY h1 h2c d δ hfeas ε maxIter m₀) :=
  cccpLoop_isFeasible pXY phatXY h1 h2c d δ hfeas ε maxIter 0 m₀

/-- Trajectory invariant asserting that every iterate `mk` visited by `cccpLoop` from `(k, mk)`
up to termination lies in the positive-denominator locus. -/
def CCCPVisitedPosDenom [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter : ℕ) : ℕ → DiscreteChannel Y Z → Prop
  | k, mk =>
    (∀ x z, 0 < (jointMatrix pXY * channelMatrix mk) x z ∧
      0 < (jointMatrix phatXY * channelMatrix mk) x z) ∧
      let mNext := cccpStep pXY phatXY h1 h2c d δ hfeas mk
      (¬(frobeniusChannelDist mNext mk ≤ ε ∨ maxIter < k) →
        CCCPVisitedPosDenom pXY phatXY h1 h2c d δ hfeas ε maxIter (k + 1) mNext)
termination_by k _ => maxIter + 1 - k
decreasing_by
  rename_i hcond
  simp only [not_or, not_le, not_lt] at hcond
  omega

/-- Any channel invariant `P` holding at `mk`, preserved by `cccpStep`, and contained in the
positive-denominator locus implies `CCCPVisitedPosDenom` for all `(ε, maxIter)`. -/
theorem cccpVisitedPosDenom_of_invariant [Fintype X] [Fintype Y] [Fintype Z]
    (pXY phatXY : PMF (X × Y)) (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    (d : Y → Z → ℝ) (δ : ℝ) (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter k : ℕ) (mk : DiscreteChannel Y Z)
    (P : DiscreteChannel Y Z → Prop) (hP_k : P mk)
    (hP_step : ∀ m, P m → P (cccpStep pXY phatXY h1 h2c d δ hfeas m))
    (hP_pos : ∀ m, P m → ∀ x z, 0 < (jointMatrix pXY * channelMatrix m) x z ∧
      0 < (jointMatrix phatXY * channelMatrix m) x z) :
    CCCPVisitedPosDenom pXY phatXY h1 h2c d δ hfeas ε maxIter k mk := by
  have aux : ∀ n k mk, maxIter + 1 - k ≤ n → P mk →
      CCCPVisitedPosDenom pXY phatXY h1 h2c d δ hfeas ε maxIter k mk := by
    intro n
    induction n with
    | zero =>
      intro k mk hn hP
      rw [CCCPVisitedPosDenom]
      refine ⟨hP_pos mk hP, fun hcond ↦ ?_⟩
      simp only [not_or, not_le, not_lt] at hcond
      omega
    | succ n ih =>
      intro k mk hn hP
      rw [CCCPVisitedPosDenom]
      refine ⟨hP_pos mk hP, fun hcond ↦ ?_⟩
      simp only [not_or, not_le, not_lt] at hcond
      exact ih (k + 1) _ (by omega) (hP_step mk hP)
  exact aux (maxIter + 1 - k) k mk le_rfl hP_k

/-- Monotonic descent along `cccpLoop` whenever every iterate visited before termination satisfies
`CCCPVisitedPosDenom`. -/
theorem cccpLoop_descent_of_pos [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter k : ℕ) (mk : DiscreteChannel Y Z)
    (hvis : CCCPVisitedPosDenom pXY phatXY h1 h2c d δ hfeas ε maxIter k mk)
    (hmk : IsFeasibleMapping pXY d δ mk) :
    adLeakageReal pXY phatXY (cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter k mk) ≤
      adLeakageReal pXY phatXY mk := by
  fun_induction cccpLoop pXY phatXY h1 h2c d δ hfeas ε maxIter k mk with
  | case1 k mk mNext hcond =>
    rw [CCCPVisitedPosDenom] at hvis
    exact cccpStep_descent pXY phatXY h1 h2c d δ hfeas mk hvis.1 hmk
  | case2 k mk mNext hcond ih =>
    rw [CCCPVisitedPosDenom] at hvis
    have hmNext_feas := cccpStep_isFeasible pXY phatXY h1 h2c d δ hfeas mk
    have hmNext_desc := cccpStep_descent pXY phatXY h1 h2c d δ hfeas mk hvis.1 hmk
    exact (ih (hvis.2 hcond) hmNext_feas).trans hmNext_desc

/-- Monotonic descent along `cccpRun` from a feasible initial mapping `m₀` whenever the visited
CCCP trajectory satisfies `CCCPVisitedPosDenom`. -/
theorem cccpRun_descent_of_pos [Fintype X] [Fintype Y] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) (d : Y → Z → ℝ) (δ : ℝ)
    (hfeas : ∃ m : DiscreteChannel Y Z, IsFeasibleMapping pXY d δ m)
    (ε : ℝ) (maxIter : ℕ) (m₀ : DiscreteChannel Y Z)
    (hvis : CCCPVisitedPosDenom pXY phatXY h1 h2c d δ hfeas ε maxIter 0 m₀)
    (hm₀ : IsFeasibleMapping pXY d δ m₀) :
    adLeakageReal pXY phatXY (cccpRun pXY phatXY h1 h2c d δ hfeas ε maxIter m₀) ≤
      adLeakageReal pXY phatXY m₀ :=
  cccpLoop_descent_of_pos pXY phatXY h1 h2c d δ hfeas ε maxIter 0 m₀ hvis hm₀

private def cccpWitnessPCounts : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 4 | (0, 1) => 1
  | (1, 0) => 1 | (1, 1) => 4

private def cccpWitnessPhatCounts : Fin 2 × Fin 2 → ℕ
  | (0, 0) => 3 | (0, 1) => 4
  | (1, 0) => 2 | (1, 1) => 1

/-- Concrete `Fin 2 × Fin 2` witness (with Hamming distortion and `δ = 1 / 4`) where `Assump1`,
`Assump2c`, feasibility of `m₀`, and `CCCPVisitedPosDenom` hold jointly for every `(ε, maxIter)`,
establishing non-vacuity of `cccpRun_descent_of_pos`. -/
theorem witness_cccpRun_descent :
    ∃ (pXY phatXY : PMF (Fin 2 × Fin 2)) (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
      (d : Fin 2 → Fin 2 → ℝ) (δ : ℝ)
      (hfeas : ∃ m : DiscreteChannel (Fin 2) (Fin 2), IsFeasibleMapping pXY d δ m)
      (m₀ : DiscreteChannel (Fin 2) (Fin 2)),
      IsFeasibleMapping pXY d δ m₀ ∧
        ∀ (ε : ℝ) (maxIter : ℕ),
          CCCPVisitedPosDenom pXY phatXY h1 h2c d δ hfeas ε maxIter 0 m₀ ∧
            adLeakageReal pXY phatXY (cccpRun pXY phatXY h1 h2c d δ hfeas ε maxIter m₀) ≤
              adLeakageReal pXY phatXY m₀ := by
  classical
  let pXY : PMF (Fin 2 × Fin 2) := pmfOfCounts cccpWitnessPCounts (by decide)
  let phatXY : PMF (Fin 2 × Fin 2) := pmfOfCounts cccpWitnessPhatCounts (by decide)
  have hp : ∀ x y, (pXY (x, y)).toReal = (cccpWitnessPCounts (x, y) : ℝ) / 10 := fun x y ↦ by
    rw [toReal_pmfOfCounts_apply, show (∑ b, cccpWitnessPCounts b) = 10 by decide]
    norm_num
  have hph : ∀ x y, (phatXY (x, y)).toReal = (cccpWitnessPhatCounts (x, y) : ℝ) / 10 :=
    fun x y ↦ by
      rw [toReal_pmfOfCounts_apply, show (∑ b, cccpWitnessPhatCounts b) = 10 by decide]
      norm_num
  have h1 : Assump1 pXY := by
    rw [assump1_iff]
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [toReal_margX_apply]
      fin_cases x <;> simp [Fin.sum_univ_two, hp, cccpWitnessPCounts] <;> norm_num
    · rw [toReal_margY_apply]
      fin_cases y <;> simp [Fin.sum_univ_two, hp, cccpWitnessPCounts] <;> norm_num
  have h2c : Assump2c pXY phatXY := by
    rw [assump2c_iff]; intro x y _
    fin_cases x <;> fin_cases y <;> norm_num [hph, cccpWitnessPhatCounts]
  let d : Fin 2 → Fin 2 → ℝ := fun y z ↦ if y = z then 0 else 1
  have hd : IsValidDistortion (Equiv.refl (Fin 2)).toEmbedding d :=
    ⟨fun y z ↦ by dsimp [d]; split_ifs <;> norm_num, fun y ↦ by simp [d]⟩
  let m₀ : DiscreteChannel (Fin 2) (Fin 2) := identityChannel (Equiv.refl (Fin 2)).toEmbedding
  have hm₀ : IsFeasibleMapping pXY d (1 / 4) m₀ :=
    identityChannel_isFeasible pXY hd (by norm_num)
  have hfeas : ∃ m, IsFeasibleMapping pXY d (1 / 4) m := ⟨m₀, hm₀⟩
  have hpos_feas : ∀ m, IsFeasibleMapping pXY d (1 / 4) m →
      ∀ x z, 0 < (jointMatrix pXY * channelMatrix m) x z ∧
        0 < (jointMatrix phatXY * channelMatrix m) x z := by
    intro m hm x z
    have hmy : ∀ y : Fin 2, (margY pXY y).toReal = 1 / 2 := fun y ↦ by
      rw [toReal_margY_apply, Fin.sum_univ_two]
      fin_cases y <;> norm_num [hp, cccpWitnessPCounts]
    rw [isFeasibleMapping_def, expectedDistortion_def, Fin.sum_univ_two] at hm
    simp only [Fin.sum_univ_two, hmy, d, Fin.isValue, ↓reduceIte, mul_zero, add_zero, zero_add,
      one_ne_zero, zero_ne_one, mul_one] at hm
    have hm01 : (m 0 1).toReal ≤ 1 / 2 := by
      have hnn : 0 ≤ 1 / 2 * (m 1 0).toReal := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      linarith
    have hm10 : (m 1 0).toReal ≤ 1 / 2 := by
      have hnn : 0 ≤ 1 / 2 * (m 0 1).toReal := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      linarith
    have hm00 : 1 / 2 ≤ (m 0 0).toReal := by
      have hs := (m 0).sum_toReal_eq_one
      rw [Fin.sum_univ_two] at hs; linarith
    have hm11 : 1 / 2 ≤ (m 1 1).toReal := by
      have hs := (m 1).sum_toReal_eq_one
      rw [Fin.sum_univ_two] at hs; linarith
    have hdiag : 0 < (m z z).toReal := by
      have hz : z = 0 ∨ z = 1 := by omega
      rcases hz with rfl | rfl <;> linarith
    have hpz : 0 < (pXY (x, z)).toReal := by
      fin_cases x <;> fin_cases z <;> norm_num [hp, cccpWitnessPCounts]
    have hphz : 0 < (phatXY (x, z)).toReal := by
      fin_cases x <;> fin_cases z <;> norm_num [hph, cccpWitnessPhatCounts]
    refine ⟨?_, ?_⟩ <;> rw [Matrix.mul_apply] <;> simp_rw [jointMatrix_apply, channelMatrix_apply]
    · exact lt_of_lt_of_le (mul_pos hpz hdiag)
        (Finset.single_le_sum (f := fun y ↦ (pXY (x, y)).toReal * (m y z).toReal)
          (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ z))
    · exact lt_of_lt_of_le (mul_pos hphz hdiag)
        (Finset.single_le_sum (f := fun y ↦ (phatXY (x, y)).toReal * (m y z).toReal)
          (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ z))
  refine ⟨pXY, phatXY, h1, h2c, d, 1 / 4, hfeas, m₀, hm₀, fun ε maxIter ↦ ?_⟩
  have hvis := cccpVisitedPosDenom_of_invariant pXY phatXY h1 h2c d (1 / 4) hfeas ε maxIter 0 m₀
    (IsFeasibleMapping pXY d (1 / 4)) hm₀ (fun _ _ ↦ cccpStep_isFeasible _ _ _ _ _ _ _ _)
    hpos_feas
  exact ⟨hvis, cccpRun_descent_of_pos pXY phatXY h1 h2c d (1 / 4) hfeas ε maxIter m₀ hvis hm₀⟩

end CCCPAlgorithm

end

end Papers.arxiv_2106_14643

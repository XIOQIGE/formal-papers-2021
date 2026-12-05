/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.AMSGradEGPointwise

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Tactic.Ring

/-!
# Measurability, Integrability, and Telescoping Helpers for AMSGrad Primal Blocks

Reusable measurability, integrability, batch-oracle, and finite-sum telescoping lemmas shared by
the primal-block engine (`AMSGradEGPrimal.lean`), `AMSGrad-EG` (`AMSGradEG.lean`), and
`AMSGrad-EG-DRD` (`AMSGradEGDRD.lean`).

## Main declarations

- `int_add`, `int_bdd`, `int_sum`, `integral_sum_finset`: compact integrability combinators.
- `sm_inv`, `sm_pow_two`, `sm_max`, `sm_const_mul`, `stronglyMeasurable_diagNormSq`,
  `stronglyMeasurable_diagMul`, `stronglyMeasurable_diagMul_inv`: filtration-safe measurability
  combinators avoiding ambient `MeasurableSpace` mismatches.
- `BatchOracleEval.ae_norm_V_le`, `lip_continuous`, `cross_zero_of_batchOracle`: batch-oracle
  almost-sure bounds and zero-mean cross inner products.
- `amsgrad_primal_mom_eq`, `amsgrad_primal_b2_int`, `amsgrad_primal_T1`, `amsgrad_primal_T2`,
  `amsgrad_primal_meas`: trajectory measurability and Appendix A telescoping integral bounds.
-/

open scoped InnerProductSpace MeasureTheory ProbabilityTheory BigOperators
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2109_14213

section StochasticHelpers

lemma int_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ :=
  hf.add hg

lemma int_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf_meas hC

lemma int_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact int_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int := int_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma sm_inv {Ω : Type*} {m₀ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₀] f) : StronglyMeasurable[m₀] (fun ω ↦ (f ω)⁻¹) :=
  hf.measurable.inv.stronglyMeasurable

lemma sm_pow_two {Ω : Type*} {m₀ : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₀] f) : StronglyMeasurable[m₀] (fun ω ↦ (f ω) ^ 2) :=
  (continuous_pow 2).comp_stronglyMeasurable hf

lemma sm_max {Ω : Type*} {m₀ : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m₀] f) (hg : StronglyMeasurable[m₀] g) :
    StronglyMeasurable[m₀] (fun ω ↦ max (f ω) (g ω)) :=
  continuous_sup.comp_stronglyMeasurable (hf.prodMk hg)

lemma sm_const_mul {Ω : Type*} {m₀ : MeasurableSpace Ω} (c : ℝ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₀] f) : StronglyMeasurable[m₀] (fun ω ↦ c * f ω) :=
  (continuous_const_mul c).comp_stronglyMeasurable hf

private lemma piLp_finset_sum_apply {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

lemma stronglyMeasurable_diagNormSq {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {w : Ω → Fin n → ℝ} (hw : ∀ i, StronglyMeasurable[m₀] (fun ω ↦ w ω i))
    {u : Ω → EuclideanSpace ℝ (Fin n)} (hu : StronglyMeasurable[m₀] u) :
    StronglyMeasurable[m₀] (fun ω ↦ diagNormSq (w ω) (u ω)) := by
  simp only [diagNormSq_apply]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hw i).mul ?_
  have hcoord : StronglyMeasurable[m₀] (fun ω ↦ u ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_stronglyMeasurable hu
  exact sm_pow_two hcoord

lemma stronglyMeasurable_diagMul {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {w : Ω → Fin n → ℝ} (hw : ∀ i, StronglyMeasurable[m₀] (fun ω ↦ w ω i))
    {u : Ω → EuclideanSpace ℝ (Fin n)} (hu : StronglyMeasurable[m₀] u) :
    StronglyMeasurable[m₀] (fun ω ↦ diagMul (w ω) (u ω)) := by
  have heq : (fun ω ↦ diagMul (w ω) (u ω)) =
      fun ω ↦ ∑ i : Fin n, (w ω i * u ω i) • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j
    rw [diagMul_apply, piLp_finset_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  have hcoord : StronglyMeasurable[m₀] (fun ω ↦ u ω i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_stronglyMeasurable hu
  exact ((hw i).mul hcoord).smul_const (EuclideanSpace.single i (1 : ℝ))

lemma stronglyMeasurable_diagMul_inv {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {w : Ω → Fin n → ℝ} (hw : ∀ i, StronglyMeasurable[m₀] (fun ω ↦ w ω i))
    {u : Ω → EuclideanSpace ℝ (Fin n)} (hu : StronglyMeasurable[m₀] u) :
    StronglyMeasurable[m₀] (fun ω ↦ diagMul (diagInv (w ω)) (u ω)) :=
  stronglyMeasurable_diagMul (fun i ↦ by simpa only [diagInv_apply] using sm_inv (hw i)) hu

/-- Almost-sure norm bound `‖V (z ω)‖ ≤ G` from unbiasedness `μ[g - V ∘ z | ℱ n] =ᵐ[μ] 0`
and uniform sample norm bound `∀ ω, ‖g ω‖ ≤ G`. -/
theorem BatchOracleEval.ae_norm_V_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} {z g : Ω → E} {M : ℕ} {σ G : ℝ}
    (h : BatchOracleEval ℱ n μ V z g M σ G) (hV_cont : Continuous V) :
    ∀ᵐ ω ∂μ, ‖V (z ω)‖ ≤ G := by
  have hVz_meas : StronglyMeasurable[ℱ n] (fun ω ↦ V (z ω)) :=
    hV_cont.comp_stronglyMeasurable h.z_meas
  have hsub := condExp_sub h.g_int h.z_int (ℱ n)
  have hce_Vz : μ[fun ω ↦ V (z ω) | ℱ n] =ᵐ[μ] fun ω ↦ V (z ω) :=
    (condExp_of_stronglyMeasurable (ℱ.le n) hVz_meas h.z_int).eventuallyEq
  have hjensen := norm_condExp_le (m := ℱ n) (μ := μ) g
  have hmono := condExp_mono h.g_int.norm (integrable_const G) (ae_of_all μ h.g_bdd) (m := ℱ n)
  have hconst : μ[Function.const Ω G | ℱ n] = Function.const Ω G :=
    condExp_const (m := ℱ n) (μ := μ) (ℱ.le n) G
  filter_upwards [h.unbiased, hsub, hce_Vz, hjensen, hmono] with ω hu hs hv hj hm
  have hce_g : μ[g | ℱ n] ω = V (z ω) := by
    change μ[g - fun ω ↦ V (z ω) | ℱ n] ω = 0 at hu
    rw [hs, Pi.sub_apply, hv] at hu; exact sub_eq_zero.mp hu
  have hj' : ‖μ[g | ℱ n] ω‖ ≤ μ[(‖g ·‖) | ℱ n] ω := hj
  have hm' : μ[(‖g ·‖) | ℱ n] ω ≤ μ[Function.const Ω G | ℱ n] ω := hm
  rw [hce_g] at hj'; rw [hconst] at hm'; exact hj'.trans hm'

lemma lip_continuous {E : Type*} [NormedAddCommGroup E] {V : E → E} {L : ℝ} (hL : 0 < L)
    (hLip : ∀ u v, ‖V u - V v‖ ≤ L * ‖u - v‖) : Continuous V := by
  rw [Metric.continuous_iff]; intro u ε hε
  refine ⟨ε / L, div_pos hε hL, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  exact (hLip v u).trans_lt ((mul_lt_mul_of_pos_left hv hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

lemma cross_zero_of_batchOracle {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : E → E} {zHat gHat : Ω → E} {M : ℕ} {σ G R : ℝ}
    (h : BatchOracleEval ℱ n μ V zHat gHat M σ G) {zStar : E}
    (hR : ∀ ω, ‖zHat ω - zStar‖ ≤ R) :
    ∫ ω, ⟪gHat ω - V (zHat ω), zHat ω - zStar⟫_ℝ ∂μ = 0 := by
  have hu_meas : StronglyMeasurable[ℱ n] (fun ω ↦ zHat ω - zStar) :=
    h.z_meas.sub stronglyMeasurable_const
  have hu_L2 : MemLp (fun ω ↦ zHat ω - zStar) 2 μ :=
    MemLp.of_bound (hu_meas.mono (ℱ.le n)).aestronglyMeasurable R (ae_of_all μ hR)
  exact h.integral_err_inner_eq_zero hu_meas hu_L2

lemma amsgrad_primal_mom_eq {n₁ N : ℕ} {Ω : Type*} (β₁ : ℕ → ℝ)
    {mX mHatX gX gHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    (hm0 : ∀ ω, mX 0 ω = 0) (hmHat0 : ∀ ω, mHatX 0 ω = 0)
    (hm_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mX t ω = amsgradMomStep (β₁ t) (mHatX (t - 1) ω) (gX (t - 1) ω))
    (hmHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mHatX t ω = amsgradMomStep (β₁ t) (mX t ω) (gHatX t ω))
    (ω : Ω) {k : ℕ} (hk : k ≤ N) :
    mX k ω = amsgradMom β₁ (gX · ω) (gHatX · ω) k ∧
      mHatX k ω = amsgradMomHat β₁ (gX · ω) (gHatX · ω) k := by
  induction k with
  | zero => exact ⟨(hm0 ω).trans (amsgradMom_zero _ _ _).symm,
      (hmHat0 ω).trans (amsgradMomHat_zero _ _ _).symm⟩
  | succ r ih =>
    obtain ⟨_, ih2⟩ := ih (by omega)
    have hr : r + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    have hm' : mX (r + 1) ω = amsgradMom β₁ (gX · ω) (gHatX · ω) (r + 1) := by
      rw [amsgradMom_succ, hm_rec (r + 1) hr ω, Nat.add_sub_cancel, ih2]
    exact ⟨hm', by rw [amsgradMomHat_succ, hmHat_rec (r + 1) hr ω, hm']⟩

lemma amsgrad_primal_b2_int {n₁ N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {δ β₂ G : ℝ} {mX gX gHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {Hx HhatX : ℕ → Ω → Fin n₁ → ℝ}
    (hδ : 0 < δ) (hG : 0 < G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hm_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (mX t))
    (hHx_meas : ∀ t ∈ Finset.Icc 1 N, ∀ i,
      StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (fun ω ↦ Hx t ω i))
    (hHhatX_meas : ∀ t ∈ Finset.Icc 1 N, ∀ i, StronglyMeasurable (fun ω ↦ HhatX t ω i))
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G)
    (hHx_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω, Hx t ω = amsgradH δ β₂ (gX · ω) (gHatX · ω) t)
    (hHhatX_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      HhatX t ω = amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t)
    (hm_bdd : ∀ t ≤ N, ∀ ω, ‖mX t ω‖ ≤ G) :
    ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦
      diagNormSq (HhatX t ω)
        (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω))) μ := by
  intro t ht
  have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
  have hsub := icc_sub htN
  have hH : ∀ ω i, δ ≤ Hx t ω i ∧ Hx t ω i ≤ HhatX t ω i ∧ HhatX t ω i ≤ δ + G := by
    intro ω i
    rw [hHx_eq t ht ω, hHhatX_eq t ht ω]
    have hg1 : ∀ s ∈ Finset.Icc 1 t, ‖gX (s - 1) ω‖ ≤ G := fun s hs ↦ hgX_bdd s (hsub s hs) ω
    have hg2 : ∀ s ∈ Finset.Icc 1 t, ‖gHatX s ω‖ ≤ G := fun s hs ↦ hgHatX_bdd s (hsub s hs) ω
    have hb := amsgradH_bounds (δ := δ) (g := (gX · ω)) (gHat := (gHatX · ω))
      hG.le hβ₂0 hβ₂1 hg1 hg2 i
    exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
  refine int_bdd (C := G ^ 2 * ((n₁ : ℝ) * (δ + G)) / δ ^ 2) ?_ (ae_of_all _ fun ω ↦ ?_)
  · have hmul : StronglyMeasurable
        (fun ω ↦ diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω)) :=
      stronglyMeasurable_diagMul
        (fun i ↦ (sm_inv ((hHx_meas t ht i).mono (ℱ.le _))).sub (sm_inv (hHhatX_meas t ht i)))
        ((hm_meas t ht).mono (ℱ.le _))
    exact (stronglyMeasurable_diagNormSq (hHhatX_meas t ht) hmul).aestronglyMeasurable
  · have hnn := diagNormSq_nonneg (fun i ↦ (lt_of_lt_of_le hδ
      ((hH ω i).1.trans (hH ω i).2.1)).le)
      (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω))
    have hdiff_le : ∀ i, HhatX t ω i - Hx t ω i ≤ δ + G := fun i ↦ by
      have hi := hH ω i; linarith [hi.1, hi.2.1, hi.2.2]
    have hb := (diagNormSq_inv_sub_le hδ (fun i ↦ (hH ω i).1)
      (fun i ↦ (hH ω i).2.1) (mX t ω)).trans
      (div_le_div_of_nonneg_right (mul_le_mul
        (sq_le_sq' (by linarith [norm_nonneg (mX t ω)]) (hm_bdd t htN ω))
        (Finset.sum_le_sum fun i _ ↦ hdiff_le i)
        (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hH ω i).2.1)
        (sq_nonneg G)) (sq_nonneg δ))
    rw [Real.norm_of_nonneg hnn]
    have hs : ∑ _i : Fin n₁, (δ + G) = (n₁ : ℝ) * (δ + G) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hs] at hb
    exact hb

lemma amsgrad_primal_T1 {n₁ N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {η δ β₂ G D : ℝ} {β₁ : ℕ → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {gX gHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {HhatX : ℕ → Ω → Fin n₁ → ℝ} {xStar : EuclideanSpace ℝ (Fin n₁)}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hG : 0 < G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hx_eq_iter : ∀ ω t, t ≤ N →
      x t ω = amsgradEGIter η δ β₁ β₂ (x 0 ω) (gX · ω) (gHatX · ω) t)
    (hHhatX_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      HhatX t ω = amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t)
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G)
    (hx_bdd : ∀ t ≤ N, ∀ ω, ‖x t ω - xStar‖ ≤ 2 * D)
    (hT1_int : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦
      (diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
        diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2) μ) :
    ∑ t ∈ Finset.Icc 1 N, ∫ ω, ((diagNormSq (HhatX t ω) (x (t - 1) ω - xStar) -
        diagNormSq (HhatX t ω) (x t ω - xStar)) / η ^ 2) ∂μ ≤
      4 * (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2 := by
  have hsum_int := int_sum (Finset.Icc 1 N) _ hT1_int
  rw [← integral_sum_finset (Finset.Icc 1 N) _ hT1_int]
  refine (integral_mono hsum_int (integrable_const (4 * (n₁ : ℝ) * D ^ 2 * (δ + G) / η ^ 2))
    fun ω ↦ ?_).trans_eq (by simp only [integral_const, probReal_univ, one_smul])
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg η)
  have h4 := lemma_amsgrad_4_of_dist (η := η) (δ := δ) (β₂ := β₂) (β₁ := β₁)
    (z₀ := x 0 ω) (zStar := xStar) (g := (gX · ω)) (gHat := (gHatX · ω))
    hN hδ.le hG.le hβ₂0 hβ₂1 (fun s hs ↦ hgX_bdd s hs ω) (fun s hs ↦ hgHatX_bdd s hs ω)
    (fun t ht ↦ by rw [← hx_eq_iter ω t ht]; exact hx_bdd t ht ω)
  dsimp only at h4
  refine (le_of_eq (Finset.sum_congr rfl fun t ht ↦ ?_)).trans h4
  have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
  rw [hHhatX_eq t ht ω, hx_eq_iter ω (t - 1) (by omega), hx_eq_iter ω t htN]

lemma amsgrad_primal_T2 {n₁ N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ β₂ G : ℝ} {β₁ : ℕ → ℝ} {mX gX gHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {Hx HhatX : ℕ → Ω → Fin n₁ → ℝ}
    (hδ : 0 < δ) (hG : 0 < G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1)
    (hm_eq : ∀ ω {k : ℕ}, k ≤ N → mX k ω = amsgradMom β₁ (gX · ω) (gHatX · ω) k)
    (hHx_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω, Hx t ω = amsgradH δ β₂ (gX · ω) (gHatX · ω) t)
    (hHhatX_eq : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      HhatX t ω = amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t)
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G)
    (hB2_base : ∀ t ∈ Finset.Icc 1 N, Integrable (fun ω ↦
      diagNormSq (HhatX t ω)
        (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω))) μ) :
    ∑ t ∈ Finset.Icc 1 N, ∫ ω, diagNormSq (HhatX t ω)
      (diagMul (fun i ↦ (Hx t ω i)⁻¹ - (HhatX t ω i)⁻¹) (mX t ω)) ∂μ ≤
      (n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2 := by
  have hsum_int := int_sum (Finset.Icc 1 N) _ hB2_base
  rw [← integral_sum_finset (Finset.Icc 1 N) _ hB2_base]
  refine (integral_mono hsum_int (integrable_const ((n₁ : ℝ) * G ^ 2 * (δ + G) / δ ^ 2))
    fun ω ↦ ?_).trans_eq (by simp only [integral_const, probReal_univ, one_smul])
  have h5 := lemma_amsgrad_5 (δ := δ) (β₂ := β₂) (β₁ := β₁)
    (g := (gX · ω)) (gHat := (gHatX · ω))
    hδ hG.le hβ₂0 hβ₂1 hβ₁ (fun s hs ↦ hgX_bdd s hs ω) (fun s hs ↦ hgHatX_bdd s hs ω)
  dsimp only at h5
  refine (le_of_eq (Finset.sum_congr rfl fun t ht ↦ ?_)).trans h5
  rw [hHx_eq t ht ω, hHhatX_eq t ht ω, hm_eq ω (Finset.mem_Icc.mp ht).2]

lemma amsgrad_primal_meas {n₁ N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {η δ β₂ G : ℝ} (β₁ : ℕ → ℝ)
    (hG : 0 ≤ G) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {x gX gHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    (hx0_meas : StronglyMeasurable[ℱ 0] (x 0))
    (hx_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      x t ω = x (t - 1) ω +
        η • diagMul (diagInv (amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t))
          (amsgradMomHat β₁ (gX · ω) (gHatX · ω) t))
    (hgX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (gX (t - 1)))
    (hgHatX_meas : ∀ t ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ (2 * t)] (gHatX t))
    (hgX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gX (t - 1) ω‖ ≤ G)
    (hgHatX_bdd : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖gHatX t ω‖ ≤ G) :
    let mX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) := fun t ω ↦ amsgradMom β₁ (gX · ω) (gHatX · ω) t
    let mHatX : ℕ → Ω → EuclideanSpace ℝ (Fin n₁) :=
      fun t ω ↦ amsgradMomHat β₁ (gX · ω) (gHatX · ω) t
    let Hx : ℕ → Ω → Fin n₁ → ℝ := fun t ω ↦ amsgradH δ β₂ (gX · ω) (gHatX · ω) t
    let HhatX : ℕ → Ω → Fin n₁ → ℝ := fun t ω ↦ amsgradHhat δ β₂ (gX · ω) (gHatX · ω) t
    (∀ t ≤ N, StronglyMeasurable[ℱ (2 * t)] (mX t) ∧
      StronglyMeasurable[ℱ (2 * t)] (mHatX t) ∧
      (∀ i, StronglyMeasurable[ℱ (2 * t)] (fun ω ↦ Hx t ω i)) ∧
      (∀ i, StronglyMeasurable[ℱ (2 * t)] (fun ω ↦ HhatX t ω i)) ∧
      StronglyMeasurable[ℱ (2 * t)] (x t)) ∧
    (∀ t ∈ Finset.Icc 1 N,
      StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (mX t) ∧
      ∀ i, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (fun ω ↦ Hx t ω i)) := by
  intro mX mHatX Hx HhatX
  have heven : ∀ t ≤ N, StronglyMeasurable[ℱ (2 * t)] (mX t) ∧
      StronglyMeasurable[ℱ (2 * t)] (mHatX t) ∧
      (∀ i, StronglyMeasurable[ℱ (2 * t)] (fun ω ↦ Hx t ω i)) ∧
      (∀ i, StronglyMeasurable[ℱ (2 * t)] (fun ω ↦ HhatX t ω i)) ∧
      StronglyMeasurable[ℱ (2 * t)] (x t) := by
    intro t ht
    induction t with
    | zero =>
      have hm0 : mX 0 = 0 := funext fun ω ↦ amsgradMom_zero β₁ (gX · ω) (gHatX · ω)
      have hmH0 : mHatX 0 = 0 := funext fun ω ↦ amsgradMomHat_zero β₁ (gX · ω) (gHatX · ω)
      refine ⟨by rw [hm0]; exact stronglyMeasurable_zero,
        by rw [hmH0]; exact stronglyMeasurable_zero, ?_, ?_, hx0_meas⟩
      · intro i; simp only [Hx, amsgradH_apply, amsgradVel_zero]; exact stronglyMeasurable_const
      · intro i; simp only [HhatX, amsgradHhat_apply, amsgradVelHat_zero]
        exact stronglyMeasurable_const
    | succ r ih =>
      obtain ⟨_, ihmHp, _, ihHhp, ihxp⟩ := ih (by omega)
      have hr : r + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, ht⟩
      have hg_m : StronglyMeasurable[ℱ (2 * r + 1)] (gX r) := by
        simpa using hgX_meas (r + 1) hr
      have hgH_m : StronglyMeasurable[ℱ (2 * (r + 1))] (gHatX (r + 1)) := hgHatX_meas (r + 1) hr
      have h2r_le : 2 * r ≤ 2 * (r + 1) := by omega
      have h2r1_le : 2 * r + 1 ≤ 2 * (r + 1) := by omega
      have hm_s : StronglyMeasurable[ℱ (2 * (r + 1))] (mX (r + 1)) := by
        have heq : mX (r + 1) =
            fun ω ↦ β₁ (r + 1) • mHatX r ω + (1 - β₁ (r + 1)) • gX r ω := by
          ext ω; simp only [mX, mHatX, amsgradMom_succ, amsgradMomStep_apply]
        rw [heq]
        exact ((ihmHp.mono (ℱ.mono h2r_le)).const_smul (β₁ (r + 1))).add
          ((hg_m.mono (ℱ.mono h2r1_le)).const_smul (1 - β₁ (r + 1)))
      have hmH_s : StronglyMeasurable[ℱ (2 * (r + 1))] (mHatX (r + 1)) := by
        have heq : mHatX (r + 1) =
            fun ω ↦ β₁ (r + 1) • mX (r + 1) ω + (1 - β₁ (r + 1)) • gHatX (r + 1) ω := by
          ext ω; simp only [mHatX, mX, amsgradMomHat_succ, amsgradMomStep_apply]
        rw [heq]
        exact (hm_s.const_smul (β₁ (r + 1))).add (hgH_m.const_smul (1 - β₁ (r + 1)))
      have hi0_vel : ∀ i, StronglyMeasurable[ℱ (2 * r)]
          (fun ω ↦ amsgradVelHat β₂ (gX · ω) (gHatX · ω) r i) := fun i ↦ by
        have h1 : StronglyMeasurable[ℱ (2 * r)]
            (fun ω ↦ δ + Real.sqrt (amsgradVelHat β₂ (gX · ω) (gHatX · ω) r i)) := by
          simpa only [HhatX, amsgradHhat_apply] using ihHhp i
        have hconst : StronglyMeasurable[ℱ (2 * r)] (fun _ : Ω ↦ δ) := stronglyMeasurable_const
        have hsq := sm_pow_two (h1.sub hconst)
        have hnn : ∀ ω, amsgradVelHat β₂ (gX · ω) (gHatX · ω) r i =
            (δ + Real.sqrt (amsgradVelHat β₂ (gX · ω) (gHatX · ω) r i) - δ) ^ 2 := fun ω ↦ by
          have hg1 : ∀ s ∈ Finset.Icc 1 r, ‖gX (s - 1) ω‖ ≤ G :=
            fun s hs ↦ hgX_bdd s (icc_sub (by omega : r ≤ N) s hs) ω
          have hg2 : ∀ s ∈ Finset.Icc 1 r, ‖gHatX s ω‖ ≤ G :=
            fun s hs ↦ hgHatX_bdd s (icc_sub (by omega : r ≤ N) s hs) ω
          have hv0 := (amsgradVel_bounds (d := n₁) (g := (gX · ω)) (gHat := (gHatX · ω))
            hG hβ₂0 hβ₂1 hg1 hg2 i).2.2.1
          rw [add_sub_cancel_left, Real.sq_sqrt hv0]
        simpa only [Pi.sub_apply, ← hnn] using hsq
      have hv_s : ∀ i, StronglyMeasurable[ℱ (2 * (r + 1))]
          (fun ω ↦ amsgradVel β₂ (gX · ω) (gHatX · ω) (r + 1) i) := fun i ↦ by
        have hgi : StronglyMeasurable[ℱ (2 * (r + 1))] (fun ω ↦ gX r ω i) :=
          (PiLp.continuous_apply 2 (fun _ : Fin n₁ ↦ ℝ) i).comp_stronglyMeasurable
            (hg_m.mono (ℱ.mono h2r1_le))
        have heq_v : (fun ω ↦ amsgradVel β₂ (gX · ω) (gHatX · ω) (r + 1) i) =
            fun ω ↦ max (β₂ * amsgradVelHat β₂ (gX · ω) (gHatX · ω) r i +
              (1 - β₂) * (gX r ω i) ^ 2) (amsgradVelHat β₂ (gX · ω) (gHatX · ω) r i) := by
          ext ω; rw [amsgradVel_succ, amsgradVelStep_apply]
        rw [heq_v]
        have hi0' := (hi0_vel i).mono (ℱ.mono h2r_le)
        exact sm_max ((sm_const_mul β₂ hi0').add (sm_const_mul (1 - β₂) (sm_pow_two hgi))) hi0'
      have hHx_s : ∀ i, StronglyMeasurable[ℱ (2 * (r + 1))] (fun ω ↦ Hx (r + 1) ω i) := fun i ↦ by
        simp only [Hx, amsgradH_apply]
        exact stronglyMeasurable_const.add (Real.continuous_sqrt.comp_stronglyMeasurable (hv_s i))
      have hvH_s : ∀ i, StronglyMeasurable[ℱ (2 * (r + 1))]
          (fun ω ↦ amsgradVelHat β₂ (gX · ω) (gHatX · ω) (r + 1) i) := fun i ↦ by
        have hgi : StronglyMeasurable[ℱ (2 * (r + 1))] (fun ω ↦ gHatX (r + 1) ω i) :=
          (PiLp.continuous_apply 2 (fun _ : Fin n₁ ↦ ℝ) i).comp_stronglyMeasurable hgH_m
        have heq_vh : (fun ω ↦ amsgradVelHat β₂ (gX · ω) (gHatX · ω) (r + 1) i) =
            fun ω ↦ max (β₂ * amsgradVel β₂ (gX · ω) (gHatX · ω) (r + 1) i +
              (1 - β₂) * (gHatX (r + 1) ω i) ^ 2)
              (amsgradVel β₂ (gX · ω) (gHatX · ω) (r + 1) i) := by
          ext ω; rw [amsgradVelHat_succ, amsgradVelStep_apply]
        rw [heq_vh]
        exact sm_max ((sm_const_mul β₂ (hv_s i)).add (sm_const_mul (1 - β₂) (sm_pow_two hgi)))
          (hv_s i)
      have hHh_s : ∀ i, StronglyMeasurable[ℱ (2 * (r + 1))] (fun ω ↦ HhatX (r + 1) ω i) :=
        fun i ↦ by
          simp only [HhatX, amsgradHhat_apply]
          exact stronglyMeasurable_const.add
            (Real.continuous_sqrt.comp_stronglyMeasurable (hvH_s i))
      have hx_s : StronglyMeasurable[ℱ (2 * (r + 1))] (x (r + 1)) := by
        have heq : x (r + 1) = fun ω ↦
            x r ω + η • diagMul (diagInv (HhatX (r + 1) ω)) (mHatX (r + 1) ω) := by
          funext ω
          have hstep := hx_rec (r + 1) hr ω
          rw [Nat.add_sub_cancel] at hstep
          exact hstep
        rw [heq]
        exact (ihxp.mono (ℱ.mono h2r_le)).add
          ((stronglyMeasurable_diagMul_inv hHh_s hmH_s).const_smul η)
      exact ⟨hm_s, hmH_s, hHx_s, hHh_s, hx_s⟩
  refine ⟨heven, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
  obtain ⟨_, ihmHp, _, ihHhp, _⟩ := heven (t - 1) (by omega)
  have hprev_le : 2 * (t - 1) ≤ 2 * (t - 1) + 1 := by omega
  have hg_m : StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (gX (t - 1)) := hgX_meas t ht
  have hm_s : StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (mX t) := by
    have heq : mX t = fun ω ↦ β₁ t • mHatX (t - 1) ω + (1 - β₁ t) • gX (t - 1) ω := by
      ext ω; obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [mX, mHatX, amsgradMom_succ, amsgradMomStep_apply, Nat.add_sub_cancel]
    rw [heq]
    exact ((ihmHp.mono (ℱ.mono hprev_le)).const_smul (β₁ t)).add (hg_m.const_smul (1 - β₁ t))
  have hHx_s : ∀ i, StronglyMeasurable[ℱ (2 * (t - 1) + 1)] (fun ω ↦ Hx t ω i) := by
    intro i
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have h1 : StronglyMeasurable[ℱ (2 * k)]
        (fun ω ↦ δ + Real.sqrt (amsgradVelHat β₂ (gX · ω) (gHatX · ω) k i)) := by
      simpa only [HhatX, amsgradHhat_apply, Nat.add_sub_cancel] using ihHhp i
    have hconst : StronglyMeasurable[ℱ (2 * k)] (fun _ : Ω ↦ δ) := stronglyMeasurable_const
    have hsq := sm_pow_two (h1.sub hconst)
    have hv0_nn : ∀ ω, amsgradVelHat β₂ (gX · ω) (gHatX · ω) k i =
        (δ + Real.sqrt (amsgradVelHat β₂ (gX · ω) (gHatX · ω) k i) - δ) ^ 2 := fun ω ↦ by
      have hg1 : ∀ s ∈ Finset.Icc 1 k, ‖gX (s - 1) ω‖ ≤ G :=
        fun s hs ↦ hgX_bdd s (icc_sub (by omega : k ≤ N) s hs) ω
      have hg2 : ∀ s ∈ Finset.Icc 1 k, ‖gHatX s ω‖ ≤ G :=
        fun s hs ↦ hgHatX_bdd s (icc_sub (by omega : k ≤ N) s hs) ω
      have hv0 := (amsgradVel_bounds (d := n₁) (g := (gX · ω)) (gHat := (gHatX · ω))
        hG hβ₂0 hβ₂1 hg1 hg2 i).2.2.1
      rw [add_sub_cancel_left, Real.sq_sqrt hv0]
    have hv_prev : StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ amsgradVelHat β₂ (gX · ω) (gHatX · ω) k i) := by
      simpa only [Pi.sub_apply, ← hv0_nn] using
        (hsq.mono (ℱ.mono (by omega : 2 * k ≤ 2 * k + 1)))
    have hgi : StronglyMeasurable[ℱ (2 * k + 1)] (fun ω ↦ gX k ω i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n₁ ↦ ℝ) i).comp_stronglyMeasurable
        (by simpa using hg_m)
    have hv_s : StronglyMeasurable[ℱ (2 * k + 1)]
        (fun ω ↦ amsgradVel β₂ (gX · ω) (gHatX · ω) (k + 1) i) := by
      have heq_v : (fun ω ↦ amsgradVel β₂ (gX · ω) (gHatX · ω) (k + 1) i) =
          fun ω ↦ max (β₂ * amsgradVelHat β₂ (gX · ω) (gHatX · ω) k i +
            (1 - β₂) * (gX k ω i) ^ 2) (amsgradVelHat β₂ (gX · ω) (gHatX · ω) k i) := by
        ext ω; rw [amsgradVel_succ, amsgradVelStep_apply]
      rw [heq_v]
      exact sm_max ((sm_const_mul β₂ hv_prev).add (sm_const_mul (1 - β₂) (sm_pow_two hgi)))
        hv_prev
    simp only [Hx, amsgradH_apply]
    exact stronglyMeasurable_const.add (Real.continuous_sqrt.comp_stronglyMeasurable hv_s)
  exact ⟨hm_s, hHx_s⟩

end StochasticHelpers

end Papers.arxiv_2109_14213

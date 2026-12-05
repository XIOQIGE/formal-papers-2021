module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Garg, Ryan K. Cosner, Ugo Rosolia,
   Aaron D. Ames, Dimitra Panagou, "Multi-rate Control Design under Input Constraints via
   Fixed-Time Barrier Functions", arXiv:2103.03695 (v1), https://arxiv.org/abs/2103.03695, DOI:
   https://doi.org/10.1109/LCSYS.2021.3084322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03695.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Low-Level QP, MPC FTOCP, and Fixed-Time Barrier Controller Properties

This module establishes the foundational analytical, optimization, and invariance results for the
multi-rate control architecture of Garg, Cosner, Rosolia, Ames, and Panagou (`arXiv:2103.03695v1`):

1. **ZOH exact discretization matching**: Duhamel integral representation `zohB_eq_integral_sub` and
   continuous-to-discrete segment matching `eq_zoh_of_isRefSegment`.
2. **Repaired FxT barrier soundness**: forward invariance of `repairedFxtDoA` under
   `IsRepairedFxtBarrier`, sublevel fixed-time DoA soundness
   `fxtDoA_of_isRepairedFxtBarrier_sublevel`, subcritical soundness
   `fxtDoA_of_isRepairedFxtBarrier_subcritical` / `fxtDoA_of_globalFxtBarrier_subcritical`, and
   zero-drift soundness `fxtDoA_of_globalFxtBarrier_zeroDrift`.
3. **Low-level QP feasibility, uniqueness, and deterministic policy**: `lowLevelQP_feasible`,
   `lowLevelQP_existsUnique_opt`, `lowLevelQP_existsUnique_pair`, `optLowLevelPair`,
   `optLowLevelUl`, `optLowLevelDelta`, and feasibility/optimality projections.
4. **High-level MPC FTOCP regularity, optimal existence, and shifted feasibility**:
   `continuous_mpcStateSeq`, `continuous_mpcCost`, `isClosed_isMpcFeasible`,
   `mpc_exists_optimal`, `optMpcPair`, `optMpcPair_isOptimal`, and `mpc_shifted_feasible`.
5. **Tube-DoA and MPC feasibility implications**: `lemma_doa_rM`,
   `lemma_doa_rM_of_assumLowLevelRepaired`, `lemma_mpc_feasibility_implications`, and
   `lemma_mpc_feasibility_implications_of_isRefSegment`.

## Source correspondence

- Reference model discretization: `zohB_eq_integral_sub`, `eq_zoh_of_isRefSegment`.
- Fixed-time barrier soundness: `fxtDoA_of_isRepairedFxtBarrier_subcritical`,
  `fxtDoA_of_globalFxtBarrier_subcritical`, `fxtDoA_of_globalFxtBarrier_zeroDrift`,
  `fxtDoA_of_isRepairedFxtBarrier_sublevel`.
- Low-level QP feasibility and policy: `lowLevelQP_feasible`, `lowLevelQP_existsUnique_opt`,
  `lowLevelQP_existsUnique_pair`, `optLowLevelPair`, `optLowLevelUl`, `optLowLevelDelta`.
- High-level MPC FTOCP: `continuous_mpcStateSeq`, `continuous_mpcCost`, `isClosed_isMpcFeasible`,
  `mpc_exists_optimal`, `optMpcPair`, `mpc_shifted_feasible`.
- Closed-loop tube lemmas: `lemma_doa_rM`, `lemma_doa_rM_of_assumLowLevelRepaired`,
  `lemma_mpc_feasibility_implications`, `lemma_mpc_feasibility_implications_of_isRefSegment`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03695

open scoped InnerProductSpace Matrix Pointwise RealInnerProductSpace

/-! ## 1. Zero-Order Hold Exact Discretization Matching -/

section ZOHMatching

open scoped Matrix.Norms.L2Operator

/-- Duhamel integral identity $\bar{B} = \int_0^T e^{(T - \eta) A} B \, d\eta$ for `zohB`. -/
theorem zohB_eq_integral_sub {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (T : ℝ) :
    zohB A B T = ∫ η in (0 : ℝ)..T, NormedSpace.exp ((T - η) • A) * B := by
  rw [zohB_def, Dynamics.zohInputMat_eq_integral_exp_mul]
  have hsub : (∫ η in (0 : ℝ)..T, NormedSpace.exp ((T - η) • A)) =
      ∫ η in (0 : ℝ)..T, NormedSpace.exp (η • A) := by
    simpa [sub_zero, sub_self] using
      intervalIntegral.integral_comp_sub_left (fun s ↦ NormedSpace.exp (s • A)) T
        (a := 0) (b := T)
  rw [← hsub]
  let R : Matrix (Fin nx) (Fin nx) ℝ →L[ℝ] Matrix (Fin nx) (Fin nu) ℝ :=
    { toFun := fun M ↦ M * B
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ B
      map_smul' := fun c M ↦ Matrix.smul_mul c M B
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        change Continuous fun M : Matrix (Fin nx) (Fin nx) ℝ ↦ ∑ k : Fin nx, M i k * B k j
        fun_prop }
  have hint : IntervalIntegrable (fun η : ℝ ↦ NormedSpace.exp ((T - η) • A))
      MeasureTheory.volume 0 T :=
    ((Dynamics.continuous_zohStateMat A).comp
      (continuous_const.sub continuous_id)).intervalIntegrable 0 T
  have hcomm := R.intervalIntegral_comp_comm hint
  change R (∫ η in (0 : ℝ)..T, NormedSpace.exp ((T - η) • A)) = _
  rw [← hcomm]
  rfl

/-- Exact discrete-time transition across `[i * T, (i + 1) * T]` for any continuous-time reference
segment `IsRefSegment A B T i z ziNext um`. -/
theorem eq_zoh_of_isRefSegment {nx nu : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ} {T : ℝ} {i : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin nx)} {ziNext : EuclideanSpace ℝ (Fin nx)}
    {um : EuclideanSpace ℝ (Fin nu)} (hseg : IsRefSegment A B T i z ziNext um) :
    ziNext =
      WithLp.toLp 2 (zohA A T *ᵥ (z ((i : ℝ) * T)).ofLp + zohB A B T *ᵥ um.ofLp) := by
  rw [isRefSegment_iff] at hseg
  obtain ⟨hT, hcont, hderiv, htend⟩ := hseg
  let a : ℝ := (i : ℝ) * T
  let b : ℝ := ((i + 1 : ℕ) : ℝ) * T
  have hba : b - a = T := by
    dsimp [a, b]
    push_cast
    ring
  have hab : a ≤ b := by linarith
  have hab_lt : a < b := by linarith
  let zExt : ℝ → Fin nx → ℝ := fun t ↦ if t < b then (z t).ofLp else ziNext.ofLp
  have hcont_ofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin nx) → (Fin nx → ℝ)) :=
    (EuclideanSpace.equiv (Fin nx) ℝ).continuous
  have hzExt_cont : ContinuousOn zExt (Set.Icc a b) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hc0 : ContinuousWithinAt (fun s ↦ (z s).ofLp) (Set.Ico a b) t :=
        hcont_ofLp.continuousAt.comp_continuousWithinAt (hcont t ⟨ht.1, hlt⟩)
      have hnhds : Set.Ico a b ∈ nhdsWithin t (Set.Icc a b) :=
        mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩
      have hc1 : ContinuousWithinAt (fun s ↦ (z s).ofLp) (Set.Icc a b) t :=
        hc0.mono_of_mem_nhdsWithin hnhds
      have hev : zExt =ᶠ[nhdsWithin t (Set.Icc a b)] fun s ↦ (z s).ofLp := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with s hs
        exact ite_eq_left hs
      exact hc1.congr_of_eventuallyEq hev (ite_eq_left hlt)
    · have htend_ofLp :
          Filter.Tendsto (fun s ↦ (z s).ofLp) (nhdsWithin b (Set.Iio b)) (nhds ziNext.ofLp) :=
        hcont_ofLp.continuousAt.tendsto.comp htend
      have hleft : Filter.Tendsto zExt (nhdsWithin b (Set.Iio b)) (nhds ziNext.ofLp) := by
        refine htend_ofLp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_left hs).symm
      have hpure : Filter.Tendsto zExt (pure b) (nhds ziNext.ofLp) := by
        simpa [zExt, ite_eq_right (lt_irrefl b)] using tendsto_pure_nhds zExt b
      have hsup : Filter.Tendsto zExt (nhdsWithin b (Set.Iio b ∪ {b})) (nhds ziNext.ofLp) := by
        rw [nhdsWithin_union, nhdsWithin_singleton]
        exact hleft.sup hpure
      have hsub : Set.Icc a b ⊆ Set.Iio b ∪ {b} := fun s hs ↦ lt_or_eq_of_le hs.2
      change Filter.Tendsto zExt (nhdsWithin b (Set.Icc a b)) (nhds (zExt b))
      rw [show zExt b = ziNext.ofLp from ite_eq_right (lt_irrefl b)]
      exact hsup.mono_left (nhdsWithin_mono b hsub)
  have hzExt_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt zExt (A *ᵥ zExt t + B *ᵥ um.ofLp) t := by
    intro t ht
    have hdt := hderiv t ht
    let ofLpL : EuclideanSpace ℝ (Fin nx) →L[ℝ] (Fin nx → ℝ) :=
      { toLinearMap :=
          { toFun := WithLp.ofLp
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := hcont_ofLp }
    have hdt' : HasDerivAt (fun s ↦ (z s).ofLp) (A *ᵥ (z t).ofLp + B *ᵥ um.ofLp) t :=
      ofLpL.hasFDerivAt.comp_hasDerivAt t hdt
    have hlt : t < b := ht.2
    have hev : zExt =ᶠ[nhds t] fun s ↦ (z s).ofLp := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact ite_eq_left hs
    rw [show zExt t = (z t).ofLp from ite_eq_left hlt]
    exact hdt'.congr_of_eventuallyEq hev
  have hmatch :=
    Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hab hzExt_cont hzExt_deriv
  have hzb : zExt b = ziNext.ofLp := ite_eq_right (lt_irrefl b)
  have hza : zExt a = (z a).ofLp := ite_eq_left hab_lt
  rw [hzb, hza, hba, ← zohA_def, ← zohB_def] at hmatch
  have hwrap := congrArg (WithLp.toLp 2) hmatch
  simpa using hwrap

end ZOHMatching

/-! ## 2. Repaired Fixed-Time Barrier Soundness -/

section RepairedFxtBarrierSoundness

private lemma exists_last_le_Icc {V : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (Set.Icc a b)) (hVa : V a ≤ B) (hVb : B < V b) :
    ∃ tstar ∈ Set.Ico a b, V tstar = B ∧ ∀ s ∈ Set.Ioc tstar b, B < V s := by
  let S : Set ℝ := {s ∈ Set.Icc a b | V s ≤ B}
  have hS_closed : IsClosed S := hV.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hab⟩, hVa⟩ ⟨b, fun _ hs ↦ hs.1.2⟩
  have hlt : tstar < b := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt : ∀ s ∈ Set.Ioc tstar b, B < V s := fun s hs ↦ by
    by_contra hnot
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨b, fun _ h ↦ h.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : B ≤ V tstar := by
    have hcont : ContinuousWithinAt V (Set.Ioc tstar b) tstar :=
      (hV tstar hmem.1).mono fun s hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2⟩
    have hne : (nhdsWithin tstar (Set.Ioc tstar b)).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt⟩, le_antisymm hmem.2 hge, hgt⟩

private lemma fxtBarrierRHS_neg_fxtDoaBound_pos {δ α μ k : ℝ}
    (hα : 0 < α) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1) :
    0 < ODE.fxtBarrierRHS δ α μ (-ODE.fxtDoaBound (δ / (2 * α)) k μ) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let r : ℝ := δ / (2 * α)
  let B : ℝ := ODE.fxtDoaBound r k μ
  have hB_pos : 0 < B := ODE.fxtDoaBound_pos hk₀
  have hδ : δ = 2 * α * r := by
    dsimp [r]
    field_simp [hα.ne']
  rw [ODE.fxtBarrierRHS_of_neg δ α μ (neg_lt_zero.mpr hB_pos), neg_neg]
  set y : ℝ := B ^ (1 / μ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hB_pos _
  have h1 : B ^ (1 / μ - 1) * B ^ (1 + 1 / μ) = y ^ 2 := by
    rw [← Real.rpow_add hB_pos, show 1 / μ - 1 + (1 + 1 / μ) = 2 * (1 / μ) by ring, mul_comm 2,
      Real.rpow_mul hB_pos.le, Real.rpow_two]
  have h2 : B ^ (1 / μ - 1) * B ^ (1 - 1 / μ) = 1 := by
    rw [← Real.rpow_add hB_pos, show 1 / μ - 1 + (1 - 1 / μ) = 0 by ring, Real.rpow_zero]
  have h3 : B ^ (1 / μ - 1) * B = y := by
    conv_rhs => rw [← Real.rpow_one y]
    conv_lhs => rhs; rw [← Real.rpow_one B]
    rw [← Real.rpow_add hB_pos, show 1 / μ - 1 + 1 = 1 / μ by ring, Real.rpow_one]
  have hpoly_pos : 0 < y ^ 2 - 2 * r * y + 1 := by
    by_cases hr : r < 1
    · have hy_eq : y = k := by
        dsimp [y, B]
        rw [ODE.fxtDoaBound_of_lt_one hr, ← Real.rpow_mul hk₀.le, mul_one_div_cancel hμ_pos.ne',
          Real.rpow_one]
      rw [hy_eq]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hk₁)]
    · have hr1 : 1 ≤ r := not_lt.mp hr
      let rMinus : ℝ := r - Real.sqrt (r ^ 2 - 1)
      have hr1_nn : 0 ≤ r ^ 2 - 1 := by nlinarith
      have hmul_eq : rMinus * (r + Real.sqrt (r ^ 2 - 1)) = 1 := by
        dsimp [rMinus]
        calc (r - Real.sqrt (r ^ 2 - 1)) * (r + Real.sqrt (r ^ 2 - 1))
            = r ^ 2 - (Real.sqrt (r ^ 2 - 1)) ^ 2 := by ring
          _ = r ^ 2 - (r ^ 2 - 1) := by rw [Real.sq_sqrt hr1_nn]
          _ = 1 := by ring
      have hrMinus_pos : 0 < rMinus := by
        dsimp [rMinus]
        have hsq : Real.sqrt (r ^ 2 - 1) < r := by
          rw [Real.sqrt_lt' (by linarith)]
          linarith
        linarith
      have hy_eq : y = k * rMinus := by
        dsimp [y, B]
        rw [ODE.fxtDoaBound_of_one_le hr1, ODE.fxtDoaRadius_def,
          ← Real.mul_rpow hk₀.le hrMinus_pos.le, ← Real.rpow_mul (mul_nonneg hk₀.le hrMinus_pos.le),
          mul_one_div_cancel hμ_pos.ne', Real.rpow_one]
      have hy_lt : y < rMinus := by rw [hy_eq]; nlinarith
      have hy_lt_plus : y < r + Real.sqrt (r ^ 2 - 1) :=
        hy_lt.trans_le (by dsimp [rMinus]; linarith [Real.sqrt_nonneg (r ^ 2 - 1)])
      have hfac : y ^ 2 - 2 * r * y + 1 =
          (rMinus - y) * (r + Real.sqrt (r ^ 2 - 1) - y) := by
        calc y ^ 2 - 2 * r * y + 1
            = y ^ 2 - 2 * r * y + (r ^ 2 - (Real.sqrt (r ^ 2 - 1)) ^ 2) := by
                rw [Real.sq_sqrt hr1_nn]; ring
          _ = (rMinus - y) * (r + Real.sqrt (r ^ 2 - 1) - y) := by
                dsimp [rMinus]; ring
      rw [hfac]
      exact mul_pos (sub_pos.mpr hy_lt) (sub_pos.mpr hy_lt_plus)
  have hprod : B ^ (1 / μ - 1) *
      (δ * -B + α * B ^ (1 + 1 / μ) + α * B ^ (1 - 1 / μ)) =
      α * (y ^ 2 - 2 * r * y + 1) := by
    rw [hδ]
    calc B ^ (1 / μ - 1) * (2 * α * r * -B + α * B ^ (1 + 1 / μ) + α * B ^ (1 - 1 / μ))
        = α * (B ^ (1 / μ - 1) * B ^ (1 + 1 / μ) - 2 * r * (B ^ (1 / μ - 1) * B) +
            B ^ (1 / μ - 1) * B ^ (1 - 1 / μ)) := by ring
      _ = α * (y ^ 2 - 2 * r * y + 1) := by rw [h1, h2, h3]
  have hrpow_pos : 0 < B ^ (1 / μ - 1) := Real.rpow_pos_of_pos hB_pos _
  have hpos_rhs : 0 < α * (y ^ 2 - 2 * r * y + 1) := mul_pos hα hpoly_pos
  nlinarith

private lemma repairedFxtDoA_forwardInvariant {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ k : ℝ}
    (hBar : IsRepairedFxtBarrier fcl h δ α μ k)
    {x₀ : EuclideanSpace ℝ (Fin nx)} (hx₀ : x₀ ∈ repairedFxtDoA h (δ / (2 * α)) k μ)
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} (hx : IsClosedLoopSol fcl x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ repairedFxtDoA h (δ / (2 * α)) k μ := by
  obtain ⟨hCont, hα, hμ, hk₀, hk₁, hIneq⟩ := hBar
  rw [mem_repairedFxtDoA_iff] at hx₀ ⊢
  let B : ℝ := ODE.fxtDoaBound (δ / (2 * α)) k μ
  let V : ℝ → ℝ := fun s ↦ -h (x s)
  by_contra hnot
  push Not at hnot
  have hVa : V 0 ≤ B := by
    dsimp [V, B]
    rw [hx.apply_zero]
    linarith
  have hVb : B < V t := by dsimp [V, B]; linarith
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    hCont.continuous.neg.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1)
  obtain ⟨tstar, htstar, htstar_eq, hgt⟩ := exists_last_le_Icc ht hV_cont hVa hVb
  have hxtstar_mem : x tstar ∈ repairedFxtDoA h (δ / (2 * α)) k μ := by
    rw [mem_repairedFxtDoA_iff]
    change -B ≤ h (x tstar)
    have hVtstar : V tstar = B := htstar_eq
    dsimp [V] at hVtstar
    linarith
  have hineq := hIneq tstar htstar.1 (x tstar) hxtstar_mem
  have hrhs_pos : 0 < ODE.fxtBarrierRHS δ α μ (h (x tstar)) := by
    have hh_eq : h (x tstar) = -B := by
      have hVtstar : V tstar = B := htstar_eq
      dsimp [V] at hVtstar
      linarith
    rw [hh_eq]
    exact fxtBarrierRHS_neg_fxtDoaBound_pos hα hμ hk₀ hk₁
  have hd_neg : -fderiv ℝ h (x tstar) (fcl tstar (x tstar)) < 0 := by linarith
  have hdiff_h : DifferentiableAt ℝ h (x tstar) := hCont.differentiable (by norm_num) (x tstar)
  have hderiv_V : HasDerivWithinAt V (-fderiv ℝ h (x tstar) (fcl tstar (x tstar)))
      (Set.Ici tstar) tstar :=
    (hdiff_h.hasFDerivAt.comp_hasDerivWithinAt tstar (hx.hasDerivWithinAt htstar.1)).neg
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv_V
  have hIoi : Set.Ici tstar \ {tstar} = Set.Ioi tstar := by
    ext s; simp
  rw [hIoi] at hderiv_V
  have hev : ∀ᶠ s in nhdsWithin tstar (Set.Ioi tstar), slope V tstar s < 0 :=
    hderiv_V (Iio_mem_nhds hd_neg)
  have hle_nhds : nhdsWithin tstar (Set.Ioc tstar t) ≤ nhdsWithin tstar (Set.Ioi tstar) :=
    nhdsWithin_mono tstar fun _ hs ↦ hs.1
  have hev' : ∀ᶠ s in nhdsWithin tstar (Set.Ioc tstar t), slope V tstar s < 0 :=
    hev.filter_mono hle_nhds
  have hne : (nhdsWithin tstar (Set.Ioc tstar t)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT htstar.2]; infer_instance
  obtain ⟨s, hs_neg, hs_ioc⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hs_sub : 0 < s - tstar := sub_pos.mpr hs_ioc.1
  have hV_lt : V s < V tstar := by
    rw [slope_def_field, div_lt_iff₀ hs_sub, zero_mul] at hs_neg
    linarith
  have hB_lt : B < V s := hgt s hs_ioc
  linarith

private lemma fxtBarrier_comp_hasDerivWithinAt {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {x₀ : EuclideanSpace ℝ (Fin nx)}
    {x : ℝ → EuclideanSpace ℝ (Fin nx)} {T : ℝ}
    (hCont : ContDiff ℝ 1 h) (hx : IsClosedLoopSol fcl x₀ x) :
    ∀ s ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (h ∘ x) (fderiv ℝ h (x s) (fcl s (x s))) (Set.Ici s) s := fun s hs ↦
  (hCont.differentiable (by norm_num) (x s)).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt hs.1)

/-- Forward invariance of `repairedFxtDoA` and fixed-time reachability of `fxtSuperlevelSet h`
within `T ≥ ODE.fxtSettlingSublevel α μ k` under `IsRepairedFxtBarrier`. -/
theorem fxtDoA_of_isRepairedFxtBarrier_sublevel {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ k T : ℝ}
    (hBar : IsRepairedFxtBarrier fcl h δ α μ k) (hT : ODE.fxtSettlingSublevel α μ k ≤ T) :
    (∀ x₀ ∈ repairedFxtDoA h (δ / (2 * α)) k μ, ∀ x, IsClosedLoopSol fcl x₀ x →
        ∀ t, 0 ≤ t → x t ∈ repairedFxtDoA h (δ / (2 * α)) k μ) ∧
      IsFxTDoA fcl (fxtSuperlevelSet h) T (repairedFxtDoA h (δ / (2 * α)) k μ) := by
  refine ⟨fun x₀ hx₀ x hx t ht ↦ repairedFxtDoA_forwardInvariant hBar hx₀ hx ht, ?_⟩
  have ⟨hCont, hα, hμ, hk₀, hk₁, hIneq⟩ := hBar
  have hT_pos : 0 < T :=
    (ODE.fxtSettlingSublevel_pos hα (zero_lt_one.trans hμ) hk₀ hk₁).trans_le hT
  refine isFxTDoA_of_mem_Icc hT_pos fun x₀ hx₀ x hx ↦ ⟨fun t ht ↦
    repairedFxtDoA_forwardInvariant hBar hx₀ hx ht.1, T, ⟨hT_pos.le, le_rfl⟩, ?_⟩
  have hstay : ∀ s ∈ Set.Ico 0 T,
      ODE.fxtBarrierRHS δ α μ (h (x s)) ≤ fderiv ℝ h (x s) (fcl s (x s)) := fun s hs ↦
    hIneq s hs.1 (x s) (repairedFxtDoA_forwardInvariant hBar hx₀ hx hs.1)
  have hh_cont : ContinuousOn (h ∘ x) (Set.Icc 0 T) :=
    hCont.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1)
  have hha : -ODE.fxtDoaBound (δ / (2 * α)) k μ ≤ h (x 0) := by
    rw [hx.apply_zero]
    exact mem_repairedFxtDoA_iff.mp hx₀
  have hh_deriv := fxtBarrier_comp_hasDerivWithinAt (T := T) hCont hx
  have hδ_le : ∀ _ ∈ Set.Ico (0 : ℝ) T, δ ≤ 2 * α * (δ / (2 * α)) := fun _ _ ↦ by
    have : 2 * α * (δ / (2 * α)) = δ := by field_simp [hα.ne']
    linarith
  have hT0 : 0 + ODE.fxtSettlingSublevel α μ k ≤ T := by simpa only [zero_add] using hT
  have hnonneg := ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_sublevel hα hμ hk₀ hk₁ hha
    hT0 hh_cont hh_deriv hδ_le hstay T ⟨hT0, le_rfl⟩
  exact mem_fxtSuperlevelSet_iff.mpr hnonneg

/-- Subcritical fixed-time DoA soundness on `repairedFxtDoA` under `IsRepairedFxtBarrier` when
`-1 < δ / (2 * α) < 1` and `ODE.fxtSettlingSubcritical α (δ / (2 * α)) μ ≤ T`. -/
theorem fxtDoA_of_isRepairedFxtBarrier_subcritical {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ k T : ℝ}
    (hBar : IsRepairedFxtBarrier fcl h δ α μ k)
    (hr_lb : -1 < δ / (2 * α)) (hr_ub : δ / (2 * α) < 1)
    (hT : ODE.fxtSettlingSubcritical α (δ / (2 * α)) μ ≤ T) :
    IsFxTDoA fcl (fxtSuperlevelSet h) T (repairedFxtDoA h (δ / (2 * α)) k μ) := by
  have ⟨hCont, hα, hμ, _, _, hIneq⟩ := hBar
  have hT_pos : 0 < T :=
    (ODE.fxtSettlingSubcritical_pos hα (zero_lt_one.trans hμ) hr_lb hr_ub).trans_le hT
  refine isFxTDoA_of_mem_Icc hT_pos fun x₀ hx₀ x hx ↦ ⟨fun t ht ↦
    repairedFxtDoA_forwardInvariant hBar hx₀ hx ht.1, T, ⟨hT_pos.le, le_rfl⟩, ?_⟩
  have hstay : ∀ s ∈ Set.Ico 0 T,
      ODE.fxtBarrierRHS δ α μ (h (x s)) ≤ fderiv ℝ h (x s) (fcl s (x s)) := fun s hs ↦
    hIneq s hs.1 (x s) (repairedFxtDoA_forwardInvariant hBar hx₀ hx hs.1)
  have hh_cont : ContinuousOn (h ∘ x) (Set.Icc 0 T) :=
    hCont.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1)
  have hh_deriv := fxtBarrier_comp_hasDerivWithinAt (T := T) hCont hx
  have hδ_le : ∀ _ ∈ Set.Ico (0 : ℝ) T, δ ≤ 2 * α * (δ / (2 * α)) := fun _ _ ↦ by
    have : 2 * α * (δ / (2 * α)) = δ := by field_simp [hα.ne']
    linarith
  have hT0 : 0 + ODE.fxtSettlingSubcritical α (δ / (2 * α)) μ ≤ T := by
    simpa only [zero_add] using hT
  have hnonneg := ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_subcritical hα hμ hr_lb hr_ub
    hT0 hh_cont hh_deriv hδ_le hstay T ⟨hT0, le_rfl⟩
  exact mem_fxtSuperlevelSet_iff.mpr hnonneg

private lemma fxtDoA_of_globalFxtBarrier_aux {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α T Treach : ℝ}
    (hCont : ContDiff ℝ 1 h) (hα : 0 < α) (hT_pos : 0 < T) (hT : Treach ≤ T)
    (hreach : ∀ x : ℝ → EuclideanSpace ℝ (Fin nx),
      ContinuousOn (h ∘ x) (Set.Icc 0 T) →
      (∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (h ∘ x) (fderiv ℝ h (x s) (fcl s (x s))) (Set.Ici s) s) →
      (∀ _ ∈ Set.Ico (0 : ℝ) T, δ ≤ 2 * α * (δ / (2 * α))) →
      (0 + Treach ≤ T) → 0 ≤ h (x T)) :
    IsFxTDoA fcl (fxtSuperlevelSet h) T Set.univ := by
  refine isFxTDoA_of_mem_Icc hT_pos fun _ _ x hx ↦
    ⟨fun _ _ ↦ Set.mem_univ _, T, ⟨hT_pos.le, le_rfl⟩, ?_⟩
  have hh_cont : ContinuousOn (h ∘ x) (Set.Icc 0 T) :=
    hCont.continuous.comp_continuousOn (hx.continuousOn.mono fun _ hs ↦ hs.1)
  have hδ_le : ∀ _ ∈ Set.Ico (0 : ℝ) T, δ ≤ 2 * α * (δ / (2 * α)) := fun _ _ ↦ by
    have : 2 * α * (δ / (2 * α)) = δ := by field_simp [hα.ne']
    linarith
  exact mem_fxtSuperlevelSet_iff.mpr (hreach x hh_cont
    (fxtBarrier_comp_hasDerivWithinAt (T := T) hCont hx) hδ_le
    (by simpa only [zero_add] using hT))

/-- Global subcritical fixed-time DoA soundness on `Set.univ` when the barrier inequality holds on
the entire state space. -/
theorem fxtDoA_of_globalFxtBarrier_subcritical {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ T : ℝ}
    (hCont : ContDiff ℝ 1 h) (hα : 0 < α) (hμ : 1 < μ)
    (hIneq : ∀ t, 0 ≤ t → ∀ x, ODE.fxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x))
    (hr_lb : -1 < δ / (2 * α)) (hr_ub : δ / (2 * α) < 1)
    (hT : ODE.fxtSettlingSubcritical α (δ / (2 * α)) μ ≤ T) :
    IsFxTDoA fcl (fxtSuperlevelSet h) T Set.univ :=
  fxtDoA_of_globalFxtBarrier_aux hCont hα
    ((ODE.fxtSettlingSubcritical_pos hα (zero_lt_one.trans hμ) hr_lb hr_ub).trans_le hT) hT
    fun x hh_cont hh_deriv hδ_le hT0 ↦
      ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_subcritical hα hμ hr_lb hr_ub
        hT0 hh_cont hh_deriv hδ_le (fun s hs ↦ hIneq s hs.1 (x s)) T ⟨hT0, le_rfl⟩

/-- Global zero-drift fixed-time DoA soundness on `Set.univ` when `δ / (2 * α) ≤ 0`,
`ODE.fxtSettlingZeroDrift α μ ≤ T`, and the barrier inequality holds on the entire state space. -/
theorem fxtDoA_of_globalFxtBarrier_zeroDrift {nx : ℕ}
    {fcl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nx)}
    {h : EuclideanSpace ℝ (Fin nx) → ℝ} {δ α μ T : ℝ}
    (hCont : ContDiff ℝ 1 h) (hα : 0 < α) (hμ : 1 < μ)
    (hIneq : ∀ t, 0 ≤ t → ∀ x, ODE.fxtBarrierRHS δ α μ (h x) ≤ fderiv ℝ h x (fcl t x))
    (hr : δ / (2 * α) ≤ 0)
    (hT : ODE.fxtSettlingZeroDrift α μ ≤ T) :
    IsFxTDoA fcl (fxtSuperlevelSet h) T Set.univ :=
  fxtDoA_of_globalFxtBarrier_aux hCont hα
    ((ODE.fxtSettlingZeroDrift_pos hα (zero_lt_one.trans hμ)).trans_le hT) hT
    fun x hh_cont hh_deriv hδ_le hT0 ↦
      ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_zeroDrift hα hμ hr
        hT0 hh_cont hh_deriv hδ_le (fun s hs ↦ hIneq s hs.1 (x s)) T ⟨hT0, le_rfl⟩

end RepairedFxtBarrierSoundness

/-! ## 3. Low-Level QP Feasibility, Uniqueness, and Policy -/

section LowLevelQP

/-- Pointwise primal feasibility of the low-level QP under boundary control authority `hbd`. -/
theorem lowLevelQP_feasible {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    {c α μ : ℝ} (hc : 0 < c) (hμ : 1 < μ)
    (hum : um ∈ polytopicInputSet Au bu)
    (hbd : ∀ x ∈ Metric.sphere zNext c, ∃ ul : EuclideanSpace ℝ (Fin nu),
      ul + um ∈ polytopicInputSet Au bu ∧
        0 ≤ lieDerivDrift plant zNext x +
          (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)) :
    ∀ x : EuclideanSpace ℝ (Fin nx),
      ∃ ul δ, IsLowLevelQPFeasible plant Au bu zNext x um c α μ ul δ := by
  intro x
  by_cases h0 : candidateBarrierH c zNext x = 0
  · have hxs : x ∈ Metric.sphere zNext c :=
      (mem_sphere_iff_candidateBarrierH_eq_zero hc.le).mpr h0
    obtain ⟨ul, hul_mem, hul_ineq⟩ := hbd x hxs
    refine ⟨ul, 0, isLowLevelQPFeasible_iff.mpr ⟨hul_mem, ?_⟩⟩
    rw [h0, ODE.fxtBarrierRHS_zero 0 α hμ]
    exact hul_ineq
  · let rhsVal : ℝ :=
      lieDerivDrift plant zNext x + (-⟪x - zNext, gMulVec (plant.inputMat x) (um + 0)⟫_ℝ)
    let δ : ℝ :=
      (α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 + 1 / μ) +
        α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 - 1 / μ) - rhsVal) /
      |candidateBarrierH c zNext x|
    refine ⟨0, δ, isLowLevelQPFeasible_iff.mpr ⟨by simpa only [zero_add] using hum, ?_⟩⟩
    rw [ODE.fxtBarrierRHS_def]
    have habs : |candidateBarrierH c zNext x| ≠ 0 := abs_ne_zero.mpr h0
    have hmul : δ * |candidateBarrierH c zNext x| =
        α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 + 1 / μ) +
          α * (max 0 (-candidateBarrierH c zNext x)) ^ (1 - 1 / μ) - rhsVal := by
      dsimp [δ]
      exact div_mul_cancel₀ _ habs
    linarith

/-- Existence and uniqueness of the packed optimal primal vector for the strictly convex low-level
QP. -/
theorem lowLevelQP_existsUnique_opt {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    {c α μ : ℝ} (cPen : ℝ) (hc : 0 < c) (hμ : 1 < μ)
    (hum : um ∈ polytopicInputSet Au bu)
    (hbd : ∀ x ∈ Metric.sphere zNext c, ∃ ul : EuclideanSpace ℝ (Fin nu),
      ul + um ∈ polytopicInputSet Au bu ∧
        0 ≤ lieDerivDrift plant zNext x +
          (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)) :
    ∀ x : EuclideanSpace ℝ (Fin nx),
      ∃! η : Sum (Fin nu) Unit → ℝ,
        Optimization.IsQPPrimalOpt
          (1 : Matrix (Sum (Fin nu) Unit) (Sum (Fin nu) Unit) ℝ)
          (lowLevelQPGrad cPen) (lowLevelQPMat plant Au zNext x c)
          (lowLevelQPRhs plant Au bu zNext x um c α μ) η := by
  intro x
  obtain ⟨ul, δ, hfeas⟩ := lowLevelQP_feasible plant Au bu zNext um hc hμ hum hbd x
  rw [isLowLevelQPFeasible_def] at hfeas
  exact Optimization.existsUnique_isQPPrimalOpt_of_posDef Matrix.PosDef.one
    (lowLevelQPGrad cPen) (lowLevelQPMat plant Au zNext x c)
    (lowLevelQPRhs plant Au bu zNext x um c α μ) ⟨qpVarPack ul δ, hfeas⟩

/-- Existence and uniqueness of the optimal pair `(ul, δ)` for `IsLowLevelQPOpt`. -/
theorem lowLevelQP_existsUnique_pair {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    {c α μ : ℝ} (cPen : ℝ) (hc : 0 < c) (hμ : 1 < μ)
    (hum : um ∈ polytopicInputSet Au bu)
    (hbd : ∀ x ∈ Metric.sphere zNext c, ∃ ul : EuclideanSpace ℝ (Fin nu),
      ul + um ∈ polytopicInputSet Au bu ∧
        0 ≤ lieDerivDrift plant zNext x +
          (-⟪x - zNext, gMulVec (plant.inputMat x) (um + ul)⟫_ℝ)) :
    ∀ x : EuclideanSpace ℝ (Fin nx),
      ∃! p : EuclideanSpace ℝ (Fin nu) × ℝ,
        IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ p.1 p.2 := by
  intro x
  obtain ⟨η, hη, hη_uniq⟩ :=
    lowLevelQP_existsUnique_opt plant Au bu zNext um cPen hc hμ hum hbd x
  refine ⟨(qpVarInput η, qpVarDelta η), ?_, ?_⟩
  · dsimp only
    rw [isLowLevelQPOpt_def, qpVarPack_eta]
    exact hη
  · intro q hq
    rw [isLowLevelQPOpt_def] at hq
    have hpack : qpVarPack q.1 q.2 = η := hη_uniq (qpVarPack q.1 q.2) hq
    refine Prod.ext ?_ ?_
    · simpa using congrArg qpVarInput hpack
    · simpa using congrArg qpVarDelta hpack

/-- Canonical deterministic optimizer `(ul*, δ*)` selected from the low-level QP. -/
noncomputable def optLowLevelPair {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) : EuclideanSpace ℝ (Fin nu) × ℝ := by
  classical
  exact if h : ∃ p : EuclideanSpace ℝ (Fin nu) × ℝ,
      IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ p.1 p.2
    then Classical.choose h else (0, 0)

/-- Definitional characterization of `optLowLevelPair`. -/
theorem optLowLevelPair_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) :
    optLowLevelPair plant Au bu zNext x um c cPen α μ = by
      classical
      exact if h : ∃ p : EuclideanSpace ℝ (Fin nu) × ℝ,
          IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ p.1 p.2
        then Classical.choose h else (0, 0) := rfl

/-- Optimal low-level control component $u_l^\star(x, u_m, z_{\mathrm{next}})$. -/
noncomputable def optLowLevelUl {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) : EuclideanSpace ℝ (Fin nu) :=
  (optLowLevelPair plant Au bu zNext x um c cPen α μ).1

/-- Optimal low-level slack component $\delta^\star(x, u_m, z_{\mathrm{next}})$. -/
noncomputable def optLowLevelDelta {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) : ℝ :=
  (optLowLevelPair plant Au bu zNext x um c cPen α μ).2

/-- Definitional characterization of `optLowLevelUl`. -/
theorem optLowLevelUl_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) :
    optLowLevelUl plant Au bu zNext x um c cPen α μ =
      (optLowLevelPair plant Au bu zNext x um c cPen α μ).1 := rfl

/-- Definitional characterization of `optLowLevelDelta`. -/
theorem optLowLevelDelta_def {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    (c cPen α μ : ℝ) :
    optLowLevelDelta plant Au bu zNext x um c cPen α μ =
      (optLowLevelPair plant Au bu zNext x um c cPen α μ).2 := rfl

/-- Under QP feasibility hypotheses, `(optLowLevelUl, optLowLevelDelta)` solves
`IsLowLevelQPOpt`. -/
theorem optLowLevelPair_isOpt {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    {c α μ : ℝ} (cPen : ℝ) (hc : 0 < c) (hμ : 1 < μ)
    (hum : um ∈ polytopicInputSet Au bu)
    (hbd : ∀ y ∈ Metric.sphere zNext c, ∃ ul : EuclideanSpace ℝ (Fin nu),
      ul + um ∈ polytopicInputSet Au bu ∧
        0 ≤ lieDerivDrift plant zNext y +
          (-⟪y - zNext, gMulVec (plant.inputMat y) (um + ul)⟫_ℝ)) :
    IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ
      (optLowLevelUl plant Au bu zNext x um c cPen α μ)
      (optLowLevelDelta plant Au bu zNext x um c cPen α μ) := by
  classical
  obtain ⟨p, hp, _⟩ :=
    lowLevelQP_existsUnique_pair plant Au bu zNext um cPen hc hμ hum hbd x
  have hex : ∃ q : EuclideanSpace ℝ (Fin nu) × ℝ,
      IsLowLevelQPOpt plant Au bu zNext x um c cPen α μ q.1 q.2 := ⟨p, hp⟩
  have hspec := Classical.choose_spec hex
  have hpair : optLowLevelPair plant Au bu zNext x um c cPen α μ = Classical.choose hex := by
    rw [optLowLevelPair_def, dite_eq_left hex]
  rw [optLowLevelUl_def, optLowLevelDelta_def, hpair]
  exact hspec

/-- Feasibility of `(optLowLevelUl, optLowLevelDelta)` for `IsLowLevelQPFeasible`. -/
theorem optLowLevelPair_feasible {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    {c α μ : ℝ} (cPen : ℝ) (hc : 0 < c) (hμ : 1 < μ)
    (hum : um ∈ polytopicInputSet Au bu)
    (hbd : ∀ y ∈ Metric.sphere zNext c, ∃ ul : EuclideanSpace ℝ (Fin nu),
      ul + um ∈ polytopicInputSet Au bu ∧
        0 ≤ lieDerivDrift plant zNext y +
          (-⟪y - zNext, gMulVec (plant.inputMat y) (um + ul)⟫_ℝ)) :
    IsLowLevelQPFeasible plant Au bu zNext x um c α μ
      (optLowLevelUl plant Au bu zNext x um c cPen α μ)
      (optLowLevelDelta plant Au bu zNext x um c cPen α μ) :=
  (optLowLevelPair_isOpt plant Au bu zNext x um cPen hc hμ hum hbd).feasible

/-- Total control `optLowLevelUl + um` lies in `polytopicInputSet Au bu`. -/
theorem optLowLevelUl_add_mem {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (zNext x : EuclideanSpace ℝ (Fin nx)) (um : EuclideanSpace ℝ (Fin nu))
    {c α μ : ℝ} (cPen : ℝ) (hc : 0 < c) (hμ : 1 < μ)
    (hum : um ∈ polytopicInputSet Au bu)
    (hbd : ∀ y ∈ Metric.sphere zNext c, ∃ ul : EuclideanSpace ℝ (Fin nu),
      ul + um ∈ polytopicInputSet Au bu ∧
        0 ≤ lieDerivDrift plant zNext y +
          (-⟪y - zNext, gMulVec (plant.inputMat y) (um + ul)⟫_ℝ)) :
    optLowLevelUl plant Au bu zNext x um c cPen α μ + um ∈ polytopicInputSet Au bu :=
  (isLowLevelQPFeasible_iff.mp
    (optLowLevelPair_feasible plant Au bu zNext x um cPen hc hμ hum hbd)).1

end LowLevelQP

/-! ## 4. High-Level MPC FTOCP Existence of Optimal Solution and Shifted Feasibility -/

section MPCExistenceAndShifting

private lemma continuous_toLp_euc (d : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private lemma continuous_ofLp_euc (d : ℕ) :
    Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).continuous

private lemma continuous_mulVec_ofLp {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d₂) ↦ M *ᵥ x.ofLp := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : EuclideanSpace ℝ (Fin d₂) ↦ ∑ j : Fin d₂, M i j * x.ofLp j
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp (continuous_ofLp_euc d₂))

private lemma continuous_quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, x.ofLp i * (M *ᵥ x.ofLp) i
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp (continuous_ofLp_euc d)).mul
      ((continuous_apply i).comp (continuous_mulVec_ofLp M))

/-- Continuity of the predicted MPC state `mpcStateSeq Abar Bbar p.1 p.2 k` in `(z0, v)`. -/
theorem continuous_mpcStateSeq {nx nu N : ℕ}
    (Abar : Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Matrix (Fin nx) (Fin nu) ℝ)
    (k : Fin (N + 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) ↦
      mpcStateSeq Abar Bbar p.1 p.2 k) := by
  induction k using Fin.induction with
  | zero =>
    simpa [mpcStateSeq_zero] using continuous_fst
  | succ j ih =>
    simp_rw [mpcStateSeq_succ]
    refine (continuous_toLp_euc nx).comp ?_
    exact ((continuous_mulVec_ofLp Abar).comp ih).add
      ((continuous_mulVec_ofLp Bbar).comp ((continuous_apply j).comp continuous_snd))

/-- Continuity of the quadratic MPC objective `mpcCost P p.1 p.2` in `(z0, v)`. -/
theorem continuous_mpcCost {nx nu N : ℕ} (P : MpcProblem nx nu N) :
    Continuous (fun p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) ↦
      mpcCost P p.1 p.2) := by
  simp_rw [mpcCost_def]
  refine (continuous_finsetSum _ fun k _ ↦ ?_).add
    ((continuous_quadForm P.Qf).comp
      (continuous_mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) (Fin.last N)))
  exact ((continuous_quadForm P.Q).comp
      (continuous_mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) k.castSucc)).add
    ((continuous_quadForm P.R).comp ((continuous_apply k).comp continuous_snd))

/-- Closedness of the MPC feasible set `{p : (z0, v) | IsMpcFeasible P xCur p.1 p.2}` when `XT`,
`XF`, and `Um` are closed. -/
theorem isClosed_isMpcFeasible {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hXT : IsClosed P.XT) (hXF : IsClosed P.XF) (hUm : IsClosed P.Um)
    (xCur : EuclideanSpace ℝ (Fin nx)) :
    IsClosed {p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) |
      IsMpcFeasible P xCur p.1 p.2} := by
  let Abar := zohA P.A P.T
  let Bbar := zohB P.A P.B P.T
  have heq :
      {p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) |
        IsMpcFeasible P xCur p.1 p.2} =
      (⋂ k : Fin N, {p | ‖mpcStateSeq Abar Bbar p.1 p.2 k.succ -
          mpcStateSeq Abar Bbar p.1 p.2 k.castSucc‖ ≤ P.d - P.c}) ∩
      (⋂ k : Fin N, {p | mpcStateSeq Abar Bbar p.1 p.2 k.castSucc ∈
          P.XT.pontryaginDiff (Metric.closedBall 0 P.c)}) ∩
      (⋂ k : Fin N, {p | p.2 k ∈ P.Um}) ∩
      {p | p.1 - xCur ∈ Metric.closedBall 0 P.c} ∩
      {p | mpcStateSeq Abar Bbar p.1 p.2 (Fin.last N) ∈ P.XF} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isMpcFeasible_iff]
    exact ⟨fun h ↦ ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩,
      fun h ↦ ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [heq]
  have h1 : IsClosed (⋂ k : Fin N, {p : EuclideanSpace ℝ (Fin nx) ×
      (Fin N → EuclideanSpace ℝ (Fin nu)) |
      ‖mpcStateSeq Abar Bbar p.1 p.2 k.succ -
        mpcStateSeq Abar Bbar p.1 p.2 k.castSucc‖ ≤ P.d - P.c}) :=
    isClosed_iInter fun k ↦ isClosed_le
      ((continuous_mpcStateSeq Abar Bbar k.succ).sub
        (continuous_mpcStateSeq Abar Bbar k.castSucc)).norm continuous_const
  have h2 : IsClosed (⋂ k : Fin N, {p : EuclideanSpace ℝ (Fin nx) ×
      (Fin N → EuclideanSpace ℝ (Fin nu)) |
      mpcStateSeq Abar Bbar p.1 p.2 k.castSucc ∈
        P.XT.pontryaginDiff (Metric.closedBall 0 P.c)}) :=
    isClosed_iInter fun k ↦ (Set.isClosed_pontryaginDiff _ hXT).preimage
      (continuous_mpcStateSeq Abar Bbar k.castSucc)
  have h3 : IsClosed (⋂ k : Fin N, {p : EuclideanSpace ℝ (Fin nx) ×
      (Fin N → EuclideanSpace ℝ (Fin nu)) | p.2 k ∈ P.Um}) :=
    isClosed_iInter fun k ↦ hUm.preimage ((continuous_apply k).comp continuous_snd)
  have h4 : IsClosed {p : EuclideanSpace ℝ (Fin nx) ×
      (Fin N → EuclideanSpace ℝ (Fin nu)) |
      p.1 - xCur ∈ Metric.closedBall 0 P.c} :=
    Metric.isClosed_closedBall.preimage (continuous_fst.sub continuous_const)
  have h5 : IsClosed {p : EuclideanSpace ℝ (Fin nx) ×
      (Fin N → EuclideanSpace ℝ (Fin nu)) |
      mpcStateSeq Abar Bbar p.1 p.2 (Fin.last N) ∈ P.XF} :=
    hXF.preimage (continuous_mpcStateSeq Abar Bbar (Fin.last N))
  exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma mpcCost_ge_input_term {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hQ : P.Q.PosSemidef) (hQf : P.Qf.PosSemidef) (hR : P.R.PosDef)
    (z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu)) (k : Fin N) :
    (v k).ofLp ⬝ᵥ (P.R *ᵥ (v k).ofLp) ≤ mpcCost P z0 v := by
  let z := mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
  have hQ_nn : ∀ j : Fin N, 0 ≤ (z j.castSucc).ofLp ⬝ᵥ (P.Q *ᵥ (z j.castSucc).ofLp) :=
    fun j ↦ by simpa using hQ.dotProduct_mulVec_nonneg _
  have hQf_nn : 0 ≤ (z (Fin.last N)).ofLp ⬝ᵥ (P.Qf *ᵥ (z (Fin.last N)).ofLp) := by
    simpa using hQf.dotProduct_mulVec_nonneg _
  have hR_nn : ∀ j : Fin N, 0 ≤ (v j).ofLp ⬝ᵥ (P.R *ᵥ (v j).ofLp) := fun j ↦ by
    simpa using hR.posSemidef.dotProduct_mulVec_nonneg _
  have hsum_Q : 0 ≤ ∑ j : Fin N, (z j.castSucc).ofLp ⬝ᵥ (P.Q *ᵥ (z j.castSucc).ofLp) :=
    Finset.sum_nonneg fun j _ ↦ hQ_nn j
  have hk_le_sum : (v k).ofLp ⬝ᵥ (P.R *ᵥ (v k).ofLp) ≤
      ∑ j : Fin N, (v j).ofLp ⬝ᵥ (P.R *ᵥ (v j).ofLp) :=
    Finset.single_le_sum (fun j _ ↦ hR_nn j) (Finset.mem_univ k)
  rw [mpcCost_def]
  change (v k).ofLp ⬝ᵥ (P.R *ᵥ (v k).ofLp) ≤
    (∑ j : Fin N, ((z j.castSucc).ofLp ⬝ᵥ (P.Q *ᵥ (z j.castSucc).ofLp) +
      (v j).ofLp ⬝ᵥ (P.R *ᵥ (v j).ofLp))) +
      (z (Fin.last N)).ofLp ⬝ᵥ (P.Qf *ᵥ (z (Fin.last N)).ofLp)
  rw [Finset.sum_add_distrib]
  linarith

private lemma mpcSublevel_isCompact {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hXT : IsClosed P.XT) (hXF : IsClosed P.XF) (hUm : IsClosed P.Um)
    (hQ : P.Q.PosSemidef) (hQf : P.Qf.PosSemidef) (hR : P.R.PosDef)
    (xCur : EuclideanSpace ℝ (Fin nx)) (α : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) |
      IsMpcFeasible P xCur p.1 p.2 ∧ mpcCost P p.1 p.2 ≤ α} := by
  let S : Set (EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu))) :=
    {p | IsMpcFeasible P xCur p.1 p.2 ∧ mpcCost P p.1 p.2 ≤ α}
  have hS_closed : IsClosed S :=
    (isClosed_isMpcFeasible hXT hXF hUm xCur).inter
      (isClosed_le (continuous_mpcCost P) continuous_const)
  obtain ⟨μ, hμ, hray⟩ := Optimization.exists_pos_le_dotProduct_mulVec_of_posDef hR
  let M : ℝ := max (‖xCur‖ + P.c) (Real.sqrt (max 0 (α / μ)))
  let K : Set (EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu))) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin nx)) M ×ˢ
      Set.pi Set.univ fun _ : Fin N ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin nu)) M
  have hS_sub : S ⊆ K := by
    intro p hp
    refine ⟨?_, fun k _ ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hz0 : ‖p.1 - xCur‖ ≤ P.c := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp.1.2.2.2.1
      have htri : ‖p.1‖ ≤ ‖p.1 - xCur‖ + ‖xCur‖ := by
        simpa [sub_add_cancel] using norm_add_le (p.1 - xCur) xCur
      exact (htri.trans (by linarith)).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hk_le_cost : (p.2 k).ofLp ⬝ᵥ (P.R *ᵥ (p.2 k).ofLp) ≤ α :=
        (mpcCost_ge_input_term hQ hQf hR p.1 p.2 k).trans hp.2
      have hdot_sq : (p.2 k).ofLp ⬝ᵥ (p.2 k).ofLp = ‖p.2 k‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      have hnorm_sq : μ * ‖p.2 k‖ ^ 2 ≤ α := by
        rw [← hdot_sq]
        exact (hray (p.2 k).ofLp).trans hk_le_cost
      have hle_div : ‖p.2 k‖ ^ 2 ≤ max 0 (α / μ) :=
        ((le_div_iff₀' hμ).mpr hnorm_sq).trans (le_max_right _ _)
      have hnorm_le : ‖p.2 k‖ ≤ Real.sqrt (max 0 (α / μ)) := by
        rw [← Real.sqrt_sq (norm_nonneg (p.2 k))]
        exact Real.sqrt_le_sqrt hle_div
      exact hnorm_le.trans (le_max_right _ _)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall _ M).prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ M)
  exact hK_compact.of_isClosed_subset hS_closed hS_sub

/-- Existence of an optimal solution `(z0, v)` for any feasible MPC FTOCP with closed constraint
sets, positive semidefinite state weights, and positive definite input weight. -/
theorem mpc_exists_optimal {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hXT : IsClosed P.XT) (hXF : IsClosed P.XF) (hUm : IsClosed P.Um)
    (hQ : P.Q.PosSemidef) (hQf : P.Qf.PosSemidef) (hR : P.R.PosDef)
    {xCur : EuclideanSpace ℝ (Fin nx)}
    (hfeas : ∃ z0 v, IsMpcFeasible P xCur z0 v) :
    ∃ z0 v, IsMpcOptimal P xCur z0 v := by
  obtain ⟨z0₀, v₀, h0⟩ := hfeas
  let α : ℝ := mpcCost P z0₀ v₀
  let f : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) → ℝ :=
    fun p ↦ mpcCost P p.1 p.2
  let S : Set (EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu))) :=
    {p | IsMpcFeasible P xCur p.1 p.2 ∧ mpcCost P p.1 p.2 ≤ α}
  have hS_compact : IsCompact S :=
    mpcSublevel_isCompact hXT hXF hUm hQ hQf hR xCur α
  obtain ⟨pStar, hpStar, hmin⟩ :=
    hS_compact.exists_isMinOn ⟨(z0₀, v₀), h0, le_rfl⟩ (continuous_mpcCost P).continuousOn
  refine ⟨pStar.1, pStar.2, hpStar.1, fun z0' v' hfeas' ↦ ?_⟩
  by_cases hle : mpcCost P z0' v' ≤ α
  · have hmem : (z0', v') ∈ S := ⟨hfeas', hle⟩
    have hle_p : f pStar ≤ f (z0', v') := hmin hmem
    exact hle_p
  · exact hpStar.2.trans (not_le.mp hle).le

/-- Canonical deterministic optimal MPC pair `(z0*, v*)` at state `xCur`. -/
noncomputable def optMpcPair {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (xCur : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)) := by
  classical
  exact if h : ∃ p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)),
      IsMpcOptimal P xCur p.1 p.2
    then Classical.choose h else (0, 0)

/-- Definitional characterization of `optMpcPair`. -/
theorem optMpcPair_def {nx nu N : ℕ} (P : MpcProblem nx nu N)
    (xCur : EuclideanSpace ℝ (Fin nx)) :
    optMpcPair P xCur = by
      classical
      exact if h : ∃ p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)),
          IsMpcOptimal P xCur p.1 p.2
        then Classical.choose h else (0, 0) := rfl

/-- Under existence hypotheses, `optMpcPair P xCur` satisfies `IsMpcOptimal`. -/
theorem optMpcPair_isOptimal {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hXT : IsClosed P.XT) (hXF : IsClosed P.XF) (hUm : IsClosed P.Um)
    (hQ : P.Q.PosSemidef) (hQf : P.Qf.PosSemidef) (hR : P.R.PosDef)
    {xCur : EuclideanSpace ℝ (Fin nx)}
    (hfeas : ∃ z0 v, IsMpcFeasible P xCur z0 v) :
    IsMpcOptimal P xCur (optMpcPair P xCur).1 (optMpcPair P xCur).2 := by
  classical
  obtain ⟨z0, v, hopt⟩ := mpc_exists_optimal (P := P) hXT hXF hUm hQ hQf hR hfeas
  have hex : ∃ p : EuclideanSpace ℝ (Fin nx) × (Fin N → EuclideanSpace ℝ (Fin nu)),
      IsMpcOptimal P xCur p.1 p.2 := ⟨(z0, v), hopt⟩
  have hspec := Classical.choose_spec hex
  have heq : optMpcPair P xCur = Classical.choose hex := by
    rw [optMpcPair_def, dite_eq_left hex]
  rw [heq]
  exact hspec

private lemma mpcStateSeq_shifted {nx nu N : ℕ}
    (Abar : Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Matrix (Fin nx) (Fin nu) ℝ)
    (z0 : EuclideanSpace ℝ (Fin nx)) (v : Fin N → EuclideanSpace ℝ (Fin nu))
    (hN : 0 < N) :
    let z1 := mpcStateSeq Abar Bbar z0 v ⟨1, Nat.succ_lt_succ hN⟩
    let vShift : Fin N → EuclideanSpace ℝ (Fin nu) :=
      fun k ↦ if hk : k.1 + 1 < N then v ⟨k.1 + 1, hk⟩ else 0
    (∀ k : Fin N, mpcStateSeq Abar Bbar z1 vShift k.castSucc =
      mpcStateSeq Abar Bbar z0 v ⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩) ∧
    (mpcStateSeq Abar Bbar z1 vShift (Fin.last N) =
      WithLp.toLp 2 (Abar *ᵥ (mpcStateSeq Abar Bbar z0 v (Fin.last N)).ofLp)) := by
  intro z1 vShift
  have hstep : ∀ m (hm : m ≤ N), mpcStateSeq Abar Bbar z1 vShift ⟨m, Nat.lt_succ_of_le hm⟩ =
      if hmN : m < N then mpcStateSeq Abar Bbar z0 v ⟨m + 1, Nat.succ_lt_succ hmN⟩
      else WithLp.toLp 2 (Abar *ᵥ (mpcStateSeq Abar Bbar z0 v (Fin.last N)).ofLp) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [dite_eq_left hN]
      exact mpcStateSeq_zero Abar Bbar z1 vShift
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have ih_m := ih hm_lt.le
      rw [dite_eq_left hm_lt] at ih_m
      have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (N + 1)) =
          (⟨m, hm_lt⟩ : Fin N).succ := rfl
      rw [hsucc, mpcStateSeq_succ]
      change WithLp.toLp 2
        (Abar *ᵥ (mpcStateSeq Abar Bbar z1 vShift ⟨m, Nat.lt_succ_of_le hm_lt.le⟩).ofLp +
          Bbar *ᵥ (vShift ⟨m, hm_lt⟩).ofLp) = _
      rw [ih_m]
      by_cases hm1 : m + 1 < N
      · rw [dite_eq_left hm1]
        have hv : vShift ⟨m, hm_lt⟩ = v ⟨m + 1, hm1⟩ := by
          dsimp [vShift]; exact dite_eq_left hm1
        rw [hv]
        have hsucc' : (⟨m + 1 + 1, Nat.succ_lt_succ hm1⟩ : Fin (N + 1)) =
            (⟨m + 1, hm1⟩ : Fin N).succ := rfl
        rw [hsucc', mpcStateSeq_succ]
        rfl
      · have hm_eq : m + 1 = N := le_antisymm hm (not_lt.mp hm1)
        rw [dite_eq_right hm1]
        have hv : vShift ⟨m, hm_lt⟩ = 0 := by
          dsimp [vShift]; exact dite_eq_right hm1
        rw [hv, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero]
        have hfin : (⟨m + 1, Nat.succ_lt_succ hm_lt⟩ : Fin (N + 1)) = Fin.last N :=
          Fin.ext hm_eq
        rw [hfin]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk := hstep k.1 k.isLt.le
    rw [dite_eq_left k.isLt] at hk
    exact hk
  · have hlast := hstep N le_rfl
    rw [dite_eq_right (lt_irrefl N)] at hlast
    exact hlast

/-- Recursive shifted feasibility for the MPC FTOCP under `AssumInvarianceRepaired P`. -/
theorem mpc_shifted_feasible {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hN : 0 < N) (hinv : AssumInvarianceRepaired P)
    {xCur xNext z0 : EuclideanSpace ℝ (Fin nx)} {v : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMpcFeasible P xCur z0 v)
    (hxNext : xNext ∈ tubeC (mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
      ⟨1, Nat.succ_lt_succ hN⟩) P.c) :
    let vShift : Fin N → EuclideanSpace ℝ (Fin nu) :=
      fun k ↦ if hk : k.1 + 1 < N then v ⟨k.1 + 1, hk⟩ else 0
    IsMpcFeasible P xNext
      (mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v ⟨1, Nat.succ_lt_succ hN⟩)
      vShift := by
  intro vShift
  let Abar := zohA P.A P.T
  let Bbar := zohB P.A P.B P.T
  let z1 := mpcStateSeq Abar Bbar z0 v ⟨1, Nat.succ_lt_succ hN⟩
  obtain ⟨hshift, hlast⟩ := mpcStateSeq_shifted Abar Bbar z0 v hN
  rw [isMpcFeasible_iff] at hfeas ⊢
  obtain ⟨hdiff, hXT, hUm, _, hXF⟩ := hfeas
  obtain ⟨⟨hXF_sub, hXF_inv⟩, hXF_step, h0_Um⟩ := hinv
  have hshift_succ : ∀ k : Fin N,
      mpcStateSeq Abar Bbar z1 vShift k.succ =
        if hk : k.1 + 1 < N then mpcStateSeq Abar Bbar z0 v (⟨k.1 + 1, hk⟩ : Fin N).succ
        else WithLp.toLp 2 (Abar *ᵥ (mpcStateSeq Abar Bbar z0 v (Fin.last N)).ofLp) := by
    intro k
    by_cases hk : k.1 + 1 < N
    · rw [dite_eq_left hk]
      have hk1 : k.succ = (⟨k.1 + 1, hk⟩ : Fin N).castSucc := by
        ext; rfl
      rw [hk1, hshift ⟨k.1 + 1, hk⟩]
      rfl
    · have hk_eq : k.1 + 1 = N := le_antisymm k.isLt (not_lt.mp hk)
      rw [dite_eq_right hk]
      have hlast_k : k.succ = Fin.last N := by ext; exact hk_eq
      rw [hlast_k, hlast]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · rw [hshift k, hshift_succ k]
    by_cases hk : k.1 + 1 < N
    · rw [dite_eq_left hk]
      exact hdiff ⟨k.1 + 1, hk⟩
    · rw [dite_eq_right hk]
      have hk_eq : k.1 + 1 = N := le_antisymm k.isLt (not_lt.mp hk)
      have hcast : (⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (N + 1)) = Fin.last N := by
        ext; exact hk_eq
      rw [hcast, norm_sub_rev]
      exact hXF_step _ hXF
  · rw [hshift k]
    by_cases hk : k.1 + 1 < N
    · exact hXT ⟨k.1 + 1, hk⟩
    · have hk_eq : k.1 + 1 = N := le_antisymm k.isLt (not_lt.mp hk)
      have hcast : (⟨k.1 + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (N + 1)) = Fin.last N := by
        ext; exact hk_eq
      rw [hcast]
      exact hXF_sub hXF
  · dsimp [vShift]
    split_ifs with hk
    · exact hUm ⟨k.1 + 1, hk⟩
    · exact h0_Um
  · rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
    exact mem_tubeC_iff.mp hxNext
  · rw [hlast]
    exact hXF_inv _ hXF

end MPCExistenceAndShifting

/-! ## 5. Repaired Lemma 1 and Lemma 2 -/

section ClosedLoopTubeLemmas

private lemma fxtDoaRadius_fxtBarR_eq {v k μ : ℝ}
    (hv : 0 < v) (hk₀ : 0 < k) (hμ : 1 < μ) (hv_le : v ≤ k ^ μ) :
    ODE.fxtDoaRadius (ODE.fxtBarR v k μ) k μ = v := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  set y : ℝ := v ^ (1 / μ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hv _
  have hy_pow : y ^ μ = v := by
    dsimp [y]
    rw [← Real.rpow_mul hv.le, one_div_mul_cancel hμ_pos.ne', Real.rpow_one]
  have hy_le_k : y ≤ k := by
    rw [← Real.rpow_le_rpow_iff hy_pos.le hk₀.le hμ_pos, hy_pow]
    exact hv_le
  set t : ℝ := y / k
  have ht_pos : 0 < t := div_pos hy_pos hk₀
  have hr_eq : ODE.fxtBarR v k μ = (t + t⁻¹) / 2 := by
    rw [ODE.fxtBarR_def]
    dsimp [t, y]
    field_simp [hk₀.ne', hy_pos.ne']
  have hsq_eq : (ODE.fxtBarR v k μ) ^ 2 - 1 = ((t⁻¹ - t) / 2) ^ 2 := by
    rw [hr_eq]
    field_simp [ht_pos.ne']
    ring
  have ht_le_one : t ≤ 1 := (div_le_one hk₀).mpr hy_le_k
  have hdiff_nn : 0 ≤ (t⁻¹ - t) / 2 := by
    have ht_le_inv : t ≤ t⁻¹ := by nlinarith [mul_inv_cancel₀ ht_pos.ne']
    linarith
  have hsqrt : Real.sqrt ((ODE.fxtBarR v k μ) ^ 2 - 1) = (t⁻¹ - t) / 2 := by
    rw [hsq_eq, Real.sqrt_sq hdiff_nn]
  rw [ODE.fxtDoaRadius_def, hsqrt, hr_eq]
  have hsub : (t + t⁻¹) / 2 - (t⁻¹ - t) / 2 = t := by ring
  rw [hsub, ← Real.mul_rpow hk₀.le ht_pos.le]
  have hkt : k * t = y := by dsimp [t]; field_simp [hk₀.ne']
  rw [hkt, hy_pow]

/-- On interval `[(i - 1) * T, i * T]`, the low-level QP controller `ul* + um` keeps `x(t)` in
`tubeD (zSeq i) d`, drives `x(i * T)` into `tubeC (zSeq i) c`, and satisfies left continuity at
`i * T`. -/
theorem lemma_doa_rM {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (Um : Set (EuclideanSpace ℝ (Fin nu)))
    (T c d cPen α μ k : ℝ)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin nx)) (umSeq : ℕ → EuclideanSpace ℝ (Fin nu))
    (i : ℕ) (hi : 0 < i)
    (xStart : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (hT : 0 < T) (hc : 0 < c) (hcd : c < d) (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hα : 0 < α) (hα_lb : μ * k / ((1 - k) * T) ≤ α) (hv_le : (d ^ 2 - c ^ 2) / 2 ≤ k ^ μ)
    (hum_mem : umSeq i ∈ Um) (hUm_sub : Um ⊆ polytopicInputSet Au bu)
    (hbd : AssumQPFeasBd plant Au bu Um zSeq c)
    (hx0 : xStart ∈ tubeD (zSeq i) d)
    (hsol : IsIntervalSol
      (closedLoopField plant (fun _ y ↦
        optLowLevelUl plant Au bu (zSeq i) y (umSeq i) c cPen α μ + umSeq i))
      (((i : ℝ) - 1) * T) ((i : ℝ) * T) xStart x)
    (hrM : ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
      optLowLevelDelta plant Au bu (zSeq i) (x t) (umSeq i) c cPen α μ / (2 * α) ≤
        ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ) :
    (∀ t ∈ Set.Icc (((i : ℝ) - 1) * T) ((i : ℝ) * T), x t ∈ tubeD (zSeq i) d) ∧
      x ((i : ℝ) * T) ∈ tubeC (zSeq i) c ∧
      Filter.Tendsto x (nhdsWithin ((i : ℝ) * T) (Set.Iio ((i : ℝ) * T)))
        (nhds (x ((i : ℝ) * T))) := by
  let a : ℝ := ((i : ℝ) - 1) * T
  let b : ℝ := (i : ℝ) * T
  have hba : b - a = T := by dsimp [a, b]; ring
  have hab : a < b := by linarith
  let v : ℝ := (d ^ 2 - c ^ 2) / 2
  have hd_pos : 0 < d := hc.trans hcd
  have hv_pos : 0 < v := by
    dsimp [v]
    nlinarith
  let rM : ℝ := ODE.fxtBarR v k μ
  have hrM_ge1 : 1 ≤ rM := ODE.fxtBarR_ge_one hv_pos hk₀ hμ
  have hdoa_eq : ODE.fxtDoaBound rM k μ = v := by
    rw [ODE.fxtDoaBound_of_one_le hrM_ge1]
    exact fxtDoaRadius_fxtBarR_eq hv_pos hk₀ hμ hv_le
  let h := candidateBarrierH c (zSeq i)
  have hh_cont : ContinuousOn (h ∘ x) (Set.Icc a b) :=
    (contDiff_candidateBarrierH c (zSeq i)).continuous.comp_continuousOn hsol.2.1
  have hha : -ODE.fxtDoaBound rM k μ ≤ h (x a) := by
    rw [hdoa_eq, hsol.1]
    exact (mem_tubeD_iff_candidateBarrierH_ge hd_pos.le).mp hx0
  let uCtrl : ℝ → EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu) :=
    fun _ y ↦ optLowLevelUl plant Au bu (zSeq i) y (umSeq i) c cPen α μ + umSeq i
  let h' : ℝ → ℝ := fun s ↦ -⟪x s - zSeq i, closedLoopField plant uCtrl s (x s)⟫_ℝ
  have hh_deriv : ∀ s ∈ Set.Ico a b, HasDerivWithinAt (h ∘ x) (h' s) (Set.Ici s) s := by
    intro s hs
    have hfd := (hasFDerivAt_candidateBarrierH c (zSeq i) (x s)).comp_hasDerivWithinAt s
      (hsol.2.2 s hs)
    refine hfd.congr_deriv ?_
    dsimp [h', h, uCtrl]
    simp only [neg_apply, InnerProductSpace.toDual_apply_apply]
  have hδ_le : ∀ s ∈ Set.Ico a b,
      optLowLevelDelta plant Au bu (zSeq i) (x s) (umSeq i) c cPen α μ ≤ 2 * α * rM := by
    intro s hs
    rw [mul_comm (2 * α) rM]
    exact (div_le_iff₀ (by positivity : 0 < 2 * α)).mp (hrM s hs)
  have hh_le : ∀ s ∈ Set.Ico a b,
      ODE.fxtBarrierRHS
        (optLowLevelDelta plant Au bu (zSeq i) (x s) (umSeq i) c cPen α μ) α μ (h (x s)) ≤
      h' s := by
    intro s _
    have hfeas := optLowLevelPair_feasible plant Au bu (zSeq i) (x s) (umSeq i) (α := α) cPen hc hμ
      (hUm_sub hum_mem) (fun y hy ↦ hbd i hi y hy (umSeq i) hum_mem)
    rw [isLowLevelQPFeasible_iff] at hfeas
    have hEq : h' s = lieDerivDrift plant (zSeq i) (x s) +
        (-⟪x s - zSeq i, gMulVec (plant.inputMat (x s))
          (umSeq i + optLowLevelUl plant Au bu (zSeq i) (x s) (umSeq i) c cPen α μ)⟫_ℝ) := by
      dsimp [h', uCtrl]
      rw [closedLoopField_def, inner_add_right, lieDerivDrift_def, add_comm (umSeq i)]
      ring
    rw [hEq]
    exact hfeas.2
  have hstay := ODE.neg_fxtDoaBound_le_of_hasDerivWithinAt_fxtBarrierRHS hα hμ hk₀ hk₁
    hh_cont hha hh_deriv hδ_le hh_le
  have hT_reach : a + ODE.fxtSettlingSublevel α μ k ≤ b := by
    rw [ODE.fxtSettlingSublevel_def]
    have h1k : 0 < 1 - k := sub_pos.mpr hk₁
    have hsettle : μ * k / (α * (1 - k)) ≤ T := by
      rw [div_le_iff₀ (mul_pos hα h1k)]
      rw [div_le_iff₀ (mul_pos h1k hT)] at hα_lb
      linarith
    linarith
  have hreach := ODE.nonneg_of_hasDerivWithinAt_fxtBarrierRHS_sublevel hα hμ hk₀ hk₁ hha hT_reach
    hh_cont hh_deriv hδ_le hh_le b ⟨hT_reach, le_rfl⟩
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · exact (mem_tubeD_iff_candidateBarrierH_ge hd_pos.le).mpr (hdoa_eq ▸ hstay t ht)
  · exact (mem_tubeC_iff_candidateBarrierH_nonneg hc.le).mpr hreach
  · have hcont_b : ContinuousWithinAt x (Set.Icc a b) b := hsol.2.1 b ⟨hab.le, le_rfl⟩
    have hmem : Set.Icc a b ∈ nhdsWithin b (Set.Iio b) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, hab, fun s hs ↦ ⟨hs.1.le, hs.2.le⟩⟩
    exact hcont_b.tendsto.mono_left (nhdsWithin_le_iff.mpr hmem)

/-- Interval `AssumLowLevelRepaired` bridge: given `AssumLowLevelRepaired` for a low-level pair
`(ulStar, δStar)` agreeing with `(optLowLevelUl, optLowLevelDelta)` along `x` on
`[(i - 1) * T, i * T)`, `x(t)` remains in `tubeD (zSeq i) d` on `[(i - 1) * T, i * T]`, enters
`tubeC (zSeq i) c` at `i * T`, and is left-continuous at `i * T`. -/
theorem lemma_doa_rM_of_assumLowLevelRepaired {nx nu m : ℕ} (plant : ControlAffinePlant nx nu)
    (Au : Matrix (Fin m) (Fin nu) ℝ) (bu : Fin m → ℝ)
    (Um : Set (EuclideanSpace ℝ (Fin nu)))
    (T c d cPen α μ k : ℝ)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin nx)) (umSeq : ℕ → EuclideanSpace ℝ (Fin nu))
    (ulStar : ℝ → EuclideanSpace ℝ (Fin nu)) (δStar : ℝ → ℝ)
    (i : ℕ) (hi : 0 < i)
    (xStart : EuclideanSpace ℝ (Fin nx)) (x : ℝ → EuclideanSpace ℝ (Fin nx))
    (hLow : AssumLowLevelRepaired T c d α μ k ulStar δStar)
    (hum_mem : umSeq i ∈ Um) (hUm_sub : Um ⊆ polytopicInputSet Au bu)
    (hbd : AssumQPFeasBd plant Au bu Um zSeq c)
    (hx0 : xStart ∈ tubeD (zSeq i) d)
    (hsol : IsIntervalSol
      (closedLoopField plant (fun t _ ↦ ulStar t + umSeq i))
      (((i : ℝ) - 1) * T) ((i : ℝ) * T) xStart x)
    (hAgree : ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
      ulStar t = optLowLevelUl plant Au bu (zSeq i) (x t) (umSeq i) c cPen α μ ∧
        δStar t = optLowLevelDelta plant Au bu (zSeq i) (x t) (umSeq i) c cPen α μ) :
    (∀ t ∈ Set.Icc (((i : ℝ) - 1) * T) ((i : ℝ) * T), x t ∈ tubeD (zSeq i) d) ∧
      x ((i : ℝ) * T) ∈ tubeC (zSeq i) c ∧
      Filter.Tendsto x (nhdsWithin ((i : ℝ) * T) (Set.Iio ((i : ℝ) * T)))
        (nhds (x ((i : ℝ) * T))) := by
  obtain ⟨hT, hc, hcd, hμ, hk₀, hk₁, hα, hα_lb, hv_le, hInt⟩ := hLow
  have ⟨_, _, hδ⟩ := hInt i hi
  have hsol' : IsIntervalSol
      (closedLoopField plant (fun _ y ↦
        optLowLevelUl plant Au bu (zSeq i) y (umSeq i) c cPen α μ + umSeq i))
      (((i : ℝ) - 1) * T) ((i : ℝ) * T) xStart x := by
    refine ⟨hsol.1, hsol.2.1, fun s hs ↦ ?_⟩
    have hd := hsol.2.2 s hs
    have hu_eq : ulStar s = optLowLevelUl plant Au bu (zSeq i) (x s) (umSeq i) c cPen α μ :=
      (hAgree s hs).1
    simpa [closedLoopField_def, hu_eq] using hd
  have hrM : ∀ t ∈ Set.Ico (((i : ℝ) - 1) * T) ((i : ℝ) * T),
      optLowLevelDelta plant Au bu (zSeq i) (x t) (umSeq i) c cPen α μ / (2 * α) ≤
        ODE.fxtBarR ((d ^ 2 - c ^ 2) / 2) k μ := by
    intro t ht
    rw [← (hAgree t ht).2]
    exact hδ t ht
  exact lemma_doa_rM plant Au bu Um T c d cPen α μ k zSeq umSeq i hi xStart x
    hT hc hcd hμ hk₀ hk₁ hα hα_lb hv_le hum_mem hUm_sub hbd hx0 hsol' hrM

/-- MPC feasibility at step `0` implies the current state `xCur` lies in `tubeD zNext P.d` for the
first predicted reference state `zNext`. -/
theorem lemma_mpc_feasibility_implications {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hN : 0 < N) {xCur z0 zNext : EuclideanSpace ℝ (Fin nx)}
    {v : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMpcFeasible P xCur z0 v)
    (hzNext : zNext = mpcStateSeq (zohA P.A P.T) (zohB P.A P.B P.T) z0 v
      ⟨1, Nat.succ_lt_succ hN⟩) :
    xCur ∈ tubeD zNext P.d := by
  rw [isMpcFeasible_iff] at hfeas
  have h0_diff := hfeas.1 ⟨0, hN⟩
  have hsucc : (⟨0, hN⟩ : Fin N).succ = ⟨1, Nat.succ_lt_succ hN⟩ := rfl
  have hcast : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
  rw [hsucc, hcast, mpcStateSeq_zero, ← hzNext] at h0_diff
  have hxc : ‖xCur - z0‖ ≤ P.c := by
    rw [norm_sub_rev]
    simpa [Metric.mem_closedBall, dist_zero_right] using hfeas.2.2.2.1
  rw [mem_tubeD_iff]
  have htri : ‖xCur - zNext‖ ≤ ‖xCur - z0‖ + ‖z0 - zNext‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (xCur - z0) (z0 - zNext)
  rw [norm_sub_rev zNext z0] at h0_diff
  linarith

/-- Continuous-time reference bridge for Lemma 2 (``):
combining exact ZOH discretization `eq_zoh_of_isRefSegment` (Eq. (10)) with
`lemma_mpc_feasibility_implications`, if the MPC problem (11) is feasible at `x (i * P.T)` with
predicted initial state `z0 = z (i * P.T)` and reference segment `IsRefSegment P.A P.B P.T i z
zMinus (v ⟨0, hN⟩)`, then `x (i * P.T) ∈ tubeD zMinus P.d`. -/
theorem lemma_mpc_feasibility_implications_of_isRefSegment {nx nu N : ℕ} {P : MpcProblem nx nu N}
    (hN : 0 < N) (i : ℕ) {z : ℝ → EuclideanSpace ℝ (Fin nx)}
    {xCur z0 zMinus : EuclideanSpace ℝ (Fin nx)}
    {v : Fin N → EuclideanSpace ℝ (Fin nu)}
    (hfeas : IsMpcFeasible P xCur z0 v)
    (hz0 : z ((i : ℝ) * P.T) = z0)
    (hseg : IsRefSegment P.A P.B P.T i z zMinus (v ⟨0, hN⟩)) :
    xCur ∈ tubeD zMinus P.d := by
  refine lemma_mpc_feasibility_implications hN hfeas ?_
  rw [eq_zoh_of_isRefSegment hseg, hz0]
  have hsucc : (⟨1, Nat.succ_lt_succ hN⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).succ := rfl
  have hcast : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
  rw [hsucc, mpcStateSeq_succ, hcast, mpcStateSeq_zero]

end ClosedLoopTubeLemmas

end Papers.arxiv_2103_03695

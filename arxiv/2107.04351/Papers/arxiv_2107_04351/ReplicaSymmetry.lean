module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2107_04351.CriticalCurve
public import Papers.arxiv_2107_04351.VariationalLimit

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Phase Classification, Replica Symmetry, and Specific Relative Entropy

Formalization of the subgraph-count phase classification and coexistence multiplier (Theorem 1.5),
the convex-minorant criterion for ensemble equivalence (Lemma 3.1), replica symmetry and uniqueness
of the constant graphon entropy minimizer in the Lubetzky–Zhao region (Definition 1.7), and the
exact formula together with second-order boundary Taylor asymptotics for the limiting specific
relative entropy `s_∞` (Theorem 1.8) from `arXiv:2107.04351`, all proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2107_04351

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal NNReal Topology unitInterval Asymptotics

private theorem half_I_mem_Ioo : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
private theorem halfI_val : (halfI : ℝ) = 1 / 2 := rfl
private theorem nonempty_graphonSpaceI : Nonempty GraphonSpaceI :=
  ⟨SeparationQuotient.mk (Graphon.const volume 0)⟩
private theorem rpow_k_inv {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : (u ^ k) ^ (1 / k) = u := by
  rw [← Real.rpow_mul hu, mul_one_div_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_k {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : (x ^ (1 / k)) ^ k = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk.ne', Real.rpow_one]

/-! ### 1. Theorem 1.5 and Lemma 3.1 -/

private theorem limitingFreeEnergy_zero {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : limitingFreeEnergy F 0 = Real.log 2 / 2 := by
  have : Nonempty GraphonSpaceI := nonempty_graphonSpaceI
  rw [limitingFreeEnergy_def]
  refine le_antisymm (ciSup_le fun x ↦ by linarith [(graphonEntropy_mem_Icc x).1]) ?_
  have h := le_ciSup (bddAbove_limitingFreeEnergy F 0)
    (SeparationQuotient.mk (Graphon.const (volume : Measure I) halfI))
  rwa [zero_mul, zero_sub, graphonEntropy_const, halfI_val, bernoulliEntropy_half, neg_neg] at h

private theorem lFun_le_limitingFreeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    lFun θ (F.edgeFinset.card : ℝ) u ≤ limitingFreeEnergy F θ := by
  have h := le_ciSup (bddAbove_limitingFreeEnergy F θ)
    (SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨u, hu⟩))
  rw [homDensityOnSpace_mk, homDensity_const, graphonEntropy_const] at h
  rwa [limitingFreeEnergy_def, lFun_def, Real.rpow_natCast]

/-- Nonnegativity of limiting canonical multipliers above the Erdős–Rényi density `(1/2)^k`. -/
theorem isMaxOn_limitingFreeEnergy_nonneg {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {T₀ θ₀ : ℝ}
    (hT : (1 / 2 : ℝ) ^ F.edgeFinset.card ≤ T₀)
    (hmax : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀) :
    0 ≤ θ₀ := by
  by_contra hneg; push Not at hneg
  have h0 : 0 * T₀ - limitingFreeEnergy F 0 ≤ θ₀ * T₀ - limitingFreeEnergy F θ₀ := hmax (mem_univ 0)
  rw [zero_mul, zero_sub, limitingFreeEnergy_zero] at h0
  rcases hT.eq_or_lt with rfl | hgt
  · have hd := hasDerivAt_lFun (θ := θ₀) (k := (F.edgeFinset.card : ℝ)) (u := 1 / 2) (by norm_num)
    rw [show Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 by norm_num, mul_zero, sub_zero] at hd
    have hderiv_neg :
        θ₀ * (F.edgeFinset.card : ℝ) * (1 / 2 : ℝ) ^ ((F.edgeFinset.card : ℝ) - 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (Nat.cast_pos.mpr hk))
        (Real.rpow_pos_of_pos (by norm_num) _)
    have hnear : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Ioo (-(1 / 2 : ℝ)) 0 :=
      eventually_nhdsWithin_iff.mpr <| Filter.mem_of_superset
        (Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
        fun t ht ht0 ↦ ⟨ht.1, ht0⟩
    obtain ⟨t, ht_slope, ht_mem⟩ :=
      ((hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hderiv_neg)).and hnear).exists
    have h1 : t⁻¹ * (lFun θ₀ (F.edgeFinset.card : ℝ) (1 / 2 + t) -
        lFun θ₀ (F.edgeFinset.card : ℝ) (1 / 2)) < 0 := by simpa [smul_eq_mul] using ht_slope
    have hpos_diff : lFun θ₀ (F.edgeFinset.card : ℝ) (1 / 2) <
        lFun θ₀ (F.edgeFinset.card : ℝ) (1 / 2 + t) := by nlinarith [inv_lt_zero.mpr ht_mem.2]
    have hle := lFun_le_limitingFreeEnergy F θ₀
      (show 1 / 2 + t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩)
    rw [lFun_half, Real.rpow_natCast] at hpos_diff; linarith
  · have hhalf := lFun_le_limitingFreeEnergy F θ₀ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
    rw [lFun_half, Real.rpow_natCast] at hhalf; nlinarith

private theorem specificRelativeEntropyVar_eq_zero_iff_isLMax {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card)
    {T₀ θ : ℝ} (hT₀ : T₀ ∈ Icc (0 : ℝ) 1) (hθ : 0 ≤ θ) :
    specificRelativeEntropyVar F T₀ θ = 0 ↔
      ∃ u : ℝ, IsLMax θ (F.edgeFinset.card : ℝ) u ∧ u ^ F.edgeFinset.card = T₀ := by
  have hk_pos : (0 : ℝ) < (F.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hk
  rw [specificRelativeEntropyVar_eq_zero_iff_exists_max F (nonempty_constrainedGraphons F hk hT₀) θ]
  refine ⟨fun ⟨x, hx, hmax⟩ ↦ ?_, fun ⟨u, hu, huT⟩ ↦ ?_⟩
  · have hpsi_eq : limitingFreeEnergy F θ - Real.log 2 / 2 =
        ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate (1 / 2) (u : ℝ)) := by
      rw [limitingFreeEnergy_eq_sup_rate_add, add_sub_cancel_right]
      exact DenseGraphLimits.chatterjeeDiaconis_sup_eq (μ := (volume : Measure I))
        F hθ half_I_mem_Ioo hk
    have hx_rate : θ * homDensityOnSpace F x - graphonRateOnSpace (1 / 2) x =
        ⨆ u : I, (θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate (1 / 2) (u : ℝ)) := by
      rw [← hpsi_eq, ← hmax, graphonEntropy_def]; ring
    obtain ⟨u, rfl, hu_max⟩ := DenseGraphLimits.chatterjeeDiaconis_eq_const_of_isMax
      (μ := (volume : Measure I)) F hθ half_I_mem_Ioo hk hx_rate
    rw [mem_constrainedGraphons, homDensityOnSpace_mk, homDensity_const] at hx
    refine ⟨(u : ℝ), (isLMax_iff_eq_lSup hk_pos).mpr ⟨u.2, ?_⟩, hx⟩
    rw [← limitingFreeEnergy_eq_lSup F hk hθ, lFun_def, Real.rpow_natCast,
      bernoulliEntropy_eq_bernoulliRate_sub]; linarith
  · have hu_mem : u ∈ Icc (0 : ℝ) 1 := ((isLMax_def _ _ _).mp hu).1
    refine ⟨SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨u, hu_mem⟩), ?_, ?_⟩
    · rw [mem_constrainedGraphons, homDensityOnSpace_mk, homDensity_const]; exact huT
    · rw [homDensityOnSpace_mk, homDensity_const, graphonEntropy_const,
        limitingFreeEnergy_eq_lSup F hk hθ, ← hu.lFun_eq_lSup, lFun_def, Real.rpow_natCast]

/-- **Theorem 1.5(a)** (`thm:subgraph`): characterization of ensemble equivalence and uniqueness
of the canonical multiplier whenever a 1D maximizer realizes `T₀`. -/
theorem thm_subgraph_a {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hk : 1 ≤ F.edgeFinset.card) {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1)
    (hmax : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀) :
    (specificRelativeEntropyVar F T₀ θ₀ = 0 ↔
        ∃ θ' ≥ 0, ∃ u : ℝ, IsLMax θ' (F.edgeFinset.card : ℝ) u ∧ u ^ F.edgeFinset.card = T₀) ∧
      (∀ θ' ≥ 0, ∀ u : ℝ, IsLMax θ' (F.edgeFinset.card : ℝ) u → u ^ F.edgeFinset.card = T₀ →
        θ₀ = θ') := by
  have hk_pos : (0 : ℝ) < (F.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hk
  have hθ₀ : 0 ≤ θ₀ := isMaxOn_limitingFreeEnergy_nonneg F hk hT₀.1 hmax
  have hT₀_Icc : T₀ ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hT₀.1, hT₀.2.le⟩
  have huniq : ∀ θ' ≥ 0, ∀ u : ℝ, IsLMax θ' (F.edgeFinset.card : ℝ) u →
      u ^ F.edgeFinset.card = T₀ → θ₀ = θ' := fun θ' hθ' u hu huT ↦ by
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ((isLMax_def _ _ _).mp hu).1
    have hge : θ' * T₀ - limitingFreeEnergy F θ' ≤ θ₀ * T₀ - limitingFreeEnergy F θ₀ :=
      hmax (mem_univ θ')
    have hpsi_θ' : limitingFreeEnergy F θ' = θ' * T₀ - bernoulliEntropy u := by
      rw [limitingFreeEnergy_eq_lSup F hk hθ', ← hu.lFun_eq_lSup, lFun_def, Real.rpow_natCast, huT]
    have hpsi_θ₀ : θ₀ * T₀ - bernoulliEntropy u ≤ limitingFreeEnergy F θ₀ := by
      have h := lFun_le_limitingFreeEnergy F θ₀ hu_mem; rwa [lFun_def, Real.rpow_natCast, huT] at h
    have heq_l : lFun θ₀ (F.edgeFinset.card : ℝ) u = lSup θ₀ (F.edgeFinset.card : ℝ) := by
      rw [← limitingFreeEnergy_eq_lSup F hk hθ₀, lFun_def, Real.rpow_natCast, huT]; linarith
    have hu₀ : IsLMax θ₀ (F.edgeFinset.card : ℝ) u :=
      (isLMax_iff_eq_lSup hk_pos).mpr ⟨hu_mem, heq_l⟩
    rw [← isLMax_phiFun_eq hk_pos hθ₀ hu₀, isLMax_phiFun_eq hk_pos hθ' hu]
  refine ⟨⟨fun h0 ↦ ?_, fun ⟨θ', hθ', u, hu, huT⟩ ↦ ?_⟩, huniq⟩
  · obtain ⟨u, hu, huT⟩ := (specificRelativeEntropyVar_eq_zero_iff_isLMax F hk hT₀_Icc hθ₀).mp h0
    exact ⟨θ₀, hθ₀, u, hu, huT⟩
  · rw [huniq θ' hθ' u hu huT]
    exact (specificRelativeEntropyVar_eq_zero_iff_isLMax F hk hT₀_Icc hθ').mpr ⟨u, hu, huT⟩

private theorem limitingFreeEnergy_thetaHat_eq {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) :
    limitingFreeEnergy F (thetaHat (F.edgeFinset.card : ℝ)) =
      thetaHat (F.edgeFinset.card : ℝ) * tOne (F.edgeFinset.card : ℝ) -
        bernoulliEntropy (qOne (F.edgeFinset.card : ℝ)) ∧
    limitingFreeEnergy F (thetaHat (F.edgeFinset.card : ℝ)) =
      thetaHat (F.edgeFinset.card : ℝ) * tTwo (F.edgeFinset.card : ℝ) -
        bernoulliEntropy (qTwo (F.edgeFinset.card : ℝ)) := by
  have hk : 1 ≤ F.edgeFinset.card := by
    have h1 : (1 : ℝ) ≤ (F.edgeFinset.card : ℝ) := (kZero_spec.1.trans hgt).le
    exact_mod_cast h1
  have hq1 : IsLMax (thetaHat _) _ (qOne _) :=
    (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inl (qOne_def _))
  have hq2 : IsLMax (thetaHat _) _ (qTwo _) :=
    (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inr (qTwo_def _))
  refine ⟨?_, ?_⟩
  · rw [limitingFreeEnergy_eq_lSup F hk (thetaHat_pos hgt).le, ← hq1.lFun_eq_lSup, lFun_def,
      ← tOne_def]
  · rw [limitingFreeEnergy_eq_lSup F hk (thetaHat_pos hgt).le, ← hq2.lFun_eq_lSup, lFun_def,
      ← tTwo_def]

/-- Complete phase-regime characterization for breaking of ensemble equivalence (**Theorem 1.5**):
for `e(F) ≤ kZero`, ensemble equivalence always holds on `[(1/2)^k, 1)`; for `e(F) > kZero`,
breaking occurs iff `T₀ ∈ (T₁(k), T₂(k))`, in which case `θ₀ = thetaHat k`. -/
theorem thm_subgraph_bee_iff {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hk : 1 ≤ F.edgeFinset.card) {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1)
    (hmax : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀) :
    ((F.edgeFinset.card : ℝ) ≤ kZero → specificRelativeEntropyVar F T₀ θ₀ = 0) ∧
      (kZero < (F.edgeFinset.card : ℝ) →
        (specificRelativeEntropyVar F T₀ θ₀ ≠ 0 ↔
          T₀ ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ))) ∧
        (specificRelativeEntropyVar F T₀ θ₀ ≠ 0 → θ₀ = thetaHat (F.edgeFinset.card : ℝ))) := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hk1 : (1 : ℝ) ≤ (F.edgeFinset.card : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (by positivity) hT₀.1
  have hT₀_Icc : T₀ ∈ Icc (0 : ℝ) 1 := ⟨hT₀_pos.le, hT₀.2.le⟩
  have hθ₀ : 0 ≤ θ₀ := isMaxOn_limitingFreeEnergy_nonneg F hk hT₀.1 hmax
  set u₀ : ℝ := T₀ ^ (1 / k)
  have hu₀_pow : u₀ ^ F.edgeFinset.card = T₀ := by
    rw [← Real.rpow_natCast]; exact rpow_inv_k hk0 hT₀_pos.le
  have hu₀_Ico : u₀ ∈ Ico (1 / 2 : ℝ) 1 := ⟨by
    have h1 := Real.rpow_le_rpow (by positivity) hT₀.1 (one_div_pos.mpr hk0).le
    rwa [← Real.rpow_natCast, rpow_k_inv hk0 (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1,
    Real.rpow_lt_one hT₀_pos.le hT₀.2 (one_div_pos.mpr hk0)⟩
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨hφ_nn, hφ_max⟩ := forall_exists_theta_isLMax_of_le_kZero hk1 hle hu₀_Ico
    exact (thm_subgraph_a F hk hT₀ hmax).1.mpr ⟨phiFun k u₀, hφ_nn, u₀, hφ_max, hu₀_pow⟩
  · have hiff : specificRelativeEntropyVar F T₀ θ₀ ≠ 0 ↔ T₀ ∈ Ioo (tOne k) (tTwo k) := by
      rw [ne_eq, ← not_iff_not, not_not, (thm_subgraph_a F hk hT₀ hmax).1]
      refine ⟨fun ⟨θ', hθ', u, hu, huT⟩ hmem ↦ ?_, fun hnot ↦ ?_⟩
      · have hu_mem : u ∈ Icc (0 : ℝ) 1 := ((isLMax_def _ _ _).mp hu).1
        have hu_eq : u = u₀ := by
          have h1 := congrArg (fun x : ℝ ↦ x ^ (1 / k)) huT
          rwa [← Real.rpow_natCast, rpow_k_inv hk0 hu_mem.1] at h1
        have hu_Ioo : u ∈ Ioo (qOne k) (qTwo k) := by
          rw [hu_eq, ← tOne_rpow_inv hgt, ← tTwo_rpow_inv hgt]
          exact ⟨Real.rpow_lt_rpow (lt_trans (Real.rpow_pos_of_pos (by norm_num) k)
              (tOne_tTwo_chain hgt).1).le hmem.1 (one_div_pos.mpr hk0),
            Real.rpow_lt_rpow hT₀_pos.le hmem.2 (one_div_pos.mpr hk0)⟩
        rcases lt_trichotomy θ' (thetaHat k) with hlt | rfl | hgt'
        · have hu_b := (isLMax_iff_of_lt_thetaHat hgt hθ' hlt).mp hu
          have hlt_q1 : uOneBranch θ' k < qOne k := by
            rw [qOne_def]
            exact strictMonoOn_uOneBranch hgt ⟨hθ', (hlt.trans (thetaHat_mem_Ioo hgt).2).le⟩
              ⟨(thetaHat_pos hgt).le, (thetaHat_mem_Ioo hgt).2.le⟩ hlt
          linarith [hu_Ioo.1]
        · rcases (isLMax_iff_of_eq_thetaHat hgt).mp hu with h1 | h2
          · rw [← qOne_def] at h1; linarith [hu_Ioo.1]
          · rw [← qTwo_def] at h2; linarith [hu_Ioo.2]
        · have hu_b := (isLMax_iff_of_gt_thetaHat hgt hgt').mp hu
          have hgt_q2 : qTwo k < uTwoBranch θ' k := by
            rw [qTwo_def]
            exact strictMonoOn_uTwoBranch hgt (thetaHat_mem_Ioo hgt).1.le
              ((thetaHat_mem_Ioo hgt).1.trans hgt').le hgt'
          linarith [hu_Ioo.2]
      · have hconv := (jConvexEnvelope_eq_jFun_iff hgt hT₀_Icc).mpr hnot
        obtain ⟨hφ_nn, hsupp, _⟩ := jFun_support_of_jConvexEnvelope_eq hk1
          (show T₀ ∈ Ico ((1 / 2 : ℝ) ^ k) 1 by simpa [k] using hT₀) hconv
        refine ⟨phiFun k u₀, hφ_nn, u₀, (isLMax_def _ _ _).mpr ⟨⟨by linarith [hu₀_Ico.1],
          hu₀_Ico.2.le⟩, fun v hv ↦ ?_⟩, hu₀_pow⟩
        have hs : jFun k T₀ + phiFun k u₀ * (v ^ k - T₀) ≤ jFun k (v ^ k) :=
          hsupp (v ^ k) ⟨Real.rpow_nonneg hv.1 _, Real.rpow_le_one hv.1 hv.2 hk0.le⟩
        rw [jFun_rpow hk0 hv.1, jFun_def] at hs
        rw [lFun_def, lFun_def,
          show u₀ ^ (F.edgeFinset.card : ℝ) = T₀ from rpow_inv_k hk0 hT₀_pos.le]
        linarith
    refine ⟨hiff, fun hne ↦ ?_⟩
    have hmem : T₀ ∈ Ioo (tOne k) (tTwo k) := hiff.mp hne
    set a : ℝ := (tTwo k - T₀) / (tTwo k - tOne k)
    set b : ℝ := (T₀ - tOne k) / (tTwo k - tOne k)
    have hden : 0 < tTwo k - tOne k := sub_pos.mpr (tOne_tTwo_chain hgt).2.1
    have ha : 0 < a := div_pos (sub_pos.mpr hmem.2) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hmem.1) hden
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
    have hcomb : a * tOne k + b * tTwo k = T₀ := by dsimp [a, b]; field_simp [hden.ne']; ring
    have hq1_max : IsLMax (thetaHat k) k (qOne k) :=
      (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inl (qOne_def k))
    have hq2_max : IsLMax (thetaHat k) k (qTwo k) :=
      (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inr (qTwo_def k))
    have hq1_mem : qOne k ∈ Icc (0 : ℝ) 1 := ((isLMax_def _ _ _).mp hq1_max).1
    have hle1' : θ₀ * tOne k - bernoulliEntropy (qOne k) ≤ limitingFreeEnergy F θ₀ := by
      have h := lFun_le_limitingFreeEnergy F θ₀ hq1_mem; rwa [lFun_def, ← tOne_def] at h
    have hle2' : θ₀ * tTwo k - bernoulliEntropy (qTwo k) ≤ limitingFreeEnergy F θ₀ := by
      have h := lFun_le_limitingFreeEnergy F θ₀ ((isLMax_def _ _ _).mp hq2_max).1
      rwa [lFun_def, ← tTwo_def] at h
    obtain ⟨hhat1, hhat2⟩ := limitingFreeEnergy_thetaHat_eq F hgt
    have hmax_hat : thetaHat k * T₀ - limitingFreeEnergy F (thetaHat k) ≤
        θ₀ * T₀ - limitingFreeEnergy F θ₀ := hmax (mem_univ (thetaHat k))
    have hhat_val : thetaHat k * T₀ - limitingFreeEnergy F (thetaHat k) =
        a * bernoulliEntropy (qOne k) + b * bernoulliEntropy (qTwo k) := by
      linear_combination -a * hhat1 - b * hhat2 - thetaHat k * hcomb +
        limitingFreeEnergy F (thetaHat k) * hab
    have heq_comb : a * (limitingFreeEnergy F θ₀ - (θ₀ * tOne k - bernoulliEntropy (qOne k))) +
        b * (limitingFreeEnergy F θ₀ - (θ₀ * tTwo k - bernoulliEntropy (qTwo k))) ≤ 0 := by
      have hlin : a * (limitingFreeEnergy F θ₀ - (θ₀ * tOne k - bernoulliEntropy (qOne k))) +
          b * (limitingFreeEnergy F θ₀ - (θ₀ * tTwo k - bernoulliEntropy (qTwo k))) =
          limitingFreeEnergy F θ₀ - θ₀ * T₀ +
            (a * bernoulliEntropy (qOne k) + b * bernoulliEntropy (qTwo k)) := by
        linear_combination limitingFreeEnergy F θ₀ * hab - θ₀ * hcomb
      linarith
    have hzero : limitingFreeEnergy F θ₀ - (θ₀ * tOne k - bernoulliEntropy (qOne k)) = 0 :=
      (mul_eq_zero.mp (by nlinarith)).resolve_left ha.ne'
    have hq1_max₀ : IsLMax θ₀ k (qOne k) := (isLMax_iff_eq_lSup hk0).mpr
      ⟨hq1_mem, by rw [← limitingFreeEnergy_eq_lSup F hk hθ₀, lFun_def, ← tOne_def]; linarith⟩
    rw [← isLMax_phiFun_eq hk0 hθ₀ hq1_max₀, isLMax_phiFun_eq hk0 (thetaHat_pos hgt).le hq1_max]

/-- **Theorem 1.5(b)** (`thm:subgraph`): for `e(F) > kZero`, there exists a unique nonnegative
coexistence multiplier `θHat_val` such that every breaking regime point in `[(1/2)^k, 1)` has
limiting canonical multiplier equal to `θHat_val`. -/
theorem thm_subgraph_b {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hgt : kZero < (F.edgeFinset.card : ℝ)) :
    ∃! θHat_val : ℝ, 0 ≤ θHat_val ∧
      ∀ {T₀ θ₀ : ℝ}, T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 →
        IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀ →
        specificRelativeEntropyVar F T₀ θ₀ ≠ 0 → θ₀ = θHat_val := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := by
    have h1 : (1 : ℝ) ≤ (F.edgeFinset.card : ℝ) := (kZero_spec.1.trans hgt).le
    exact_mod_cast h1
  refine ⟨thetaHat k, ⟨(thetaHat_pos hgt).le, fun hT₀ hmax hne ↦
    ((thm_subgraph_bee_iff F hk hT₀ hmax).2 hgt).2 hne⟩, fun θ' ⟨_, hθ'⟩ ↦ ?_⟩
  set T₀ : ℝ := (tOne k + tTwo k) / 2
  have hchain := tOne_tTwo_chain hgt
  have hT₀_mem : T₀ ∈ Ioo (tOne k) (tTwo k) := ⟨by dsimp [T₀]; linarith, by dsimp [T₀]; linarith⟩
  have hT₀_Ico : T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 := by
    rw [← Real.rpow_natCast]
    exact ⟨by linarith [hchain.1, hT₀_mem.1], by linarith [hchain.2.2, hT₀_mem.2]⟩
  have hmax_hat : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ (thetaHat k) := by
    intro t _
    obtain ⟨hhat1, hhat2⟩ := limitingFreeEnergy_thetaHat_eq F hgt
    have hq1 : qOne k ∈ Icc (0 : ℝ) 1 :=
      ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inl (qOne_def k)))).1
    have hq2 : qTwo k ∈ Icc (0 : ℝ) 1 :=
      ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inr (qTwo_def k)))).1
    have hle1 := lFun_le_limitingFreeEnergy F t hq1
    have hle2 := lFun_le_limitingFreeEnergy F t hq2
    rw [lFun_def, ← tOne_def] at hle1; rw [lFun_def, ← tTwo_def] at hle2
    change t * T₀ - limitingFreeEnergy F t ≤ thetaHat k * T₀ - limitingFreeEnergy F (thetaHat k)
    dsimp [T₀]; linarith
  exact (hθ' hT₀_Ico hmax_hat
    ((((thm_subgraph_bee_iff F hk hT₀_Ico hmax_hat).2 hgt).1).mpr hT₀_mem)).symm

/-- **Lemma 3.1** (`lemma:convexminorantEE`): ensemble equivalence holds iff `J_k` agrees with its
convex minorant at `T₀`. -/
theorem lemma_convexminorantEE {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hk : 1 ≤ F.edgeFinset.card) {T₀ θ₀ : ℝ}
    (hT₀ : T₀ ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1)
    (hmax : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀) :
    specificRelativeEntropyVar F T₀ θ₀ = 0 ↔
      jConvexEnvelope (F.edgeFinset.card : ℝ) T₀ = jFun (F.edgeFinset.card : ℝ) T₀ := by
  have hT₀_Icc : T₀ ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hT₀.1, hT₀.2.le⟩
  by_cases hle : (F.edgeFinset.card : ℝ) ≤ kZero
  · simp [(thm_subgraph_bee_iff F hk hT₀ hmax).1 hle,
      jConvexEnvelope_eq_jFun_of_le_kZero hle T₀ hT₀_Icc]
  · push Not at hle
    rw [jConvexEnvelope_eq_jFun_iff hle hT₀_Icc,
      ← ((thm_subgraph_bee_iff F hk hT₀ hmax).2 hle).1, not_not]

/-! ### 2. Replica Symmetry and Lubetzky–Zhao Region (Definition 1.7) -/

/-- **Definition 1.7** (replica symmetry): every graphon with `t(F, x) ≥ T` has rate at least
`bernoulliRate p (T ^ (1 / e(F)))`. -/
def IsReplicaSymmetric {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (p T : ℝ) : Prop :=
  ∀ x : GraphonSpaceI, T ≤ homDensityOnSpace F x →
    bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) ≤ graphonRateOnSpace p x

/-- Definitional unfolding of `IsReplicaSymmetric`. -/
theorem isReplicaSymmetric_def {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (p T : ℝ) :
    IsReplicaSymmetric F p T ↔
      ∀ x : GraphonSpaceI, T ≤ homDensityOnSpace F x →
        bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) ≤ graphonRateOnSpace p x := by rfl

/-- Unique replica symmetry: `IsReplicaSymmetric F p T` and the constant graphon `T ^ (1 / e(F))`
is the unique minimizer of `graphonRateOnSpace p` on `{x | T ≤ t(F, x)}`. -/
def IsUniqueReplicaSymmetric {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (p T : ℝ) : Prop :=
  IsReplicaSymmetric F p T ∧
    ∀ x : GraphonSpaceI, T ≤ homDensityOnSpace F x →
      graphonRateOnSpace p x = bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) →
      ∃ hT : T ^ (1 / (F.edgeFinset.card : ℝ)) ∈ Icc (0 : ℝ) 1,
        x = SeparationQuotient.mk (Graphon.const (volume : Measure I)
          ⟨T ^ (1 / (F.edgeFinset.card : ℝ)), hT⟩)

/-- Definitional unfolding of `IsUniqueReplicaSymmetric`. -/
theorem isUniqueReplicaSymmetric_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (p T : ℝ) :
    IsUniqueReplicaSymmetric F p T ↔
      IsReplicaSymmetric F p T ∧
        ∀ x : GraphonSpaceI, T ≤ homDensityOnSpace F x →
          graphonRateOnSpace p x = bernoulliRate p (T ^ (1 / (F.edgeFinset.card : ℝ))) →
          ∃ hT : T ^ (1 / (F.edgeFinset.card : ℝ)) ∈ Icc (0 : ℝ) 1,
            x = SeparationQuotient.mk (Graphon.const (volume : Measure I)
              ⟨T ^ (1 / (F.edgeFinset.card : ℝ)), hT⟩) := by rfl

/-- The Lubetzky–Zhao replica-symmetric region for `F` at `p = 1 / 2`: `T ∈ [(1/2)^k, 1)` such
that `(T^(Δ/k), J_Δ(T^(Δ/k)))` lies on the convex minorant of `J_Δ`. -/
def InRSRegion {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (T : ℝ) : Prop :=
  T ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 ∧
    jConvexEnvelope (F.maxDegree : ℝ) (T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) =
      jFun (F.maxDegree : ℝ) (T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ)))

/-- Definitional unfolding of `InRSRegion`. -/
theorem inRSRegion_def {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (T : ℝ) :
    InRSRegion F T ↔
      T ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 ∧
        jConvexEnvelope (F.maxDegree : ℝ) (T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) =
          jFun (F.maxDegree : ℝ) (T ^ ((F.maxDegree : ℝ) / (F.edgeFinset.card : ℝ))) := by rfl

/-- When `Δ(F) ≤ kZero`, `InRSRegion F T` holds throughout `[(1/2)^e(F), 1)`. -/
theorem inRSRegion_iff_of_le_kZero {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hd : (F.maxDegree : ℝ) ≤ kZero) (T : ℝ) :
    InRSRegion F T ↔ T ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 := by
  rw [inRSRegion_def, jConvexEnvelope_of_le_kZero hd]; simp

/-- When `Δ(F) > kZero` and `1 ≤ e(F)`, `InRSRegion F T` is the union of the two intervals
`[(1/2)^k, q₁(Δ)^k]` and `[q₂(Δ)^k, 1)`. -/
theorem inRSRegion_iff_of_gt_kZero {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) (hd : kZero < (F.maxDegree : ℝ)) (T : ℝ) :
    InRSRegion F T ↔
      T ∈ Icc ((1 / 2 : ℝ) ^ F.edgeFinset.card) (qOne (F.maxDegree : ℝ) ^ F.edgeFinset.card) ∨
        T ∈ Ico (qTwo (F.maxDegree : ℝ) ^ F.edgeFinset.card) 1 := by
  set k : ℝ := (F.edgeFinset.card : ℝ); set d : ℝ := (F.maxDegree : ℝ)
  have hk0 : 0 < k := Nat.cast_pos.mpr hk
  have hd0 : 0 < d := lt_trans zero_lt_one (kZero_spec.1.trans hd)
  have hdk : 0 < d / k := div_pos hd0 hk0; have hkd : 0 < k / d := div_pos hk0 hd0
  have hch := qOne_qTwo_chain hd
  have hq1_pos : 0 < qOne d := by linarith [hch.1]
  have hq2_pos : 0 < qTwo d := by linarith [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1]
  have hq1_lt : qOne d ^ F.edgeFinset.card < 1 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_one hq1_pos.le
      (by linarith [hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2]) hk0
  have hq2_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < qTwo d ^ F.edgeFinset.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow (by norm_num)
      (by linarith [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1]) hk0
  have hpow1 : (qOne d ^ F.edgeFinset.card) ^ (d / k) = tOne d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq1_pos.le, mul_div_cancel₀ _ hk0.ne', tOne_def]
  have hpow2 : (qTwo d ^ F.edgeFinset.card) ^ (d / k) = tTwo d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq2_pos.le, mul_div_cancel₀ _ hk0.ne', tTwo_def]
  rw [inRSRegion_def]
  refine ⟨fun ⟨hT, hconv⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hT0 : 0 ≤ T := le_trans (by positivity) hT.1
    have hnot := (jConvexEnvelope_eq_jFun_iff hd
      ⟨Real.rpow_nonneg hT0 _, Real.rpow_le_one hT0 hT.2.le hdk.le⟩).mp hconv
    by_cases h1 : T ≤ qOne d ^ F.edgeFinset.card
    · exact Or.inl ⟨hT.1, h1⟩
    · push Not at h1
      have hge2 : tTwo d ≤ T ^ (d / k) :=
        not_lt.mp fun hlt2 ↦ hnot ⟨hpow1 ▸ Real.rpow_lt_rpow (by positivity) h1 hdk, hlt2⟩
      have h2 := Real.rpow_le_rpow (by rw [tTwo_def]; positivity) hge2 hkd.le
      rw [← hpow2, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hT0,
        div_mul_div_cancel₀ hk0.ne', div_self hd0.ne', Real.rpow_one, Real.rpow_one] at h2
      exact Or.inr ⟨h2, hT.2⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hT : T ∈ Ico ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 := ⟨h1, h2.trans_lt hq1_lt⟩
      have hTd_le : T ^ (d / k) ≤ tOne d :=
        hpow1 ▸ Real.rpow_le_rpow (le_trans (by positivity) hT.1) h2 hdk.le
      exact ⟨hT, jConvexEnvelope_of_not_mem_Ioo fun hm ↦ not_lt.mpr hTd_le hm.1⟩
    · have hTd_ge : tTwo d ≤ T ^ (d / k) :=
        hpow2 ▸ Real.rpow_le_rpow (by positivity) h1 hdk.le
      exact ⟨⟨hq2_gt.le.trans h1, h2⟩,
        jConvexEnvelope_of_not_mem_Ioo fun hm ↦ not_lt.mpr hTd_ge hm.2⟩

/-- Replica symmetry and uniqueness of the constant graphon entropy minimizer throughout
`InRSRegion F T` (for `T > (1 / 2) ^ e(F)`), via Lubetzky–Zhao. -/
theorem unique_graphonEntropy_minimizer_of_inRSRegion {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) (hd : 1 ≤ F.maxDegree) {T : ℝ}
    (hRS : InRSRegion F T) (hT_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < T) :
    IsUniqueReplicaSymmetric F (1 / 2) T ∧
      (∀ x : GraphonSpaceI, T ≤ homDensityOnSpace F x →
        jFun (F.edgeFinset.card : ℝ) T ≤ graphonEntropy x) ∧
      (∀ x : GraphonSpaceI, T ≤ homDensityOnSpace F x →
        graphonEntropy x = jFun (F.edgeFinset.card : ℝ) T →
        ∃ hT : T ^ (1 / (F.edgeFinset.card : ℝ)) ∈ Icc (0 : ℝ) 1,
          x = SeparationQuotient.mk (Graphon.const (volume : Measure I)
            ⟨T ^ (1 / (F.edgeFinset.card : ℝ)), hT⟩)) := by
  set k : ℝ := (F.edgeFinset.card : ℝ); set d : ℝ := (F.maxDegree : ℝ)
  have hk0 : 0 < k := Nat.cast_pos.mpr hk
  have hd1 : (1 : ℝ) ≤ (F.maxDegree : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < d := by linarith
  obtain ⟨hT_Ico, hconv⟩ := (inRSRegion_def F T).mp hRS
  have hT_pos : 0 < T := lt_of_le_of_lt (by positivity) hT_gt
  have hT_Icc : T ∈ Icc ((1 / 2 : ℝ) ^ F.edgeFinset.card) 1 := ⟨hT_Ico.1, hT_Ico.2.le⟩
  set x₀ : ℝ := T ^ (d / k)
  have hx₀_rpow : x₀ ^ (1 / d) = T ^ (1 / k) := by
    dsimp [x₀]
    rw [← Real.rpow_mul hT_pos.le, show d / k * (1 / d) = 1 / k by field_simp [hd0.ne', hk0.ne']]
  have hx₀_gt : (1 / 2 : ℝ) ^ d < x₀ := by
    have h1 : ((1 / 2 : ℝ) ^ F.edgeFinset.card) ^ (d / k) = (1 / 2 : ℝ) ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk0.ne']
    rw [← h1]; exact Real.rpow_lt_rpow (by positivity) hT_gt (div_pos hd0 hk0)
  obtain ⟨_, hsupp, huniq⟩ := jFun_support_of_jConvexEnvelope_eq hd1
    ⟨hx₀_gt.le, Real.rpow_lt_one hT_pos.le hT_Ico.2 (div_pos hd0 hk0)⟩ hconv
  set s : ℝ := phiFun d (x₀ ^ (1 / d))
  have hs_pos : 0 < s := phiFun_pos hd0 ⟨by
    rw [hx₀_rpow]
    have h1 := Real.rpow_lt_rpow (by positivity) hT_gt (one_div_pos.mpr hk0)
    rwa [← Real.rpow_natCast, rpow_k_inv hk0 (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1,
    by rw [hx₀_rpow]; exact Real.rpow_lt_one hT_pos.le hT_Ico.2 (one_div_pos.mpr hk0)⟩
  have hsupp_rate : ∀ y ∈ Icc (0 : ℝ) 1,
      bernoulliRate (1 / 2) (T ^ (1 / k)) + s * (y - x₀) ≤ bernoulliRate (1 / 2) (y ^ (1 / d)) := by
    intro y hy; have h1 := hsupp y hy
    rw [jFun_def, jFun_def, hx₀_rpow, bernoulliEntropy_eq_bernoulliRate_sub,
      bernoulliEntropy_eq_bernoulliRate_sub] at h1; linarith
  have hRS_lb : IsReplicaSymmetric F (1 / 2) T := fun x hx ↦
    DenseGraphLimits.lubetzkyZhao_graphonRateOnSpace_ge (μ := (volume : Measure I))
      F half_I_mem_Ioo hk hd hT_Icc
      ⟨⟨convex_Icc 0 1, fun a _ b _ u v _ _ huv ↦ le_of_eq <| by
        simp only [smul_eq_mul]
        linear_combination -(bernoulliRate (1 / 2) (T ^ (1 / k)) - s * x₀) * huv⟩, hsupp_rate⟩
      (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      (by simp [x₀, k, d]) x hx
  have hRS_uniq : IsUniqueReplicaSymmetric F (1 / 2) T := ⟨hRS_lb, fun x hxT hxmin ↦ by
    set x₁ : ℝ := if x₀ = tOne d then tTwo d else tOne d
    have huniq_rate : ∀ y ∈ Icc (0 : ℝ) 1,
        bernoulliRate (1 / 2) (T ^ (1 / k)) + s * (y - x₀) = bernoulliRate (1 / 2) (y ^ (1 / d)) →
        y = x₀ ∨ y = x₁ := fun y hy heq ↦ by
      have h1 : jFun d x₀ + s * (y - x₀) = jFun d y := by
        rw [jFun_def, jFun_def, hx₀_rpow, bernoulliEntropy_eq_bernoulliRate_sub,
          bernoulliEntropy_eq_bernoulliRate_sub]; linarith
      rcases (huniq y hy).mp h1 with rfl | ⟨hk_gt, h0t, hyt⟩
      · exact Or.inl rfl
      · rcases h0t with h01 | h02 <;> rcases hyt with hy1 | hy2
        · exact Or.inl (hy1.trans h01.symm)
        · exact Or.inr (by simp [x₁, h01, hy2, d])
        · exact Or.inr (by
            have hne12 : x₀ ≠ tOne d := by rw [h02]; exact (tOne_tTwo_chain hk_gt).2.1.ne'
            simp [x₁, hne12, hy1, d])
        · exact Or.inl (hy2.trans h02.symm)
    exact ⟨⟨Real.rpow_nonneg hT_pos.le _, Real.rpow_le_one hT_pos.le hT_Ico.2.le (by positivity)⟩,
      DenseGraphLimits.lubetzkyZhao_unique_minimizer (μ := (volume : Measure I))
        F half_I_mem_Ioo hk hd hT_Icc hs_pos hsupp_rate huniq_rate hxT hxmin⟩⟩
  refine ⟨hRS_uniq, fun x hxT ↦ ?_, fun x hxT hxmin ↦ ?_⟩
  · have h1 := hRS_lb x hxT
    rw [graphonEntropy_def, jFun_def, bernoulliEntropy_eq_bernoulliRate_sub]; linarith
  · exact hRS_uniq.2 x hxT (by
      rw [graphonEntropy_def, jFun_def, bernoulliEntropy_eq_bernoulliRate_sub] at hxmin; linarith)

/-- Corollary: `IsReplicaSymmetric F (1 / 2) T` whenever `InRSRegion F T` and
`T > (1 / 2) ^ e(F)`. -/
theorem isReplicaSymmetric_of_inRSRegion {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) (hd : 1 ≤ F.maxDegree) {T : ℝ}
    (hRS : InRSRegion F T) (hT_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < T) :
    IsReplicaSymmetric F (1 / 2) T :=
  (unique_graphonEntropy_minimizer_of_inRSRegion F hk hd hRS hT_gt).1.1

/-! ### 3. Theorem 1.8: Exact Specific Relative Entropy and Boundary Asymptotics -/

private theorem card_edgeFinset_ge_one_of_kZero_lt {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) : 1 ≤ F.edgeFinset.card := by
  have h1 : (1 : ℝ) ≤ (F.edgeFinset.card : ℝ) := (kZero_spec.1.trans hgt).le
  exact_mod_cast h1

/-- When `e(F) > kZero` and `Δ(F) < e(F)`, a right neighborhood of `tOne (e(F))` lies in
`(tOne (e(F)), tTwo (e(F))) ∩ InRSRegion F`. -/
theorem eventually_inRSRegion_nhdsGT_tOne {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ))
    (hdk : F.maxDegree < F.edgeFinset.card) :
    ∀ᶠ T in 𝓝[>] (tOne (F.edgeFinset.card : ℝ)),
      T ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)) ∧
        InRSRegion F T := by
  set k : ℝ := (F.edgeFinset.card : ℝ); set d : ℝ := (F.maxDegree : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := card_edgeFinset_ge_one_of_kZero_lt F hgt
  have hk0 : 0 < k := Nat.cast_pos.mpr hk
  have hchain := tOne_tTwo_chain hgt
  by_cases hd : d ≤ kZero
  · filter_upwards [Ioo_mem_nhdsGT hchain.2.1] with T hT
    refine ⟨hT, (inRSRegion_iff_of_le_kZero F hd T).mpr ?_⟩
    rw [← Real.rpow_natCast]
    exact ⟨(hchain.1.trans hT.1).le, hT.2.trans hchain.2.2⟩
  · push Not at hd
    have hdk' : d < k := Nat.cast_lt.mpr hdk
    have hq_lt : qOne k < qOne d := strictAntiOn_qOne hd hgt hdk'
    have hq_pos : 0 < qOne k := by linarith [(qOne_qTwo_chain hgt).1]
    have ht1_lt : tOne k < qOne d ^ F.edgeFinset.card := by
      rw [tOne_def, ← Real.rpow_natCast]
      exact Real.rpow_lt_rpow hq_pos.le hq_lt hk0
    filter_upwards [Ioo_mem_nhdsGT (lt_min hchain.2.1 ht1_lt)] with T hT
    have hT_Ioo : T ∈ Ioo (tOne k) (tTwo k) := ⟨hT.1, hT.2.trans_le (min_le_left _ _)⟩
    refine ⟨hT_Ioo, (inRSRegion_iff_of_gt_kZero F hk hd T).mpr (Or.inl ?_)⟩
    rw [← Real.rpow_natCast]
    exact ⟨(hchain.1.trans hT.1).le, (hT.2.trans_le (min_le_right _ _)).le⟩

/-- When `e(F) > kZero` and `Δ(F) < e(F)`, a left neighborhood of `tTwo (e(F))` lies in
`(tOne (e(F)), tTwo (e(F))) ∩ InRSRegion F`. -/
theorem eventually_inRSRegion_nhdsLT_tTwo {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ))
    (hdk : F.maxDegree < F.edgeFinset.card) :
    ∀ᶠ T in 𝓝[<] (tTwo (F.edgeFinset.card : ℝ)),
      T ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)) ∧
        InRSRegion F T := by
  set k : ℝ := (F.edgeFinset.card : ℝ); set d : ℝ := (F.maxDegree : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := card_edgeFinset_ge_one_of_kZero_lt F hgt
  have hk0 : 0 < k := Nat.cast_pos.mpr hk
  have hchain := tOne_tTwo_chain hgt
  by_cases hd : d ≤ kZero
  · filter_upwards [Ioo_mem_nhdsLT hchain.2.1] with T hT
    refine ⟨hT, (inRSRegion_iff_of_le_kZero F hd T).mpr ?_⟩
    rw [← Real.rpow_natCast]
    exact ⟨(hchain.1.trans hT.1).le, hT.2.trans hchain.2.2⟩
  · push Not at hd
    have hdk' : d < k := Nat.cast_lt.mpr hdk
    have hq_lt : qTwo d < qTwo k := strictMonoOn_qTwo hd hgt hdk'
    have hchd := qOne_qTwo_chain hd
    have hq_pos : 0 < qTwo d := by
      linarith [hchd.1, hchd.2.1, hchd.2.2.1, hchd.2.2.2.1, hchd.2.2.2.2.1]
    have ht2_gt : qTwo d ^ F.edgeFinset.card < tTwo k := by
      rw [tTwo_def, ← Real.rpow_natCast]
      exact Real.rpow_lt_rpow hq_pos.le hq_lt hk0
    filter_upwards [Ioo_mem_nhdsLT (max_lt hchain.2.1 ht2_gt)] with T hT
    have hT_Ioo : T ∈ Ioo (tOne k) (tTwo k) := ⟨(le_max_left _ _).trans_lt hT.1, hT.2⟩
    refine ⟨hT_Ioo, (inRSRegion_iff_of_gt_kZero F hk hd T).mpr (Or.inr ?_)⟩
    exact ⟨((le_max_right _ _).trans_lt hT.1).le, hT.2.trans hchain.2.2⟩

private theorem one_le_maxDegree_of_one_le_card_edgeFinset {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) :
    1 ≤ F.maxDegree := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hk
  rcases e with ⟨u, v⟩
  have hadj : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he
  have hdeg : 1 ≤ F.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset F u v).mpr hadj⟩
  exact hdeg.trans (F.degree_le_maxDegree u)

/-- **Theorem 1.8** (`thm:entropy`): exact closed-form formula for the limiting specific relative
entropy `s_∞(T, θ̂)` in the intersection of the breaking regime `(T₁(k), T₂(k))` and the
Lubetzky–Zhao replica-symmetric region `InRSRegion F T`. -/
theorem thm_entropy_exact {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hgt : kZero < (F.edgeFinset.card : ℝ)) {T : ℝ}
    (hT : T ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ)))
    (hRS : InRSRegion F T) :
    specificRelativeEntropyVar F T (thetaHat (F.edgeFinset.card : ℝ)) =
        thetaHat (F.edgeFinset.card : ℝ) * (tOne (F.edgeFinset.card : ℝ) - T) +
          (jFun (F.edgeFinset.card : ℝ) T - jFun (F.edgeFinset.card : ℝ)
            (tOne (F.edgeFinset.card : ℝ))) ∧
      specificRelativeEntropyVar F T (thetaHat (F.edgeFinset.card : ℝ)) =
        thetaHat (F.edgeFinset.card : ℝ) * (tTwo (F.edgeFinset.card : ℝ) - T) +
          (jFun (F.edgeFinset.card : ℝ) T - jFun (F.edgeFinset.card : ℝ)
            (tTwo (F.edgeFinset.card : ℝ))) ∧
      0 < specificRelativeEntropyVar F T (thetaHat (F.edgeFinset.card : ℝ)) := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := card_edgeFinset_ge_one_of_kZero_lt F hgt
  have hd : 1 ≤ F.maxDegree := one_le_maxDegree_of_one_le_card_edgeFinset F hk
  have hk0 : 0 < k := Nat.cast_pos.mpr hk
  have hchain := tOne_tTwo_chain hgt
  have hT_gt : (1 / 2 : ℝ) ^ F.edgeFinset.card < T := by
    rw [← Real.rpow_natCast]; exact hchain.1.trans hT.1
  have hT_Icc : T ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hT_gt.le, (hT.2.trans hchain.2.2).le⟩
  have hne := nonempty_constrainedGraphons F hk hT_Icc
  have hmin := (unique_graphonEntropy_minimizer_of_inRSRegion F hk hd hRS hT_gt).2.1
  have hsInf : sInf (graphonEntropy '' constrainedGraphons F T) = jFun k T := by
    refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, h⟩ ↦
      h ▸ hmin x ((mem_constrainedGraphons F).mp hx).ge)
    let p : I := ⟨T ^ (1 / k), Real.rpow_nonneg hT_Icc.1 _,
      Real.rpow_le_one hT_Icc.1 hT_Icc.2 (one_div_pos.mpr hk0).le⟩
    have hp_mem : SeparationQuotient.mk (Graphon.const (volume : Measure I) p) ∈
        constrainedGraphons F T := by
      rw [mem_constrainedGraphons, homDensityOnSpace_mk, homDensity_const, ← Real.rpow_natCast]
      exact rpow_inv_k hk0 hT_Icc.1
    have h1 := csInf_le (s := graphonEntropy '' constrainedGraphons F T)
      ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
      ⟨SeparationQuotient.mk (Graphon.const (volume : Measure I) p), hp_mem, rfl⟩
    rwa [graphonEntropy_const, ← jFun_def] at h1
  have hpsi1 : limitingFreeEnergy F (thetaHat k) = thetaHat k * tOne k - jFun k (tOne k) := by
    rw [(limitingFreeEnergy_thetaHat_eq F hgt).1, jFun_def, tOne_rpow_inv hgt]
  have hform1 : specificRelativeEntropyVar F T (thetaHat k) =
      thetaHat k * (tOne k - T) + (jFun k T - jFun k (tOne k)) := by
    rw [specificRelativeEntropyVar_eq_add_sInf F hne (thetaHat k), hpsi1, hsInf]; ring
  have hform2 : specificRelativeEntropyVar F T (thetaHat k) =
      thetaHat k * (tTwo k - T) + (jFun k T - jFun k (tTwo k)) := by
    rw [hform1]; linarith [jFun_common_tangent hgt]
  have hpos : 0 < specificRelativeEntropyVar F T (thetaHat k) := by
    rw [hform1]
    have hne_eq : jFun k (tOne k) + thetaHat k * (T - tOne k) ≠ jFun k T := fun heq ↦
      ((jFun_common_tangent_le_and_eq_iff hgt hT_Icc).2.mp heq).elim
        (fun h ↦ hT.1.ne' h) (fun h ↦ hT.2.ne h)
    linarith [lt_of_le_of_ne (jFun_common_tangent_le_and_eq_iff hgt hT_Icc).1 hne_eq]
  exact ⟨hform1, hform2, hpos⟩

/-- **Theorem 1.8** (`thm:entropy`, Taylor asymptotics): when `e(F) > kZero` and `Δ(F) < e(F)`,
the limiting specific relative entropy `s_∞(T, θ̂)` satisfies the second-order Taylor expansions as
`T ↓ T₁(e(F))` and `T ↑ T₂(e(F))` with true leading coefficient `entropyTaylorCoeff (tOne k) k`
and `entropyTaylorCoeff (tTwo k) k`. -/
theorem thm_entropy_asymptotics {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hgt : kZero < (F.edgeFinset.card : ℝ)) (hdk : F.maxDegree < F.edgeFinset.card) :
    (fun T ↦ specificRelativeEntropyVar F T (thetaHat (F.edgeFinset.card : ℝ)) -
        entropyTaylorCoeff (tOne (F.edgeFinset.card : ℝ)) (F.edgeFinset.card : ℝ) *
          (T - tOne (F.edgeFinset.card : ℝ)) ^ 2)
      =O[𝓝[>] (tOne (F.edgeFinset.card : ℝ))]
      (fun T ↦ (T - tOne (F.edgeFinset.card : ℝ)) ^ 3) ∧
    (fun T ↦ specificRelativeEntropyVar F T (thetaHat (F.edgeFinset.card : ℝ)) -
        entropyTaylorCoeff (tTwo (F.edgeFinset.card : ℝ)) (F.edgeFinset.card : ℝ) *
          (T - tTwo (F.edgeFinset.card : ℝ)) ^ 2)
      =O[𝓝[<] (tTwo (F.edgeFinset.card : ℝ))]
      (fun T ↦ (T - tTwo (F.edgeFinset.card : ℝ)) ^ 3) := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  refine ⟨?_, ?_⟩
  · refine (sInftyFormula_taylor_right hgt).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_inRSRegion_nhdsGT_tOne F hgt hdk] with T ⟨hT, hRS⟩
    rw [(thm_entropy_exact F hgt hT hRS).1, sInftyFormula_def]
  · refine (sInftyFormula_taylor_left hgt).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_inRSRegion_nhdsLT_tTwo F hgt hdk] with T ⟨hT, hRS⟩
    rw [(thm_entropy_exact F hgt hT hRS).1, sInftyFormula_def]

end Papers.arxiv_2107_04351

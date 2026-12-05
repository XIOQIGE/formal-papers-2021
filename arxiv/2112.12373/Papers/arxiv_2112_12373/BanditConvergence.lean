module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navjot Singh, Xuanyu Cao, Suhas Diggavi,
   Tamer Basar, "Decentralized Multi-Task Stochastic Optimization With Compressed
   Communications", arXiv:2112.12373, https://arxiv.org/abs/2112.12373. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12373.BanditSaddle

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bandit-Feedback Convergence Rates (Theorem 2 and Concrete QCQP Witness)

Formalization of the integrability properties at Algorithm 2 iterates and time-averaged iterates,
the `O(T^{-1/2})` objective suboptimality convergence bound (`\eqref{eq:thmb_1}`), the
repaired `O(T^{-1/4})` pairwise constraint violation convergence bound (`\eqref{eq:thmb_2}`),
their unified bundle, and a concrete joint non-vacuity witness on
`qcqpWitnessProblem` with `randCoordComp 2`.

## Main declarations

- **Integrability**: `integrable_expectedCost_banditPrimalState`,
  `integrable_expectedCost_banditAvgState`, `integrable_constr_banditPrimalState`,
  `integrable_constr_banditAvgState`.
- **Theorem 2**: `thm2_bandit_opt_obj`, `thm2_bandit_opt_constr`,
  `thm2_bandit_opt`.
- **Concrete witness**: `qcqp_thm2_joint_witness`.

## Source correspondence

Anchored to `thr_result_bandit.tex` and `proof_bandit.tex`
(`\eqref{eq:thmb_1}`, `\eqref{eq:thmb_2}`).

## Formalization Notes

See `README.md#formalization-notes` for the explicit `ζ ≤ r` interior-ball admissibility
condition and the `+ 2 * R / (a * Real.sqrt T)` initialization term in `\eqref{eq:thmb_2}`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2112_12373

/-! ### 1. Measurability and Integrability at Algorithm 2 Iterates -/

section BanditIntegrability

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

private lemma banditAvgState_measurable (hA1 : AssumpA1 P R) (hA5 : AssumpA5 P y₀ r)
    (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (T : ℕ) :
    Measurable (banditAvgState C src δ η T) := by
  rw [funext (banditAvgState_def C src δ η T)]
  exact (Finset.measurable_sum (Finset.range T) fun t _ ↦
    banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t).const_smul (1 / (T : ℝ))

/-- Expected aggregate cost evaluated at `banditPrimalState` is `src.prob`-integrable. -/
theorem integrable_expectedCost_banditPrimalState (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (δ η : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ expectedCost P (banditPrimalState C src δ η t ω)) src.prob :=
  integrable_expectedCost_bandit_of_measurable hA1 hA2 hA3 hA5 hReg src
    (banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t)
    (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t)

/-- Expected aggregate cost evaluated at `banditAvgState` is `src.prob`-integrable. -/
theorem integrable_expectedCost_banditAvgState (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P)
    (hA3 : AssumpA3 P) (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P)
    (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    (δ η : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    Integrable (fun ω ↦ expectedCost P (banditAvgState C src δ η T ω)) src.prob :=
  integrable_expectedCost_bandit_of_measurable hA1 hA2 hA3 hA5 hReg src
    (banditAvgState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η T)
    (fun ω i ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (banditAvgState_mem C src δ η hA1 hA5 hT ω i))

/-- Pairwise edge constraint evaluated at `banditPrimalState` is `src.prob`-integrable. -/
theorem integrable_constr_banditPrimalState (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) (t : ℕ) (e : DirEdge G) :
    Integrable (fun ω ↦ P.constr e (banditPrimalState C src δ η t ω e.src)
      (banditPrimalState C src δ η t ω e.dst)) src.prob :=
  integrable_constr_bandit_of_measurable hA4 hReg src
    (banditPrimalState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η t)
    (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ0 hζr t) e

/-- Pairwise edge constraint evaluated at `banditAvgState` is `src.prob`-integrable. -/
theorem integrable_constr_banditAvgState (hA1 : AssumpA1 P R) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hReg : IsRegularProblem P) (hζ0 : 0 ≤ ζ) (hζr : ζ ≤ r) {ωc : ℝ}
    {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ} (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) (δ η : ℝ) {T : ℕ} (hT : 1 ≤ T)
    (e : DirEdge G) :
    Integrable (fun ω ↦ P.constr e (banditAvgState C src δ η T ω e.src)
      (banditAvgState C src δ η T ω e.dst)) src.prob :=
  integrable_constr_bandit_of_measurable hA4 hReg src
    (banditAvgState_measurable hA1 hA5 hReg hζ0 hζr hC src δ η T)
    (fun ω i ↦ shrunkSet_subset hA1 hA5 hζ0 hζr (banditAvgState_mem C src δ η hA1 hA5 hT ω i)) e

end BanditIntegrability

/-! ### 2. Theorem 2: Objective and Constraint Rates -/

section Theorem2

variable {n d : ℕ} {G : SimpleGraph (Fin n)} {Ξ : Fin n → Type*} [∀ i, MeasurableSpace (Ξ i)]
  {P : MultiTaskProblem n d G Ξ} {R : ℝ} {Γ : Type*} [MeasurableSpace Γ] {ν : Measure Γ}
  {y₀ : EuclideanSpace ℝ (Fin d)} {r ζ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

private lemma bandit_delta_bounds {ωc a η δ : ℝ} {T : ℕ} (hω0 : 0 < ωc) (hT : 1 ≤ T)
    (ha : 0 < a) (hη : η = a / Real.sqrt T)
    (hT_lb : 256 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hδ_lo : (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2)) (hA3 : AssumpA3 P) :
    0 < η ∧ 0 ≤ δ ∧ δ * η ^ 2 ≤ 1 ∧ (Nonempty (DirEdge G) → 0 < δ) ∧
      (16 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 +
        δ ^ 2 * η ^ 2 - δ / 2 ≤ 0 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hη_pos : 0 < η := by rw [hη]; exact div_pos ha (Real.sqrt_pos.mpr hT_pos)
  have hD : 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) * (2 * constrLipMax P) ^ 2 / ωc ^ 2 ≤ 1 := by
    rw [hη, div_pow, Real.sq_sqrt hT_pos.le, show
      64 * (a ^ 2 / (T : ℝ)) * (1 + (dirEdgeCount G : ℝ)) * (2 * constrLipMax P) ^ 2 / ωc ^ 2 =
        (256 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2) / (T : ℝ) by ring,
      div_le_one hT_pos]
    exact hT_lb
  have hδ_lo' : (1 - Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
      (2 * constrLipMax P) ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ := by
    convert hδ_lo using 4; ring
  have hδ_hi' : δ ≤ (1 + Real.sqrt (1 - 64 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
      (2 * constrLipMax P) ^ 2 / ωc ^ 2)) / (4 * η ^ 2) := by
    convert hδ_hi using 4; ring
  obtain ⟨hδ0, hδη2, hquad'⟩ :=
    delta_quadratic_interval_bounds hω0 hη_pos hD hδ_lo' hδ_hi'
  have hquad : (16 / ωc ^ 2) * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 +
      δ ^ 2 * η ^ 2 - δ / 2 ≤ 0 := by
    convert hquad' using 1; ring
  have hδ_ne : Nonempty (DirEdge G) → 0 < δ := by
    rintro ⟨e⟩
    have hGt_pos : 0 < constrLipMax P := (hA3.2.2.1 e).trans_le (le_constrLipMax P e)
    have hdisc_lt : Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      have hpos : 0 < 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 := by
        positivity
      linarith
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr hdisc_lt) (by positivity)) hδ_lo
  exact ⟨hη_pos, hδ0, hδη2.trans (by norm_num), hδ_ne, hquad⟩

/-- Objective suboptimality rate (`\eqref{eq:thmb_1}`) for Algorithm 2 bandit feedback. -/
theorem thm2_bandit_opt_obj {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hd : 1 ≤ d) (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P) (hA1 : AssumpA1 P R)
    (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P) (hA5 : AssumpA5 P y₀ r)
    (hC : IsCompressionOp ν ωc C) (src : BanditStochasticSource P Γ ν y₀ r ζ Ω)
    {xStar : PrimalVec n d} (hxStar : IsOptimal P xStar) {T : ℕ} {a η δ : ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (hζ : ζ = 1 / (T : ℝ)) (hζr : ζ ≤ r)
    (hT_lb : 256 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hη : η = a / Real.sqrt T)
    (hδ_lo : (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2)) :
    ∫ ω, expectedCost P (banditAvgState C src δ η T ω) ∂src.prob - expectedCost P xStar ≤
      2 * R ^ 2 / (a * Real.sqrt T) +
      (a / Real.sqrt T) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormConst P ^ 2 + constrValNorm P ^ 2) +
      2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P /
        (δ * a * r * Real.sqrt T) +
      4 * R * gradNormConst P / (r * (T : ℝ)) +
      4 * Real.sqrt (n : ℝ) * gradNormConst P / (T : ℝ) := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hζ_pos : 0 < ζ := by rw [hζ]; positivity
  obtain ⟨hη_pos, hδ0, hδη2, hδ_ne, hquad⟩ :=
    bandit_delta_bounds hC.2.1 hT ha hη hT_lb hδ_lo hδ_hi hA3
  have h13 := bandit_proofb_13_ineq hd hSymm hA1 hA2 hA3 hA4 hA5 hReg hζ_pos hζr hC src hη_pos
    hδ0 hδη2 hδ_ne hquad hxStar T
  have hnonneg_dual : 0 ≤ (1 / (2 * (δ * η * (T : ℝ) + 1 / η))) * ∑ e : DirEdge G,
      (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e (banditPrimalState C src δ η t ω e.src)
        (banditPrimalState C src δ η t ω e.dst) ∂src.prob) 0) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_bd : ∑ t ∈ Finset.range T,
        (∫ ω, expectedCost P (banditPrimalState C src δ η t ω) ∂src.prob - expectedCost P xStar) ≤
      2 * R ^ 2 / η +
      η * (T : ℝ) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormConst P ^ 2 + constrValNorm P ^ 2) +
      2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * (ζ / r) * R * constrValNorm P *
        (T : ℝ) / (δ * η) +
      4 * (ζ / r) * R * gradNormConst P * (T : ℝ) +
      4 * ζ * Real.sqrt (n : ℝ) * gradNormConst P * (T : ℝ) := by
    rw [gradNormConst_sq, constrValNorm_sq]; linarith
  have havg_le (ω : Ω) :
      expectedCost P (banditAvgState C src δ η T ω) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          expectedCost P (banditPrimalState C src δ η t ω) := by
    have hw : ∑ _ ∈ Finset.range T, ((T : ℝ)⁻¹ : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have hc := (expectedCost_convexOn hA1.2.2.1 hA2 hReg).map_sum_le
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hw
      (fun t _ ↦ banditPrimalState_mem_domain C src δ η hA1 hA5 hζ_pos.le hζr t ω)
    rw [banditAvgState_def, one_div, Finset.smul_sum]
    simpa [smul_eq_mul, Finset.mul_sum] using hc
  have havg_int := integrable_expectedCost_banditAvgState hA1 hA2 hA3 hA5 hReg hζ_pos.le hζr hC
    src δ η hT
  have hp_int (t : ℕ) := integrable_expectedCost_banditPrimalState hA1 hA2 hA3 hA5 hReg
    hζ_pos.le hζr hC src δ η t
  have hint := integral_mono havg_int
    ((integrable_finsetSum _ fun t _ ↦ hp_int t).const_mul ((T : ℝ)⁻¹)) havg_le
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hp_int t] at hint
  have hsub :
      ∫ ω, expectedCost P (banditAvgState C src δ η T ω) ∂src.prob - expectedCost P xStar ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (∫ ω, expectedCost P (banditPrimalState C src δ η t ω) ∂src.prob -
            expectedCost P xStar) := by
    have hsum_c : (T : ℝ)⁻¹ * ∑ _ ∈ Finset.range T, expectedCost P xStar =
        expectedCost P xStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hT_pos.ne', one_mul]
    rw [Finset.sum_sub_distrib, mul_sub, hsum_c]; linarith
  have hdiv_bd := hsub.trans (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hT_pos.le))
  have hr_ne : r ≠ 0 := hA5.1.ne'
  obtain ⟨rt, hrt_def⟩ : ∃ rt : ℝ, rt = Real.sqrt (T : ℝ) := ⟨_, rfl⟩
  have hT_eq : (T : ℝ) = rt ^ 2 := by rw [hrt_def, Real.sq_sqrt hT_pos.le]
  have hrt_pos : 0 < rt := hrt_def ▸ hsqrt_pos
  have hrew : (T : ℝ)⁻¹ * (2 * R ^ 2 / η +
        η * (T : ℝ) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
          gradNormConst P ^ 2 + constrValNorm P ^ 2) +
        2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * (ζ / r) * R * constrValNorm P *
          (T : ℝ) / (δ * η) +
        4 * (ζ / r) * R * gradNormConst P * (T : ℝ) +
        4 * ζ * Real.sqrt (n : ℝ) * gradNormConst P * (T : ℝ)) =
      2 * R ^ 2 / (a * Real.sqrt T) +
      (a / Real.sqrt T) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormConst P ^ 2 + constrValNorm P ^ 2) +
      2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P /
        (δ * a * r * Real.sqrt T) +
      4 * R * gradNormConst P / (r * (T : ℝ)) +
      4 * Real.sqrt (n : ℝ) * gradNormConst P / (T : ℝ) := by
    by_cases hne : IsEmpty (DirEdge G)
    · have hc0 : dirEdgeCount G = 0 := by rw [dirEdgeCount_def, Fintype.card_eq_zero]
      rw [hc0, Nat.cast_zero, Real.sqrt_zero, hη, hζ, ← hrt_def, hT_eq]
      simp only [mul_zero, zero_mul, zero_div, add_zero]
      field_simp [hrt_pos.ne', ha.ne', hr_ne]
    · have hδ_pos := hδ_ne (not_isEmpty_iff.mp hne)
      rw [hη, hζ, ← hrt_def, hT_eq]
      field_simp [hrt_pos.ne', ha.ne', hr_ne, hδ_pos.ne']
  exact hdiv_bd.trans_eq hrew

private lemma thm2_constr_algebraic_bound {T : ℕ} {a η δ r R G : ℝ}
    {K M S cSum : ℝ} (hT : 1 ≤ T) (ha : 0 < a) (hη : η = a / Real.sqrt T)
    (hδ_pos : 0 < δ) (hr_pos : 0 < r) (hR_nn : 0 ≤ R) (hG_nn : 0 ≤ G) (hK_nn : 0 ≤ K)
    (hM_nn : 0 ≤ M) (hS_nn : 0 ≤ S) (hmax_sq_sum : (max cSum 0) ^ 2 ≤
      2 * (δ * η * (T : ℝ) + 1 / η) * (2 * R ^ 2 / η + η * (T : ℝ) * K + 2 * M / (r * δ * η) +
        4 * S + 4 * G * R * (T : ℝ))) :
    max cSum 0 / (T : ℝ) ≤
      (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt (8 * G * R / a) + Real.sqrt (8 * δ * a * S + 8 * G * R * δ * a)) +
      (1 / Real.sqrt T) * Real.sqrt (2 * K + 4 * M / (r * δ * a ^ 2) + 4 * R ^ 2 * δ) +
      (1 / Real.sqrt T) * Real.sqrt (δ * a ^ 2 * (2 * K) + 4 * M / r) +
      (1 / (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.sqrt (8 * S / a) +
      2 * R / (a * Real.sqrt T) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  obtain ⟨rt, hrt_def⟩ : ∃ rt : ℝ, rt = Real.sqrt (T : ℝ) := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.sqrt rt := ⟨_, rfl⟩
  have hrt_pos : 0 < rt := hrt_def ▸ Real.sqrt_pos.mpr hT_pos
  have hs_pos : 0 < s := hs_def ▸ Real.sqrt_pos.mpr hrt_pos
  have hs_sq : s ^ 2 = rt := by rw [hs_def, Real.sq_sqrt hrt_pos.le]
  have hrt_sq : rt ^ 2 = (T : ℝ) := by rw [hrt_def, Real.sq_sqrt hT_pos.le]
  have hs4 : s ^ 4 = (T : ℝ) := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq, hrt_sq]
  have hη_pos : 0 < η := by rw [hη, ← hrt_def]; exact div_pos ha hrt_pos
  have hexp_rhs : 2 * (δ * η * (T : ℝ) + 1 / η) *
        (2 * R ^ 2 / η + η * (T : ℝ) * K + 2 * M / (r * δ * η) + 4 * S + 4 * G * R * (T : ℝ)) =
      (2 * R / η) ^ 2 + 8 * G * R * (T : ℝ) / η +
        (8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2) +
        ((T : ℝ) * (2 * K + 4 * R ^ 2 * δ) + 4 * M / (r * δ * η ^ 2)) +
        ((T : ℝ) ^ 2 * (2 * δ * η ^ 2 * K) + (T : ℝ) * (4 * M / r)) +
        8 * S / η := by
    field_simp [hη_pos.ne', hδ_pos.ne', hr_pos.ne']
    ring
  rw [hexp_rhs] at hmax_sq_sum
  have hsplit (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sq_sqrt (add_nonneg hu hv), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have ha1 : 0 ≤ (2 * R / η) ^ 2 := sq_nonneg _
  have ha2 : 0 ≤ 8 * G * R * (T : ℝ) / η := by positivity
  have ha3 : 0 ≤ 8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2 := by positivity
  have ha4 : 0 ≤ (T : ℝ) * (2 * K + 4 * R ^ 2 * δ) + 4 * M / (r * δ * η ^ 2) := by positivity
  have ha5 : 0 ≤ (T : ℝ) ^ 2 * (2 * δ * η ^ 2 * K) + (T : ℝ) * (4 * M / r) := by positivity
  have ha6 : 0 ≤ 8 * S / η := by positivity
  have h1 := Real.sqrt_le_sqrt hmax_sq_sum
  rw [Real.sqrt_sq (le_max_right _ _)] at h1
  have s1 := hsplit _ _ (add_nonneg (add_nonneg (add_nonneg (add_nonneg ha1 ha2) ha3) ha4) ha5) ha6
  have s2 := hsplit _ _ (add_nonneg (add_nonneg (add_nonneg ha1 ha2) ha3) ha4) ha5
  have s3 := hsplit _ _ (add_nonneg (add_nonneg ha1 ha2) ha3) ha4
  have s4 := hsplit _ _ (add_nonneg ha1 ha2) ha3
  have s5 := hsplit _ _ ha1 ha2
  have hsqrt_le : max cSum 0 ≤
      Real.sqrt ((2 * R / η) ^ 2) +
        Real.sqrt (8 * G * R * (T : ℝ) / η) +
        Real.sqrt (8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2) +
        Real.sqrt ((T : ℝ) * (2 * K + 4 * R ^ 2 * δ) + 4 * M / (r * δ * η ^ 2)) +
        Real.sqrt ((T : ℝ) ^ 2 * (2 * δ * η ^ 2 * K) + (T : ℝ) * (4 * M / r)) +
        Real.sqrt (8 * S / η) := by linarith
  have hT14 : 1 / (T : ℝ) ^ ((1 : ℝ) / 4) = s⁻¹ := by
    rw [← hs4, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le,
      show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one, one_div]
  have hT34 : 1 / (T : ℝ) ^ ((3 : ℝ) / 4) = (s ^ 3)⁻¹ := by
    rw [← hs4, ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le,
      show ((4 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hterm1 : Real.sqrt ((2 * R / η) ^ 2) / (T : ℝ) = 2 * R / (a * rt) := by
    rw [Real.sqrt_sq (by positivity), hη, ← hrt_def, ← hrt_sq]
    field_simp [ha.ne', hrt_pos.ne']
  have hterm2 : Real.sqrt (8 * G * R * (T : ℝ) / η) / (T : ℝ) =
      (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt (8 * G * R / a) := by
    rw [show 8 * G * R * (T : ℝ) / η = (8 * G * R / a) * (s ^ 3) ^ 2 by
        rw [hη, ← hrt_def, ← hs4, ← hs_sq]; field_simp [ha.ne', hs_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hT14, ← hs4]
    field_simp [hs_pos.ne']
  have hterm3 : Real.sqrt (8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2) / (T : ℝ) ≤
      (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) * Real.sqrt (8 * δ * a * S + 8 * G * R * δ * a) := by
    have heq : Real.sqrt (8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2) / (T : ℝ) =
        (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) *
          Real.sqrt (8 * δ * a * S / (T : ℝ) + 8 * G * R * δ * a) := by
      rw [show 8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2 =
          (8 * δ * a * S / (T : ℝ) + 8 * G * R * δ * a) * (s ^ 3) ^ 2 by
          rw [hη, ← hrt_def, ← hs4, ← hs_sq]; field_simp [hs_pos.ne'],
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hT14, ← hs4]
      field_simp [hs_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add (div_le_self (by positivity) hT1) le_rfl)) (by positivity)
  have hterm4 : Real.sqrt ((T : ℝ) * (2 * K + 4 * R ^ 2 * δ) + 4 * M / (r * δ * η ^ 2)) /
        (T : ℝ) =
      (1 / rt) * Real.sqrt (2 * K + 4 * M / (r * δ * a ^ 2) + 4 * R ^ 2 * δ) := by
    rw [show (T : ℝ) * (2 * K + 4 * R ^ 2 * δ) + 4 * M / (r * δ * η ^ 2) =
        (2 * K + 4 * M / (r * δ * a ^ 2) + 4 * R ^ 2 * δ) * rt ^ 2 by
        rw [hη, ← hrt_def, div_pow, hrt_sq]
        field_simp [hT_pos.ne', ha.ne', hδ_pos.ne', hr_pos.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hrt_pos.le, ← hrt_sq]
    field_simp [hrt_pos.ne']
  have hterm5 : Real.sqrt ((T : ℝ) ^ 2 * (2 * δ * η ^ 2 * K) + (T : ℝ) * (4 * M / r)) /
        (T : ℝ) =
      (1 / rt) * Real.sqrt (δ * a ^ 2 * (2 * K) + 4 * M / r) := by
    rw [show (T : ℝ) ^ 2 * (2 * δ * η ^ 2 * K) + (T : ℝ) * (4 * M / r) =
        (δ * a ^ 2 * (2 * K) + 4 * M / r) * rt ^ 2 by
        rw [hη, ← hrt_def, div_pow, hrt_sq]
        field_simp [hT_pos.ne', hr_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hrt_pos.le, ← hrt_sq]
    field_simp [hrt_pos.ne']
  have hterm6 : Real.sqrt (8 * S / η) / (T : ℝ) =
      (1 / (T : ℝ) ^ ((3 : ℝ) / 4)) * Real.sqrt (8 * S / a) := by
    rw [show 8 * S / η = (8 * S / a) * s ^ 2 by
        rw [hη, ← hrt_def, hs_sq]; field_simp [ha.ne', hrt_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs_pos.le, hT34, ← hs4]
    field_simp [hs_pos.ne']
  have hdiv_sum : max cSum 0 / (T : ℝ) ≤
      Real.sqrt ((2 * R / η) ^ 2) / (T : ℝ) +
        Real.sqrt (8 * G * R * (T : ℝ) / η) / (T : ℝ) +
        Real.sqrt (8 * δ * η * S * (T : ℝ) + 8 * δ * η * G * R * (T : ℝ) ^ 2) / (T : ℝ) +
        Real.sqrt ((T : ℝ) * (2 * K + 4 * R ^ 2 * δ) + 4 * M / (r * δ * η ^ 2)) / (T : ℝ) +
        Real.sqrt ((T : ℝ) ^ 2 * (2 * δ * η ^ 2 * K) + (T : ℝ) * (4 * M / r)) / (T : ℝ) +
        Real.sqrt (8 * S / η) / (T : ℝ) := by
    simpa [add_div] using div_le_div_of_nonneg_right hsqrt_le hT_pos.le
  rw [hterm1, hterm2, hterm4, hterm5, hterm6, hrt_def] at hdiv_sum
  linarith [mul_add (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) (Real.sqrt (8 * G * R / a))
    (Real.sqrt (8 * δ * a * S + 8 * G * R * δ * a))]

/-- Pairwise constraint violation convergence rate (`\eqref{eq:thmb_2}` with the repaired
initialization term `+ 2 * R / (a * Real.sqrt T)`) for Algorithm 2 bandit feedback. -/
theorem thm2_bandit_opt_constr {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P)
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {xStar : PrimalVec n d}
    (hxStar : IsOptimal P xStar) {T : ℕ} {a η δ : ℝ} (hT : 1 ≤ T) (ha : 0 < a)
    (hζ : ζ = 1 / (T : ℝ)) (hζr : ζ ≤ r)
    (hT_lb : 256 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hη : η = a / Real.sqrt T)
    (hδ_lo : (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2)) (e : DirEdge G) :
    ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst) ∂src.prob ≤
      (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) *
        (Real.sqrt (8 * gradNormConst P * R / a) +
          Real.sqrt (8 * δ * a * (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / r +
            8 * gradNormConst P * R * δ * a)) +
      (1 / Real.sqrt T) *
        Real.sqrt (((32 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
          gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2) +
          4 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P /
            (r * δ * a ^ 2) + 4 * R ^ 2 * δ) +
      (1 / Real.sqrt T) *
        Real.sqrt (δ * a ^ 2 * ((32 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
          gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2) +
          4 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P / r) +
      (1 / (T : ℝ) ^ ((3 : ℝ) / 4)) *
        Real.sqrt (8 * (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / (r * a)) +
      2 * R / (a * Real.sqrt T) := by
  have : IsProbabilityMeasure src.prob := src.isProb
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hζ_pos : 0 < ζ := by rw [hζ]; positivity
  obtain ⟨hη_pos, hδ0, hδη2, hδ_ne, hquad⟩ :=
    bandit_delta_bounds hC.2.1 hT ha hη hT_lb hδ_lo hδ_hi hA3
  have hδ_pos : 0 < δ := hδ_ne ⟨e⟩
  have h13 := bandit_proofb_13_ineq hd hSymm hA1 hA2 hA3 hA4 hA5 hReg hζ_pos hζr hC src hη_pos
    hδ0 hδη2 hδ_ne hquad hxStar T
  rw [← gradNormConst_sq, ← constrValNorm_sq] at h13
  have hdiff_lb : -(4 * gradNormConst P * R * (T : ℝ)) ≤
      ∑ t ∈ Finset.range T,
        (∫ ω, expectedCost P (banditPrimalState C src δ η t ω) ∂src.prob -
          expectedCost P xStar) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      (fact3_integral_F_diff_bound hn hA1 hA2 hA3 hReg
        (Eventually.of_forall (banditPrimalState_mem_domain C src δ η hA1 hA5 hζ_pos.le hζr t))
        (integrable_expectedCost_banditPrimalState hA1 hA2 hA3 hA5 hReg hζ_pos.le hζr hC src δ η
          t) hxStar.1.1).le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum; linarith
  obtain ⟨cSum, hcSum⟩ : ∃ cSum : ℝ, cSum = ∑ t ∈ Finset.range T,
      ∫ ω, P.constr e (banditPrimalState C src δ η t ω e.src)
        (banditPrimalState C src δ η t ω e.dst) ∂src.prob := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
      gradNormConst P ^ 2 + constrValNorm P ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R *
      constrValNorm P := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / r := ⟨_, rfl⟩
  have hK_nn : 0 ≤ K := by rw [hK]; positivity [hC.2.1]
  have hM_nn : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (constrLipMax_nonneg P fun e' ↦ (hA3.2.2.1 e').le)) hA1.2.2.2.1.le) (Real.sqrt_nonneg _)
  have hS_nn : 0 ≤ S := by
    rw [hS]
    exact div_nonneg (mul_nonneg (add_nonneg hA1.2.2.2.1.le
      (mul_nonneg hA5.1.le (Real.sqrt_nonneg _))) (gradNormConst_nonneg P)) hA5.1.le
  have hr_ne : r ≠ 0 := hA5.1.ne'
  have hlin_comb : 2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * (ζ / r) * R *
        constrValNorm P * (T : ℝ) / (δ * η) = 2 * M / (r * δ * η) := by
    rw [hζ, hM]; field_simp [hT_pos.ne', hr_ne, hδ_pos.ne', hη_pos.ne']
  have hsm_comb : 4 * (ζ / r) * R * gradNormConst P * (T : ℝ) +
      4 * ζ * Real.sqrt (n : ℝ) * gradNormConst P * (T : ℝ) = 4 * S := by
    rw [hζ, hS]; field_simp [hT_pos.ne', hr_ne]
  have hmax_sq_sum : (max cSum 0) ^ 2 ≤
      2 * (δ * η * (T : ℝ) + 1 / η) *
        (2 * R ^ 2 / η + η * (T : ℝ) * K + 2 * M / (r * δ * η) + 4 * S +
          4 * gradNormConst P * R * (T : ℝ)) := by
    have hsingle : (max cSum 0) ^ 2 ≤ ∑ e' : DirEdge G,
        (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e' (banditPrimalState C src δ η t ω e'.src)
          (banditPrimalState C src δ η t ω e'.dst) ∂src.prob) 0) ^ 2 := by
      rw [hcSum]
      exact Finset.single_le_sum (f := fun e' : DirEdge G ↦
        (max (∑ t ∈ Finset.range T, ∫ ω, P.constr e' (banditPrimalState C src δ η t ω e'.src)
          (banditPrimalState C src δ η t ω e'.dst) ∂src.prob) 0) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
    have hdiv : (1 / (2 * (δ * η * (T : ℝ) + 1 / η))) * (max cSum 0) ^ 2 ≤
        2 * R ^ 2 / η + η * (T : ℝ) * K + 2 * M / (r * δ * η) + 4 * S +
          4 * gradNormConst P * R * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hsingle (by positivity :
        0 ≤ 1 / (2 * (δ * η * (T : ℝ) + 1 / η)))
      rw [← hK] at h13
      linarith
    have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * (δ * η * (T : ℝ) + 1 / η))
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have hc_avg_le (ω : Ω) :
      P.constr e (banditAvgState C src δ η T ω e.src) (banditAvgState C src δ η T ω e.dst) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, P.constr e (banditPrimalState C src δ η t ω e.src)
          (banditPrimalState C src δ η t ω e.dst) := by
    let pPair (t : ℕ) : PairVec d := WithLp.toLp 2
      (banditPrimalState C src δ η t ω e.src, banditPrimalState C src δ η t ω e.dst)
    have hpPair_mem (t : ℕ) : pPair t ∈ pairDomain P.domain :=
      ⟨banditPrimalState_mem_domain C src δ η hA1 hA5 hζ_pos.le hζr t ω e.src,
       banditPrimalState_mem_domain C src δ η hA1 hA5 hζ_pos.le hζr t ω e.dst⟩
    have hw : ∑ _ ∈ Finset.range T, ((T : ℝ)⁻¹ : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne']
    have hsum_pair :
        (WithLp.toLp 2 (banditAvgState C src δ η T ω e.src,
            banditAvgState C src δ η T ω e.dst) : PairVec d) =
          ∑ t ∈ Finset.range T, ((T : ℝ)⁻¹ : ℝ) • pPair t := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [banditAvgState_apply, pPair, Finset.smul_sum, Prod.fst_sum, Prod.snd_sum]
    have hconv_e := (hA2.2 e).map_sum_le (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hw
      (fun t _ ↦ hpPair_mem t)
    rw [← hsum_pair] at hconv_e
    simpa [pPair, smul_eq_mul, Finset.mul_sum] using hconv_e
  have havg_int := integrable_constr_banditAvgState hA1 hA4 hA5 hReg hζ_pos.le hζr hC src δ η hT e
  have hp_int (t : ℕ) := integrable_constr_banditPrimalState hA1 hA4 hA5 hReg hζ_pos.le hζr hC
    src δ η t e
  have hint := integral_mono havg_int
    ((integrable_finsetSum _ fun t _ ↦ hp_int t).const_mul ((T : ℝ)⁻¹)) hc_avg_le
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hp_int t, ← hcSum] at hint
  have hc_div : ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
        (banditAvgState C src δ η T ω e.dst) ∂src.prob ≤ max cSum 0 / (T : ℝ) :=
    hint.trans ((div_eq_inv_mul _ _).symm.trans_le
      (div_le_div_of_nonneg_right (le_max_left cSum 0) hT_pos.le))
  have halg := thm2_constr_algebraic_bound hT ha hη hδ_pos hA5.1 hA1.2.2.2.1.le
    (gradNormConst_nonneg P) hK_nn hM_nn hS_nn hmax_sq_sum
  have h2K : 2 * K = (32 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
      gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2 := by rw [hK]; ring
  have hS_rew : 8 * (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / (r * a) = 8 * S / a := by
    rw [hS]; ring
  have hM_rew1 : 4 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P /
      (r * δ * a ^ 2) = 4 * M / (r * δ * a ^ 2) := by rw [hM]; ring
  have hM_rew2 : 4 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P / r =
      4 * M / r := by rw [hM]; ring
  have hS_rew2 : 8 * δ * a * (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / r =
      8 * δ * a * S := by rw [hS]; ring
  rw [h2K, ← hS_rew, ← hM_rew1, ← hM_rew2, ← hS_rew2] at halg
  exact hc_div.trans halg

/-- Main bandit-feedback convergence theorem: establishes
integrability of the expected cost and pairwise constraints at `banditAvgState`, the `O(T^{-1/2})`
objective suboptimality bound (`\eqref{eq:thmb_1}`), and the repaired `O(T^{-1/4})` constraint
violation bound (`\eqref{eq:thmb_2}`). -/
theorem thm2_bandit_opt {ωc : ℝ} {C : CompressionOp (EuclideanSpace ℝ (Fin d)) Γ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hSymm : IsSymmetricConstr P) (hReg : IsRegularProblem P)
    (hA1 : AssumpA1 P R) (hA2 : AssumpA2 P) (hA3 : AssumpA3 P) (hA4 : AssumpA4 P)
    (hA5 : AssumpA5 P y₀ r) (hC : IsCompressionOp ν ωc C)
    (src : BanditStochasticSource P Γ ν y₀ r ζ Ω) {xStar : PrimalVec n d}
    (hxStar : IsOptimal P xStar) {T : ℕ} {a η δ : ℝ} (hT : 1 ≤ T) (ha : 0 < a)
    (hζ : ζ = 1 / (T : ℝ)) (hζr : ζ ≤ r)
    (hT_lb : 256 * a ^ 2 * (1 + (dirEdgeCount G : ℝ)) * constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ))
    (hη : η = a / Real.sqrt T)
    (hδ_lo : (1 - Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ)
    (hδ_hi : δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2)) :
    Integrable (fun ω ↦ expectedCost P (banditAvgState C src δ η T ω)) src.prob ∧
    (∀ e : DirEdge G, Integrable (fun ω ↦ P.constr e (banditAvgState C src δ η T ω e.src)
      (banditAvgState C src δ η T ω e.dst)) src.prob) ∧
    (∫ ω, expectedCost P (banditAvgState C src δ η T ω) ∂src.prob - expectedCost P xStar ≤
      2 * R ^ 2 / (a * Real.sqrt T) +
      (a / Real.sqrt T) * ((16 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
        gradNormConst P ^ 2 + constrValNorm P ^ 2) +
      2 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P /
        (δ * a * r * Real.sqrt T) +
      4 * R * gradNormConst P / (r * (T : ℝ)) +
      4 * Real.sqrt (n : ℝ) * gradNormConst P / (T : ℝ)) ∧
    (∀ e : DirEdge G,
      ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
          (banditAvgState C src δ η T ω e.dst) ∂src.prob ≤
        (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) *
          (Real.sqrt (8 * gradNormConst P * R / a) +
            Real.sqrt (8 * δ * a * (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / r +
              8 * gradNormConst P * R * δ * a)) +
        (1 / Real.sqrt T) *
          Real.sqrt (((32 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
            gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2) +
            4 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P /
              (r * δ * a ^ 2) + 4 * R ^ 2 * δ) +
        (1 / Real.sqrt T) *
          Real.sqrt (δ * a ^ 2 * ((32 / ωc ^ 2) * (d : ℝ) ^ 2 * (1 + (dirEdgeCount G : ℝ)) *
            gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2) +
            4 * Real.sqrt (dirEdgeCount G : ℝ) * constrLipMax P * R * constrValNorm P / r) +
        (1 / (T : ℝ) ^ ((3 : ℝ) / 4)) *
          Real.sqrt (8 * (R + r * Real.sqrt (n : ℝ)) * gradNormConst P / (r * a)) +
        2 * R / (a * Real.sqrt T)) := by
  have hζ_nn : 0 ≤ ζ := by rw [hζ]; positivity
  exact ⟨integrable_expectedCost_banditAvgState hA1 hA2 hA3 hA5 hReg hζ_nn hζr hC src δ η hT,
    fun e ↦ integrable_constr_banditAvgState hA1 hA4 hA5 hReg hζ_nn hζr hC src δ η hT e,
    thm2_bandit_opt_obj hd hSymm hReg hA1 hA2 hA3 hA4 hA5 hC src hxStar hT ha hζ hζr hT_lb hη
      hδ_lo hδ_hi,
    fun e ↦ thm2_bandit_opt_constr hn hd hSymm hReg hA1 hA2 hA3 hA4 hA5 hC src hxStar hT ha hζ
      hζr hT_lb hη hδ_lo hδ_hi e⟩

end Theorem2

/-! ### 3. Concrete Joint Non-Vacuity Witness on `qcqpWitnessProblem` -/

section ConcreteWitness

private lemma dirEdgeCount_top_fin2_bandit : dirEdgeCount (⊤ : SimpleGraph (Fin 2)) = 2 := by
  classical
  rw [dirEdgeCount_eq_two_mul_card_edgeFinset]
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> simp
  rw [hedge, Finset.card_singleton]

private lemma constrLipMax_qcqp_bandit : constrLipMax qcqpWitnessProblem = 12 := by
  have he : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  let e₀ : DirEdge (⊤ : SimpleGraph (Fin 2)) := DirEdge.mk (0, 1) he
  refine le_antisymm ?_ (le_constrLipMax qcqpWitnessProblem e₀)
  have hne : Nonempty (DirEdge (⊤ : SimpleGraph (Fin 2))) := ⟨e₀⟩
  rw [constrLipMax_def]; simp only [hne, ↓reduceDIte]
  exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl

/-- Joint non-vacuity witness instantiating every hypothesis of `thm2_bandit_opt` simultaneously
on `qcqpWitnessProblem` with `randCoordComp 2`, `T = 589824`, `a = 1`, `η = 1 / 768`,
`ζ = 1 / 589824`, and `δ = 147456`. -/
theorem qcqp_thm2_joint_witness :
    let P := qcqpWitnessProblem; let C := randCoordComp 2
    let T : ℕ := 589824; let a : ℝ := 1; let η : ℝ := 1 / 768
    let ζ : ℝ := 1 / 589824; let δ : ℝ := 147456
    let R : ℝ := 3; let r : ℝ := 2; let ωc : ℝ := 1 / 2
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (src : BanditStochasticSource P (Fin 2) (uniformFinMeasure 2) 0 r ζ Ω),
      Integrable (fun ω ↦ expectedCost P (banditAvgState C src δ η T ω)) src.prob ∧
      (∀ e : DirEdge (⊤ : SimpleGraph (Fin 2)), Integrable (fun ω ↦ P.constr e
        (banditAvgState C src δ η T ω e.src) (banditAvgState C src δ η T ω e.dst)) src.prob) ∧
      (∫ ω, expectedCost P (banditAvgState C src δ η T ω) ∂src.prob -
          expectedCost P qcqpWitnessOptimal ≤
        2 * R ^ 2 / (a * Real.sqrt T) +
        (a / Real.sqrt T) * ((16 / ωc ^ 2) * (2 : ℝ) ^ 2 *
          (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
          gradNormConst P ^ 2 + constrValNorm P ^ 2) +
        2 * Real.sqrt (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ) * constrLipMax P * R *
          constrValNorm P / (δ * a * r * Real.sqrt T) +
        4 * R * gradNormConst P / (r * (T : ℝ)) +
        4 * Real.sqrt (2 : ℝ) * gradNormConst P / (T : ℝ)) ∧
      (∀ e : DirEdge (⊤ : SimpleGraph (Fin 2)),
        ∫ ω, P.constr e (banditAvgState C src δ η T ω e.src)
            (banditAvgState C src δ η T ω e.dst) ∂src.prob ≤
          (1 / (T : ℝ) ^ ((1 : ℝ) / 4)) *
            (Real.sqrt (8 * gradNormConst P * R / a) +
              Real.sqrt (8 * δ * a * (R + r * Real.sqrt (2 : ℝ)) * gradNormConst P / r +
                8 * gradNormConst P * R * δ * a)) +
          (1 / Real.sqrt T) *
            Real.sqrt (((32 / ωc ^ 2) * (2 : ℝ) ^ 2 *
              (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
              gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2) +
              4 * Real.sqrt (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ) * constrLipMax P * R *
                constrValNorm P / (r * δ * a ^ 2) + 4 * R ^ 2 * δ) +
          (1 / Real.sqrt T) *
            Real.sqrt (δ * a ^ 2 * ((32 / ωc ^ 2) * (2 : ℝ) ^ 2 *
              (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
              gradNormConst P ^ 2 + 2 * constrValNorm P ^ 2) +
              4 * Real.sqrt (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ) * constrLipMax P * R *
                constrValNorm P / r) +
          (1 / (T : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.sqrt (8 * (R + r * Real.sqrt (2 : ℝ)) * gradNormConst P / (r * a)) +
          2 * R / (a * Real.sqrt T)) := by
  intro P C T a η ζ δ R r ωc
  obtain ⟨hSymm, hReg, hA1, hA2, hA3, hA4, hA5, hOpt, hComp⟩ := qcqpWitnessProblem_joint_witness
  have hν : IsProbabilityMeasure (uniformFinMeasure 2) :=
    (isCompressionOp_def (uniformFinMeasure 2) ωc C).mp hComp |>.1
  let Ω₀ := ∀ k, BanditCoordSpace 2 2 (Fin 2) (fun _ ↦ Unit) k
  let instΩ : MeasurableSpace Ω₀ := inferInstance
  let src : BanditStochasticSource P (Fin 2) (uniformFinMeasure 2) 0 r ζ Ω₀ :=
    mkCanonicalBanditSource (by omega : 1 ≤ 2) hA1 hA5 hReg hν
  have hsqrt : Real.sqrt (589824 : ℕ) = 768 := by
    rw [show ((589824 : ℕ) : ℝ) = (768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη : η = a / Real.sqrt T := by dsimp only [η, a, T]; rw [hsqrt]
  have hζ : ζ = 1 / (T : ℝ) := by dsimp only [ζ, T]; norm_num
  have hζr : ζ ≤ r := by dsimp only [ζ, r]; norm_num
  have hT_lb : 256 * a ^ 2 * (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax P ^ 2 / ωc ^ 2 ≤ (T : ℝ) := by
    dsimp only [P, a, ωc, T]; rw [dirEdgeCount_top_fin2_bandit, constrLipMax_qcqp_bandit]; norm_num
  have hdisc : Real.sqrt (1 - 256 * η ^ 2 *
      (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax P ^ 2 / ωc ^ 2) = 1 / 2 := by
    dsimp only [P, η, ωc]
    rw [dirEdgeCount_top_fin2_bandit, constrLipMax_qcqp_bandit, Nat.cast_ofNat,
      show 1 - 256 * (1 / 768 : ℝ) ^ 2 * (1 + (2 : ℝ)) * 12 ^ 2 / (1 / 2 : ℝ) ^ 2 =
        (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hδ_lo : (1 - Real.sqrt (1 - 256 * η ^ 2 *
      (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) ≤ δ := by
    rw [hdisc]; dsimp only [η, δ]; norm_num
  have hδ_hi : δ ≤ (1 + Real.sqrt (1 - 256 * η ^ 2 *
      (1 + (dirEdgeCount (⊤ : SimpleGraph (Fin 2)) : ℝ)) *
      constrLipMax P ^ 2 / ωc ^ 2)) / (4 * η ^ 2) := by
    rw [hdisc]; dsimp only [η, δ]; norm_num
  obtain ⟨h1, h2, h3, h4⟩ := thm2_bandit_opt (P := P) (R := R) (r := r) (ζ := ζ) (ωc := ωc)
    (C := C) (by omega) (by omega) hSymm hReg hA1 hA2 hA3 hA4 hA5 hComp src hOpt
    (by omega : 1 ≤ T) (by norm_num : 0 < a) hζ hζr hT_lb hη hδ_lo hδ_hi
  have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := Nat.cast_ofNat
  refine ⟨Ω₀, instΩ, src, h1, h2, ?_, ?_⟩
  · simpa only [hcast] using h3
  · intro e; simpa only [hcast] using h4 e

end ConcreteWitness

end Papers.arxiv_2112_12373

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_06444.SimultaneousSumRate
public import Papers.arxiv_2111_06444.SicSumRate
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Classical PS-SWIPT MAC: Decoding Cost Comparison and Non-Linear Rectifier Saturation

Section IV comparison between simultaneous decoding and Successive Interference Cancellation (SIC)
across all four decoding-cost families (convex exponential, concave logarithmic, linear, and
constant) and non-linear rectifier saturation sum-rate bounds from Pouria Nezhadmohammad, Mohsen
Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled Multiple Access Channel: Effects
of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Source correspondence

* Section IV, Fig. 3(a)–(d), lines 557–581: `concaveCostInv`, `linearCostInv`,
  `sicDirectRegion`, `sicSwappedRegion`, `sicTimeSharedRegion`, `expCost_add_le`,
  `swiptSimulMaxDepartureRegion_subset_sicTimeSharedRegion_expCost`,
  `sic_strictly_outperforms_simul_sumRate_expCost`, `concaveCost_add_ge`,
  `sicTimeSharedRegion_subset_swiptSimulMaxDepartureRegion_concaveCost`,
  `concaveCost_strict_slack_of_saturating_sic`,
  `simul_strictly_outperforms_sic_sumRate_concaveCost`, `linearCost_add`,
  `sicTimeSharedRegion_eq_swiptSimulMaxDepartureRegion_linearCost`,
  `constCost_threshold_comparison`.
* Section IV, Fig. 4, lines 582–595:
  `swiptRectifierDC_sumRate_lt_saturation_bound`.

## Formalization Notes

* None in Section IV.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Inverses and Analytical Properties of Concave and Linear Decoding Costs -/

/-- Inverse of the concave logarithmic decoding cost $\varphi^{-1}(P) = (2^{P/\beta} - 1)/2$. -/
def concaveCostInv (β P : ℝ) : ℝ := ((2 : ℝ) ^ (P / β) - 1) / 2
/-- Definitional expansion of `concaveCostInv`. -/
theorem concaveCostInv_def (β P : ℝ) :
    concaveCostInv β P = ((2 : ℝ) ^ (P / β) - 1) / 2 := by rfl
@[simp] theorem concaveCostInv_zero (β : ℝ) : concaveCostInv β 0 = 0 := by simp [concaveCostInv]
/-- Non-negativity of `concaveCostInv` on $[0, \infty)$ when $\beta > 0$. -/
theorem concaveCostInv_nonneg {β P : ℝ} (hβ : 0 < β) (hP : 0 ≤ P) :
    0 ≤ concaveCostInv β P := by
  rw [concaveCostInv_def]; linarith [Real.one_le_rpow one_le_two (div_nonneg hP hβ.le)]
/-- Global strict monotonicity of `concaveCostInv β` when $\beta > 0$. -/
theorem concaveCostInv_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (concaveCostInv β) :=
  fun _ _ hxy ↦ by
    rw [concaveCostInv_def, concaveCostInv_def]
    linarith [Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right hxy hβ)]
/-- Strict monotonicity of `concaveCostInv β` on $[0, \infty)$ when $\beta > 0$. -/
theorem concaveCostInv_strictMonoOn_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (concaveCostInv β) (Set.Ici 0) := (concaveCostInv_strictMono hβ).strictMonoOn _
/-- Global continuity of `concaveCostInv β`. -/
theorem continuous_concaveCostInv (β : ℝ) : Continuous (concaveCostInv β) := by
  rw [show concaveCostInv β = fun P ↦ ((2 : ℝ) ^ (P / β) - 1) / 2 from
    funext (concaveCostInv_def β)]
  exact ((Continuous.rpow continuous_const (continuous_id.div_const β)
    (fun _ ↦ Or.inl two_ne_zero)).sub continuous_const).div_const 2
/-- Continuity of `concaveCostInv β` on $[0, \infty)$. -/
theorem continuousOn_concaveCostInv_Ici (β : ℝ) :
    ContinuousOn (concaveCostInv β) (Set.Ici 0) := (continuous_concaveCostInv β).continuousOn
/-- Right-inverse identity $\varphi(\varphi^{-1}(P)) = P$ for `concaveCost` when $\beta > 0$. -/
theorem concaveCost_concaveCostInv {β P : ℝ} (hβ : 0 < β) :
    concaveCost β (concaveCostInv β P) = P := by
  rw [concaveCost_def, concaveCostInv_def,
    show 2 * (((2 : ℝ) ^ (P / β) - 1) / 2) + 1 = (2 : ℝ) ^ (P / β) by ring,
    Real.logb_rpow zero_lt_two (by norm_num), mul_div_cancel₀ _ hβ.ne']
/-- Left-inverse identity $\varphi^{-1}(\varphi(R)) = R$ for `concaveCost` on $[0, \infty)$. -/
theorem concaveCostInv_concaveCost {β R : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) :
    concaveCostInv β (concaveCost β R) = R := by
  rw [concaveCostInv_def, concaveCost_def, mul_div_cancel_left₀ _ hβ.ne',
    Real.rpow_logb zero_lt_two (by norm_num) (by linarith)]; ring
/-- Strict monotonicity of `concaveCost β` on $[0, \infty)$ when $\beta > 0$. -/
theorem concaveCost_strictMonoOn_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (concaveCost β) (Set.Ici 0) := fun x hx y hy hxy ↦ by
  rw [concaveCost_def, concaveCost_def]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_logb one_lt_two
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx]))
    (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hy])) (by linarith)) hβ
/-- Continuity of `concaveCost β` on $[0, \infty)$. -/
theorem continuousOn_concaveCost_Ici (β : ℝ) : ContinuousOn (concaveCost β) (Set.Ici 0) := by
  rw [show concaveCost β = fun R ↦ β * (Real.log (2 * R + 1) / Real.log 2) from
    funext fun R ↦ by rw [concaveCost_def, Real.logb]]
  have hlin : Continuous (fun R : ℝ ↦ 2 * R + 1) :=
    (continuous_const.mul continuous_id).add continuous_const
  exact continuousOn_const.mul ((hlin.continuousOn.log fun R hR ↦
    by linarith [Set.mem_Ici.mp hR]).div continuousOn_const
      fun _ _ ↦ Real.log_ne_zero_of_pos_of_ne_one two_pos (by norm_num))

/-- Inverse of the linear decoding cost function $\varphi^{-1}(P) = P / (2 \beta)$. -/
def linearCostInv (β P : ℝ) : ℝ := P / (2 * β)
/-- Definitional expansion of `linearCostInv`. -/
theorem linearCostInv_def (β P : ℝ) : linearCostInv β P = P / (2 * β) := by rfl
@[simp] theorem linearCostInv_zero (β : ℝ) : linearCostInv β 0 = 0 := by simp [linearCostInv]
/-- Non-negativity of `linearCostInv` on $[0, \infty)$ when $\beta > 0$. -/
theorem linearCostInv_nonneg {β P : ℝ} (hβ : 0 < β) (hP : 0 ≤ P) :
    0 ≤ linearCostInv β P := by rw [linearCostInv_def]; positivity
/-- Global strict monotonicity of `linearCostInv β` when $\beta > 0$. -/
theorem linearCostInv_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (linearCostInv β) :=
  fun _ _ hxy ↦ by
    rw [linearCostInv_def, linearCostInv_def]; exact div_lt_div_of_pos_right hxy (by positivity)
/-- Strict monotonicity of `linearCostInv β` on $[0, \infty)$ when $\beta > 0$. -/
theorem linearCostInv_strictMonoOn_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (linearCostInv β) (Set.Ici 0) := (linearCostInv_strictMono hβ).strictMonoOn _
/-- Global continuity of `linearCostInv β`. -/
theorem continuous_linearCostInv (β : ℝ) : Continuous (linearCostInv β) := by
  rw [show linearCostInv β = fun P ↦ P / (2 * β) from funext (linearCostInv_def β)]
  exact continuous_id.div_const (2 * β)
/-- Continuity of `linearCostInv β` on $[0, \infty)$. -/
theorem continuousOn_linearCostInv_Ici (β : ℝ) :
    ContinuousOn (linearCostInv β) (Set.Ici 0) := (continuous_linearCostInv β).continuousOn
/-- Right-inverse identity $\varphi(\varphi^{-1}(P)) = P$ for `linearCost` when $\beta > 0$. -/
theorem linearCost_linearCostInv {β P : ℝ} (hβ : 0 < β) :
    linearCost β (linearCostInv β P) = P := by
  rw [linearCost_def, linearCostInv_def]; field_simp [hβ.ne']
/-- Left-inverse identity $\varphi^{-1}(\varphi(R)) = R$ for `linearCost` when $\beta > 0$. -/
theorem linearCostInv_linearCost {β R : ℝ} (hβ : 0 < β) :
    linearCostInv β (linearCost β R) = R := by
  rw [linearCostInv_def, linearCost_def]; field_simp [hβ.ne']

/-! ### SIC Direct, Swapped, and Time-Shared Achievable Rate Regions -/

/-- Direct-order SIC achievable rate region decoding User 1 first and User 2 second. -/
def sicDirectRegion (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ ρ, IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ p.1 p.2}
/-- Definitional expansion of `sicDirectRegion`. -/
theorem sicDirectRegion_def (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    sicDirectRegion φ ψ h1 h2 P1 P2 N Np =
      {p | ∃ ρ, IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ p.1 p.2} := by rfl
@[simp] theorem mem_sicDirectRegion_iff (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) (p : ℝ × ℝ) :
    p ∈ sicDirectRegion φ ψ h1 h2 P1 P2 N Np ↔
      ∃ ρ, IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ p.1 p.2 := Iff.rfl
/-- Swapped-order SIC achievable rate region decoding User 2 first and User 1 second. -/
def sicSwappedRegion (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ ρ, IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ p.1 p.2}
/-- Definitional expansion of `sicSwappedRegion`. -/
theorem sicSwappedRegion_def (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    sicSwappedRegion φ ψ h1 h2 P1 P2 N Np =
      {p | ∃ ρ, IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ p.1 p.2} := by rfl
@[simp] theorem mem_sicSwappedRegion_iff (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) (p : ℝ × ℝ) :
    p ∈ sicSwappedRegion φ ψ h1 h2 P1 P2 N Np ↔
      ∃ ρ, IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ p.1 p.2 := Iff.rfl
/-- Time-shared SIC achievable rate region as the convex hull of direct and swapped regions. -/
def sicTimeSharedRegion (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (sicDirectRegion φ ψ h1 h2 P1 P2 N Np ∪ sicSwappedRegion φ ψ h1 h2 P1 P2 N Np)
/-- Definitional expansion of `sicTimeSharedRegion`. -/
theorem sicTimeSharedRegion_def (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np = convexHull ℝ
      (sicDirectRegion φ ψ h1 h2 P1 P2 N Np ∪ sicSwappedRegion φ ψ h1 h2 P1 P2 N Np) := by rfl
/-- Convexity of the time-shared SIC achievable rate region. -/
theorem convex_sicTimeSharedRegion (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    Convex ℝ (sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np) := by
  rw [sicTimeSharedRegion_def]; exact convex_convexHull ℝ _
/-- Every direct-order SIC achievable pair belongs to `sicTimeSharedRegion`. -/
theorem sicDirectRegion_subset_sicTimeSharedRegion (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    sicDirectRegion φ ψ h1 h2 P1 P2 N Np ⊆ sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np := by
  rw [sicTimeSharedRegion_def]; exact Set.subset_union_left.trans (subset_convexHull ℝ _)
/-- Every swapped-order SIC achievable pair belongs to `sicTimeSharedRegion`. -/
theorem sicSwappedRegion_subset_sicTimeSharedRegion (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np : ℝ) :
    sicSwappedRegion φ ψ h1 h2 P1 P2 N Np ⊆ sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np := by
  rw [sicTimeSharedRegion_def]; exact Set.subset_union_right.trans (subset_convexHull ℝ _)

private lemma sicG2_le_swiptSimulRate1Bound {h1 h2 P1 P2 N Np ρ : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    sicG2 h1 h2 P1 P2 N Np (1 - ρ) ≤ swiptSimulRate1Bound h1 P1 N Np ρ := by
  rw [sicG2_def, sicNu_def, swiptSimulRate1Bound_def, swiptIdRate_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hden_s : 0 < (1 - ρ) * N + Np := by positivity
  have h0 : 0 ≤ (1 - ρ) * (h1 ^ 2 * P1) / ((1 - ρ) * (h2 ^ 2 * P2 + N) + Np) := by positivity
  have h1 : 0 ≤ (1 - ρ) * (h1 ^ 2 * P1) / ((1 - ρ) * N + Np) := by positivity
  exact (macRate_le_macRate_iff (by linarith) (by linarith)).mpr
    (div_le_div_of_nonneg_left (by positivity) hden_s (by
      have : 0 ≤ (1 - ρ) * (h2 ^ 2 * P2) := by positivity
      linarith))

private lemma isSwiptSimulAchievableAt_comm {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (h : IsSwiptSimulAchievableAt φInv ψ h2 h1 P2 P1 N Np ρ R2 R1) :
    IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp h with
    ⟨hρ0, hρ1, hR2, hR1, hB1, hB2, hSum, hCost⟩
  rw [swiptSimulRate1Bound_def, ← swiptSimulRate2Bound_def] at hB1
  rw [swiptSimulRate2Bound_def, ← swiptSimulRate1Bound_def] at hB2
  rw [swiptSimulSumRateBound_def, add_comm (h2 ^ 2 * P2) (h1 ^ 2 * P1),
    ← swiptSimulSumRateBound_def] at hSum
  rw [swiptSimulCostBound_def, swiptHarvestedPower_def, swiptTotalPower_comm h1 h2 P1 P2 N]
    at hCost
  rw [isSwiptSimulAchievableAt_iff, swiptSimulCostBound_def, swiptHarvestedPower_def]
  exact ⟨hρ0, hρ1, hR1, hR2, hB2, hB1, by linarith, by linarith⟩

private lemma convexHull_sumRate_lt_of_forall {S : Set (ℝ × ℝ)} {M : ℝ}
    (hS : ∀ q ∈ S, q.1 + q.2 < M) {p : ℝ × ℝ} (hp : p ∈ convexHull ℝ S) : p.1 + p.2 < M := by
  rcases mem_convexHull_iff_exists_fintype.mp hp with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  rcases Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero :
    ∑ i : ι, w i ≠ 0) with ⟨i0, hi0, hwi0⟩
  have hsum_eq : (∑ i, w i • z i).1 + (∑ i, w i • z i).2 = ∑ i, w i * ((z i).1 + (z i).2) := by
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ← Finset.sum_add_distrib, mul_add]
  have hlt := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hS _ (hz i)).le (hw0 i))
    ⟨i0, hi0, mul_lt_mul_of_pos_left (hS _ (hz i0)) (lt_of_le_of_ne (hw0 i0) hwi0.symm)⟩
  have hM : ∑ i, w i * M = M := by rw [← Finset.sum_mul, hw1, one_mul]
  linarith

private lemma exists_lt_Ioo_of_continuousWithinAt {f : ℝ → ℝ} {ρ0 : ℝ}
    (hρ0 : 0 < ρ0) (hρ1 : ρ0 ≤ 1) (hc : ContinuousWithinAt f (Set.Icc 0 1) ρ0) (hpos : 0 < f ρ0) :
    ∃ ρ' ∈ Set.Ioo (0 : ℝ) ρ0, ρ' ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < f ρ' := by
  rcases Metric.continuousWithinAt_iff.mp hc (f ρ0) hpos with ⟨r, hr, hb⟩
  let ε := min (r / 2) (ρ0 / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos hρ0)
  have h1 : ε ≤ r / 2 := min_le_left _ _; have h2 : ε ≤ ρ0 / 2 := min_le_right _ _
  have hρ'_mem : ρ0 - ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith only [hρ0, h2], by linarith only [hρ1, hε]⟩
  have hb' := hb hρ'_mem (by
    rw [Real.dist_eq, show ρ0 - ε - ρ0 = -ε by ring, abs_neg, abs_of_pos hε]
    linarith only [hr, h1])
  rw [Real.dist_eq] at hb'
  exact ⟨ρ0 - ε, ⟨by linarith only [hρ0, h2], sub_lt_self ρ0 hε⟩, hρ'_mem,
    by linarith only [(abs_lt.mp hb').1]⟩

private lemma swiptSimulMaxDepartureRegion_subset_sicTimeSharedRegion_of_cost
    {φ φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np)
    (hCost_bound : ∀ ρ r1 r2, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ r1 → 0 ≤ r2 →
      r1 + r2 ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ →
      φ r1 + φ r2 ≤ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)) :
    swiptSimulMaxDepartureRegion φInv ψ h1 h2 P1 P2 N Np ⊆
      sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np := by
  rw [swiptSimulMaxDepartureRegion_def]
  refine convexHull_min (fun ⟨R1, R2⟩ hp ↦ ?_) (convex_sicTimeSharedRegion _ _ _ _ _ _ _ _)
  rcases (mem_swiptSimulRegion_iff _ _ _ _ _ _ _ _ _).mp hp with ⟨ρ, hAch⟩
  rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
    ⟨hρ0, hρ1, hR1, hR2, hB1, hB2, hSum, hCost⟩
  let S := R1 + R2
  let g1_dir := sicG1 h2 P2 N Np (1 - ρ); let g1_swap := sicG1 h1 P1 N Np (1 - ρ)
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hg_dir_sum : sicG2 h1 h2 P1 P2 N Np (1 - ρ) + g1_dir =
      swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ := by
    rw [sicG2_add_sicG1 hP1 hP2 hN hNp h1ρ, sub_sub_cancel, swiptSimulSumRateBound_def]
  have hg_swap_sum : sicG2 h2 h1 P2 P1 N Np (1 - ρ) + g1_swap =
      swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ := by
    rw [sicG2_add_sicG1 hP2 hP1 hN hNp h1ρ, sub_sub_cancel, add_comm (h2 ^ 2 * P2) (h1 ^ 2 * P1),
      swiptSimulSumRateBound_def]
  rw [swiptSimulRate2Bound_def, ← sub_sub_cancel 1 ρ, ← sicG1_eq_swiptIdRate] at hB2
  rw [swiptSimulRate1Bound_def, ← sub_sub_cancel 1 ρ, ← sicG1_eq_swiptIdRate] at hB1
  let umin := max (0 : ℝ) (S - g1_dir); let umax := min S g1_swap
  have humin_le_R1 : umin ≤ R1 := max_le hR1 (by dsimp [S]; linarith)
  have hR1_le_umax : R1 ≤ umax := le_min (by dsimp [S]; linarith) hB1
  have humin_le_S : umin ≤ S := max_le (by dsimp [S]; linarith)
    (sub_le_self S (sicG1_nonneg hP2 hN hNp h1ρ))
  have hq1 : (umin, S - umin) ∈ sicDirectRegion φ ψ h1 h2 P1 P2 N Np :=
    (mem_sicDirectRegion_iff _ _ _ _ _ _ _ _ _).mpr ⟨ρ,
      (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hρ0, hρ1, le_max_left _ _,
        sub_nonneg.mpr humin_le_S, max_le (sicG2_nonneg hP1 hP2 hN hNp h1ρ) (by linarith),
        sub_le_iff_le_add.mpr (by linarith [le_max_right (0 : ℝ) (S - g1_dir)]),
        hCost_bound ρ umin (S - umin) hρ0 hρ1 (le_max_left _ _) (sub_nonneg.mpr humin_le_S)
          (by dsimp [S]; linarith)⟩⟩
  have hq2 : (umax, S - umax) ∈ sicSwappedRegion φ ψ h1 h2 P1 P2 N Np :=
    (mem_sicSwappedRegion_iff _ _ _ _ _ _ _ _ _).mpr ⟨ρ,
      (isSicSwappedAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr
        ((isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hρ0, hρ1,
          sub_nonneg.mpr (min_le_left _ _),
          le_min (by dsimp [S]; linarith) (sicG1_nonneg hP1 hN hNp h1ρ),
          by dsimp only [umax]; rcases min_cases S g1_swap with ⟨heq, _⟩ | ⟨heq, _⟩
             · rw [heq, sub_self]; exact sicG2_nonneg hP2 hP1 hN hNp h1ρ
             · rw [heq]; linarith,
          min_le_right _ _, by
            rw [swiptTotalPower_comm h1 h2 P1 P2 N]
            exact hCost_bound ρ (S - umax) umax hρ0 hρ1 (sub_nonneg.mpr (min_le_left _ _))
              (le_min (by dsimp [S]; linarith) (sicG1_nonneg hP1 hN hNp h1ρ))
              (by dsimp [S]; linarith)⟩)⟩
  have hq1_mem := sicDirectRegion_subset_sicTimeSharedRegion _ _ _ _ _ _ _ _ hq1
  have hq2_mem := sicSwappedRegion_subset_sicTimeSharedRegion _ _ _ _ _ _ _ _ hq2
  rcases eq_or_lt_of_le (humin_le_R1.trans hR1_le_umax) with heq | hlt
  · have hR1_eq : R1 = umin := le_antisymm (hR1_le_umax.trans_eq heq.symm) humin_le_R1
    have hR2_eq : R2 = S - umin := by dsimp [S]; linarith
    rwa [hR1_eq, hR2_eq]
  · let t : ℝ := (umax - R1) / (umax - umin); have hden : 0 < umax - umin := sub_pos.mpr hlt
    have h1t : 1 - t = (R1 - umin) / (umax - umin) := by
      dsimp [t]; rw [one_sub_div hden.ne']; ring
    have hpair : (R1, R2) = t • (umin, S - umin) + (1 - t) • (umax, S - umax) := by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, h1t] <;> dsimp [t, S] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden.ne'] <;> ring
    rw [hpair]
    exact convex_sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np hq1_mem hq2_mem
      (div_nonneg (sub_nonneg.mpr hR1_le_umax) hden.le)
      (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))) (by ring)

private lemma sicTimeSharedRegion_subset_swiptSimulMaxDepartureRegion_of_cost
    {φ φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np)
    (hCost_bound : ∀ ρ r1 r2 a, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ r1 → 0 ≤ r2 →
      φ r1 + φ r2 ≤ ψ (ρ * a) → r1 + r2 ≤ φInv (ψ (ρ * a))) :
    sicTimeSharedRegion φ ψ h1 h2 P1 P2 N Np ⊆
      swiptSimulMaxDepartureRegion φInv ψ h1 h2 P1 P2 N Np := by
  have hpt : ∀ {hA hB PA PB ρ r1 r2 : ℝ}, 0 ≤ PA → 0 ≤ PB →
      IsSicAchievableAt φ ψ hA hB PA PB N Np ρ r1 r2 →
      IsSwiptSimulAchievableAt φInv ψ hA hB PA PB N Np ρ r1 r2 := by
    intro hA hB PA PB ρ r1 r2 hPA hPB hAch
    rcases (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
      ⟨hρ0, hρ1, hr1, hr2, h16, h17, h18⟩
    have hB2 : r2 ≤ swiptSimulRate2Bound hB PB N Np ρ := by
      rwa [swiptSimulRate2Bound_def, ← sub_sub_cancel 1 ρ, ← sicG1_eq_swiptIdRate]
    have hSum : r1 + r2 ≤ swiptSimulSumRateBound hA hB PA PB N Np ρ := by
      have hc := sicG2_add_sicG1 (h1 := hA) (h2 := hB) hPA hPB hN hNp (sub_nonneg.mpr hρ1)
      rw [sub_sub_cancel, ← swiptSimulSumRateBound_def] at hc; linarith
    have hCost : r1 + r2 ≤ swiptSimulCostBound φInv ψ hA hB PA PB N ρ := by
      rw [swiptSimulCostBound_def, swiptHarvestedPower_def]
      exact hCost_bound ρ r1 r2 (swiptTotalPower hA hB PA PB N) hρ0 hρ1 hr1 hr2 h18
    exact (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hρ0, hρ1, hr1, hr2,
      h16.trans (sicG2_le_swiptSimulRate1Bound hPA hPB hN hNp hρ1), hB2, hSum, hCost⟩
  rw [sicTimeSharedRegion_def, swiptSimulMaxDepartureRegion_def]
  refine convexHull_mono ?_
  rintro ⟨R1, R2⟩ (⟨ρ, h⟩ | ⟨ρ, h⟩)
  · exact (mem_swiptSimulRegion_iff _ _ _ _ _ _ _ _ _).mpr ⟨ρ, hpt hP1 hP2 h⟩
  · exact (mem_swiptSimulRegion_iff _ _ _ _ _ _ _ _ _).mpr ⟨ρ, isSwiptSimulAchievableAt_comm
      (hpt hP2 hP1 ((isSicSwappedAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp h))⟩

/-! ### Convex Decoding Cost: Polymatroid Inclusion and Strict SIC Outperformance -/

/-- Superadditivity of `expCost`: $\varphi(R_1) + \varphi(R_2) \le \varphi(R_1 + R_2)$ on
$[0, \infty)$, strict when $R_1, R_2 > 0$. -/
theorem expCost_add_le {β R1 R2 : ℝ} (hβ : 0 < β) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) :
    expCost β R1 + expCost β R2 ≤ expCost β (R1 + R2) ∧
      (0 < R1 → 0 < R2 → expCost β R1 + expCost β R2 < expCost β (R1 + R2)) := by
  have h_id : expCost β (R1 + R2) - (expCost β R1 + expCost β R2) =
      β * ((2 : ℝ) ^ (2 * R1) - 1) * ((2 : ℝ) ^ (2 * R2) - 1) := by
    rw [expCost_def, expCost_def, expCost_def,
      show (2 : ℝ) ^ (2 * (R1 + R2)) = (2 : ℝ) ^ (2 * R1) * (2 : ℝ) ^ (2 * R2) by
        rw [mul_add, Real.rpow_add zero_lt_two]]; ring
  have h1 : 0 ≤ (2 : ℝ) ^ (2 * R1) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow one_le_two (by linarith))
  have h2 : 0 ≤ (2 : ℝ) ^ (2 * R2) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow one_le_two (by linarith))
  refine ⟨sub_nonneg.mp (by rw [h_id]; positivity), fun h1p h2p ↦ sub_pos.mp ?_⟩
  have h1p' : 0 < (2 : ℝ) ^ (2 * R1) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith))
  have h2p' : 0 < (2 : ℝ) ^ (2 * R2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith))
  rw [h_id]; positivity

/-- Under convex exponential decoding cost, the simultaneous maximum departure region is a subset
of the time-shared SIC achievable region. -/
theorem swiptSimulMaxDepartureRegion_subset_sicTimeSharedRegion_expCost {ψ : ℝ → ℝ}
    {β h1 h2 P1 P2 N Np : ℝ} (hβ : 0 < β) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) :
    swiptSimulMaxDepartureRegion (expCostInv β) ψ h1 h2 P1 P2 N Np ⊆
      sicTimeSharedRegion (expCost β) ψ h1 h2 P1 P2 N Np := by
  refine swiptSimulMaxDepartureRegion_subset_sicTimeSharedRegion_of_cost hP1 hP2 hN hNp
    fun ρ r1 r2 hρ0 _ hr1 hr2 hCost ↦ ?_
  rw [swiptSimulCostBound_def, swiptHarvestedPower_def] at hCost
  calc expCost β r1 + expCost β r2 ≤ expCost β (r1 + r2) := (expCost_add_le hβ hr1 hr2).1
    _ ≤ expCost β (expCostInv β (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N))) :=
      (expCost_strictMono hβ).monotone hCost
    _ = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) :=
      expCost_expCostInv hβ (hψ_nn _ (mul_nonneg hρ0 (swiptTotalPower_nonneg hP1 hP2 hN)))

/-- Under convex exponential decoding cost with positive gains and powers, the simultaneous
sum-rate optimal corner $(g_2(1-\tilde{\rho}), g_1(1-\tilde{\rho}))$ has strict SIC cost slack,
and decreasing $\rho$ slightly yields a SIC-achievable pair whose sum rate strictly beats every
simultaneously achievable pair. -/
theorem sic_strictly_outperforms_simul_sumRate_expCost {ψ : ℝ → ℝ}
    {β h1 h2 P1 P2 N Np : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hβ : 0 < β) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0) :
    ∃ ρTilde ∈ Set.Ioo (0 : ℝ) 1, ∃ R1Star R2Star,
      0 < R1Star ∧ 0 < R2Star ∧
      R1Star + R2Star = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde ∧
      IsSwiptP1Optimal (expCostInv β) ψ h1 h2 P1 P2 N Np ρTilde R1Star R2Star ∧
      expCost β R1Star + expCost β R2Star < ψ (ρTilde * swiptTotalPower h1 h2 P1 P2 N) ∧
      ∃ ρ' ∈ Set.Ioo (0 : ℝ) ρTilde, ∃ R1' R2',
        IsSicAchievableAt (expCost β) ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧
        (∀ p ∈ swiptSimulMaxDepartureRegion (expCostInv β) ψ h1 h2 P1 P2 N Np,
          p.1 + p.2 < R1' + R2') ∧
        (∀ ρ R1 R2, IsSwiptSimulAchievableAt (expCostInv β) ψ h1 h2 P1 P2 N Np ρ R1 R2 →
          R1 + R2 < R1' + R2') := by
  let a := swiptTotalPower h1 h2 P1 P2 N
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 hP2.le hN
  rcases swiptP1_optimal_ps_factor_unique (φ := expCost β) (φInv := expCostInv β)
    (ψ := ψ) (h1 := h1) (h2 := h2) (P1 := P1) (P2 := P2) (N := N) (Np := Np)
    hh1 hP1 hP2.le hN hNp (continuousOn_expCostInv_Ici hβ) hψ_cont
    (expCostInv_strictMonoOn_Ici hβ) hψ_mono (expCostInv_zero β) hψ0
    (fun _ _ ↦ expCostInv_expCost hβ) (fun _ hP ↦ expCost_expCostInv hβ hP) with
    ⟨ρTilde, hρT_Ioo, hEq14, _, ⟨R1T, R2T, hOptT⟩, hAll⟩
  have h1ρT : 0 < 1 - ρTilde := sub_pos.mpr hρT_Ioo.2
  let R1Star := sicG2 h1 h2 P1 P2 N Np (1 - ρTilde)
  let R2Star := sicG1 h2 P2 N Np (1 - ρTilde)
  have hR1_pos : 0 < R1Star := sicG2_pos hh1 hP1 hP2.le hN hNp h1ρT
  have hR2_pos : 0 < R2Star := sicG1_pos hh2 hP2 hN hNp h1ρT
  have hSumStar : R1Star + R2Star = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde := by
    dsimp [R1Star, R2Star]
    rw [sicG2_add_sicG1 hP1.le hP2.le hN hNp h1ρT.le, sub_sub_cancel, swiptSimulSumRateBound_def]
  have hEq14' : expCost β (R1Star + R2Star) = ψ (ρTilde * a) := by
    rw [hSumStar, swiptSimulSumRateBound_def, swiptIdRate_def, ← swiptTotalPower_sub_noise]
    exact hEq14
  have hOptStar : IsSwiptP1Optimal (expCostInv β) ψ h1 h2 P1 P2 N Np ρTilde R1Star R2Star :=
    (isSwiptP1Optimal_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨
      (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hρT_Ioo.1.le, hρT_Ioo.2.le,
        hR1_pos.le, hR2_pos.le, sicG2_le_swiptSimulRate1Bound hP1.le hP2.le hN hNp hρT_Ioo.2.le,
        by rw [swiptSimulRate2Bound_def, ← sub_sub_cancel 1 ρTilde, ← sicG1_eq_swiptIdRate],
        le_of_eq hSumStar, by
          rw [swiptSimulCostBound_def, swiptHarvestedPower_def, ← hEq14', expCostInv_expCost hβ]⟩,
      fun ρ' R1' R2' hAch' ↦ by
        have h2 := (hAll ρTilde R1T R2T hOptT).2
        rw [swiptTotalPower_sub_noise, ← swiptIdRate_def, ← swiptSimulSumRateBound_def] at h2
        linarith [((isSwiptP1Optimal_iff _ _ _ _ _ _ _ _ _ _ _).mp hOptT).2 ρ' R1' R2' hAch']⟩
  have hSlack : expCost β R1Star + expCost β R2Star < ψ (ρTilde * a) := by
    rw [← hEq14']; exact (expCost_add_le hβ hR1_pos.le hR2_pos.le).2 hR1_pos hR2_pos
  have h1x : Set.MapsTo (fun x : ℝ ↦ 1 - x) (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hx ↦
    ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have cg : ContinuousWithinAt (fun ρ : ℝ ↦ ψ (ρ * a) -
      (expCost β (sicG2 h1 h2 P1 P2 N Np (1 - ρ)) + expCost β (sicG1 h2 P2 N Np (1 - ρ))))
      (Set.Icc 0 1) ρTilde :=
    ((hψ_cont.comp (continuous_id.mul continuous_const).continuousOn
      (fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg (Set.mem_Icc.mp hx).1 ha.le))).sub
      (((continuous_expCost β).comp_continuousOn ((continuousOn_sicG2_Icc hP1.le hP2.le hN
        hNp).comp (continuous_const.sub continuous_id).continuousOn h1x)).add
        ((continuous_expCost β).comp_continuousOn ((continuousOn_sicG1_Icc hP2.le hN hNp).comp
          (continuous_const.sub continuous_id).continuousOn h1x))))
      ρTilde ⟨hρT_Ioo.1.le, hρT_Ioo.2.le⟩
  rcases exists_lt_Ioo_of_continuousWithinAt hρT_Ioo.1 hρT_Ioo.2.le cg (sub_pos.mpr hSlack) with
    ⟨ρ', hρ'_Ioo, hρ'_mem, hg'⟩
  let R1' := sicG2 h1 h2 P1 P2 N Np (1 - ρ'); let R2' := sicG1 h2 P2 N Np (1 - ρ')
  have h1ρ' : 0 ≤ 1 - ρ' := sub_nonneg.mpr hρ'_mem.2
  have hAch' : IsSicAchievableAt (expCost β) ψ h1 h2 P1 P2 N Np ρ' R1' R2' :=
    (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hρ'_mem.1, hρ'_mem.2,
      sicG2_nonneg hP1.le hP2.le hN hNp h1ρ', sicG1_nonneg hP2.le hN hNp h1ρ', le_rfl, le_rfl,
      (sub_pos.mp hg').le⟩
  have hGt : swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde < R1' + R2' := by
    dsimp [R1', R2']
    rw [sicG2_add_sicG1 hP1.le hP2.le hN hNp h1ρ', sub_sub_cancel, ← swiptSimulSumRateBound_def]
    exact swiptSimulSumRateBound_strictAntiOn_Icc hh1 hP1 hP2.le hN hNp hρ'_mem
      ⟨hρT_Ioo.1.le, hρT_Ioo.2.le⟩ hρ'_Ioo.2
  have hOptStar' := (isSwiptP1Optimal_iff _ _ _ _ _ _ _ _ _ _ _).mp hOptStar
  refine ⟨ρTilde, hρT_Ioo, R1Star, R2Star, hR1_pos, hR2_pos, hSumStar, hOptStar, hSlack,
    ρ', hρ'_Ioo, R1', R2', hAch', fun p hp ↦ ?_, fun ρ R1 R2 hAch ↦ ?_⟩
  · rw [swiptSimulMaxDepartureRegion_def] at hp
    have hle := sic_convexHull_sumRate_le_of_forall (fun q hq ↦ by
      rcases (mem_swiptSimulRegion_iff _ _ _ _ _ _ _ _ _).mp hq with ⟨_, hqAch⟩
      exact hOptStar'.2 _ _ _ hqAch) hp
    linarith [hle, hSumStar, hGt]
  · linarith [hOptStar'.2 ρ R1 R2 hAch, hSumStar, hGt]

/-! ### Concave Decoding Cost: SIC-in-Simultaneous Inclusion and Strict Outperformance -/

/-- Subadditivity of `concaveCost`: $\varphi(R_1 + R_2) \le \varphi(R_1) + \varphi(R_2)$ on
$[0, \infty)$, strict when $R_1, R_2 > 0$. -/
theorem concaveCost_add_ge {β R1 R2 : ℝ} (hβ : 0 < β) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) :
    concaveCost β (R1 + R2) ≤ concaveCost β R1 + concaveCost β R2 ∧
      (0 < R1 → 0 < R2 → concaveCost β (R1 + R2) < concaveCost β R1 + concaveCost β R2) := by
  have h_sum : concaveCost β R1 + concaveCost β R2 =
      β * Real.logb 2 (2 * (R1 + R2) + 1 + 4 * R1 * R2) := by
    rw [concaveCost_def, concaveCost_def, ← mul_add, ← Real.logb_mul (by linarith) (by linarith)]
    congr 2; ring
  rw [h_sum, concaveCost_def]
  have harg0 : 0 < 2 * (R1 + R2) + 1 := by linarith
  have h4 : 0 ≤ 4 * R1 * R2 := by positivity
  have hmono := Real.strictMonoOn_logb one_lt_two
  refine ⟨mul_le_mul_of_nonneg_left (hmono.monotoneOn (Set.mem_Ioi.mpr harg0)
      (Set.mem_Ioi.mpr (by linarith)) (by linarith)) hβ.le,
    fun h1p h2p ↦ mul_lt_mul_of_pos_left (hmono (Set.mem_Ioi.mpr harg0)
      (Set.mem_Ioi.mpr (by linarith [mul_pos h1p h2p])) (by linarith [mul_pos h1p h2p])) hβ⟩

/-- Under concave logarithmic decoding cost, the time-shared SIC achievable region is a subset
of the simultaneous maximum departure region. -/
theorem sicTimeSharedRegion_subset_swiptSimulMaxDepartureRegion_concaveCost {ψ : ℝ → ℝ}
    {β h1 h2 P1 P2 N Np : ℝ} (hβ : 0 < β) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) :
    sicTimeSharedRegion (concaveCost β) ψ h1 h2 P1 P2 N Np ⊆
      swiptSimulMaxDepartureRegion (concaveCostInv β) ψ h1 h2 P1 P2 N Np := by
  refine sicTimeSharedRegion_subset_swiptSimulMaxDepartureRegion_of_cost hP1 hP2 hN hNp
    fun ρ r1 r2 a _ _ hr1 hr2 h18 ↦ ?_
  rw [← concaveCostInv_concaveCost hβ (add_nonneg hr1 hr2)]
  exact (concaveCostInv_strictMono hβ).monotone ((concaveCost_add_ge hβ hr1 hr2).1.trans h18)

/-- Strict decoding-cost slack under concave logarithmic cost when $R_1, R_2 > 0$ saturate the
SIC power-domain decoding-cost budget. -/
theorem concaveCost_strict_slack_of_saturating_sic {ψ : ℝ → ℝ}
    {β h1 h2 P1 P2 N ρ R1 R2 : ℝ} (hβ : 0 < β) (hR1 : 0 < R1) (hR2 : 0 < R2)
    (hSat : concaveCost β R1 + concaveCost β R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)) :
    concaveCost β (R1 + R2) < ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
      R1 + R2 < swiptSimulCostBound (concaveCostInv β) ψ h1 h2 P1 P2 N ρ := by
  have hlt : concaveCost β (R1 + R2) < ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) := by
    rw [← hSat]; exact (concaveCost_add_ge hβ hR1.le hR2.le).2 hR1 hR2
  refine ⟨hlt, ?_⟩
  rw [swiptSimulCostBound_def, swiptHarvestedPower_def,
    ← concaveCostInv_concaveCost hβ (add_pos hR1 hR2).le]
  exact concaveCostInv_strictMono hβ hlt

/-- Under concave logarithmic decoding cost with positive gains and powers, simultaneous decoding
achieves a global maximum sum rate strictly greater than the sum rate of every point in the
time-shared SIC achievable region. -/
theorem simul_strictly_outperforms_sic_sumRate_concaveCost {ψ : ℝ → ℝ}
    {β h1 h2 P1 P2 N Np : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hβ : 0 < β) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hψ0 : ψ 0 = 0) :
    ∃ ρTilde ∈ Set.Ioo (0 : ℝ) 1, ∃ R1Star R2Star,
      IsSwiptP1Optimal (concaveCostInv β) ψ h1 h2 P1 P2 N Np ρTilde R1Star R2Star ∧
      (R1Star, R2Star) ∈ swiptSimulMaxDepartureRegion (concaveCostInv β) ψ h1 h2 P1 P2 N Np ∧
      ∀ p ∈ sicTimeSharedRegion (concaveCost β) ψ h1 h2 P1 P2 N Np,
        p.1 + p.2 < R1Star + R2Star := by
  let a := swiptTotalPower h1 h2 P1 P2 N
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 hP2.le hN
  rcases swiptP1_optimal_ps_factor_unique (φ := concaveCost β) (φInv := concaveCostInv β)
    (ψ := ψ) (h1 := h1) (h2 := h2) (P1 := P1) (P2 := P2) (N := N) (Np := Np)
    hh1 hP1 hP2.le hN hNp (continuousOn_concaveCostInv_Ici β) hψ_cont
    (concaveCostInv_strictMonoOn_Ici hβ) hψ_mono (concaveCostInv_zero β) hψ0
    (fun _ hR ↦ concaveCostInv_concaveCost hβ hR) (fun _ _ ↦ concaveCost_concaveCostInv hβ) with
    ⟨ρTilde, hρT_Ioo, hEq14, _, ⟨R1Star, R2Star, hOptStar⟩, hAll⟩
  have hsumStar : R1Star + R2Star = swiptSimulSumRateBound h1 h2 P1 P2 N Np ρTilde := by
    have h2 := (hAll ρTilde R1Star R2Star hOptStar).2
    rwa [swiptTotalPower_sub_noise, ← swiptIdRate_def, ← swiptSimulSumRateBound_def] at h2
  have hEq14' : concaveCost β (R1Star + R2Star) = ψ (ρTilde * a) := by
    rw [hsumStar, swiptSimulSumRateBound_def, swiptIdRate_def, ← swiptTotalPower_sub_noise]
    exact hEq14
  have hOptStar' := (isSwiptP1Optimal_iff _ _ _ _ _ _ _ _ _ _ _).mp hOptStar
  have hAchStar := (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hOptStar'.1
  have hS0 : 0 ≤ R1Star + R2Star := add_nonneg hAchStar.2.2.1 hAchStar.2.2.2.1
  have hdirect_lt : ∀ {hA hB PA PB : ℝ} (hhA : 0 < hA) (hhB : 0 < hB) (hPA : 0 < PA)
      (hPB : 0 < PB) (hPow : swiptTotalPower hA hB PA PB N = a)
      (hSumEq : swiptSimulSumRateBound hA hB PA PB N Np ρTilde = R1Star + R2Star),
      ∀ q ∈ sicDirectRegion (concaveCost β) ψ hA hB PA PB N Np,
        q.1 + q.2 < R1Star + R2Star := by
    rintro hA hB PA PB hhA hhB hPA hPB hPow hSumEq ⟨r1, r2⟩ hq
    rcases (mem_sicDirectRegion_iff _ _ _ _ _ _ _ _ _).mp hq with ⟨ρ, hAch⟩
    rcases (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
      ⟨hρ0, hρ1, hr1, hr2, h16, h17, h18⟩
    dsimp only at hr1 hr2 h16 h17 h18
    by_contra hnot
    have hge : R1Star + R2Star ≤ r1 + r2 := not_lt.mp hnot
    have hSum_le : r1 + r2 ≤ swiptSimulSumRateBound hA hB PA PB N Np ρ := by
      have hc := sicG2_add_sicG1 (h1 := hA) (h2 := hB) hPA.le hPB.le hN hNp (sub_nonneg.mpr hρ1)
      rw [sub_sub_cancel, ← swiptSimulSumRateBound_def] at hc; linarith
    have hρ_le : ρ ≤ ρTilde := by
      by_contra hgt
      linarith [swiptSimulSumRateBound_strictAntiOn_Icc (h2 := hB) hhA hPA hPB.le hN hNp
        ⟨hρT_Ioo.1.le, hρT_Ioo.2.le⟩ ⟨hρ0, hρ1⟩ (not_le.mp hgt)]
    have hc_le : concaveCost β (R1Star + R2Star) ≤ concaveCost β (r1 + r2) :=
      (concaveCost_strictMonoOn_Ici hβ).monotoneOn (Set.mem_Ici.mpr hS0)
        (Set.mem_Ici.mpr (add_nonneg hr1 hr2)) hge
    have hψ_le : ψ (ρ * a) ≤ ψ (ρTilde * a) := hψ_mono.monotoneOn
      (Set.mem_Ici.mpr (mul_nonneg hρ0 ha.le)) (Set.mem_Ici.mpr (mul_nonneg hρT_Ioo.1.le ha.le))
      (mul_le_mul_of_nonneg_right hρ_le ha.le)
    rw [hPow] at h18
    have hsub := (concaveCost_add_ge hβ hr1 hr2).1
    have hρ_eq : ρ = ρTilde := mul_right_cancel₀ ha.ne'
      (hψ_mono.injOn (Set.mem_Ici.mpr (mul_nonneg hρ0 ha.le))
        (Set.mem_Ici.mpr (mul_nonneg hρT_Ioo.1.le ha.le)) (by linarith))
    rw [hρ_eq] at h16 h17
    have hchain := sicG2_add_sicG1 (h1 := hA) (h2 := hB) hPA.le hPB.le hN hNp
      (sub_nonneg.mpr hρT_Ioo.2.le)
    rw [sub_sub_cancel, ← swiptSimulSumRateBound_def, hSumEq] at hchain
    rcases eq_or_lt_of_le hr1 with rfl | hr1_pos
    · linarith [sicG2_pos (h2 := hB) hhA hPA hPB.le hN hNp (sub_pos.mpr hρT_Ioo.2)]
    · rcases eq_or_lt_of_le hr2 with rfl | hr2_pos
      · linarith [sicG1_pos hhB hPB hN hNp (sub_pos.mpr hρT_Ioo.2)]
      · linarith [(concaveCost_add_ge hβ hr1 hr2).2 hr1_pos hr2_pos]
  refine ⟨ρTilde, hρT_Ioo, R1Star, R2Star, hOptStar,
    subset_swiptSimulMaxDepartureRegion _ _ _ _ _ _ _ _
      ((mem_swiptSimulRegion_iff _ _ _ _ _ _ _ _ _).mpr ⟨ρTilde, hOptStar'.1⟩),
    fun p hp ↦ ?_⟩
  rw [sicTimeSharedRegion_def] at hp
  refine convexHull_sumRate_lt_of_forall (fun q hq ↦ ?_) hp
  rcases hq with hq | hq
  · exact hdirect_lt hh1 hh2 hP1 hP2 rfl hsumStar.symm q hq
  · rcases (mem_sicSwappedRegion_iff _ _ _ _ _ _ _ _ _).mp hq with ⟨ρ, hSwap⟩
    have hSumSwap : swiptSimulSumRateBound h2 h1 P2 P1 N Np ρTilde = R1Star + R2Star := by
      rw [swiptSimulSumRateBound_def, add_comm (h2 ^ 2 * P2) (h1 ^ 2 * P1),
        ← swiptSimulSumRateBound_def, hsumStar]
    linarith [hdirect_lt hh2 hh1 hP2 hP1 (swiptTotalPower_comm h1 h2 P1 P2 N) hSumSwap
      (q.2, q.1) ((mem_sicDirectRegion_iff _ _ _ _ _ _ _ _ _).mpr
        ⟨ρ, (isSicSwappedAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hSwap⟩)]

/-! ### Linear Decoding Cost: Exact Departure-Region Equality -/

/-- Exact additivity of `linearCost`: $\varphi(R_1) + \varphi(R_2) = \varphi(R_1 + R_2)$. -/
theorem linearCost_add (β R1 R2 : ℝ) :
    linearCost β R1 + linearCost β R2 = linearCost β (R1 + R2) := by
  rw [linearCost_def, linearCost_def, linearCost_def]; ring

/-- Under linear decoding cost $\varphi(R) = \beta (2 R)$, the time-shared SIC achievable region
and the simultaneous maximum departure region coincide exactly. -/
theorem sicTimeSharedRegion_eq_swiptSimulMaxDepartureRegion_linearCost {ψ : ℝ → ℝ}
    {β h1 h2 P1 P2 N Np : ℝ} (hβ : 0 < β) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) :
    sicTimeSharedRegion (linearCost β) ψ h1 h2 P1 P2 N Np =
      swiptSimulMaxDepartureRegion (linearCostInv β) ψ h1 h2 P1 P2 N Np := by
  refine Set.Subset.antisymm ?_ ?_
  · refine sicTimeSharedRegion_subset_swiptSimulMaxDepartureRegion_of_cost hP1 hP2 hN hNp
      fun ρ r1 r2 a _ _ _ _ h18 ↦ ?_
    rw [linearCost_add] at h18
    rw [← linearCostInv_linearCost (R := r1 + r2) hβ]
    exact (linearCostInv_strictMono hβ).monotone h18
  · refine swiptSimulMaxDepartureRegion_subset_sicTimeSharedRegion_of_cost hP1 hP2 hN hNp
      fun ρ r1 r2 _ _ _ _ hCost ↦ ?_
    rw [swiptSimulCostBound_def, swiptHarvestedPower_def] at hCost
    calc
      linearCost β r1 + linearCost β r2 = linearCost β (r1 + r2) := linearCost_add β r1 r2
      _ ≤ linearCost β (linearCostInv β (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N))) := by
        rw [linearCost_def, linearCost_def]; exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
      _ = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) := linearCost_linearCostInv hβ

/-! ### Constant Decoding Cost Thresholds and Non-Linear Rectifier Saturation -/

/-- Constant decoding-cost threshold comparison: two-user SIC doubles the constant cost to
$2 \varphi_0$ and becomes empty above $\psi(a) / 2$, whereas simultaneous two-user decoding (and
single-user SIC decoding) remain feasible up to $\varphi_0 < \psi(a)$, and both schemes become
empty above $\psi(a)$. -/
theorem constCost_threshold_comparison {ψ : ℝ → ℝ} {φ0 h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hψ_nn : 0 ≤ ψ 0)
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N))) :
    let a := swiptTotalPower h1 h2 P1 P2 N
    (∀ R1 R2 : ℝ, constCost φ0 R1 + constCost φ0 R2 = 2 * φ0) ∧
    (ψ a / 2 < φ0 →
      (∀ ρ R1 R2, ¬ IsSicAchievableAt (constCost φ0) ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        ¬ IsSicSwappedAchievableAt (constCost φ0) ψ h1 h2 P1 P2 N Np ρ R1 R2) ∧
      sicTimeSharedRegion (constCost φ0) ψ h1 h2 P1 P2 N Np = ∅) ∧
    (φ0 < ψ a →
      (∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ R1 > 0, ∃ R2 > 0,
        R1 ≤ swiptSimulRate1Bound h1 P1 N Np ρ ∧ R2 ≤ swiptSimulRate2Bound h2 P2 N Np ρ ∧
        R1 + R2 ≤ swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ ∧
        constCost φ0 (R1 + R2) ≤ ψ (ρ * a)) ∧
      (∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ R1 > 0,
        R1 ≤ sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∧ constCost φ0 R1 ≤ ψ (ρ * a))) ∧
    (ψ a < φ0 →
      (∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ R1 R2, ¬ (constCost φ0 (R1 + R2) ≤ ψ (ρ * a))) ∧
      (∀ ρ R1 R2, ¬ IsSicAchievableAt (constCost φ0) ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        ¬ IsSicSwappedAchievableAt (constCost φ0) ψ h1 h2 P1 P2 N Np ρ R1 R2) ∧
      sicTimeSharedRegion (constCost φ0) ψ h1 h2 P1 P2 N Np = ∅) := by
  intro a
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 hP2.le hN
  have hψ_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ (x * a) ≤ ψ a := fun x hx ↦
    hψ_mono ⟨mul_nonneg hx.1 ha.le, mul_le_of_le_one_left ha.le hx.2⟩ ⟨ha.le, le_rfl⟩
      (mul_le_of_le_one_left ha.le hx.2)
  have hψa_nn : 0 ≤ ψ a := hψ_nn.trans (hψ_mono ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha.le)
  have hsic_empty : ∀ {φ0' : ℝ}, ψ a / 2 < φ0' →
      (∀ ρ R1 R2, ¬ IsSicAchievableAt (constCost φ0') ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        ¬ IsSicSwappedAchievableAt (constCost φ0') ψ h1 h2 P1 P2 N Np ρ R1 R2) ∧
      sicTimeSharedRegion (constCost φ0') ψ h1 h2 P1 P2 N Np = ∅ := by
    intro φ0' hhalf
    have hno : ∀ ρ R1 R2, ¬ IsSicAchievableAt (constCost φ0') ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        ¬ IsSicSwappedAchievableAt (constCost φ0') ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
      intro ρ R1 R2; refine ⟨fun hAch ↦ ?_, fun hSwap ↦ ?_⟩
      · rcases (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
          ⟨hρ0, hρ1, _, _, _, _, h18⟩
        rw [constCost_def, constCost_def] at h18; linarith [hψ_le ρ ⟨hρ0, hρ1⟩]
      · rcases (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp
          ((isSicSwappedAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hSwap) with
          ⟨hρ0, hρ1, _, _, _, _, h18⟩
        rw [constCost_def, constCost_def, swiptTotalPower_comm h1 h2 P1 P2 N] at h18
        linarith [hψ_le ρ ⟨hρ0, hρ1⟩]
    refine ⟨hno, ?_⟩
    rw [sicTimeSharedRegion_def, show sicDirectRegion (constCost φ0') ψ h1 h2 P1 P2 N Np ∪
        sicSwappedRegion (constCost φ0') ψ h1 h2 P1 P2 N Np = ∅ from by
      ext ⟨r1, r2⟩
      simp only [Set.mem_union, mem_sicDirectRegion_iff, mem_sicSwappedRegion_iff,
        Set.mem_empty_iff_false, iff_false, not_or]
      exact ⟨fun ⟨ρ, h⟩ ↦ (hno ρ r1 r2).1 h, fun ⟨ρ, h⟩ ↦ (hno ρ r1 r2).2 h⟩, convexHull_empty]
  refine ⟨fun R1 R2 ↦ by rw [constCost_def, constCost_def]; ring, hsic_empty, fun hlt ↦ ?_,
    fun hfull ↦ ?_⟩
  · have cψ : ContinuousWithinAt (fun ρ : ℝ ↦ ψ (ρ * a) - φ0) (Set.Icc 0 1) 1 :=
      ((hψ_cont.comp (continuous_id.mul continuous_const).continuousOn
        (fun x hx ↦ Set.mem_Ici.mpr (mul_nonneg (Set.mem_Icc.mp hx).1 ha.le))).sub
        continuousOn_const) 1 ⟨zero_le_one, le_rfl⟩
    rcases exists_lt_Ioo_of_continuousWithinAt zero_lt_one le_rfl cψ (by rw [one_mul]; linarith)
      with ⟨ρ, hρ_mem, _, hdiff⟩
    have hφ_le : φ0 ≤ ψ (ρ * a) := by linarith
    have hB1 := swiptSimulRate1Bound_pos hh1 hP1 hN hNp hρ_mem.2
    have hB2 := swiptSimulRate2Bound_pos hh2 hP2 hN hNp hρ_mem.2
    have hSum : 0 < swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ := by
      rw [swiptSimulSumRateBound_def]; exact swiptIdRate_pos (by positivity) hN hNp hρ_mem.2
    let S := swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ / 2
    let R1 := min (swiptSimulRate1Bound h1 P1 N Np ρ / 2) S
    let R2 := min (swiptSimulRate2Bound h2 P2 N Np ρ / 2) S
    exact ⟨⟨ρ, hρ_mem, R1, lt_min (half_pos hB1) (half_pos hSum),
        R2, lt_min (half_pos hB2) (half_pos hSum), (min_le_left _ _).trans (half_le_self hB1.le),
        (min_le_left _ _).trans (half_le_self hB2.le),
        (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (add_halves _),
        by rwa [constCost_def]⟩,
      ⟨ρ, hρ_mem, _, sicG2_pos hh1 hP1 hP2.le hN hNp (sub_pos.mpr hρ_mem.2), le_rfl,
        by rwa [constCost_def]⟩⟩
  · exact ⟨fun ρ hρ _ _ hle ↦ by rw [constCost_def] at hle; linarith [hψ_le ρ hρ],
      hsic_empty (by linarith)⟩

/-- Non-linear rectifier saturation bounds under exponential decoding cost: simultaneous decoding
is strictly bounded by $\mathrm{macRate}(P_{\max}^{\mathrm{DC}} / \beta)$, SIC decoding is
strictly bounded by $2 \cdot \mathrm{macRate}(P_{\max}^{\mathrm{DC}} / (2 \beta))$, both bounds
strictly decrease in $\beta$ on $(0, \infty)$, and the SIC ceiling strictly exceeds the
simultaneous ceiling. -/
theorem swiptRectifierDC_sumRate_lt_saturation_bound
    {PmaxDC q1 q2 β h1 h2 P1 P2 N Np : ℝ} (hPmax : 0 < PmaxDC) (hq1 : 0 < q1) (hβ : 0 < β)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) :
    let ψ := swiptRectifierDC PmaxDC q1 q2
    (∀ ρ R1 R2, IsSwiptSimulAchievableAt (expCostInv β) ψ h1 h2 P1 P2 N Np ρ R1 R2 →
      R1 + R2 < macRate (PmaxDC / β)) ∧
    (∀ p ∈ swiptSimulMaxDepartureRegion (expCostInv β) ψ h1 h2 P1 P2 N Np,
      p.1 + p.2 < macRate (PmaxDC / β)) ∧
    (∀ ρ R1 R2, IsSicAchievableAt (expCost β) ψ h1 h2 P1 P2 N Np ρ R1 R2 →
      R1 + R2 < 2 * macRate (PmaxDC / (2 * β))) ∧
    (∀ ρ R1 R2, IsSicSwappedAchievableAt (expCost β) ψ h1 h2 P1 P2 N Np ρ R1 R2 →
      R1 + R2 < 2 * macRate (PmaxDC / (2 * β))) ∧
    (∀ p ∈ sicTimeSharedRegion (expCost β) ψ h1 h2 P1 P2 N Np,
      p.1 + p.2 < 2 * macRate (PmaxDC / (2 * β))) ∧
    StrictAntiOn (fun b ↦ macRate (PmaxDC / b)) (Set.Ioi 0) ∧
    StrictAntiOn (fun b ↦ 2 * macRate (PmaxDC / (2 * b))) (Set.Ioi 0) ∧
    macRate (PmaxDC / β) < 2 * macRate (PmaxDC / (2 * β)) := by
  intro ψ
  have hceil_eq : (2 : ℝ) ^ (2 * (2 * macRate (PmaxDC / (2 * β)))) =
      (1 + PmaxDC / (2 * β)) ^ 2 := by
    rw [show 2 * (2 * macRate (PmaxDC / (2 * β))) = (2 * macRate (PmaxDC / (2 * β))) * (2 : ℕ)
        by ring, Real.rpow_mul zero_le_two, Real.rpow_natCast,
      rpow_two_mul_macRate (by linarith [div_pos hPmax (by positivity : 0 < 2 * β)])]
  have hsim : ∀ ρ R1 R2, IsSwiptSimulAchievableAt (expCostInv β) ψ h1 h2 P1 P2 N Np ρ R1 R2 →
      R1 + R2 < macRate (PmaxDC / β) := by
    intro ρ R1 R2 hAch
    rcases (isSwiptSimulAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with
      ⟨hρ0, _, _, _, _, _, _, hCost⟩
    rw [swiptSimulCostBound_def, swiptHarvestedPower_def, expCostInv_def] at hCost
    have hψ_nn : 0 ≤ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) :=
      swiptRectifierDC_nonneg hPmax.le hq1.le (mul_nonneg hρ0 (swiptTotalPower_nonneg hP1 hP2 hN))
    exact hCost.trans_lt ((macRate_lt_macRate_iff (by linarith [div_nonneg hψ_nn hβ.le])
      (by linarith [div_pos hPmax hβ])).mpr (div_lt_div_of_pos_right
        (swiptRectifierDC_lt_PmaxDC (q1 := q1) (q2 := q2)
          (Pin := ρ * swiptTotalPower h1 h2 P1 P2 N) hPmax) hβ))
  have hsic : ∀ {hA hB PA PB ρ R1 R2 : ℝ},
      IsSicAchievableAt (expCost β) ψ hA hB PA PB N Np ρ R1 R2 →
      R1 + R2 < 2 * macRate (PmaxDC / (2 * β)) := by
    intro hA hB PA PB ρ R1 R2 hAch
    rcases (isSicAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp hAch with ⟨_, _, _, _, _, _, h18⟩
    let u : ℝ := (2 : ℝ) ^ (2 * R1); let v : ℝ := (2 : ℝ) ^ (2 * R2)
    have huv_lt : (u + v) / 2 < 1 + PmaxDC / (2 * β) := by
      have h18' := h18.trans_lt (swiptRectifierDC_lt_PmaxDC hPmax)
      rw [expCost_def, expCost_def] at h18'
      have hdiv : u + v - 2 < PmaxDC / β := (lt_div_iff₀ hβ).mpr (by dsimp [u, v]; linarith)
      linarith [show PmaxDC / β = 2 * (PmaxDC / (2 * β)) by ring]
    have hamgm : (2 : ℝ) ^ (2 * (R1 + R2)) ≤ ((u + v) / 2) ^ 2 := by
      rw [show (2 : ℝ) ^ (2 * (R1 + R2)) = u * v by
        dsimp [u, v]; rw [mul_add, Real.rpow_add zero_lt_two]]
      nlinarith [sq_nonneg (u - v)]
    have hrpow_lt : (2 : ℝ) ^ (2 * (R1 + R2)) <
        (2 : ℝ) ^ (2 * (2 * macRate (PmaxDC / (2 * β)))) :=
      (hamgm.trans_lt (pow_lt_pow_left₀ huv_lt (by positivity) two_ne_zero)).trans_eq
        hceil_eq.symm
    linarith [(Real.rpow_lt_rpow_left_iff one_lt_two).mp hrpow_lt]
  refine ⟨hsim, fun p hp ↦ ?_, fun ρ R1 R2 h ↦ hsic h, fun ρ R1 R2 h ↦ ?_, fun p hp ↦ ?_,
    fun b1 hb1 b2 hb2 hlt ↦ ?_, fun b1 hb1 b2 hb2 hlt ↦ ?_, ?_⟩
  · rw [swiptSimulMaxDepartureRegion_def] at hp
    refine convexHull_sumRate_lt_of_forall (fun q hq ↦ ?_) hp
    rcases (mem_swiptSimulRegion_iff _ _ _ _ _ _ _ _ _).mp hq with ⟨ρ, hqAch⟩
    exact hsim ρ q.1 q.2 hqAch
  · linarith [@hsic h2 h1 P2 P1 ρ R2 R1
      ((isSicSwappedAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp h)]
  · rw [sicTimeSharedRegion_def] at hp
    refine convexHull_sumRate_lt_of_forall (fun q hq ↦ ?_) hp
    rcases hq with hq | hq
    · rcases (mem_sicDirectRegion_iff _ _ _ _ _ _ _ _ _).mp hq with ⟨ρ, h⟩; exact hsic h
    · rcases (mem_sicSwappedRegion_iff _ _ _ _ _ _ _ _ _).mp hq with ⟨ρ, h⟩
      linarith [@hsic h2 h1 P2 P1 ρ q.2 q.1
        ((isSicSwappedAchievableAt_iff _ _ _ _ _ _ _ _ _ _ _).mp h)]
  · have hb1_pos : 0 < b1 := Set.mem_Ioi.mp hb1; have hb2_pos : 0 < b2 := Set.mem_Ioi.mp hb2
    exact (macRate_lt_macRate_iff (by linarith [div_pos hPmax hb2_pos])
      (by linarith [div_pos hPmax hb1_pos])).mpr (div_lt_div_of_pos_left hPmax hb1_pos hlt)
  · have hb1_pos : 0 < b1 := Set.mem_Ioi.mp hb1; have hb2_pos : 0 < b2 := Set.mem_Ioi.mp hb2
    have hdiv : PmaxDC / (2 * b2) < PmaxDC / (2 * b1) :=
      div_lt_div_of_pos_left hPmax (by positivity) (by linarith)
    linarith [(macRate_lt_macRate_iff (by linarith [div_pos hPmax (by positivity : 0 < 2 * b2)])
      (by linarith [div_pos hPmax (by positivity : 0 < 2 * b1)])).mpr hdiv]
  · have hL := rpow_two_mul_macRate (by linarith [div_pos hPmax hβ] : -1 < PmaxDC / β)
    have hpos : 0 < (PmaxDC / (2 * β)) ^ 2 := sq_pos_of_pos (div_pos hPmax (by positivity))
    have hdiff : (1 + PmaxDC / (2 * β)) ^ 2 - (1 + PmaxDC / β) = (PmaxDC / (2 * β)) ^ 2 := by
      ring
    have hrpow_lt : (2 : ℝ) ^ (2 * macRate (PmaxDC / β)) <
        (2 : ℝ) ^ (2 * (2 * macRate (PmaxDC / (2 * β)))) := by rw [hL, hceil_eq]; linarith
    linarith [(Real.rpow_lt_rpow_left_iff one_lt_two).mp hrpow_lt]

end Papers.arxiv_2111_06444

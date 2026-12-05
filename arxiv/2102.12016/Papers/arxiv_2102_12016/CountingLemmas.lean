module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ComplexityConstants
public import Papers.arxiv_2102_12016.IterationSets

/-!
# RSDFO Iteration-Counting Lemmas

Formalization of ``–`` (Section 2.3) of Cartis
and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization*
(`arXiv:2102.12016`).

## Main declarations

- `card_aligned_inter_largeDelta_inter_succ_le` (``)
- `aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_empty` (``)
  and `card_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero`
- `card_largeDelta_sdiff_succ_le` (``)
- `card_smallDelta_inter_verySucc_le` (``)
- `card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le`
  (``)

## Source correspondence

`dfbgn.tex` (``, Section 2.3, lines 499–613).

## Formalization Notes

None for these counting lemmas under the repaired Algorithm 1 predicate (`RSDFOAlgorithm`).
-/

open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section CountingLemmas
@[expose] public section

private lemma traj_init_x {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) : (traj 0).x = x₀ :=
  ((isRSDFOTrajectory_def P f x₀ traj).mp htraj).1

private lemma traj_init_delta {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) : (traj 0).Δ = P.Δ₀ :=
  ((isRSDFOTrajectory_def P f x₀ traj).mp htraj).2.1

private lemma traj_step {n p : ℕ} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (k : ℕ) : IsRSDFOStep P f (traj k) (traj (k + 1)) :=
  ((isRSDFOTrajectory_def P f x₀ traj).mp htraj).2.2.2 k

/-- **Successful step bound (``)**: if `ε ≤ ‖∇ f(x_k)‖` for all `k ≤ K`, then
the number of well-aligned successful iterations with `Δ_k ≥ Δ` is at most `φ(Δ, ε)`. -/
theorem card_aligned_inter_largeDelta_inter_succ_le {n p : ℕ} {P : RSDFOParams}
    (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ}
    (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad)
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) {K : ℕ}
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K).card : ℝ) ≤
      phiConst P (f x₀) flow Δ ε := by
  set I := alignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K
  have hepsG := epsG_pos hP hε
  have hmin_pos := lt_min (div_pos hepsG hP.κH_pos) hΔ
  set c := P.η₁ * P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ
  have hc_pos : 0 < c := mul_pos (mul_pos (mul_pos hP.η₁_pos hP.c₁_pos) hepsG) hmin_pos
  have hstep_dec : ∀ k ∈ I, c ≤ f (traj k).x - f (traj (k + 1)).x := by
    intro k hk
    simp only [I, Finset.mem_inter, mem_alignedSet_iff, mem_largeDeltaSet_iff,
      mem_succSet_iff] at hk
    rcases hk with ⟨⟨⟨hkK, halign⟩, ⟨_, hΔk⟩⟩, ⟨_, hnotCrit, hβs, hacc⟩⟩
    have hstep := traj_step htraj k
    have hΔk_pos := htraj.delta_pos hP k
    have hg_ge := norm_gradHat_ge_epsG hP hΔk_pos.le hnotCrit halign (hgrad k hkK)
    have hden_pos := htraj.eval_sub_eval_pos_of_not_crit hP hnotCrit
    have hρ : P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat :=
      hacc.elim (le_trans hP.η₁_le_η₂) And.left
    have hstep_unfold := (isRSDFOStep_def P f (traj k) (traj (k + 1))).mp hstep
    have hx_next := (hstep_unfold.2.2.2.2.2.2.2.2 hnotCrit hβs).1 hacc
    have hf_red : P.η₁ * ((traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat) ≤
        f (traj k).x - f (traj (k + 1)).x := by
      rw [hx_next]; exact mul_le_sub_of_le_rsdfoRatio hden_pos hρ
    have hM_le : max ‖(traj k).mHat.hessHat‖ 1 ≤ P.κH :=
      max_le hstep.norm_hessHat_le hP.one_le_κH
    have hM_pos : 0 < max ‖(traj k).mHat.hessHat‖ 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmin_le : min (epsG P ε / P.κH) Δ ≤
        min (traj k).Δ (‖(traj k).mHat.gradHat‖ / max ‖(traj k).mHat.hessHat‖ 1) :=
      le_min (le_trans (min_le_right _ _) hΔk) (le_trans (min_le_left _ _)
        ((div_le_div_of_nonneg_right hg_ge hP.κH_pos.le).trans
          (div_le_div_of_nonneg_left (le_trans hepsG.le hg_ge) hM_pos hM_le)))
    have hprod_le : P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ ≤
        (traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat := by
      calc P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ
          ≤ P.c₁ * ‖(traj k).mHat.gradHat‖ * min (epsG P ε / P.κH) Δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_ge hP.c₁_pos.le) hmin_pos.le
        _ ≤ P.c₁ * ‖(traj k).mHat.gradHat‖ *
              min (traj k).Δ (‖(traj k).mHat.gradHat‖ / max ‖(traj k).mHat.hessHat‖ 1) :=
            mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hP.c₁_pos.le (norm_nonneg _))
        _ ≤ (traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat :=
            hstep.isCauchyStep.reduction_ge
    calc c = P.η₁ * (P.c₁ * epsG P ε * min (epsG P ε / P.κH) Δ) := by ring
      _ ≤ P.η₁ * ((traj k).mHat.eval 0 - (traj k).mHat.eval (traj k).sHat) :=
          mul_le_mul_of_nonneg_left hprod_le hP.η₁_pos.le
      _ ≤ f (traj k).x - f (traj (k + 1)).x := hf_red
  have hI_sub : I ⊆ Finset.range (K + 1) :=
    Finset.Subset.trans Finset.inter_subset_right (succSet_subset_range P f traj K)
  have hsum_le : (I.card : ℝ) * c ≤ f x₀ - flow := by
    calc (I.card : ℝ) * c = ∑ _k ∈ I, c := by simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ I, (f (traj k).x - f (traj (k + 1)).x) := Finset.sum_le_sum hstep_dec
      _ ≤ ∑ k ∈ Finset.range (K + 1), (f (traj k).x - f (traj (k + 1)).x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_sub
            fun k _ _ ↦ sub_nonneg.mpr (htraj.f_succ_le hP k)
      _ = f (traj 0).x - f (traj (K + 1)).x :=
          Finset.sum_range_sub' (fun k ↦ f (traj k).x) (K + 1)
      _ ≤ f x₀ - flow := by
          rw [traj_init_x htraj]
          exact sub_le_sub_left (hf.flow_le (traj (K + 1)).x) (f x₀)
  rw [phiConst_def]
  exact (le_div_iff₀ hc_pos).mpr hsum_le

/-- **Small-radius linear steps (``)**: if `β_F ≤ c₂`, `Δ ≤ Δ*(ε)`,
and `ε ≤ ‖∇ f(x_k)‖` for all `k ≤ K`, then every well-aligned `Q_k`-fully linear iteration with
`Δ_k < Δ` is very successful. -/
theorem aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_empty {n p : ℕ}
    {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (hβ : P.βF ≤ c2Const P)
    {Δ ε : ℝ} (hΔ_le : Δ ≤ deltaStar P ε) {K : ℕ}
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ linearSet P f traj K) \
      verySuccSet P f traj K = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
    mem_linearSet_iff, mem_verySuccSet_iff] at hk
  rcases hk with ⟨⟨⟨⟨hkK, halign⟩, ⟨_, hΔk⟩⟩, ⟨_, hlin⟩⟩, hnotVS⟩
  have hΔk_pos := htraj.delta_pos hP k
  have hΔk_star : (traj k).Δ < deltaStar P ε := lt_of_lt_of_le hΔk hΔ_le
  by_cases hcrit : IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
  · have hμ : ‖(traj k).mHat.gradHat‖ < P.μ⁻¹ * (traj k).Δ := by
      rcases (isCriticalityCondition_iff P (traj k).mHat (traj k).Δ _).mp hcrit with ⟨_, h2⟩
      exact h2.resolve_right (not_not.mpr hlin)
    have hgrad_err := hlin.norm_transpose_grad_sub_gradHat_le hΔk_pos.le
    have htri := norm_le_norm_sub_add
      ((traj k).Q.transpose.toEuclideanLin (gradient f (traj k).x)) (traj k).mHat.gradHat
    have hlow : P.αQ * ε ≤ P.κeg * (traj k).Δ + ‖(traj k).mHat.gradHat‖ := by
      calc P.αQ * ε ≤ P.αQ * ‖gradient f (traj k).x‖ :=
            mul_le_mul_of_nonneg_left (hgrad k hkK) hP.αQ_pos.le
        _ ≤ ‖(traj k).Q.transpose.toEuclideanLin (gradient f (traj k).x)‖ := halign.le
        _ ≤ ‖(traj k).Q.transpose.toEuclideanLin (gradient f (traj k).x) -
              (traj k).mHat.gradHat‖ + ‖(traj k).mHat.gradHat‖ := htri
        _ ≤ P.κeg * (traj k).Δ + ‖(traj k).mHat.gradHat‖ := by gcongr
    have hden_pos : 0 < P.κeg + P.μ⁻¹ :=
      add_pos_of_nonneg_of_pos hP.κeg_nonneg (inv_pos.mpr hP.μ_pos)
    have hupper : (P.κeg + P.μ⁻¹) * (traj k).Δ < P.αQ * ε := by
      calc (P.κeg + P.μ⁻¹) * (traj k).Δ < (P.κeg + P.μ⁻¹) * deltaStar P ε :=
            mul_lt_mul_of_pos_left hΔk_star hden_pos
        _ ≤ (P.κeg + P.μ⁻¹) * (P.αQ * ε / (P.κeg + P.μ⁻¹)) :=
            mul_le_mul_of_nonneg_left (deltaStar_le_aligned P ε) hden_pos.le
        _ = P.αQ * ε := mul_div_cancel₀ _ hden_pos.ne'
    linarith
  · have hg_ge := norm_gradHat_ge_epsG hP hΔk_pos.le hcrit halign (hgrad k hkK)
    have hc0 : (traj k).Δ ≤ c0Const P * ‖(traj k).mHat.gradHat‖ :=
      hΔk_star.le.trans ((deltaStar_le_c0_mul_epsG P ε).trans
        (mul_le_mul_of_nonneg_left hg_ge (c0Const_pos hP).le))
    have hstep := traj_step htraj k
    have hres := eventually_successful hP hβ hstep.norm_hessHat_le hstep.isCauchyStep
      hΔk_pos hlin hc0
    exact hnotVS ⟨hkK, hres.1, hres.2.1, hres.2.2⟩

/-- Cardinality form of ``. -/
theorem card_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero {n p : ℕ}
    {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (hβ : P.βF ≤ c2Const P)
    {Δ ε : ℝ} (hΔ_le : Δ ≤ deltaStar P ε) {K : ℕ}
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ linearSet P f traj K) \
      verySuccSet P f traj K).card = 0 := by
  rw [aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_empty hP htraj hβ hΔ_le hgrad,
    Finset.card_empty]

private lemma succ_delta_le_γincBar_mul {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ}
    (hk : k ∈ succSet P f traj K) : (traj (k + 1)).Δ ≤ P.γincBar * (traj k).Δ := by
  rw [mem_succSet_iff] at hk
  rcases hk with ⟨_, hnotCrit, hβs, hacc⟩
  have hstep := traj_step htraj k
  have hr := ((isRSDFOStep_def P f (traj k) (traj (k + 1))).mp hstep).2.2.2.2.2.2.2.2 hnotCrit hβs
  have hΔ_pos := htraj.delta_pos hP k
  by_cases h2 : P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat
  · rw [hr.2.2.1 h2]
    exact (min_le_left _ _).trans (max_le
      (mul_le_mul_of_nonneg_right hP.γinc_le_γincBar hΔ_pos.le)
      (mul_le_mul_of_nonneg_left hstep.isCauchyStep.norm_le hP.γincBar_pos.le))
  · rcases hacc with h2' | ⟨h1, hlin⟩
    · exact absurd h2' h2
    · rw [hr.2.2.2.1 h1 (lt_of_not_ge h2) hlin]
      exact (max_le (mul_le_of_le_one_left hΔ_pos.le hP.γdec_lt_one.le)
        hstep.isCauchyStep.norm_le).trans (le_mul_of_one_le_left hΔ_pos.le hP.one_lt_γincBar.le)

private lemma not_succ_delta_le_γmax_mul {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ}
    (hk : k ≤ K) (hnotS : k ∉ succSet P f traj K) :
    (traj (k + 1)).Δ ≤ P.γmax * (traj k).Δ := by
  classical
  have hstep_unfold := (isRSDFOStep_def P f (traj k) (traj (k + 1))).mp (traj_step htraj k)
  have hΔ_pos := htraj.delta_pos hP k
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
  · rw [(hstep_unfold.2.2.2.2.2.2.1 hC).2.1]
    exact mul_le_mul_of_nonneg_right P.γC_le_γmax hΔ_pos.le
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · rw [(hstep_unfold.2.2.2.2.2.2.2.1 hC hF).2.1]
      exact mul_le_mul_of_nonneg_right P.γF_le_γmax hΔ_pos.le
    · have hβs := not_lt.mp hF
      have hnotAcc : ¬ (P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
          (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
            IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)) :=
        fun ha ↦ hnotS ((mem_succSet_iff P f traj K k).mpr ⟨hk, hC, hβs, ha⟩)
      rw [(hstep_unfold.2.2.2.2.2.2.2.2 hC hβs).2.2.2.2.1 hnotAcc]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right P.γdec_le_γmax hΔ_pos.le)

/-- **Large-radius unsuccessful bound (``)**: for `0 < Δ ≤ Δ₀`,
the number of non-successful iterations with `Δ_k ≥ γ_max⁻¹ Δ` is bounded by `C₁` times the number
of successful iterations with `Δ_k ≥ γ̄_inc⁻¹ Δ` plus `C₂(Δ)`. -/
theorem card_largeDelta_sdiff_succ_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ P.Δ₀) (K : ℕ) :
    ((largeDeltaSet traj (P.γmax⁻¹ * Δ) K \ succSet P f traj K).card : ℝ) ≤
      C1Const P * ((largeDeltaSet traj (P.γincBar⁻¹ * Δ) K ∩ succSet P f traj K).card : ℝ) +
        C2Const P Δ := by
  classical
  let A₁ := largeDeltaSet traj (P.γincBar⁻¹ * Δ) K ∩ succSet P f traj K
  let A₂ := largeDeltaSet traj (P.γmax⁻¹ * Δ) K \ succSet P f traj K
  let Φ : ℕ → ℝ := fun k ↦ max (Real.log (traj k).Δ) (Real.log Δ)
  have hlog_γmax : -Real.log (1 / P.γmax) = Real.log P.γmax := by
    rw [one_div, Real.log_inv, neg_neg]
  have hstep_bound : ∀ k ∈ Finset.range (K + 1), Φ (k + 1) - Φ k ≤
      (if k ∈ A₁ then Real.log P.γincBar else 0) -
        (if k ∈ A₂ then Real.log (1 / P.γmax) else 0) := by
    intro k hk_range
    have hkK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hΔk_pos := htraj.delta_pos hP k
    have hΔk1_pos := htraj.delta_pos hP (k + 1)
    by_cases hkS : k ∈ succSet P f traj K
    · have hkA₂ : k ∉ A₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 hkS
      have hδ := succ_delta_le_γincBar_mul hP htraj hkS
      have hlogδ : Real.log (traj (k + 1)).Δ ≤ Real.log P.γincBar + Real.log (traj k).Δ := by
        rw [← Real.log_mul hP.γincBar_pos.ne' hΔk_pos.ne']
        exact Real.log_le_log hΔk1_pos hδ
      by_cases hkA₁ : k ∈ A₁
      · simp only [hkA₁, hkA₂, ↓reduceIte, sub_zero]
        have h1 : Real.log P.γincBar + Real.log (traj k).Δ ≤ Φ k + Real.log P.γincBar := by
          linarith [le_max_left (Real.log (traj k).Δ) (Real.log Δ)]
        have h2 : Real.log Δ ≤ Φ k + Real.log P.γincBar := by
          linarith [le_max_right (Real.log (traj k).Δ) (Real.log Δ),
            Real.log_pos hP.one_lt_γincBar]
        linarith [max_le (hlogδ.trans h1) h2]
      · simp only [hkA₁, hkA₂, ↓reduceIte, sub_zero]
        have hlt : (traj k).Δ < P.γincBar⁻¹ * Δ := by
          by_contra hge
          exact hkA₁ (Finset.mem_inter.mpr ⟨(mem_largeDeltaSet_iff traj _ K k).mpr
            ⟨hkK, not_lt.mp hge⟩, hkS⟩)
        have hδlt : (traj (k + 1)).Δ < Δ := by
          calc (traj (k + 1)).Δ ≤ P.γincBar * (traj k).Δ := hδ
            _ < P.γincBar * (P.γincBar⁻¹ * Δ) := mul_lt_mul_of_pos_left hlt hP.γincBar_pos
            _ = Δ := by field_simp [hP.γincBar_pos.ne']
        have hΦ1 : Φ (k + 1) = Real.log Δ :=
          max_eq_right (Real.log_lt_log hΔk1_pos hδlt).le
        linarith [le_max_right (Real.log (traj k).Δ) (Real.log Δ)]
    · have hkA₁ : k ∉ A₁ := fun h ↦ hkS (Finset.mem_inter.mp h).2
      have hδ := not_succ_delta_le_γmax_mul hP htraj hkK hkS
      have hlogδ : Real.log (traj (k + 1)).Δ ≤ Real.log (traj k).Δ - Real.log (1 / P.γmax) := by
        rw [sub_eq_add_neg, hlog_γmax, add_comm (Real.log (traj k).Δ),
          ← Real.log_mul hP.γmax_pos.ne' hΔk_pos.ne']
        exact Real.log_le_log hΔk1_pos hδ
      by_cases hkA₂ : k ∈ A₂
      · simp only [hkA₁, hkA₂, ↓reduceIte, zero_sub]
        have hge : P.γmax⁻¹ * Δ ≤ (traj k).Δ :=
          ((mem_largeDeltaSet_iff traj _ K k).mp (Finset.mem_sdiff.mp hkA₂).1).2
        have hΔle : Δ ≤ P.γmax * (traj k).Δ := by
          calc Δ = P.γmax * (P.γmax⁻¹ * Δ) := by field_simp [hP.γmax_pos.ne']
            _ ≤ P.γmax * (traj k).Δ := mul_le_mul_of_nonneg_left hge hP.γmax_pos.le
        have hlogΔ : Real.log Δ ≤ Real.log (traj k).Δ - Real.log (1 / P.γmax) := by
          rw [sub_eq_add_neg, hlog_γmax, add_comm (Real.log (traj k).Δ),
            ← Real.log_mul hP.γmax_pos.ne' hΔk_pos.ne']
          exact Real.log_le_log hΔ_pos hΔle
        linarith [max_le hlogδ hlogΔ, le_max_left (Real.log (traj k).Δ) (Real.log Δ)]
      · simp only [hkA₁, hkA₂, ↓reduceIte, sub_zero]
        have hlt : (traj k).Δ < P.γmax⁻¹ * Δ := by
          by_contra hge
          exact hkA₂ (Finset.mem_sdiff.mpr ⟨(mem_largeDeltaSet_iff traj _ K k).mpr
            ⟨hkK, not_lt.mp hge⟩, hkS⟩)
        have hδlt : (traj (k + 1)).Δ < Δ := by
          calc (traj (k + 1)).Δ ≤ P.γmax * (traj k).Δ := hδ
            _ < P.γmax * (P.γmax⁻¹ * Δ) := mul_lt_mul_of_pos_left hlt hP.γmax_pos
            _ = Δ := by field_simp [hP.γmax_pos.ne']
        have hΦ1 : Φ (k + 1) = Real.log Δ :=
          max_eq_right (Real.log_lt_log hΔk1_pos hδlt).le
        linarith [le_max_right (Real.log (traj k).Δ) (Real.log Δ)]
  have hA₁_sub : A₁ ⊆ Finset.range (K + 1) :=
    Finset.Subset.trans Finset.inter_subset_right (succSet_subset_range P f traj K)
  have hA₂_sub : A₂ ⊆ Finset.range (K + 1) :=
    Finset.Subset.trans Finset.sdiff_subset (largeDeltaSet_subset_range traj _ K)
  have hsum : Φ (K + 1) - Φ 0 ≤
      (A₁.card : ℝ) * Real.log P.γincBar - (A₂.card : ℝ) * Real.log (1 / P.γmax) := by
    calc Φ (K + 1) - Φ 0 = ∑ k ∈ Finset.range (K + 1), (Φ (k + 1) - Φ k) :=
          (Finset.sum_range_sub Φ (K + 1)).symm
      _ ≤ ∑ k ∈ Finset.range (K + 1), ((if k ∈ A₁ then Real.log P.γincBar else 0) -
            (if k ∈ A₂ then Real.log (1 / P.γmax) else 0)) := Finset.sum_le_sum hstep_bound
      _ = (A₁.card : ℝ) * Real.log P.γincBar - (A₂.card : ℝ) * Real.log (1 / P.γmax) := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr hA₁_sub, Finset.inter_eq_right.mpr hA₂_sub]
          simp [nsmul_eq_mul]
  have hΦ0 : Φ 0 = Real.log P.Δ₀ := by
    dsimp [Φ]; rw [traj_init_delta htraj]; exact max_eq_left (Real.log_le_log hΔ_pos hΔ_le)
  have hgap : Φ 0 - Φ (K + 1) ≤ Real.log (P.Δ₀ / Δ) := by
    rw [hΦ0, Real.log_div hP.Δ₀_pos.ne' hΔ_pos.ne']
    linarith [le_max_right (Real.log (traj (K + 1)).Δ) (Real.log Δ)]
  have hmul : (A₂.card : ℝ) * Real.log (1 / P.γmax) ≤
      (A₁.card : ℝ) * Real.log P.γincBar + Real.log (P.Δ₀ / Δ) := by linarith
  rw [C1Const_def, C2Const_def]
  calc (A₂.card : ℝ) ≤ ((A₁.card : ℝ) * Real.log P.γincBar + Real.log (P.Δ₀ / Δ)) /
        Real.log (1 / P.γmax) :=
      (le_div_iff₀ (Real.log_pos ((one_lt_div hP.γmax_pos).mpr hP.γmax_lt_one))).mpr hmul
    _ = (Real.log P.γincBar / Real.log (1 / P.γmax)) * (A₁.card : ℝ) +
          Real.log (P.Δ₀ / Δ) / Real.log (1 / P.γmax) := by ring

private lemma verySucc_min_le_delta {n p : ℕ} {P : RSDFOParams}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ}
    (hk : k ∈ verySuccSet P f traj K) :
    min (P.γinc * (traj k).Δ) P.Δmax ≤ (traj (k + 1)).Δ := by
  rw [mem_verySuccSet_iff] at hk
  rcases hk with ⟨_, hnotCrit, hβs, hρ₂⟩
  have hstep_unfold := (isRSDFOStep_def P f (traj k) (traj (k + 1))).mp (traj_step htraj k)
  rw [(hstep_unfold.2.2.2.2.2.2.2.2 hnotCrit hβs).2.2.1 hρ₂]
  exact min_le_min (le_max_left _ _) le_rfl

private lemma not_verySucc_γmin_mul_le_delta {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj) {K k : ℕ}
    (hk : k ≤ K) (hnotVS : k ∉ verySuccSet P f traj K) :
    P.γmin * (traj k).Δ ≤ (traj (k + 1)).Δ := by
  classical
  have hstep_unfold := (isRSDFOStep_def P f (traj k) (traj (k + 1))).mp (traj_step htraj k)
  have hΔ_pos := htraj.delta_pos hP k
  by_cases hC : IsCriticalityCondition P (traj k).mHat (traj k).Δ
      (IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
  · rw [(hstep_unfold.2.2.2.2.2.2.1 hC).2.1]
    exact mul_le_mul_of_nonneg_right P.γmin_le_γC hΔ_pos.le
  · by_cases hF : ‖(traj k).sHat‖ < P.βF * (traj k).Δ
    · rw [(hstep_unfold.2.2.2.2.2.2.2.1 hC hF).2.1]
      exact mul_le_mul_of_nonneg_right P.γmin_le_γF hΔ_pos.le
    · have hβs := not_lt.mp hF
      have hr := hstep_unfold.2.2.2.2.2.2.2.2 hC hβs
      have hlt₂ : rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat < P.η₂ := by
        by_contra hge
        exact hnotVS ((mem_verySuccSet_iff P f traj K k).mpr ⟨hk, hC, hβs, not_lt.mp hge⟩)
      by_cases hacc : P.η₂ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∨
          (P.η₁ ≤ rsdfoRatio f (traj k).Q (traj k).x (traj k).mHat (traj k).sHat ∧
            IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat)
      · rcases hacc with h2 | ⟨h1, hlin⟩
        · exact absurd h2 (not_le_of_gt hlt₂)
        · rw [hr.2.2.2.1 h1 hlt₂ hlin]
          exact le_trans (mul_le_mul_of_nonneg_right P.γmin_le_γdec hΔ_pos.le) (le_max_left _ _)
      · rw [hr.2.2.2.2.1 hacc]
        exact le_min (mul_le_mul_of_nonneg_right P.γmin_le_γdec hΔ_pos.le)
          (le_trans (mul_le_mul_of_nonneg_right P.γmin_le_βF hΔ_pos.le) hβs)

/-- **Small-radius very-successful step bound (``)**: for
`0 < Δ ≤ min Δ₀ (γ_inc⁻¹ Δ_max)`, the number of very successful iterations with `Δ_k < γ_inc⁻¹ Δ`
is at most `C₃` times the number of non-very-successful iterations with `Δ_k < γ_min⁻¹ Δ`. -/
theorem card_smallDelta_inter_verySucc_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : ℕ → RSDFOState n p} (htraj : IsRSDFOTrajectory P f x₀ traj)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ min P.Δ₀ (P.γinc⁻¹ * P.Δmax)) (K : ℕ) :
    ((smallDeltaSet traj (P.γinc⁻¹ * Δ) K ∩ verySuccSet P f traj K).card : ℝ) ≤
      C3Const P * ((smallDeltaSet traj (P.γmin⁻¹ * Δ) K \ verySuccSet P f traj K).card : ℝ) := by
  classical
  let B₁ := smallDeltaSet traj (P.γinc⁻¹ * Δ) K ∩ verySuccSet P f traj K
  let B₂ := smallDeltaSet traj (P.γmin⁻¹ * Δ) K \ verySuccSet P f traj K
  let Ψ : ℕ → ℝ := fun k ↦ min (Real.log (traj k).Δ) (Real.log Δ)
  have hΔ_le_Δ₀ : Δ ≤ P.Δ₀ := le_trans hΔ_le (min_le_left _ _)
  have hΔ_le_Δmax : Δ ≤ P.Δmax := by
    have hinv : P.γinc⁻¹ ≤ 1 := (inv_le_one₀ hP.γinc_pos).mpr hP.one_lt_γinc.le
    calc Δ ≤ P.γinc⁻¹ * P.Δmax := le_trans hΔ_le (min_le_right _ _)
      _ ≤ 1 * P.Δmax := mul_le_mul_of_nonneg_right hinv hP.Δmax_pos.le
      _ = P.Δmax := one_mul _
  have hlog_γinc_pos := Real.log_pos hP.one_lt_γinc
  have hlog_γmin : -Real.log (1 / P.γmin) = Real.log P.γmin := by
    rw [one_div, Real.log_inv, neg_neg]
  have hstep_bound : ∀ k ∈ Finset.range (K + 1),
      (if k ∈ B₁ then Real.log P.γinc else 0) -
        (if k ∈ B₂ then Real.log (1 / P.γmin) else 0) ≤ Ψ (k + 1) - Ψ k := by
    intro k hk_range
    have hkK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    have hΔk_pos := htraj.delta_pos hP k
    by_cases hkVS : k ∈ verySuccSet P f traj K
    · have hkB₂ : k ∉ B₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 hkVS
      have hδ := verySucc_min_le_delta htraj hkVS
      by_cases hkB₁ : k ∈ B₁
      · simp only [hkB₁, hkB₂, ↓reduceIte, sub_zero]
        have hlt : (traj k).Δ < P.γinc⁻¹ * Δ :=
          ((mem_smallDeltaSet_iff traj _ K k).mp (Finset.mem_inter.mp hkB₁).1).2
        have hinc_lt : P.γinc * (traj k).Δ < Δ := by
          calc P.γinc * (traj k).Δ < P.γinc * (P.γinc⁻¹ * Δ) :=
                mul_lt_mul_of_pos_left hlt hP.γinc_pos
            _ = Δ := by field_simp [hP.γinc_pos.ne']
        have hinc_le_δ : P.γinc * (traj k).Δ ≤ (traj (k + 1)).Δ := by
          rw [← min_eq_left (le_trans hinc_lt.le hΔ_le_Δmax)]; exact hδ
        have hlog1 : Real.log (traj k).Δ + Real.log P.γinc ≤ Real.log (traj (k + 1)).Δ := by
          rw [add_comm, ← Real.log_mul hP.γinc_pos.ne' hΔk_pos.ne']
          exact Real.log_le_log (mul_pos hP.γinc_pos hΔk_pos) hinc_le_δ
        have hlog2 : Real.log (traj k).Δ + Real.log P.γinc ≤ Real.log Δ := by
          rw [add_comm, ← Real.log_mul hP.γinc_pos.ne' hΔk_pos.ne']
          exact Real.log_le_log (mul_pos hP.γinc_pos hΔk_pos) hinc_lt.le
        linarith [le_min hlog1 hlog2, min_le_left (Real.log (traj k).Δ) (Real.log Δ)]
      · simp only [hkB₁, hkB₂, ↓reduceIte, sub_zero]
        have hge : P.γinc⁻¹ * Δ ≤ (traj k).Δ := by
          by_contra hlt
          exact hkB₁ (Finset.mem_inter.mpr ⟨(mem_smallDeltaSet_iff traj _ K k).mpr
            ⟨hkK, not_le.mp hlt⟩, hkVS⟩)
        have hΔle : Δ ≤ (traj (k + 1)).Δ := by
          refine le_trans (le_min ?_ hΔ_le_Δmax) hδ
          calc Δ = P.γinc * (P.γinc⁻¹ * Δ) := by field_simp [hP.γinc_pos.ne']
            _ ≤ P.γinc * (traj k).Δ := mul_le_mul_of_nonneg_left hge hP.γinc_pos.le
        have hΨ1 : Ψ (k + 1) = Real.log Δ := min_eq_right (Real.log_le_log hΔ_pos hΔle)
        linarith [min_le_right (Real.log (traj k).Δ) (Real.log Δ)]
    · have hkB₁ : k ∉ B₁ := fun h ↦ hkVS (Finset.mem_inter.mp h).2
      have hδ := not_verySucc_γmin_mul_le_delta hP htraj hkK hkVS
      have hlogδ : Real.log (traj k).Δ - Real.log (1 / P.γmin) ≤ Real.log (traj (k + 1)).Δ := by
        rw [sub_eq_add_neg, hlog_γmin, add_comm (Real.log (traj k).Δ),
          ← Real.log_mul hP.γmin_pos.ne' hΔk_pos.ne']
        exact Real.log_le_log (mul_pos hP.γmin_pos hΔk_pos) hδ
      by_cases hkB₂ : k ∈ B₂
      · simp only [hkB₁, hkB₂, ↓reduceIte, zero_sub]
        have hlt : (traj k).Δ < P.γmin⁻¹ * Δ :=
          ((mem_smallDeltaSet_iff traj _ K k).mp (Finset.mem_sdiff.mp hkB₂).1).2
        have hmin_lt : P.γmin * (traj k).Δ < Δ := by
          calc P.γmin * (traj k).Δ < P.γmin * (P.γmin⁻¹ * Δ) :=
                mul_lt_mul_of_pos_left hlt hP.γmin_pos
            _ = Δ := by field_simp [hP.γmin_pos.ne']
        have hlogΔ : Real.log (traj k).Δ - Real.log (1 / P.γmin) ≤ Real.log Δ := by
          rw [sub_eq_add_neg, hlog_γmin, add_comm (Real.log (traj k).Δ),
            ← Real.log_mul hP.γmin_pos.ne' hΔk_pos.ne']
          exact Real.log_le_log (mul_pos hP.γmin_pos hΔk_pos) hmin_lt.le
        linarith [le_min hlogδ hlogΔ, min_le_left (Real.log (traj k).Δ) (Real.log Δ)]
      · simp only [hkB₁, hkB₂, ↓reduceIte, sub_zero]
        have hge : P.γmin⁻¹ * Δ ≤ (traj k).Δ := by
          by_contra hlt
          exact hkB₂ (Finset.mem_sdiff.mpr ⟨(mem_smallDeltaSet_iff traj _ K k).mpr
            ⟨hkK, not_le.mp hlt⟩, hkVS⟩)
        have hΔle : Δ ≤ (traj (k + 1)).Δ := by
          calc Δ = P.γmin * (P.γmin⁻¹ * Δ) := by field_simp [hP.γmin_pos.ne']
            _ ≤ P.γmin * (traj k).Δ := mul_le_mul_of_nonneg_left hge hP.γmin_pos.le
            _ ≤ (traj (k + 1)).Δ := hδ
        have hΨ1 : Ψ (k + 1) = Real.log Δ := min_eq_right (Real.log_le_log hΔ_pos hΔle)
        linarith [min_le_right (Real.log (traj k).Δ) (Real.log Δ)]
  have hB₁_sub : B₁ ⊆ Finset.range (K + 1) :=
    Finset.Subset.trans Finset.inter_subset_right (verySuccSet_subset_range P f traj K)
  have hB₂_sub : B₂ ⊆ Finset.range (K + 1) :=
    Finset.Subset.trans Finset.sdiff_subset (smallDeltaSet_subset_range traj _ K)
  have hsum : (B₁.card : ℝ) * Real.log P.γinc - (B₂.card : ℝ) * Real.log (1 / P.γmin) ≤
      Ψ (K + 1) - Ψ 0 := by
    calc (B₁.card : ℝ) * Real.log P.γinc - (B₂.card : ℝ) * Real.log (1 / P.γmin)
        = ∑ k ∈ Finset.range (K + 1), ((if k ∈ B₁ then Real.log P.γinc else 0) -
            (if k ∈ B₂ then Real.log (1 / P.γmin) else 0)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr hB₁_sub, Finset.inter_eq_right.mpr hB₂_sub]
          simp [nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (K + 1), (Ψ (k + 1) - Ψ k) := Finset.sum_le_sum hstep_bound
      _ = Ψ (K + 1) - Ψ 0 := Finset.sum_range_sub Ψ (K + 1)
  have hΨ0 : Ψ 0 = Real.log Δ := by
    dsimp [Ψ]; rw [traj_init_delta htraj]; exact min_eq_right (Real.log_le_log hΔ_pos hΔ_le_Δ₀)
  have hmul : (B₁.card : ℝ) * Real.log P.γinc ≤ Real.log (1 / P.γmin) * (B₂.card : ℝ) := by
    linarith [min_le_right (Real.log (traj (K + 1)).Δ) (Real.log Δ)]
  rw [C3Const_def]
  calc (B₁.card : ℝ) ≤ (Real.log (1 / P.γmin) * (B₂.card : ℝ)) / Real.log P.γinc :=
        (le_div_iff₀ hlog_γinc_pos).mpr hmul
    _ = (Real.log (1 / P.γmin) / Real.log P.γinc) * (B₂.card : ℝ) := by ring

/-- **Model-check bound (``)**: every non-fully-linear,
non-very-successful well-aligned iteration `k < K` with `Δ_k < Δ` triggers `CHECK_MODEL = TRUE`
at `k + 1`, preserving alignment and `Δ_{k+1} ≤ Δ_k`, so `k + 1` is well-aligned and linear. -/
theorem card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le {n p : ℕ}
    {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (Δ : ℝ) (K : ℕ) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ nonLinearSet P f traj K) \
        verySuccSet P f traj K).card ≤
      (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ linearSet P f traj K).card + 1 := by
  classical
  set S := (alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ nonLinearSet P f traj K) \
    verySuccSet P f traj K
  set T := alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ linearSet P f traj K
  have hinj : (S.erase K).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun k ↦ k + 1) ?_ fun _ _ _ _ h ↦ Nat.succ.inj h
    intro k hk
    rw [Finset.mem_coe, Finset.mem_erase] at hk
    rcases hk with ⟨hk_ne, hkS⟩
    have hnotVS : k ∉ verySuccSet P f traj K := (Finset.mem_sdiff.mp hkS).2
    have hkL := (Finset.mem_sdiff.mp hkS).1
    simp only [Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
      mem_nonLinearSet_iff] at hkL
    rcases hkL with ⟨⟨⟨hkK, halign⟩, ⟨_, hΔk⟩⟩, ⟨_, hnlin⟩⟩
    have hk1 : k + 1 ≤ K := Nat.succ_le_of_lt (lt_of_le_of_ne hkK hk_ne)
    have hreuse : k + 1 ∈ reuseSet traj K := by
      refine htraj.mem_nonLinearSet_sdiff_verySuccSet_succ_mem_reuseSet ?_ hk1
      rw [Finset.mem_sdiff, mem_nonLinearSet_iff]
      exact ⟨⟨hkK, hnlin⟩, hnotVS⟩
    have hc := ((mem_reuseSet_iff traj K (k + 1)).mp hreuse).2
    have hlin1 := (mem_linearSet_iff P f traj K (k + 1)).mp
      (htraj.mem_reuseSet_imp_mem_linearSet hreuse)
    have halign1 := (htraj.isWellAligned_succ_iff_of_checkModel_succ hc).mpr halign
    have hΔ1 := lt_of_le_of_lt (htraj.x_eq_Q_eq_delta_le_of_checkModel_succ hP hc).2.2 hΔk
    simp only [T, Finset.mem_coe, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
      mem_linearSet_iff]
    exact ⟨⟨⟨hk1, halign1⟩, ⟨hk1, hΔ1⟩⟩, hlin1⟩
  by_cases hK : K ∈ S
  · rw [← Finset.card_erase_add_one hK]; exact Nat.add_le_add_right hinj 1
  · rw [Finset.erase_eq_of_notMem hK] at hinj; exact hinj.trans (Nat.le_succ _)

end
end CountingLemmas

end Papers.arxiv_2102_12016

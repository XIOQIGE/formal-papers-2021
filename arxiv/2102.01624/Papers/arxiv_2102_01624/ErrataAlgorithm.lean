module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01624.PerfectCSIT

/-!
# Algorithm 1 and Theorem 1 Discrepancy Counterexamples (`arXiv:2102.01624v1`)

Genuine-carrier formal counterexamples documenting the three discrepancies in Section 3.2 of
`arXiv:2102.01624v1` (`main.tex`, lines 354–398), formalized under
standard Lean axioms:

1. `Papers.«arxiv-2102.01624».exists_counterexample_alg1_step2_equality_empty`: the exact
   equality constraint set `{r ≥ 0 | P_A(r, Γ) = 1 - ε}` in Algorithm 1 step `(S.2)` can be
   empty even when `0 < ξ₀`, `IsTransmitCov Γ`, and `(1 - ε) K ∈ ℤ`, whereas `perfMaxRate` with
   the inequality constraint `1 - ε ≤ P_A(r, Γ)` attains the unique optimal multicast rate.
2. `Papers.«arxiv-2102.01624».exists_counterexample_alg1_nonmonotone_nonconvergent`: under
   coherent Phase-2 combining `phaseTwoRate` (`\eqref{eq:Zk2}`), destructive D2D interference
   causes `d2dMamRate` to violate monotonicity at step `2` and enter an infinite 2-cycle
   `(1, 0, 1, 0, ...)`, so the stopping criterion `r^{(n+1)} = r^{(n)}` never triggers.
3. `Papers.«arxiv-2102.01624».exists_counterexample_alg1_fixed_point_not_local_max`: without
   strict Phase-1 threshold separation (`∀ k, phaseOneRate ξ₀ (h k) Γ* ≠ r*`), even with
   strictly positive `ξ`, nonzero channels `h, hd2d`, and `MonotonePhaseTwo`, a fixed point
   `(r*, Γ*)` where Algorithm 1 terminates at step `n = 1` fails to be a Euclidean/Frobenius
   local maximum of Problem `\eqref{eq:Problem}`.
-/

public section

open Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
  Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2102_01624

private lemma quadForm_coord0_ea {Γ : Matrix.HermFrobenius (Fin 2)} (c : ℝ) :
    quadForm Γ (WithLp.toLp 2 ![(c : ℂ), 0]) = c ^ 2 * (Γ.toMatrix 0 0).re := by
  rw [quadForm_eq_re_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, map_zero, mul_zero, zero_mul, add_zero]
  have hmul : (c : ℂ) * ((Γ.toMatrix 0 0) * (c : ℂ)) = ((c ^ 2 : ℝ) : ℂ) * Γ.toMatrix 0 0 := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

private lemma quadForm_coord1_ea {Γ : Matrix.HermFrobenius (Fin 2)} (c : ℝ) :
    quadForm Γ (WithLp.toLp 2 ![0, (c : ℂ)]) = c ^ 2 * (Γ.toMatrix 1 1).re := by
  rw [quadForm_eq_re_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, map_zero, mul_zero, zero_mul, zero_add]
  have hmul : (c : ℂ) * ((Γ.toMatrix 1 1) * (c : ℂ)) = ((c ^ 2 : ℝ) : ℂ) * Γ.toMatrix 1 1 := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

private lemma diag_nonneg_and_sum_le_one_ea {Γ : Matrix.HermFrobenius (Fin 2)}
    (hΓ : IsTransmitCov Γ) :
    0 ≤ (Γ.toMatrix 0 0).re ∧ 0 ≤ (Γ.toMatrix 1 1).re ∧
      (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re ≤ 1 := by
  rcases (isTransmitCov_iff Γ).mp hΓ with ⟨hpsd, htr⟩
  have hsum : (Γ.toMatrix 0 0).re + (Γ.toMatrix 1 1).re = hermTrace Γ := by
    rw [hermTrace_def, Matrix.trace, Fin.sum_univ_two]; simp
  exact ⟨(RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1,
    (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 1))).1, hsum ▸ htr⟩

/-! ### 3. Algorithm 1 `(S.2)` and Theorem 1 Discrepancies -/

section Erratum3

/-- Counterexample showing that the equality reliability set in Algorithm 1 step `(S.2)` can be
empty even when `0 < ξ₀`, `IsTransmitCov Γ`, and `(1 - ε) * K` is an integer, whereas
`perfMaxRate` with the inequality constraint `1 - ε ≤ perfAvgSuccessProb` attains the unique
optimal positive multicast rate. -/
theorem exists_counterexample_alg1_step2_equality_empty :
    ∃ (ξ₀ ε : ℝ) (h : Fin 3 → EuclideanSpace ℂ (Fin 2)) (ξ : Fin 3 → ℝ)
      (hd2d : Fin 3 → Fin 3 → ℂ) (Γ : Matrix.HermFrobenius (Fin 2)),
      0 < ξ₀ ∧ 0 < ε ∧ ε < 1 ∧ (1 - ε) * 3 = 2 ∧ (∀ j, 0 < ξ j) ∧ IsTransmitCov Γ ∧
      {r : ℝ | 0 ≤ r ∧ perfAvgSuccessProb ξ₀ h ξ hd2d r Γ = 1 - ε} = ∅ ∧
      0 < perfMaxRate ξ₀ h (phaseTwoRate ξ hd2d) ε Γ ∧
      1 - ε ≤ perfAvgSuccessProb ξ₀ h ξ hd2d
        (perfMaxRate ξ₀ h (phaseTwoRate ξ hd2d) ε Γ) Γ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let h : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ e₀
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let hd2d : Fin 3 → Fin 3 → ℂ := fun _ _ ↦ 0
  let Γ : Matrix.HermFrobenius (Fin 2) := Matrix.HermFrobenius.outerSelf e₀
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  have hΓ_cov : IsTransmitCov Γ := isTransmitCov_outerSelf he₀_norm.le
  have hΓ_psd : Γ.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓ_cov).1
  have hp1 (k : Fin 3) : phaseOneRate 1 (h k) Γ = 1 := by
    have hq : quadForm Γ (h k) = 1 := by
      change quadForm Γ (WithLp.toLp 2 ![((1 : ℝ) : ℂ), 0]) = 1
      rw [quadForm_coord0_ea 1]
      simp [Γ, e₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
    rw [phaseOneRate_def, hq]; norm_num
  have hp2 (U : Finset (Fin 3)) (k : Fin 3) : phaseTwoRate ξ hd2d U k = 0 := by
    simp [phaseTwoRate_def, hd2d]
  have hprob (r : ℝ) :
      perfAvgSuccessProb 1 h ξ hd2d r Γ = if r ≤ 1 then 1 else 0 := by
    rw [perfAvgSuccessProb_eq_card_decoded (by decide : 0 < 3)]
    by_cases hr : r ≤ 1
    · rw [ite_eq_left hr]
      have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
          r ≤ phaseOneRate 1 (h k) Γ ∨ r ≤ phaseTwoRate ξ hd2d (decodedSet 1 h r Γ) k) =
          Finset.univ := by
        ext k; simp [hp1 k, hr]
      rw [hfilt, Finset.card_fin]; norm_num
    · rw [ite_eq_right hr]
      have hr1 : 1 < r := lt_of_not_ge hr
      have hr0 : ¬ r ≤ 0 := by linarith
      have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
          r ≤ phaseOneRate 1 (h k) Γ ∨ r ≤ phaseTwoRate ξ hd2d (decodedSet 1 h r Γ) k) = ∅ := by
        ext k; simp [hp1 k, hp2, hr, hr0]
      rw [hfilt, Finset.card_empty]; norm_num
  refine ⟨1, 1 / 3, h, ξ, hd2d, Γ, zero_lt_one, by norm_num, by norm_num, by norm_num,
    fun _ ↦ zero_lt_one, hΓ_cov, ?_, ?_, ?_⟩
  · ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [hprob r]; split_ifs <;> norm_num
  · have hfeas1 : 1 - (1 / 3 : ℝ) ≤ perfAvgSuccessProbWith 1 h (phaseTwoRate ξ hd2d) 1 Γ := by
      rw [← perfAvgSuccessProb_eq_with, hprob 1]; norm_num
    exact lt_of_lt_of_le zero_lt_one
      (le_perfMaxRate (by decide) zero_le_one h (phaseTwoRate_empty ξ hd2d) (by norm_num)
        hΓ_psd zero_le_one hfeas1)
  · rw [perfAvgSuccessProb_eq_with]
    exact (perfAvgSuccessProbWith_perfMaxRate_ge (by decide) zero_le_one h
      (phaseTwoRate_empty ξ hd2d) (by norm_num) (by norm_num) hΓ_psd).2

/-- Counterexample showing that under coherent Phase-2 combining `phaseTwoRate` (`\eqref{eq:Zk2}`),
destructive D2D interference causes `d2dMamRate` to violate monotonicity at step `2` and enter an
infinite 2-cycle `(1, 0, 1, 0, ...)`, so the stopping criterion `r^{(n+1)} = r^{(n)}` in
Algorithm 1 is never satisfied for any `n ≥ 1`. -/
theorem exists_counterexample_alg1_nonmonotone_nonconvergent :
    ∃ (ξ₀ ε : ℝ) (h : Fin 3 → EuclideanSpace ℂ (Fin 2)) (ξ : Fin 3 → ℝ)
      (hd2d : Fin 3 → Fin 3 → ℂ),
      0 < ξ₀ ∧ 0 ≤ ε ∧ ε < 1 ∧ (∀ j, 0 < ξ j) ∧
      d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε 2 <
        d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε 1 ∧
      ∀ n : ℕ, 1 ≤ n →
        d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε (n + 1) ≠
          d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε n := by
  let v0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((2 : ℝ) : ℂ), 0]
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((1 : ℝ) : ℂ), 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, ((1 : ℝ) : ℂ)]
  let h : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun k ↦ match k with
    | 0 => v0
    | 1 => e₀
    | 2 => e₁
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let hd2d : Fin 3 → Fin 3 → ℂ := fun j k ↦
    if (j = 0 ∧ k = 1) ∨ (j = 0 ∧ k = 2) then 1 else if j = 1 ∧ k = 2 then -1 else 0
  let r2 := phaseTwoRate ξ hd2d
  have hr2_empty : ∀ k, r2 ∅ k = 0 := phaseTwoRate_empty ξ hd2d
  have hq0 (Γ : Matrix.HermFrobenius (Fin 2)) : quadForm Γ (h 0) = 4 * (Γ.toMatrix 0 0).re := by
    change quadForm Γ v0 = 4 * (Γ.toMatrix 0 0).re
    rw [show v0 = WithLp.toLp 2 ![((2 : ℝ) : ℂ), 0] from rfl, quadForm_coord0_ea 2]; norm_num
  have hq1 (Γ : Matrix.HermFrobenius (Fin 2)) : quadForm Γ (h 1) = (Γ.toMatrix 0 0).re := by
    change quadForm Γ e₀ = (Γ.toMatrix 0 0).re
    rw [show e₀ = WithLp.toLp 2 ![((1 : ℝ) : ℂ), 0] from rfl, quadForm_coord0_ea 1]; norm_num
  have hq2 (Γ : Matrix.HermFrobenius (Fin 2)) : quadForm Γ (h 2) = (Γ.toMatrix 1 1).re := by
    change quadForm Γ e₁ = (Γ.toMatrix 1 1).re
    rw [show e₁ = WithLp.toLp 2 ![0, ((1 : ℝ) : ℂ)] from rfl, quadForm_coord1_ea 1]; norm_num
  have hr2_0_1 : r2 {0} 1 = 1 := by
    dsimp only [r2]; rw [phaseTwoRate_def]
    have he : ({0} : Finset (Fin 3)).erase 1 = {0} := by decide
    have hterm : ‖(Real.sqrt (ξ 0) : ℂ) * hd2d 0 1‖ ^ 2 = 1 := by simp [ξ, hd2d]
    rw [he, Finset.sum_singleton, hterm, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
  have hr2_0_2 : r2 {0} 2 = 1 := by
    dsimp only [r2]; rw [phaseTwoRate_def]
    have he : ({0} : Finset (Fin 3)).erase 2 = {0} := by decide
    have hterm : ‖(Real.sqrt (ξ 0) : ℂ) * hd2d 0 2‖ ^ 2 = 1 := by simp [ξ, hd2d]
    rw [he, Finset.sum_singleton, hterm, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.logb_self_eq_one (by norm_num)]
  have hr2_01_2 : r2 {0, 1} 2 = 0 := by
    dsimp only [r2]; rw [phaseTwoRate_def]
    have he : ({0, 1} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    have hsum : (∑ j ∈ ({0, 1} : Finset (Fin 3)), (Real.sqrt (ξ j) : ℂ) * hd2d j 2) = 0 := by
      have hdisj : Disjoint ({0} : Finset (Fin 3)) {1} := by decide
      rw [show ({0, 1} : Finset (Fin 3)) = {0} ∪ {1} by decide, Finset.sum_union hdisj]
      simp [ξ, hd2d]
    rw [he, hsum]; simp
  have hstep_univ :
      d2dMamStep 1 h r2 0 Finset.univ = (mamCov h Finset.univ Finset.univ_nonempty, 1, {0}) := by
    rw [d2dMamStep_def, dite_eq_left (Finset.univ_nonempty (α := Fin 3))]
    let Γ₁ := mamCov h Finset.univ Finset.univ_nonempty
    have hΓ₁_cov : IsTransmitCov Γ₁ := isTransmitCov_mamCov h Finset.univ Finset.univ_nonempty
    have hΓ₁_psd : Γ₁.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓ₁_cov).1
    obtain ⟨ha0, hb0, htr⟩ := diag_nonneg_and_sum_le_one_ea hΓ₁_cov
    let I₂ : Matrix.HermFrobenius (Fin 2) :=
      Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let Γ_iso : Matrix.HermFrobenius (Fin 2) := (1 / 2 : ℝ) • I₂
    have hΓ_iso_cov : IsTransmitCov Γ_iso := by
      rw [isTransmitCov_iff]; refine ⟨?_, ?_⟩
      · dsimp [Γ_iso, I₂]; rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
        exact Matrix.PosSemidef.one.smul (by norm_num)
      · dsimp [Γ_iso, I₂]; rw [hermTrace_smul, hermTrace_def,
          Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.trace_one, Fintype.card_fin]
        norm_num
    have hmin_iso : (1 / 2 : ℝ) ≤ subsetMinQuadForm h Finset.univ Finset.univ_nonempty Γ_iso := by
      rw [subsetMinQuadForm_def, Finset.le_inf'_iff]
      intro k _
      fin_cases k
      · change 1 / 2 ≤ quadForm Γ_iso (h 0)
        rw [hq0]; simp [Γ_iso, I₂, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      · change 1 / 2 ≤ quadForm Γ_iso (h 1)
        rw [hq1]; simp [Γ_iso, I₂, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      · change 1 / 2 ≤ quadForm Γ_iso (h 2)
        rw [hq2]; simp [Γ_iso, I₂, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    have hmax := hmin_iso.trans (mamCov_isMaxOn h Finset.univ Finset.univ_nonempty
      ((mem_transmitCovSet_iff _).mpr hΓ_iso_cov))
    have ha_ge : 1 / 2 ≤ (Γ₁.toMatrix 0 0).re := by
      have hle : 1 / 2 ≤ quadForm Γ₁ (h 1) := hmax.trans
        (by rw [subsetMinQuadForm_def]
            exact Finset.inf'_le (fun k : Fin 3 ↦ quadForm Γ₁ (h k)) (Finset.mem_univ (1 : Fin 3)))
      rwa [hq1] at hle
    have hb_ge : 1 / 2 ≤ (Γ₁.toMatrix 1 1).re := by
      have hle : 1 / 2 ≤ quadForm Γ₁ (h 2) := hmax.trans
        (by rw [subsetMinQuadForm_def]
            exact Finset.inf'_le (fun k : Fin 3 ↦ quadForm Γ₁ (h k)) (Finset.mem_univ (2 : Fin 3)))
      rwa [hq2] at hle
    have ha_eq : (Γ₁.toMatrix 0 0).re = 1 / 2 := by linarith
    have hb_eq : (Γ₁.toMatrix 1 1).re = 1 / 2 := by linarith
    have hp1_0 : 1 < phaseOneRate 1 (h 0) Γ₁ := by
      rw [phaseOneRate_def, hq0, ha_eq, one_mul]
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
    have hp1_1 : phaseOneRate 1 (h 1) Γ₁ < 1 := by
      rw [phaseOneRate_def, hq1, ha_eq, one_mul]
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
    have hp1_2 : phaseOneRate 1 (h 2) Γ₁ < 1 := by
      rw [phaseOneRate_def, hq2, hb_eq, one_mul]
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
    have hdec1 : decodedSet 1 h 1 Γ₁ = {0} := by
      ext k; rw [mem_decodedSet_iff, Finset.mem_singleton]
      fin_cases k
      · change 1 ≤ phaseOneRate 1 (h 0) Γ₁ ↔ (0 : Fin 3) = 0
        exact iff_of_true hp1_0.le rfl
      · change 1 ≤ phaseOneRate 1 (h 1) Γ₁ ↔ (1 : Fin 3) = 0
        exact iff_of_false (not_le.mpr hp1_1) (by decide)
      · change 1 ≤ phaseOneRate 1 (h 2) Γ₁ ↔ (2 : Fin 3) = 0
        exact iff_of_false (not_le.mpr hp1_2) (by decide)
    have hr_eq : perfMaxRate 1 h r2 0 Γ₁ = 1 := by
      apply le_antisymm
      · rw [perfMaxRate_def]
        refine csSup_le ⟨0, le_rfl, ?_⟩ ?_
        · rw [perfAvgSuccessProbWith_zero (by decide) zero_le_one h r2 hΓ₁_psd]; norm_num
        · rintro r ⟨_, hr_feas⟩
          by_contra! hr_gt
          have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
          have hsub : decodedSet 1 h r Γ₁ ⊆ {0} := by
            intro k hk; rw [mem_decodedSet_iff] at hk
            fin_cases k
            · simp
            · change r ≤ phaseOneRate 1 (h 1) Γ₁ at hk; linarith
            · change r ≤ phaseOneRate 1 (h 2) Γ₁ at hk; linarith
          have hnot1 : ¬ (r ≤ phaseOneRate 1 (h 1) Γ₁ ∨ r ≤ r2 (decodedSet 1 h r Γ₁) 1) := by
            push Not; refine ⟨by linarith, ?_⟩
            rcases Finset.subset_singleton_iff.mp hsub with hemp | hsing
            · rw [hemp, hr2_empty 1]; exact hr_pos
            · rw [hsing, hr2_0_1]; exact hr_gt
          rw [perfAvgSuccessProbWith_eq_card_decoded (by decide : 0 < 3)] at hr_feas
          have hcard : (Finset.univ.filter fun k : Fin 3 ↦
              r ≤ phaseOneRate 1 (h k) Γ₁ ∨ r ≤ r2 (decodedSet 1 h r Γ₁) k).card ≤ 2 := by
            have hsub2 : (Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₁ ∨ r ≤ r2 (decodedSet 1 h r Γ₁) k) ⊆ {0, 2} := by
              intro k hk; fin_cases k
              · simp
              · exact absurd (Finset.mem_filter.mp hk).2 hnot1
              · simp
            exact (Finset.card_le_card hsub2).trans (by decide)
          have hle : (1 / (3 : ℝ)) *
              ((Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₁ ∨ r ≤ r2 (decodedSet 1 h r Γ₁) k).card : ℝ) ≤
              2 / 3 := by
            have hc : ((Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₁ ∨ r ≤ r2 (decodedSet 1 h r Γ₁) k).card : ℝ) ≤ 2 := by
              exact_mod_cast hcard
            linarith
          linarith
      · refine le_perfMaxRate (by decide) zero_le_one h hr2_empty zero_lt_one hΓ₁_psd zero_le_one ?_
        rw [perfAvgSuccessProbWith_eq_card_decoded (by decide : 0 < 3), hdec1]
        have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
            (1 : ℝ) ≤ phaseOneRate 1 (h k) Γ₁ ∨ 1 ≤ r2 {0} k) = Finset.univ := by
          ext k; fin_cases k
          · simp [hp1_0.le]
          · simp [hr2_0_1]
          · simp [hr2_0_2]
        rw [hfilt]; norm_num
    refine Prod.ext rfl (Prod.ext hr_eq ?_)
    dsimp only
    change decodedSet 1 h (perfMaxRate 1 h r2 0 Γ₁) Γ₁ = {0}
    rw [hr_eq, hdec1]
  have hstep_sing :
      d2dMamStep 1 h r2 0 {0} =
        (mamCov h {0} (Finset.singleton_nonempty 0), 0, Finset.univ) := by
    rw [d2dMamStep_def, dite_eq_left (Finset.singleton_nonempty (0 : Fin 3))]
    let Γ₂ := mamCov h {0} (Finset.singleton_nonempty 0)
    have hΓ₂_cov : IsTransmitCov Γ₂ := isTransmitCov_mamCov h {0} (Finset.singleton_nonempty 0)
    have hΓ₂_psd : Γ₂.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓ₂_cov).1
    obtain ⟨ha0, hb0, htr⟩ := diag_nonneg_and_sum_le_one_ea hΓ₂_cov
    have he₀_cov : IsTransmitCov (Matrix.HermFrobenius.outerSelf e₀) :=
      isTransmitCov_outerSelf (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
    have hmax := mamCov_isMaxOn h {0} (Finset.singleton_nonempty 0)
      ((mem_transmitCovSet_iff _).mpr he₀_cov)
    have h4 : 4 ≤ subsetMinQuadForm h {0} (Finset.singleton_nonempty 0)
        (Matrix.HermFrobenius.outerSelf e₀) := by
      rw [subsetMinQuadForm_def, Finset.inf'_singleton, hq0]
      simp [e₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
    have h4_le := h4.trans hmax
    rw [subsetMinQuadForm_def, Finset.inf'_singleton, hq0] at h4_le
    have ha_eq : (Γ₂.toMatrix 0 0).re = 1 := by linarith
    have hb_eq : (Γ₂.toMatrix 1 1).re = 0 := by linarith
    have hp1_0 : 1 < phaseOneRate 1 (h 0) Γ₂ := by
      rw [phaseOneRate_def, hq0, ha_eq, one_mul]
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
    have hp1_1 : phaseOneRate 1 (h 1) Γ₂ = 1 := by
      rw [phaseOneRate_def, hq1, ha_eq, one_mul]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    have hp1_2 : phaseOneRate 1 (h 2) Γ₂ = 0 := by
      rw [phaseOneRate_def, hq2, hb_eq]; norm_num
    have hr_eq : perfMaxRate 1 h r2 0 Γ₂ = 0 := by
      apply le_antisymm
      · rw [perfMaxRate_def]
        refine csSup_le ⟨0, le_rfl, ?_⟩ ?_
        · rw [perfAvgSuccessProbWith_zero (by decide) zero_le_one h r2 hΓ₂_psd]; norm_num
        · rintro r ⟨_, hr_feas⟩
          by_contra! hr_pos
          rw [perfAvgSuccessProbWith_eq_card_decoded (by decide : 0 < 3)] at hr_feas
          by_cases hr1 : r ≤ 1
          · have hdec : decodedSet 1 h r Γ₂ = {0, 1} := by
              ext k; rw [mem_decodedSet_iff]
              fin_cases k
              · change r ≤ phaseOneRate 1 (h 0) Γ₂ ↔ _
                simp [hp1_0.le.trans' hr1]
              · change r ≤ phaseOneRate 1 (h 1) Γ₂ ↔ _
                simp [hp1_1, hr1]
              · change r ≤ phaseOneRate 1 (h 2) Γ₂ ↔ _
                simp [hp1_2, not_le.mpr hr_pos]
            have hnot2 : ¬ (r ≤ phaseOneRate 1 (h 2) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) 2) := by
              rw [hdec, hp1_2, hr2_01_2]; push Not; exact ⟨hr_pos, hr_pos⟩
            have hsub2 : (Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) k) ⊆ {0, 1} := by
              intro k hk; fin_cases k
              · simp
              · simp
              · exact absurd (Finset.mem_filter.mp hk).2 hnot2
            have hcard : (Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) k).card ≤ 2 :=
              (Finset.card_le_card hsub2).trans (by decide)
            have hc : ((Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) k).card : ℝ) ≤ 2 := by
              exact_mod_cast hcard
            linarith
          · have hr1_gt : 1 < r := lt_of_not_ge hr1
            have hdec : decodedSet 1 h r Γ₂ ⊆ {0} := by
              intro k hk; rw [mem_decodedSet_iff] at hk
              fin_cases k
              · simp
              · change r ≤ phaseOneRate 1 (h 1) Γ₂ at hk; linarith [hp1_1]
              · change r ≤ phaseOneRate 1 (h 2) Γ₂ at hk; linarith [hp1_2]
            have hnot1 : ¬ (r ≤ phaseOneRate 1 (h 1) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) 1) := by
              push Not; refine ⟨by linarith [hp1_1], ?_⟩
              rcases Finset.subset_singleton_iff.mp hdec with hemp | hsing
              · rw [hemp, hr2_empty 1]; exact hr_pos
              · rw [hsing, hr2_0_1]; exact hr1_gt
            have hsub2 : (Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) k) ⊆ {0, 2} := by
              intro k hk; fin_cases k
              · simp
              · exact absurd (Finset.mem_filter.mp hk).2 hnot1
              · simp
            have hcard : (Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) k).card ≤ 2 :=
              (Finset.card_le_card hsub2).trans (by decide)
            have hc : ((Finset.univ.filter fun k : Fin 3 ↦
                r ≤ phaseOneRate 1 (h k) Γ₂ ∨ r ≤ r2 (decodedSet 1 h r Γ₂) k).card : ℝ) ≤ 2 := by
              exact_mod_cast hcard
            linarith
      · exact (perfAvgSuccessProbWith_perfMaxRate_ge (by decide) zero_le_one h hr2_empty
          le_rfl zero_lt_one hΓ₂_psd).1
    have hdec0 : decodedSet 1 h 0 Γ₂ = Finset.univ :=
      decodedSet_zero_of_posSemidef zero_le_one h hΓ₂_psd
    refine Prod.ext rfl (Prod.ext hr_eq ?_)
    dsimp only
    change decodedSet 1 h (perfMaxRate 1 h r2 0 Γ₂) Γ₂ = Finset.univ
    rw [hr_eq, hdec0]
  have hstate_even (m : ℕ) :
      d2dMamState 1 h r2 0 (2 * m) = Finset.univ ∧
        d2dMamState 1 h r2 0 (2 * m + 1) = {0} := by
    induction m with
    | zero =>
        refine ⟨by simp, ?_⟩
        rw [Nat.mul_zero, zero_add, d2dMamState_succ_def, d2dMamState_zero, hstep_univ]
    | succ m ih =>
        have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
        have h2m3 : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by ring
        have hev : d2dMamState 1 h r2 0 (2 * (m + 1)) = Finset.univ := by
          rw [h2m2, d2dMamState_succ_def, ih.2, hstep_sing]
        refine ⟨hev, ?_⟩
        rw [h2m3, d2dMamState_succ_def, hev, hstep_univ]
  have hr1_eq : d2dMamRate 1 h r2 0 1 = 1 := by
    rw [d2dMamRate_succ_def, d2dMamState_zero, hstep_univ]
  have hr2_eq : d2dMamRate 1 h r2 0 2 = 0 := by
    rw [d2dMamRate_succ_def, show d2dMamState 1 h r2 0 1 = {0} from (hstate_even 0).2, hstep_sing]
  refine ⟨1, 0, h, ξ, hd2d, zero_lt_one, le_rfl, zero_lt_one, fun _ ↦ zero_lt_one,
    by rw [hr1_eq, hr2_eq]; exact zero_lt_one, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn_eq : n = 2 * m + 1 := by omega
    have hnp1 : n + 1 = 2 * m + 2 := by omega
    have hrn : d2dMamRate 1 h r2 0 n = 1 := by
      rw [hn_eq, d2dMamRate_succ_def, (hstate_even m).1, hstep_univ]
    have hrn1 : d2dMamRate 1 h r2 0 (n + 1) = 0 := by
      rw [hnp1, d2dMamRate_succ_def, (hstate_even m).2, hstep_sing]
    rw [hrn, hrn1]; exact zero_ne_one
  · have hn_eq : n = 2 * m + 2 := by omega
    have hnp1 : n + 1 = 2 * (m + 1) + 1 := by omega
    have hrn : d2dMamRate 1 h r2 0 n = 0 := by
      rw [hn_eq, d2dMamRate_succ_def, (hstate_even m).2, hstep_sing]
    have hrn1 : d2dMamRate 1 h r2 0 (n + 1) = 1 := by
      rw [hnp1, d2dMamRate_succ_def, (hstate_even (m + 1)).1, hstep_univ]
    rw [hrn, hrn1]; exact one_ne_zero

/-- Counterexample showing that without strict Phase-1 threshold separation
(`∀ k, phaseOneRate ξ₀ (h k) Γ* ≠ r*`), even with strictly positive `ξ`, nonzero channels
`h, hd2d`, and `MonotonePhaseTwo`, a fixed point `(r*, Γ*)` where Algorithm 1 terminates at step
`n = 1` fails to be a Euclidean/Frobenius local maximum of Problem `\eqref{eq:Problem}`
(`T = A`). -/
theorem exists_counterexample_alg1_fixed_point_not_local_max :
    ∃ (ξ₀ ε : ℝ) (h : Fin 3 → EuclideanSpace ℂ (Fin 2)) (ξ : Fin 3 → ℝ)
      (hd2d : Fin 3 → Fin 3 → ℂ),
      0 < ξ₀ ∧ 0 ≤ ε ∧ ε < 1 ∧ (∀ j, 0 < ξ j) ∧ (∀ k, h k ≠ 0) ∧
      (∀ j k, j ≠ k → hd2d j k ≠ 0) ∧ MonotonePhaseTwo (phaseTwoRate ξ hd2d) ∧
      let Γ_star := d2dMamCov ξ₀ h (phaseTwoRate ξ hd2d) ε 1
      let r_star := d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε 1
      d2dMamState ξ₀ h (phaseTwoRate ξ hd2d) ε 1 =
        d2dMamState ξ₀ h (phaseTwoRate ξ hd2d) ε 0 ∧
      d2dMamRate ξ₀ h (phaseTwoRate ξ hd2d) ε 2 = r_star ∧
      d2dMamCov ξ₀ h (phaseTwoRate ξ hd2d) ε 2 = Γ_star ∧
      ProblemFeasible (perfAvgSuccessProbWith ξ₀ h (phaseTwoRate ξ hd2d)) ε r_star Γ_star ∧
      ∀ δ > 0, ∃ (r : ℝ) (Γ : Matrix.HermFrobenius (Fin 2)),
        |r - r_star| < δ ∧ ‖Γ - Γ_star‖ < δ ∧
        ProblemFeasible (perfAvgSuccessProbWith ξ₀ h (phaseTwoRate ξ hd2d)) ε r Γ ∧
        halfDuplexRate r_star < halfDuplexRate r := by
  let v0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((2 : ℝ) : ℂ), 0]
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((1 : ℝ) : ℂ), 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, ((1 : ℝ) : ℂ)]
  let v2 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ), 0]
  let h : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun k ↦ match k with
    | 0 => v0
    | 1 => e₁
    | 2 => v2
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let hd2d : Fin 3 → Fin 3 → ℂ := fun _ _ ↦ ((1 / 10 : ℝ) : ℂ)
  let r2 := phaseTwoRate ξ hd2d
  have hr2_mono : MonotonePhaseTwo r2 :=
    monotonePhaseTwo_phaseTwoRate_of_nonneg_re ξ fun _ _ ↦ ⟨by norm_num [hd2d], by simp [hd2d]⟩
  have hr2_empty : ∀ k, r2 ∅ k = 0 := phaseTwoRate_empty ξ hd2d
  have hh_ne (k : Fin 3) : h k ≠ 0 := by
    fin_cases k
    · intro h0
      have hv := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h0
      simp [h, v0] at hv
    · intro h0
      have hv := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 1) h0
      simp [h, e₁] at hv
    · intro h0
      have hv := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x.ofLp 0) h0
      simp [h, v2] at hv
  have hr2_lt (U : Finset (Fin 3)) (k : Fin 3) : r2 U k < Real.logb 2 (6 / 5) := by
    rw [show r2 = phaseTwoRate ξ hd2d from rfl, phaseTwoRate_def]
    have hsum : (∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k) =
        (((U.erase k).card : ℝ) * (1 / 10 : ℝ) : ℝ) := by
      simp only [ξ, hd2d, Real.sqrt_one, Complex.ofReal_one, one_mul, Finset.sum_const,
        nsmul_eq_mul, Complex.ofReal_mul]
      push_cast; ring
    have hcard : (U.erase k).card ≤ 2 := by
      have hsub : U.erase k ⊆ Finset.univ.erase k :=
        Finset.erase_subset_erase k (Finset.subset_univ U)
      have hc : (Finset.univ.erase k).card = 2 := by simp [Finset.card_erase_of_mem]
      exact (Finset.card_le_card hsub).trans_eq hc
    have hcardR : ((U.erase k).card : ℝ) ≤ 2 := by exact_mod_cast hcard
    have hnorm_sq : ‖∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k‖ ^ 2 ≤ 1 / 25 := by
      rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hle : ((U.erase k).card : ℝ) * (1 / 10 : ℝ) ≤ 1 / 5 := by linarith
      nlinarith [show (0 : ℝ) ≤ ((U.erase k).card : ℝ) * (1 / 10 : ℝ) by positivity]
    exact (Real.logb_lt_logb_iff (by norm_num) (by positivity) (by norm_num)).mpr (by linarith)
  have hq0 (Γ : Matrix.HermFrobenius (Fin 2)) : quadForm Γ (h 0) = 4 * (Γ.toMatrix 0 0).re := by
    change quadForm Γ v0 = 4 * (Γ.toMatrix 0 0).re
    rw [show v0 = WithLp.toLp 2 ![((2 : ℝ) : ℂ), 0] from rfl, quadForm_coord0_ea 2]; norm_num
  have hq1 (Γ : Matrix.HermFrobenius (Fin 2)) : quadForm Γ (h 1) = (Γ.toMatrix 1 1).re := by
    change quadForm Γ e₁ = (Γ.toMatrix 1 1).re
    rw [show e₁ = WithLp.toLp 2 ![0, ((1 : ℝ) : ℂ)] from rfl, quadForm_coord1_ea 1]; norm_num
  have hq2 (Γ : Matrix.HermFrobenius (Fin 2)) :
      quadForm Γ (h 2) = (1 / 4 : ℝ) * (Γ.toMatrix 0 0).re := by
    change quadForm Γ v2 = (1 / 4 : ℝ) * (Γ.toMatrix 0 0).re
    rw [show v2 = WithLp.toLp 2 ![((1 / 2 : ℝ) : ℂ), 0] from rfl, quadForm_coord0_ea (1 / 2)]
    norm_num
  let Γ_star := d2dMamCov 1 h r2 (1 / 3) 1
  let r_star := d2dMamRate 1 h r2 (1 / 3) 1
  have hΓs_eq : Γ_star = mamCov h Finset.univ Finset.univ_nonempty := by
    dsimp [Γ_star]; rw [d2dMamCov_succ_def, d2dMamState_zero, d2dMamStep_def,
      dite_eq_left (Finset.univ_nonempty (α := Fin 3))]
  have hΓs_cov : IsTransmitCov Γ_star := isTransmitCov_d2dMamCov 1 h r2 (1 / 3) 1
  have hΓs_psd : Γ_star.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hΓs_cov).1
  obtain ⟨ha0, hb0, htr⟩ := diag_nonneg_and_sum_le_one_ea hΓs_cov
  let E₀ := Matrix.HermFrobenius.outerSelf e₀
  let E₁ := Matrix.HermFrobenius.outerSelf e₁
  have hE₀_cov : IsTransmitCov E₀ :=
    isTransmitCov_outerSelf (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀])
  have hE₁_cov : IsTransmitCov E₁ :=
    isTransmitCov_outerSelf (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁])
  have hE₀_psd : E₀.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hE₀_cov).1
  have hE₁_psd : E₁.toMatrix.PosSemidef := ((isTransmitCov_iff _).mp hE₁_cov).1
  have hq_E₀_00 : (E₀.toMatrix 0 0).re = 1 := by
    simp [E₀, e₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hq_E₀_11 : (E₀.toMatrix 1 1).re = 0 := by
    simp [E₀, e₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hq_E₁_00 : (E₁.toMatrix 0 0).re = 0 := by
    simp [E₁, e₁, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hq_E₁_11 : (E₁.toMatrix 1 1).re = 1 := by
    simp [E₁, e₁, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have htr_E₀ : hermTrace E₀ = 1 := by
    simp only [hermTrace_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
      hq_E₀_00, hq_E₀_11, add_zero]
  have htr_E₁ : hermTrace E₁ = 1 := by
    simp only [hermTrace_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
      hq_E₁_00, hq_E₁_11, zero_add]
  let Γ_test : Matrix.HermFrobenius (Fin 2) := (4 / 5 : ℝ) • E₀ + (1 / 5 : ℝ) • E₁
  have hΓt_cov : IsTransmitCov Γ_test := by
    rw [isTransmitCov_iff]; refine ⟨?_, ?_⟩
    · dsimp [Γ_test]; rw [map_add, map_smul, map_smul]
      exact (hE₀_psd.smul (by norm_num)).add (hE₁_psd.smul (by norm_num))
    · dsimp [Γ_test]; rw [hermTrace_add, hermTrace_smul, hermTrace_smul, htr_E₀, htr_E₁]
      norm_num
  have hmin_test : (1 / 5 : ℝ) ≤ subsetMinQuadForm h Finset.univ Finset.univ_nonempty Γ_test := by
    rw [subsetMinQuadForm_def, Finset.le_inf'_iff]; intro k _
    fin_cases k
    · change 1 / 5 ≤ quadForm Γ_test (h 0)
      rw [hq0]; simp [Γ_test, hq_E₀_00, hq_E₁_00]; norm_num
    · change 1 / 5 ≤ quadForm Γ_test (h 1)
      rw [hq1]; simp [Γ_test, hq_E₀_11, hq_E₁_11]
    · change 1 / 5 ≤ quadForm Γ_test (h 2)
      rw [hq2]; simp [Γ_test, hq_E₀_00, hq_E₁_00]; norm_num
  have hmax := hmin_test.trans (hΓs_eq ▸ mamCov_isMaxOn h Finset.univ Finset.univ_nonempty
    ((mem_transmitCovSet_iff _).mpr hΓt_cov))
  have ha_ge : 4 / 5 ≤ (Γ_star.toMatrix 0 0).re := by
    have hle : 1 / 5 ≤ quadForm Γ_star (h 2) := hmax.trans
      (by
        rw [subsetMinQuadForm_def]
        exact Finset.inf'_le (fun k : Fin 3 ↦ quadForm Γ_star (h k)) (Finset.mem_univ (2 : Fin 3)))
    rw [hq2] at hle; linarith
  have hb_ge : 1 / 5 ≤ (Γ_star.toMatrix 1 1).re := by
    have hle : 1 / 5 ≤ quadForm Γ_star (h 1) := hmax.trans
      (by
        rw [subsetMinQuadForm_def]
        exact Finset.inf'_le (fun k : Fin 3 ↦ quadForm Γ_star (h k)) (Finset.mem_univ (1 : Fin 3)))
    rwa [hq1] at hle
  have ha_eq : (Γ_star.toMatrix 0 0).re = 4 / 5 := by linarith
  have hb_eq : (Γ_star.toMatrix 1 1).re = 1 / 5 := by linarith
  have hp1_0 : phaseOneRate 1 (h 0) Γ_star = Real.logb 2 (21 / 5) := by
    rw [phaseOneRate_def, hq0, ha_eq]; norm_num
  have hp1_1 : phaseOneRate 1 (h 1) Γ_star = Real.logb 2 (6 / 5) := by
    rw [phaseOneRate_def, hq1, hb_eq]; norm_num
  have hp1_2 : phaseOneRate 1 (h 2) Γ_star = Real.logb 2 (6 / 5) := by
    rw [phaseOneRate_def, hq2, ha_eq]; norm_num
  have hr_star_pos : 0 < Real.logb 2 (6 / 5) := Real.logb_pos (by norm_num) (by norm_num)
  have hr_eq : r_star = Real.logb 2 (6 / 5) := by
    dsimp [r_star]
    rw [d2dMamRate_succ (by decide : 0 < 3) zero_le_one h hr2_empty (by norm_num) (by norm_num) 0]
    apply le_antisymm
    · rw [perfMaxRate_def]
      refine csSup_le ⟨0, le_rfl, ?_⟩ ?_
      · rw [perfAvgSuccessProbWith_zero (by decide) zero_le_one h r2 hΓs_psd]; norm_num
      · rintro r ⟨_, hr_feas⟩
        by_contra! hr_gt
        have hr_pos : 0 < r := hr_star_pos.trans hr_gt
        rw [perfAvgSuccessProbWith_eq_card_decoded (by decide : 0 < 3)] at hr_feas
        have hsub : (Finset.univ.filter fun k : Fin 3 ↦
            r ≤ phaseOneRate 1 (h k) Γ_star ∨ r ≤ r2 (decodedSet 1 h r Γ_star) k) ⊆ {0} := by
          intro k hk
          rcases (Finset.mem_filter.mp hk).2 with h1 | h2
          · fin_cases k
            · simp
            · change r ≤ phaseOneRate 1 (h 1) Γ_star at h1; rw [hp1_1] at h1; linarith
            · change r ≤ phaseOneRate 1 (h 2) Γ_star at h1; rw [hp1_2] at h1; linarith
          · linarith [hr2_lt (decodedSet 1 h r Γ_star) k]
        have hcard : (Finset.univ.filter fun k : Fin 3 ↦
            r ≤ phaseOneRate 1 (h k) Γ_star ∨ r ≤ r2 (decodedSet 1 h r Γ_star) k).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by decide)
        have hc : ((Finset.univ.filter fun k : Fin 3 ↦
            r ≤ phaseOneRate 1 (h k) Γ_star ∨
              r ≤ r2 (decodedSet 1 h r Γ_star) k).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        linarith
    · refine le_perfMaxRate (by decide) zero_le_one h hr2_empty (by norm_num) hΓs_psd
        hr_star_pos.le ?_
      rw [perfAvgSuccessProbWith_eq_card_decoded (by decide : 0 < 3)]
      have hfilt : (Finset.univ.filter fun k : Fin 3 ↦
          Real.logb 2 (6 / 5) ≤ phaseOneRate 1 (h k) Γ_star ∨
            Real.logb 2 (6 / 5) ≤ r2 (decodedSet 1 h (Real.logb 2 (6 / 5)) Γ_star) k) =
          Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases k
        · change Real.logb 2 (6 / 5) ≤ phaseOneRate 1 (h 0) Γ_star ∨ _
          rw [hp1_0]
          exact Or.inl ((Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr
            (by norm_num))
        · change Real.logb 2 (6 / 5) ≤ phaseOneRate 1 (h 1) Γ_star ∨ _
          rw [hp1_1]; exact Or.inl le_rfl
        · change Real.logb 2 (6 / 5) ≤ phaseOneRate 1 (h 2) Γ_star ∨ _
          rw [hp1_2]; exact Or.inl le_rfl
      rw [hfilt]; norm_num
  have hstate1 : d2dMamState 1 h r2 (1 / 3) 1 = d2dMamState 1 h r2 (1 / 3) 0 := by
    rw [d2dMamState_succ (by decide : 0 < 3) zero_le_one h hr2_empty (by norm_num) (by norm_num) 0,
      d2dMamState_zero]
    ext k; rw [mem_decodedSet_iff]; fin_cases k
    · change d2dMamRate 1 h r2 (1 / 3) 1 ≤ phaseOneRate 1 (h 0) Γ_star ↔ (0 : Fin 3) ∈ Finset.univ
      rw [show d2dMamRate 1 h r2 (1 / 3) 1 = r_star from rfl, hr_eq, hp1_0]
      simp only [Finset.mem_univ, iff_true]
      exact (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    · change d2dMamRate 1 h r2 (1 / 3) 1 ≤ phaseOneRate 1 (h 1) Γ_star ↔ (1 : Fin 3) ∈ Finset.univ
      rw [show d2dMamRate 1 h r2 (1 / 3) 1 = r_star from rfl, hr_eq, hp1_1]
      simp
    · change d2dMamRate 1 h r2 (1 / 3) 1 ≤ phaseOneRate 1 (h 2) Γ_star ↔ (2 : Fin 3) ∈ Finset.univ
      rw [show d2dMamRate 1 h r2 (1 / 3) 1 = r_star from rfl, hr_eq, hp1_2]
      simp
  have hfix_rest := d2dMamRate_eq_of_d2dMamState_eq 1 h r2 (1 / 3) hstate1
  have hfeas_star : ProblemFeasible (perfAvgSuccessProbWith 1 h r2) (1 / 3) r_star Γ_star := by
    rw [problemFeasible_def]
    refine ⟨hr_eq ▸ hr_star_pos, hΓs_cov, ?_⟩
    have hr_succ : r_star = perfMaxRate 1 h r2 (1 / 3) Γ_star :=
      d2dMamRate_succ (by decide : 0 < 3) zero_le_one h hr2_empty (by norm_num) (by norm_num) 0
    rw [hr_succ]
    exact (perfAvgSuccessProbWith_perfMaxRate_ge (by decide) zero_le_one h hr2_empty
      (by norm_num) (by norm_num) hΓs_psd).2
  refine ⟨1, 1 / 3, h, ξ, hd2d, zero_lt_one, by norm_num, by norm_num, fun _ ↦ zero_lt_one,
    hh_ne, fun _ _ _ ↦ by norm_num [hd2d], hr2_mono, hstate1, hfix_rest.2, hfix_rest.1,
    hfeas_star, fun δ hδ ↦ ?_⟩
  let dE := E₁ - E₀
  let t : ℝ := min (1 / 5) (min (δ / 3) (δ / (2 * ‖dE‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (div_pos hδ (by positivity)))
  have ht_le_fifth : t ≤ 1 / 5 := min_le_left _ _
  have ht_le_d3 : t ≤ δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_norm : t ≤ δ / (2 * ‖dE‖ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let Γ' : Matrix.HermFrobenius (Fin 2) := Γ_star + t • dE
  let r' : ℝ := Real.logb 2 (6 / 5 + t)
  have hΓ'00 : (Γ'.toMatrix 0 0).re = 4 / 5 - t := by
    simp only [Γ', dE, map_add, map_smul, map_sub, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re]
    rw [ha_eq, hq_E₁_00, hq_E₀_00]; ring
  have hΓ'11 : (Γ'.toMatrix 1 1).re = 1 / 5 + t := by
    simp only [Γ', dE, map_add, map_smul, map_sub, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re]
    rw [hb_eq, hq_E₁_11, hq_E₀_11]; ring
  have hE₀_01 : E₀.toMatrix 0 1 = 0 := by
    simp [E₀, e₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hE₀_10 : E₀.toMatrix 1 0 = 0 := by
    simp [E₀, e₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hE₁_01 : E₁.toMatrix 0 1 = 0 := by
    simp [E₁, e₁, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hE₁_10 : E₁.toMatrix 1 0 = 0 := by
    simp [E₁, e₁, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hΓ'01 : Γ'.toMatrix 0 1 = Γ_star.toMatrix 0 1 := by
    simp only [Γ', dE, map_add, map_smul, map_sub, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, hE₁_01, hE₀_01, sub_self, smul_zero, add_zero]
  have hΓ'10 : Γ'.toMatrix 1 0 = Γ_star.toMatrix 1 0 := by
    simp only [Γ', dE, map_add, map_smul, map_sub, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, hE₁_10, hE₀_10, sub_self, smul_zero, add_zero]
  have diag_im_zero (X : Matrix.HermFrobenius (Fin 2)) (i : Fin 2) :
      (X.toMatrix i i).im = 0 := by
    have him := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i i).im)
      X.isHermitian_toMatrix.eq
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have hΓs00 : Γ_star.toMatrix 0 0 = ((4 / 5 : ℝ) : ℂ) :=
    Complex.ext ha_eq (diag_im_zero Γ_star 0)
  have hΓs11 : Γ_star.toMatrix 1 1 = ((1 / 5 : ℝ) : ℂ) :=
    Complex.ext hb_eq (diag_im_zero Γ_star 1)
  have hΓs10 : Γ_star.toMatrix 1 0 = starRingEnd ℂ (Γ_star.toMatrix 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hΓs_psd.1.eq 1) 0).symm
  have hc_sq_le : ‖Γ_star.toMatrix 0 1‖ ^ 2 ≤ 4 / 25 := by
    let c := Γ_star.toMatrix 0 1
    let v : Fin 2 → ℂ := ![(-(5 / 4 : ℝ) : ℂ) * c, 1]
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΓs_psd).2 v
    have hre := (RCLike.nonneg_iff.mp hquad).1
    have hmul_c : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdot : star v ⬝ᵥ Γ_star.toMatrix *ᵥ v =
        ((1 / 5 - (5 / 4) * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      have hconj54 : (starRingEnd ℂ) (-((5 / 4 : ℝ) : ℂ)) = -((5 / 4 : ℝ) : ℂ) := by
        rw [map_neg, Complex.conj_ofReal]
      have hc01 : Γ_star.toMatrix 0 1 = c := rfl
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, v, Pi.star_apply, Complex.star_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, hΓs00, hΓs11, hΓs10, map_one,
        mul_one, one_mul]
      rw [hc01]
      calc (starRingEnd ℂ) (-((5 / 4 : ℝ) : ℂ)) * (starRingEnd ℂ) c *
            (((4 / 5 : ℝ) : ℂ) * (-((5 / 4 : ℝ) : ℂ) * c) + c) +
            ((starRingEnd ℂ) c * (-((5 / 4 : ℝ) : ℂ) * c) + ((1 / 5 : ℝ) : ℂ))
          = -((5 / 4 : ℝ) : ℂ) * (starRingEnd ℂ) c *
              (((4 / 5 : ℝ) : ℂ) * (-((5 / 4 : ℝ) : ℂ) * c) + c) +
              ((starRingEnd ℂ) c * (-((5 / 4 : ℝ) : ℂ) * c) + ((1 / 5 : ℝ) : ℂ)) := by
                rw [hconj54]
        _ = ((1 / 5 : ℝ) : ℂ) - ((5 / 4 : ℝ) : ℂ) * (c * (starRingEnd ℂ) c) := by
              push_cast; ring
        _ = ((1 / 5 - (5 / 4) * ‖c‖ ^ 2 : ℝ) : ℂ) := by rw [hmul_c]; push_cast; ring
    change 0 ≤ (star v ⬝ᵥ Γ_star.toMatrix *ᵥ v).re at hre
    rw [hdot, Complex.ofReal_re] at hre
    linarith
  have hΓ'_psd : Γ'.toMatrix.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Γ'.isHermitian_toMatrix, fun v ↦ ?_⟩
    let a' : ℝ := 4 / 5 - t
    let b' : ℝ := 1 / 5 + t
    let c := Γ_star.toMatrix 0 1
    have ha'_pos : 0 < a' := by dsimp [a']; linarith
    have hab' : ‖c‖ ^ 2 ≤ a' * b' := by
      have hex : a' * b' = 4 / 25 + t * (3 / 5 - t) := by dsimp [a', b']; ring
      have ht_prod : 0 ≤ t * (3 / 5 - t) := mul_nonneg ht_pos.le (by linarith)
      linarith
    have hΓ'00_eq : Γ'.toMatrix 0 0 = (a' : ℂ) := Complex.ext hΓ'00 (diag_im_zero Γ' 0)
    have hΓ'11_eq : Γ'.toMatrix 1 1 = (b' : ℂ) := Complex.ext hΓ'11 (diag_im_zero Γ' 1)
    have hdot : star v ⬝ᵥ Γ'.toMatrix *ᵥ v =
        ((a' * ‖v 0‖ ^ 2 + b' * ‖v 1‖ ^ 2 : ℝ) : ℂ) +
          (star (v 0) * (c * v 1) + star (c * v 1) * v 0) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hΓ'00_eq, hΓ'11_eq,
        hΓ'01, hΓ'10]
      have h0 : star (v 0) * ((a' : ℂ) * v 0) = ((a' * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ (v 0)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      have h1 : star (v 1) * ((b' : ℂ) * v 1) = ((b' * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_left_comm, mul_comm (starRingEnd ℂ (v 1)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      have hcross : star (v 1) * (Γ_star.toMatrix 1 0 * v 0) = star (c * v 1) * v 0 := by
        simp only [c, hΓs10, Complex.star_def, map_mul]; ring
      have hc01 : Γ_star.toMatrix 0 1 = c := rfl
      rw [hc01]
      calc star (v 0) * ((a' : ℂ) * v 0 + c * v 1) +
            star (v 1) * (Γ_star.toMatrix 1 0 * v 0 + (b' : ℂ) * v 1)
          = star (v 0) * ((a' : ℂ) * v 0) + star (v 1) * ((b' : ℂ) * v 1) +
              (star (v 0) * (c * v 1) + star (v 1) * (Γ_star.toMatrix 1 0 * v 0)) := by ring
        _ = ((a' * ‖v 0‖ ^ 2 : ℝ) : ℂ) + ((b' * ‖v 1‖ ^ 2 : ℝ) : ℂ) +
              (star (v 0) * (c * v 1) + star (c * v 1) * v 0) := by rw [h0, h1, hcross]
        _ = ((a' * ‖v 0‖ ^ 2 + b' * ‖v 1‖ ^ 2 : ℝ) : ℂ) +
              (star (v 0) * (c * v 1) + star (c * v 1) * v 0) := by push_cast; rfl
    have hcross_re : (star (v 0) * (c * v 1) + star (c * v 1) * v 0).re =
        2 * (star (v 0) * (c * v 1)).re := by
      have hconj : star (c * v 1) * v 0 = star (star (v 0) * (c * v 1)) := by
        simp [mul_comm]
      rw [hconj, Complex.star_def, Complex.add_conj, Complex.ofReal_re]
    have hcs_re : -2 * ‖v 0‖ * ‖c‖ * ‖v 1‖ ≤ 2 * (star (v 0) * (c * v 1)).re := by
      have habs : |(star (v 0) * (c * v 1)).re| ≤ ‖v 0‖ * ‖c‖ * ‖v 1‖ := by
        calc |(star (v 0) * (c * v 1)).re|
            ≤ ‖star (v 0) * (c * v 1)‖ := Complex.abs_re_le_norm _
          _ = ‖v 0‖ * (‖c‖ * ‖v 1‖) := by rw [norm_mul, norm_mul, norm_star]
          _ = ‖v 0‖ * ‖c‖ * ‖v 1‖ := by ring
      linarith [(abs_le.mp habs).1]
    have hid : a' * (a' * ‖v 0‖ ^ 2 + b' * ‖v 1‖ ^ 2 - 2 * ‖v 0‖ * ‖c‖ * ‖v 1‖) =
        (a' * ‖v 0‖ - ‖c‖ * ‖v 1‖) ^ 2 + (a' * b' - ‖c‖ ^ 2) * ‖v 1‖ ^ 2 := by ring
    have hprod_nn : 0 ≤ a' * (a' * ‖v 0‖ ^ 2 + b' * ‖v 1‖ ^ 2 - 2 * ‖v 0‖ * ‖c‖ * ‖v 1‖) := by
      rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hab') (sq_nonneg _))
    have hinner : 0 ≤ a' * ‖v 0‖ ^ 2 + b' * ‖v 1‖ ^ 2 - 2 * ‖v 0‖ * ‖c‖ * ‖v 1‖ :=
      (mul_nonneg_iff_of_pos_left ha'_pos).mp hprod_nn
    have hre_nn : 0 ≤ (star v ⬝ᵥ Γ'.toMatrix *ᵥ v).re := by
      rw [hdot, Complex.add_re, Complex.ofReal_re, hcross_re]
      linarith [hcs_re, hinner]
    exact RCLike.nonneg_iff.mpr ⟨hre_nn, by
      change (star v ⬝ᵥ Γ'.toMatrix *ᵥ v).im = 0
      rw [hdot, Complex.add_im, Complex.ofReal_im, zero_add]
      have hconj : star (c * v 1) * v 0 = star (star (v 0) * (c * v 1)) := by
        simp [mul_comm]
      rw [hconj, Complex.star_def, Complex.add_conj, Complex.ofReal_im]⟩
  have hΓ'_cov : IsTransmitCov Γ' := by
    rw [isTransmitCov_iff]; refine ⟨hΓ'_psd, ?_⟩
    simp only [hermTrace_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re,
      hΓ'00, hΓ'11]
    linarith
  have hr'_dist : |r' - r_star| < δ := by
    have hr_diff : r' - r_star = Real.log (1 + 5 / 6 * t) / Real.log 2 := by
      dsimp [r']; rw [hr_eq, Real.logb, Real.logb, ← sub_div,
        ← Real.log_div (by positivity) (by positivity)]
      congr 1; congr 1; field_simp
    have hnonneg : 0 ≤ r' - r_star := by
      rw [hr_diff]; exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
    have hlog_le : Real.log (1 + 5 / 6 * t) ≤ 5 / 6 * t := by
      have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 5 / 6 * t)
      linarith
    have hlog2 : (5 / 6 : ℝ) / Real.log 2 < 3 := by
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at h; linarith
      rw [div_lt_iff₀ (Real.log_pos (by norm_num))]; linarith
    rw [abs_of_nonneg hnonneg, hr_diff]
    calc Real.log (1 + 5 / 6 * t) / Real.log 2
        ≤ (5 / 6 * t) / Real.log 2 := div_le_div_of_nonneg_right hlog_le
            (Real.log_pos (by norm_num)).le
      _ = ((5 / 6 : ℝ) / Real.log 2) * t := by ring
      _ < 3 * t := mul_lt_mul_of_pos_right hlog2 ht_pos
      _ ≤ δ := by linarith
  have hΓ'_dist : ‖Γ' - Γ_star‖ < δ := by
    have hsub : Γ' - Γ_star = t • dE := by dsimp [Γ']; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : δ * ‖dE‖ < δ * (2 * ‖dE‖ + 1) :=
      mul_lt_mul_of_pos_left (by linarith [norm_nonneg dE]) hδ
    calc t * ‖dE‖ ≤ (δ / (2 * ‖dE‖ + 1)) * ‖dE‖ :=
          mul_le_mul_of_nonneg_right ht_le_norm (norm_nonneg _)
      _ = (δ * ‖dE‖) / (2 * ‖dE‖ + 1) := div_mul_eq_mul_div _ _ _
      _ < (δ * (2 * ‖dE‖ + 1)) / (2 * ‖dE‖ + 1) :=
          div_lt_div_of_pos_right hmul (by positivity)
      _ = δ := mul_div_cancel_right₀ δ (by positivity)
  have hfeas' : ProblemFeasible (perfAvgSuccessProbWith 1 h r2) (1 / 3) r' Γ' := by
    rw [problemFeasible_def]
    refine ⟨Real.logb_pos (by norm_num) (by linarith), hΓ'_cov, ?_⟩
    rw [perfAvgSuccessProbWith_eq_card_decoded (by decide : 0 < 3)]
    have hp0' : r' ≤ phaseOneRate 1 (h 0) Γ' := by
      rw [phaseOneRate_def, hq0, hΓ'00]
      exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
    have hp1' : r' ≤ phaseOneRate 1 (h 1) Γ' := by
      rw [phaseOneRate_def, hq1, hΓ'11]
      exact (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
    have hsub : {0, 1} ⊆ Finset.univ.filter fun k : Fin 3 ↦
        r' ≤ phaseOneRate 1 (h k) Γ' ∨ r' ≤ r2 (decodedSet 1 h r' Γ') k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk1
      · simp [hp0']
      · rw [Finset.mem_singleton] at hk1; subst hk1; simp [hp1']
    have hcard : (2 : ℕ) ≤ (Finset.univ.filter fun k : Fin 3 ↦
        r' ≤ phaseOneRate 1 (h k) Γ' ∨ r' ≤ r2 (decodedSet 1 h r' Γ') k).card :=
      (by decide : (2 : ℕ) ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
    have hc : (2 : ℝ) ≤ ((Finset.univ.filter fun k : Fin 3 ↦
        r' ≤ phaseOneRate 1 (h k) Γ' ∨ r' ≤ r2 (decodedSet 1 h r' Γ') k).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hrate_gt : halfDuplexRate r_star < halfDuplexRate r' := by
    rw [halfDuplexRate_def, halfDuplexRate_def, hr_eq]
    exact mul_lt_mul_of_pos_left
      ((Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by linarith)).mpr (by linarith))
      (by norm_num)
  exact ⟨r', Γ', hr'_dist, hΓ'_dist, hfeas', hrate_gt⟩

end Erratum3

end Papers.arxiv_2102_01624

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03451.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2101_03451.CompleteAggregation.CloseSLConvergence
import Papers.arxiv_2101_03451.CompleteAggregation.StuartLandau
import Papers.arxiv_2101_03451.Counterexamples.DelayBounds
import Papers.arxiv_2101_03451.DelayedSphere
import Papers.arxiv_2101_03451.PracticalAggregation.CompleteNetwork
import Papers.arxiv_2101_03451.PracticalAggregation.GeneralNetwork
import Papers.arxiv_2101_03451.PracticalAggregation.PairwiseCalculus
import Papers.arxiv_2101_03451.WellPosedness
import Papers.arxiv_2101_03451.WellPosednessSpecial
import Papers.arxiv_2101_03451.ZeroDelaySplitting

/-!
# Entrywise Matrix Max-Norm Counterexample and Intended-Domain Witnesses on `HS 2`

This module establishes three results on `HS 2` and `RealSphereVec 2` with `N = 3` particles:

1. **`entryMaxNorm_counterexample_at_delay`**: under all standing assumptions of
   `arXiv:2101.03451v1` (`a ≡ 1 > 0` symmetric, skew-Hermitian free-flow matrices `Ω_j`,
   `κ₀ = 1 / 10 > 0`, `κ₁ = 0`, `τ = 1 / 1000 > 0`, constant continuous unit-sphere initial
   history `φ`, and global delayed solution `z`), at `t = τ` (where both `τ ≤ t` and `0 < t`
   hold), the unscaled entrywise max-norm constant `unscaledEntryDelayConst` violates `Lemma L4.7`
   on the off-diagonal pair `(0, 2)`, and the unscaled entrywise free-flow diameter
   `omegaEntryDiam Ω` violates `Lemma L4.8` on `(0, 1)` (whether paired with
   `unscaledEntryDelayConst` or `generalEntryDelayConst`), confirming that the dimension factor `d`
   in `generalEntryDelayConst` and `(d : ℝ) * omegaEntryDiam Ω` is sharp and necessary for `d ≥ 2`.
2. **`intendedDomain_joint_witness_hs2_fin3`**: constructs a non-degenerate complex ensemble on
   `HS 2` with `N = 3` distinct initial unit vectors, heterogeneous positive weights, distinct
   skew-Hermitian free-flow matrices, and nonzero secondary coupling (`κtilde ≠ 0`, `κ₁ ≠ 0`) that
   jointly satisfies all hypotheses and conclusions of `closeSL_completeAggregation`
   (`Theorem T3.2`), `complete_practicalAggregation` (`Theorem T4.1`),
   `general_practicalAggregation_quant`, and `general_practicalAggregation` (`Theorem T4.2`).
3. **`intendedDomain_special_systems_witness`**: constructs non-degenerate intended-domain
   witnesses on `HS 2` and `RealSphereVec 2` with `N = 3` particles instantiating
   `sl_completeAggregation` (`Theorem T3.1`), `zeroDelay_splitting_and_aggregation`
   (`Proposition 2.1`), `delayedLS_completeAggregation` (`Proposition 2.2`), and
   `existsUnique_delayedKuramoto_to_delayedLS` (`Section 2.2`).

## Main declarations

* `entryMaxNorm_counterexample_at_delay`
* `intendedDomain_joint_witness_hs2_fin3`
* `intendedDomain_special_systems_witness`

## Source correspondence

* `arXiv:2101.03451v1`, Section 4.2 (`Lemma L4.7`, `Lemma L4.8`):
  `entryMaxNorm_counterexample_at_delay`.
* `arXiv:2101.03451v1`, Sections 3.2, 4.1, and 4.2 (`Theorem T3.2`, `Theorem T4.1`,
  `Theorem T4.2`): `intendedDomain_joint_witness_hs2_fin3`.
* `arXiv:2101.03451v1`, Sections 2.2, 2.3, and 3.1 (`Proposition 2.1`, `Proposition 2.2`,
  `Theorem T3.1`): `intendedDomain_special_systems_witness`.

## Formalization notes

* For `M ∈ ℂ^{d × d}` under the entrywise max norm `‖M‖_∞ = max_{α, β} |M_{α β}|`,
  `sup_{‖z‖₂ = 1} ‖M z‖₂` can reach `d · ‖M‖_∞` (achieved by `M_{α β} = i c` on
  `z = d^{-1/2} (1, …, 1)`). Consequently, `Lemma L4.7` and `Lemma L4.8` require the dimension
  factor `d` in `generalEntryDelayConst` and `(d : ℝ) * omegaEntryDiam Ω` (or the `ℓ²` operator
  norm `generalOpDelayConst` and `omegaOpDiam Ω`).
-/

public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-! ### 1. Counterexample 2: Omitted Dimension Factor `d` in `entryMaxNorm` at `t = τ` -/

private noncomputable def ce2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ (10 : ℂ) * Complex.I

private lemma ce2Mat_mem_skewAdjoint : ce2Mat ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
  ext α β
  simp [ce2Mat]

private lemma ce2Mat_entryMaxNorm : Matrix.entryMaxNorm (ce2Mat.map norm) = 10 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨by norm_num, fun α β ↦ ?_⟩
    simp only [Matrix.map_apply, ce2Mat, Matrix.of_apply, norm_mul, Complex.norm_ofNat,
      Complex.norm_I, mul_one]
    norm_num
  · have h00 := Matrix.abs_entry_le_entryMaxNorm (ce2Mat.map norm) 0 0
    simpa [ce2Mat] using h00

private noncomputable def ce2Omega : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun j ↦ if j = 0 then ce2Mat else 0

private lemma ce2Omega_mem_skewAdjoint (j : Fin 3) :
    ce2Omega j ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp [ce2Omega]
  split_ifs
  · exact ce2Mat_mem_skewAdjoint
  · exact zero_mem _

private lemma ce2Omega_sup_entryMaxNorm :
    ((Finset.univ.sup
      (fun i : Fin 3 ↦ ‖Matrix.entryMaxNorm ((ce2Omega i).map norm)‖₊) : ℝ≥0) : ℝ) = 10 := by
  have hzero : Matrix.entryMaxNorm ((0 : Matrix (Fin 2) (Fin 2) ℂ).map norm) = 0 := by
    simp
  have hle : Finset.univ.sup
      (fun i : Fin 3 ↦ ‖Matrix.entryMaxNorm ((ce2Omega i).map norm)‖₊) ≤ 10 := by
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [ce2Omega, ce2Mat_entryMaxNorm]
  have hge : (10 : ℝ≥0) ≤ Finset.univ.sup
      (fun i : Fin 3 ↦ ‖Matrix.entryMaxNorm ((ce2Omega i).map norm)‖₊) := by
    have hmem := Finset.le_sup
      (f := fun i : Fin 3 ↦ ‖Matrix.entryMaxNorm ((ce2Omega i).map norm)‖₊)
      (Finset.mem_univ 0)
    simpa [ce2Omega, ce2Mat_entryMaxNorm] using hmem
  exact_mod_cast le_antisymm hle hge

private lemma ce2Omega_entryDiam : omegaEntryDiam ce2Omega = 10 := by
  rw [omegaEntryDiam_def]
  have hzero : Matrix.entryMaxNorm ((0 : Matrix (Fin 2) (Fin 2) ℂ).map norm) = 0 := by
    simp
  have hneg : Matrix.entryMaxNorm ((-ce2Mat).map norm) = 10 := by
    have hfun : (-ce2Mat).map norm = ce2Mat.map norm := by
      ext α β; simp [Matrix.map_apply]
    rw [hfun, ce2Mat_entryMaxNorm]
  have hle : Finset.univ.sup
      (fun p : Fin 3 × Fin 3 ↦
        ‖Matrix.entryMaxNorm (((ce2Omega p.1 - ce2Omega p.2).map norm))‖₊) ≤ 10 := by
    refine Finset.sup_le fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [ce2Omega, ce2Mat_entryMaxNorm, hneg]
  have hge : (10 : ℝ≥0) ≤ Finset.univ.sup
      (fun p : Fin 3 × Fin 3 ↦
        ‖Matrix.entryMaxNorm (((ce2Omega p.1 - ce2Omega p.2).map norm))‖₊) := by
    have hmem := Finset.le_sup
      (f := fun p : Fin 3 × Fin 3 ↦
        ‖Matrix.entryMaxNorm (((ce2Omega p.1 - ce2Omega p.2).map norm))‖₊)
      (Finset.mem_univ (0, 1))
    simpa [ce2Omega, ce2Mat_entryMaxNorm] using hmem
  exact_mod_cast le_antisymm hle hge

private noncomputable def ce2U : HS 2 :=
  hs2Vec (3 / 5 : ℂ) (4 / 5 : ℂ)

private noncomputable def ce2V : HS 2 :=
  ((4 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I) • ce2U

private lemma ce2U_norm : ‖ce2U‖ = 1 := by
  refine norm_hs2Vec_eq_of_sq zero_le_one ?_
  norm_num

private lemma ce2V_norm : ‖ce2V‖ = 1 := by
  dsimp [ce2V]
  rw [norm_smul, ce2U_norm, mul_one, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.mul_im]
  norm_num

private noncomputable def ce2Hist : ℝ → Ensemble 2 3 :=
  fun _ j ↦ match j with
    | 0 => ce2U
    | 1 => ce2V
    | 2 => ce2U

private lemma ce2Hist_norm (j : Fin 3) (s : ℝ) : ‖ce2Hist s j‖ = 1 := by
  fin_cases j <;> simp [ce2Hist, ce2U_norm, ce2V_norm]

private lemma ce2Mat_apply_ce2U :
    ce2Mat.toEuclideanLin ce2U = hs2Vec (14 * Complex.I) (14 * Complex.I) := by
  ext α
  have hmul : (ce2Mat *ᵥ ce2U.ofLp) α =
      ce2Mat α 0 * ce2U 0 + ce2Mat α 1 * ce2U 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (ce2Mat *ᵥ ce2U.ofLp) α = hs2Vec (14 * Complex.I) (14 * Complex.I) α
  rw [hmul]
  fin_cases α <;> simp [ce2Mat, ce2U] <;> ring

private lemma ce2Mat_opNorm_le :
    ‖ce2Mat.toEuclideanLin.toContinuousLinearMap‖ ≤ 20 := by
  have h := opNorm_toEuclideanLin_le_mul_entryMaxNorm ce2Mat
  rw [ce2Mat_entryMaxNorm] at h
  norm_num at h
  exact h

private lemma norm_complex_mul_sub_le' {a₁ b₁ a₂ b₂ : ℂ} {ε₁ ε₂ B₁ B₂ : ℝ}
    (ha₁ : ‖a₁‖ ≤ B₁) (hb₂ : ‖b₂‖ ≤ B₂) (he₁ : ‖a₁ - a₂‖ ≤ ε₁) (he₂ : ‖b₁ - b₂‖ ≤ ε₂) :
    ‖a₁ * b₁ - a₂ * b₂‖ ≤ B₁ * ε₂ + ε₁ * B₂ := by
  have hsplit : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hsplit]
  calc
    ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖
        ≤ ‖a₁ * (b₁ - b₂)‖ + ‖(a₁ - a₂) * b₂‖ := norm_add_le _ _
    _ = ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ B₁ * ε₂ + ε₁ * B₂ :=
        add_le_add (mul_le_mul ha₁ he₂ (norm_nonneg _) ((norm_nonneg _).trans ha₁))
          (mul_le_mul he₁ hb₂ (norm_nonneg _) ((norm_nonneg _).trans he₁))

private lemma ce2_im_tau_ge (z : ℝ → Ensemble 2 3) (τ : ℝ) (hτ_pos : 0 < τ)
    (hz0 : z 0 0 = ce2U)
    (hcont : ContinuousOn (fun s ↦ z s 0) (Set.Icc 0 τ))
    (hderiv : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt (fun r ↦ z r 0)
      (lhsRHS (1 / 10) 0 (fun _ _ ↦ 1) ce2Omega (z s) (z (s - τ)) 0) s)
    (hnorm : ∀ s : ℝ, -τ ≤ s → ∀ j : Fin 3, ‖z s j‖ = 1)
    (hdisp : ∀ s ∈ Set.Icc 0 τ, ‖z s 0 - ce2U‖ ≤ 21 / 1000) :
    19 * τ ≤ (inner ℂ ce2U (z τ 0)).im := by
  let a : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let g : ℝ → ℝ := fun s ↦ (inner ℂ ce2U (z s 0)).im - 19 * s
  have hg_cont : ContinuousOn g (Set.Icc 0 τ) :=
    (Complex.continuous_im.comp_continuousOn (continuousOn_const.inner hcont)).sub
      (continuousOn_const.mul continuousOn_id)
  let L : HS 2 →L[ℝ] ℂ := innerSL ℂ ce2U |>.restrictScalars ℝ
  have hg_deriv : ∀ s ∈ interior (Set.Icc 0 τ), HasDerivAt g
      ((inner ℂ ce2U (lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0)).im - 19) s :=
    fun s hs ↦ by
      have hs' : s ∈ Set.Ioo 0 τ := by simpa [interior_Icc] using hs
      have hinner : HasDerivAt (fun r ↦ inner ℂ ce2U (z r 0))
          (inner ℂ ce2U (lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0)) s :=
        L.hasFDerivAt.comp_hasDerivAt s (hderiv s hs')
      have him_d : HasDerivAt (fun r ↦ (inner ℂ ce2U (z r 0)).im)
          (inner ℂ ce2U (lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0)).im s :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hinner
      have hlin_d : HasDerivAt (fun r : ℝ ↦ 19 * r) 19 s := by
        simpa using (hasDerivAt_id s).const_mul (19 : ℝ)
      exact him_d.sub hlin_d
  have hg_diff : ∀ s ∈ interior (Set.Icc 0 τ),
      DifferentiableWithinAt ℝ g (interior (Set.Icc 0 τ)) s :=
    fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ s ∈ interior (Set.Icc 0 τ), 0 ≤ deriv g s := fun s hs ↦ by
    have hs' : s ∈ Set.Ioo 0 τ := by simpa [interior_Icc] using hs
    rw [(hg_deriv s hs).deriv]
    have hcoup_le : ‖lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0 -
        ce2Mat.toEuclideanLin (z s 0)‖ ≤ 2 / 15 := by
      have hrhs : lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0 -
          ce2Mat.toEuclideanLin (z s 0) =
          (((1 / 10 / 3 : ℝ) : ℂ) • ∑ k ∈ Finset.univ.erase (0 : Fin 3),
            (inner ℂ (z s 0) (z s 0) • z (s - τ) k -
              inner ℂ (z (s - τ) k) (z s 0) • z s 0)) := by
        simp [lhsRHS_apply, ce2Omega, a]
      rw [hrhs, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10 / 3)]
      have hsum_le : ‖∑ k ∈ Finset.univ.erase (0 : Fin 3),
          (inner ℂ (z s 0) (z s 0) • z (s - τ) k -
            inner ℂ (z (s - τ) k) (z s 0) • z s 0)‖ ≤ 4 := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin 3),
            ‖inner ℂ (z s 0) (z s 0) • z (s - τ) k -
              inner ℂ (z (s - τ) k) (z s 0) • z s 0‖ ≤ 2 := fun k _ ↦ by
          have hn0 := hnorm s (by linarith [hs'.1]) 0
          have hnk := hnorm (s - τ) (by linarith [hs'.1]) k
          have h1 : ‖inner ℂ (z s 0) (z s 0) • z (s - τ) k‖ ≤ 1 := by
            rw [norm_smul, hnk, mul_one]
            exact (norm_inner_le_norm _ _).trans (by rw [hn0, mul_one])
          have h2 : ‖inner ℂ (z (s - τ) k) (z s 0) • z s 0‖ ≤ 1 := by
            rw [norm_smul, hn0, mul_one]
            exact (norm_inner_le_norm _ _).trans (by rw [hnk, hn0, mul_one])
          exact (norm_sub_le _ _).trans (by linarith)
        have hsum_two : ∑ _k ∈ Finset.univ.erase (0 : Fin 3), (2 : ℝ) ≤ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 3)), Finset.card_fin]
          norm_num
        exact (Finset.sum_le_sum hterm).trans hsum_two
      linarith
    have hmat_diff : ‖ce2Mat.toEuclideanLin (z s 0) - ce2Mat.toEuclideanLin ce2U‖ ≤
        420 / 1000 := by
      have hlin : ce2Mat.toEuclideanLin (z s 0) - ce2Mat.toEuclideanLin ce2U =
          ce2Mat.toEuclideanLin.toContinuousLinearMap (z s 0 - ce2U) := by
        simp
      rw [hlin]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul ce2Mat_opNorm_le (hdisp s ⟨hs'.1.le, hs'.2.le⟩)
          (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    have htot_diff : ‖lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0 -
        ce2Mat.toEuclideanLin ce2U‖ ≤ 3 / 5 := by
      have hsplit : lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0 -
          ce2Mat.toEuclideanLin ce2U =
          (lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0 -
            ce2Mat.toEuclideanLin (z s 0)) +
          (ce2Mat.toEuclideanLin (z s 0) - ce2Mat.toEuclideanLin ce2U) := by abel
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have him_u : (inner ℂ ce2U (ce2Mat.toEuclideanLin ce2U)).im = 98 / 5 := by
      rw [ce2Mat_apply_ce2U, ce2U, inner_hs2Vec]
      simp only [map_div₀, map_ofNat]
      norm_num
    have him_err : |(inner ℂ ce2U (lhsRHS (1 / 10) 0 a ce2Omega (z s) (z (s - τ)) 0)).im -
        (inner ℂ ce2U (ce2Mat.toEuclideanLin ce2U)).im| ≤ 3 / 5 := by
      rw [← Complex.sub_im, ← inner_sub_right]
      exact (Complex.abs_im_le_norm _).trans
        ((norm_inner_le_norm _ _).trans (by rw [ce2U_norm, one_mul]; exact htot_diff))
    linarith [(abs_le.mp him_err).1]
  have h0_le : g 0 ≤ g τ :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hg_cont hg_diff hg_nonneg
      ⟨le_rfl, hτ_pos.le⟩ ⟨hτ_pos.le, le_rfl⟩ hτ_pos.le
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hz0, inner_self_eq_norm_sq_to_K, ce2U_norm]
    simp
  rw [hg0] at h0_le
  dsimp [g] at h0_le
  linarith

/-- On `HS 2` with `N = 3`, symmetric positive weights `a ≡ 1`, `κ₀ = 1 / 10`, `κ₁ = 0`, and
`τ = 1 / 1000`, there exist skew-Hermitian free-flow matrices `Ω`, a constant unit-sphere initial
history `φ`, and a global solution `z` to the delayed LHS system such that at `t = τ` (satisfying
both `τ ≤ t` and `0 < t`):
1. `‖pairDeficit z 0 2 τ - delayedPairDeficit z τ 0 2 τ‖` strictly exceeds
   `τ * unscaledEntryDelayConst (1 / 10) 0 a Ω` (`Lemma L4.7` fails without the factor `d`);
2. `deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) τ` strictly exceeds the `Lemma L4.8` upper bound
   when `(d : ℝ) * omegaEntryDiam Ω` is replaced by unscaled `omegaEntryDiam Ω`, for every delay
   constant `C3` with `0 ≤ C3 ≤ generalEntryDelayConst (1 / 10) 0 a Ω` (covering both
   `unscaledEntryDelayConst` and `generalEntryDelayConst`). -/
theorem entryMaxNorm_counterexample_at_delay :
    ∃ (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (φ z : ℝ → Ensemble 2 3),
      let a : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
      let τ : ℝ := 1 / 1000
      (∀ j : Fin 3, Ω j ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ContinuousOn φ (Set.Icc (-τ) 0) ∧
      (∀ j : Fin 3, ∀ r ∈ Set.Icc (-τ) 0, ‖φ r j‖ = 1) ∧
      IsGlobalLHSSol (1 / 10) 0 a Ω φ τ z ∧
      ¬ (‖pairDeficit z 0 2 τ - delayedPairDeficit z τ 0 2 τ‖ ≤
          τ * unscaledEntryDelayConst (1 / 10) 0 a Ω) ∧
      HasDerivAt (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2)
        (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) τ) τ ∧
      ∀ C3 : ℝ, 0 ≤ C3 → C3 ≤ generalEntryDelayConst (1 / 10) 0 a Ω →
        ¬ (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) τ ≤
            2 * ‖pairDeficit z 0 1 τ‖ * omegaEntryDiam Ω +
            (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
              |a 0 k - a 1 k| * (‖pairDeficit z k 0 τ‖ + ‖pairDeficit z k 1 τ‖ + 2 * τ * C3) *
                ‖pairDeficit z 0 1 τ‖ +
            (4 * C3 * |(0 : ℝ)| * τ / 3) * (a 0 0 + a 1 1) * ‖pairDeficit z 0 1 τ‖ -
            (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3, (a 0 k + a 1 k) * ‖pairDeficit z 0 1 τ‖ ^ 2 +
            (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
              (a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
               a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3)) * ‖pairDeficit z 0 1 τ‖ ^ 2 +
            (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * ‖pairDeficit z 0 1 τ‖ +
            (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) *
              (‖pairDeficit z 0 1 τ‖ ^ 2 + ‖pairDeficit z 0 1 τ‖) +
            (4 * |(0 : ℝ)| / 3) * ∑ k : Fin 3,
              ‖pairDeficit z 0 1 τ‖ *
                (a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
                 a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3))) := by
  let a : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let τ : ℝ := 1 / 1000
  have hτ_pos : 0 < τ := by dsimp [τ]; norm_num
  have ha_nn : ∀ i j : Fin 3, 0 ≤ a i j := fun _ _ ↦ zero_le_one
  have hφ_cont : ContinuousOn ce2Hist (Set.Icc (-τ) 0) := continuous_const.continuousOn
  have hφ_norm : ∀ j : Fin 3, ∀ r ∈ Set.Icc (-τ) 0, ‖ce2Hist r j‖ = 1 :=
    fun j r _ ↦ ce2Hist_norm j r
  obtain ⟨z, hz, -⟩ := existsUnique_isGlobalLHSSol (1 / 10) 0 a ce2Omega
    ce2Omega_mem_skewAdjoint ce2Hist hτ_pos hφ_cont
  have hz_iff := (isGlobalLHSSol_iff (1 / 10) 0 a ce2Omega ce2Hist τ z).mp hz
  have hz0 : ∀ j : Fin 3, z 0 j = ce2Hist 0 j := fun j ↦ by
    rw [hz_iff.1 0 ⟨by linarith, le_rfl⟩]
  have hmax1 : Matrix.entryMaxNorm (Matrix.of a) = 1 := by
    refine le_antisymm ((Matrix.entryMaxNorm_le_iff _).mpr ⟨zero_le_one, fun _ _ ↦ by norm_num⟩) ?_
    simpa [a] using Matrix.abs_entry_le_entryMaxNorm (Matrix.of a) 0 0
  have hC_unscaled : unscaledEntryDelayConst (1 / 10) 0 a ce2Omega = 152 / 15 := by
    rw [unscaledEntryDelayConst_def, ce2Omega_sup_entryMaxNorm, hmax1]
    norm_num
  have hC_entry : generalEntryDelayConst (1 / 10) 0 a ce2Omega = 302 / 15 := by
    rw [generalEntryDelayConst_def, ce2Omega_sup_entryMaxNorm, hmax1]
    norm_num
  have hC_op_le : generalOpDelayConst (1 / 10) 0 a ce2Omega ≤ 21 :=
    (generalOpDelayConst_le_generalEntryDelayConst (1 / 10) 0 a ce2Omega).trans
      (by rw [hC_entry]; norm_num)
  have hz_norm_ge : ∀ s : ℝ, -τ ≤ s → ∀ j : Fin 3, ‖z s j‖ = 1 := fun s hs j ↦ by
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [hz_iff.1 s ⟨hs, hs0⟩]; exact ce2Hist_norm j s
    · exact norm_eq_one_of_isGlobalLHSSol (1 / 10) 0 a ce2Omega ce2Omega_mem_skewAdjoint
        ce2Hist τ hτ_pos.le hφ_norm hz j s hs0.le
  have hz_disp : ∀ s ∈ Set.Icc 0 τ, ∀ j : Fin 3, ‖z s j - ce2Hist 0 j‖ ≤ 21 / 1000 :=
    fun s hs j ↦ by
      rw [← hz0 j]
      have h1 := norm_sub_le_mul_generalOpDelayConst (1 / 10) 0 a ha_nn ce2Omega
        ce2Omega_mem_skewAdjoint ce2Hist τ hτ_pos.le (by norm_num) hφ_norm hz j le_rfl hs.1
      rw [sub_zero] at h1
      exact h1.trans ((mul_le_mul hs.2 hC_op_le
        (generalOpDelayConst_nonneg (1 / 10) 0 (by decide) a ce2Omega (by norm_num))
        hτ_pos.le).trans (by dsimp [τ]; norm_num))
  have him_tau : 19 / 1000 ≤ (inner ℂ ce2U (z τ 0)).im := by
    have h := ce2_im_tau_ge z τ hτ_pos (hz0 0)
      ((hz_iff.2.1 0).mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))))
      (fun s hs ↦ hz_iff.2.2 0 s hs.1) hz_norm_ge
      (fun s hs ↦ hz_disp s hs 0)
    dsimp [τ] at h
    linarith
  -- Conclude refutation of unscaled Lemma L4.7 on off-diagonal pair (0, 2) at t = τ
  have hrefute_L47 : ¬ (‖pairDeficit z 0 2 τ - delayedPairDeficit z τ 0 2 τ‖ ≤
      τ * unscaledEntryDelayConst (1 / 10) 0 a ce2Omega) := by
    have hdiff_eq : pairDeficit z 0 2 τ - delayedPairDeficit z τ 0 2 τ =
        -inner ℂ (z τ 0 - ce2U) (z τ 2) := by
      rw [pairDeficit_def, delayedPairDeficit_def, sub_self, hz0 0,
        show ce2Hist 0 0 = ce2U from rfl, inner_sub_left]
      ring
    have hu_lower : 19 / 1000 ≤ ‖inner ℂ (z τ 0 - ce2U) ce2U‖ := by
      have hconj : inner ℂ (z τ 0 - ce2U) ce2U =
          starRingEnd ℂ (inner ℂ ce2U (z τ 0) - 1) := by
        rw [inner_sub_left, inner_self_eq_norm_sq_to_K, ce2U_norm]
        simp [inner_conj_symm]
      rw [hconj, Complex.norm_conj]
      exact him_tau.trans (by
        simpa [Complex.sub_im] using (le_abs_self _).trans
          (Complex.abs_im_le_norm (inner ℂ ce2U (z τ 0) - 1)))
    have hpert2 : ‖inner ℂ (z τ 0 - ce2U) (z τ 2 - ce2U)‖ ≤ (21 / 1000) * (21 / 1000) := by
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul (hz_disp τ ⟨hτ_pos.le, le_rfl⟩ 0) (hz_disp τ ⟨hτ_pos.le, le_rfl⟩ 2)
        (norm_nonneg _) (by norm_num)
    have hsplit2 : inner ℂ (z τ 0 - ce2U) ce2U =
        inner ℂ (z τ 0 - ce2U) (z τ 2) - inner ℂ (z τ 0 - ce2U) (z τ 2 - ce2U) := by
      rw [← inner_sub_right]; congr 1; abel
    have hsub_le := norm_sub_le (inner ℂ (z τ 0 - ce2U) (z τ 2))
      (inner ℂ (z τ 0 - ce2U) (z τ 2 - ce2U))
    rw [← hsplit2] at hsub_le
    have hlow : 18 / 1000 ≤ ‖pairDeficit z 0 2 τ - delayedPairDeficit z τ 0 2 τ‖ := by
      rw [hdiff_eq, norm_neg]
      linarith
    rw [hC_unscaled]
    dsimp [τ]
    linarith
  -- Step 2: Refute unscaled Lemma L4.8 on pair (0, 1) at t = τ
  have hd_01 := general_norm_sq_pairDeficit_hasDerivAt (1 / 10) 0 a ce2Omega
    ce2Omega_mem_skewAdjoint ce2Hist τ hτ_pos.le hφ_norm hz 0 1 hτ_pos
  have hL_le_two : ∀ p q : Fin 3, ‖pairDeficit z p q τ‖ ≤ 2 := fun p q ↦ by
    rw [pairDeficit_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have h1 : ‖inner ℂ (z τ p) (z τ q)‖ ≤ 1 :=
      (norm_inner_le_norm (z τ p) (z τ q)).trans
        (by rw [hz_norm_ge τ (by linarith) p, hz_norm_ge τ (by linarith) q, mul_one])
    linarith
  have hLd_le_two : ∀ p q : Fin 3, ‖delayedPairDeficit z τ p q τ‖ ≤ 2 := fun p q ↦ by
    rw [delayedPairDeficit_def]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have h1 : ‖inner ℂ (z (τ - τ) p) (z τ q)‖ ≤ 1 :=
      (norm_inner_le_norm (z (τ - τ) p) (z τ q)).trans
        (by rw [hz_norm_ge (τ - τ) (by linarith) p, hz_norm_ge τ (by linarith) q, mul_one])
    linarith
  have hL10_0_eq : 1 - inner ℂ ce2V ce2U = (1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I := by
    dsimp [ce2V]
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, ce2U_norm]
    simp only [map_sub, map_div₀, map_mul, map_ofNat, Complex.conj_I]
    norm_num
    ring
  have hL10_err : ‖pairDeficit z 1 0 τ - ((1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I)‖ ≤
      42 / 1000 := by
    rw [← hL10_0_eq, pairDeficit_def]
    have hsub : (1 - inner ℂ (z τ 1) (z τ 0)) - (1 - inner ℂ ce2V ce2U) =
        -(inner ℂ (z τ 1 - ce2V) (z τ 0) + inner ℂ ce2V (z τ 0 - ce2U)) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsub, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖inner ℂ (z τ 1 - ce2V) (z τ 0)‖ ≤ 21 / 1000 :=
      (norm_inner_le_norm _ _).trans
        (by rw [hz_norm_ge τ (by linarith) 0, mul_one]; exact hz_disp τ ⟨hτ_pos.le, le_rfl⟩ 1)
    have h2 : ‖inner ℂ ce2V (z τ 0 - ce2U)‖ ≤ 21 / 1000 :=
      (norm_inner_le_norm _ _).trans
        (by rw [ce2V_norm, one_mul]; exact hz_disp τ ⟨hτ_pos.le, le_rfl⟩ 0)
    linarith
  have hL10_0_norm : ‖(1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I‖ ≤ 7 / 10 := by
    have hsq : ‖(1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I‖ ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.sub_im, Complex.mul_im]
      norm_num
    nlinarith [norm_nonneg ((1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I)]
  have hL10_hi : ‖pairDeficit z 1 0 τ‖ ≤ 3 / 4 := by
    have htri := norm_sub_norm_le (pairDeficit z 1 0 τ) ((1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I)
    have h1 : ‖pairDeficit z 1 0 τ‖ - ‖(1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I‖ ≤ 42 / 1000 :=
      htri.trans hL10_err
    linarith
  have hL01_hi : ‖pairDeficit z 0 1 τ‖ ≤ 3 / 4 := by
    have hconj : pairDeficit z 0 1 τ = starRingEnd ℂ (pairDeficit z 1 0 τ) := by
      rw [pairDeficit_def, pairDeficit_def, map_sub, map_one, inner_conj_symm]
    rw [hconj, Complex.norm_conj]
    exact hL10_hi
  have hinner_M0_uv : inner ℂ (ce2Mat.toEuclideanLin ce2U) ce2V =
      (-294 / 25 : ℂ) - (392 / 25 : ℂ) * Complex.I := by
    dsimp [ce2V]
    rw [inner_smul_right, ce2Mat_apply_ce2U, ce2U, inner_hs2Vec]
    simp only [map_mul, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hinner_M0_err :
      ‖inner ℂ ((ce2Omega 0 - ce2Omega 1).toEuclideanLin (z τ 0)) (z τ 1) -
        ((-294 / 25 : ℂ) - (392 / 25 : ℂ) * Complex.I)‖ ≤ 840 / 1000 := by
    have hdiff_mat : ce2Omega 0 - ce2Omega 1 = ce2Mat := by simp [ce2Omega]
    rw [hdiff_mat, ← hinner_M0_uv]
    have hsplit : inner ℂ (ce2Mat.toEuclideanLin (z τ 0)) (z τ 1) -
        inner ℂ (ce2Mat.toEuclideanLin ce2U) ce2V =
        inner ℂ (ce2Mat.toEuclideanLin (z τ 0)) (z τ 1 - ce2V) +
        inner ℂ (ce2Mat.toEuclideanLin (z τ 0) - ce2Mat.toEuclideanLin ce2U) ce2V := by
      rw [inner_sub_right, inner_sub_left]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hM_norm : ‖ce2Mat.toEuclideanLin (z τ 0)‖ ≤ 20 := by
      change ‖ce2Mat.toEuclideanLin.toContinuousLinearMap (z τ 0)‖ ≤ 20
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by rw [hz_norm_ge τ (by linarith) 0, mul_one]; exact ce2Mat_opNorm_le)
    have h1 : ‖inner ℂ (ce2Mat.toEuclideanLin (z τ 0)) (z τ 1 - ce2V)‖ ≤ 420 / 1000 :=
      (norm_inner_le_norm _ _).trans
        ((mul_le_mul hM_norm (hz_disp τ ⟨hτ_pos.le, le_rfl⟩ 1) (norm_nonneg _)
          (by norm_num)).trans_eq (by norm_num))
    have h2 : ‖inner ℂ (ce2Mat.toEuclideanLin (z τ 0) - ce2Mat.toEuclideanLin ce2U) ce2V‖ ≤
        420 / 1000 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [ce2V_norm, mul_one]
      have hlin : ce2Mat.toEuclideanLin (z τ 0) - ce2Mat.toEuclideanLin ce2U =
          ce2Mat.toEuclideanLin.toContinuousLinearMap (z τ 0 - ce2Hist 0 0) := by
        simp [ce2Hist]
      rw [hlin]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul ce2Mat_opNorm_le (hz_disp τ ⟨hτ_pos.le, le_rfl⟩ 0) (norm_nonneg _)
          (by norm_num)).trans_eq (by norm_num))
    linarith
  have homega_term_lo : 483 / 25 ≤
      -2 * (pairDeficit z 1 0 τ *
        inner ℂ ((ce2Omega 0 - ce2Omega 1).toEuclideanLin (z τ 0)) (z τ 1)).re := by
    have hprod_0 : (((1 / 5 : ℂ) - (3 / 5 : ℂ) * Complex.I) *
        ((-294 / 25 : ℂ) - (392 / 25 : ℂ) * Complex.I)).re = -294 / 25 := by
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
      norm_num
    have hb2 : ‖(-294 / 25 : ℂ) - (392 / 25 : ℂ) * Complex.I‖ ≤ 28 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one]
      norm_num
    have hprod_err := norm_complex_mul_sub_le' (hL10_hi.trans (by norm_num : (3 / 4 : ℝ) ≤ 1)) hb2
      hL10_err hinner_M0_err
    have hre_diff : |(pairDeficit z 1 0 τ *
          inner ℂ ((ce2Omega 0 - ce2Omega 1).toEuclideanLin (z τ 0)) (z τ 1)).re -
        (-294 / 25)| ≤ 21 / 10 := by
      rw [← hprod_0, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hprod_err.trans (by norm_num))
    linarith [(abs_le.mp hre_diff).2]
  have hderiv_lo : 17 ≤ deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) τ := by
    rw [hd_01.deriv]
    have hLsq_le_one : ‖pairDeficit z 0 1 τ‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (pairDeficit z 0 1 τ), hL01_hi]
    have hsum1_bd : (2 * (1 / 10 : ℝ) / ((3 : ℕ) : ℝ)) * ∑ k : Fin 3,
        ((a 0 k + a 1 k - a 0 k * starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
            a 1 k * delayedPairDeficit z τ k 1 τ) *
          ((‖pairDeficit z 0 1 τ‖ ^ 2 : ℝ) : ℂ) +
          (a 0 k - a 1 k) * (starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
            delayedPairDeficit z τ k 1 τ) * pairDeficit z 1 0 τ).re ≤ 6 / 5 := by
      rw [← Complex.re_sum]
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]
      refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)).trans ?_
      have hsum_norm : ‖∑ k : Fin 3,
          ((a 0 k + a 1 k - a 0 k * starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
              a 1 k * delayedPairDeficit z τ k 1 τ) *
            ((‖pairDeficit z 0 1 τ‖ ^ 2 : ℝ) : ℂ) +
            (a 0 k - a 1 k) * (starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
              delayedPairDeficit z τ k 1 τ) * pairDeficit z 1 0 τ)‖ ≤ 18 := by
        refine (norm_sum_le _ _).trans ?_
        have hk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
            ‖(a 0 k + a 1 k - a 0 k * starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
                a 1 k * delayedPairDeficit z τ k 1 τ) *
              ((‖pairDeficit z 0 1 τ‖ ^ 2 : ℝ) : ℂ) +
              (a 0 k - a 1 k) * (starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
                delayedPairDeficit z τ k 1 τ) * pairDeficit z 1 0 τ‖ ≤ 6 := fun k _ ↦ by
          dsimp [a]
          simp only [one_mul, sub_self, zero_mul, add_zero]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          have hw : ‖(1 + 1 : ℂ) - starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
              delayedPairDeficit z τ k 1 τ‖ ≤ 6 := by
            refine (norm_sub_le _ _).trans ?_
            refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
            rw [Complex.norm_conj]
            have h11 : ‖(1 + 1 : ℂ)‖ = 2 := by norm_num
            linarith [hLd_le_two k 0, hLd_le_two k 1, h11]
          nlinarith [norm_nonneg ((1 + 1 : ℂ) - starRingEnd ℂ (delayedPairDeficit z τ k 0 τ) -
            delayedPairDeficit z τ k 1 τ)]
        exact (Finset.sum_le_sum hk).trans (by norm_num)
      linarith
    have hdiag_bd : -((2 * (1 / 10 : ℝ) / ((3 : ℕ) : ℝ)) *
        ((a 0 0 + a 1 1 - a 0 0 * starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
            a 1 1 * delayedPairDeficit z τ 1 1 τ) *
          ((‖pairDeficit z 0 1 τ‖ ^ 2 : ℝ) : ℂ) +
          (a 1 1 * delayedPairDeficit z τ 1 1 τ - a 0 0 * delayedPairDeficit z τ 0 1 τ +
            a 0 0 * starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
            a 1 1 * starRingEnd ℂ (delayedPairDeficit z τ 1 0 τ)) *
          pairDeficit z 1 0 τ).re) ≤ 14 / 15 := by
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]
      have habs : |((a 0 0 + a 1 1 - a 0 0 * starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
            a 1 1 * delayedPairDeficit z τ 1 1 τ) *
          ((‖pairDeficit z 0 1 τ‖ ^ 2 : ℝ) : ℂ) +
          (a 1 1 * delayedPairDeficit z τ 1 1 τ - a 0 0 * delayedPairDeficit z τ 0 1 τ +
            a 0 0 * starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
            a 1 1 * starRingEnd ℂ (delayedPairDeficit z τ 1 0 τ)) *
          pairDeficit z 1 0 τ).re| ≤ 14 := by
        refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
        dsimp [a]
        simp only [one_mul]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        have hw1 : ‖(1 + 1 : ℂ) - starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
            delayedPairDeficit z τ 1 1 τ‖ ≤ 6 := by
          refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
          rw [Complex.norm_conj]
          have h11 : ‖(1 + 1 : ℂ)‖ = 2 := by norm_num
          linarith [hLd_le_two 0 0, hLd_le_two 1 1, h11]
        have hw2 : ‖delayedPairDeficit z τ 1 1 τ - delayedPairDeficit z τ 0 1 τ +
            starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
            starRingEnd ℂ (delayedPairDeficit z τ 1 0 τ)‖ ≤ 8 := by
          refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
          refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
          rw [Complex.norm_conj, Complex.norm_conj]
          linarith [hLd_le_two 1 1, hLd_le_two 0 1, hLd_le_two 0 0, hLd_le_two 1 0]
        have hL10_one : ‖pairDeficit z 1 0 τ‖ ≤ 1 := hL10_hi.trans (by norm_num)
        nlinarith [norm_nonneg ((1 + 1 : ℂ) - starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
          delayedPairDeficit z τ 1 1 τ), norm_nonneg (delayedPairDeficit z τ 1 1 τ -
          delayedPairDeficit z τ 0 1 τ + starRingEnd ℂ (delayedPairDeficit z τ 0 0 τ) -
          starRingEnd ℂ (delayedPairDeficit z τ 1 0 τ))]
      linarith [(abs_le.mp habs).1]
    change 17 ≤ _
    have h4z : 4 * (0 : ℝ) / ((3 : ℕ) : ℝ) = 0 := by norm_num
    rw [h4z, zero_mul, add_zero, zero_mul, zero_mul, sub_zero]
    have hfin : ∀ y0 y1 y2 : ℝ, 483 / 25 ≤ y0 → y1 ≤ 6 / 5 → -y2 ≤ 14 / 15 → 17 ≤ y0 - y1 + y2 :=
      fun _ _ _ hy0 hy1 hy2 ↦ by linarith
    exact hfin _ _ _ homega_term_lo hsum1_bd hdiag_bd
  refine ⟨ce2Omega, ce2Hist, z, ce2Omega_mem_skewAdjoint, hφ_cont, hφ_norm, hz, hrefute_L47,
    hd_01.deriv ▸ hd_01, fun C3 hC3_nn hC3_le hle ↦ ?_⟩
  rw [hC_entry] at hC3_le
  have hτC3 : τ * C3 ≤ 1 / 10 := by dsimp [τ]; linarith
  have hLsq_le_one : ‖pairDeficit z 0 1 τ‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (pairDeficit z 0 1 τ), hL01_hi]
  have hsum_pos : (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
      (a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
       a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3)) * ‖pairDeficit z 0 1 τ‖ ^ 2 ≤ 1 := by
    have hcoeff : (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
        (a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
         a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3)) * ‖pairDeficit z 0 1 τ‖ ^ 2 ≤
        (2 * (1 / 10 : ℝ) / 3) * ∑ _k : Fin 3, (5 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
      have hk : a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
          a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3) ≤ 5 := by
        change 1 * (‖pairDeficit z k 0 τ‖ + τ * C3) + 1 * (‖pairDeficit z k 1 τ‖ + τ * C3) ≤ 5
        rw [one_mul, one_mul]
        have hk0 : ‖pairDeficit z k 0 τ‖ + τ * C3 ≤ 5 / 2 :=
          (add_le_add (hL_le_two k 0) hτC3).trans (by norm_num)
        have hk1 : ‖pairDeficit z k 1 τ‖ + τ * C3 ≤ 5 / 2 :=
          (add_le_add (hL_le_two k 1) hτC3).trans (by norm_num)
        exact (add_le_add hk0 hk1).trans (by norm_num)
      nlinarith [sq_nonneg ‖pairDeficit z 0 1 τ‖]
    exact hcoeff.trans (by norm_num)
  have hneg_sum : 0 ≤ (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
      (a 0 k + a 1 k) * ‖pairDeficit z 0 1 τ‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by dsimp [a]; norm_num) (sq_nonneg _))
  rw [ce2Omega_entryDiam] at hle
  have h1 : 2 * ‖pairDeficit z 0 1 τ‖ * 10 ≤ 15 := by linarith only [hL01_hi]
  have h3 : (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * ‖pairDeficit z 0 1 τ‖ ≤
      1 / 10 := by
    have h1' : (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * ‖pairDeficit z 0 1 τ‖ ≤
        (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * 1 :=
      mul_le_mul_of_nonneg_left (hL01_hi.trans (by norm_num))
        (by dsimp [a]; positivity)
    have h2' : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 10 →
        (2 * x * (1 / 10 : ℝ) / 3) * (1 + 1) * 1 ≤ 1 / 10 := fun x hx0 hx1 ↦ by linarith
    have hrew : (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * 1 =
        (2 * (τ * C3) * (1 / 10 : ℝ) / 3) * (1 + 1) * 1 := by
      dsimp [a]; ring
    exact h1'.trans (hrew ▸ h2' (τ * C3) (mul_nonneg hτ_pos.le hC3_nn) hτC3)
  have h4 : (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) *
      (‖pairDeficit z 0 1 τ‖ ^ 2 + ‖pairDeficit z 0 1 τ‖) ≤ 1 / 10 := by
    have h1' : (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) *
          (‖pairDeficit z 0 1 τ‖ ^ 2 + ‖pairDeficit z 0 1 τ‖) ≤
        (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp [a]; positivity)
    have h2' : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 10 →
        (2 * x * (1 / 10 : ℝ) / 3) * (1 + 1) * 2 ≤ 1 / 10 := fun x hx0 hx1 ↦ by linarith
    have hrew : (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * 2 =
        (2 * (τ * C3) * (1 / 10 : ℝ) / 3) * (1 + 1) * 2 := by
      dsimp [a]; ring
    exact h1'.trans (hrew ▸ h2' (τ * C3) (mul_nonneg hτ_pos.le hC3_nn) hτC3)
  simp only [abs_zero, mul_zero, zero_div, zero_mul, add_zero] at hle
  have hle' : deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) τ ≤
      2 * ‖pairDeficit z 0 1 τ‖ * 10 -
        (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3, (a 0 k + a 1 k) * ‖pairDeficit z 0 1 τ‖ ^ 2 +
        (2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
          (a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
           a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3)) * ‖pairDeficit z 0 1 τ‖ ^ 2 +
        (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * ‖pairDeficit z 0 1 τ‖ +
        (2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) *
          (‖pairDeficit z 0 1 τ‖ ^ 2 + ‖pairDeficit z 0 1 τ‖) := by
    dsimp [a, τ]
    simpa only [sub_self, abs_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] using hle
  have hbound_le : ∀ x0 x1 x2 x3 x4 x5 : ℝ,
      17 ≤ x0 → x0 ≤ x1 - x2 + x3 + x4 + x5 →
      x1 ≤ 15 → 0 ≤ x2 → x3 ≤ 1 → x4 ≤ 1 / 10 → x5 ≤ 1 / 10 → False :=
    fun _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 ↦ by linarith
  exact hbound_le (deriv (fun s ↦ ‖pairDeficit z 0 1 s‖ ^ 2) τ)
    (2 * ‖pairDeficit z 0 1 τ‖ * 10)
    ((2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3, (a 0 k + a 1 k) * ‖pairDeficit z 0 1 τ‖ ^ 2)
    ((2 * (1 / 10 : ℝ) / 3) * ∑ k : Fin 3,
      (a 0 k * (‖pairDeficit z k 0 τ‖ + τ * C3) +
       a 1 k * (‖pairDeficit z k 1 τ‖ + τ * C3)) * ‖pairDeficit z 0 1 τ‖ ^ 2)
    ((2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) * ‖pairDeficit z 0 1 τ‖)
    ((2 * C3 * (1 / 10 : ℝ) * τ / 3) * (a 0 0 + a 1 1) *
      (‖pairDeficit z 0 1 τ‖ ^ 2 + ‖pairDeficit z 0 1 τ‖))
    hderiv_lo hle' h1 hneg_sum hsum_pos h3 h4

/-! ### 2. Non-Degenerate Intended-Domain Joint Witness for `T3.2`, `T4.1`, and `T4.2` -/

private noncomputable def witnessZ0 : Ensemble 2 3 :=
  fun j ↦ match j with
    | 0 => hs2Vec 1 0
    | 1 => hs2Vec (1599 / 1601 : ℂ) ((80 / 1601 : ℂ) * Complex.I)
    | 2 => hs2Vec (1599 / 1601 : ℂ) (-(80 / 1601 : ℂ) * Complex.I)

private lemma witnessZ0_norm (j : Fin 3) : ‖witnessZ0 j‖ = 1 := by
  fin_cases j
  · refine norm_hs2Vec_eq_of_sq zero_le_one ?_; norm_num
  · refine norm_hs2Vec_eq_of_sq zero_le_one ?_
    rw [norm_mul, Complex.norm_I, mul_one]; norm_num
  · refine norm_hs2Vec_eq_of_sq zero_le_one ?_
    have h2 : ‖-(80 / 1601 : ℂ) * Complex.I‖ = 80 / 1601 := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]; norm_num
    rw [h2]; norm_num

private lemma witnessZ0_pair_dist_le (i j : Fin 3) : ‖witnessZ0 i - witnessZ0 j‖ ≤ 17 / 160 := by
  have h1 : (‖((1 : ℂ) - 1599 / 1601)‖ ^ 2 + ‖(0 : ℂ) - (80 / 1601 : ℂ) * Complex.I‖ ^ 2 : ℝ) ≤
      (17 / 160 : ℝ) ^ 2 := by
    have ha : (1 : ℂ) - 1599 / 1601 = (2 / 1601 : ℂ) := by norm_num
    have hb : (0 : ℂ) - (80 / 1601 : ℂ) * Complex.I = (-(80 / 1601) : ℂ) * Complex.I := by ring
    rw [ha, hb, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have h2 : (‖((1599 / 1601 : ℂ) - 1599 / 1601)‖ ^ 2 +
      ‖(80 / 1601 : ℂ) * Complex.I - -(80 / 1601 : ℂ) * Complex.I‖ ^ 2 : ℝ) ≤
      (17 / 160 : ℝ) ^ 2 := by
    have hb : (80 / 1601 : ℂ) * Complex.I - -(80 / 1601 : ℂ) * Complex.I =
        (160 / 1601 : ℂ) * Complex.I := by ring
    rw [sub_self, norm_zero, hb, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hsq : ‖witnessZ0 i - witnessZ0 j‖ ^ 2 ≤ (17 / 160 : ℝ) ^ 2 := by
    fin_cases i <;> fin_cases j <;> simp only [witnessZ0, hs2Vec_sub, norm_sq_hs2Vec]
    · simp; norm_num
    · exact h1
    · have hc :
          (0 : ℂ) - -(80 / 1601 : ℂ) * Complex.I = -((0 : ℂ) - (80 / 1601 : ℂ) * Complex.I) := by
        ring
      rw [hc, norm_neg]; exact h1
    · rw [← norm_neg ((1599 / 1601 : ℂ) - 1), neg_sub,
        ← norm_neg ((80 / 1601 : ℂ) * Complex.I - 0), neg_sub]
      exact h1
    · simp; norm_num
    · exact h2
    · rw [← norm_neg ((1599 / 1601 : ℂ) - 1), neg_sub]
      have hc : (-(80 / 1601 : ℂ) * Complex.I - 0) = (0 : ℂ) - (80 / 1601 : ℂ) * Complex.I := by
        ring
      rw [hc]; exact h1
    · rw [← norm_neg (-(80 / 1601 : ℂ) * Complex.I - (80 / 1601 : ℂ) * Complex.I), neg_sub]
      exact h2
    · simp; norm_num
  nlinarith [norm_nonneg (witnessZ0 i - witnessZ0 j)]

private lemma witnessZ0_pair_dist_lt (i j : Fin 3) : ‖witnessZ0 i - witnessZ0 j‖ < 1 / 8 :=
  (witnessZ0_pair_dist_le i j).trans_lt (by norm_num)

private lemma witnessZ0_diam_lt :
    ensembleDiam (by decide : 0 < 3) witnessZ0 < 1 / 8 :=
  ensembleDiam_lt (by decide : 0 < 3) witnessZ0_pair_dist_lt

private lemma witnessZ0_pairDeficit_lt :
    ensemblePairDeficit (by decide : 0 < 3) (fun _ ↦ witnessZ0) 0 < 1 / 8 := by
  refine (ensemblePairDeficit_le (by decide : 0 < 3) fun i j ↦ ?_).trans_lt
    (by norm_num : (17 / 160 : ℝ) < 1 / 8)
  have h1 : pairDeficit (fun _ ↦ witnessZ0) i j 0 =
      inner ℂ (witnessZ0 i) (witnessZ0 i - witnessZ0 j) := by
    rw [pairDeficit_def, inner_sub_right, inner_self_eq_norm_sq_to_K, witnessZ0_norm i]
    simp
  rw [h1]
  exact (norm_inner_le_norm _ _).trans
    (by rw [witnessZ0_norm i, one_mul]; exact witnessZ0_pair_dist_le i j)

private noncomputable def witnessWeights (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 0 then 1 else 2

/-- Genuine non-degenerate complex ensemble witness on `HS 2` with `N = 3` distinct initial unit
vectors (`z0 0 ≠ z0 1`, non-real coordinates), heterogeneous positive weights `a` (`a 0 0 ≠ a 1 0`),
distinct skew-Hermitian free-flow matrices `Ω` (`Ω 0 ≠ Ω 1`), and nonzero secondary coupling
(`κtilde = 1 / 64 ≠ 0`, `κ₁ ≠ 0`), jointly instantiating and verifying all hypotheses and
conclusions of `closeSL_completeAggregation` (`Theorem T3.2`), `complete_practicalAggregation`
(`Theorem T4.1`), `general_practicalAggregation_quant`, and `general_practicalAggregation`
(`Theorem T4.2`). -/
theorem intendedDomain_joint_witness_hs2_fin3 :
    ∃ (z0 : Ensemble 2 3) (a : Fin 3 → Fin 3 → ℝ) (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
      (z_close : ℝ → Ensemble 2 3) (z_comp : ℝ → ℝ → Ensemble 2 3)
      (z_gen : ℝ → ℝ → ℝ → Ensemble 2 3),
      z0 0 ≠ z0 1 ∧
      (z0 1 1).im ≠ 0 ∧
      a 0 0 ≠ a 1 0 ∧
      Ω 0 ≠ Ω 1 ∧
      (∀ j : Fin 3, ‖z0 j‖ = 1) ∧
      (∀ i j : Fin 3, 0 < a i j) ∧
      (∀ j : Fin 3, Ω j ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      IsGlobalCloseSLLHSSol 1 (1 / 64) (fun _ ↦ z0) (1 / 32) z_close ∧
      IsCompleteAggregation (by decide : 0 < 3) z_close ∧
      (∀ τ : ℝ, 0 < τ → IsGlobalCompleteLHSSol 1 (1 / 4) (fun _ ↦ z0) τ (z_comp τ)) ∧
      IsPracticalAggregation (by decide : 0 < 3) z_comp ∧
      (∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
        IsGlobalLHSSol κ₀ (1 / 3) a Ω (fun _ ↦ z0) τ (z_gen κ₀ τ)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ K₀ > 0, ∀ κ₀ : ℝ, K₀ ≤ κ₀ →
          ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
            limsup (fun t ↦ ensembleDiam (by decide : 0 < 3) (z_gen κ₀ τ t)) atTop ≤ ε) ∧
      Tendsto (fun κ₀ ↦ limsup
        (fun τ ↦ limsup (fun t ↦ ensembleDiam (by decide : 0 < 3) (z_gen κ₀ τ t)) atTop)
        (𝓝[>] 0)) atTop (𝓝 0) := by
  have hN : 0 < 3 := by decide
  have hz0_ne : witnessZ0 0 ≠ witnessZ0 1 := by
    intro h
    have h0 := congr_arg (fun v : HS 2 ↦ v 0) h
    simp [witnessZ0] at h0
    norm_num at h0
  have hz0_im : (witnessZ0 1 1).im ≠ 0 := by
    simp [witnessZ0]
  have ha_ne : witnessWeights 0 0 ≠ witnessWeights 1 0 := by
    simp [witnessWeights]
  have hΩ_ne : ce2Omega 0 ≠ ce2Omega 1 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [ce2Omega, ce2Mat] at h00
  have ha_pos : ∀ i j : Fin 3, 0 < witnessWeights i j := fun i j ↦ by
    dsimp [witnessWeights]; split_ifs <;> norm_num
  have ha_nn : ∀ i j : Fin 3, 0 ≤ witnessWeights i j := fun i j ↦ (ha_pos i j).le
  -- 1. Close-to-Stuart-Landau global solution & Theorem T3.2
  have hC1_lt : slDelayConst 1 (1 / 64 - 1 / 2) 3 * (1 / 32 : ℝ) < 1 / 8 := by
    rw [slDelayConst_def]
    have hmin : min ((1 : ℝ) + |1 / 64 - 1 / 2|) (1 + |(1 : ℝ) / 2 + (1 / 64 - 1 / 2)|) =
        65 / 64 := by norm_num
    rw [hmin]; norm_num
  obtain ⟨z_close, hz_close, -, hagg_close⟩ :=
    closeSL_completeAggregation 1 (1 / 64) (fun _ ↦ witnessZ0) (1 / 32) zero_lt_one
      (by norm_num) (by norm_num) hC1_lt (by decide) continuous_const.continuousOn
      (fun j _ _ ↦ witnessZ0_norm j) (fun _ _ ↦ witnessZ0_diam_lt)
  -- 2. Complete-network global family & Theorem T4.1
  obtain ⟨z_comp, hz_comp_uniq, hagg_comp⟩ :=
    complete_practicalAggregation 1 (1 / 4) hN (by norm_num) witnessZ0
      (witnessZ0_pairDeficit_lt.trans (by norm_num)) (fun _ _ ↦ witnessZ0)
      fun _ _ ↦ ⟨continuous_const.continuousOn, fun j _ _ ↦ witnessZ0_norm j, rfl⟩
  have hz_comp : ∀ τ : ℝ, 0 < τ →
      IsGlobalCompleteLHSSol 1 (1 / 4) (fun _ ↦ witnessZ0) τ (z_comp τ) :=
    fun τ hτ ↦ (hz_comp_uniq τ hτ).1
  -- 3. General-network global family & Theorem T4.2
  have ha_row_pos : ∀ i j : Fin 3, 0 < ∑ k : Fin 3, (witnessWeights i k + witnessWeights j k) :=
    fun i j ↦ Finset.sum_pos (fun k _ ↦ add_pos (ha_pos i k) (ha_pos j k)) Finset.univ_nonempty
  have hinit_gen : ∀ i j : Fin 3,
      ensemblePairDeficit hN (fun _ ↦ witnessZ0) 0 <
        1 - (2 * ∑ k : Fin 3, |witnessWeights i k - witnessWeights j k|) /
          (∑ k : Fin 3, (witnessWeights i k + witnessWeights j k)) := fun i j ↦ by
    refine witnessZ0_pairDeficit_lt.trans_le ?_
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, witnessWeights] <;> norm_num
  obtain ⟨z_gen, hz_gen_uniq, hquant_gen⟩ :=
    general_practicalAggregation_quant hN witnessWeights ha_nn ha_row_pos
      ce2Omega ce2Omega_mem_skewAdjoint witnessZ0 hinit_gen (1 / 3) (fun _ _ _ ↦ witnessZ0)
      fun _ _ _ _ ↦ ⟨continuous_const.continuousOn, rfl, fun j _ _ ↦ witnessZ0_norm j⟩
  have hz_gen : ∀ κ₀ τ : ℝ, 0 < κ₀ → 0 < τ →
      IsGlobalLHSSol κ₀ (1 / 3) witnessWeights ce2Omega (fun _ ↦ witnessZ0) τ (z_gen κ₀ τ) :=
    fun κ₀ τ hκ₀ hτ ↦ (hz_gen_uniq κ₀ τ hκ₀ hτ).1
  have hagg_gen := general_practicalAggregation_of_sol hN witnessWeights ha_nn ha_row_pos
    ce2Omega ce2Omega_mem_skewAdjoint witnessZ0 hinit_gen (1 / 3) (fun _ _ _ ↦ witnessZ0) z_gen
    fun κ₀ τ hκ₀ hτ ↦ ⟨rfl, fun j _ _ ↦ witnessZ0_norm j, hz_gen κ₀ τ hκ₀ hτ⟩
  exact ⟨witnessZ0, witnessWeights, ce2Omega, z_close, z_comp, z_gen, hz0_ne, hz0_im, ha_ne,
    hΩ_ne, witnessZ0_norm, ha_pos, ce2Omega_mem_skewAdjoint, hz_close, hagg_close, hz_comp,
    hagg_comp, hz_gen, hquant_gen, hagg_gen⟩

private lemma witnessZ0_orderParam_gt :
    ((3 : ℝ) - 2) / (3 : ℝ) < ensembleOrderParam witnessZ0 := by
  have hre_j : ∀ j : Fin 3, (1 / 3 : ℝ) < (inner ℂ (witnessZ0 0) (witnessZ0 j)).re := by
    intro j
    have hsq := norm_sub_sq_of_norm_eq_one (witnessZ0_norm 0) (witnessZ0_norm j)
    have hle : ‖witnessZ0 0 - witnessZ0 j‖ ^ 2 ≤ (17 / 160 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (witnessZ0_pair_dist_le 0 j) 2
    linarith
  have hsum : (1 : ℝ) < ∑ j : Fin 3, (inner ℂ (witnessZ0 0) (witnessZ0 j)).re := by
    rw [Fin.sum_univ_three]
    linarith [hre_j 0, hre_j 1, hre_j 2]
  have hcenter_re : ((3 : ℝ) - 2) / (3 : ℝ) <
      (inner ℂ (witnessZ0 0) (ensembleCenter witnessZ0)).re := by
    rw [ensembleCenter_def, inner_smul_right, inner_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_sum]
    linarith
  calc ((3 : ℝ) - 2) / (3 : ℝ)
      < (inner ℂ (witnessZ0 0) (ensembleCenter witnessZ0)).re := hcenter_re
    _ ≤ ‖inner ℂ (witnessZ0 0) (ensembleCenter witnessZ0)‖ := Complex.re_le_norm _
    _ ≤ ‖witnessZ0 0‖ * ‖ensembleCenter witnessZ0‖ := norm_inner_le_norm _ _
    _ = ensembleOrderParam witnessZ0 := by rw [witnessZ0_norm 0, one_mul, ensembleOrderParam_def]

/-- Non-degenerate intended-domain witness theorem instantiating the four special-system and
reduction theorems of `arXiv:2101.03451v1` with concrete parameters and initial states:
1. `sl_completeAggregation` (`Theorem T3.1`) on `HS 2` (`N = 3`, `κ₀ = 1`, `τ = 1 / 32`,
   heterogeneous unit-sphere initial state `z0`),
2. `zeroDelay_splitting_and_aggregation` (`Proposition 2.1`) on `HS 2` (`N = 3`, `κ₀ = 1`,
   `κ₁ = 1 / 8`, nonzero skew-Hermitian free-flow matrix `Ω ≠ 0`, `z0`),
3. `delayedLS_completeAggregation` (`Proposition 2.2`) on `RealSphereVec 2` (`N = 3`, `κ = 1`,
   nonzero skew-symmetric free-flow matrix `Ω_real ≠ 0`, `τ = 1 / 64`, unit-sphere initial state
   `x0`),
4. `existsUnique_delayedKuramoto_to_delayedLS` (`Section 2.2`) for `N = 3` delayed Kuramoto phase
   oscillators (`κ = 1`, distinct natural frequencies `ν 0 ≠ ν 1`, distinct initial phases
   `α 0 0 ≠ α 0 1`, `τ = 1 / 64`) and their induced planar `𝕊¹` delayed Lohe sphere trajectory. -/
theorem intendedDomain_special_systems_witness :
    ∃ (z0 : Ensemble 2 3) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
      (z_sl : ℝ → Ensemble 2 3) (z_zd : ℝ → Ensemble 2 3)
      (Ω_real : Matrix (Fin 2) (Fin 2) ℝ) (x0 : Fin 3 → RealSphereVec 2)
      (x_ls : ℝ → Fin 3 → RealSphereVec 2)
      (ν : Fin 3 → ℝ) (α : ℝ → Fin 3 → ℝ) (θ : ℝ → Fin 3 → ℝ),
      z0 0 ≠ z0 1 ∧
      (z0 1 1).im ≠ 0 ∧
      (∀ j : Fin 3, ‖z0 j‖ = 1) ∧
      Ω ≠ 0 ∧
      Ω ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsGlobalSLLHSSol 1 (fun _ ↦ z0) (1 / 32) z_sl ∧
      IsCompleteAggregation (by decide : 0 < 3) z_sl ∧
      IsGlobalZeroDelayLHSSol 1 (1 / 8) (fun _ ↦ Ω) z0 z_zd ∧
      IsCompleteAggregation (by decide : 0 < 3) z_zd ∧
      IsGlobalReducedZeroDelaySol 1 (1 / 8) z0
        (fun t j ↦ (NormedSpace.exp (-t • Ω)).toEuclideanLin (z_zd t j)) ∧
      (∀ t ≥ 0, ∀ j : Fin 3,
        z_zd t j = (NormedSpace.exp (t • Ω)).toEuclideanLin
          ((NormedSpace.exp (-t • Ω)).toEuclideanLin (z_zd t j))) ∧
      Ω_real ≠ 0 ∧
      Ω_real ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ j : Fin 3, ‖x0 j‖ = 1) ∧
      IsGlobalDelayedLSSol 1 (fun _ ↦ Ω_real) (fun _ ↦ x0) (1 / 64) x_ls ∧
      Tendsto (fun t ↦ realEnsembleDiam (by decide : 0 < 3) (x_ls t)) atTop (𝓝 0) ∧
      ν 0 ≠ ν 1 ∧
      α 0 0 ≠ α 0 1 ∧
      IsGlobalDelayedKuramotoSol 1 ν α (1 / 64) θ ∧
      IsGlobalDelayedLSSol 1 (fun j ↦ Matrix.of ![![0, -ν j], ![ν j, 0]])
        (fun t j ↦ WithLp.toLp 2 ![Real.cos (α t j), Real.sin (α t j)]) (1 / 64)
        (fun t j ↦ WithLp.toLp 2 ![Real.cos (θ t j), Real.sin (θ t j)]) := by
  have hz0_ne : witnessZ0 0 ≠ witnessZ0 1 := by
    intro h
    have h0 := congr_arg (fun v : HS 2 ↦ v 0) h
    simp [witnessZ0] at h0
    norm_num at h0
  have hz0_im : (witnessZ0 1 1).im ≠ 0 := by
    simp [witnessZ0]
  have hΩ_ne : ce2Mat ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [ce2Mat] at h00
  -- 1. Stuart-Landau delayed LHS system (`Theorem T3.1`)
  obtain ⟨z_sl, hz_sl, -, hagg_sl⟩ :=
    sl_completeAggregation 1 (fun _ ↦ witnessZ0) (1 / 32) zero_lt_one (by decide)
      (by norm_num) (by norm_num) continuous_const.continuousOn
      (fun j _ _ ↦ witnessZ0_norm j) (fun _ _ ↦ witnessZ0_diam_lt)
  -- 2. Zero-delay splitting and complete aggregation (`Proposition 2.1`)
  obtain ⟨z_zd, hz_zd, -, hagg_zd, hred_zd, hsplit_zd⟩ :=
    zeroDelay_splitting_and_aggregation 1 (1 / 8) (by decide) (by norm_num) (by norm_num)
      ce2Mat ce2Mat_mem_skewAdjoint witnessZ0 witnessZ0_norm witnessZ0_orderParam_gt
  -- 3. Delayed real Lohe sphere complete aggregation (`Proposition 2.2`)
  let Ω_real : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  have hΩ_real_ne : Ω_real ≠ 0 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    simp [Ω_real] at h10
  have hΩ_real : Ω_real ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω_real]
  have hΩ_real_max : Matrix.entryMaxNorm Ω_real ≤ 1 := by
    rw [Matrix.entryMaxNorm_le_iff]
    refine ⟨zero_le_one, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [Ω_real]
  have hτ_ls_ub : (1 / 64 : ℝ) < 1 / (8 * ((2 : ℝ) * Matrix.entryMaxNorm Ω_real + 2 * 1)) := by
    have hden_pos : 0 < 8 * ((2 : ℝ) * Matrix.entryMaxNorm Ω_real + 2 * 1) := by
      have := Matrix.entryMaxNorm_nonneg Ω_real
      linarith
    have hden_le : 8 * ((2 : ℝ) * Matrix.entryMaxNorm Ω_real + 2 * 1) ≤ 32 := by linarith
    exact (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 32)
      (by norm_num : (32 : ℝ) < 64)).trans_le (one_div_le_one_div_of_le hden_pos hden_le)
  let x0 : Fin 3 → RealSphereVec 2 := fun _ ↦ WithLp.toLp 2 ![1, 0]
  have hx0_norm : ∀ j : Fin 3, ‖x0 j‖ = 1 := fun j ↦ by
    rw [PiLp.norm_eq_of_L2]
    simp [x0, Fin.sum_univ_two]
  have hx0_diam : realEnsembleDiam (by decide : 0 < 3) x0 < 1 / 8 := by
    rw [realEnsembleDiam_def]
    refine (Finset.sup'_le _ _ fun p _ ↦ ?_).trans_lt (by norm_num : (0 : ℝ) < 1 / 8)
    simp [x0]
  obtain ⟨x_ls, hx_ls, -, hagg_ls⟩ :=
    delayedLS_completeAggregation 1 (by decide : 3 ≤ 3) zero_lt_one Ω_real hΩ_real
      (fun _ ↦ x0) (by norm_num : (0 : ℝ) < 1 / 64) hτ_ls_ub continuous_const.continuousOn
      (fun _ _ j ↦ hx0_norm j) (fun _ _ ↦ hx0_diam)
  -- 4. Delayed Kuramoto to delayed real Lohe sphere (`Section 2.2`)
  let ν : Fin 3 → ℝ := ![0, 1, 2]
  let α : ℝ → Fin 3 → ℝ := fun _ j ↦ (j : ℝ) / 10
  have hν_ne : ν 0 ≠ ν 1 := by simp [ν]
  have hα_ne : α 0 0 ≠ α 0 1 := by simp [α]
  obtain ⟨θ, hθ, -, hθ_ls⟩ :=
    existsUnique_delayedKuramoto_to_delayedLS 1 ν α (by norm_num : (0 : ℝ) < 1 / 64)
      continuous_const.continuousOn
  exact ⟨witnessZ0, ce2Mat, z_sl, z_zd, Ω_real, x0, x_ls, ν, α, θ, hz0_ne, hz0_im,
    witnessZ0_norm, hΩ_ne, ce2Mat_mem_skewAdjoint, hz_sl, hagg_sl, hz_zd, hagg_zd, hred_zd,
    hsplit_zd, hΩ_real_ne, hΩ_real, hx0_norm, hx_ls, hagg_ls, hν_ne, hα_ne, hθ, hθ_ls⟩

end Papers.arxiv_2101_03451

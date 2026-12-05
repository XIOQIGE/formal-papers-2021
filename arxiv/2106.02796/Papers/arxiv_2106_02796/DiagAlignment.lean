module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourbh Bhadane, Aaron B. Wagner, Jayadev
   Acharya, "Principal Bit Analysis: Autoencoding with Schur-Concave Loss", arXiv:2106.02796
   (v1), https://arxiv.org/abs/2106.02796. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02796.DiagOptimal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict-Case Eigenvector Alignment (`thm:diagisoptimal`, Part 2)

This module completes the proof of Theorem 1 (`thm:diagisoptimal`, `opti.tex:252-279`):
when `K.PosDef` has distinct eigenvalues (`StrictAnti (sortedEigenvalues hK.isHermitian)`),
`0 < noiseVar`, and `ρ` is strictly Schur-concave and continuous on `nonnegOrthant d`, **every**
optimal encoder `W` (`IsOptimalEncoder K noiseVar ρ R W`) has all nonzero columns aligned with
eigenvectors of `K` (`NonzeroColsAreEigenvectors K W`).

The proof follows `opti.tex:252-279` faithfully:
1. By `DiagReduction.gram_eq_diagonal_of_isOptimalEncoder`, `Wᵀ * K * W` is diagonal.
2. Any tied positive entries `y' j = y' l > 0` in `decSort (latentVariances K W)` admit a
   small split perturbation `v ± δ` (`majorizedBy_twoCoord_split`) that strictly improves both the
   strictly Schur-concave constraint and the diagonal MMSE objective, contradicting optimality.
   Hence the positive entries of `y'` are strictly decreasing (`StrictAnti`).
3. Equality in `diagMmseObj_le_mmseObj_of_gram_diag` forces `abel_sum_eq_implies_eq` on the
   orthonormal normalized latent vectors `p_i = unitNormB K W (τ i)`, giving Rayleigh quotient
   equality `p_i ⬝ᵥ (K *ᵥ p_i) = σ_i²`.
4. Induction along the ordered eigenbasis (`eigenvectors_of_orthonormal_rayleigh_eq`) yields
   `K *ᵥ p_i = σ_i² • p_i`, and pulling back along `(covSqrt K)⁻¹` (`commute_posDefInvSqrt_self`)
   proves `K *ᵥ w_j = σ_i² • w_j` for every nonzero column `w_j` (`thm_diagisoptimal_eigenvectors`).
-/

@[expose] public section

namespace Papers.arxiv_2106_02796

open Finset Matrix TauCeti
open scoped Matrix

section SqrtCommutation

/-- `covSqrt K` commutes with `K` whenever `K.PosSemidef`. -/
theorem commute_covSqrt_self {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) :
    Matrix.covSqrt K * K = K * Matrix.covSqrt K := by
  have hS2 : Matrix.covSqrt K * Matrix.covSqrt K = K := hK.covSqrt_mul_self
  calc Matrix.covSqrt K * K
      = Matrix.covSqrt K * (Matrix.covSqrt K * Matrix.covSqrt K) := by nth_rw 2 [← hS2]
    _ = (Matrix.covSqrt K * Matrix.covSqrt K) * Matrix.covSqrt K := by simp only [Matrix.mul_assoc]
    _ = K * Matrix.covSqrt K := by rw [hS2]

/-- `posDefInvSqrt K` commutes with `K` whenever `K.PosDef`. -/
theorem commute_posDefInvSqrt_self {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef) :
    Matrix.posDefInvSqrt K * K = K * Matrix.posDefInvSqrt K := by
  set S := Matrix.covSqrt K
  set Sinv := Matrix.posDefInvSqrt K
  have hL : Sinv * S = 1 := hK.posDefInvSqrt_mul_covSqrt
  have hR : S * Sinv = 1 := hK.covSqrt_mul_posDefInvSqrt
  have hC : S * K = K * S := commute_covSqrt_self hK.posSemidef
  calc Sinv * K = Sinv * K * (S * Sinv) := by rw [hR, Matrix.mul_one]
    _ = Sinv * (K * S) * Sinv := by simp only [Matrix.mul_assoc]
    _ = Sinv * (S * K) * Sinv := by rw [hC]
    _ = (Sinv * S) * K * Sinv := by simp only [Matrix.mul_assoc]
    _ = K * Sinv := by rw [hL, Matrix.one_mul]

/-- Applying `(K^{1/2})⁻¹` preserves eigenvectors of `K.PosDef`. -/
theorem eigenvector_posDefInvSqrt {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {v : Fin d → ℝ} {μ : ℝ} (hv : K *ᵥ v = μ • v) :
    K *ᵥ (Matrix.posDefInvSqrt K *ᵥ v) = μ • (Matrix.posDefInvSqrt K *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← commute_posDefInvSqrt_self hK, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_smul]

end SqrtCommutation

section SplitPerturbationAndDistinctness

private lemma prefixSum_succ_eq_sum_Iic {d : ℕ} (k : Fin d) (x : Fin d → ℝ) :
    TauCeti.prefixSum (k.1 + 1) x = ∑ i ∈ Finset.Iic k, x i := by
  rw [TauCeti.prefixSum_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
  omega

/-- Splitting a tied pair `(j, l)` (`j < l`, `y' j = y' l = v`) in an antitone tuple `y'` into
`v + δ` at `j` and `v - δ` at `l` (`0 < δ`) produces a strictly more spread tuple `y''`
(`MajorizedBy y' y''` and `decSort y' ≠ decSort y''`). -/
theorem majorizedBy_twoCoord_split {d : ℕ} {y' : Fin d → ℝ} (hy' : Antitone y')
    {j l : Fin d} (hjl : j < l) (hveq : y' j = y' l) {δ : ℝ} (hδ : 0 < δ) :
    let y'' : Fin d → ℝ := fun i ↦
      if i = j then y' j + δ else if i = l then y' l - δ else y' i
    MajorizedBy y' y'' ∧ decSort y' ≠ decSort y'' := by
  intro y''
  have hne : j ≠ l := hjl.ne
  have hsum : ∑ i : Fin d, y' i = ∑ i : Fin d, y'' i := by
    have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩
    rw [← Finset.add_sum_erase _ y' (Finset.mem_univ j),
      ← Finset.add_sum_erase _ y' hl_mem,
      ← Finset.add_sum_erase _ y'' (Finset.mem_univ j),
      ← Finset.add_sum_erase _ y'' hl_mem]
    have hyj : y'' j = y' j + δ := by simp [y'']
    have hyl : y'' l = y' l - δ := by simp [y'', hne.symm]
    have hrest : ∑ x ∈ (Finset.univ.erase j).erase l, y'' x =
        ∑ x ∈ (Finset.univ.erase j).erase l, y' x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
      have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [y'', hxj, hxl]
    rw [hyj, hyl, hrest]
    ring
  have hsub : WeaklySubmajorizedBy y' y'' := by
    rw [weaklySubmajorizedBy_iff_forall_fin]
    intro k
    rw [decSort_eq_self_of_antitone hy']
    have hle_Iic : ∑ i ∈ Finset.Iic k, y' i ≤ ∑ i ∈ Finset.Iic k, y'' i := by
      have hdiff : ∑ i ∈ Finset.Iic k, (y'' i - y' i) =
          (if j ≤ k then δ else 0) + (if l ≤ k then -δ else 0) := by
        have hterm : ∀ i : Fin d, y'' i - y' i =
            (if i = j then δ else 0) + (if i = l then -δ else 0) := fun i ↦ by
          dsimp only [y'']
          split_ifs <;> simp_all
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Iic]
      rw [← sub_nonneg, ← Finset.sum_sub_distrib, hdiff]
      by_cases hjk : j ≤ k <;> by_cases hlk : l ≤ k
      · simp [hjk, hlk]
      · simp [hjk, hlk, hδ.le]
      · exact absurd (hjl.le.trans hlk) hjk
      · simp [hjk, hlk]
    have hle_dec := sum_le_prefixSum_decSort y'' (Finset.Iic k)
    rw [Fin.card_Iic, prefixSum_succ_eq_sum_Iic] at hle_dec
    exact hle_Iic.trans hle_dec
  have hmaj : MajorizedBy y' y'' := majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hsub, hsum⟩
  have hne_dec : decSort y' ≠ decSort y'' := by
    intro heq
    obtain ⟨σ, hσ⟩ := decSort_eq_iff_exists_perm.mp heq
    have hsq_eq : ∑ i : Fin d, (y' i) ^ 2 = ∑ i : Fin d, (y'' i) ^ 2 := by
      calc ∑ i : Fin d, (y' i) ^ 2 = ∑ i : Fin d, (y'' (σ i)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [congrFun hσ i]; rfl
        _ = ∑ i : Fin d, (y'' i) ^ 2 := Equiv.sum_comp σ (fun i ↦ (y'' i) ^ 2)
    have hsq_diff : ∑ i : Fin d, (y'' i) ^ 2 = (∑ i : Fin d, (y' i) ^ 2) + 2 * δ ^ 2 := by
      have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩
      rw [← Finset.add_sum_erase _ (fun i ↦ (y'' i) ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun i ↦ (y'' i) ^ 2) hl_mem,
        ← Finset.add_sum_erase _ (fun i ↦ (y' i) ^ 2) (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun i ↦ (y' i) ^ 2) hl_mem]
      have hyj : y'' j = y' j + δ := by simp [y'']
      have hyl : y'' l = y' l - δ := by simp [y'', hne.symm]
      have hrest : ∑ x ∈ (Finset.univ.erase j).erase l, (y'' x) ^ 2 =
          ∑ x ∈ (Finset.univ.erase j).erase l, (y' x) ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
        have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [y'', hxj, hxl]
      rw [hyj, hyl, hrest, hveq]
      ring
    nlinarith [sq_pos_of_pos hδ]
  exact ⟨hmaj, hne_dec⟩

/-- Under `K.PosDef`, distinct eigenvalues `StrictAnti (sortedEigenvalues hK.isHermitian)`,
`0 < noiseVar`, and strictly Schur-concave continuous `ρ`, the positive entries of
`decSort (latentVariances K W)` at an optimal encoder `W` are strictly decreasing. -/
theorem strictAnti_pos_decSort_latentVariances_of_isOptimalEncoder {d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    (hdist : StrictAnti (sortedEigenvalues hK.isHermitian)) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {ρ : (Fin d → ℝ) → ℝ} (hρ_sc : IsStrictlySchurConcaveOn (nonnegOrthant d) ρ)
    (hρ_cont : ContinuousOn ρ (nonnegOrthant d)) {R : ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hopt : IsOptimalEncoder K noiseVar ρ R W) :
    let y' := decSort (latentVariances K W)
    let k := (Finset.univ.filter fun i : Fin d ↦ 0 < y' i).card
    have hk_le : k ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    StrictAnti fun i : Fin k ↦ y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ := by
  intro y' k hk_le j₀ l₀ hjl₀
  set σSq := sortedEigenvalues hK.isHermitian
  set j : Fin d := ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hk_le⟩
  set l : Fin d := ⟨l₀.1, Nat.lt_of_lt_of_le l₀.2 hk_le⟩
  have hjl : j < l := hjl₀
  have hle : y' l ≤ y' j := decSort_antitone (latentVariances K W) hjl.le
  refine lt_of_le_of_ne hle ?_
  intro heq_sym
  have hveq : y' j = y' l := heq_sym.symm
  have hk_iff : ∀ i : Fin d, 0 < y' i ↔ i.1 < k :=
    antitone_pos_iff_lt_card (decSort_antitone (latentVariances K W))
  have hv_pos : 0 < y' l := (hk_iff l).mpr l₀.2
  have ha_pos : 0 < σSq j := sortedEigenvalues_pos hK j
  have hb_pos : 0 < σSq l := sortedEigenvalues_pos hK l
  have hba : σSq l < σSq j := hdist hjl
  set v : ℝ := y' l
  set a : ℝ := σSq j
  set b : ℝ := σSq l
  set δ : ℝ := (1 / 2 : ℝ) * min v ((a - b) * (noiseVar + v) / (a + b))
  have hgap_pos : 0 < (a - b) * (noiseVar + v) / (a + b) :=
    div_pos (mul_pos (sub_pos.mpr hba) (add_pos hσ hv_pos)) (add_pos ha_pos hb_pos)
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min hv_pos hgap_pos)
  have hδ_v : δ < v := by
    have h1 : δ ≤ (1 / 2 : ℝ) * v := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hδ_gap : δ < (a - b) * (noiseVar + v) / (a + b) := by
    have h1 : δ ≤ (1 / 2 : ℝ) * ((a - b) * (noiseVar + v) / (a + b)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith
  set y'' : Fin d → ℝ := fun i ↦ if i = j then y' j + δ else if i = l then y' l - δ else y' i
  have hy'_nn : ∀ i : Fin d, 0 ≤ y' i := fun i ↦ by
    dsimp only [y']; rw [decSort_eq_comp_sortDesc]
    exact latentVariances_nonneg hK.posSemidef W _
  have hy''_nn : ∀ i : Fin d, 0 ≤ y'' i := fun i ↦ by
    dsimp only [y'']
    split_ifs
    · linarith [hy'_nn j]
    · linarith
    · exact hy'_nn i
  obtain ⟨hmaj, hne_dec⟩ :=
    majorizedBy_twoCoord_split (decSort_antitone (latentVariances K W)) hjl hveq hδ_pos
  have hy'_feas : ρ y' ≤ R := by
    have hperm : ρ y' = ρ (latentVariances K W) := by
      have hpi := isSchurConcaveOn_iff.mp hρ_sc.1
      have hv1 : latentVariances K W ∈ nonnegOrthant d :=
        fun r ↦ latentVariances_nonneg hK.posSemidef W r
      have hv2 : y' ∈ nonnegOrthant d := hy'_nn
      have hmaj1 : MajorizedBy y' (latentVariances K W) := by
        dsimp only [y']; rw [decSort_eq_comp_sortDesc]
        exact (MajorizedBy.refl _).comp_perm_left _
      have hmaj2 : MajorizedBy (latentVariances K W) y' := by
        dsimp only [y']
        have hcomp : latentVariances K W =
            (latentVariances K W ∘ ⇑(Tuple.sortDesc (latentVariances K W))) ∘
              ⇑(Tuple.sortDesc (latentVariances K W)).symm := by
          ext r; simp
        rw [decSort_eq_comp_sortDesc]; nth_rw 1 [hcomp]; exact (MajorizedBy.refl _).comp_perm_left _
      exact le_antisymm (hpi hv1 hv2 hmaj2) (hpi hv2 hv1 hmaj1)
    exact hperm.le.trans hopt.1
  have hy''_feas : ρ y'' ≤ R := (hρ_sc.2 hy'_nn hy''_nn hmaj hne_dec).le.trans hy'_feas
  set s' : Fin d → ℝ := fun i ↦ Real.sqrt (y' i / σSq i)
  set s'' : Fin d → ℝ := fun i ↦ Real.sqrt (y'' i / σSq i)
  set W' := sortedEigenMatrix hK.isHermitian * diagonal s'
  set W'' := sortedEigenMatrix hK.isHermitian * diagonal s''
  obtain ⟨_, hlat'', hmmse'', _⟩ := diagEncoder_properties hK.posSemidef hσ s''
  have hlat''_eq : latentVariances K W'' = y'' := by
    rw [hlat'']; ext i; dsimp only [s'']
    rw [Real.sq_sqrt (div_nonneg (hy''_nn i) (sortedEigenvalues_pos hK i).le),
      div_mul_cancel₀ _ (sortedEigenvalues_pos hK i).ne']
  have hW''_feas : IsRateFeasible K ρ R W'' := by
    rw [isRateFeasible_def, hlat''_eq]; exact hy''_feas
  have hgram : Wᵀ * K * W = diagonal (latentVariances K W) :=
    gram_eq_diagonal_of_isOptimalEncoder hK hσ hρ_sc hρ_cont hopt
  have hlb := diagMmseObj_le_mmseObj_of_gram_diag hK hσ hgram
  have hs'_sq : ∀ i, s' i ^ 2 * σSq i = y' i := fun i ↦ by
    dsimp only [s']
    rw [Real.sq_sqrt (div_nonneg (hy'_nn i) (sortedEigenvalues_pos hK i).le),
      div_mul_cancel₀ _ (sortedEigenvalues_pos hK i).ne']
  have hs''_sq : ∀ i, s'' i ^ 2 * σSq i = y'' i := fun i ↦ by
    dsimp only [s'']
    rw [Real.sq_sqrt (div_nonneg (hy''_nn i) (sortedEigenvalues_pos hK i).le),
      div_mul_cancel₀ _ (sortedEigenvalues_pos hK i).ne']
  have hmmse_diff : diagMmseObj σSq noiseVar s'' < diagMmseObj σSq noiseVar s' := by
    rw [diagMmseObj_def, diagMmseObj_def]
    simp_rw [hs'_sq, hs''_sq]
    have hne : j ≠ l := hjl.ne
    have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ hl_mem,
      ← Finset.add_sum_erase _ (fun i ↦ noiseVar * σSq i / (noiseVar + y' i)) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i ↦ noiseVar * σSq i / (noiseVar + y' i)) hl_mem]
    have hrest :
        ∑ x ∈ (Finset.univ.erase j).erase l, noiseVar * σSq x / (noiseVar + y'' x) =
          ∑ x ∈ (Finset.univ.erase j).erase l, noiseVar * σSq x / (noiseVar + y' x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
      have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [y'', hxj, hxl]
    have hyj : y'' j = v + δ := by simp [y'', v, hveq]
    have hyl : y'' l = v - δ := by simp [y'', v, hne.symm]
    rw [hrest, hyj, hyl, ← hveq]
    have hd0 : 0 < noiseVar + v := add_pos hσ hv_pos
    have hd1 : 0 < noiseVar + (v + δ) := add_pos hσ (add_pos hv_pos hδ_pos)
    have hd2 : 0 < noiseVar + (v - δ) := by linarith
    have hmul : (a + b) * δ < (a - b) * (noiseVar + v) := by
      have h := mul_lt_mul_of_pos_right hδ_gap (add_pos ha_pos hb_pos)
      rw [div_mul_cancel₀ _ (add_pos ha_pos hb_pos).ne'] at h
      linarith
    have hident :
        (noiseVar * a / (noiseVar + v) + noiseVar * b / (noiseVar + v)) -
          (noiseVar * a / (noiseVar + (v + δ)) + noiseVar * b / (noiseVar + (v - δ))) =
          noiseVar * δ * ((a - b) * (noiseVar + v) - (a + b) * δ) /
            ((noiseVar + v) * (noiseVar + (v + δ)) * (noiseVar + (v - δ))) := by
      have h0' : noiseVar + v ≠ 0 := hd0.ne'
      have h1' : noiseVar + (v + δ) ≠ 0 := hd1.ne'
      have h2' : noiseVar + (v - δ) ≠ 0 := hd2.ne'
      field_simp [h0', h1', h2']
      ring
    have hnum_pos : 0 < noiseVar * δ * ((a - b) * (noiseVar + v) - (a + b) * δ) :=
      mul_pos (mul_pos hσ hδ_pos) (sub_pos.mpr hmul)
    have hden_pos : 0 < (noiseVar + v) * (noiseVar + (v + δ)) * (noiseVar + (v - δ)) :=
      mul_pos (mul_pos hd0 hd1) hd2
    have hpos : 0 <
        (noiseVar * a / (noiseVar + v) + noiseVar * b / (noiseVar + v)) -
          (noiseVar * a / (noiseVar + (v + δ)) + noiseVar * b / (noiseVar + (v - δ))) := by
      rw [hident]; exact div_pos hnum_pos hden_pos
    have hyj_v : y' j = v := hveq
    rw [hyj_v]
    change noiseVar * a / (noiseVar + (v + δ)) + (noiseVar * b / (noiseVar + (v - δ)) + _) <
      noiseVar * a / (noiseVar + v) + (noiseVar * b / (noiseVar + v) + _)
    linarith
  have hmmse_lt : mmseObj K noiseVar W'' < mmseObj K noiseVar W := by
    dsimp only at hlb
    rw [hmmse'']
    exact hmmse_diff.trans_le hlb
  linarith [hopt.2 W'' hW''_feas]

end SplitPerturbationAndDistinctness

section EigenvectorInductionAndMainTheorem

/-- **Orthonormal Rayleigh-quotient eigenvector induction**: if `K` has strictly decreasing
eigenvalues `σ_0² > ... > σ_{d-1}²`, and an orthonormal family `q_0, ..., q_{k-1}` satisfies
`q_i ⬝ᵥ (K *ᵥ q_i) = σ_i²` for all `i < k`, then every `q_i` is an eigenvector
`K *ᵥ q_i = σ_i² • q_i`. -/
theorem eigenvectors_of_orthonormal_rayleigh_eq {d k : ℕ} (hk : k ≤ d)
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsHermitian)
    (hdist : StrictAnti (sortedEigenvalues hK))
    {q : Fin k → (Fin d → ℝ)}
    (horth : ∀ i j : Fin k, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (hray : ∀ i : Fin k, q i ⬝ᵥ (K *ᵥ q i) =
      sortedEigenvalues hK ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) :
    ∀ i : Fin k, K *ᵥ q i = sortedEigenvalues hK ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ • q i := by
  set U := sortedEigenMatrix hK
  set σSq := sortedEigenvalues hK
  have hUUt : U * Uᵀ = 1 := sortedEigenMatrix_mul_transpose hK
  have hUtU : Uᵀ * U = 1 := sortedEigenMatrix_transpose_mul hK
  have hK_eq : K = U * diagonal σSq * Uᵀ := K_eq_sortedEigenMatrix_mul_diagonal hK
  let c : Fin k → Fin d → ℝ := fun i r ↦ q i ⬝ᵥ (fun a ↦ U a r)
  have hdot_expand : ∀ i j : Fin k, q i ⬝ᵥ q j = ∑ r : Fin d, c i r * c j r := fun i j ↦ by
    have heq : q i ⬝ᵥ q j = q i ⬝ᵥ ((U * Uᵀ) *ᵥ q j) := by rw [hUUt, Matrix.one_mulVec]
    rw [heq, ← Matrix.mulVec_mulVec]
    simp only [c, dotProduct, mulVec, Matrix.transpose_apply]
    calc ∑ a : Fin d, q i a * ∑ r : Fin d, U a r * ∑ b : Fin d, U b r * q j b
        = ∑ a : Fin d, ∑ r : Fin d, (q i a * U a r) * (∑ b : Fin d, q j b * U b r) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← mul_assoc]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      _ = ∑ r : Fin d, ∑ a : Fin d, (q i a * U a r) * (∑ b : Fin d, q j b * U b r) :=
          Finset.sum_comm
      _ = ∑ r : Fin d, (∑ a : Fin d, q i a * U a r) * (∑ b : Fin d, q j b * U b r) := by
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
  have hray_expand : ∀ i : Fin k, q i ⬝ᵥ (K *ᵥ q i) = ∑ r : Fin d, σSq r * c i r ^ 2 := by
    intro i
    have hUtq : ∀ r : Fin d, (Uᵀ *ᵥ q i) r = c i r := fun r ↦ by
      simp only [c, dotProduct, mulVec, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hKmul : K *ᵥ q i = U *ᵥ (diagonal σSq *ᵥ (Uᵀ *ᵥ q i)) := by
      rw [hK_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hvec : q i ᵥ* U = Uᵀ *ᵥ q i := by
      ext r
      simp [vecMul, mulVec, dotProduct, mul_comm]
    rw [hKmul, Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal, hUtq]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hcol_zero : ∀ m : ℕ, ∀ hm : m < k,
      ∀ r : Fin d, r.1 ≠ m → c ⟨m, hm⟩ r = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm r_arg hr_ne
      set i : Fin k := ⟨m, hm⟩
      have hbelow : ∀ r : Fin d, r.1 < m → c i r = 0 := by
        intro r hrm
        have hrmk : r.1 < k := hrm.trans hm
        set m' : Fin k := ⟨r.1, hrmk⟩
        have hm'_eq : m' ≠ i := by
          intro heq
          have hv := congrArg Fin.val heq
          exact hrm.ne hv
        have horth_im : q i ⬝ᵥ q m' = 0 := by rw [horth i m']; simp [hm'_eq.symm]
        rw [hdot_expand] at horth_im
        have hsum_single : ∑ s : Fin d, c i s * c m' s = c i r * c m' r := by
          refine Finset.sum_eq_single r ?_ (fun hr ↦ absurd (Finset.mem_univ r) hr)
          intro s _ hsr
          have hs_ne : s.1 ≠ r.1 := fun h ↦ hsr (Fin.ext h)
          rw [ih r.1 hrm hrmk s hs_ne, mul_zero]
        rw [hsum_single] at horth_im
        have hnorm_m' : q m' ⬝ᵥ q m' = 1 := by rw [horth m' m']; simp
        rw [hdot_expand] at hnorm_m'
        have hsum_sq : ∑ s : Fin d, c m' s * c m' s = c m' r * c m' r := by
          refine Finset.sum_eq_single r ?_ (fun hr ↦ absurd (Finset.mem_univ r) hr)
          intro s _ hsr
          have hs_ne : s.1 ≠ r.1 := fun h ↦ hsr (Fin.ext h)
          rw [ih r.1 hrm hrmk s hs_ne, mul_zero]
        rw [hsum_sq] at hnorm_m'
        have hm'_nz : c m' r ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hnorm_m'; norm_num at hnorm_m'
        exact (mul_eq_zero.mp horth_im).resolve_right hm'_nz
      have hnorm_i : ∑ s : Fin d, c i s ^ 2 = 1 := by
        have h1 : q i ⬝ᵥ q i = 1 := by rw [horth i i]; simp
        rw [hdot_expand] at h1
        simpa only [sq] using h1
      have hdiff0 : ∑ s : Fin d, (σSq ⟨m, hm.trans_le hk⟩ - σSq s) * c i s ^ 2 = 0 := by
        calc ∑ s : Fin d, (σSq ⟨m, hm.trans_le hk⟩ - σSq s) * c i s ^ 2
            = ∑ s : Fin d, (σSq ⟨m, hm.trans_le hk⟩ * c i s ^ 2 - σSq s * c i s ^ 2) := by
              refine Finset.sum_congr rfl fun s _ ↦ sub_mul _ _ _
          _ = σSq ⟨m, hm.trans_le hk⟩ * ∑ s : Fin d, c i s ^ 2 -
                ∑ s : Fin d, σSq s * c i s ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
          _ = σSq ⟨m, hm.trans_le hk⟩ - q i ⬝ᵥ (K *ᵥ q i) := by
              rw [hnorm_i, mul_one, hray_expand i]
          _ = 0 := by rw [hray i, sub_self]
      have hall_above : ∀ s : Fin d, m < s.1 → c i s = 0 := by
        intro s hms
        have hsplit : ∑ s : Fin d, (σSq ⟨m, hm.trans_le hk⟩ - σSq s) * c i s ^ 2 =
            ∑ s ∈ Finset.univ.filter (fun s : Fin d ↦ m < s.1),
              (σSq ⟨m, hm.trans_le hk⟩ - σSq s) * c i s ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin d ↦ m < s.1)]
          have h0 : ∑ s ∈ Finset.univ.filter (fun s : Fin d ↦ ¬ m < s.1),
              (σSq ⟨m, hm.trans_le hk⟩ - σSq s) * c i s ^ 2 = 0 :=
            Finset.sum_eq_zero fun s hs ↦ by
              have hs_le : s.1 ≤ m := by
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hs
              rcases eq_or_lt_of_le hs_le with heq | hlt
              · have hs_eq : s = ⟨m, hm.trans_le hk⟩ := Fin.ext heq
                rw [hs_eq, sub_self, zero_mul]
              · rw [hbelow s hlt]; ring
          rw [h0, add_zero]
        rw [hdiff0] at hsplit
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ by
          have hum : m < u.1 := (Finset.mem_filter.mp hu).2
          have hlt : (⟨m, hm.trans_le hk⟩ : Fin d) < u := hum
          exact mul_nonneg (sub_nonneg.mpr (hdist hlt).le) (sq_nonneg _)).mp hsplit.symm s
            (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hms⟩)
        have hgap : 0 < σSq ⟨m, hm.trans_le hk⟩ - σSq s :=
          sub_pos.mpr (hdist (show (⟨m, hm.trans_le hk⟩ : Fin d) < s from hms))
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hgap.ne')
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · exact hbelow r_arg hlt
      · exact hall_above r_arg hgt
  intro i
  set i' : Fin d := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  have hci : ∀ r : Fin d, r ≠ i' → c i r = 0 := fun r hr ↦
    hcol_zero i.1 i.2 r (fun h ↦ hr (Fin.ext h))
  have hU_mul : U * diagonal σSq * Uᵀ = K := hK_eq.symm
  have hvec_eq : ∀ a : Fin d, q i a = c i i' * U a i' := fun a ↦ by
    have heq : q i a = ((U * Uᵀ) *ᵥ q i) a := by rw [hUUt, Matrix.one_mulVec]
    rw [heq, ← Matrix.mulVec_mulVec]
    simp only [mulVec]
    calc ∑ r : Fin d, U a r * ∑ b : Fin d, U b r * q i b
        = ∑ r : Fin d, c i r * U a r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [mul_comm]; congr 1
          simp only [c, dotProduct]
          refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      _ = c i i' * U a i' := by
          refine Finset.sum_eq_single i' ?_ (fun h ↦ absurd (Finset.mem_univ i') h)
          intro r _ hr; rw [hci r hr, zero_mul]
  have hcol_vec : q i = c i i' • (fun a ↦ U a i') := funext hvec_eq
  rw [hcol_vec, Matrix.mulVec_smul, sortedEigenMatrix_mulVec_col hK i', smul_comm]

/-- **Strict-case eigenvector alignment of optimal encoders**:
If `K.PosDef` has distinct eigenvalues (`StrictAnti (sortedEigenvalues hK.isHermitian)`),
`0 < noiseVar`, and `ρ` is strictly Schur-concave and continuous on `nonnegOrthant d`, then
every optimal encoder `W` (`IsOptimalEncoder K noiseVar ρ R W`) has all nonzero columns aligned
along eigenvectors of `K`. -/
theorem thm_diagisoptimal_eigenvectors {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    (hdist : StrictAnti (sortedEigenvalues hK.isHermitian)) {noiseVar : ℝ} (hσ : 0 < noiseVar)
    {ρ : (Fin d → ℝ) → ℝ} (hρ_sc : IsStrictlySchurConcaveOn (nonnegOrthant d) ρ)
    (hρ_cont : ContinuousOn ρ (nonnegOrthant d)) {R : ℝ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hopt : IsOptimalEncoder K noiseVar ρ R W) :
    NonzeroColsAreEigenvectors K W := by
  have hgram : Wᵀ * K * W = diagonal (latentVariances K W) :=
    gram_eq_diagonal_of_isOptimalEncoder hK hσ hρ_sc hρ_cont hopt
  set σSq := sortedEigenvalues hK.isHermitian
  set y := latentVariances K W
  set τ : Equiv.Perm (Fin d) := Tuple.sortDesc y
  set y' : Fin d → ℝ := decSort y
  have hy'_eq : y' = y ∘ τ := decSort_eq_comp_sortDesc y
  have hy'_nn : ∀ i, 0 ≤ y' i := fun i ↦ by
    rw [hy'_eq]; exact latentVariances_nonneg hK.posSemidef W _
  set s := fun i : Fin d ↦ Real.sqrt (y' i / σSq i)
  set Wstar := sortedEigenMatrix hK.isHermitian * diagonal s
  obtain ⟨_, hlat_star, hmmse_star, _⟩ := diagEncoder_properties hK.posSemidef hσ s
  have hσSq_pos : ∀ i, 0 < σSq i := sortedEigenvalues_pos hK
  have hfeas_star : IsRateFeasible K ρ R Wstar := by
    have hlat_eq : latentVariances K Wstar = y' := by
      rw [hlat_star]; ext i; dsimp only [s]
      rw [Real.sq_sqrt (div_nonneg (hy'_nn i) (hσSq_pos i).le),
        div_mul_cancel₀ _ (hσSq_pos i).ne']
    rw [isRateFeasible_def, hlat_eq]
    have hperm : ρ y' = ρ y := by
      have hpi := isSchurConcaveOn_iff.mp hρ_sc.1
      have hv1 : y ∈ nonnegOrthant d := fun j ↦ latentVariances_nonneg hK.posSemidef W j
      have hv2 : y' ∈ nonnegOrthant d := hy'_nn
      have hmaj1 : MajorizedBy y' y := by
        dsimp only [y']; rw [decSort_eq_comp_sortDesc]; exact (MajorizedBy.refl _).comp_perm_left _
      have hmaj2 : MajorizedBy y y' := by
        dsimp only [y']
        have hcomp : y = (y ∘ ⇑(Tuple.sortDesc y)) ∘ ⇑(Tuple.sortDesc y).symm := by ext j; simp
        rw [decSort_eq_comp_sortDesc]; nth_rw 1 [hcomp]; exact (MajorizedBy.refl _).comp_perm_left _
      exact le_antisymm (hpi hv1 hv2 hmaj2) (hpi hv2 hv1 hmaj1)
    exact hperm.le.trans hopt.1
  have hlb := diagMmseObj_le_mmseObj_of_gram_diag hK hσ hgram
  have heq_mmse : diagMmseObj σSq noiseVar s = mmseObj K noiseVar W :=
    le_antisymm hlb (by rw [← hmmse_star]; exact hopt.2 Wstar hfeas_star)
  set k := (Finset.univ.filter fun i : Fin d ↦ 0 < y' i).card
  have hk_le : k ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have hk_iff : ∀ i : Fin d, 0 < y' i ↔ i.1 < k := antitone_pos_iff_lt_card (decSort_antitone y)
  have hy_tail : ∀ i : Fin d, ¬ i.1 < k → y' i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp ((hk_iff i).not.mpr hi)) (hy'_nn i)
  have hs_sq : ∀ i, s i ^ 2 * σSq i = y' i := fun i ↦ by
    dsimp only [s]
    rw [Real.sq_sqrt (div_nonneg (hy'_nn i) (hσSq_pos i).le),
      div_mul_cancel₀ _ (hσSq_pos i).ne']
  have htrK : K.trace = ∑ i : Fin d, σSq i := by
    conv_lhs => rw [K_eq_sortedEigenMatrix_mul_diagonal hK.isHermitian]
    rw [Matrix.trace_mul_cycle, sortedEigenMatrix_transpose_mul hK.isHermitian, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hdiag_rew : diagMmseObj σSq noiseVar s =
      K.trace - ∑ i : Fin d, (y' i / (y' i + noiseVar)) * σSq i := by
    rw [diagMmseObj_def, htrK, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs_sq i]
    have hden_pos : 0 < noiseVar + y' i := add_pos_of_pos_of_nonneg hσ (hy'_nn i)
    have hden : noiseVar + y' i ≠ 0 := hden_pos.ne'
    have hden' : y' i + noiseVar ≠ 0 := by linarith
    field_simp [hden, hden']
    ring
  have hmmse_rew : mmseObj K noiseVar W =
      K.trace - ∑ i : Fin d,
        (y' i / (y' i + noiseVar)) *
          (unitNormB K W (τ i) ⬝ᵥ (K *ᵥ unitNormB K W (τ i))) := by
    rw [mmseObj_eq_trace_sub_sum_unitNormB hK.posSemidef hσ hgram, hy'_eq]
    congr 1
    exact (Equiv.sum_comp τ (fun j ↦
      (y j / (y j + noiseVar)) * (unitNormB K W j ⬝ᵥ (K *ᵥ unitNormB K W j)))).symm
  let m_vec : Fin k → ℝ := fun i ↦
    y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ / (y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ + noiseVar)
  let a_vec : Fin k → ℝ := fun i ↦
    unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩) ⬝ᵥ
      (K *ᵥ unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩))
  let b_vec : Fin k → ℝ := fun i ↦ σSq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩
  have hsum_k_b : ∑ i : Fin d, (y' i / (y' i + noiseVar)) * σSq i =
      ∑ i : Fin k, m_vec i * b_vec i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < k)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < k),
        (y' i / (y' i + noiseVar)) * σSq i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hy_tail i (Finset.mem_filter.mp hi).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) fun _ _ ↦ rfl
  have hsum_k_a : ∑ i : Fin d, (y' i / (y' i + noiseVar)) *
        (unitNormB K W (τ i) ⬝ᵥ (K *ᵥ unitNormB K W (τ i))) =
      ∑ i : Fin k, m_vec i * a_vec i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < k)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < k),
        (y' i / (y' i + noiseVar)) *
          (unitNormB K W (τ i) ⬝ᵥ (K *ᵥ unitNormB K W (τ i))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [hy_tail i (Finset.mem_filter.mp hi).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) fun _ _ ↦ rfl
  have heq_abel : ∑ i : Fin k, m_vec i * a_vec i = ∑ i : Fin k, m_vec i * b_vec i := by
    linarith [hdiag_rew, hmmse_rew, heq_mmse, hsum_k_b, hsum_k_a]
  have hy'_santi := strictAnti_pos_decSort_latentVariances_of_isOptimalEncoder
    hK hdist hσ hρ_sc hρ_cont hopt
  have hm_santi : StrictAnti m_vec := fun i j hij ↦ by
    have hlt := hy'_santi hij
    have hdi : 0 < y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ + noiseVar :=
      add_pos_of_nonneg_of_pos (hy'_nn _) hσ
    have hdj : 0 < y' ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_le⟩ + noiseVar :=
      add_pos_of_nonneg_of_pos (hy'_nn _) hσ
    dsimp only [m_vec]
    rw [div_lt_div_iff₀ hdj hdi]
    nlinarith
  have hm_pos : ∀ i : Fin k, 0 < m_vec i := fun i ↦ by
    have hpi : 0 < y' ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ := (hk_iff _).mpr i.2
    exact div_pos hpi (add_pos hpi hσ)
  let q : Fin k → (Fin d → ℝ) := fun i ↦ unitNormB K W (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩)
  have horth_q : ∀ i j : Fin k, q i ⬝ᵥ q j = if i = j then 1 else 0 := fun i j ↦ by
    have hi : 0 < y (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩) := by
      rw [← Function.comp_apply (f := y), ← hy'_eq, hk_iff]; exact i.2
    have hj : 0 < y (τ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_le⟩) := by
      rw [← Function.comp_apply (f := y), ← hy'_eq, hk_iff]; exact j.2
    have hor := unitNormB_orthonormal hK.posSemidef hgram hi hj
    have hτ_eq :
        (τ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ =
          τ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk_le⟩) ↔ i = j := by
      constructor
      · intro h; exact Fin.ext (Fin.mk.inj (τ.injective h))
      · intro h; subst h; rfl
    simpa only [q, hτ_eq] using hor
  have hpref : ∀ r : ℕ, ∀ hr : r ≤ k,
      ∑ j : Fin r, a_vec ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ ≤
        ∑ j : Fin r, b_vec ⟨j.1, Nat.lt_of_lt_of_le j.2 hr⟩ := by
    intro r hr
    let Qr : Matrix (Fin d) (Fin r) ℝ :=
      Matrix.of fun p i ↦ q ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ p
    have hQr : Qrᵀ * Qr = 1 := by
      ext p s
      simp only [Qr, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      have hor := horth_q ⟨p.1, Nat.lt_of_lt_of_le p.2 hr⟩ ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩
      have hij : (⟨p.1, Nat.lt_of_lt_of_le p.2 hr⟩ : Fin k) =
          ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩ ↔ p = s := by
        constructor
        · intro h; exact Fin.ext (Fin.mk.inj h)
        · intro h; subst h; rfl
      simpa only [dotProduct, hij] using hor
    exact poincare_prefix_trace_le (hr.trans hk_le) hK.isHermitian hQr
  have hray_q : ∀ i : Fin k, q i ⬝ᵥ (K *ᵥ q i) =
      σSq ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ :=
    abel_sum_eq_implies_eq hm_santi hm_pos hpref heq_abel
  have heig_q := eigenvectors_of_orthonormal_rayleigh_eq hk_le hK.isHermitian hdist horth_q hray_q
  intro j hj
  have hyj_pos : 0 < y j := by
    dsimp only [y]
    rw [latentVariances_eq_dotProduct]
    simpa using hK.re_dotProduct_pos hj
  have hy'_pos : 0 < y' (τ.symm j) := by
    rw [hy'_eq, Function.comp_apply, Equiv.apply_symm_apply]; exact hyj_pos
  have hjk : (τ.symm j).1 < k := (hk_iff (τ.symm j)).mp hy'_pos
  set i₀ : Fin k := ⟨(τ.symm j).1, hjk⟩
  have hτi₀ : τ ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hk_le⟩ = j := by
    have : (⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hk_le⟩ : Fin d) = τ.symm j := Fin.ext rfl
    rw [this, Equiv.apply_symm_apply]
  have hq_eig : K *ᵥ unitNormB K W j =
      σSq ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hk_le⟩ • unitNormB K W j := by
    have hq_eq : q i₀ = unitNormB K W j := by dsimp only [q]; rw [hτi₀]
    simpa only [hq_eq] using heig_q i₀
  have hcol_eq : (fun r ↦ W r j) =
      Real.sqrt (y j) • (Matrix.posDefInvSqrt K *ᵥ unitNormB K W j) := by
    have hunit : unitNormB K W j =
        (Real.sqrt (y j))⁻¹ • (fun r ↦ (Matrix.covSqrt K * W) r j) :=
      unitNormB_of_pos hyj_pos
    have hinv_cancel : (Real.sqrt (y j)) * (Real.sqrt (y j))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hyj_pos).ne'
    have hcov_col : (fun r ↦ (Matrix.covSqrt K * W) r j) = Matrix.covSqrt K *ᵥ (fun r ↦ W r j) :=
      rfl
    rw [hunit, Matrix.mulVec_smul, smul_smul, hinv_cancel, one_smul, hcov_col,
      Matrix.mulVec_mulVec, hK.posDefInvSqrt_mul_covSqrt, Matrix.one_mulVec]
  refine ⟨σSq ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hk_le⟩, ?_⟩
  rw [hcol_eq, Matrix.mulVec_smul, eigenvector_posDefInvSqrt hK hq_eig, smul_comm]

/-- **Optimal autoencoding under Schur-concave and strictly Schur-concave constraints**:
1. For `K.PosDef`, `0 < noiseVar`, and Schur-concave `ρ` on `nonnegOrthant d`, any feasible encoder
   `W` is dominated in MMSE by a feasible diagonal-eigenbasis encoder `U * diagonal s` whose
   nonzero columns are eigenvectors of `K`.
2. If additionally `ρ` is strictly Schur-concave and continuous on `nonnegOrthant d` and `K` has
   distinct eigenvalues (`StrictAnti (sortedEigenvalues hK.isHermitian)`), then every optimal
   encoder `W` has `Wᵀ * K * W` diagonal and all nonzero columns aligned with eigenvectors of `K`.
-/
theorem thm_diagisoptimal {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosDef)
    {noiseVar : ℝ} (hσ : 0 < noiseVar) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : IsSchurConcaveOn (nonnegOrthant d) ρ) (R : ℝ) :
    (∀ W : Matrix (Fin d) (Fin d) ℝ, IsRateFeasible K ρ R W →
      ∃ s : Fin d → ℝ,
        let Wstar := sortedEigenMatrix hK.isHermitian * diagonal s
        IsRateFeasible K ρ R Wstar ∧
          mmseObj K noiseVar Wstar ≤ mmseObj K noiseVar W ∧
          NonzeroColsAreEigenvectors K Wstar) ∧
    (StrictAnti (sortedEigenvalues hK.isHermitian) →
      IsStrictlySchurConcaveOn (nonnegOrthant d) ρ →
      ContinuousOn ρ (nonnegOrthant d) →
      ∀ W : Matrix (Fin d) (Fin d) ℝ, IsOptimalEncoder K noiseVar ρ R W →
        Wᵀ * K * W = diagonal (latentVariances K W) ∧ NonzeroColsAreEigenvectors K W) := by
  refine ⟨fun W hW ↦ exists_diag_encoder_le_mmseObj hK hσ hρ hW, ?_⟩
  intro hdist hρ_sc hρ_cont W hopt
  exact ⟨gram_eq_diagonal_of_isOptimalEncoder hK hσ hρ_sc hρ_cont hopt,
    thm_diagisoptimal_eigenvectors hK hdist hσ hρ_sc hρ_cont hopt⟩

end EigenvectorInductionAndMainTheorem

end Papers.arxiv_2106_02796

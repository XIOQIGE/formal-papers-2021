module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.LeftShapeBounds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left-Shapes Conditioning Bound (`lem:left-right-sep-conditioned`, `well-conditioned-L.tex`)

Assembly of `lem:left-right-sep-conditioned` (`well-conditioned-L.tex:1-92`), proving that the
sparse left-ribbon sum matrix `L := sparseAugLeftSumMatrix n d D_V k p ω` satisfies
`((1 / 8) * W_L ^ (-(d : ℝ))) • π ⪯ L * Lᵀ` with high probability, using increasing level weights
`w_j = W_L^{-(d - j)} ∈ (0, 1]` (fixing the orientation typo `k^{d - j}` in
`well-conditioned-L.tex:88`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Assembly of `lem:left-right-sep-conditioned` -/

/-- `A * Aᵀ` is positive semidefinite for any real square matrix `A`. -/
private lemma posSemidef_mul_transpose_self {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    (A * Aᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- `(c • (A * Aᵀ)).PosSemidef` for `0 ≤ c`. -/
private lemma posSemidef_smul_mul_transpose_self {m : Type*} [Fintype m] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix m m ℝ) : (c • (A * Aᵀ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hnn := (posSemidef_mul_transpose_self A).dotProduct_mulVec_nonneg x
    exact mul_nonneg hc (by simpa using hnn)

/-- Level-`r` projector monotonicity: `c₁ ≤ c₂ → c₁ • π_r ⪯ c₂ • π_r`. -/
private lemma indepProjMatrixCard_smul_loewnerLe (n d r : ℕ) (ω : NonDiagEdge n → Bool)
    {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    LoewnerLe (c₁ • indepProjMatrixCard n d r ω) (c₂ • indepProjMatrixCard n d r ω) := by
  rw [loewnerLe_iff]
  have hsub : c₂ • indepProjMatrixCard n d r ω - c₁ • indepProjMatrixCard n d r ω =
      (c₂ - c₁) • indepProjMatrixCard n d r ω := by ext I K; simp; ring
  rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [indepProjMatrixCard_eq_diagonal]; simp, fun x ↦ ?_⟩
  rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (sub_nonneg.mpr hle) ?_
  rw [indepProjMatrixCard_eq_diagonal]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  split_ifs
  · rw [indSetIndicator_eq_ite]; split_ifs <;> nlinarith [mul_self_nonneg (x S)]
  · simp

/-- Single-orbit weighted cross-term bound in the core regime. -/
private lemma cross_term_weighted_proj {n d i j : ℕ} {W_L cO : ℝ} (ω : NonDiagEdge n → Bool)
    (hWL : 0 < W_L) (hcO : 0 < cO) (hj_le_i : j ≤ i) (hi_le_d : i ≤ d) (hj_le_d : j ≤ d)
    (M : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hP1M : indepProjMatrixCard n d i ω * M = M)
    (hnorm : matOpNorm M ≤ W_L ^ (((i - j : ℕ) : ℝ) / 2) / (4 * cO)) :
    let w : ℕ → ℝ := fun r ↦ W_L ^ (-(((d - r : ℕ) : ℝ)))
    LoewnerLe (-(w j) • (M * (indepProjMatrixCard n d j ω)ᵀ + indepProjMatrixCard n d j ω * Mᵀ))
      ((w i / (4 * cO)) • indepProjMatrixCard n d i ω +
        (w j / (4 * cO)) • indepProjMatrixCard n d j ω) := by
  intro w
  have hw_pos : ∀ r, 0 < w r := fun r ↦ Real.rpow_pos_of_pos hWL _
  let B_O : ℝ := W_L ^ (((i - j : ℕ) : ℝ) / 2) / (4 * cO)
  have hBO_pos : 0 < B_O := by dsimp only [B_O]; positivity
  let a : ℝ := Real.sqrt (w i / (4 * cO)) / B_O
  let b : ℝ := Real.sqrt (w j / (4 * cO))
  have hab : a * b = w j := by
    dsimp only [a, b, B_O]
    have hprod : Real.sqrt (w i / (4 * cO)) * Real.sqrt (w j / (4 * cO)) =
        Real.sqrt (w i * w j) / (4 * cO) := by
      rw [← Real.sqrt_mul (by positivity),
        show w i / (4 * cO) * (w j / (4 * cO)) = (w i * w j) / (4 * cO) ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hwiwj : Real.sqrt (w i * w j) = w j * W_L ^ (((i - j : ℕ) : ℝ) / 2) := by
      dsimp only [w]
      rw [← Real.rpow_add hWL, Real.sqrt_eq_rpow, ← Real.rpow_mul hWL.le,
        ← Real.rpow_add hWL]
      congr 1
      have h1 : ((d - i : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) := Nat.cast_sub hi_le_d
      have h2 : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub hj_le_d
      have h3 : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hj_le_i
      linarith
    rw [div_mul_eq_mul_div, hprod, hwiwj]
    field_simp [hcO.ne', (Real.rpow_pos_of_pos hWL _).ne']
  have hcr := cross_term_loewnerLe_proj (M := M) (N := indepProjMatrixCard n d j ω)
    (P₁ := indepProjMatrixCard n d i ω) (P₂ := indepProjMatrixCard n d j ω)
    (indepProjMatrixCard_transpose n d i ω) (indepProjMatrixCard_mul_self n d i ω) hP1M
    (indepProjMatrixCard_transpose n d j ω) (indepProjMatrixCard_mul_self n d j ω)
    (indepProjMatrixCard_mul_self n d j ω) (a := a) (b := b)
  rw [hab] at hcr
  have ha2 : a ^ 2 * (matOpNorm M) ^ 2 ≤ w i / (4 * cO) := by
    have ha2_eq : a ^ 2 * B_O ^ 2 = w i / (4 * cO) := by
      dsimp only [a]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hBO_pos.ne'), Real.sq_sqrt (by positivity)]
    calc a ^ 2 * (matOpNorm M) ^ 2
        ≤ a ^ 2 * B_O ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (matOpNorm_nonneg _) hnorm 2) (sq_nonneg a)
      _ = w i / (4 * cO) := ha2_eq
  have hb2 : b ^ 2 * (matOpNorm (indepProjMatrixCard n d j ω)) ^ 2 ≤ w j / (4 * cO) := by
    have hb2_eq : b ^ 2 = w j / (4 * cO) := Real.sq_sqrt (by positivity)
    have h1 : (matOpNorm (indepProjMatrixCard n d j ω)) ^ 2 ≤ 1 := by
      have := matOpNorm_indepProjMatrixCard_le_one n d j ω
      have := matOpNorm_nonneg (indepProjMatrixCard n d j ω)
      nlinarith
    calc b ^ 2 * (matOpNorm (indepProjMatrixCard n d j ω)) ^ 2
        ≤ b ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
      _ = w j / (4 * cO) := by rw [mul_one, hb2_eq]
  exact loewnerLe_trans hcr (loewnerLe_add
    (indepProjMatrixCard_smul_loewnerLe n d i ω ha2)
    (indepProjMatrixCard_smul_loewnerLe n d j ω hb2))

/-- Matrix PSD splitting identity: for any real matrices `A, B`,
`(1 / 2) • (A * Aᵀ) - B * Bᵀ ⪯ (A + B) * (A + B)ᵀ`. -/
private lemma add_mul_transpose_ge_half_sub {m : Type*} [Fintype m]
    (A B : Matrix m m ℝ) :
    LoewnerLe ((1 / 2 : ℝ) • (A * Aᵀ) - B * Bᵀ) ((A + B) * (A + B)ᵀ) := by
  rw [loewnerLe_iff]
  let C := A + (2 : ℝ) • B
  have hdiff : (A + B) * (A + B)ᵀ - ((1 / 2 : ℝ) • (A * Aᵀ) - B * Bᵀ) =
      (1 / 2 : ℝ) • (C * Cᵀ) := by
    ext i j
    simp only [C, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  exact posSemidef_smul_mul_transpose_self (by norm_num) C

/-- Combine a core Loewner lower bound `(1/2) c • π ⪯ L_core L_coreᵀ` with a high-excess norm
bound `‖L_high‖² ≤ (1/8) c` (with `π * L_high = L_high`) to obtain `(1/8) c • π ⪯ L Lᵀ`. -/
private lemma combine_core_high_loewner {n d : ℕ} {c : ℝ} (ω : NonDiagEdge n → Bool)
    (L L_core L_high : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hsplit : L = L_core + L_high) (hpi : indepProjMatrix n d ω * L_high = L_high)
    (hcore : LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω) (L_core * L_coreᵀ))
    (hhigh : (matOpNorm L_high) ^ 2 ≤ (1 / 8 : ℝ) * c) :
    LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L * Lᵀ) := by
  have h1 := loewnerLe_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) hcore
  rw [smul_smul] at h1
  have h2 := mul_transpose_self_loewnerLe_proj L_high (indepProjMatrix n d ω)
    (indepProjMatrix_transpose n d ω) (indepProjMatrix_mul_self n d ω) hpi
  have h2' : LoewnerLe (L_high * L_highᵀ) (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) := by
    refine loewnerLe_trans h2 ?_
    rw [loewnerLe_iff]
    have hsub : ((1 / 8 : ℝ) * c) • indepProjMatrix n d ω -
        (matOpNorm L_high) ^ 2 • indepProjMatrix n d ω =
        ((1 / 8 : ℝ) * c - (matOpNorm L_high) ^ 2) • indepProjMatrix n d ω := by
      ext I K; simp; ring
    rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [indepProjMatrix_eq_diagonal]; simp, fun x ↦ ?_⟩
    rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine mul_nonneg (sub_nonneg.mpr hhigh) ?_
    rw [indepProjMatrix_eq_diagonal]
    simp only [Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_nonneg fun S _ ↦ ?_
    rw [indSetIndicator_eq_ite]; split_ifs <;> nlinarith [mul_self_nonneg (x S)]
  have hsub_loew : LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω)
      ((1 / 2 : ℝ) • (L_core * L_coreᵀ) - L_high * L_highᵀ) := by
    rw [loewnerLe_iff] at h1 h2' ⊢
    have hEq : ((1 / 2 : ℝ) • (L_core * L_coreᵀ) - L_high * L_highᵀ) -
          ((1 / 8 : ℝ) * c) • indepProjMatrix n d ω =
        ((1 / 2 : ℝ) • (L_core * L_coreᵀ) -
          ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * c)) • indepProjMatrix n d ω) +
        (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω - L_high * L_highᵀ) := by
      ext I K; simp; ring
    rw [hEq]
    exact Matrix.PosSemidef.add h1 h2'
  rw [hsplit]
  exact loewnerLe_trans hsub_loew (add_mul_transpose_ge_half_sub L_core L_high)

/-- Union-bound combination for `left_shapes_well_conditioned`: combines core Loewner failure
probability `< ε` and high-excess norm failure probability `< ε` into `< 2 * ε`. -/
private lemma combine_core_high_prob {n d : ℕ} {p ε c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (L L_core L_high : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hsplit : ∀ ω, L ω = L_core ω + L_high ω)
    (hpi : ∀ ω, indepProjMatrix n d ω * L_high ω = L_high ω)
    (hcore_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ (¬ LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω) (L_core ω * (L_core ω)ᵀ))
        (Classical.propDecidable _) 1 0) < ε)
    (hhigh_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ ((1 / 8 : ℝ) * c < (matOpNorm (L_high ω)) ^ 2)
        (Classical.propDecidable _) 1 0) < ε) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ (¬ LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L ω * (L ω)ᵀ))
        (Classical.propDecidable _) 1 0) < 2 * ε := by
  classical
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if ¬ LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L ω * (L ω)ᵀ)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if ¬ LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω) (L_core ω * (L_core ω)ᵀ)
        then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / 8 : ℝ) * c < (matOpNorm (L_high ω)) ^ 2 then (1 : ℝ) else 0) :=
    calc Cslib.BitString.bernoulliAverage p (fun ω ↦
          if ¬ LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L ω * (L ω)ᵀ)
          then (1 : ℝ) else 0)
        ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦
          if ¬ LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω) (L_core ω * (L_core ω)ᵀ) ∨
            (1 / 8 : ℝ) * c < (matOpNorm (L_high ω)) ^ 2
          then (1 : ℝ) else 0) := by
          refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
          by_cases h : ¬ LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L ω * (L ω)ᵀ)
          · have hdisj : ¬ LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω)
                (L_core ω * (L_core ω)ᵀ) ∨ (1 / 8 : ℝ) * c < (matOpNorm (L_high ω)) ^ 2 := by
              by_contra hboth; push Not at hboth
              exact h (combine_core_high_loewner ω (L ω) (L_core ω) (L_high ω) (hsplit ω) (hpi ω)
                hboth.1 hboth.2)
            rw [ite_eq_left h, ite_eq_left hdisj]
          · rw [ite_eq_right h]; split_ifs <;> norm_num
      _ ≤ _ := by
          rw [← Cslib.BitString.bernoulliAverage_add]
          refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
          split_ifs with h12 h1 h2 <;> first | exact (h12.elim (fun h ↦ h h1) h2).elim | norm_num
  have hL_eq : Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (¬ LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L ω * (L ω)ᵀ))
          (Classical.propDecidable _) 1 0) =
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if ¬ LoewnerLe (((1 / 8 : ℝ) * c) • indepProjMatrix n d ω) (L ω * (L ω)ᵀ)
        then (1 : ℝ) else 0) := by congr 1; funext ω; simp
  have hC_eq : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if ¬ LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω) (L_core ω * (L_core ω)ᵀ)
        then (1 : ℝ) else 0) =
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (¬ LoewnerLe (((1 / 2 : ℝ) * c) • indepProjMatrix n d ω) (L_core ω * (L_core ω)ᵀ))
          (Classical.propDecidable _) 1 0) := by congr 1; funext ω; simp
  linarith

/-- Frobenius + Markov helper for a finite sum of orbit matrices. -/
private lemma high_frob_markov {n d : ℕ} {ι : Type*} {p ε δ_frob c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hc : 0 < c) (hδ_pos : 0 ≤ δ_frob)
    (hδ_c : δ_frob ^ 2 ≤ 10 * ε * c)
    (S : Finset ι) (M : ι → (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (invW : ι → ℝ) (hsum_inv : ∑ i ∈ S, invW i ≤ 1 / 10)
    (hterm : ∀ i ∈ S, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
      Matrix.trace (M i ω * (M i ω)ᵀ))) ≤ δ_frob * invW i) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ ((1 / 8 : ℝ) * c < (matOpNorm (∑ i ∈ S, M i ω)) ^ 2)
        (Classical.propDecidable _) 1 0) < ε := by
  classical
  have htr_le : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace ((∑ i ∈ S, M i ω) * (∑ i ∈ S, M i ω)ᵀ)) ≤ (δ_frob / 10) ^ 2 := by
    have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
      (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
      (fun ω ↦ by
        unfold Cslib.BitString.bernoulliWeight
        exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
      S M
    have hsum_le : ∑ i ∈ S, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (M i ω * (M i ω)ᵀ))) ≤ δ_frob / 10 := by
      calc ∑ i ∈ S, _
          ≤ ∑ i ∈ S, δ_frob * invW i := Finset.sum_le_sum hterm
        _ = δ_frob * ∑ i ∈ S, invW i := (Finset.mul_sum _ _ _).symm
        _ ≤ δ_frob * (1 / 10) := mul_le_mul_of_nonneg_left hsum_inv hδ_pos
        _ = δ_frob / 10 := by ring
    exact hfrob2.trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2)
  have hsq_exp : Cslib.BitString.bernoulliAverage p (fun ω ↦
        (matOpNorm (∑ i ∈ S, M i ω)) ^ 2) ≤ ε * ((1 / 8 : ℝ) * c) := by
    have hpt : ∀ ω, (matOpNorm (∑ i ∈ S, M i ω)) ^ 2 ≤
        Matrix.trace ((∑ i ∈ S, M i ω) * (∑ i ∈ S, M i ω)ᵀ) := fun ω ↦ by
      simpa using matOpNorm_pow_two_mul_le_trace_pow (∑ i ∈ S, M i ω) (q := 1) le_rfl
    have h1 := (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le hpt).trans htr_le
    have h2 : (δ_frob / 10) ^ 2 ≤ ε * ((1 / 8 : ℝ) * c) := by
      have hpos : 0 ≤ ε * c := by positivity
      have hre1 : (δ_frob / 10) ^ 2 = δ_frob ^ 2 / 100 := by ring
      have hre2 : ε * ((1 / 8 : ℝ) * c) = (1 / 8 : ℝ) * (ε * c) := by ring
      have hre3 : 10 * ε * c = 10 * (ε * c) := by ring
      rw [hre1, hre2]; rw [hre3] at hδ_c; linarith
    exact h1.trans h2
  exact bernoulliAverage_markov_lt hp0.le hp1.le
    (f := fun ω ↦ (matOpNorm (∑ i ∈ S, M i ω)) ^ 2) (fun _ ↦ sq_nonneg _)
    (t := (1 / 8 : ℝ) * c) (by positivity) hε hsq_exp

/-- **Lemma (`lem:left-right-sep-conditioned`, `well-conditioned-L.tex:1-92`)**:
under the spectral-norm, Frobenius, and level-weight hypotheses for `W_L ≥ 1`, with failure
probability strictly less than `2 * ε`,
`((1 / 8) * W_L ^ (-(d : ℝ))) • π ⪯ L^{sparse} * (L^{sparse})ᵀ`. -/
theorem left_shapes_well_conditioned {n d D_V C : ℕ} {k p ε M_m δ_frob W_L : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hdDV : d ≤ D_V) (hC : 4 ≤ C)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ_pos : 0 ≤ δ_frob)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hWL_ge1 : 1 ≤ W_L)
    (hWL : (1280 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * M_m * (d : ℝ) * cBase d C) ^ 2 * k ≤ W_L)
    (hδ_bound : (Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hδ_WL : δ_frob ^ 2 ≤ 10 * ε * W_L ^ (-(d : ℝ)))
    (hdecay_core : (640 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
        (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_frob : 80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ (¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          (sparseAugLeftSumMatrix n d D_V k p ω * (sparseAugLeftSumMatrix n d D_V k p ω)ᵀ))
        (Classical.propDecidable _) 1 0) < 2 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hWL_pos : 0 < W_L := by linarith
  -- Partition `9`-sparse left ribbons into trivial and nontrivial, and collapse nontrivial into
  -- orbits.
  let 𝒮_all : Finset (AugRibbon n) := (augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)
  let 𝒮_triv : Finset (AugRibbon n) := 𝒮_all.filter fun R ↦ R.toRibbon.IsTrivial
  let 𝒮_nt : Finset (AugRibbon n) := 𝒮_all.filter fun R ↦ ¬ R.toRibbon.IsTrivial
  have h𝒮_nt_inv : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n),
      R.mapPerm σ ∈ 𝒮_nt ↔ R ∈ 𝒮_nt := by
    intro σ R
    have hsp : (R.mapPerm σ).IsSparse 9 ↔ R.IsSparse 9 := by
      simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
        Finset.card_map]
    have htriv : (R.mapPerm σ).toRibbon.IsTrivial ↔ R.toRibbon.IsTrivial := by
      simp only [Ribbon.isTrivial_iff, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_A, Ribbon.mapPerm_B, Ribbon.mapPerm_E]
      have hinj : ∀ s t : Finset (Fin n), s.map σ.toEmbedding = t.map σ.toEmbedding ↔ s = t :=
        fun s t ↦ ⟨fun h ↦ Finset.map_injective σ.toEmbedding h, fun h ↦ h ▸ rfl⟩
      rw [hinj, hinj, Multiset.map_eq_zero]
    simp only [𝒮_nt, 𝒮_all, Finset.mem_filter, mem_augLeftSet_mapPerm σ, hsp, htriv]
  let orbits := 𝒮_nt.image fun R ↦ (AugShape.ofRibbon R).ribbons n
  have horb_ne : ∀ O : {x // x ∈ orbits}, O.1.Nonempty := fun O ↦ by
    obtain ⟨R, _, hEq⟩ := Finset.mem_image.mp O.2
    exact ⟨R, hEq ▸ AugShape.mem_ofRibbon_ribbons R⟩
  let rep : {x // x ∈ orbits} → AugRibbon n := fun O ↦ AugShape.orbitRep O.1 (horb_ne O)
  let shp : {x // x ∈ orbits} → AugShape := fun O ↦ AugShape.ofRibbon (rep O)
  let wt : {x // x ∈ orbits} → ℝ := fun O ↦
    leftCondWeight n d D_V k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)
  have hrep_mem : ∀ O : {x // x ∈ orbits}, rep O ∈ 𝒮_nt := fun O ↦ by
    obtain ⟨R₁, hR₁, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
    rw [AugShape.ofRibbon_embed R₁] at h1
    rw [h1] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact hσ ▸ (h𝒮_nt_inv σ R₁).mpr hR₁
  have horb_eq : ∀ O : {x // x ∈ orbits}, (shp O).ribbons n = O.1 := fun O ↦ by
    obtain ⟨R₁, _, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
    rw [AugShape.ofRibbon_embed R₁] at h1
    rw [h1] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ (rep O)).mpr ⟨σ, hσ⟩).symm.trans hEq
  have hshp_noniso : ∀ O₁ O₂ : {x // x ∈ orbits}, (shp O₁).IsIso (shp O₂) → O₁ = O₂ := by
    intro O₁ O₂ hiso; by_contra hne
    have hneVal : (shp O₁).ribbons n ≠ (shp O₂).ribbons n := by
      rw [horb_eq O₁, horb_eq O₂]; exact fun h ↦ hne (Subtype.ext h)
    exact ofRibbon_noniso_of_orbit_ne hneVal hiso
  have hshp_inj : Function.Injective shp := fun O₁ O₂ hEq ↦
    hshp_noniso O₁ O₂ (hEq ▸ ⟨AugShape.Iso.refl _⟩)
  have hshp_perm : ∀ O : {x // x ∈ orbits}, (shp O).IsPermissibleShape d := fun O ↦ by
    have hRm := (Finset.mem_filter.mp (Finset.mem_filter.mp (hrep_mem O)).1).1
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hRm
    simpa only [shp, ← hEq] using ofRibbon_isPermissibleShape_of_left hL₀
  have hshp_nt : ∀ O : {x // x ∈ orbits},
      1 ≤ (shp O).nonABVerts.card ∧ (shp O).nonABVerts.card ≤ D_V := fun O ↦ by
    obtain ⟨hRall, hRnt⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨hRm, _⟩ := Finset.mem_filter.mp hRall
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hRm
    have hL₀v := (Finset.mem_filter.mp hL₀).1
    have hL₀sk := (Finset.mem_filter.mp hL₀).2
    have hRperm := augLeftOfMid_isPermissible (Finset.mem_filter.mp hL₀v).2 hL₀sk
    have hVle := (mem_properRibbonsLe.mp (Finset.mem_filter.mp hL₀v).1).2.2.2
    refine ⟨?_, ?_⟩
    · rw [ofRibbon_nonABVerts_card]
      by_contra hlt
      have h0 : (rep O).nonABVerts = ∅ := Finset.card_eq_zero.mp (by omega)
      have hVA : (rep O).V = (rep O).A := Finset.Subset.antisymm (fun x hx ↦ by
        by_contra hxA
        have hxnab : x ∈ (rep O).nonABVerts :=
          Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxA (Finset.mem_inter.mp h).1⟩
        rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) (rep O).hA
      have hVB : (rep O).V = (rep O).B := Finset.Subset.antisymm (fun x hx ↦ by
        by_contra hxB
        have hxnab : x ∈ (rep O).nonABVerts :=
          Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxB (Finset.mem_inter.mp h).2⟩
        rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) (rep O).hB
      have hRperm' : (rep O).IsPermissible := hEq ▸ hRperm
      have hE0 : (rep O).E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦
        hRperm'.2.2.2.1 e (hRperm'.2.1 (mem_edgesInside.mpr fun v hv ↦
          hVA ▸ (rep O).hE e he v hv)) he
      exact hRnt ⟨hVA, hVB, hE0⟩
    · rw [ofRibbon_nonABVerts_card]
      have hle : (rep O).nonABVerts.card ≤ (rep O).V.card := Finset.card_le_card Finset.sdiff_subset
      have hVeq : (rep O).V = L₀.V := by rw [← hEq]; rfl
      rw [hVeq] at hle; exact hle.trans hVle
  have hsum_inv_c : ∀ S : Finset {x // x ∈ orbits},
      ∑ O ∈ S, (cFunction d D_V C 10 (shp O))⁻¹ ≤ 1 / 10 := fun S ↦ by
    have hinj : Set.InjOn shp (S : Set {x // x ∈ orbits}) := fun x _ y _ h ↦ hshp_inj h
    rw [← Finset.sum_image (f := fun α ↦ (cFunction d D_V C 10 α)⁻¹) hinj]
    exact sum_inv_cFunction_le hd hDV hC (by omega) (S.image shp)
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact hshp_perm O)
      (fun α hα β hβ hi ↦ by
        obtain ⟨O₁, _, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨O₂, _, rfl⟩ := Finset.mem_image.mp hβ
        exact congrArg shp (hshp_noniso O₁ O₂ hi))
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact hshp_nt O)
  have hR_perm_orb : ∀ O : {x // x ∈ orbits}, ∀ R ∈ (shp O).ribbons n, R.IsPermissible := by
    intro O R hR
    have hmem : R ∈ (shp O).ribbons n := hR
    rw [AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
      AugShape.ofRibbon_embed (rep O)] at hmem
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hmem
    have hRm : (rep O).mapPerm σ ∈ augLeftSet n d D_V :=
      (mem_augLeftSet_mapPerm σ _).mpr
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hrep_mem O)).1).1
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hRm
    exact hEq ▸ augLeftOfMid_isPermissible (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
      (Finset.mem_filter.mp hL₀).2
  -- Collapse `𝒮_nt` into orbits:
  have hnt_collapse : ∀ ω : NonDiagEdge n → Bool,
      ∑ R ∈ 𝒮_nt, leftCondWeight n d D_V k p R • R.subMatrix d p ω =
        ∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω := by
    intro ω
    have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒮_nt) (t := orbits)
      (g := fun R ↦ (AugShape.ofRibbon R).ribbons n) (fun R hR ↦ Finset.mem_image_of_mem _ hR)
      (fun R ↦ leftCondWeight n d D_V k p R • R.subMatrix d p ω)
    rw [← hfib, ← Finset.sum_attach orbits]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    have hfilt : 𝒮_nt.filter (fun R ↦ (AugShape.ofRibbon R).ribbons n = O.1) =
      (shp O).ribbons n := by
      ext R; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hEq⟩; rw [horb_eq O, ← hEq]; exact AugShape.mem_ofRibbon_ribbons R
      · intro hR
        rw [AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
          AugShape.ofRibbon_embed (rep O)] at hR
        obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
        refine ⟨(h𝒮_nt_inv σ (rep O)).mpr (hrep_mem O), ?_⟩
        exact ((AugShape.ofRibbon_ribbons_eq_iff (rep O) _).mpr ⟨σ, rfl⟩).symm.trans (horb_eq O)
    rw [hfilt]
    have hconst : ∀ R ∈ (shp O).ribbons n,
        leftCondWeight n d D_V k p R • R.subMatrix d p ω =
          leftCondWeight n d D_V k p (rep O) • R.subMatrix d p ω := fun R hR ↦ by
      rw [AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
        AugShape.ofRibbon_embed (rep O)] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      rw [leftCondWeight_mapPerm]
    rw [Finset.sum_congr rfl hconst, ← Finset.smul_sum,
      (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul]
    have haut_ne : (Fintype.card (shp O).autGroup : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    dsimp only [wt]; rw [div_mul_cancel₀ _ haut_ne]
  -- Split `orbits.attach` into core and high-excess:
  let O_core := orbits.attach.filter fun O ↦
    (shp O).nonABVerts.card ≤ C * d ∨ (shp O).E.card ≤ (shp O).nonABVerts.card + C * d
  let O_high := orbits.attach.filter fun O ↦
    C * d < (shp O).nonABVerts.card ∧ (shp O).nonABVerts.card + C * d < (shp O).E.card
  let M_orb : {x // x ∈ orbits} → (NonDiagEdge n → Bool) →
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
    fun O ω ↦ wt O • (shp O).subGraphMatrix n d p ω
  let L_core_j : ℕ → (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun j ω ↦
    indepProjMatrixCard n d j ω +
      ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j), M_orb O ω
  let L_core : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun ω ↦
    ∑ j ∈ Finset.range (d + 1), L_core_j j ω
  let L_high : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun ω ↦
    ∑ O ∈ O_high, M_orb O ω
  have hL_split : ∀ ω, sparseAugLeftSumMatrix n d D_V k p ω = L_core ω + L_high ω := fun ω ↦ by
    rw [sparseAugLeftSumMatrix_eq]
    have hdisj1 : Disjoint 𝒮_triv 𝒮_nt := Finset.disjoint_left.mpr fun R h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun1 : 𝒮_triv ∪ 𝒮_nt = 𝒮_all := by
      ext R; simp only [𝒮_triv, 𝒮_nt, Finset.mem_union, Finset.mem_filter]; tauto
    change ∑ R ∈ 𝒮_all, _ = _
    rw [← hun1, Finset.sum_union hdisj1, hnt_collapse ω]
    have htriv_sum : ∑ R ∈ 𝒮_triv, leftCondWeight n d D_V k p R • R.subMatrix d p ω =
        indepProjMatrix n d ω := by
      have hfib_triv := Finset.sum_fiberwise_of_maps_to (s := 𝒮_triv) (t := Finset.range (d + 1))
        (g := fun R ↦ R.B.card) (fun R hR ↦ by
          have hRm := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
          obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hRm
          have hBd := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hL₀).1).1).2.2.1
          have hBeq : (augLeftOfMid L₀).B = L₀.B := rfl
          rw [hBeq]; exact Finset.mem_range.mpr (by omega))
        (fun R ↦ leftCondWeight n d D_V k p R • R.subMatrix d p ω)
      rw [← hfib_triv, indepProjMatrix_eq_sum_card]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfilt_eq : 𝒮_triv.filter (fun R ↦ R.B.card = j) =
          (augLeftSet n d D_V).filter fun R ↦ R.IsSparse 9 ∧ R.toRibbon.IsTrivial ∧
            R.B.card = j := by
        ext R; simp only [𝒮_triv, 𝒮_all, Finset.mem_filter]; tauto
      rw [hfilt_eq]
      have hw1 : ∀ R ∈ (augLeftSet n d D_V).filter
            (fun R ↦ R.IsSparse 9 ∧ R.toRibbon.IsTrivial ∧ R.B.card = j),
          leftCondWeight n d D_V k p R • R.subMatrix d p ω = R.subMatrix d p ω := by
        intro R hR
        obtain ⟨hRm, _, ⟨hVA, hVB, hE0⟩, _⟩ := Finset.mem_filter.mp hR
        obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hRm
        have hAd := (mem_properRibbonsLe.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hL₀).1).1).2.1
        have hL₀eq : L₀ = trivialRibbon L₀.V := Ribbon.ext rfl hE0 hVA.symm hVB.symm
        rw [hL₀eq, leftCondWeight_trivial hdDV k p ⟨L₀.V, hVA.symm ▸ hAd⟩, one_smul]
      rw [Finset.sum_congr rfl hw1]
      exact (Finset.sum_congr (by ext R; simp) fun _ _ ↦ rfl).trans
        (sum_trivial_augLeft_eq_indepProjMatrixCard hdDV p ω)
    have hdisj2 : Disjoint O_core O_high := Finset.disjoint_left.mpr fun O h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases h1' with h | h <;> omega
    have hun2 : O_core ∪ O_high = orbits.attach := by
      ext O; simp only [O_core, O_high, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h1 : (shp O).nonABVerts.card ≤ C * d
        · exact Or.inl ⟨h, Or.inl h1⟩
        · by_cases h2 : (shp O).E.card ≤ (shp O).nonABVerts.card + C * d
          · exact Or.inl ⟨h, Or.inr h2⟩
          · exact Or.inr ⟨h, by omega, by omega⟩
    have hfib_core : ∑ O ∈ O_core, M_orb O ω =
        ∑ j ∈ Finset.range (d + 1),
          ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j), M_orb O ω := by
      exact (Finset.sum_fiberwise_of_maps_to (s := O_core) (t := Finset.range (d + 1))
        (g := fun O ↦ (shp O).V.card)
        (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_perm O).2.2.1))
        (fun O ↦ M_orb O ω)).symm
    rw [htriv_sum, ← hun2, Finset.sum_union hdisj2]
    dsimp only [L_core, L_core_j, L_high]
    rw [Finset.sum_add_distrib, ← indepProjMatrix_eq_sum_card, ← hfib_core, add_assoc]
  -- Orthogonality of `L_core_j` across distinct `j`:
  have hcore_orth : ∀ ω, L_core ω * (L_core ω)ᵀ =
      ∑ j ∈ Finset.range (d + 1), L_core_j j ω * (L_core_j j ω)ᵀ := fun ω ↦ by
    have hzero : ∀ j₁ ∈ Finset.range (d + 1), ∀ j₂ ∈ Finset.range (d + 1), j₁ ≠ j₂ →
        L_core_j j₁ ω * (L_core_j j₂ ω)ᵀ = 0 := by
      intro j₁ _ j₂ _ hne
      have hcol : ∀ (j : ℕ) (I J : SubsetsLe n d), J.1.card ≠ j → (L_core_j j ω) I J = 0 := by
        intro j I J hJne
        simp only [L_core_j, Matrix.add_apply, Matrix.sum_apply, M_orb, Matrix.smul_apply,
          smul_eq_mul, indepProjMatrixCard_eq_diagonal, Matrix.diagonal_apply]
        have hdiag : (if I = J then if I.1.card = j then indSetIndicator (edgesInside I.1) ω
            else 0 else 0) = 0 := by
          by_cases hIJ : I = J
          · subst hIJ; rw [ite_eq_left rfl, ite_eq_right hJne]
          · rw [ite_eq_right hIJ]
        rw [hdiag, zero_add]
        refine Finset.sum_eq_zero fun O hO ↦ ?_
        have hVj : (shp O).V.card = j := (Finset.mem_filter.mp hO).2
        have hsub0 : ((shp O).subGraphMatrix n d p ω) I J = 0 := by
          rw [(shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, Matrix.smul_apply,
            smul_eq_mul, Matrix.sum_apply]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun R hR ↦ ?_)
          obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hR
          rw [AugRibbon.subMatrix_apply]
          rw [ite_eq_right fun h ↦ hJne (by
            have hcard : ((shp O).V.map φ).card = j := by rw [Finset.card_map, hVj]
            exact h.2.symm ▸ hcard)]
        rw [hsub0, mul_zero]
      ext I K
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      by_cases hJ1 : J.1.card = j₁
      · rw [hcol j₂ K J (by omega), mul_zero]
      · rw [hcol j₁ I J hJ1, zero_mul]
    dsimp only [L_core]
    rw [Matrix.transpose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j₁]
    · intro j₂ hj₂ hne; exact hzero j₁ hj₁ j₂ hj₂ hne.symm
    · intro hnot; exact (hnot hj₁).elim
  -- Part 1 (Core): with failure prob `< ε`, `L_core * L_coreᵀ ⪰ ((1 / 2) * W_L^{-d}) • π`.
  have hcore_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if ¬ LoewnerLe (((1 / 2 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          (L_core ω * (L_core ω)ᵀ)
      then (1 : ℝ) else 0) < ε := by
    let bad : {x // x ∈ orbits} → (NonDiagEdge n → Bool) → Prop := fun O ω ↦
      W_L ^ ((((shp O).U.card - (shp O).V.card : ℕ) : ℝ) / 2) /
          (4 * cFunction d D_V C 10 (shp O)) <
        |leftCondWeight n d D_V k p (rep O)| *
          matOpNorm ((shp O).subGraphMatrix n d p ω) / (Fintype.card (shp O).autGroup : ℝ)
    have hgood_loewner : ∀ ω : NonDiagEdge n → Bool, (∀ O ∈ O_core, ¬ bad O ω) →
        LoewnerLe (((1 / 2 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          (L_core ω * (L_core ω)ᵀ) := by
      intro ω hgood
      let w : ℕ → ℝ := fun r ↦ W_L ^ (-(((d - r : ℕ) : ℝ)))
      have hw_pos : ∀ r, 0 < w r := fun r ↦ Real.rpow_pos_of_pos hWL_pos _
      have hw_le1 : ∀ r, w r ≤ 1 := fun r ↦ by
        dsimp only [w]
        rw [Real.rpow_neg hWL_pos.le, Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hWL_ge1)
      have hw_ge_min : ∀ r ≤ d, W_L ^ (-(d : ℝ)) ≤ w r := fun r hr ↦ by
        dsimp only [w]
        refine Real.rpow_le_rpow_of_exponent_le hWL_ge1 ?_
        have : ((d - r : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d r
        linarith
      -- Step A: `L_core * L_coreᵀ ⪰ ∑_j w_j • (L_core_j * L_core_jᵀ)`.
      have hstepA : LoewnerLe
          (∑ j ∈ Finset.range (d + 1), w j • (L_core_j j ω * (L_core_j j ω)ᵀ))
          (L_core ω * (L_core ω)ᵀ) := by
        rw [hcore_orth ω]
        refine loewnerLe_sum (Finset.range (d + 1)) fun j _ ↦ ?_
        rw [loewnerLe_iff]
        have hrew : L_core_j j ω * (L_core_j j ω)ᵀ - w j • (L_core_j j ω * (L_core_j j ω)ᵀ) =
            (1 - w j) • (L_core_j j ω * (L_core_j j ω)ᵀ) := by
          ext I K; simp; ring
        rw [hrew]
        exact posSemidef_smul_mul_transpose_self (sub_nonneg.mpr (hw_le1 j)) (L_core_j j ω)
      -- Step B: For each `j`, `L_core_j * L_core_jᵀ ⪰ π_j + ∑_{O : |V|=j} (M_O * π_jᵀ + π_j *
      -- M_Oᵀ)`.
      have hstepB : ∀ j ∈ Finset.range (d + 1),
          LoewnerLe (w j • indepProjMatrixCard n d j ω +
              ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j),
                w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                  indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ))
            (w j • (L_core_j j ω * (L_core_j j ω)ᵀ)) := by
        intro j _
        let R_j := ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j), M_orb O ω
        have hEq_lhs : w j • indepProjMatrixCard n d j ω +
            ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j),
              w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ) =
            w j • (indepProjMatrixCard n d j ω +
              (R_j * (indepProjMatrixCard n d j ω)ᵀ + indepProjMatrixCard n d j ω * R_jᵀ)) := by
          rw [smul_add]; congr 1
          dsimp only [R_j]
          rw [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
            Finset.smul_sum]
        rw [hEq_lhs]
        refine loewnerLe_smul (hw_pos j).le ?_
        rw [loewnerLe_iff]
        have hdiff : L_core_j j ω * (L_core_j j ω)ᵀ -
            (indepProjMatrixCard n d j ω +
              (R_j * (indepProjMatrixCard n d j ω)ᵀ + indepProjMatrixCard n d j ω * R_jᵀ)) =
            R_j * R_jᵀ := by
          have hpi2 : indepProjMatrixCard n d j ω * (indepProjMatrixCard n d j ω)ᵀ =
              indepProjMatrixCard n d j ω := by
            rw [indepProjMatrixCard_transpose, indepProjMatrixCard_mul_self]
          change (indepProjMatrixCard n d j ω + R_j) *
              (indepProjMatrixCard n d j ω + R_j)ᵀ - _ = _
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hpi2]
          ext I K; simp; ring
        rw [hdiff]
        exact posSemidef_mul_transpose_self R_j
      -- Step C: Apply `cross_term_weighted_proj` to each `O ∈ O_core`.
      have hcross_O : ∀ O ∈ O_core,
          let i := (shp O).U.card
          let j := (shp O).V.card
          let cO := cFunction d D_V C 10 (shp O)
          LoewnerLe (-(w j) • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
              indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ))
            ((w i / (4 * cO)) • indepProjMatrixCard n d i ω +
              (w j / (4 * cO)) • indepProjMatrixCard n d j ω) := by
        intro O hO i j cO
        have hcO_pos : 0 < cO := cFunction_pos hd hDV (by omega) (shp O)
        have hRm := (Finset.mem_filter.mp (Finset.mem_filter.mp (hrep_mem O)).1).1
        obtain ⟨L₀, hL₀, hEqL⟩ := Finset.mem_image.mp hRm
        have hL₀L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
        have hj_le_i : j ≤ i :=
          (ofRibbon_left_sep_ge (R := rep O) (by rw [← hEqL]; exact hL₀L)
            (T := (shp O).V) (fun _ _ b hb w ↦ ⟨b, SimpleGraph.Walk.end_mem_support w, hb⟩)).2
        have hnorm_O : matOpNorm (M_orb O ω) ≤ W_L ^ (((i - j : ℕ) : ℝ) / 2) / (4 * cO) := by
          have hng := not_lt.mp (hgood O hO)
          have haut_nn : (0 : ℝ) ≤ (Fintype.card (shp O).autGroup : ℝ) := Nat.cast_nonneg _
          have habs : |wt O| = |leftCondWeight n d D_V k p (rep O)| /
              (Fintype.card (shp O).autGroup : ℝ) := by
            dsimp only [wt]; rw [abs_div, abs_of_nonneg haut_nn]
          dsimp only [M_orb]; rw [matOpNorm_smul, habs, div_mul_eq_mul_div]
          exact hng
        have hP1M : indepProjMatrixCard n d i ω * M_orb O ω = M_orb O ω := by
          dsimp only [M_orb]
          rw [Matrix.mul_smul, indepProjMatrixCard_mul_subGraphMatrix p (hR_perm_orb O) rfl ω]
        exact cross_term_weighted_proj ω hWL_pos hcO_pos hj_le_i
          (hshp_perm O).2.1 (hshp_perm O).2.2.1 (M_orb O ω) hP1M hnorm_O
      -- Step D: Sum over `j` and `O ∈ O_core`, absorbing cross terms into `(1 / 2) • ∑_r w_r π_r`.
      have hneg_sum : LoewnerLe
          (∑ O ∈ O_core, -(w (shp O).V.card) •
            (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
              indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ))
          ((1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω) := by
        have hsum1 := loewnerLe_sum O_core hcross_O
        have hsplit_rhs : ∑ O ∈ O_core,
              ((w (shp O).U.card / (4 * cFunction d D_V C 10 (shp O))) •
                  indepProjMatrixCard n d (shp O).U.card ω +
                (w (shp O).V.card / (4 * cFunction d D_V C 10 (shp O))) •
                  indepProjMatrixCard n d (shp O).V.card ω) =
            ∑ r ∈ Finset.range (d + 1),
              ((∑ O ∈ O_core.filter (fun O ↦ (shp O).U.card = r),
                    (4 * cFunction d D_V C 10 (shp O))⁻¹) +
                  (∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = r),
                    (4 * cFunction d D_V C 10 (shp O))⁻¹)) •
                (w r • indepProjMatrixCard n d r ω) := by
          rw [Finset.sum_add_distrib]
          have hfU := (Finset.sum_fiberwise_of_maps_to (s := O_core) (t := Finset.range (d + 1))
            (g := fun O ↦ (shp O).U.card)
            (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_perm O).2.1))
            (fun O ↦ (w (shp O).U.card / (4 * cFunction d D_V C 10 (shp O))) •
              indepProjMatrixCard n d (shp O).U.card ω)).symm
          have hfV := (Finset.sum_fiberwise_of_maps_to (s := O_core) (t := Finset.range (d + 1))
            (g := fun O ↦ (shp O).V.card)
            (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_perm O).2.2.1))
            (fun O ↦ (w (shp O).V.card / (4 * cFunction d D_V C 10 (shp O))) •
              indepProjMatrixCard n d (shp O).V.card ω)).symm
          rw [hfU, hfV, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [add_smul, Finset.sum_smul, Finset.sum_smul]
          congr 1
          · refine Finset.sum_congr rfl fun O hO ↦ ?_
            rw [(Finset.mem_filter.mp hO).2, smul_smul, div_eq_mul_inv, mul_comm]
          · refine Finset.sum_congr rfl fun O hO ↦ ?_
            rw [(Finset.mem_filter.mp hO).2, smul_smul, div_eq_mul_inv, mul_comm]
        rw [hsplit_rhs] at hsum1
        refine loewnerLe_trans hsum1 ?_
        rw [Finset.smul_sum]
        refine loewnerLe_sum (Finset.range (d + 1)) fun r _ ↦ ?_
        have hcU : ∑ O ∈ O_core.filter (fun O ↦ (shp O).U.card = r),
            (4 * cFunction d D_V C 10 (shp O))⁻¹ ≤ 1 / 40 := by
          have h1 : ∑ O ∈ O_core.filter (fun O ↦ (shp O).U.card = r),
                (4 * cFunction d D_V C 10 (shp O))⁻¹ =
              (1 / 4 : ℝ) * ∑ O ∈ O_core.filter (fun O ↦ (shp O).U.card = r),
                (cFunction d D_V C 10 (shp O))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv, one_div]
          rw [h1]; linarith [hsum_inv_c (O_core.filter fun O ↦ (shp O).U.card = r)]
        have hcV : ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = r),
            (4 * cFunction d D_V C 10 (shp O))⁻¹ ≤ 1 / 40 := by
          have h1 : ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = r),
                (4 * cFunction d D_V C 10 (shp O))⁻¹ =
              (1 / 4 : ℝ) * ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = r),
                (cFunction d D_V C 10 (shp O))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv, one_div]
          rw [h1]; linarith [hsum_inv_c (O_core.filter fun O ↦ (shp O).V.card = r)]
        have hcoef_le : (∑ O ∈ O_core.filter (fun O ↦ (shp O).U.card = r),
              (4 * cFunction d D_V C 10 (shp O))⁻¹) +
            (∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = r),
              (4 * cFunction d D_V C 10 (shp O))⁻¹) ≤ 1 / 2 := by linarith
        rw [smul_smul, smul_smul]
        exact indepProjMatrixCard_smul_loewnerLe n d r ω
          (mul_le_mul_of_nonneg_right hcoef_le (hw_pos r).le)
      -- Combine Steps A, B, and D:
      have hB_sum := loewnerLe_sum (Finset.range (d + 1)) hstepB
      have hcross_fib : ∑ j ∈ Finset.range (d + 1),
            ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j),
              w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ) =
          ∑ O ∈ O_core, w (shp O).V.card •
            (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
              indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ) := by
        have hcongr : ∑ j ∈ Finset.range (d + 1),
              ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j),
                w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                  indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ) =
            ∑ j ∈ Finset.range (d + 1),
              ∑ O ∈ O_core.filter (fun O ↦ (shp O).V.card = j),
                w (shp O).V.card • (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                  indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun O hO ↦ by
            rw [(Finset.mem_filter.mp hO).2]
        rw [hcongr]
        exact Finset.sum_fiberwise_of_maps_to (s := O_core) (t := Finset.range (d + 1))
          (g := fun O ↦ (shp O).V.card)
          (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_perm O).2.2.1)) _
      have hhalf_pi : LoewnerLe
          ((1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω)
          (∑ j ∈ Finset.range (d + 1), w j • indepProjMatrixCard n d j ω +
            ∑ O ∈ O_core, w (shp O).V.card •
              (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ)) := by
        rw [loewnerLe_iff] at hneg_sum ⊢
        have hEq : (∑ j ∈ Finset.range (d + 1), w j • indepProjMatrixCard n d j ω +
              ∑ O ∈ O_core, w (shp O).V.card •
                (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                  indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ)) -
            (1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω =
            (1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω -
              ∑ O ∈ O_core, -(w (shp O).V.card) •
                (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                  indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ) := by
          ext I K
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
            smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
          ring
        rw [hEq]; exact hneg_sum
      have hmin_le : LoewnerLe (((1 / 2 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          ((1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω) := by
        rw [indepProjMatrix_eq_sum_card, Finset.smul_sum, Finset.smul_sum]
        refine loewnerLe_sum (Finset.range (d + 1)) fun r hr ↦ ?_
        have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [smul_smul]
        exact indepProjMatrixCard_smul_loewnerLe n d r ω
          (mul_le_mul_of_nonneg_left (hw_ge_min r hrd) (by norm_num))
      rw [Finset.sum_add_distrib, hcross_fib] at hB_sum
      exact loewnerLe_trans hmin_le (loewnerLe_trans hhalf_pi (loewnerLe_trans hB_sum hstepA))
    have hstep1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
          if ¬ LoewnerLe (((1 / 2 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
              (L_core ω * (L_core ω)ᵀ)
          then (1 : ℝ) else 0) ≤
        ∑ O ∈ O_core, Cslib.BitString.bernoulliAverage p (fun ω ↦
          if bad O ω then (1 : ℝ) else 0) :=
      (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
        by_cases h : ¬ LoewnerLe (((1 / 2 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
            (L_core ω * (L_core ω)ᵀ)
        · have hex : ∃ O ∈ O_core, bad O ω := by
            by_contra hno; push Not at hno; exact h (hgood_loewner ω hno)
          rw [ite_eq_left h, ite_eq_left hex]
        · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
        (bernoulliAverage_exists_le_sum hp0.le hp1.le O_core bad)
    have hstep2 : ∑ O ∈ O_core, Cslib.BitString.bernoulliAverage p (fun ω ↦
          if bad O ω then (1 : ℝ) else 0) ≤
        ∑ O ∈ O_core, ε / cFunction d D_V C 10 (shp O) := by
      refine Finset.sum_le_sum fun O hO ↦ le_of_lt ?_
      obtain ⟨hRall, hRnt⟩ := Finset.mem_filter.mp (hrep_mem O)
      obtain ⟨hRm, hRsp⟩ := Finset.mem_filter.mp hRall
      exact nontrivial_left_core_single hn hd hDV hC hDV_log hp0 hp12 hk hε hε1 h8 hMm_ge1 hMm
        hsep_cancel hWL_ge1 hWL hdecay_core hRm hRsp hRnt (Finset.mem_filter.mp hO).2
    have hstep3 : ∑ O ∈ O_core, ε / cFunction d D_V C 10 (shp O) ≤ ε / 10 := by
      calc ∑ O ∈ O_core, ε / cFunction d D_V C 10 (shp O)
          = ε * ∑ O ∈ O_core, (cFunction d D_V C 10 (shp O))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
        _ ≤ ε * (1 / 10) := mul_le_mul_of_nonneg_left (hsum_inv_c O_core) hε.le
        _ = ε / 10 := by ring
    linarith
  -- Part 2 (High-excess): with failure prob `< ε`, `(matOpNorm (L_high ω))^2 ≤ (1 / 8) * W_L^{-d}`.
  have hhigh_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / 8 : ℝ) * W_L ^ (-(d : ℝ)) < (matOpNorm (L_high ω)) ^ 2
      then (1 : ℝ) else 0) < ε := by
    refine high_frob_markov hp0 hp1 hε (by positivity) hδ_pos hδ_WL O_high M_orb
      (fun O ↦ (cFunction d D_V C 10 (shp O))⁻¹) (hsum_inv_c O_high) fun O hO ↦ ?_
    have htr_smul : ∀ ω, Matrix.trace (M_orb O ω * (M_orb O ω)ᵀ) =
        (wt O) ^ 2 * Matrix.trace ((shp O).subGraphMatrix n d p ω *
          ((shp O).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
      simp only [M_orb, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (M_orb O ω * (M_orb O ω)ᵀ)) =
        (wt O) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((shp O).subGraphMatrix n d p ω *
            ((shp O).subGraphMatrix n d p ω)ᵀ)) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have haut_nn : (0 : ℝ) ≤ (Fintype.card (shp O).autGroup : ℝ) := Nat.cast_nonneg _
    have habs_wt : |wt O| =
        |leftCondWeight n d D_V k p (rep O)| / (Fintype.card (shp O).autGroup : ℝ) := by
      dsimp only [wt]; rw [abs_div, abs_of_nonneg haut_nn]
    rw [habs_wt, div_mul_eq_mul_div, ← div_eq_mul_inv]
    obtain ⟨hRall, _⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨hRm, hRsp⟩ := Finset.mem_filter.mp hRall
    obtain ⟨hlarge, hhigh⟩ := (Finset.mem_filter.mp hO).2
    exact nontrivial_left_frob_single hn hd hDV hC hp0 hp12 hnp_ge1 hk hδ_pos h8 hMm_ge1
      hMm h8_sqrt hδ_bound hdecay_frob hRm hRsp hlarge hhigh
  -- Combine Part 1 and Part 2 via `combine_core_high_prob`:
  have hpi_high : ∀ ω, indepProjMatrix n d ω * L_high ω = L_high ω := fun ω ↦ by
    dsimp only [L_high, M_orb]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [Matrix.mul_smul, (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω,
      Matrix.mul_smul, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun R hR ↦ (AugRibbon.permissible_has_pi p (hR_perm_orb O R hR) ω).1
  exact combine_core_high_prob hp0 hp1 (sparseAugLeftSumMatrix n d D_V k p) L_core L_high
    hL_split hpi_high (lt_of_eq_of_lt (by congr 1; funext ω; simp) hcore_prob) hhigh_prob

end Papers.arxiv_2111_09250

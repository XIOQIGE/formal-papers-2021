module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.BlockLaplacianLimit
public import Papers.arxiv_2103_03204.StieltjesEquation

import Mathlib.Probability.Independence.Integration

/-!
# Sparse Block Laplacian Algebraic and Probabilistic Helpers (`arXiv:2103.03204v1`)

This module develops the block-disjointness trace identities, overlap-count bounds, remainder
operator and trace estimates, quadratic-form block reduction, and leave-one-out resolvent trace
identities supporting `Theorem \ref{t:2}` (`Section \ref{s:t2}`, `main.tex` lines 631–717).

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\label{s:t2}`, `\eqref{QXY}`, lines 657–716.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

section BlockLaplacianHelpers

theorem blockDiffCov_apply_complex {R D : ℕ} (k ℓ : Fin R) (q₁ q₂ : Fin R × Fin D) :
    (blockDiffCov D k ℓ).map Complex.ofReal q₁ q₂ =
      (↑((D : ℝ)⁻¹) : ℂ) * (((if q₁.1 = k then (1 : ℂ) else 0) - (if q₁.1 = ℓ then 1 else 0)) *
        ((if q₂.1 = k then (1 : ℂ) else 0) - (if q₂.1 = ℓ then 1 else 0)) *
        (if q₁.2 = q₂.2 then 1 else 0)) := by
  simp [blockDiffCov_apply, apply_ite Complex.ofReal]

theorem trace_blockDiffCov_mul_mul_blockDiffCov_eq_zero_of_disjoint {R D : ℕ}
    (k ℓ i j : Fin R) (hk : k ≠ i ∧ k ≠ j) (hℓ : ℓ ≠ i ∧ ℓ ≠ j)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
    ((blockDiffCov D k ℓ).map Complex.ofReal * M *
      (blockDiffCov D i j).map Complex.ofReal).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockDiffCov_apply_complex,
    Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  by_cases hpk : p = k
  · subst hpk; simp [hk.1, hk.2]
  · by_cases hpℓ : p = ℓ
    · subst hpℓ; simp [hℓ.1, hℓ.2]
    · simp [hpk, hpℓ]

theorem dotProduct_map_ofReal_blockDiffCov_mulVec_blockDiffVec_eq_zero_of_disjoint
    {R D : ℕ} (k ℓ i j : Fin R) (hk : k ≠ i ∧ k ≠ j) (hℓ : ℓ ≠ i ∧ ℓ ≠ j)
    (X : Fin R × Fin D → ℂ) (u : Fin D → ℝ) :
    X ⬝ᵥ (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ vecOfReal (blockDiffVec i j u)) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiffCov_apply_complex,
    vecOfReal_apply, blockDiffVec_apply]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hqk : q = k
  · subst hqk; simp [hk.1, hk.2]
  · by_cases hqℓ : q = ℓ
    · subst hqℓ; simp [hℓ.1, hℓ.2]
    · simp [hqk, hqℓ]

theorem card_overlapping_upperPair_le {R : ℕ} (k ℓ : Fin R) :
    ((Finset.univ.filter fun q : UpperPair R ↦
      ¬((k ≠ q.1.1 ∧ k ≠ q.1.2) ∧ (ℓ ≠ q.1.1 ∧ ℓ ≠ q.1.2))).card : ℝ) ≤ 4 * (R : ℝ) := by
  let S : Finset (Fin R × Fin R) :=
    Finset.univ.filter fun p : Fin R × Fin R ↦
      p.1 = k ∨ p.2 = k ∨ p.1 = ℓ ∨ p.2 = ℓ
  have hsub : (Finset.univ.filter fun q : UpperPair R ↦
      ¬((k ≠ q.1.1 ∧ k ≠ q.1.2) ∧ (ℓ ≠ q.1.1 ∧ ℓ ≠ q.1.2))).image Subtype.val ⊆ S := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_ne_iff] at hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard1 :
      (Finset.univ.filter fun q : UpperPair R ↦
        ¬((k ≠ q.1.1 ∧ k ≠ q.1.2) ∧ (ℓ ≠ q.1.1 ∧ ℓ ≠ q.1.2))).card ≤ S.card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card hsub
  have hS_sub : S ⊆
      ({k} ×ˢ (Finset.univ : Finset (Fin R))) ∪
      ((Finset.univ : Finset (Fin R)) ×ˢ {k}) ∪
      ({ℓ} ×ˢ (Finset.univ : Finset (Fin R))) ∪
      ((Finset.univ : Finset (Fin R)) ×ˢ {ℓ}) := by
    intro ⟨a, b⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      and_true, true_and]
    tauto
  have hS_card : S.card ≤ 4 * R := by
    refine (Finset.card_le_card hS_sub).trans ?_
    calc
      (({k} ×ˢ (Finset.univ : Finset (Fin R))) ∪
          ((Finset.univ : Finset (Fin R)) ×ˢ {k}) ∪
          ({ℓ} ×ˢ (Finset.univ : Finset (Fin R))) ∪
          ((Finset.univ : Finset (Fin R)) ×ˢ {ℓ})).card
          ≤ (({k} ×ˢ (Finset.univ : Finset (Fin R))) ∪
              ((Finset.univ : Finset (Fin R)) ×ˢ {k}) ∪
              ({ℓ} ×ˢ (Finset.univ : Finset (Fin R)))).card +
              ((Finset.univ : Finset (Fin R)) ×ˢ {ℓ}).card := Finset.card_union_le _ _
      _ ≤ (({k} ×ˢ (Finset.univ : Finset (Fin R))) ∪
            ((Finset.univ : Finset (Fin R)) ×ˢ {k})).card +
            ({ℓ} ×ˢ (Finset.univ : Finset (Fin R))).card +
            ((Finset.univ : Finset (Fin R)) ×ˢ {ℓ}).card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ ({k} ×ˢ (Finset.univ : Finset (Fin R))).card +
            ((Finset.univ : Finset (Fin R)) ×ˢ {k}).card +
            ({ℓ} ×ˢ (Finset.univ : Finset (Fin R))).card +
            ((Finset.univ : Finset (Fin R)) ×ˢ {ℓ}).card := by
          gcongr; exact Finset.card_union_le _ _
      _ = 4 * R := by simp; omega
  exact_mod_cast hcard1.trans hS_card

theorem norm_trace_blockDiffCov_mul_mul_blockDiffCovRem_le {R D : ℕ} (hR : 2 ≤ R)
    (hD : 1 ≤ D) (k ℓ : Fin R) (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
    ‖((blockDiffCov D k ℓ).map Complex.ofReal * M *
      (blockDiffCovRem R D).map Complex.ofReal).trace‖ ≤
      8 * Real.sqrt R * ‖M‖ / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := Nat.ofNat_le_cast.mpr hR
    linarith
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let cB : ℝ := 2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ))
  have hcB_nn : 0 ≤ cB := by dsimp only [cB]; positivity
  have hrem_apply (q₁ q₂ : Fin R × Fin D) :
      (blockDiffCovRem R D).map Complex.ofReal q₁ q₂ =
        if q₁.1 ≠ q₂.1 ∧ q₁.2 = q₂.2 then -(cB : ℂ) else 0 := by
    simp only [Matrix.map_apply, blockDiffCovRem_def, Matrix.of_apply, cB]
    split_ifs
    · simp [neg_div]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockDiffCov_apply_complex,
    hrem_apply, Fintype.sum_prod_type]
  have hrewrite :
      (∑ p : Fin R, ∑ α : Fin D, ∑ q : Fin R, ∑ β : Fin D,
        (∑ s : Fin R, ∑ γ : Fin D,
          (↑((D : ℝ)⁻¹) : ℂ) * (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
            ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)) *
            (if α = γ then 1 else 0)) * M (s, γ) (q, β)) *
        (if q ≠ p ∧ β = α then -(cB : ℂ) else 0)) =
      (↑((D : ℝ)⁻¹) : ℂ) * (-(cB : ℂ)) *
        ∑ α : Fin D, ∑ p : Fin R, ∑ s : Fin R,
          (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
            ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0))) *
            ∑ q ∈ Finset.univ.erase p, M (s, α) (q, α) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hq_inner (q : Fin R) :
        (∑ β : Fin D,
          (∑ s : Fin R, ∑ γ : Fin D,
            (↑((D : ℝ)⁻¹) : ℂ) * (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
              ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)) *
              (if α = γ then 1 else 0)) * M (s, γ) (q, β)) *
          (if q ≠ p ∧ β = α then -(cB : ℂ) else 0)) =
        if q ≠ p then
          (↑((D : ℝ)⁻¹) : ℂ) * (-(cB : ℂ)) *
            ∑ s : Fin R, (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
              ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0))) * M (s, α) (q, α)
        else 0 := by
      rw [Finset.sum_eq_single α]
      · by_cases hqp : q = p
        · simp [hqp]
        · simp only [ne_eq, hqp, not_false_eq_true, and_self, ↓reduceIte, Finset.sum_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single α]
          · simp; ring
          · intro γ _ hγ; simp [Ne.symm hγ]
          · intro h; exact absurd (Finset.mem_univ α) h
      · intro β _ hβ; simp [hβ]
      · intro h; exact absurd (Finset.mem_univ α) h
    simp_rw [hq_inner, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun q : Fin R ↦ q ≠ p) = Finset.univ.erase p := by
      ext q; simp
    rw [hfilt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hrewrite, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hcB_nn]
  have hcol_le (p : Fin R) (s : Fin R) (α : Fin D) :
      ‖∑ q ∈ Finset.univ.erase p, M (s, α) (q, α)‖ ≤ ‖M‖ * Real.sqrt R := by
    let u : EuclideanSpace ℝ (Fin R × Fin D) :=
      WithLp.toLp 2 fun x : Fin R × Fin D ↦ if x.1 ≠ p ∧ x.2 = α then (1 : ℝ) else 0
    have hu_norm : ‖u‖ ≤ Real.sqrt R := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hrow (q : Fin R) : ∑ β : Fin D, ‖u (q, β)‖ ^ 2 ≤ 1 := by
        rw [Finset.sum_eq_single α]
        · dsimp only [u]; split_ifs <;> simp
        · intro β _ hβ; dsimp only [u]; simp [hβ]
        · intro h; exact absurd (Finset.mem_univ α) h
      exact (Finset.sum_le_sum fun q _ ↦ hrow q).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hdot :
        ∑ q ∈ Finset.univ.erase p, M (s, α) (q, α) =
          (M *ᵥ vecOfReal u.ofLp) (s, α) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, vecOfReal_apply]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single α]
      · have hterm (x : Fin R) :
            M (s, α) (x, α) * (u.ofLp (x, α) : ℂ) =
              if x ≠ p then M (s, α) (x, α) else 0 := by
          by_cases hxp : x = p <;> simp [u, hxp]
        simp_rw [hterm, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun q : Fin R ↦ q ≠ p) = Finset.univ.erase p := by
          ext q; simp
        rw [hfilt]
      · intro β _ hβ; exact Finset.sum_eq_zero fun q _ ↦ by simp [u, hβ]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [hdot]
    calc
      ‖(M *ᵥ vecOfReal u.ofLp) (s, α)‖
          ≤ ‖WithLp.toLp 2 (M *ᵥ vecOfReal u.ofLp)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ vecOfReal u.ofLp)) (s, α)
      _ ≤ ‖M‖ * ‖WithLp.toLp 2 (vecOfReal u.ofLp)‖ := M.l2_opNorm_mulVec _
      _ = ‖M‖ * ‖u‖ := by simp [u]
      _ ≤ ‖M‖ * Real.sqrt R := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg M)
  have hrow_sum (a b : Fin R) :
      ∑ p : Fin R, ‖((if p = a then (1 : ℂ) else 0) - (if p = b then 1 else 0))‖ ≤ 2 := by
    have hpt (p : Fin R) :
        ‖((if p = a then (1 : ℂ) else 0) - (if p = b then 1 else 0))‖ ≤
          (if p = a then (1 : ℝ) else 0) + (if p = b then 1 else 0) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
    exact (Finset.sum_le_sum fun p _ ↦ hpt p).trans_eq (by
      simp [Finset.sum_add_distrib]; norm_num)
  have hsum_le :
      ‖∑ α : Fin D, ∑ p : Fin R, ∑ s : Fin R,
          (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
            ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0))) *
            ∑ q ∈ Finset.univ.erase p, M (s, α) (q, α)‖ ≤
        (D : ℝ) * (4 * (‖M‖ * Real.sqrt R)) := by
    refine (norm_sum_le _ _).trans ?_
    have hα_le (α : Fin D) :
        ‖∑ p : Fin R, ∑ s : Fin R,
            (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
              ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0))) *
              ∑ q ∈ Finset.univ.erase p, M (s, α) (q, α)‖ ≤
          4 * (‖M‖ * Real.sqrt R) := by
      refine (norm_sum_le _ _).trans ?_
      have hp_le (p : Fin R) :
          ‖∑ s : Fin R,
              (((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
                ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0))) *
                ∑ q ∈ Finset.univ.erase p, M (s, α) (q, α)‖ ≤
            ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
              (2 * (‖M‖ * Real.sqrt R)) := by
        refine (norm_sum_le _ _).trans ?_
        have hs_le (s : Fin R) :
            ‖(((if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)) *
                ((if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0))) *
                ∑ q ∈ Finset.univ.erase p, M (s, α) (q, α)‖ ≤
              ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                (‖M‖ * Real.sqrt R) *
                ‖(if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)‖ := by
          rw [norm_mul, norm_mul]
          calc
            ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                ‖(if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)‖ *
                ‖∑ q ∈ Finset.univ.erase p, M (s, α) (q, α)‖
                ≤ ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                    ‖(if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)‖ *
                    (‖M‖ * Real.sqrt R) := by gcongr; exact hcol_le p s α
            _ = ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                  (‖M‖ * Real.sqrt R) *
                  ‖(if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)‖ := by ring
        calc
          ∑ s : Fin R, _ ≤ ∑ s : Fin R,
              ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                (‖M‖ * Real.sqrt R) *
                ‖(if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)‖ :=
            Finset.sum_le_sum fun s _ ↦ hs_le s
          _ = ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                (‖M‖ * Real.sqrt R) *
                ∑ s : Fin R, ‖(if s = k then (1 : ℂ) else 0) - (if s = ℓ then 1 else 0)‖ := by
              rw [← Finset.mul_sum]
          _ ≤ ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                (‖M‖ * Real.sqrt R) * 2 := by gcongr; exact hrow_sum k ℓ
          _ = ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
                (2 * (‖M‖ * Real.sqrt R)) := by ring
      calc
        ∑ p : Fin R, _ ≤ ∑ p : Fin R,
            ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖ *
              (2 * (‖M‖ * Real.sqrt R)) := Finset.sum_le_sum fun p _ ↦ hp_le p
        _ = (∑ p : Fin R, ‖(if p = k then (1 : ℂ) else 0) - (if p = ℓ then 1 else 0)‖) *
              (2 * (‖M‖ * Real.sqrt R)) := by rw [← Finset.sum_mul]
        _ ≤ 2 * (2 * (‖M‖ * Real.sqrt R)) := by gcongr; exact hrow_sum k ℓ
        _ = 4 * (‖M‖ * Real.sqrt R) := by ring
    exact (Finset.sum_le_sum fun α _ ↦ hα_le α).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  calc
    (D : ℝ)⁻¹ * cB * ‖∑ α : Fin D, _‖
        ≤ (D : ℝ)⁻¹ * cB * ((D : ℝ) * (4 * (‖M‖ * Real.sqrt R))) := by gcongr
    _ = 8 * Real.sqrt R * ‖M‖ / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) := by
          dsimp only [cB]; field_simp [hR_pos.ne', hR1_pos.ne', hD_pos.ne']; ring

theorem secondMomentMatrix_blockDiffVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R D : ℕ} (k ℓ : Fin R) {v : Ω → Fin D → ℝ}
    (hv_iso : secondMomentMatrix P v = (D : ℝ)⁻¹ • 1) :
    secondMomentMatrix P (fun ω ↦ blockDiffVec k ℓ (v ω)) = blockDiffCov D k ℓ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  rw [secondMomentMatrix_apply, blockDiffCov_apply]
  have hpt (ω : Ω) :
      blockDiffVec k ℓ (v ω) (i, α) * blockDiffVec k ℓ (v ω) (j, β) =
        (((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) *
          ((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0))) *
          (v ω α * v ω β) := by
    simp only [blockDiffVec_apply]; ring
  simp_rw [hpt, integral_const_mul]
  have hentry : ∫ ω, v ω α * v ω β ∂P = (D : ℝ)⁻¹ * (if α = β then 1 else 0) := by
    have h := congrFun (congrFun hv_iso α) β
    simpa [secondMomentMatrix_apply, Matrix.one_apply] using h
  rw [hentry]; ring

/-- Reduced `D × D` matrix encoding the quadratic form of `M` on block-difference vectors
`blockDiffVec k ℓ u`. -/
def blockDiffReduce {R D : ℕ} (k ℓ : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun α β ↦ M (k, α) (k, β) + M (ℓ, α) (ℓ, β) - M (k, α) (ℓ, β) - M (ℓ, α) (k, β)

theorem dotProduct_mulVec_blockDiffVec {R D : ℕ} (k ℓ : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) (u : Fin D → ℝ) :
    blockDiffVec k ℓ u ⬝ᵥ (M *ᵥ blockDiffVec k ℓ u) =
      u ⬝ᵥ (blockDiffReduce k ℓ M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiffVec_apply,
    blockDiffReduce, Matrix.of_apply]
  have hrow (i : Fin R) (α : Fin D) :
      ∑ j : Fin R, ∑ β : Fin D,
        M (i, α) (j, β) * (((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) * u β) =
      ∑ β : Fin D, (M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hk_s : ∑ j : Fin R, M (i, α) (j, β) * ((if j = k then (1 : ℝ) else 0) * u β) =
        M (i, α) (k, β) * u β := by
      rw [Finset.sum_eq_single k]; · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hℓ_s : ∑ j : Fin R, M (i, α) (j, β) * ((if j = ℓ then (1 : ℝ) else 0) * u β) =
        M (i, α) (ℓ, β) * u β := by
      rw [Finset.sum_eq_single ℓ]; · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hexp (j : Fin R) :
        M (i, α) (j, β) * (((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) * u β) =
          M (i, α) (j, β) * ((if j = k then (1 : ℝ) else 0) * u β) -
            M (i, α) (j, β) * ((if j = ℓ then (1 : ℝ) else 0) * u β) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, hk_s, hℓ_s, sub_mul]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hk_o : ∑ i : Fin R, ((if i = k then (1 : ℝ) else 0) * u α) *
      ∑ β : Fin D, (M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β =
      u α * ∑ β : Fin D, (M (k, α) (k, β) - M (k, α) (ℓ, β)) * u β := by
    rw [Finset.sum_eq_single k]; · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hℓ_o : ∑ i : Fin R, ((if i = ℓ then (1 : ℝ) else 0) * u α) *
      ∑ β : Fin D, (M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β =
      u α * ∑ β : Fin D, (M (ℓ, α) (k, β) - M (ℓ, α) (ℓ, β)) * u β := by
    rw [Finset.sum_eq_single ℓ]; · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  have hexp2 (i : Fin R) :
      (((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α) *
          ∑ β : Fin D, (M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β =
        ((if i = k then (1 : ℝ) else 0) * u α) *
            ∑ β : Fin D, (M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β -
          ((if i = ℓ then (1 : ℝ) else 0) * u α) *
            ∑ β : Fin D, (M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β := by ring
  simp_rw [hexp2, Finset.sum_sub_distrib, hk_o, hℓ_o, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ by ring

theorem l2_opNorm_blockDiffReduce_le {R D : ℕ} (k ℓ : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) :
    ‖blockDiffReduce k ℓ M‖ ≤ 4 * ‖M‖ := by
  have hblock (a b : Fin R) :
      ‖(Matrix.of fun α β : Fin D ↦ M (a, α) (b, β))‖ ≤ ‖M‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    let xb : EuclideanSpace ℝ (Fin R × Fin D) :=
      WithLp.toLp 2 fun q : Fin R × Fin D ↦ if q.1 = b then x.ofLp q.2 else 0
    have hxb : ‖xb‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single b]
      · simp [xb]
      · intro i _ hi; simp [xb, hi]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hsub :
        ‖WithLp.toLp 2 ((Matrix.of fun α β : Fin D ↦ M (a, α) (b, β)) *ᵥ x.ofLp)‖ ≤
          ‖WithLp.toLp 2 (M *ᵥ xb.ofLp)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_toLp_two_sq, norm_toLp_two_sq, Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun α _ ↦ ?_).trans
        (Finset.single_le_sum (f := fun i : Fin R ↦ ∑ α : Fin D, (M *ᵥ xb.ofLp) (i, α) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
      have heq :
          ((Matrix.of fun α β : Fin D ↦ M (a, α) (b, β)) *ᵥ x.ofLp) α =
            (M *ᵥ xb.ofLp) (a, α) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b]
        · simp [xb]
        · intro i _ hi; simp [xb, hi]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [heq]
    calc
      ‖(Matrix.of fun α β : Fin D ↦ M (a, α) (b, β)).toEuclideanLin x‖
          = ‖WithLp.toLp 2 ((Matrix.of fun α β : Fin D ↦ M (a, α) (b, β)) *ᵥ x.ofLp)‖ := rfl
      _ ≤ ‖WithLp.toLp 2 (M *ᵥ xb.ofLp)‖ := hsub
      _ ≤ ‖M‖ * ‖xb‖ := M.l2_opNorm_mulVec xb
      _ = ‖M‖ * ‖x‖ := by rw [hxb]
  have hdecomp :
      blockDiffReduce k ℓ M =
        (Matrix.of fun α β : Fin D ↦ M (k, α) (k, β)) +
        (Matrix.of fun α β : Fin D ↦ M (ℓ, α) (ℓ, β)) -
        (Matrix.of fun α β : Fin D ↦ M (k, α) (ℓ, β)) -
        (Matrix.of fun α β : Fin D ↦ M (ℓ, α) (k, β)) := by
    ext α β; simp [blockDiffReduce]
  rw [hdecomp]
  calc
    ‖(Matrix.of fun α β : Fin D ↦ M (k, α) (k, β)) +
        (Matrix.of fun α β : Fin D ↦ M (ℓ, α) (ℓ, β)) -
        (Matrix.of fun α β : Fin D ↦ M (k, α) (ℓ, β)) -
        (Matrix.of fun α β : Fin D ↦ M (ℓ, α) (k, β))‖
        ≤ ‖(Matrix.of fun α β : Fin D ↦ M (k, α) (k, β)) +
            (Matrix.of fun α β : Fin D ↦ M (ℓ, α) (ℓ, β)) -
            (Matrix.of fun α β : Fin D ↦ M (k, α) (ℓ, β))‖ +
            ‖(Matrix.of fun α β : Fin D ↦ M (ℓ, α) (k, β))‖ := norm_sub_le _ _
    _ ≤ ‖(Matrix.of fun α β : Fin D ↦ M (k, α) (k, β)) +
          (Matrix.of fun α β : Fin D ↦ M (ℓ, α) (ℓ, β))‖ +
          ‖(Matrix.of fun α β : Fin D ↦ M (k, α) (ℓ, β))‖ +
          ‖(Matrix.of fun α β : Fin D ↦ M (ℓ, α) (k, β))‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖(Matrix.of fun α β : Fin D ↦ M (k, α) (k, β))‖ +
          ‖(Matrix.of fun α β : Fin D ↦ M (ℓ, α) (ℓ, β))‖ +
          ‖(Matrix.of fun α β : Fin D ↦ M (k, α) (ℓ, β))‖ +
          ‖(Matrix.of fun α β : Fin D ↦ M (ℓ, α) (k, β))‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖M‖ + ‖M‖ + ‖M‖ + ‖M‖ := by
          gcongr
          · exact hblock k k
          · exact hblock ℓ ℓ
          · exact hblock k ℓ
          · exact hblock ℓ k
    _ = 4 * ‖M‖ := by ring

theorem integral_bern_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) {p : ℝ} (hp0 : 0 ≤ p)
    (hξ_bern : P (ξ ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ ω ∈ ({0, 1} : Set ℝ)) :
    ∫ ω, (ξ ω : ℂ) ∂P = (p : ℂ) := by
  have hreal : ∫ ω, ξ ω ∂P = p := by
    have hae : ξ =ᵐ[P] (ξ ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hξ_bern.2] with ω hω
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
      rcases hω with h0 | h1
      · simp [h0]
      · simp [h1]
    obtain ⟨S₁, hS₁_meas, hS₁_ae⟩ :=
      hξ_meas.nullMeasurableSet_preimage (measurableSet_singleton 1)
    have hae2 :
        (ξ ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] S₁.indicator (fun _ ↦ (1 : ℝ)) :=
      indicator_ae_eq_of_ae_eq_set hS₁_ae
    rw [integral_congr_ae (hae.trans hae2),
      integral_indicator_const (1 : ℝ) hS₁_meas,
      measureReal_def, ← measure_congr hS₁_ae, hξ_bern.1, ENNReal.toReal_ofReal hp0,
      smul_eq_mul, mul_one]
  rw [integral_complex_ofReal, hreal]

theorem l2_opNorm_map_ofReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ‖M.map Complex.ofReal‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let xr : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i).re
  let xi : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i).im
  have hx_sq : ‖x‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    simp [xr, xi, Real.norm_eq_abs]
  have hy_sq :
      ‖WithLp.toLp 2 ((M.map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (M *ᵥ xr.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (M *ᵥ xi.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : ((M.map Complex.ofReal *ᵥ x.ofLp) i).re = (M *ᵥ xr.ofLp) i := by
      simp [Matrix.mulVec, dotProduct, Complex.re_sum, xr]
    have him : ((M.map Complex.ofReal *ᵥ x.ofLp) i).im = (M *ᵥ xi.ofLp) i := by
      simp [Matrix.mulVec, dotProduct, Complex.im_sum, xi]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
  have hsq :
      ‖WithLp.toLp 2 ((M.map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    have h1 : ‖WithLp.toLp 2 (M *ᵥ xr.ofLp)‖ ≤ ‖M‖ * ‖xr‖ := M.l2_opNorm_mulVec xr
    have h2 : ‖WithLp.toLp 2 (M *ᵥ xi.ofLp)‖ ≤ ‖M‖ * ‖xi‖ := M.l2_opNorm_mulVec xi
    have h1s := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have h2s := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
    rw [hy_sq, mul_pow, hx_sq]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

theorem l2_opNorm_map_ofReal_blockDiffCov_le {R D : ℕ} (k ℓ : Fin R) :
    ‖(blockDiffCov D k ℓ).map Complex.ofReal‖ ≤ 4 * (D : ℝ)⁻¹ := by
  refine (l2_opNorm_map_ofReal_le _).trans ?_
  have hdecomp :
      blockDiffCov D k ℓ =
        blockCrossCov D k k + blockCrossCov D ℓ ℓ -
          blockCrossCov D k ℓ - blockCrossCov D ℓ k := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [blockDiffCov_apply, Matrix.sub_apply, Matrix.add_apply, blockCrossCov_apply]
    ring
  rw [hdecomp]
  calc
    ‖blockCrossCov D k k + blockCrossCov D ℓ ℓ - blockCrossCov D k ℓ - blockCrossCov D ℓ k‖
        ≤ ‖blockCrossCov D k k + blockCrossCov D ℓ ℓ - blockCrossCov D k ℓ‖ +
            ‖blockCrossCov D ℓ k‖ := norm_sub_le _ _
    _ ≤ ‖blockCrossCov D k k + blockCrossCov D ℓ ℓ‖ + ‖blockCrossCov D k ℓ‖ +
          ‖blockCrossCov D ℓ k‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖blockCrossCov D k k‖ + ‖blockCrossCov D ℓ ℓ‖ + ‖blockCrossCov D k ℓ‖ +
          ‖blockCrossCov D ℓ k‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (D : ℝ)⁻¹ + (D : ℝ)⁻¹ + (D : ℝ)⁻¹ + (D : ℝ)⁻¹ := by
          gcongr
          · exact l2_opNorm_blockCrossCov_le D k k
          · exact l2_opNorm_blockCrossCov_le D ℓ ℓ
          · exact l2_opNorm_blockCrossCov_le D k ℓ
          · exact l2_opNorm_blockCrossCov_le D ℓ k
    _ = 4 * (D : ℝ)⁻¹ := by ring

theorem indepFun_left_of_indepFun_pair {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXY_Z : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) (hX_Y : IndepFun X Y P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hrect (B : Set β) (C : Set γ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
      P (X ⁻¹' s ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' (B ×ˢ C)) =
        P (X ⁻¹' s) * P ((fun ω ↦ (Y ω, Z ω)) ⁻¹' (B ×ˢ C)) := by
    have h1 : (fun ω ↦ (Y ω, Z ω)) ⁻¹' (B ×ˢ C) = Y ⁻¹' B ∩ Z ⁻¹' C := rfl
    have h2 : X ⁻¹' s ∩ Y ⁻¹' B = (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ B) := rfl
    have hYZ : IndepFun Y Z P := by
      simpa [Function.comp_def] using hXY_Z.comp measurable_snd measurable_id
    rw [h1, ← Set.inter_assoc, h2,
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hXY_Z) (s ×ˢ B) C (hs.prod hB) hC,
      ← h2, (indepFun_iff_measure_inter_preimage_eq_mul.mp hX_Y) s B hs hB,
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hYZ) B C hB hC, mul_assoc]
  have hpi :
      IsPiSystem
        (Set.image2 (· ×ˢ ·) {B : Set β | MeasurableSet B} {C : Set γ | MeasurableSet C}) := by
    rintro _ ⟨B₁, hB₁, C₁, hC₁, rfl⟩ _ ⟨B₂, hB₂, C₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, hB₁.inter hB₂, C₁ ∩ C₂, hC₁.inter hC₂, Set.prod_inter_prod.symm⟩
  have hgen : (inferInstance : MeasurableSpace (β × γ)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {B : Set β | MeasurableSet B} {C : Set γ | MeasurableSet C}) :=
    generateFrom_prod.symm
  refine MeasurableSpace.induction_on_inter hgen hpi (C := fun A _ ↦
      P (X ⁻¹' s ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' A) =
        P (X ⁻¹' s) * P ((fun ω ↦ (Y ω, Z ω)) ⁻¹' A))
    (by simp)
    (fun _ ⟨B, hB, C, hC, hBC⟩ ↦ hBC ▸ hrect B C hB hC)
    (fun A hA ih ↦ ?_)
    (fun f hdisj hf ih ↦ ?_) t ht
  · obtain ⟨A', hA'_meas, hA'_ae⟩ := (hY.prodMk hZ).nullMeasurableSet_preimage hA
    have hcomp_eq :
        P (X ⁻¹' s ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' Aᶜ) = P (X ⁻¹' s \ A') := by
      have hae_s :
          (X ⁻¹' s ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' Aᶜ : Set Ω) =ᵐ[P] X ⁻¹' s \ A' := by
        rw [Set.sdiff_eq]
        exact Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl hA'_ae.compl
      exact measure_congr hae_s
    have hadd := measure_inter_add_sdiff (μ := P) (X ⁻¹' s) hA'_meas
    have hinter_eq : P (X ⁻¹' s ∩ A') = P (X ⁻¹' s ∩ (fun ω ↦ (Y ω, Z ω)) ⁻¹' A) :=
      measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl hA'_ae.symm)
    rw [hcomp_eq, Set.preimage_compl,
      prob_compl_eq_one_sub₀ ((hY.prodMk hZ).nullMeasurableSet_preimage hA),
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top _ _),
      mul_one, ← ih, ← hinter_eq]
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (by rw [add_comm]; exact hadd)
  · have hf_null (n : ℕ) : NullMeasurableSet ((fun ω ↦ (Y ω, Z ω)) ⁻¹' f n) P :=
      (hY.prodMk hZ).nullMeasurableSet_preimage (hf n)
    rw [Set.preimage_iUnion, Set.inter_iUnion,
      measure_iUnion₀
        (fun i j hij ↦ (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
          ((hdisj hij).preimage _)).aedisjoint)
        (fun n ↦ (hX.nullMeasurableSet_preimage hs).inter (hf_null n)),
      measure_iUnion₀ (fun i j hij ↦ ((hdisj hij).preimage _).aedisjoint) hf_null,
      ENNReal.tsum_mul_left.symm]
    exact tsum_congr ih

/-- Master leave-one-out resolvent trace identity for `blockLaplacianMatrix`
(`Section \ref{s:t2}`): for any deterministic `K`,
`w * E[(K G).trace] + K.trace = p * ∑ q, E[(Y^q, K G^{q} Y^q) / (1 + (Y^q, G^{q} Y^q))]`. -/
theorem resolvent_trace_blockLaplacian_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R D : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ q, AEMeasurable (ξ q) P)
    (hiξ : iIndepFun ξ P)
    (hξ_bern : ∀ q, P (ξ q ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ q ω ∈ ({0, 1} : Set ℝ))
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ q, AEMeasurable (v q) P)
    (hiv : iIndepFun v P) (hξv : IndepFun (fun ω q ↦ ξ q ω) (fun ω q ↦ v q ω) P)
    {C₁ : ℝ} (hv_bdd : ∀ q, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v q ω)‖ ^ 2 ≤ C₁)
    (K : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) {w : ℂ} (hw_pos : 0 < w.im) :
    let Gfull : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - w • 1)⁻¹
    let Geq : UpperPair R → Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun q ω ↦
      ((weightedRankOneSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹
    w * ∫ ω, (K * Gfull ω).trace ∂P + K.trace =
      (p : ℂ) * ∑ q : UpperPair R, ∫ ω,
        (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
          ((K * Geq q ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
        (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
          (Geq q ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P := by
  intro Gfull Geq
  have hw_ne : w.im ≠ 0 := hw_pos.ne'
  have hξ01 (q : UpperPair R) : ∀ᵐ ω ∂P, ξ q ω = 0 ∨ ξ q ω = 1 :=
    (hξ_bern q).2.mono fun _ h ↦ by simpa using h
  have hiY : iIndepFun (fun q : UpperPair R ↦ fun ω ↦ blockDiffVec q.1.1 q.1.2 (v q ω)) P :=
    hiv.comp (fun q u ↦ blockDiffVec q.1.1 q.1.2 u) fun q ↦
      measurable_pi_iff.2 fun x ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
  have hξY : IndepFun (fun ω (q : UpperPair R) ↦ ξ q ω)
      (fun ω (q : UpperPair R) ↦ blockDiffVec q.1.1 q.1.2 (v q ω)) P := by
    have hmap : Measurable (fun u : UpperPair R → Fin D → ℝ ↦
        fun q : UpperPair R ↦ blockDiffVec q.1.1 q.1.2 (u q)) :=
      measurable_pi_iff.2 fun q ↦ measurable_pi_iff.2 fun x ↦ by
        simp only [blockDiffVec_apply]
        exact measurable_const.mul ((measurable_pi_apply x.2).comp (measurable_pi_apply q))
    exact hξv.comp measurable_id hmap
  have hpt_id (ω : Ω) :
      w * (K * Gfull ω).trace + K.trace =
        ∑ q : UpperPair R, (ξ q ω : ℂ) *
          (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
            ((K * Gfull ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) := by
    have hL_herm :
        ((blockLaplacianMatrix (fun b ↦ ξ b ω)
          (fun b ↦ v b ω)).map Complex.ofReal).IsHermitian :=
      (isHermitian_blockLaplacianMatrix _ _).map_ofReal
    have hunit : IsUnit (((blockLaplacianMatrix (fun b ↦ ξ b ω)
        (fun b ↦ v b ω)).map Complex.ofReal - w • 1).det) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hL_herm.isUnit_sub_smul_one_of_im_ne_zero hw_ne)
    have hres :
        Gfull ω * (blockLaplacianMatrix (fun b ↦ ξ b ω)
          (fun b ↦ v b ω)).map Complex.ofReal = w • Gfull ω + 1 := by
      have hmul : Gfull ω * ((blockLaplacianMatrix (fun b ↦ ξ b ω)
          (fun b ↦ v b ω)).map Complex.ofReal - w • 1) = 1 :=
        Matrix.nonsing_inv_mul _ hunit
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_iff_eq_add, add_comm] at hmul
      exact hmul
    have hmul : K * (Gfull ω *
        (blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal) =
        w • (K * Gfull ω) + K := by
      rw [hres, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    have htr := congrArg Matrix.trace hmul
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr
    rw [← htr]
    have hexp :
        K * (Gfull ω *
            (blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal) =
          ∑ q : UpperPair R, (ξ q ω : ℂ) •
            ((K * Gfull ω) *
              vecMulVec (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))
                (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) := by
      rw [blockLaplacianMatrix_eq_weightedRankOneSum, weightedRankOneSum_def]
      have hmap_sum :
          (∑ q : UpperPair R, ξ q ω • vecMulVec (blockDiffVec q.1.1 q.1.2 (v q ω))
            (blockDiffVec q.1.1 q.1.2 (v q ω))).map Complex.ofReal =
          ∑ q : UpperPair R, (ξ q ω : ℂ) •
            vecMulVec (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))
              (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))) := by
        ext i j
        simp [Matrix.sum_apply, Matrix.of_apply, Complex.ofReal_sum, vecMulVec]
      rw [hmap_sum, Matrix.mul_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hexp, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hLHS_int : Integrable (fun ω ↦ (K * Gfull ω).trace) P := by
    have hrew : (fun ω ↦ (K * Gfull ω).trace) = fun ω ↦
        (K * ((weightedRankOneSum (fun b ↦ ξ b ω)
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω))).map Complex.ofReal - w • 1)⁻¹).trace :=
      funext fun ω ↦ by dsimp only [Gfull]; rw [blockLaplacianMatrix_eq_weightedRankOneSum]
    rw [hrew]
    exact (memLp_trace_mul_inv_weightedRankOneSum hξ_meas
      (fun p ↦ by
        have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
          measurable_pi_iff.2 fun x ↦ by
            simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
        exact hm.comp_aemeasurable (hv_meas p)) K hw_ne).integrable one_le_two
  have hterm_eq (q : UpperPair R) :
      Integrable (fun ω ↦ (ξ q ω : ℂ) *
          (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
            ((K * Gfull ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))))) P ∧
        ∫ ω, (ξ q ω : ℂ) *
            (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
              ((K * Gfull ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P =
          (p : ℂ) * ∫ ω,
            (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
              ((K * Geq q ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
            (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
              (Geq q ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P := by
    let Φq : Ω → ℂ := fun ω ↦
      (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
        ((K * Geq q ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
      (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
        (Geq q ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))))
    have hae_eq :
        (fun ω ↦ (ξ q ω : ℂ) *
          (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
            ((K * Gfull ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))))) =ᵐ[P]
        fun ω ↦ (ξ q ω : ℂ) * Φq ω := by
      filter_upwards [hξ01 q] with ω hξq
      rcases hξq with h0 | h1
      · simp [h0]
      · simp only [h1, Complex.ofReal_one, one_mul, Φq, Geq]
        have hGf_eq : Gfull ω =
            (((weightedRankOneSumErase (fun b ↦ ξ b ω)
                (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) +
              (1 : ℝ) • vecMulVec (blockDiffVec q.1.1 q.1.2 (v q ω))
                (blockDiffVec q.1.1 q.1.2 (v q ω))).map Complex.ofReal - w • 1)⁻¹ := by
          dsimp only [Gfull]
          rw [blockLaplacianMatrix_eq_weightedRankOneSum, weightedRankOneSum_eq_erase_add, h1]
        rw [hGf_eq]
        simpa using IsHermitian.dotProduct_mul_inv_map_ofReal_add_smul_vecMulVec
          (isHermitian_weightedRankOneSumErase _ _ q) K 1
          (blockDiffVec q.1.1 q.1.2 (v q ω)) hw_ne
    have hGeq_meas : AEMeasurable (Geq q) P := by
      have h0 := aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
        (fun p ↦ by
          have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
            measurable_pi_iff.2 fun x ↦ by
              simp only [blockDiffVec_apply]
              exact measurable_const.mul (measurable_pi_apply x.2)
          exact hm.comp_aemeasurable (hv_meas p)) 1 w q
      simpa only [Matrix.one_mul, Function.comp_def] using h0
    have hYq_meas : AEMeasurable (fun ω ↦ blockDiffVec q.1.1 q.1.2 (v q ω)) P := by
      have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec q.1.1 q.1.2 u) :=
        measurable_pi_iff.2 fun x ↦ by
          simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
      exact hm.comp_aemeasurable (hv_meas q)
    have hGeq_ind : IndepFun (Geq q) (fun ω ↦ (ξ q ω, blockDiffVec q.1.1 q.1.2 (v q ω))) P := by
      have hbase := indepFun_mul_inv_weightedRankOneSumErase hξ_meas hiξ
        (fun p ↦ by
          have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
            measurable_pi_iff.2 fun x ↦ by
              simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
          exact hm.comp_aemeasurable (hv_meas p)) hiY hξY 1 w q
      simpa [Geq] using hbase
    have hξ_Yq_ind : IndepFun (ξ q) (fun ω ↦ blockDiffVec q.1.1 q.1.2 (v q ω)) P :=
      (iIndepFun_pair_of_indepFun hξ_meas hiξ
        (fun p ↦ by
          have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
            measurable_pi_iff.2 fun x ↦ by
              simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
          exact hm.comp_aemeasurable (hv_meas p)) hiY hξY).2 q
    have hξ_pair :
        IndepFun (ξ q) (fun ω ↦ (blockDiffVec q.1.1 q.1.2 (v q ω), Geq q ω)) P :=
      indepFun_left_of_indepFun_pair (hξ_meas q) hYq_meas hGeq_meas (hGeq_ind.symm) hξ_Yq_ind
    have hψ_meas :
        Measurable (fun p : (Fin R × Fin D → ℝ) × Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ ↦
          (vecOfReal p.1 ⬝ᵥ ((K * p.2) *ᵥ vecOfReal p.1)) /
            (1 + vecOfReal p.1 ⬝ᵥ (p.2 *ᵥ vecOfReal p.1))) := by
      refine Measurable.div ?_ ?_
      · simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
        refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
        have hMij : Measurable (fun p : (Fin R × Fin D → ℝ) ×
            Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ ↦ (K * p.2) i j) := by
          simp only [Matrix.mul_apply]
          exact Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul ((Matrix.measurable_apply (i := k) (j := j)).comp measurable_snd)
        exact (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_fst)).mul
          (hMij.mul (Complex.continuous_ofReal.measurable.comp
            ((measurable_pi_apply j).comp measurable_fst)))
      · refine measurable_const.add ?_
        simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
        refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
        exact (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp measurable_fst)).mul
          (((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).mul
            (Complex.continuous_ofReal.measurable.comp
              ((measurable_pi_apply j).comp measurable_fst)))
    have hξ_Φ : IndepFun (fun ω ↦ (ξ q ω : ℂ)) Φq P :=
      hξ_pair.comp Complex.continuous_ofReal.measurable hψ_meas
    have hξ_int : Integrable (fun ω ↦ (ξ q ω : ℂ)) P :=
      Integrable.of_bound
        (Complex.continuous_ofReal.measurable.comp_aemeasurable
          (hξ_meas q)).aestronglyMeasurable 1
        ((hξ01 q).mono fun _ h ↦ by
          rcases h with h0 | h1
          · simp [h0]
          · simp [h1])
    have hΦ_int : Integrable Φq P :=
      Integrable.of_bound
        (hψ_meas.comp_aemeasurable (hYq_meas.prodMk hGeq_meas)).aestronglyMeasurable
        (‖K‖ * (2 * C₁) / w.im)
        ((hv_bdd q).mono fun ω hω ↦ by
          have h0 := IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le
            (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
              (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) K 1
            (blockDiffVec q.1.1 q.1.2 (v q ω)) hw_ne
          simp only [abs_of_pos hw_pos, Complex.ofReal_one, one_mul] at h0
          change ‖Φq ω‖ ≤ ‖K‖ * (2 * C₁) / w.im
          dsimp only [Φq, Geq]
          refine h0.trans ?_
          have hY_sq : ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v q ω))‖ ^ 2 ≤ 2 * C₁ := by
            rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hY_sq (norm_nonneg _)) hw_pos.le)
    refine ⟨(hξ_Φ.integrable_mul hξ_int hΦ_int).congr hae_eq.symm, ?_⟩
    rw [integral_congr_ae hae_eq,
      hξ_Φ.integral_fun_mul_eq_mul_integral
        hξ_int.aestronglyMeasurable hΦ_int.aestronglyMeasurable,
      integral_bern_ofReal (hξ_meas q) hp0 (hξ_bern q)]
  have htr_const : K.trace = ∫ _ : Ω, K.trace ∂P := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← integral_const_mul]
  rw [htr_const, ← integral_add (hLHS_int.const_mul w) (integrable_const K.trace)]
  have hlhs_eq :
      (∫ a, (w * (K * ((blockLaplacianMatrix (fun q ↦ ξ q a) (fun q ↦ v q a)).map
        Complex.ofReal - w • 1)⁻¹).trace + K.trace) ∂P) =
      ∫ a, ∑ q, (ξ q a : ℂ) * (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q a)) ⬝ᵥ
        ((K * ((blockLaplacianMatrix (fun q ↦ ξ q a) (fun q ↦ v q a)).map
          Complex.ofReal - w • 1)⁻¹) *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q a)))) ∂P :=
    integral_congr_ae (.of_forall hpt_id)
  rw [hlhs_eq, integral_finsetSum Finset.univ fun q _ ↦ (hterm_eq q).1]
  simp_rw [(hterm_eq _).2]
  rw [← Finset.mul_sum]

/-- Denominator replacement bound for a single upper pair `q` (`Section \ref{s:t2}`): replacing
`1 + (Y^q, G^{q} Y^q)` by `1 + 2 * f_r` incurs an error bounded by
`(‖K‖ * (2 * C₁) / w.im) * (4 / 3) * (√(ε_quad) + 8 * C₁ / (D * w.im²) + Δ)`. -/
theorem single_pair_denom_approx
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R D : ℕ}
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ q, AEMeasurable (ξ q) P)
    (hiξ : iIndepFun ξ P) (hξ01 : ∀ q, ∀ᵐ ω ∂P, ξ q ω = 0 ∨ ξ q ω = 1)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ q, AEMeasurable (v q) P)
    (hiv : iIndepFun v P) (hξv : IndepFun (fun ω q ↦ ξ q ω) (fun ω q ↦ v q ω) P)
    (hv_iso : ∀ q, secondMomentMatrix P (v q) = (D : ℝ)⁻¹ • 1)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁) (hv_bdd : ∀ q, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v q ω)‖ ^ 2 ≤ C₁)
    (K : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ)
    {w : ℂ} (hw_pos : 0 < w.im) {f_bar : ℂ} (hdbar_lb : (3 / 4 : ℝ) ≤ ‖1 + (2 : ℂ) * f_bar‖)
    {ε_q Δ_r : ℝ} (_hε_nn : 0 ≤ ε_q)
    (q : UpperPair R)
    (hquad_le : ∫ ω, ‖vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
        (((weightedRankOneSumErase (fun b ↦ ξ b ω)
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹ *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω))) -
      ∫ ω', vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω')) ⬝ᵥ
        (((weightedRankOneSumErase (fun b ↦ ξ b ω')
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q).map Complex.ofReal - w • 1)⁻¹ *ᵥ
          vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω'))) ∂P‖ ^ 2 ∂P ≤ ε_q)
    (hΔ_le : ‖(∫ ω, ((blockDiffCov D q.1.1 q.1.2).map Complex.ofReal *
        ((blockLaplacianMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal -
          w • 1)⁻¹).trace ∂P) - (2 : ℂ) * f_bar‖ ≤ Δ_r) :
    let Geq : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((weightedRankOneSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map Complex.ofReal - w • 1)⁻¹
    ‖(∫ ω,
        (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
          ((K * Geq ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
        (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
          (Geq ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P) -
      (∫ ω, (K * Geq ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
        (1 + (2 : ℂ) * f_bar)‖ ≤
      (‖K‖ * (2 * C₁) / w.im) * (4 / 3) *
        (Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r) := by
  intro Geq
  have hw_ne : w.im ≠ 0 := hw_pos.ne'
  have hdbar_ne : 1 + (2 : ℂ) * f_bar ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hdbar_lb; linarith
  let Yq : Ω → Fin R × Fin D → ℝ := fun ω ↦ blockDiffVec q.1.1 q.1.2 (v q ω)
  let Qq : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
    (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal
  let Num : Ω → ℂ := fun ω ↦ vecOfReal (Yq ω) ⬝ᵥ ((K * Geq ω) *ᵥ vecOfReal (Yq ω))
  let Den : Ω → ℂ := fun ω ↦ 1 + vecOfReal (Yq ω) ⬝ᵥ (Geq ω *ᵥ vecOfReal (Yq ω))
  let dbar : ℂ := 1 + (2 : ℂ) * f_bar
  have hiY : iIndepFun (fun p : UpperPair R ↦ fun ω ↦ blockDiffVec p.1.1 p.1.2 (v p ω)) P :=
    hiv.comp (fun p u ↦ blockDiffVec p.1.1 p.1.2 u) fun p ↦
      measurable_pi_iff.2 fun x ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
  have hξY : IndepFun (fun ω (p : UpperPair R) ↦ ξ p ω)
      (fun ω (p : UpperPair R) ↦ blockDiffVec p.1.1 p.1.2 (v p ω)) P := by
    have hmap : Measurable (fun u : UpperPair R → Fin D → ℝ ↦
        fun p : UpperPair R ↦ blockDiffVec p.1.1 p.1.2 (u p)) :=
      measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun x ↦ by
        simp only [blockDiffVec_apply]
        exact measurable_const.mul ((measurable_pi_apply x.2).comp (measurable_pi_apply p))
    exact hξv.comp measurable_id hmap
  have hGeq_meas : AEMeasurable Geq P := by
    have h0 := aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
      (fun p ↦ by
        have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
          measurable_pi_iff.2 fun x ↦ by
            simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
        exact hm.comp_aemeasurable (hv_meas p)) 1 w q
    simpa only [Matrix.one_mul, Function.comp_def] using h0
  have hYq_meas : AEMeasurable Yq P := by
    have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec q.1.1 q.1.2 u) :=
      measurable_pi_iff.2 fun x ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
    exact hm.comp_aemeasurable (hv_meas q)
  have hYq4 : MemLp (fun ω ↦ WithLp.toLp 2 (Yq ω)) 4 P := by
    have hm : Measurable (fun u : Fin D → ℝ ↦ WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 u)) :=
      (WithLp.measurable_toLp 2 (Fin R × Fin D → ℝ)).comp
        (measurable_pi_iff.2 fun x ↦ by
          simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2))
    exact MemLp.of_bound (hm.comp_aemeasurable (hv_meas q)).aestronglyMeasurable
      (Real.sqrt (2 * C₁))
      ((hv_bdd q).mono fun ω hω ↦ by
        refine Real.le_sqrt_of_sq_le ?_
        dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith)
  have hind_KG : IndepFun (fun ω ↦ K * Geq ω) (fun ω ↦ (Yq ω, Yq ω)) P := by
    have hbase := indepFun_mul_inv_weightedRankOneSumErase hξ_meas hiξ
      (fun p ↦ by
        have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
          measurable_pi_iff.2 fun x ↦ by
            simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
        exact hm.comp_aemeasurable (hv_meas p)) hiY hξY K w q
    exact hbase.comp measurable_id (measurable_snd.prodMk measurable_snd)
  have hKG_meas : AEMeasurable (fun ω ↦ K * Geq ω) P := by
    simpa [Geq] using aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
      (fun p ↦ by
        have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
          measurable_pi_iff.2 fun x ↦ by
            simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply x.2)
        exact hm.comp_aemeasurable (hv_meas p)) K w q
  have hKG_bdd : ∀ᵐ ω ∂P, ‖K * Geq ω‖ ≤ ‖K‖ * w.im⁻¹ := .of_forall fun ω ↦ by
    have h1 := norm_mul_inv_weightedRankOneSumErase_le
      (fun b ↦ ξ b ω) (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) K q hw_ne
    rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1
  have hnum_mean : ∫ ω, Num ω ∂P = ∫ ω, (K * Geq ω * Qq).trace ∂P := by
    have h1 := indepFun_integral_dotProduct_mulVec_eq hKG_meas hKG_bdd hYq4 hYq4 hind_KG
    have hcross : crossMomentMatrix P Yq Yq = blockDiffCov D q.1.1 q.1.2 := by
      rw [← secondMomentMatrix_eq_crossMomentMatrix]
      exact secondMomentMatrix_blockDiffVec q.1.1 q.1.2 (hv_iso q)
    simpa [Num, Qq, hcross] using h1
  have hNum_int : Integrable Num P :=
    Integrable.of_bound
      (by
        simp only [Num, dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
        refine (Finset.aemeasurable_fun_sum _ fun i _ ↦
          Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_).aestronglyMeasurable
        exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
          ((measurable_pi_apply i).comp_aemeasurable hYq_meas)).mul
          (((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hKG_meas).mul
            (Complex.continuous_ofReal.measurable.comp_aemeasurable
              ((measurable_pi_apply j).comp_aemeasurable hYq_meas))))
      (‖K‖ * w.im⁻¹ * (2 * C₁))
      ((hv_bdd q).mono fun ω hω ↦ by
        have h0 := norm_dotProduct_mulVec_vecOfReal_le (K * Geq ω) (Yq ω) (Yq ω)
        have hKG1 : ‖K * Geq ω‖ ≤ ‖K‖ * w.im⁻¹ := by
          have h1 := norm_mul_inv_weightedRankOneSumErase_le
            (fun b ↦ ξ b ω) (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) K q hw_ne
          rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1
        have hY2 : ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 ≤ 2 * C₁ := by
          dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
        calc
          ‖Num ω‖ ≤ ‖K * Geq ω‖ * ‖WithLp.toLp 2 (Yq ω)‖ * ‖WithLp.toLp 2 (Yq ω)‖ := h0
          _ = ‖K * Geq ω‖ * ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 := by ring
          _ ≤ (‖K‖ * w.im⁻¹) * (2 * C₁) := by gcongr)
  have hΦ_bdd : ∀ᵐ ω ∂P, ‖Num ω / Den ω‖ ≤ ‖K‖ * (2 * C₁) / w.im :=
    (hv_bdd q).mono fun ω hω ↦ by
      have h0 := IsHermitian.norm_dotProduct_mul_resolvent_div_one_add_le
        (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) K 1 (Yq ω) hw_ne
      simp only [abs_of_pos hw_pos, Complex.ofReal_one, one_mul] at h0
      dsimp only [Num, Den, Geq]
      refine h0.trans ?_
      have hY2 : ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 ≤ 2 * C₁ := by
        dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hY2 (norm_nonneg _)) hw_pos.le
  have hDen_ne (ω : Ω) : Den ω ≠ 0 := by
    have h0 := IsHermitian.one_add_mul_dotProduct_resolvent_ne_zero
      (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q) 1 (Yq ω) hw_ne
    simpa [Den, Geq, Yq] using h0
  have hΦ_meas : AEMeasurable (fun ω ↦ Num ω / Den ω) P := by
    have hNum_m : AEMeasurable Num P := by
      simp only [Num, dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
      refine Finset.aemeasurable_fun_sum _ fun i _ ↦
        Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_
      exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable hYq_meas)).mul
        (((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hKG_meas).mul
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            ((measurable_pi_apply j).comp_aemeasurable hYq_meas)))
    have hDen_m : AEMeasurable Den P := by
      refine aemeasurable_const.add ?_
      simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
      refine Finset.aemeasurable_fun_sum _ fun i _ ↦
        Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_
      exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable hYq_meas)).mul
        (((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hGeq_meas).mul
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            ((measurable_pi_apply j).comp_aemeasurable hYq_meas)))
    exact hNum_m.div hDen_m
  have hΦ_int : Integrable (fun ω ↦ Num ω / Den ω) P :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable (‖K‖ * (2 * C₁) / w.im) hΦ_bdd
  have hDen_int : Integrable Den P := by
    refine (integrable_const (1 : ℂ)).add (Integrable.of_bound ?_ (w.im⁻¹ * (2 * C₁)) ?_)
    · simp only [dotProduct, Matrix.mulVec, vecOfReal_apply, Finset.mul_sum]
      refine (Finset.aemeasurable_fun_sum _ fun i _ ↦
        Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_).aestronglyMeasurable
      exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((measurable_pi_apply i).comp_aemeasurable hYq_meas)).mul
        (((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hGeq_meas).mul
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            ((measurable_pi_apply j).comp_aemeasurable hYq_meas)))
    · exact (hv_bdd q).mono fun ω hω ↦ by
        have h0 := norm_dotProduct_mulVec_vecOfReal_le (Geq ω) (Yq ω) (Yq ω)
        have hG1 : ‖Geq ω‖ ≤ w.im⁻¹ := by
          have h1 := (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
            (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map_ofReal
            |>.l2_opNorm_inv_sub_smul_one_le (z := w) (by simpa using hw_ne)
          simpa only [RCLike.im_to_complex, abs_of_pos hw_pos] using h1
        have hY2 : ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 ≤ 2 * C₁ := by
          dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
        calc
          ‖vecOfReal (Yq ω) ⬝ᵥ (Geq ω *ᵥ vecOfReal (Yq ω))‖
              ≤ ‖Geq ω‖ * ‖WithLp.toLp 2 (Yq ω)‖ * ‖WithLp.toLp 2 (Yq ω)‖ := h0
          _ = ‖Geq ω‖ * ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 := by ring
          _ ≤ w.im⁻¹ * (2 * C₁) := by gcongr
  have hsplit (ω : Ω) :
      Num ω / Den ω - Num ω / dbar = -((Num ω / Den ω) * ((Den ω - dbar) / dbar)) := by
    have hd1 := hDen_ne ω
    dsimp only [dbar]
    field_simp [hd1, hdbar_ne]; ring
  have hdiff_eq :
      (∫ ω, Num ω / Den ω ∂P) - (∫ ω, (K * Geq ω * Qq).trace ∂P) / dbar =
        ∫ ω, -((Num ω / Den ω) * ((Den ω - dbar) / dbar)) ∂P := by
    rw [← hnum_mean, ← integral_div, ← integral_sub hΦ_int (hNum_int.div_const dbar)]
    exact integral_congr_ae (.of_forall hsplit)
  rw [show (∫ ω,
        (vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
          ((K * Geq ω) *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) /
        (1 + vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)) ⬝ᵥ
          (Geq ω *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v q ω)))) ∂P) -
      (∫ ω, (K * Geq ω * (blockDiffCov D q.1.1 q.1.2).map Complex.ofReal).trace ∂P) /
        (1 + (2 : ℂ) * f_bar) =
      (∫ ω, Num ω / Den ω ∂P) - (∫ ω, (K * Geq ω * Qq).trace ∂P) / dbar from rfl, hdiff_eq]
  have hDen_mean : ∫ ω, Den ω ∂P = 1 + ∫ ω, (Geq ω * Qq).trace ∂P := by
    dsimp only [Den]
    rw [integral_add (integrable_const 1) (hDen_int.sub (integrable_const 1) |>.congr
      (.of_forall fun ω ↦ by simp [Den])), integral_const]
    simp only [probReal_univ, one_smul]
    congr 1
    have h1 := indepFun_integral_dotProduct_mulVec_eq
      (by exact hGeq_meas) (B := w.im⁻¹) (.of_forall fun ω ↦ by
        dsimp only [Geq]
        have h1 := (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map_ofReal
          |>.l2_opNorm_inv_sub_smul_one_le (z := w) (by simpa using hw_ne)
        simpa only [RCLike.im_to_complex, abs_of_pos hw_pos] using h1) hYq4 hYq4
      (by
        have hbase := indepFun_mul_inv_weightedRankOneSumErase hξ_meas hiξ
          (fun p ↦ by
            have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
              measurable_pi_iff.2 fun x ↦ by
                simp only [blockDiffVec_apply]
                exact measurable_const.mul (measurable_pi_apply x.2)
            exact hm.comp_aemeasurable (hv_meas p)) hiY hξY 1 w q
        simp only [Matrix.one_mul] at hbase
        exact hbase.comp measurable_id (measurable_snd.prodMk measurable_snd))
    have hcross : crossMomentMatrix P Yq Yq = blockDiffCov D q.1.1 q.1.2 := by
      rw [← secondMomentMatrix_eq_crossMomentMatrix]
      exact secondMomentMatrix_blockDiffVec q.1.1 q.1.2 (hv_iso q)
    simpa [Qq, hcross] using h1
  have hDen_l1 : ∫ ω, ‖Den ω - ∫ ω', Den ω' ∂P‖ ∂P ≤ Real.sqrt ε_q := by
    have hsq : ∫ ω, ‖Den ω - ∫ ω', Den ω' ∂P‖ ^ 2 ∂P ≤ ε_q := by
      have heq : (fun ω ↦ ‖Den ω - ∫ ω', Den ω' ∂P‖ ^ 2) =
          fun ω ↦ ‖vecOfReal (Yq ω) ⬝ᵥ (Geq ω *ᵥ vecOfReal (Yq ω)) -
            ∫ ω', vecOfReal (Yq ω') ⬝ᵥ (Geq ω' *ᵥ vecOfReal (Yq ω')) ∂P‖ ^ 2 := by
        ext ω; dsimp only [Den]
        rw [integral_add (integrable_const 1) (hDen_int.sub (integrable_const 1) |>.congr
          (.of_forall fun ω' ↦ by simp [Den])), integral_const]
        simp only [probReal_univ, one_smul, add_sub_add_left_eq_sub]
      rw [heq]; exact hquad_le
    have hDen_bdd : ∀ᵐ ω ∂P, ‖Den ω‖ ≤ 1 + w.im⁻¹ * (2 * C₁) :=
      (hv_bdd q).mono fun ω hω ↦ by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]
        have h0 := norm_dotProduct_mulVec_vecOfReal_le (Geq ω) (Yq ω) (Yq ω)
        have hG1 : ‖Geq ω‖ ≤ w.im⁻¹ := by
          have h1 := (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω)
            (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω)) q).map_ofReal
            |>.l2_opNorm_inv_sub_smul_one_le (z := w) (by simpa using hw_ne)
          simpa only [RCLike.im_to_complex, abs_of_pos hw_pos] using h1
        have hY2 : ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 ≤ 2 * C₁ := by
          dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
        calc
          1 + ‖vecOfReal (Yq ω) ⬝ᵥ (Geq ω *ᵥ vecOfReal (Yq ω))‖
              ≤ 1 + ‖Geq ω‖ * ‖WithLp.toLp 2 (Yq ω)‖ * ‖WithLp.toLp 2 (Yq ω)‖ := by gcongr
          _ = 1 + ‖Geq ω‖ * ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 := by ring
          _ ≤ 1 + w.im⁻¹ * (2 * C₁) := by gcongr
    have hX_lp : MemLp (fun ω ↦ ‖Den ω - ∫ ω', Den ω' ∂P‖) 2 P :=
      MemLp.of_bound (hDen_int.sub (integrable_const _)).norm.aestronglyMeasurable
        ((1 + w.im⁻¹ * (2 * C₁)) + ‖∫ ω', Den ω' ∂P‖)
        (hDen_bdd.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by gcongr))
    have hvar := variance_nonneg (fun ω ↦ ‖Den ω - ∫ ω', Den ω' ∂P‖) P
    rw [variance_eq_sub hX_lp] at hvar
    have hcs : (∫ ω, ‖Den ω - ∫ ω', Den ω' ∂P‖ ∂P) ^ 2 ≤
        ∫ ω, ‖Den ω - ∫ ω', Den ω' ∂P‖ ^ 2 ∂P := by
      simpa only [Pi.pow_apply, sub_nonneg] using hvar
    exact Real.le_sqrt_of_sq_le (hcs.trans hsq)
  have hmean_shift :
      ‖(∫ ω', Den ω' ∂P) - dbar‖ ≤ 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r := by
    rw [hDen_mean]
    have heq :
        (1 + ∫ ω', (Geq ω' * Qq).trace ∂P) - dbar =
          (∫ ω', (Qq * (Geq ω' -
            ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
              w • 1)⁻¹)).trace ∂P) +
            ((∫ ω', (Qq * ((blockLaplacianMatrix (fun b ↦ ξ b ω')
              (fun b ↦ v b ω')).map Complex.ofReal - w • 1)⁻¹).trace ∂P) - (2 : ℂ) * f_bar) := by
      dsimp only [dbar]
      have hcomm : (∫ ω', (Geq ω' * Qq).trace ∂P) = ∫ ω', (Qq * Geq ω').trace ∂P :=
        integral_congr_ae (.of_forall fun ω' ↦ Matrix.trace_mul_comm _ _)
      rw [hcomm]
      have hGf_int : Integrable (fun ω' ↦ (Qq *
          ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
            w • 1)⁻¹).trace) P := by
        have hrew : (fun ω' ↦ (Qq *
            ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
              w • 1)⁻¹).trace) = fun ω' ↦
            (Qq * ((weightedRankOneSum (fun b ↦ ξ b ω')
              (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω'))).map Complex.ofReal -
              w • 1)⁻¹).trace :=
          funext fun ω' ↦ by rw [blockLaplacianMatrix_eq_weightedRankOneSum]
        rw [hrew]
        exact (memLp_trace_mul_inv_weightedRankOneSum hξ_meas
          (fun p ↦ by
            have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
              measurable_pi_iff.2 fun x ↦ by
                simp only [blockDiffVec_apply]
                exact measurable_const.mul (measurable_pi_apply x.2)
            exact hm.comp_aemeasurable (hv_meas p)) Qq hw_ne).integrable one_le_two
      have hGe_int : Integrable (fun ω' ↦ (Qq * Geq ω').trace) P :=
        Integrable.of_bound
          ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
            (aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
              (fun p ↦ by
                have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
                  measurable_pi_iff.2 fun x ↦ by
                    simp only [blockDiffVec_apply]
                    exact measurable_const.mul (measurable_pi_apply x.2)
                exact hm.comp_aemeasurable (hv_meas p)) Qq w q)).aestronglyMeasurable
          ((Fintype.card (Fin R × Fin D) : ℝ) * (‖Qq‖ * w.im⁻¹))
          (.of_forall fun ω' ↦ by
            refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
              (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            have h1 := norm_mul_inv_weightedRankOneSumErase_le
              (fun b ↦ ξ b ω') (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) Qq q hw_ne
            rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1)
      have hsub_int_eq :
          (∫ ω', (Qq * Geq ω').trace ∂P) -
            (∫ ω', (Qq * ((blockLaplacianMatrix (fun b ↦ ξ b ω')
              (fun b ↦ v b ω')).map Complex.ofReal - w • 1)⁻¹).trace ∂P) =
            ∫ ω', (Qq * (Geq ω' - ((blockLaplacianMatrix (fun b ↦ ξ b ω')
              (fun b ↦ v b ω')).map Complex.ofReal - w • 1)⁻¹)).trace ∂P := by
        rw [← integral_sub hGe_int hGf_int]
        exact integral_congr_ae (.of_forall fun ω' ↦ by
          simp only [Matrix.mul_sub, Matrix.trace_sub])
      rw [← hsub_int_eq]; ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ hΔ_le)
    have hsub_int : Integrable (fun ω' ↦ ‖(Qq * (Geq ω' -
        ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
          w • 1)⁻¹)).trace‖) P := by
      have hGf_int : Integrable (fun ω' ↦ (Qq *
          ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
            w • 1)⁻¹).trace) P := by
        have hrew : (fun ω' ↦ (Qq *
            ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
              w • 1)⁻¹).trace) = fun ω' ↦
            (Qq * ((weightedRankOneSum (fun b ↦ ξ b ω')
              (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω'))).map Complex.ofReal -
              w • 1)⁻¹).trace :=
          funext fun ω' ↦ by rw [blockLaplacianMatrix_eq_weightedRankOneSum]
        rw [hrew]
        exact (memLp_trace_mul_inv_weightedRankOneSum hξ_meas
          (fun p ↦ by
            have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
              measurable_pi_iff.2 fun x ↦ by
                simp only [blockDiffVec_apply]
                exact measurable_const.mul (measurable_pi_apply x.2)
            exact hm.comp_aemeasurable (hv_meas p)) Qq hw_ne).integrable one_le_two
      have hGe_int : Integrable (fun ω' ↦ (Qq * Geq ω').trace) P :=
        Integrable.of_bound
          ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
            (aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas
              (fun p ↦ by
                have hm : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
                  measurable_pi_iff.2 fun x ↦ by
                    simp only [blockDiffVec_apply]
                    exact measurable_const.mul (measurable_pi_apply x.2)
                exact hm.comp_aemeasurable (hv_meas p)) Qq w q)).aestronglyMeasurable
          ((Fintype.card (Fin R × Fin D) : ℝ) * (‖Qq‖ * w.im⁻¹))
          (.of_forall fun ω' ↦ by
            refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
              (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            have h1 := norm_mul_inv_weightedRankOneSumErase_le
              (fun b ↦ ξ b ω') (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) Qq q hw_ne
            rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1)
      exact ((hGe_int.sub hGf_int).congr
        (.of_forall fun ω' ↦ by simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.trace_sub])).norm
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hsub_int (integrable_const (8 * C₁ / ((D : ℝ) * w.im ^ 2)))
        ((hv_bdd q).and (hξ01 q) |>.mono fun ω' ⟨hω', hξq⟩ ↦ ?_)).trans_eq (by simp))
    dsimp only [Geq]
    rw [show ((weightedRankOneSumErase (fun b ↦ ξ b ω')
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q).map Complex.ofReal - w • 1)⁻¹ -
        ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map
          Complex.ofReal - w • 1)⁻¹ =
        -(((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
          w • 1)⁻¹ - ((weightedRankOneSumErase (fun b ↦ ξ b ω')
          (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q).map Complex.ofReal - w • 1)⁻¹)
          by abel, Matrix.mul_neg, Matrix.trace_neg, norm_neg]
    have hGf_eq :
        ((blockLaplacianMatrix (fun b ↦ ξ b ω') (fun b ↦ v b ω')).map Complex.ofReal -
          w • 1)⁻¹ =
          (((weightedRankOneSumErase (fun b ↦ ξ b ω')
              (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q) +
            ξ q ω' • vecMulVec (Yq ω') (Yq ω')).map Complex.ofReal - w • 1)⁻¹ := by
      dsimp only [Yq]
      rw [blockLaplacianMatrix_eq_weightedRankOneSum, weightedRankOneSum_eq_erase_add]
    rw [hGf_eq]
    have h0 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le
      (isHermitian_weightedRankOneSumErase (fun b ↦ ξ b ω')
        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v b ω')) q) Qq (ξ q ω') (Yq ω') hw_ne
    have hξ1 : |ξ q ω'| ≤ 1 := by
      rcases hξq with h0' | h1'
      · simp [h0']
      · simp [h1']
    have hQ1 : ‖Qq‖ ≤ 4 * (D : ℝ)⁻¹ := l2_opNorm_map_ofReal_blockDiffCov_le q.1.1 q.1.2
    have hY1 : ‖WithLp.toLp 2 (Yq ω')‖ ^ 2 ≤ 2 * C₁ := by
      dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
    calc
      _ ≤ |ξ q ω'| * ‖Qq‖ * ‖WithLp.toLp 2 (Yq ω')‖ ^ 2 / w.im ^ 2 := h0
      _ ≤ 1 * (4 * (D : ℝ)⁻¹) * (2 * C₁) / w.im ^ 2 := by gcongr
      _ = 8 * C₁ / ((D : ℝ) * w.im ^ 2) := by ring
  have hrem_int : Integrable (fun ω ↦ -((Num ω / Den ω) * ((Den ω - dbar) / dbar))) P :=
    (hΦ_int.sub (hNum_int.div_const dbar)).congr (.of_forall hsplit)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_rem :
      (fun ω ↦ ‖-((Num ω / Den ω) * ((Den ω - dbar) / dbar))‖) ≤ᵐ[P]
        fun ω ↦ (‖K‖ * (2 * C₁) / w.im) * (4 / 3) *
          (‖Den ω - ∫ ω', Den ω' ∂P‖ + ‖(∫ ω', Den ω' ∂P) - dbar‖) := by
    filter_upwards [hΦ_bdd] with ω hΦω
    rw [norm_neg, norm_mul, norm_div (Den ω - dbar) dbar]
    have hdbar_inv : ‖dbar‖⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hden_tri : ‖Den ω - dbar‖ ≤ ‖Den ω - ∫ ω', Den ω' ∂P‖ + ‖(∫ ω', Den ω' ∂P) - dbar‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (Den ω) (∫ ω', Den ω' ∂P) dbar
    calc
      ‖Num ω / Den ω‖ * (‖Den ω - dbar‖ / ‖dbar‖)
          = ‖Num ω / Den ω‖ * ‖dbar‖⁻¹ * ‖Den ω - dbar‖ := by rw [div_eq_mul_inv]; ring
      _ ≤ (‖K‖ * (2 * C₁) / w.im) * (4 / 3) *
            (‖Den ω - ∫ ω', Den ω' ∂P‖ + ‖(∫ ω', Den ω' ∂P) - dbar‖) := by gcongr
  have hl1_int : Integrable (fun ω ↦ ‖Den ω - ∫ ω', Den ω' ∂P‖) P :=
    (hDen_int.sub (integrable_const _)).norm
  refine (integral_mono_ae hrem_int.norm
    ((hl1_int.add (integrable_const _)).const_mul _) hpt_rem).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hl1_int (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  have hsum_le :
      (∫ ω, ‖Den ω - ∫ ω', Den ω' ∂P‖ ∂P) + ‖(∫ ω', Den ω' ∂P) - dbar‖ ≤
        Real.sqrt ε_q + 8 * C₁ / ((D : ℝ) * w.im ^ 2) + Δ_r := by
    rw [add_assoc]
    exact add_le_add hDen_l1 hmean_shift
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

end BlockLaplacianHelpers

end Papers.arxiv_2103_03204

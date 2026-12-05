module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.Contraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Lower Bound Estimation for the Indefinite Quadratic Form `\|\mathbf{w}^k -
  \tilde{\mathbf{w}}^k\|_G^2` (`arXiv:2103.16752` §3.2)

Establishes a lower bound on the potentially indefinite quadratic form
`\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_G^2` in terms of consecutive primal residual norms and
the telescoping difference `\|\mathbf{E}^{k+1}\|^2 - \|\mathbf{E}^k\|^2`.

## Main declarations

- `quadFormG_lower_bound_step1`: block decomposition lower bound for
  `\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_G^2` (`Lemma 6`).
- `y_subproblem_cross_bound`: cross-term inequality from consecutive `y`-subproblem optimality
  conditions (`Lemma 7`).
- `quadFormG_lower_bound`: complete lower bound with positive coefficients `\xi_1, \xi_2 > 0`
  and `\xi_3 \ge 0` (`Theorem 3`).

## Source correspondence

- `main.tex` Section 3.2.

## Formalization notes

- Lemma 7 and Theorem 3 hold for `k \ge 1` (rather than
  `k = 0`), because the proof of Lemma 7 invokes the optimality condition of the `y`-subproblem
  at iteration `k - 1` and the dual update `\lambda^k = \lambda^{k-1/2} - \tau\beta\mathbf{E}^k`.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix
open Filter Topology

public section

private lemma inner_toEuclideanLin_transpose_local {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma toEuclideanLin_mul_apply_local {n k d : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- First-stage lower bound on `\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_G^2`
(`Lemma 6`). -/
theorem quadFormG_lower_bound_step1 {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ) :
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ k : ℕ,
      ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
        β * (1 - α) * ‖Matrix.toEuclideanLin B (resEySucc iter.w k)‖ ^ 2 +
        β * (2 - α - τ) * ‖resE A B b iter.w (k + 1)‖ ^ 2 -
        2 * β * (1 - α) *
          inner ℝ (resE A B b iter.w (k + 1)) (Matrix.toEuclideanLin B (resEySucc iter.w k)) ≤
      innerW (iter.w k - wTilde A B b β iter.w k)
        (opG A B r μ β α τ (iter.w k - wTilde A B b β iter.w k)) := by
  have h1mu_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  let ξ₁ : ℝ := β * (γ * (1 - μ) - ((p : ℝ) - 1))
  have hξ₁_pos : 0 < ξ₁ := by
    have : (p : ℝ) - 1 < γ * (1 - μ) := (div_lt_iff₀ h1mu_pos).mp hγ
    exact mul_pos hβ (by linarith)
  refine ⟨ξ₁, hξ₁_pos, fun k ↦ ?_⟩
  let wk := iter.w k
  let wt := wTilde A B b β iter.w k
  let diff := wk - wt
  have hG1_part :
      ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) ≤
        ∑ i : Fin p, inner ℝ (diff.1 i) ((opG A B r μ β α τ diff).1 i) := by
    have hr_gram : ∀ i : Fin p,
        γ * β * ‖Matrix.toEuclideanLin (A i) (diff.1 i)‖ ^ 2 ≤ r i * ‖diff.1 i‖ ^ 2 := by
      intro i
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
      have hγ_pos : 0 < γ := by
        have h0 : 0 ≤ ((p : ℝ) - 1) / (1 - μ) := div_nonneg (by linarith) (le_of_lt h1mu_pos)
        linarith
      have hgram : ‖Matrix.toEuclideanLin (A i) (diff.1 i)‖ ^ 2 =
          inner ℝ (diff.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (diff.1 i)) := by
        rw [toEuclideanLin_mul_apply_local,
          inner_toEuclideanLin_transpose_local,
          real_inner_self_eq_norm_sq]
      have hop : inner ℝ (diff.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (diff.1 i)) ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ * ‖diff.1 i‖ ^ 2 := by
        have hcs := real_inner_le_norm (diff.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (diff.1 i))
        have hclm : ‖Matrix.toEuclideanLin ((A i)ᵀ * A i) (diff.1 i)‖ ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ * ‖diff.1 i‖ := by
          rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
          exact (Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)).le_opNorm (diff.1 i)
        nlinarith [norm_nonneg (diff.1 i)]
      have hri := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg ‖diff.1 i‖)
      have hgb : 0 < γ * β := mul_pos hγ_pos hβ
      nlinarith [hgram, hop, hri, hgb]
    let u : Fin p → EuclideanSpace ℝ (Fin n) := fun i ↦ Matrix.toEuclideanLin (A i) (diff.1 i)
    have hcross :
        (∑ i : Fin p, ∑ j : Fin p, if j = i then 0 else inner ℝ (u i) (u j)) =
        ‖∑ i : Fin p, u i‖ ^ 2 - ∑ i : Fin p, ‖u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have hsplit_i : ∀ i : Fin p,
          inner ℝ (u i) (∑ j : Fin p, u j) =
            ‖u i‖ ^ 2 + ∑ j : Fin p, if j = i then 0 else inner ℝ (u i) (u j) := by
        intro i
        rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
          have hji : j = i := by
            by_contra hne
            exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          simp [hji])]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hji]
      simp_rw [hsplit_i, Finset.sum_add_distrib]
      ring
    have hu_norm_eq : ∀ i : Fin p, ‖u i‖ ^ 2 =
        ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2 := by
      intro i
      have hdiff_i : diff.1 i = -resExSucc iter.w k i := by
        simp only [diff, wk, wt, Prod.fst_sub, Pi.sub_apply, wTilde_fst, resExSucc_apply]
        abel
      dsimp [u]
      rw [hdiff_i, map_neg, norm_neg]
    simp only [opG_apply_fst, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag_le : β * (γ * (1 - μ)) * (∑ i : Fin p, ‖u i‖ ^ 2) ≤
        ∑ i : Fin p, (1 - μ) * r i * ‖diff.1 i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hri := hr_gram i
      nlinarith
    have hoff_eq :
        (∑ i : Fin p, inner ℝ (diff.1 i)
          (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (diff.1 j))) =
        ∑ i : Fin p, ∑ j : Fin p, if j = i then 0 else inner ℝ (u i) (u j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp
      · dsimp [u]
        rw [toEuclideanLin_mul_apply_local,
          inner_toEuclideanLin_transpose_local]
    have hsum_u_sq : ‖∑ i : Fin p, u i‖ ^ 2 ≤ (p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        inner ℝ (∑ i : Fin p, u i) (∑ j : Fin p, u j)
          = ∑ i : Fin p, ∑ j : Fin p, inner ℝ (u i) (u j) := by
              simp_rw [sum_inner, inner_sum]
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, (1 / 2 : ℝ) * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hcs := real_inner_le_norm (u i) (u j)
              nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
        _ = (p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    simp_rw [← hu_norm_eq]
    rw [hoff_eq, hcross]
    dsimp [ξ₁]
    nlinarith
  have hG2_part :
      β * (1 - α) * ‖Matrix.toEuclideanLin B (resEySucc iter.w k)‖ ^ 2 +
        β * (2 - α - τ) * ‖resE A B b iter.w (k + 1)‖ ^ 2 -
        2 * β * (1 - α) *
          inner ℝ (resE A B b iter.w (k + 1)) (Matrix.toEuclideanLin B (resEySucc iter.w k)) =
      inner ℝ diff.2.1 (opG A B r μ β α τ diff).2.1 +
        inner ℝ diff.2.2 (opG A B r μ β α τ diff).2.2 := by
    let ey := resEySucc iter.w k
    let E1 := resE A B b iter.w (k + 1)
    have hdiff_y : diff.2.1 = -ey := by
      simp only [diff, wk, wt, ey, Prod.snd_sub, Prod.fst_sub, wTilde_snd_fst, resEySucc_def]
      abel
    have hdiff_lam : diff.2.2 = β • (E1 - Matrix.toEuclideanLin B ey) := by
      simp only [diff, wk, wt, E1, ey, Prod.snd_sub, wTilde_snd_snd, resE_def,
        resEySucc_def, map_sub]
      module
    rw [opG_apply_snd_fst, opG_apply_snd_snd, hdiff_y, hdiff_lam]
    simp only [inner_add_right, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      inner_neg_right, inner_neg_left, map_neg, map_smul, map_sub, conj_trivial]
    have hBB_norm : inner ℝ ey (Matrix.toEuclideanLin (Bᵀ * B) ey) =
        ‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local,
        real_inner_self_eq_norm_sq]
    have hB_adj1 : inner ℝ ey (Matrix.toEuclideanLin Bᵀ E1) =
        inner ℝ E1 (Matrix.toEuclideanLin B ey) := by
      rw [inner_toEuclideanLin_transpose_local,
        real_inner_comm]
    have hB_adj2 : inner ℝ ey (Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B ey)) =
        ‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
      rw [inner_toEuclideanLin_transpose_local,
        real_inner_self_eq_norm_sq]
    have hE1_norm : inner ℝ E1 E1 = ‖E1‖ ^ 2 := real_inner_self_eq_norm_sq E1
    have hBey_norm : inner ℝ (Matrix.toEuclideanLin B ey) (Matrix.toEuclideanLin B ey) =
        ‖Matrix.toEuclideanLin B ey‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hsym_E : inner ℝ (Matrix.toEuclideanLin B ey) E1 =
        inner ℝ E1 (Matrix.toEuclideanLin B ey) := real_inner_comm _ _
    rw [hBB_norm, hB_adj1, hB_adj2, hE1_norm, hBey_norm, hsym_E]
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hβ_ne]
    ring
  simp only [innerW_def]
  change _ ≤ ∑ i : Fin p, inner ℝ (diff.1 i) ((opG A B r μ β α τ diff).1 i) +
      inner ℝ diff.2.1 (opG A B r μ β α τ diff).2.1 +
      inner ℝ diff.2.2 (opG A B r μ β α τ diff).2.2
  linarith only [hG1_part, hG2_part]

/-- Cross-term lower bound from consecutive `y`-subproblem optimality conditions
(`Lemma 7`). Holds for `k \ge 1`. -/
theorem y_subproblem_cross_bound {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} {μ β α τ : ℝ}
    (hβ : 0 < β) (hα : -1 < α)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    {k : ℕ} (hk : 1 ≤ k) :
    ((τ - 1) / (1 + α)) *
        inner ℝ (resE A B b iter.w k) (Matrix.toEuclideanLin B (resEySucc iter.w k)) -
      (α / (1 + α)) * ‖Matrix.toEuclideanLin B (resEySucc iter.w k)‖ ^ 2 ≤
    inner ℝ (resE A B b iter.w (k + 1)) (-Matrix.toEuclideanLin B (resEySucc iter.w k)) := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1a_pos : 0 < 1 + α := by linarith
  have hvi_curr := iter.y_succ_vi (k₀ + 1) (iter.w (k₀ + 1)).2.1 (iter.y_succ_mem k₀)
  have hvi_prev := iter.y_succ_vi k₀ (iter.w (k₀ + 2)).2.1 (iter.y_succ_mem (k₀ + 1))
  let ey := resEySucc iter.w (k₀ + 1)
  let E_curr := resE A B b iter.w (k₀ + 2)
  let E_prev := resE A B b iter.w (k₀ + 1)
  have hdiff_prev : (iter.w (k₀ + 1)).2.1 - (iter.w (k₀ + 2)).2.1 = -ey := by
    simp only [ey, resEySucc_def]
    abel
  have hdiff_curr : (iter.w (k₀ + 2)).2.1 - (iter.w (k₀ + 1)).2.1 = ey := rfl
  have hadd_vi :
      0 ≤ inner ℝ (-Matrix.toEuclideanLin B ey)
        (iter.lamHalf k₀ - iter.lamHalf (k₀ + 1) + β • (E_curr - E_prev)) := by
    have h1 :
        inner ℝ ((iter.w (k₀ + 1)).2.1 - (iter.w (k₀ + 2)).2.1)
          (-(Matrix.toEuclideanLin Bᵀ (iter.lamHalf (k₀ + 1))) +
            β • Matrix.toEuclideanLin Bᵀ
              (blockMul A (iter.w (k₀ + 2)).1 + Matrix.toEuclideanLin B (iter.w (k₀ +
                2)).2.1 - b)) =
        inner ℝ (-Matrix.toEuclideanLin B ey)
          (-(iter.lamHalf (k₀ + 1)) + β • E_curr) := by
      rw [hdiff_prev, inner_add_right, inner_neg_right, inner_smul_right,
        inner_toEuclideanLin_transpose_local, inner_toEuclideanLin_transpose_local,
        map_neg, inner_add_right, inner_neg_right, inner_smul_right]
      simp [E_curr, resE_def]
    have h2 :
        inner ℝ ((iter.w (k₀ + 2)).2.1 - (iter.w (k₀ + 1)).2.1)
          (-(Matrix.toEuclideanLin Bᵀ (iter.lamHalf k₀)) +
            β • Matrix.toEuclideanLin Bᵀ
              (blockMul A (iter.w (k₀ + 1)).1 + Matrix.toEuclideanLin B (iter.w (k₀ +
                1)).2.1 - b)) =
        inner ℝ (-Matrix.toEuclideanLin B ey)
          (iter.lamHalf k₀ - β • E_prev) := by
      simp only [hdiff_curr, inner_add_right, inner_neg_right, inner_smul_right,
        inner_toEuclideanLin_transpose_local, inner_neg_left, inner_sub_right, E_prev, resE_def]
      ring
    rw [h1] at hvi_curr
    rw [h2] at hvi_prev
    have hsum :
        (-(iter.lamHalf (k₀ + 1)) + β • E_curr) + (iter.lamHalf k₀ - β • E_prev) =
        iter.lamHalf k₀ - iter.lamHalf (k₀ + 1) + β • (E_curr - E_prev) := by
      rw [smul_sub]
      abel
    rw [← hsum, inner_add_right]
    linarith
  have hlam_diff :
      iter.lamHalf k₀ - iter.lamHalf (k₀ + 1) =
        (τ * β) • E_prev + (α * β) • E_curr - (α * β) • Matrix.toEuclideanLin B ey := by
    have hprev_lam : (iter.w (k₀ + 1)).2.2 = iter.lamHalf k₀ - (τ * β) • E_prev := by
      rw [iter.lam_succ_eq k₀]
      simp [E_prev, resE_def]
    have hcurr_half : iter.lamHalf (k₀ + 1) =
        (iter.w (k₀ + 1)).2.2 - (α * β) • (E_curr - Matrix.toEuclideanLin B ey) := by
      rw [iter.lamHalf_eq (k₀ + 1)]
      congr 2
      simp only [E_curr, ey, resE_def, resEySucc_def, map_sub]
      abel
    rw [hcurr_half, hprev_lam, smul_sub]
    abel
  rw [hlam_diff] at hadd_vi
  have hcomb_vec :
      (τ * β) • E_prev + (α * β) • E_curr - (α * β) • Matrix.toEuclideanLin B ey +
        β • (E_curr - E_prev) =
      ((1 + α) * β) • E_curr + ((τ - 1) * β) • E_prev - (α * β) • Matrix.toEuclideanLin B ey := by
    module
  rw [hcomb_vec, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right] at hadd_vi
  have hterm2 : inner ℝ (-Matrix.toEuclideanLin B ey) E_prev =
      -inner ℝ E_prev (Matrix.toEuclideanLin B ey) := by
    rw [inner_neg_left, real_inner_comm]
  have hterm3 : inner ℝ (-Matrix.toEuclideanLin B ey) (Matrix.toEuclideanLin B ey) =
      -‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hterm2, hterm3] at hadd_vi
  have hscale_pos : 0 < (1 + α) * β := mul_pos h1a_pos hβ
  have hdiv := div_nonneg hadd_vi (le_of_lt hscale_pos)
  have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have halg :
      (((1 + α) * β) * inner ℝ (-Matrix.toEuclideanLin B ey) E_curr +
        ((τ - 1) * β) * -inner ℝ E_prev (Matrix.toEuclideanLin B ey) -
        (α * β) * -‖Matrix.toEuclideanLin B ey‖ ^ 2) / ((1 + α) * β) =
      inner ℝ E_curr (-Matrix.toEuclideanLin B ey) -
        (((τ - 1) / (1 + α)) * inner ℝ E_prev (Matrix.toEuclideanLin B ey) -
          (α / (1 + α)) * ‖Matrix.toEuclideanLin B ey‖ ^ 2) := by
    rw [real_inner_comm (-Matrix.toEuclideanLin B ey) E_curr]
    field_simp [h1a_ne, hβ_ne]
    ring
  rw [halg] at hdiv
  dsimp [E_curr, E_prev, ey] at hdiv
  linarith

/-- Lower bound estimation for `\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_G^2`
(`Theorem 3`). Holds for `k \ge 1`. -/
theorem quadFormG_lower_bound {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ) :
    ∃ ξ₁ ξ₂ ξ₃ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧ ∀ k : ℕ, 1 ≤ k →
      ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
        ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
        ξ₃ * (‖resE A B b iter.w (k + 1)‖ ^ 2 - ‖resE A B b iter.w k‖ ^ 2) ≤
      innerW (iter.w k - wTilde A B b β iter.w k)
        (opG A B r μ β α τ (iter.w k - wTilde A B b β iter.w k)) := by
  obtain ⟨hα_gt, hα_lt, _, hquad_pos⟩ := mem_stepsizeRegionK_iff.mp hK
  have h1a_pos : 0 < 1 + α := by linarith
  have h1sub_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  obtain ⟨ξ₁, hξ₁_pos, hstep1⟩ := quadFormG_lower_bound_step1 hμ0 hμ1 hγ hβ hr iter
  let ξ₂ : ℝ := β * (2 - α - τ - (1 - τ) ^ 2 / (1 + α))
  let ξ₃ : ℝ := β * (1 - τ) ^ 2 / (1 + α)
  have hξ₂_pos : 0 < ξ₂ := by
    have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
    have hnum : 0 < (1 + α) * (2 - α - τ) - (1 - τ) ^ 2 := by linarith
    have hdiv : 0 < 2 - α - τ - (1 - τ) ^ 2 / (1 + α) := by
      rw [sub_div' h1a_ne, div_pos_iff]
      exact Or.inl ⟨by linarith, h1a_pos⟩
    exact mul_pos hβ hdiv
  have hξ₃_nonneg : 0 ≤ ξ₃ := by positivity
  refine ⟨ξ₁, ξ₂, ξ₃, hξ₁_pos, hξ₂_pos, hξ₃_nonneg, fun k hk ↦ ?_⟩
  have h1 := hstep1 k
  have h2 := y_subproblem_cross_bound hβ hα_gt iter hk
  let E1 := resE A B b iter.w (k + 1)
  let E0 := resE A B b iter.w k
  let Bey := Matrix.toEuclideanLin B (resEySucc iter.w k)
  have hcross_rewrite :
      -2 * β * (1 - α) * inner ℝ E1 Bey = 2 * β * (1 - α) * inner ℝ E1 (-Bey) := by
    rw [inner_neg_right]
    ring
  have hmul_y :
      2 * β * (1 - α) * (((τ - 1) / (1 + α)) * inner ℝ E0 Bey - (α / (1 + α)) * ‖Bey‖ ^ 2) ≤
        2 * β * (1 - α) * inner ℝ E1 (-Bey) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcs :
      -(1 - τ) ^ 2 * ‖E0‖ ^ 2 - (1 - α) ^ 2 * ‖Bey‖ ^ 2 ≤
        2 * (1 - α) * (τ - 1) * inner ℝ E0 Bey := by
    have habs_cs : |2 * (1 - α) * (τ - 1) * inner ℝ E0 Bey| ≤
        2 * (|1 - τ| * ‖E0‖) * (|1 - α| * ‖Bey‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm τ 1]
      have hinner_abs := abs_real_inner_le_norm E0 Bey
      have hmul := mul_le_mul_of_nonneg_left hinner_abs
        (by positivity : 0 ≤ 2 * |1 - α| * |1 - τ|)
      linarith only [hmul]
    have hamgm : 2 * (|1 - τ| * ‖E0‖) * (|1 - α| * ‖Bey‖) ≤
        (1 - τ) ^ 2 * ‖E0‖ ^ 2 + (1 - α) ^ 2 * ‖Bey‖ ^ 2 := by
      have hsq : 0 ≤ (|1 - τ| * ‖E0‖ - |1 - α| * ‖Bey‖) ^ 2 := sq_nonneg _
      have ha1 : |1 - τ| ^ 2 = (1 - τ) ^ 2 := sq_abs _
      have ha2 : |1 - α| ^ 2 = (1 - α) ^ 2 := sq_abs _
      nlinarith
    linarith [neg_abs_le (2 * (1 - α) * (τ - 1) * inner ℝ E0 Bey)]
  have hcs_scaled :
      (β / (1 + α)) * (-(1 - τ) ^ 2 * ‖E0‖ ^ 2 - (1 - α) ^ 2 * ‖Bey‖ ^ 2) ≤
        2 * β * (1 - α) * ((τ - 1) / (1 + α)) * inner ℝ E0 Bey := by
    have hscale_pos : 0 < β / (1 + α) := div_pos hβ h1a_pos
    have hmul := mul_le_mul_of_nonneg_left hcs (le_of_lt hscale_pos)
    convert hmul using 1
    ring
  have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
  have hid_final :
      ξ₂ * ‖E1‖ ^ 2 + ξ₃ * (‖E1‖ ^ 2 - ‖E0‖ ^ 2) =
      β * (1 - α) * ‖Bey‖ ^ 2 + β * (2 - α - τ) * ‖E1‖ ^ 2 +
        ((β / (1 + α)) * (-(1 - τ) ^ 2 * ‖E0‖ ^ 2 - (1 - α) ^ 2 * ‖Bey‖ ^ 2) -
          2 * β * (1 - α) * (α / (1 + α)) * ‖Bey‖ ^ 2) := by
    dsimp [ξ₂, ξ₃]
    field_simp [h1a_ne]
    ring
  dsimp [E1, E0, Bey] at hcross_rewrite hmul_y hcs_scaled hid_final
  linarith only [h1, hcross_rewrite, hmul_y, hcs_scaled, hid_final]

lemma norm_finset_sum_sq_le {p n : ℕ} (u : Fin p → EuclideanSpace ℝ (Fin n)) :
    ‖∑ i : Fin p, u i‖ ^ 2 ≤ (p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  calc
    inner ℝ (∑ i : Fin p, u i) (∑ j : Fin p, u j)
      = ∑ i : Fin p, ∑ j : Fin p, inner ℝ (u i) (u j) := by simp_rw [sum_inner, inner_sum]
    _ ≤ ∑ i : Fin p, ∑ j : Fin p, (1 / 2 : ℝ) * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hcs := real_inner_le_norm (u i) (u j)
          nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
    _ = (p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

lemma norm_sub_sub_sq_le {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    ‖x - y - z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖x - y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    linarith [norm_sub_le (x - y) z, norm_sub_le x y]
  have h2 : (‖x‖ + ‖y‖ + ‖z‖) ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2

lemma injective_rect_coercive {n d : ℕ}
    (M : Matrix (Fin n) (Fin d) ℝ)
    (hM : Function.Injective (Matrix.toEuclideanLin M)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin M v‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      ⟨EuclideanSpace.single (Classical.arbitrary _) 1, by simp⟩
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere 0 1
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ‖Matrix.toEuclideanLin M v‖ ^ 2 :=
      ((Matrix.toEuclideanLin M).continuous_of_finiteDimensional.norm).pow 2
    obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hv0_ne : v0 ≠ 0 := fun h0 ↦ by simp [h0] at hv0_mem
    have hc_pos : 0 < ‖Matrix.toEuclideanLin M v0‖ ^ 2 := by
      have : Matrix.toEuclideanLin M v0 ≠ 0 := fun h0 ↦ hv0_ne (hM (by simpa using h0))
      exact sq_pos_of_pos (norm_pos_iff.mpr this)
    refine ⟨‖Matrix.toEuclideanLin M v0‖ ^ 2, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hnorm_ne : ‖v‖ ≠ 0 := ne_of_gt hnorm_pos
      have hu_mem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_ne]
      have hmin : ‖Matrix.toEuclideanLin M v0‖ ^ 2 ≤
          ‖Matrix.toEuclideanLin M (‖v‖⁻¹ • v)‖ ^ 2 := hv0_min hu_mem
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        mul_pow, inv_pow] at hmin
      have := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_ne), one_mul] at this
      exact this

lemma primalX_norm_sq_le_sum {p : ℕ} {m : Fin p → ℕ} (x : PrimalX p m) :
    ‖x‖ ^ 2 ≤ ∑ i : Fin p, ‖x i‖ ^ 2 := by
  let S : ℝ := Real.sqrt (∑ i : Fin p, ‖x i‖ ^ 2)
  have hle : ‖x‖ ≤ S := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j ↦ ‖x j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  have hsq := pow_le_pow_left₀ (norm_nonneg x) hle 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

lemma varW_norm_sq_le_normSqW {p n d : ℕ} {m : Fin p → ℕ} (u : VarW p n d m) :
    ‖u‖ ^ 2 ≤ normSqW u := by
  rw [normSqW_eq_sum]
  have hprod : ‖u‖ = max ‖u.1‖ (max ‖u.2.1‖ ‖u.2.2‖) := by
    rw [Prod.norm_def, Prod.norm_def]
  have hS_nn : 0 ≤ (∑ i : Fin p, ‖u.1 i‖ ^ 2) + ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2 :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _)
  let R : ℝ := Real.sqrt ((∑ i : Fin p, ‖u.1 i‖ ^ 2) + ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2)
  have hx : ‖u.1‖ ≤ R := by
    have h1 := primalX_norm_sq_le_sum u.1
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u.2.1‖, sq_nonneg ‖u.2.2‖])
  have hy : ‖u.2.1‖ ≤ R := Real.le_sqrt_of_sq_le
    (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖u.1 i‖,
      sq_nonneg ‖u.2.2‖])
  have hlam : ‖u.2.2‖ ≤ R := Real.le_sqrt_of_sq_le
    (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖u.1 i‖,
      sq_nonneg ‖u.2.1‖])
  have hu_le : ‖u‖ ≤ R := by
    rw [hprod]
    exact max_le hx (max_le hy hlam)
  have hsq := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
  rwa [Real.sq_sqrt hS_nn] at hsq

lemma continuous_innerW {α : Type*} [TopologicalSpace α] {p n d : ℕ} {m : Fin p → ℕ}
    {f₁ f₂ : α → VarW p n d m} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun a ↦ innerW (f₁ a) (f₂ a)) := by
  have hsum : ∀ s : Finset (Fin p),
      Continuous (fun a ↦ ∑ i ∈ s, inner ℝ ((f₁ a).1 i) ((f₂ a).1 i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      have heq : (fun a ↦ ∑ j ∈ insert i s, inner ℝ ((f₁ a).1 j) ((f₂ a).1 j)) =
          fun a ↦ inner ℝ ((f₁ a).1 i) ((f₂ a).1 i) +
            ∑ j ∈ s, inner ℝ ((f₁ a).1 j) ((f₂ a).1 j) := by
        ext a; exact Finset.sum_insert hi
      rw [heq]
      have hp1 : Continuous (fun a ↦ (f₁ a).1 i) :=
        ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp continuous_fst).comp h₁
      have hp2 : Continuous (fun a ↦ (f₂ a).1 i) :=
        ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp continuous_fst).comp h₂
      exact (hp1.inner hp2).add ih
  simp only [innerW_def]
  exact ((hsum Finset.univ).add
    (((continuous_fst.comp continuous_snd).comp h₁).inner
      ((continuous_fst.comp continuous_snd).comp h₂))).add
    (((continuous_snd.comp continuous_snd).comp h₁).inner
      ((continuous_snd.comp continuous_snd).comp h₂))

lemma tendsto_innerW {α : Type*} {l : Filter α} {p n d : ℕ} {m : Fin p → ℕ}
    {uSeq vSeq : α → VarW p n d m} {u0 v0 : VarW p n d m}
    (hu : Tendsto uSeq l (nhds u0)) (hv : Tendsto vSeq l (nhds v0)) :
    Tendsto (fun j ↦ innerW (uSeq j) (vSeq j)) l (nhds (innerW u0 v0)) := by
  simp only [innerW_def]
  have hu1 : Tendsto (fun j ↦ (uSeq j).1) l (nhds u0.1) := (continuous_fst.tendsto u0).comp hu
  have hv1 : Tendsto (fun j ↦ (vSeq j).1) l (nhds v0.1) := (continuous_fst.tendsto v0).comp hv
  have hu21 : Tendsto (fun j ↦ (uSeq j).2.1) l (nhds u0.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto u0).comp hu
  have hv21 : Tendsto (fun j ↦ (vSeq j).2.1) l (nhds v0.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto v0).comp hv
  have hu22 : Tendsto (fun j ↦ (uSeq j).2.2) l (nhds u0.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto u0).comp hu
  have hv22 : Tendsto (fun j ↦ (vSeq j).2.2) l (nhds v0.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto v0).comp hv
  have hx : Tendsto (fun j ↦ ∑ i : Fin p, inner ℝ ((uSeq j).1 i) ((vSeq j).1 i))
      l (nhds (∑ i : Fin p, inner ℝ (u0.1 i) (v0.1 i))) := by
    have hsum : ∀ s : Finset (Fin p),
        Tendsto (fun j ↦ ∑ i ∈ s, inner ℝ ((uSeq j).1 i) ((vSeq j).1 i))
          l (nhds (∑ i ∈ s, inner ℝ (u0.1 i) (v0.1 i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert i s hi ih =>
        have heq : (fun j ↦ ∑ k ∈ insert i s, inner ℝ ((uSeq j).1 k) ((vSeq j).1 k)) =
            fun j ↦ inner ℝ ((uSeq j).1 i) ((vSeq j).1 i) +
              ∑ k ∈ s, inner ℝ ((uSeq j).1 k) ((vSeq j).1 k) := by
          ext j; exact Finset.sum_insert hi
        rw [heq, Finset.sum_insert hi]
        exact ((tendsto_pi_nhds.mp hu1 i).inner (tendsto_pi_nhds.mp hv1 i)).add ih
    exact hsum Finset.univ
  exact (hx.add (hu21.inner hv21)).add (hu22.inner hv22)

lemma continuous_viOp {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    Continuous (viOp A B b) := by
  have hvi0 : Continuous (viOp A B 0 : VarW p n d m → VarW p n d m) := by
    let viLin : VarW p n d m →ₗ[ℝ] VarW p n d m :=
      { toFun := viOp A B 0
        map_add' := fun u v ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
          · simp [viOp_fst, map_add]; abel
          · simp [viOp_snd_fst, map_add]; abel
          · simp [viOp_snd_snd, blockMul_add, map_add]; abel
        map_smul' := fun c u ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
          · simp [viOp_fst, map_smul]
          · simp [viOp_snd_fst, map_smul]
          · simp [viOp_snd_snd, blockMul_def, Finset.smul_sum, map_smul] }
    exact viLin.continuous_of_finiteDimensional
  have hveq : (viOp A B b : VarW p n d m → VarW p n d m) =
      fun u ↦ viOp A B 0 u - ((0 : PrimalX p m), (0 : EuclideanSpace ℝ (Fin d)), b) := by
    ext u : 1
    refine Prod.ext (funext fun i ↦ by simp [viOp_fst])
      (Prod.ext (by simp [viOp_snd_fst]) (by simp [viOp_snd_snd]))
  rw [hveq]
  exact hvi0.sub continuous_const

lemma sum_Icc_sub_succ (Φ : ℕ → ℝ) (a T : ℕ) :
    (∑ k ∈ Finset.Icc a (a + T), (Φ (k + 1) - Φ k)) = Φ (a + T + 1) - Φ a := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hins : Finset.Icc a (a + (T + 1)) = insert (a + T + 1) (Finset.Icc a (a + T)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih]
    ring_nf

lemma opH_quad_nonneg {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (d0 : VarW p n d m) :
    0 ≤ innerW d0 (opH A B r μ β α τ d0) := by
  obtain ⟨_, hα_lt, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  simp only [innerW_def, opH_apply_fst, opQ_apply_fst, opH_apply_snd_fst, opH_apply_snd_snd]
  have hq1 : 0 ≤ ∑ i : Fin p, inner ℝ (d0.1 i) (((1 + μ) * r i) • d0.1 i -
      β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (d0.1 j)) := by
    cases p with
    | zero => simp
    | succ m0 =>
      have h1mu_pos : 0 < 1 + μ := by linarith
      have hγ_pos : 0 < γ := by
        have : 0 ≤ (((m0 + 1 : ℕ) : ℝ) - 1) / (1 - μ) := by
          refine div_nonneg ?_ (sub_nonneg.mpr (le_of_lt hμ1))
          push_cast; linarith
        linarith
      have hgap : 0 ≤ β * (γ * (1 + μ) - (((m0 + 1 : ℕ) : ℝ) - 1)) := by
        have h1 : ((m0 + 1 : ℕ) : ℝ) - 1 < γ * (1 - μ) := (div_lt_iff₀ (sub_pos.mpr hμ1)).mp hγ
        exact mul_nonneg (le_of_lt hβ) (by nlinarith)
      let u : Fin (m0 + 1) → EuclideanSpace ℝ (Fin n) :=
        fun i ↦ Matrix.toEuclideanLin (A i) (d0.1 i)
      have hcross :
          (∑ i : Fin (m0 + 1), ∑ j : Fin (m0 + 1), if j = i then 0 else inner ℝ (u i) (u j)) =
          ‖∑ i : Fin (m0 + 1), u i‖ ^ 2 - ∑ i : Fin (m0 + 1), ‖u i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have hsplit_i : ∀ i : Fin (m0 + 1),
            inner ℝ (u i) (∑ j : Fin (m0 + 1), u j) =
              ‖u i‖ ^ 2 + ∑ j : Fin (m0 + 1), if j = i then 0 else inner ℝ (u i) (u j) := by
          intro i
          rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            real_inner_self_eq_norm_sq]
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
            have hji : j = i := by
              by_contra hne
              exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            simp [hji])]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
        simp_rw [hsplit_i, Finset.sum_add_distrib]
        ring
      have hr_gram : ∀ i : Fin (m0 + 1), γ * β * ‖u i‖ ^ 2 ≤ r i * ‖d0.1 i‖ ^ 2 := by
        intro i
        have hgram : ‖u i‖ ^ 2 =
            inner ℝ (d0.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (d0.1 i)) := by
          dsimp [u]
          rw [toEuclideanLin_mul_apply_local,
            inner_toEuclideanLin_transpose_local, real_inner_self_eq_norm_sq]
        have hop : inner ℝ (d0.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (d0.1 i)) ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ * ‖d0.1 i‖ ^ 2 := by
          have hcs := real_inner_le_norm (d0.1 i)
            (Matrix.toEuclideanLin ((A i)ᵀ * A i) (d0.1 i))
          have hclm : ‖Matrix.toEuclideanLin ((A i)ᵀ * A i) (d0.1 i)‖ ≤
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ * ‖d0.1 i‖ := by
            rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
            exact (Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)).le_opNorm (d0.1 i)
          nlinarith [norm_nonneg (d0.1 i)]
        have hgb : 0 < γ * β := mul_pos hγ_pos hβ
        have h1 := mul_le_mul_of_nonneg_left (hgram.le.trans hop) (le_of_lt hgb)
        rw [← mul_assoc (γ * β)] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (hr_bound i) (sq_nonneg _))
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiag_le : β * (γ * (1 + μ)) * (∑ i : Fin (m0 + 1), ‖u i‖ ^ 2) ≤
          ∑ i : Fin (m0 + 1), (1 + μ) * r i * ‖d0.1 i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          β * (γ * (1 + μ)) * ‖u i‖ ^ 2 = (1 + μ) * (γ * β * ‖u i‖ ^ 2) := by ring
          _ ≤ (1 + μ) * (r i * ‖d0.1 i‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hr_gram i) (le_of_lt h1mu_pos)
          _ = (1 + μ) * r i * ‖d0.1 i‖ ^ 2 := by ring
      have hoff_eq :
          (∑ i : Fin (m0 + 1), inner ℝ (d0.1 i)
            (∑ j : Fin (m0 + 1), if j = i then 0 else
              Matrix.toEuclideanLin ((A i)ᵀ * A j) (d0.1 j))) =
          ∑ i : Fin (m0 + 1), ∑ j : Fin (m0 + 1),
            if j = i then 0 else inner ℝ (u i) (u j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · simp
        · dsimp [u]
          rw [toEuclideanLin_mul_apply_local, inner_toEuclideanLin_transpose_local]
      rw [hoff_eq, hcross]
      have hcs_b : β * ‖∑ i : Fin (m0 + 1), u i‖ ^ 2 ≤
          β * (((m0 + 1 : ℕ) : ℝ) * ∑ i : Fin (m0 + 1), ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_finset_sum_sq_le u) (le_of_lt hβ)
      have hgap_u : 0 ≤
          (β * (γ * (1 + μ) - (((m0 + 1 : ℕ) : ℝ) - 1))) * ∑ i : Fin (m0 + 1), ‖u i‖ ^ 2 :=
        mul_nonneg hgap (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hid_u :
          (β * (γ * (1 + μ) - (((m0 + 1 : ℕ) : ℝ) - 1))) * (∑ i : Fin (m0 + 1), ‖u i‖ ^ 2) =
          β * (γ * (1 + μ)) * (∑ i : Fin (m0 + 1), ‖u i‖ ^ 2) +
            β * (∑ i : Fin (m0 + 1), ‖u i‖ ^ 2) -
            β * (((m0 + 1 : ℕ) : ℝ) * ∑ i : Fin (m0 + 1), ‖u i‖ ^ 2) := by ring
      linarith [hdiag_le, hcs_b, hgap_u, hid_u]
  have hq2 : 0 ≤ inner ℝ d0.2.1
        (((1 - α * τ / (α + τ)) * β) • Matrix.toEuclideanLin (Bᵀ * B) d0.2.1 -
        (α / (α + τ)) • Matrix.toEuclideanLin Bᵀ d0.2.2) +
      inner ℝ d0.2.2 (-(α / (α + τ)) • Matrix.toEuclideanLin B d0.2.1 +
        (1 / ((α + τ) * β)) • d0.2.2) := by
    let u2 := Matrix.toEuclideanLin B d0.2.1
    let v2 := d0.2.2
    have hBB : inner ℝ d0.2.1 (Matrix.toEuclideanLin (Bᵀ * B) d0.2.1) = ‖u2‖ ^ 2 := by
      dsimp [u2]
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local, real_inner_self_eq_norm_sq]
    have hB1 : inner ℝ d0.2.1 (Matrix.toEuclideanLin Bᵀ d0.2.2) = inner ℝ u2 v2 := by
      dsimp [u2, v2]
      rw [inner_toEuclideanLin_transpose_local]
    have hB2 : inner ℝ d0.2.2 (Matrix.toEuclideanLin B d0.2.1) = inner ℝ u2 v2 :=
      real_inner_comm _ _
    have hdiff_sq : ‖v2 - (α * β) • u2‖ ^ 2 =
        ‖v2‖ ^ 2 - 2 * (α * β) * inner ℝ u2 v2 + (α * β) ^ 2 * ‖u2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v2 u2]
      ring
    simp only [inner_sub_right, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [hBB, hB1, hB2]
    have hat_ne : α + τ ≠ 0 := ne_of_gt hat
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hid :
        ((1 - α * τ / (α + τ)) * β) * ‖u2‖ ^ 2 - (α / (α + τ)) * inner ℝ u2 v2 +
          (-(α / (α + τ)) * inner ℝ u2 v2 + (1 / ((α + τ) * β)) * ‖v2‖ ^ 2) =
        (1 - α) * β * ‖u2‖ ^ 2 + (1 / ((α + τ) * β)) * ‖v2 - (α * β) • u2‖ ^ 2 := by
      rw [hdiff_sq]
      field_simp [hat_ne, hβ_ne]
      ring
    rw [hid]
    have h1a : 0 < 1 - α := sub_pos.mpr hα_lt
    positivity
  linarith

end

end Papers.arxiv_2103_16752

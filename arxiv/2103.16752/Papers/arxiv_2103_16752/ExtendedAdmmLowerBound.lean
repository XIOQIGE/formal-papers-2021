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

public import Papers.arxiv_2103_16752.ExtendedAdmm
import Mathlib.Tactic.Positivity

/-!
# Lower Bound Estimation for `eADMM-LQP` (`arXiv:2103.16752` §4)

Establishes the lower bound on `\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_{G_{\mathrm{ext}}}^2`
(`Lemma 8`, `Theorem 8`) for the linearized proximal extension `eADMM-LQP`.

## Main declarations

- `eadmm_quadFormG_lower_bound_step1`: block decomposition lower bound.
- `eadmm_y_subproblem_cross_bound`: cross-term bound from consecutive linearized `y`-subproblem
  optimality conditions (`Lemma 8`).
- `eadmm_quadFormG_lower_bound`: complete lower bound with positive coefficients
  `\xi_1, \xi_2, \xi_4 > 0` and `\xi_3 \ge 0` (`Theorem 8`).

## Source correspondence

- `main.tex` Section 4 (`\label{Sec4-60}`, `Lemma 8`
  `\label{Sec4-61}`, `Theorem 8` `\label{Theor8}`, lines 1264–1399).

## Formalization notes

- Lemma 8 and Theorem 8 hold for `k \ge 1` (rather than
  `k = 0`) because Lemma 8 invokes the optimality condition of the `y`-subproblem at iteration
  `k - 1` and the dual update `\lambda^k = \lambda^{k-1/2} - \tau\beta\mathbf{E}^k`.
- In Theorem 8 (`\label{Theor8}`, `main.tex` lines 1354–1356 and 1384–1396), the residual term
  `R_{xy} = (2/(1+\alpha))\|\mathbf{E}_y^{k+1}\|_{D-L_g I}^2`
  `- ((1-\alpha)/(1+\alpha))\|\mathbf{E}_y^k\|_{D+L_g I}^2`
  involves `\mathbf{E}_y^{k+1}` and `\mathbf{E}_y^k` at consecutive steps, yielding a telescoping
  term `\xi_4(\|\mathbf{E}_y^{k+1}\|_{D+L_g I}^2 - \|\mathbf{E}_y^k\|_{D+L_g I}^2)` with
  `\xi_4 = \frac{1-\alpha}{1+\alpha} > 0` rather than `R_{xy} \ge 0` pointwise.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

lemma inner_toEuclideanLin_transpose_extc {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma toEuclideanLin_mul_apply_extc {n k d : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

lemma inner_symm_matrix_comm_extc {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (Matrix.toEuclideanLin D v) = inner ℝ v (Matrix.toEuclideanLin D u) := by
  conv_lhs => rw [← hD.eq]
  rw [inner_toEuclideanLin_transpose_extc, real_inner_comm]

lemma inner_sqMat_le_opNorm_sq_extc {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (Matrix.toEuclideanLin M u) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖u‖ ^ 2 := by
  have hcs := real_inner_le_norm u (Matrix.toEuclideanLin M u)
  have hclm : ‖Matrix.toEuclideanLin M u‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖u‖ := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm u
  nlinarith [norm_nonneg u]

lemma sigma_base_of_sigma_extc {n d : ℕ} {B : Matrix (Fin n) (Fin d) ℝ}
    {β α τ Lg σ : ℝ} (hLg : 0 ≤ Lg) (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ ≤ σ := by
  obtain ⟨hα_gt, hα_lt, _, _⟩ := mem_stepsizeRegionK_iff.mp hK
  have h1a_pos : 0 < 1 + α := by linarith
  have hnn : 0 ≤ ((3 - α) / (1 + α)) * Lg := by
    have : 0 < (3 - α) / (1 + α) := div_pos (by linarith) h1a_pos
    positivity
  linarith

lemma dplus_psd_extc {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ)
    {β σ Lg : ℝ} (hβ : 0 < β) (hLg : 0 ≤ Lg)
    (hσ_base : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ ≤ σ)
    (u : EuclideanSpace ℝ (Fin d)) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
    0 ≤ inner ℝ u (Matrix.toEuclideanLin Dplus u) := by
  intro D Dplus
  have hlin : Matrix.toEuclideanLin Dplus u =
      (σ + Lg) • u - β • Matrix.toEuclideanLin (Bᵀ * B) u := by
    ext j
    change (((σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)) +
      Lg • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u.ofLp) j = _
    simp [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    ring
  rw [hlin, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hop := inner_sqMat_le_opNorm_sq_extc (Bᵀ * B) u
  have hmul1 : β * inner ℝ u (Matrix.toEuclideanLin (Bᵀ * B) u) ≤
      (β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖) * ‖u‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hop (le_of_lt hβ)
    linarith
  have hmul2 : (β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖) * ‖u‖ ^ 2 ≤ (σ + Lg) * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- First-stage lower bound on `\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_{G_{\mathrm{ext}}}^2`
for `eADMM-LQP`. -/
theorem eadmm_quadFormG_lower_bound_step1 {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ}
    {r : Fin p → ℝ} {μ γ β α τ Lg : ℝ}
    (_hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ) :
    ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ k : ℕ,
      ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
        β * (1 - α) * ‖Matrix.toEuclideanLin B (resEySucc iter.w k)‖ ^ 2 +
        β * (2 - α - τ) * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
        (inner ℝ (resEySucc iter.w k) (Matrix.toEuclideanLin D (resEySucc iter.w k)) -
          Lg * ‖resEySucc iter.w k‖ ^ 2) +
        2 * β * (1 - α) *
          inner ℝ (resE A B b iter.w (k + 1)) (-Matrix.toEuclideanLin B (resEySucc iter.w k)) ≤
      innerW (iter.w k - wTilde A B b β iter.w k)
        (extOpG A B D r μ β α τ Lg (iter.w k - wTilde A B b β iter.w k)) := by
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
        rw [toEuclideanLin_mul_apply_extc, inner_toEuclideanLin_transpose_extc,
          real_inner_self_eq_norm_sq]
      have hop := inner_sqMat_le_opNorm_sq_extc ((A i)ᵀ * A i) (diff.1 i)
      have hgb : 0 < γ * β := mul_pos hγ_pos hβ
      have h1 := mul_le_mul_of_nonneg_left (hgram.le.trans hop) (le_of_lt hgb)
      rw [← mul_assoc (γ * β)] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))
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
      dsimp only [u]
      rw [hdiff_i, map_neg, norm_neg]
    simp only [opG_apply_fst, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiag_le : β * (γ * (1 - μ)) * (∑ i : Fin p, ‖u i‖ ^ 2) ≤
        ∑ i : Fin p, (1 - μ) * r i * ‖diff.1 i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        β * (γ * (1 - μ)) * ‖u i‖ ^ 2 = (1 - μ) * (γ * β * ‖u i‖ ^ 2) := by ring
        _ ≤ (1 - μ) * (r i * ‖diff.1 i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hr_gram i) (le_of_lt h1mu_pos)
        _ = (1 - μ) * r i * ‖diff.1 i‖ ^ 2 := by ring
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
        rw [toEuclideanLin_mul_apply_extc, inner_toEuclideanLin_transpose_extc]
    have hcs_b : β * ‖∑ i : Fin p, u i‖ ^ 2 ≤ β * ((p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_finset_sum_sq_le u) (le_of_lt hβ)
    simp_rw [← hu_norm_eq]
    rw [hoff_eq, hcross]
    have hid_u : ξ₁ * (∑ i : Fin p, ‖u i‖ ^ 2) =
        β * (γ * (1 - μ)) * (∑ i : Fin p, ‖u i‖ ^ 2) + β * (∑ i : Fin p, ‖u i‖ ^ 2) -
          β * ((p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2) := by
      dsimp [ξ₁]; ring
    linarith [hdiag_le, hcs_b, hid_u]
  have hG2_part :
      β * (1 - α) * ‖Matrix.toEuclideanLin B (resEySucc iter.w k)‖ ^ 2 +
        β * (2 - α - τ) * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
        (inner ℝ (resEySucc iter.w k) (Matrix.toEuclideanLin D (resEySucc iter.w k)) -
          Lg * ‖resEySucc iter.w k‖ ^ 2) +
        2 * β * (1 - α) *
          inner ℝ (resE A B b iter.w (k + 1)) (-Matrix.toEuclideanLin B (resEySucc iter.w k)) =
      inner ℝ diff.2.1 (extOpG A B D r μ β α τ Lg diff).2.1 +
        inner ℝ diff.2.2 (extOpG A B D r μ β α τ Lg diff).2.2 := by
    let ey := resEySucc iter.w k
    let E1 := resE A B b iter.w (k + 1)
    have hdiff_y : diff.2.1 = -ey := by
      simp only [diff, wk, wt, ey, Prod.snd_sub, Prod.fst_sub, wTilde_snd_fst, resEySucc_def]
      abel
    have hdiff_lam : diff.2.2 = β • (E1 - Matrix.toEuclideanLin B ey) := by
      simp only [diff, wk, wt, E1, ey, Prod.snd_sub, wTilde_snd_snd, resE_def,
        resEySucc_def, map_sub]
      module
    rw [extOpG_apply_snd_fst, extOpG_apply_snd_snd, opG_apply_snd_fst, opG_apply_snd_snd,
      hdiff_y, hdiff_lam]
    simp only [inner_add_right, inner_sub_right, inner_sub_left, inner_smul_right,
      inner_smul_left, inner_neg_right, inner_neg_left, map_neg, map_smul, map_sub, conj_trivial]
    have hBB_norm : inner ℝ ey (Matrix.toEuclideanLin (Bᵀ * B) ey) =
        ‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
      rw [toEuclideanLin_mul_apply_extc, inner_toEuclideanLin_transpose_extc,
        real_inner_self_eq_norm_sq]
    have hB_adj1 : inner ℝ ey (Matrix.toEuclideanLin Bᵀ E1) =
        inner ℝ E1 (Matrix.toEuclideanLin B ey) := by
      rw [inner_toEuclideanLin_transpose_extc, real_inner_comm]
    have hB_adj2 : inner ℝ ey (Matrix.toEuclideanLin Bᵀ (Matrix.toEuclideanLin B ey)) =
        ‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
      rw [inner_toEuclideanLin_transpose_extc, real_inner_self_eq_norm_sq]
    have hE1_norm : inner ℝ E1 E1 = ‖E1‖ ^ 2 := real_inner_self_eq_norm_sq E1
    have hBey_norm : inner ℝ (Matrix.toEuclideanLin B ey) (Matrix.toEuclideanLin B ey) =
        ‖Matrix.toEuclideanLin B ey‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hsym_E : inner ℝ (Matrix.toEuclideanLin B ey) E1 =
        inner ℝ E1 (Matrix.toEuclideanLin B ey) := real_inner_comm _ _
    have hey_norm : inner ℝ ey ey = ‖ey‖ ^ 2 := real_inner_self_eq_norm_sq ey
    rw [hBB_norm, hB_adj1, hB_adj2, hE1_norm, hBey_norm, hsym_E, hey_norm]
    dsimp only [E1, ey]
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hβ_ne]
    ring
  simp only [innerW_def, extOpG_apply_fst]
  dsimp only [diff, wk, wt] at hG1_part hG2_part
  linarith

/-- Cross-term lower bound from consecutive linearized `y`-subproblem optimality conditions
(`Lemma 8`). Holds for `k \ge 1`. -/
theorem eadmm_y_subproblem_cross_bound {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Matrix (Fin d) (Fin d) ℝ}
    {Lg : ℝ}
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} {μ β α τ : ℝ}
    (hβ : 0 < β) (hα : -1 < α)
    (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ)
    {k : ℕ} (hk : 1 ≤ k) :
    ((τ - 1) / (1 + α)) *
        inner ℝ (resE A B b iter.w k) (Matrix.toEuclideanLin B (resEySucc iter.w k)) -
      (1 / (β * (1 + α))) *
        inner ℝ (resEySucc iter.w k) (Matrix.toEuclideanLin D (resEySucc iter.w (k - 1))) +
      (1 / (β * (1 + α))) *
        inner ℝ (resEySucc iter.w k) (Matrix.toEuclideanLin D (resEySucc iter.w k)) -
      (α / (1 + α)) * ‖Matrix.toEuclideanLin B (resEySucc iter.w k)‖ ^ 2 -
      (Lg / (2 * β * (1 + α))) *
        (‖resEySucc iter.w (k - 1)‖ ^ 2 + ‖resEySucc iter.w k‖ ^ 2) ≤
    inner ℝ (resE A B b iter.w (k + 1)) (-Matrix.toEuclideanLin B (resEySucc iter.w k)) := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h1a_pos : 0 < 1 + α := by linarith
  have hvi_curr := iter.y_succ_vi (k₀ + 1) (iter.w (k₀ + 1)).2.1
  have hvi_prev := iter.y_succ_vi k₀ (iter.w (k₀ + 2)).2.1
  let ey := resEySucc iter.w (k₀ + 1)
  let ey0 := resEySucc iter.w k₀
  let E_curr := resE A B b iter.w (k₀ + 2)
  let E_prev := resE A B b iter.w (k₀ + 1)
  have hdiff_prev : (iter.w (k₀ + 1)).2.1 - (iter.w (k₀ + 2)).2.1 = -ey := by
    simp only [ey, resEySucc_def]
    abel
  have hdiff_curr : (iter.w (k₀ + 2)).2.1 - (iter.w (k₀ + 1)).2.1 = ey := rfl
  have hadd_vi :
      0 ≤ inner ℝ ey (gradG (iter.w k₀).2.1 - gradG (iter.w (k₀ + 1)).2.1) +
        inner ℝ (-Matrix.toEuclideanLin B ey)
          (iter.lamHalf k₀ - iter.lamHalf (k₀ + 1) + β • (E_curr - E_prev)) +
        inner ℝ ey (Matrix.toEuclideanLin D (ey0 - ey)) := by
    have h1 :
        inner ℝ ((iter.w (k₀ + 1)).2.1 - (iter.w (k₀ + 2)).2.1)
          (gradG (iter.w (k₀ + 1)).2.1 - Matrix.toEuclideanLin Bᵀ (iter.lamHalf (k₀ + 1)) +
            β • Matrix.toEuclideanLin Bᵀ
              (blockMul A (iter.w (k₀ + 2)).1 + Matrix.toEuclideanLin B (iter.w (k₀ + 2)).2.1 - b) +
            Matrix.toEuclideanLin D ((iter.w (k₀ + 2)).2.1 - (iter.w (k₀ + 1)).2.1)) =
        inner ℝ ey (-gradG (iter.w (k₀ + 1)).2.1) +
          inner ℝ (-Matrix.toEuclideanLin B ey) (-(iter.lamHalf (k₀ + 1)) + β • E_curr) +
          inner ℝ ey (-Matrix.toEuclideanLin D ey) := by
      have hE : blockMul A (iter.w (k₀ + 2)).1 +
          Matrix.toEuclideanLin B (iter.w (k₀ + 2)).2.1 - b = E_curr := by
        simp [E_curr, resE_def]
      rw [hE]
      simp only [hdiff_prev, hdiff_curr, inner_add_right, inner_sub_right, inner_neg_left,
        inner_neg_right, inner_smul_right, inner_toEuclideanLin_transpose_extc]
      ring
    have h2 :
        inner ℝ ((iter.w (k₀ + 2)).2.1 - (iter.w (k₀ + 1)).2.1)
          (gradG (iter.w k₀).2.1 - Matrix.toEuclideanLin Bᵀ (iter.lamHalf k₀) +
            β • Matrix.toEuclideanLin Bᵀ
              (blockMul A (iter.w (k₀ + 1)).1 + Matrix.toEuclideanLin B (iter.w (k₀ + 1)).2.1 - b) +
            Matrix.toEuclideanLin D ((iter.w (k₀ + 1)).2.1 - (iter.w k₀).2.1)) =
        inner ℝ ey (gradG (iter.w k₀).2.1) +
          inner ℝ (-Matrix.toEuclideanLin B ey) (iter.lamHalf k₀ - β • E_prev) +
          inner ℝ ey (Matrix.toEuclideanLin D ey0) := by
      have hE : blockMul A (iter.w (k₀ + 1)).1 +
          Matrix.toEuclideanLin B (iter.w (k₀ + 1)).2.1 - b = E_prev := by
        simp [E_prev, resE_def]
      have hey0_eq : (iter.w (k₀ + 1)).2.1 - (iter.w k₀).2.1 = ey0 := by
        simp [ey0, resEySucc_def]
      rw [hE, hey0_eq]
      simp only [hdiff_curr, inner_add_right, inner_sub_right, inner_neg_left,
        inner_smul_right, inner_toEuclideanLin_transpose_extc]
      ring
    rw [h1] at hvi_curr
    rw [h2] at hvi_prev
    have hgrad_sum :
        inner ℝ ey (-gradG (iter.w (k₀ + 1)).2.1) + inner ℝ ey (gradG (iter.w k₀).2.1) =
        inner ℝ ey (gradG (iter.w k₀).2.1 - gradG (iter.w (k₀ + 1)).2.1) := by
      rw [inner_sub_right, inner_neg_right]
      ring
    have hlam_sum :
        inner ℝ (-Matrix.toEuclideanLin B ey) (-(iter.lamHalf (k₀ + 1)) + β • E_curr) +
          inner ℝ (-Matrix.toEuclideanLin B ey) (iter.lamHalf k₀ - β • E_prev) =
        inner ℝ (-Matrix.toEuclideanLin B ey)
          (iter.lamHalf k₀ - iter.lamHalf (k₀ + 1) + β • (E_curr - E_prev)) := by
      rw [← inner_add_right, smul_sub]
      congr 1
      abel
    have hD_sum :
        inner ℝ ey (-Matrix.toEuclideanLin D ey) + inner ℝ ey (Matrix.toEuclideanLin D ey0) =
        inner ℝ ey (Matrix.toEuclideanLin D (ey0 - ey)) := by
      rw [map_sub, inner_sub_right, inner_neg_right]
      ring
    linarith
  have hgrad_bound :
      inner ℝ ey (gradG (iter.w k₀).2.1 - gradG (iter.w (k₀ + 1)).2.1) ≤
      (Lg / 2) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2) := by
    by_cases hd0 : d = 0
    · subst hd0
      have hey_z : ey = 0 := Subsingleton.elim _ _
      have hey0_z : ey0 = 0 := Subsingleton.elim _ _
      simp [hey_z, hey0_z]
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)
      have hLg_nn : 0 ≤ Lg := by
        let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (Classical.arbitrary _) 1
        have he := hlip e 0
        have he_norm : ‖e - 0‖ = 1 := by simp [e]
        rw [he_norm, mul_one] at he
        exact le_trans (norm_nonneg _) he
      have hcs := real_inner_le_norm ey (gradG (iter.w k₀).2.1 - gradG (iter.w (k₀ + 1)).2.1)
      have hlip0 := hlip (iter.w k₀).2.1 (iter.w (k₀ + 1)).2.1
      have hnorm0 : ‖(iter.w k₀).2.1 - (iter.w (k₀ + 1)).2.1‖ = ‖ey0‖ := by
        simp only [ey0, resEySucc_def]
        rw [← norm_neg, neg_sub]
      rw [hnorm0] at hlip0
      have hmul : ‖ey‖ * ‖gradG (iter.w k₀).2.1 - gradG (iter.w (k₀ + 1)).2.1‖ ≤
          ‖ey‖ * (Lg * ‖ey0‖) :=
        mul_le_mul_of_nonneg_left hlip0 (norm_nonneg ey)
      have hlg_sq : 0 ≤ (Lg / 2) * (‖ey‖ - ‖ey0‖) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hid_lg : (Lg / 2) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2) - ‖ey‖ * (Lg * ‖ey0‖) =
          (Lg / 2) * (‖ey‖ - ‖ey0‖) ^ 2 := by ring
      linarith [hcs, hmul, hlg_sq, hid_lg]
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
  have hcomb_vec :
      (τ * β) • E_prev + (α * β) • E_curr - (α * β) • Matrix.toEuclideanLin B ey +
        β • (E_curr - E_prev) =
      ((1 + α) * β) • E_curr + ((τ - 1) * β) • E_prev - (α * β) • Matrix.toEuclideanLin B ey := by
    module
  have hmid_eq :
      inner ℝ (-Matrix.toEuclideanLin B ey)
        (iter.lamHalf k₀ - iter.lamHalf (k₀ + 1) + β • (E_curr - E_prev)) =
      ((1 + α) * β) * inner ℝ (-Matrix.toEuclideanLin B ey) E_curr -
        ((τ - 1) * β) * inner ℝ E_prev (Matrix.toEuclideanLin B ey) +
        (α * β) * ‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
    rw [hlam_diff, hcomb_vec, inner_sub_right, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_right]
    have ht2 : inner ℝ (-Matrix.toEuclideanLin B ey) E_prev =
        -inner ℝ E_prev (Matrix.toEuclideanLin B ey) := by
      rw [inner_neg_left, real_inner_comm]
    have ht3 : inner ℝ (-Matrix.toEuclideanLin B ey) (Matrix.toEuclideanLin B ey) =
        -‖Matrix.toEuclideanLin B ey‖ ^ 2 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq]
    rw [ht2, ht3]
    ring
  have hD_sub :
      inner ℝ ey (Matrix.toEuclideanLin D (ey0 - ey)) =
      inner ℝ ey (Matrix.toEuclideanLin D ey0) - inner ℝ ey (Matrix.toEuclideanLin D ey) := by
    rw [map_sub, inner_sub_right]
  rw [hmid_eq, hD_sub] at hadd_vi
  have hscale_pos : 0 < (1 + α) * β := mul_pos h1a_pos hβ
  have hnum_nn : 0 ≤
      (Lg / 2) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2) +
        (((1 + α) * β) * inner ℝ (-Matrix.toEuclideanLin B ey) E_curr -
          ((τ - 1) * β) * inner ℝ E_prev (Matrix.toEuclideanLin B ey) +
          (α * β) * ‖Matrix.toEuclideanLin B ey‖ ^ 2) +
        (inner ℝ ey (Matrix.toEuclideanLin D ey0) - inner ℝ ey (Matrix.toEuclideanLin D ey)) := by
    linarith [hadd_vi, hgrad_bound]
  have hdiv := div_nonneg hnum_nn (le_of_lt hscale_pos)
  have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have halg :
      ((Lg / 2) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2) +
        (((1 + α) * β) * inner ℝ (-Matrix.toEuclideanLin B ey) E_curr -
          ((τ - 1) * β) * inner ℝ E_prev (Matrix.toEuclideanLin B ey) +
          (α * β) * ‖Matrix.toEuclideanLin B ey‖ ^ 2) +
        (inner ℝ ey (Matrix.toEuclideanLin D ey0) - inner ℝ ey (Matrix.toEuclideanLin D ey))) /
      ((1 + α) * β) =
      inner ℝ E_curr (-Matrix.toEuclideanLin B ey) -
        (((τ - 1) / (1 + α)) * inner ℝ E_prev (Matrix.toEuclideanLin B ey) -
          (1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey0) +
          (1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey) -
          (α / (1 + α)) * ‖Matrix.toEuclideanLin B ey‖ ^ 2 -
          (Lg / (2 * β * (1 + α))) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2)) := by
    rw [real_inner_comm (-Matrix.toEuclideanLin B ey) E_curr]
    field_simp [h1a_ne, hβ_ne]
    ring
  rw [halg] at hdiv
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_assoc]
  dsimp only [E_curr, E_prev, ey, ey0] at hdiv
  linarith only [hdiv]

/-- Lower bound estimation for `\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_{G_{\mathrm{ext}}}^2`
(`Theorem 8`). Holds for `k \ge 1` with telescoping `y`-step term `\xi_4 > 0`. -/
theorem eadmm_quadFormG_lower_bound {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : Fin p → ℝ} {μ γ β α τ Lg σ : ℝ}
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    (_hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
    ∀ (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ),
    ∃ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧ 0 < ξ₄ ∧ ∀ k : ℕ, 1 ≤ k →
      ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
        ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
        ξ₃ * (‖resE A B b iter.w (k + 1)‖ ^ 2 - ‖resE A B b iter.w k‖ ^ 2) +
        ξ₄ * (inner ℝ (resEySucc iter.w k) (Matrix.toEuclideanLin Dplus (resEySucc iter.w k)) -
          inner ℝ (resEySucc iter.w (k - 1))
            (Matrix.toEuclideanLin Dplus (resEySucc iter.w (k - 1)))) ≤
      innerW (iter.w k - wTilde A B b β iter.w k)
        (extOpG A B D r μ β α τ Lg (iter.w k - wTilde A B b β iter.w k)) := by
  intro D Dplus iter
  obtain ⟨hα_gt, hα_lt, _, hquad_pos⟩ := mem_stepsizeRegionK_iff.mp hK
  have h1a_pos : 0 < 1 + α := by linarith
  have h1sub_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  obtain ⟨ξ₁, hξ₁_pos, hstep1⟩ :=
    eadmm_quadFormG_lower_bound_step1 (Lg := Lg) _hμ0 hμ1 hγ hβ hr iter
  let ξ₂ : ℝ := β * (2 - α - τ - (1 - τ) ^ 2 / (1 + α))
  let ξ₃ : ℝ := β * (1 - τ) ^ 2 / (1 + α)
  let ξ₄ : ℝ := (1 - α) / (1 + α)
  have hξ₂_pos : 0 < ξ₂ := by
    have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
    have hdiv : 0 < 2 - α - τ - (1 - τ) ^ 2 / (1 + α) := by
      rw [sub_div' h1a_ne, div_pos_iff]
      exact Or.inl ⟨by linarith, h1a_pos⟩
    exact mul_pos hβ hdiv
  have hξ₃_nonneg : 0 ≤ ξ₃ := by positivity
  have hξ₄_pos : 0 < ξ₄ := div_pos h1sub_pos h1a_pos
  have hD_symm : D.IsSymm := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, smul_eq_mul, eq_comm]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hD_psd : ∀ u : EuclideanSpace ℝ (Fin d),
      ((3 - α) / (1 + α)) * Lg * ‖u‖ ^ 2 ≤ inner ℝ u (Matrix.toEuclideanLin D u) := by
    intro u
    have hD_apply : Matrix.toEuclideanLin D u =
        σ • u - β • Matrix.toEuclideanLin (Bᵀ * B) u := by
      ext j
      change ((σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)) *ᵥ u.ofLp) j = _
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hD_apply, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hop := inner_sqMat_le_opNorm_sq_extc (Bᵀ * B) u
    have hmul1 : β * inner ℝ u (Matrix.toEuclideanLin (Bᵀ * B) u) ≤
        β * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hop (le_of_lt hβ)
    have hmul2 :
        (β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg) * ‖u‖ ^ 2 ≤
        σ * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
    linarith
  refine ⟨ξ₁, ξ₂, ξ₃, ξ₄, hξ₁_pos, hξ₂_pos, hξ₃_nonneg, hξ₄_pos, fun k hk ↦ ?_⟩
  have h1 := hstep1 k
  have h2 := eadmm_y_subproblem_cross_bound hlip hβ hα_gt iter hk
  let E1 := resE A B b iter.w (k + 1)
  let E0 := resE A B b iter.w k
  let ey := resEySucc iter.w k
  let ey0 := resEySucc iter.w (k - 1)
  let Bey := Matrix.toEuclideanLin B ey
  have hmul_y := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * β * (1 - α))
  have hcs_E :
      -(1 - τ) ^ 2 * ‖E0‖ ^ 2 - (1 - α) ^ 2 * ‖Bey‖ ^ 2 ≤
        2 * (1 - α) * (τ - 1) * inner ℝ E0 Bey := by
    have habs_cs : |2 * (1 - α) * (τ - 1) * inner ℝ E0 Bey| ≤
        2 * (|1 - τ| * ‖E0‖) * (|1 - α| * ‖Bey‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm τ 1]
      have hmul := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm E0 Bey)
        (by positivity : 0 ≤ 2 * |1 - α| * |1 - τ|)
      convert hmul using 1
      ring
    have hamgm : 2 * (|1 - τ| * ‖E0‖) * (|1 - α| * ‖Bey‖) ≤
        (1 - τ) ^ 2 * ‖E0‖ ^ 2 + (1 - α) ^ 2 * ‖Bey‖ ^ 2 := by
      have hsq : 0 ≤ (|1 - τ| * ‖E0‖ - |1 - α| * ‖Bey‖) ^ 2 := sq_nonneg _
      have ha1 : |1 - τ| ^ 2 = (1 - τ) ^ 2 := sq_abs _
      have ha2 : |1 - α| ^ 2 = (1 - α) ^ 2 := sq_abs _
      nlinarith
    linarith [neg_abs_le (2 * (1 - α) * (τ - 1) * inner ℝ E0 Bey)]
  have hcs_D :
      -(inner ℝ ey0 (Matrix.toEuclideanLin D ey0) + inner ℝ ey (Matrix.toEuclideanLin D ey)) ≤
        -2 * inner ℝ ey (Matrix.toEuclideanLin D ey0) := by
    have hnn : 0 ≤ inner ℝ (ey - ey0) (Matrix.toEuclideanLin D (ey - ey0)) := by
      have h0 := hD_psd (ey - ey0)
      have hlv : 0 ≤ Lg * ‖ey - ey0‖ := by
        have hlip_v := hlip (ey - ey0) 0
        rw [sub_zero] at hlip_v
        exact le_trans (norm_nonneg _) hlip_v
      have hsq : 0 ≤ Lg * ‖ey - ey0‖ ^ 2 := by
        have := mul_nonneg hlv (norm_nonneg (ey - ey0))
        linarith [show (Lg * ‖ey - ey0‖) * ‖ey - ey0‖ = Lg * ‖ey - ey0‖ ^ 2 by ring]
      have hc_nn : 0 ≤ (3 - α) / (1 + α) := div_nonneg (by linarith) (le_of_lt h1a_pos)
      have hnonneg : 0 ≤ ((3 - α) / (1 + α)) * Lg * ‖ey - ey0‖ ^ 2 := by
        have := mul_nonneg hc_nn hsq
        linarith [show ((3 - α) / (1 + α)) * (Lg * ‖ey - ey0‖ ^ 2) =
          ((3 - α) / (1 + α)) * Lg * ‖ey - ey0‖ ^ 2 by ring]
      linarith
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_symm_matrix_comm_extc hD_symm ey0 ey] at hnn
    dsimp only [ey, ey0] at hnn ⊢
    linarith only [hnn]
  have hRxy :
      ξ₄ * (inner ℝ ey (Matrix.toEuclideanLin Dplus ey) -
        inner ℝ ey0 (Matrix.toEuclideanLin Dplus ey0)) ≤
      (2 / (1 + α)) * (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2) -
        ((1 - α) / (1 + α)) * (inner ℝ ey0 (Matrix.toEuclideanLin D ey0) + Lg * ‖ey0‖ ^ 2) := by
    have hDplus_apply : ∀ u : EuclideanSpace ℝ (Fin d),
        inner ℝ u (Matrix.toEuclideanLin Dplus u) =
        inner ℝ u (Matrix.toEuclideanLin D u) + Lg * ‖u‖ ^ 2 := by
      intro u
      have hlin : Matrix.toEuclideanLin Dplus u =
          Matrix.toEuclideanLin D u + Lg • u := by
        ext j
        change ((D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ u.ofLp) j = _
        simp [Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hlin, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hDplus_apply ey, hDplus_apply ey0]
    have hD_ey := hD_psd ey
    have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
    have hdiff_bound :
        (1 - α) * (inner ℝ ey (Matrix.toEuclideanLin D ey) + Lg * ‖ey‖ ^ 2) ≤
        2 * (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2) := by
      have h1 : ((3 - α) * Lg) * ‖ey‖ ^ 2 ≤ (1 + α) * inner ℝ ey (Matrix.toEuclideanLin D ey) := by
        have hmul := mul_le_mul_of_nonneg_left hD_ey (le_of_lt h1a_pos)
        have heq : (1 + α) * (((3 - α) / (1 + α)) * Lg * ‖ey‖ ^ 2) =
            ((3 - α) * Lg) * ‖ey‖ ^ 2 := by
          field_simp [h1a_ne]
        linarith
      have hid_d :
          2 * (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2) -
            (1 - α) * (inner ℝ ey (Matrix.toEuclideanLin D ey) + Lg * ‖ey‖ ^ 2) =
          (1 + α) * inner ℝ ey (Matrix.toEuclideanLin D ey) - ((3 - α) * Lg) * ‖ey‖ ^ 2 := by ring
      linarith [h1, hid_d]
    have hdiv_bound := div_le_div_of_nonneg_right hdiff_bound (le_of_lt h1a_pos)
    dsimp [ξ₄]
    have halg1 :
        ((1 - α) * (inner ℝ ey (Matrix.toEuclideanLin D ey) + Lg * ‖ey‖ ^ 2)) / (1 + α) =
        ((1 - α) / (1 + α)) * (inner ℝ ey (Matrix.toEuclideanLin D ey) + Lg * ‖ey‖ ^ 2) := by
      ring
    have halg2 :
        (2 * (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2)) / (1 + α) =
        (2 / (1 + α)) * (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2) := by
      ring
    linarith [halg1, halg2]
  have h1a_ne : 1 + α ≠ 0 := ne_of_gt h1a_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hid_final :
      ξ₂ * ‖E1‖ ^ 2 + ξ₃ * (‖E1‖ ^ 2 - ‖E0‖ ^ 2) +
        ((2 / (1 + α)) * (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2) -
          ((1 - α) / (1 + α)) * (inner ℝ ey0 (Matrix.toEuclideanLin D ey0) + Lg * ‖ey0‖ ^ 2)) =
      β * (1 - α) * ‖Bey‖ ^ 2 + β * (2 - α - τ) * ‖E1‖ ^ 2 +
        (inner ℝ ey (Matrix.toEuclideanLin D ey) - Lg * ‖ey‖ ^ 2) +
        ((β / (1 + α)) * (-(1 - τ) ^ 2 * ‖E0‖ ^ 2 - (1 - α) ^ 2 * ‖Bey‖ ^ 2) +
          ((1 - α) / (1 + α)) *
            (-(inner ℝ ey0 (Matrix.toEuclideanLin D ey0) +
              inner ℝ ey (Matrix.toEuclideanLin D ey))) +
          (2 * (1 - α) / (1 + α)) * inner ℝ ey (Matrix.toEuclideanLin D ey) -
          2 * β * (1 - α) * (α / (1 + α)) * ‖Bey‖ ^ 2 -
          ((1 - α) * Lg / (1 + α)) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2)) := by
    dsimp [ξ₂, ξ₃]
    field_simp [h1a_ne]
    ring
  have hscaled_E :
      (β / (1 + α)) * (-(1 - τ) ^ 2 * ‖E0‖ ^ 2 - (1 - α) ^ 2 * ‖Bey‖ ^ 2) ≤
        2 * β * (1 - α) * ((τ - 1) / (1 + α)) * inner ℝ E0 Bey := by
    have hmul := mul_le_mul_of_nonneg_left hcs_E (by positivity : 0 ≤ β / (1 + α))
    convert hmul using 1
    ring
  have hscaled_D :
      ((1 - α) / (1 + α)) *
        (-(inner ℝ ey0 (Matrix.toEuclideanLin D ey0) + inner ℝ ey (Matrix.toEuclideanLin D ey))) ≤
      2 * β * (1 - α) * (-(1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey0)) := by
    have hmul := mul_le_mul_of_nonneg_left hcs_D (by positivity : 0 ≤ (1 - α) / (1 + α))
    have heq :
        2 * β * (1 - α) * (-(1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey0)) =
        ((1 - α) / (1 + α)) * (-2 * inner ℝ ey (Matrix.toEuclideanLin D ey0)) := by
      field_simp [h1a_ne, hβ_ne]
    linarith
  have hmul_expand :
      2 * β * (1 - α) *
        (((τ - 1) / (1 + α)) * inner ℝ E0 Bey -
          (1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey0) +
          (1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey) -
          (α / (1 + α)) * ‖Bey‖ ^ 2 -
          (Lg / (2 * β * (1 + α))) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2)) =
      2 * β * (1 - α) * ((τ - 1) / (1 + α)) * inner ℝ E0 Bey +
        2 * β * (1 - α) * (-(1 / (β * (1 + α))) * inner ℝ ey (Matrix.toEuclideanLin D ey0)) +
        (2 * (1 - α) / (1 + α)) * inner ℝ ey (Matrix.toEuclideanLin D ey) -
        2 * β * (1 - α) * (α / (1 + α)) * ‖Bey‖ ^ 2 -
        ((1 - α) * Lg / (1 + α)) * (‖ey0‖ ^ 2 + ‖ey‖ ^ 2) := by
    field_simp [h1a_ne, hβ_ne]
    ring
  dsimp only [E1, E0, ey, ey0, Bey] at h1 hmul_y hRxy hid_final hscaled_E hscaled_D hmul_expand
  linarith only [h1, hmul_y, hmul_expand, hscaled_E, hscaled_D, hid_final, hRxy]

end

end Papers.arxiv_2103_16752

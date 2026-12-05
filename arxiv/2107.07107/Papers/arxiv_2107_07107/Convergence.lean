/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07107.KLExponent
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.LinearRate

/-!
# Linear Convergence of PAMe and Criticality of Limit Points

This module establishes Theorem 2 (`thm:liner-conv`) of `arXiv:2107.07107`:

1. **Weak fixed-point inclusion (`SolvesWeakFptIncl`)**: the generalized equation
   `(eq:weak-fpt-incl)` `0 ∈ -X * sgn(P_* + Xᵀ Q / α_*) + N_{St(d, K)}(Q)`.
2. **Global R-linear convergence (`pame_linear_convergence`, `pame_linear_convergence_of_lt_min`)**:
   combining Proposition 6 (`lem:algo`), Theorem 1 (`thm:KL-L1-PCA`),
   `hasTwoSidedLojasiewiczAt_pamePotential`, Lemma 2 (`lem:rela-H-Psi`), and
   `Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_twoSided_kl`,
   the PAMe iterates `(P^k, Q^k)` converge R-linearly to a limiting critical point `(P_*, Q_*)` of
   `l1PcaBlockObj X`.
3. **Limit-point criticality and converse (`critical_solvesWeakFptIncl`)**: when `α_k = α_*` for all
   `k`, `Q_*` solves `SolvesWeakFptIncl X P_* α_* Q_*`; under the step-size threshold
   `(eq:alpha-range)`, `Q_*` is a critical point `IsCriticalL1PCA X Q_*` of `l1PcaObj X`.
   Conversely, every critical point `Q_bar` satisfying `0 ∈ -X P_* + N_{St(d, K)}(Q_bar)` and
   `P_* ∈ sgn(Xᵀ Q_bar)` solves `SolvesWeakFptIncl X P_* α_* Q_bar`.
4. **Domain non-vacuity (`pame_linear_convergence_witness`)**: concrete `2 × 2` (`K = 1`) PAMe
   trajectory with `X ≠ 0`, nontrivial updates on both blocks (`P 0 ≠ P_*`, `Q 0 ≠ Q_*`), and
   `IsCriticalL1PCA X Q_*`.

All theorems are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter Set

namespace Papers.arxiv_2107_07107

/-! ### 1. Private Norm, Convergence, and Topology Helpers -/

section MatrixPiHelpers

open scoped Topology

private lemma tendsto_matrix_pi_of_bound {m r : Type*}
    {A : ℕ → Matrix m r ℝ} {A_star : Matrix m r ℝ} {d : ℕ → ℝ}
    (hd_le : ∀ k i j, |A k i j - A_star i j| ≤ d k)
    (hd_lim : Tendsto d atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 A_star) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa [Real.norm_eq_abs] using hd_le k i j) hd_lim

end MatrixPiHelpers

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section Helpers

private lemma mem_signMatrixSet_of_isPAMeSeq_conv {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) :
    ∀ k : ℕ, P k ∈ signMatrixSet (Fin n) (Fin K)
  | 0 => hseq.1
  | k + 1 => sgnMatrix_subset_signMatrixSet _ (hseq.2.2 k).2.2.2.2.1

private lemma mem_stiefelMatrixSet_of_isPAMeSeq_conv {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    (hseq : IsPAMeSeq X α β γ P Q) :
    ∀ k : ℕ, Q k ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  | 0 => hseq.2.1
  | k + 1 => by
      rcases (hseq.2.2 k).2.2.2.2.2 with ⟨U, V, _, hU, _, hVVt, _, _, hQeq⟩
      rw [hQeq, Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, hVVt]

private lemma dist_fst_le_withLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x y : WithLp 2 (E₁ × E₂)) :
    dist x.fst y.fst ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖x.fst - y.fst‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    change ‖(x - y).fst‖ ^ 2 ≤ ‖x - y‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma dist_snd_le_withLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (x y : WithLp 2 (E₁ × E₂)) :
    dist x.snd y.snd ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖x.snd - y.snd‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    change ‖(x - y).snd‖ ^ 2 ≤ ‖x - y‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma convergesRLinearlyTo_fst_withLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {z : ℕ → WithLp 2 (E₁ × E₂)} {z_star : WithLp 2 (E₁ × E₂)}
    (hz : Optimization.ConvergesRLinearlyTo z z_star) :
    Optimization.ConvergesRLinearlyTo (fun k ↦ (z k).fst) z_star.fst := by
  rw [Optimization.convergesRLinearlyTo_iff] at hz ⊢
  rcases hz with ⟨μ, hμ, C, hC, k₀, hle⟩
  exact ⟨μ, hμ, C, hC, k₀, fun k hk ↦ (dist_fst_le_withLp (z k) z_star).trans (hle k hk)⟩

private lemma convergesRLinearlyTo_snd_withLp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {z : ℕ → WithLp 2 (E₁ × E₂)} {z_star : WithLp 2 (E₁ × E₂)}
    (hz : Optimization.ConvergesRLinearlyTo z z_star) :
    Optimization.ConvergesRLinearlyTo (fun k ↦ (z k).snd) z_star.snd := by
  rw [Optimization.convergesRLinearlyTo_iff] at hz ⊢
  rcases hz with ⟨μ, hμ, C, hC, k₀, hle⟩
  exact ⟨μ, hμ, C, hC, k₀, fun k hk ↦ (dist_snd_le_withLp (z k) z_star).trans (hle k hk)⟩

private lemma tendsto_norm_sub_of_convergesRLinearlyTo {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {x_star : E} (hx : Optimization.ConvergesRLinearlyTo x x_star) :
    Tendsto (fun k ↦ ‖x k - x_star‖) atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.1 hx.tendsto

private lemma tendsto_norm_sub_extrap {d K : ℕ} {γ : ℕ → ℝ}
    (hγ0 : ∀ k, 0 ≤ γ k) (hγ1 : ∀ k, γ k < 1)
    {Q : ℕ → Matrix (Fin d) (Fin K) ℝ} {Q_star : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Tendsto (fun k ↦ ‖Q k - Q_star‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖(Q k + γ k • (Q k - pamePrevQ Q k)) - Q_star‖) atTop (𝓝 0) := by
  have hQp : Tendsto (fun k ↦ ‖pamePrevQ Q k - Q_star‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (by simpa using hQ)
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using (hQ.const_mul 2).add hQp)
  calc ‖(Q k + γ k • (Q k - pamePrevQ Q k)) - Q_star‖
      = ‖(Q k - Q_star) + γ k • (Q k - pamePrevQ Q k)‖ := by congr 1; abel
    _ ≤ ‖Q k - Q_star‖ + ‖γ k • (Q k - pamePrevQ Q k)‖ := norm_add_le _ _
    _ = ‖Q k - Q_star‖ + γ k * ‖Q k - pamePrevQ Q k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hγ0 k)]
    _ ≤ ‖Q k - Q_star‖ + 1 * ‖Q k - pamePrevQ Q k‖ := by
        gcongr
        exact (hγ1 k).le
    _ = ‖Q k - Q_star‖ + ‖(Q k - Q_star) - (pamePrevQ Q k - Q_star)‖ := by
        rw [one_mul]
        congr 2
        abel
    _ ≤ ‖Q k - Q_star‖ + (‖Q k - Q_star‖ + ‖pamePrevQ Q k - Q_star‖) :=
        add_le_add le_rfl (norm_sub_le _ _)
    _ = 2 * ‖Q k - Q_star‖ + ‖pamePrevQ Q k - Q_star‖ := by ring

end Helpers

/-! ### 2. Weak Fixed-Point Inclusion `(eq:weak-fpt-incl)` -/

section WeakFptIncl

/-- Generalized equation `(eq:weak-fpt-incl)`:
$\mathbf{0} \in -\mathbf{X}\,\mathrm{sgn}(\mathbf{P}_* + \mathbf{X}^\top \mathbf{Q} / \alpha_*) +
\mathcal{N}_{\mathrm{St}(d, K)}(\mathbf{Q})$. -/
@[expose] def SolvesWeakFptIncl {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (P_star : Matrix (Fin n) (Fin K) ℝ) (α_star : ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) : Prop :=
  Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
    ∃ S ∈ sgnMatrix (P_star + (1 / α_star) • (Xᵀ * Q)),
      X * S ∈ VariationalAnalysis.innerLimitingNormalCone
        (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q

theorem solvesWeakFptIncl_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (P_star : Matrix (Fin n) (Fin K) ℝ) (α_star : ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    SolvesWeakFptIncl X P_star α_star Q =
      (Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
        ∃ S ∈ sgnMatrix (P_star + (1 / α_star) • (Xᵀ * Q)),
          X * S ∈ VariationalAnalysis.innerLimitingNormalCone
            (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q) := rfl

theorem solvesWeakFptIncl_iff_exists_add_eq_zero {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (P_star : Matrix (Fin n) (Fin K) ℝ) (α_star : ℝ) {Q : Matrix (Fin d) (Fin K) ℝ} :
    SolvesWeakFptIncl X P_star α_star Q ↔
      Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
        ∃ S ∈ sgnMatrix (P_star + (1 / α_star) • (Xᵀ * Q)),
          ∃ N ∈ VariationalAnalysis.innerLimitingNormalCone
            (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q,
            -(X * S) + N = 0 := by
  refine and_congr_right fun _ ↦ exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨X * S, h, by simp⟩
  · rintro ⟨N, hN, heq⟩
    have hNeq : N = X * S := by rw [← sub_zero N, ← heq]; abel
    simpa [hNeq] using hN

/-- Helper bridging the paper's finite minimum notation `(eq:alpha-range)` on nonzero entries to
the universal entrywise bound. -/
theorem forall_ne_zero_lt_abs_of_lt_inf' {n K : ℕ} (A : Matrix (Fin n) (Fin K) ℝ) {α : ℝ}
    (hne : (Finset.univ.filter fun p : Fin n × Fin K ↦ A p.1 p.2 ≠ 0).Nonempty)
    (hα : α < (Finset.univ.filter fun p : Fin n × Fin K ↦ A p.1 p.2 ≠ 0).inf' hne
      fun p ↦ |A p.1 p.2|) :
    ∀ i j, A i j ≠ 0 → α < |A i j| := fun i j hij ↦
  lt_of_lt_of_le hα (Finset.inf'_le (fun p : Fin n × Fin K ↦ |A p.1 p.2|)
    (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩))

end WeakFptIncl

/-! ### 3. Theorem 2 (`thm:liner-conv`): Linear Convergence of PAMe and Criticality -/

section Theorem2

/-- **Theorem 2 (`thm:liner-conv`)**: under bounded step sizes `α_* ≤ α_k ≤ α^*`,
`3 β_* / 2 ≤ β_k ≤ β^*`, and `2 ‖X‖^2 γ_k < α_* β_*` (covering both `α_* β_* < 2 ‖X‖^2` and
`2 ‖X‖^2 ≤ α_* β_*`, including `X = 0`), the PAMe iterates `{(P^k, Q^k)}_{k ≥ 0}` converge
R-linearly to a limiting critical point `(P_*, Q_*)` of `l1PcaBlockObj X`. Moreover, if `α_k = α_*`
for all `k`, then `Q_*` solves `SolvesWeakFptIncl X P_* α_* Q_*`, and if additionally
`α_* < |((Xᵀ * Q_*) i j)|` for all nonzero entries, then `Q_*` is a critical point
`IsCriticalL1PCA X Q_*` of `l1PcaObj X`. -/
theorem pame_linear_convergence {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {α β γ : ℕ → ℝ} {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    {α_star α_up β_star β_up : ℝ}
    (hseq : IsPAMeSeq X α β γ P Q)
    (hα_pos : 0 < α_star) (hα_lo : ∀ k, α_star ≤ α k) (hα_hi : ∀ k, α k ≤ α_up)
    (hβ_pos : 0 < β_star) (hβ_lo : ∀ k, (3 / 2 : ℝ) * β_star ≤ β k) (hβ_hi : ∀ k, β k ≤ β_up)
    (hγ : ∀ k, 2 * Matrix.spectralNorm X ^ 2 * γ k < α_star * β_star) :
    ∃ (P_star : Matrix (Fin n) (Fin K) ℝ) (Q_star : Matrix (Fin d) (Fin K) ℝ),
      0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) (WithLp.toLp 2 (P_star, Q_star)) ∧
      Optimization.ConvergesRLinearlyTo
        (fun k ↦ (WithLp.toLp 2 (P k, Q k) : l1PcaBlockSpace n d K))
        (WithLp.toLp 2 (P_star, Q_star)) ∧
      Optimization.ConvergesRLinearlyTo P P_star ∧
      Optimization.ConvergesRLinearlyTo Q Q_star ∧
      ((∀ k, α k = α_star) → SolvesWeakFptIncl X P_star α_star Q_star) ∧
      ((∀ k, α k = α_star) →
        (∀ i j, (Xᵀ * Q_star) i j ≠ 0 → α_star < |(Xᵀ * Q_star) i j|) →
        IsCriticalL1PCA X Q_star) := by
  have hP_mem := mem_signMatrixSet_of_isPAMeSeq_conv hseq
  have hQ_mem := mem_stiefelMatrixSet_of_isPAMeSeq_conv hseq
  have hbot : ∀ C : pamePotentialSpace n d K, pamePotential X β_star C ≠ ⊥ :=
    pamePotential_ne_bot X β_star
  have hloj : ∀ C : pamePotentialSpace n d K,
      0 ∈ VariationalAnalysis.limitingSubdiff (pamePotential X β_star) C →
      VariationalAnalysis.HasTwoSidedLojasiewiczAt (pamePotential X β_star) C (1 / 2) := by
    intro C hC
    obtain ⟨hCP, hCQ, _, _⟩ := (zero_mem_limitingSubdiff_pamePotential_iff X hβ_pos).1 hC
    exact hasTwoSidedLojasiewiczAt_pamePotential X hβ_pos hCP hCQ
  have hbdd : Bornology.IsBounded (Set.range (pameState P Q)) := pameState_isBounded hseq
  have htop : ∀ k : ℕ, pamePotential X β_star (pameState P Q k) ≠ ⊤ := fun k ↦
    (pamePotential_ne_top_iff X β_star).2 ⟨hP_mem k, hQ_mem k⟩
  have hH1 := pamePotential_sufficient_decrease hseq hα_pos hα_lo hβ_pos hβ_lo hγ
  have hH2 := pamePotential_relative_error hseq hα_hi hβ_pos hβ_lo hβ_hi
  have hH3 : ∀ (C_star : pamePotentialSpace n d K) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (pameState P Q ∘ σ) atTop (𝓝 C_star) →
      pamePotential X β_star C_star ≠ ⊤ ∧
        Tendsto (fun j ↦ (pamePotential X β_star (pameState P Q (σ j))).toReal) atTop
          (𝓝 (pamePotential X β_star C_star).toReal) :=
    fun C_star _ _ hlim ↦ pamePotential_subseq_continuous hseq β_star C_star hlim
  obtain ⟨C_star, _, hC_crit, hC_rlin⟩ :=
    PaperLib.Optimization.tendsto_and_convergesRLinearlyTo_of_proximal_twoSided_kl
      (θ := 1 / 2) ⟨by norm_num, le_rfl⟩ hbot hloj hbdd htop hH1 hH2 hH3
  have hC_snd : C_star.fst.snd = C_star.snd := pamePotential_crit_eq_snd hβ_pos hC_crit
  let Z_star : l1PcaBlockSpace n d K := C_star.fst
  let P_star : Matrix (Fin n) (Fin K) ℝ := Z_star.fst
  let Q_star : Matrix (Fin d) (Fin K) ℝ := Z_star.snd
  have hC_eq : C_star = WithLp.toLp 2 (Z_star, Z_star.snd) := by
    apply (WithLp.equiv 2 (l1PcaBlockSpace n d K × Matrix (Fin d) (Fin K) ℝ)).injective
    change (C_star.fst, C_star.snd) = (Z_star, Z_star.snd)
    exact Prod.ext rfl hC_snd.symm
  have hZ_eq : Z_star = WithLp.toLp 2 (P_star, Q_star) := rfl
  have hZ_crit : 0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) Z_star := by
    rw [← zero_mem_limitingSubdiff_pamePotential_self_iff X β_star Z_star]
    rwa [← hC_eq]
  have hZ_rlin : Optimization.ConvergesRLinearlyTo
      (fun k ↦ (WithLp.toLp 2 (P k, Q k) : l1PcaBlockSpace n d K)) Z_star :=
    convergesRLinearlyTo_fst_withLp hC_rlin
  have hP_rlin : Optimization.ConvergesRLinearlyTo P P_star :=
    convergesRLinearlyTo_fst_withLp hZ_rlin
  have hQ_rlin : Optimization.ConvergesRLinearlyTo Q Q_star :=
    convergesRLinearlyTo_snd_withLp hZ_rlin
  have hcrit_data := (zero_mem_limitingSubdiff_l1PcaBlockObj_iff X).1 hZ_crit
  rcases hcrit_data with ⟨hP_star_mem, hQ_star_mem, hXP_normal⟩
  have hXP_cone : X * P_star ∈ VariationalAnalysis.innerLimitingNormalCone
      (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q_star := by
    rwa [Matrix.innerLimitingNormalCone_stiefelMatrixSet hQ_star_mem]
  have hP_sgn_of_const :
      (∀ k, α k = α_star) → P_star ∈ sgnMatrix (P_star + (1 / α_star) • (Xᵀ * Q_star)) := by
    intro hα_const
    let E : ℕ → Matrix (Fin d) (Fin K) ℝ := fun k ↦ Q k + γ k • (Q k - pamePrevQ Q k)
    have hstep : ∀ k, P (k + 1) ∈ sgnMatrix (P k + (1 / α_star) • (Xᵀ * E k)) := fun k ↦ by
      have hk := (hseq.2.2 k).2.2.2.2.1
      dsimp only [E]
      rwa [← hα_const k]
    have hP_norm := tendsto_norm_sub_of_convergesRLinearlyTo hP_rlin
    have hQ_norm := tendsto_norm_sub_of_convergesRLinearlyTo hQ_rlin
    have hP_pi := tendsto_matrix_pi_of_bound (A := P) (A_star := P_star)
      (fun k i j ↦ by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (P k - P_star) i j)
      hP_norm
    have hE_norm : Tendsto (fun k ↦ ‖E k - Q_star‖) atTop (𝓝 0) :=
      tendsto_norm_sub_extrap (fun k ↦ (hseq.2.2 k).2.2.1) (fun k ↦ (hseq.2.2 k).2.2.2.1) hQ_norm
    have hXE_norm : Tendsto (fun k ↦ ‖Xᵀ * E k - Xᵀ * Q_star‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hE_norm.const_mul (Matrix.spectralNorm X))
      rw [← Matrix.mul_sub]
      simpa [Matrix.spectralNorm_transpose] using
        Matrix.frobenius_norm_mul_le_spectralNorm_mul Xᵀ (E k - Q_star)
    have hXE_pi := tendsto_matrix_pi_of_bound (A := fun k ↦ Xᵀ * E k) (A_star := Xᵀ * Q_star)
      (fun k i j ↦ by
        simpa [Real.norm_eq_abs] using
          Matrix.norm_apply_le_frobenius_norm (Xᵀ * E k - Xᵀ * Q_star) i j)
      hXE_norm
    exact mem_sgnMatrix_of_tendsto hstep hP_pi hXE_pi
  refine ⟨P_star, Q_star, hZ_eq ▸ hZ_crit, hZ_eq ▸ hZ_rlin, hP_rlin, hQ_rlin,
    fun hα_const ↦ ⟨hQ_star_mem, P_star, hP_sgn_of_const hα_const, hXP_cone⟩,
    fun hα_const hrange ↦ ⟨hQ_star_mem, P_star,
      sgnMatrix_add_smul_subset_of_lt hP_star_mem hα_pos hrange (hP_sgn_of_const hα_const),
      hXP_cone⟩⟩

/-- Companion statement of Theorem 2 (`thm:liner-conv`) matching the verbatim formula
`γ_k < min 1 (α_* β_* / (2 ‖X‖^2))` for nonzero data matrices `X ≠ 0`. -/
theorem pame_linear_convergence_of_lt_min {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hX : X ≠ 0) {α β γ : ℕ → ℝ}
    {P : ℕ → Matrix (Fin n) (Fin K) ℝ} {Q : ℕ → Matrix (Fin d) (Fin K) ℝ}
    {α_star α_up β_star β_up : ℝ}
    (hseq : IsPAMeSeq X α β γ P Q)
    (hα_pos : 0 < α_star) (hα_lo : ∀ k, α_star ≤ α k) (hα_hi : ∀ k, α k ≤ α_up)
    (hβ_pos : 0 < β_star) (hβ_lo : ∀ k, (3 / 2 : ℝ) * β_star ≤ β k) (hβ_hi : ∀ k, β k ≤ β_up)
    (hγ : ∀ k, γ k < min 1 (α_star * β_star / (2 * Matrix.spectralNorm X ^ 2))) :
    ∃ (P_star : Matrix (Fin n) (Fin K) ℝ) (Q_star : Matrix (Fin d) (Fin K) ℝ),
      0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) (WithLp.toLp 2 (P_star, Q_star)) ∧
      Optimization.ConvergesRLinearlyTo
        (fun k ↦ (WithLp.toLp 2 (P k, Q k) : l1PcaBlockSpace n d K))
        (WithLp.toLp 2 (P_star, Q_star)) ∧
      Optimization.ConvergesRLinearlyTo P P_star ∧
      Optimization.ConvergesRLinearlyTo Q Q_star ∧
      ((∀ k, α k = α_star) → SolvesWeakFptIncl X P_star α_star Q_star) ∧
      ((∀ k, α k = α_star) →
        (∀ i j, (Xᵀ * Q_star) i j ≠ 0 → α_star < |(Xᵀ * Q_star) i j|) →
        IsCriticalL1PCA X Q_star) := by
  have hspec_pos : 0 < Matrix.spectralNorm X :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg X)
      (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff X).1 hX))
  have hden_pos : 0 < 2 * Matrix.spectralNorm X ^ 2 := by positivity
  have hγ' : ∀ k, 2 * Matrix.spectralNorm X ^ 2 * γ k < α_star * β_star := fun k ↦ by
    have hlt := (hγ k).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hden_pos, mul_comm] at hlt
    exact hlt
  exact pame_linear_convergence hseq hα_pos hα_lo hα_hi hβ_pos hβ_lo hβ_hi hγ'

/-- **Theorem 2, converse part (`thm:liner-conv`)**: any critical point `Q_bar ∈ St(d, K)`
satisfying `0 ∈ -X P_* + N_{St(d, K)}(Q_bar)` and `P_* ∈ sgn(Xᵀ Q_bar)` solves the generalized
equation `(eq:weak-fpt-incl)` for every `α_* > 0`, regardless of `(eq:alpha-range)`. -/
theorem critical_solvesWeakFptIncl {d n K : ℕ} {X : Matrix (Fin d) (Fin n) ℝ}
    {P_star : Matrix (Fin n) (Fin K) ℝ} {Q_bar : Matrix (Fin d) (Fin K) ℝ} {α_star : ℝ}
    (hα : 0 < α_star)
    (hQ_bar : Q_bar ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hP_star : P_star ∈ sgnMatrix (Xᵀ * Q_bar))
    (hnorm : X * P_star ∈
      VariationalAnalysis.innerLimitingNormalCone (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q_bar) :
    IsCriticalL1PCA X Q_bar ∧ SolvesWeakFptIncl X P_star α_star Q_bar :=
  ⟨⟨hQ_bar, P_star, hP_star, hnorm⟩,
    ⟨hQ_bar, P_star, mem_sgnMatrix_add_smul_of_mem_sgnMatrix hP_star hα, hnorm⟩⟩

end Theorem2

/-! ### 4. Non-Vacuity Witness for Theorem 2 -/

section Witness

/-- Concrete `2 × 2` (`K = 1`) PAMe witness with `X ≠ 0` satisfying all hypotheses of
`pame_linear_convergence` and `pame_linear_convergence_of_lt_min` (with constant step sizes
`α_k = α_* = 2`, `β_k = 2`, `β_* = 4 / 3`, `γ_k = 1 / 100`), nontrivial updates on both
blocks (`P 0 ≠ P_*`, `Q 0 ≠ Q_*`), and criticality of `Q_*` via `(eq:alpha-range)`. -/
theorem pame_linear_convergence_witness :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (α β γ : ℕ → ℝ)
      (P : ℕ → Matrix (Fin 2) (Fin 1) ℝ) (Q : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
      (α_star α_up β_star β_up : ℝ)
      (P_star : Matrix (Fin 2) (Fin 1) ℝ) (Q_star : Matrix (Fin 2) (Fin 1) ℝ),
      X ≠ 0 ∧
      IsPAMeSeq X α β γ P Q ∧
      0 < α_star ∧ (∀ k, α_star ≤ α k) ∧ (∀ k, α k ≤ α_up) ∧
      0 < β_star ∧ (∀ k, (3 / 2 : ℝ) * β_star ≤ β k) ∧ (∀ k, β k ≤ β_up) ∧
      (∀ k, γ k < min 1 (α_star * β_star / (2 * Matrix.spectralNorm X ^ 2))) ∧
      0 ∈ VariationalAnalysis.limitingSubdiff (l1PcaBlockObj X) (WithLp.toLp 2 (P_star, Q_star)) ∧
      Optimization.ConvergesRLinearlyTo
        (fun k ↦ (WithLp.toLp 2 (P k, Q k) : l1PcaBlockSpace 2 2 1))
        (WithLp.toLp 2 (P_star, Q_star)) ∧
      SolvesWeakFptIncl X P_star α_star Q_star ∧
      IsCriticalL1PCA X Q_star ∧
      P 0 ≠ P_star ∧ Q 0 ≠ Q_star := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := !![4, 6; 1, -1]
  let α : ℕ → ℝ := fun _ ↦ 2
  let β : ℕ → ℝ := fun _ ↦ 2
  let γ : ℕ → ℝ := fun _ ↦ 1 / 100
  let P : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k ≤ 1 then !![-1; 1] else !![1; 1]
  let Q : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k = 0 then !![0; 1] else !![1; 0]
  have hX_ne : X ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [X] at h00
  have hP0 : P 0 ∈ signMatrixSet (Fin 2) (Fin 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hQ0 : Q 0 ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Q, Matrix.mul_apply]
  have hU_orth : (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hV_orth : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hVVt : (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) * (!![(1 : ℝ)])ᵀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hseq : IsPAMeSeq X α β γ P Q := by
    refine ⟨hP0, hQ0, fun k ↦ ?_⟩
    refine ⟨by norm_num [α], by norm_num [β], by norm_num [γ], by norm_num [γ], ?_, ?_⟩
    · rcases k with _ | _ | m
      · intro i j
        rw [mem_sgnScalar_iff]
        fin_cases i <;> fin_cases j <;>
          simp [X, P, Q, α, γ, Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num
      · intro i j
        rw [mem_sgnScalar_iff]
        fin_cases i <;> fin_cases j <;>
          simp [X, P, Q, α, γ, Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num
      · intro i j
        rw [mem_sgnScalar_iff]
        fin_cases i <;> fin_cases j <;>
          simp [X, P, Q, α, γ, Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num
    · rcases k with _ | _ | m
      · refine ⟨!![1; 0], !![1], ![1], hU_orth, hV_orth, hVVt, fun _ ↦ by norm_num, ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [X, P, Q, β, Matrix.mul_apply, Matrix.vecMul, dotProduct] <;>
            norm_num
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Q, Matrix.mul_apply]
      · refine ⟨!![1; 0], !![1], ![6], hU_orth, hV_orth, hVVt, fun _ ↦ by norm_num, ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [X, P, Q, β, Matrix.mul_apply, Matrix.vecMul, dotProduct];
            norm_num
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Q, Matrix.mul_apply]
      · refine ⟨!![1; 0], !![1], ![6], hU_orth, hV_orth, hVVt, fun _ ↦ by norm_num, ?_, ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [X, P, Q, β, Matrix.mul_apply, Matrix.vecMul, dotProduct];
            norm_num
        · ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Q, Matrix.mul_apply]
  have hX_frob_sq : ‖X‖ ^ 2 = 54 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [X]
    norm_num
  have hspec_sq_le : Matrix.spectralNorm X ^ 2 ≤ 54 := by
    calc Matrix.spectralNorm X ^ 2 ≤ ‖X‖ ^ 2 :=
          pow_le_pow_left₀ (Matrix.spectralNorm_nonneg X)
            (Matrix.spectralNorm_le_frobenius_norm X) 2
      _ = 54 := hX_frob_sq
  have hγ_lt_min : ∀ k, γ k < min 1 ((2 : ℝ) * (4 / 3) / (2 * Matrix.spectralNorm X ^ 2)) := by
    intro k
    refine lt_min (by norm_num [γ]) ?_
    have hden : 0 < 2 * Matrix.spectralNorm X ^ 2 := by
      have hspec_pos : 0 < Matrix.spectralNorm X :=
        lt_of_le_of_ne (Matrix.spectralNorm_nonneg X)
          (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff X).1 hX_ne))
      positivity
    rw [lt_div_iff₀ hden]
    dsimp only [γ]
    nlinarith [hspec_sq_le]
  obtain ⟨P_star, Q_star, hcrit, hrlin_Z, hrlin_P, hrlin_Q, hweak_fn, hcritQ_fn⟩ :=
    pame_linear_convergence_of_lt_min hX_ne hseq (α_star := 2) (α_up := 2)
      (β_star := 4 / 3) (β_up := 2) (by norm_num) (fun _ ↦ by norm_num [α])
      (fun _ ↦ by norm_num [α]) (by norm_num) (fun _ ↦ by norm_num [β])
      (fun _ ↦ by norm_num [β]) hγ_lt_min
  have hP_ev : P =ᶠ[atTop] fun _ ↦ (!![(1 : ℝ); 1] : Matrix (Fin 2) (Fin 1) ℝ) :=
    eventually_atTop.2 ⟨2, fun k hk ↦ by
      have hnot : ¬ k ≤ 1 := by omega
      simp [P, hnot]⟩
  have hQ_ev : Q =ᶠ[atTop] fun _ ↦ (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ) :=
    eventually_atTop.2 ⟨1, fun k hk ↦ by
      have hne : k ≠ 0 := by omega
      simp [Q, hne]⟩
  have hP_lim1 : Tendsto P atTop (𝓝 !![1; 1]) := tendsto_const_nhds.congr' hP_ev.symm
  have hQ_lim1 : Tendsto Q atTop (𝓝 !![1; 0]) := tendsto_const_nhds.congr' hQ_ev.symm
  have hP_star_eq : P_star = !![1; 1] := tendsto_nhds_unique hrlin_P.tendsto hP_lim1
  have hQ_star_eq : Q_star = !![1; 0] := tendsto_nhds_unique hrlin_Q.tendsto hQ_lim1
  have hrange : ∀ i j, (Xᵀ * Q_star) i j ≠ 0 → (2 : ℝ) < |(Xᵀ * Q_star) i j| := by
    intro i j _
    rw [hQ_star_eq]
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hP_neq : P 0 ≠ P_star := by
    rw [hP_star_eq]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [P] at h00
    norm_num at h00
  have hQ_neq : Q 0 ≠ Q_star := by
    rw [hQ_star_eq]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Q] at h00
  exact ⟨X, α, β, γ, P, Q, 2, 2, 4 / 3, 2, P_star, Q_star, hX_ne, hseq,
    by norm_num, fun _ ↦ by norm_num [α], fun _ ↦ by norm_num [α],
    by norm_num, fun _ ↦ by norm_num [β], fun _ ↦ by norm_num [β],
    hγ_lt_min, hcrit, hrlin_Z, hweak_fn (fun _ ↦ rfl), hcritQ_fn (fun _ ↦ rfl) hrange,
    hP_neq, hQ_neq⟩

end Witness

end Papers.arxiv_2107_07107

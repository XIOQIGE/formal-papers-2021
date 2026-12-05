module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata, "Cardinality-constrained Distributionally Robust Portfolio Optimization",
arXiv:2112.12454 (2021-12-23), https://arxiv.org/abs/2112.12454. Original paper copyright (c) 2021
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_12454.BilevelDuality

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Lower-Level Strong Duality, Convexity, and Cutting-Plane Subgradients

Continuation of Section 3.1 and Appendix A of
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

This module establishes:
1. Strong SDO duality and dual/primal attainment for `\eqref{prob:lower_primal}` and
   `\eqref{prob:lower_dual}` at every $z \in \mathcal{Z}_N^k$.
2. Finiteness and convexity of the extended dual lower-level value function $f(z)$ on
   $\{z \in [0, 1]^N \mid z \neq 0\}$, the subgradient formula
   $g(z) = -\frac{\gamma}{2}\omega^\star(z)\circ\omega^\star(z)$ (`\eqref{eq:subgradient}`), and
   the linear cutting-plane underestimator (`\eqref{eq:cut}`).
3. Unboundedness from above of the dual lower-level problem `\eqref{prob:lower_dual}` at the
   origin $z = 0 \in [0, 1]^N$ (`\label{sec:cpa}`, line 422).

## Main declarations

- `Papers.arxiv_2112_12454.exists_lowerDual_eq_lowerPrimalVal`,
  `Papers.arxiv_2112_12454.lowerDualVal_eq_lowerPrimalVal`,
  `Papers.arxiv_2112_12454.exists_lowerPrimal_eq_lowerPrimalVal`.
- `Papers.arxiv_2112_12454.bddAbove_lowerDualObj_of_ne_zero`,
  `Papers.arxiv_2112_12454.convexOn_lowerDualVal`,
  `Papers.arxiv_2112_12454.subgradient`,
  `Papers.arxiv_2112_12454.lowerDualVal_ge_add_subgradient`.
- `Papers.arxiv_2112_12454.not_bddAbove_lowerDualObj_zero`.

## Source correspondence

- `main.tex` Section 3.1 and Appendix A:
  - Theorem 1 (`\label{thm:f_dual}`, lines 395–417; proof lines 1028–1165) →
    `exists_lowerDual_eq_lowerPrimalVal`, `lowerDualVal_eq_lowerPrimalVal`,
    `exists_lowerPrimal_eq_lowerPrimalVal`.
  - Eq. `\eqref{eq:subgradient}` and `\eqref{eq:cut}` (lines 422–431) →
    `bddAbove_lowerDualObj_of_ne_zero`, `convexOn_lowerDualVal`, `subgradient`,
    `lowerDualVal_ge_add_subgradient`, `not_bddAbove_lowerDualObj_zero`.

## Formalization Notes

- At $z = 0 \in [0, 1]^N$ ($N \ge 1$), the dual lower-level problem `\eqref{prob:lower_dual}` is
  unbounded above because $z^\top (\omega \circ \omega) = 0$ while $\pi$ and $\omega$ can be
  increased together without bound (`not_bddAbove_lowerDualObj_zero`). Convexity and finiteness of
  the dual value function hold on $\{z \in [0, 1]^N \mid z \neq 0\}$ (`convexOn_lowerDualVal`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2112_12454

/-! ### Strong Duality and Attainment for Lower-Level SDO (Theorem 1) -/

section LowerLevelStrongDuality

private lemma dotProduct_self_convex_comb {N : ℕ} (x₁ x₂ : Fin N → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    (u • x₁ + v • x₂) ⬝ᵥ (u • x₁ + v • x₂) ≤ u * (x₁ ⬝ᵥ x₁) + v * (x₂ ⬝ᵥ x₂) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hsq : 0 ≤ u * v * (x₁ n - x₂ n) ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
  have hid : u * (x₁ n * x₁ n) + v * (x₂ n * x₂ n) -
      (u * x₁ n + v * x₂ n) * (u * x₁ n + v * x₂ n) =
      (1 - (u + v)) * (u * x₁ n ^ 2 + v * x₂ n ^ 2) + u * v * (x₁ n - x₂ n) ^ 2 := by ring
  rw [huv, sub_self, zero_mul, zero_add] at hid
  linarith

private lemma eq_zero_of_trace_mul_pair_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsSymm)
    (htr : ∀ (i j : Fin N),
      (M * (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ))).trace = 0) :
    M = 0 := by
  classical
  apply Matrix.ext; intro i j
  have h0 := htr i j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.single_apply] at h0
  have h1 : ∑ r : Fin N, ∑ c : Fin N,
      M r c * ((if i = c ∧ j = r then (1 : ℝ) else 0) +
        (if j = c ∧ i = r then (1 : ℝ) else 0)) = M j i + M i j := by
    have hsplit : ∑ r : Fin N, ∑ c : Fin N,
        M r c * ((if i = c ∧ j = r then (1 : ℝ) else 0) +
          (if j = c ∧ i = r then (1 : ℝ) else 0)) =
        (∑ r : Fin N, ∑ c : Fin N, M r c * (if i = c ∧ j = r then (1 : ℝ) else 0)) +
          ∑ r : Fin N, ∑ c : Fin N, M r c * (if j = c ∧ i = r then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsplit]
    have ht1 : (∑ r : Fin N, ∑ c : Fin N, M r c * (if i = c ∧ j = r then (1 : ℝ) else 0)) =
        M j i := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro habs; exact False.elim (habs (Finset.mem_univ i))
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [Ne.symm hr]
      · intro habs; exact False.elim (habs (Finset.mem_univ j))
    have ht2 : (∑ r : Fin N, ∑ c : Fin N, M r c * (if j = c ∧ i = r then (1 : ℝ) else 0)) =
        M i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro habs; exact False.elim (habs (Finset.mem_univ j))
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp [Ne.symm hr]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [ht1, ht2]
  rw [h1, hM.apply j i] at h0
  simp only [Matrix.zero_apply]
  rw [hM.apply j i]
  linarith only [h0]

private lemma extract_lowerDual_of_sep {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigmaSymm : sigmaHat.IsSymm)
    {κ₁ κ₂ γ : ℝ} (hγ : 0 < γ) {a b : Fin L → ℝ}
    {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z) {pStar : ℝ}
    {α₀ : Fin N → ℝ} {M₀ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)}
    {MP₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit)} {ρ₀ : Fin N → ℝ} {π₀ γ₀ : ℝ}
    (hM₀ : ∀ ℓ : Fin L, M₀ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit))
    (hMP₀ : MP₀ ∈ ProperCone.psdCone (Fin N ⊕ Unit))
    (hρ₀ : ∀ n : Fin N, 0 ≤ ρ₀ n) (hγ₀ : 0 < γ₀)
    (hsep : ∀ {x p q : Fin N → ℝ} {P Q : Matrix.SymmFrobenius (Fin N)} {r s : ℝ}
      {SQ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)}
      {SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)} {sx : Fin N → ℝ} {ε : ℝ},
      (∀ ℓ : Fin L, SQ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit)) →
      SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) →
      (∀ n : Fin N, z n = 1 → 0 ≤ sx n) →
      0 < ε →
      0 ≤ α₀ ⬝ᵥ (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat) +
        (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (SQ ℓ - blockArrowSymm Q
          ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) (r + b ℓ))) +
        inner ℝ MP₀ (SP - blockArrowSymm P p s) +
        ρ₀ ⬝ᵥ (sx - diagSupportMatrix z *ᵥ x) +
        π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) +
        γ₀ * (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P.toMatrix Q.toMatrix p r s - pStar + ε)) :
    ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ)
      (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
        pStar ≤ lowerDualObj γ b z ω η π := by
  let B : Fin L → Matrix (Fin N) (Fin N) ℝ :=
    fun ℓ ↦ γ₀⁻¹ • ((M₀ ℓ).toMatrix.submatrix Sum.inl Sum.inl)
  let β : Fin L → Fin N → ℝ :=
    fun ℓ i ↦ γ₀⁻¹ * (M₀ ℓ).toMatrix (Sum.inl i) (Sum.inr ())
  let η : Fin L → ℝ := fun ℓ ↦ γ₀⁻¹ * (M₀ ℓ).toMatrix (Sum.inr ()) (Sum.inr ())
  let Λ : Matrix (Fin N) (Fin N) ℝ := γ₀⁻¹ • (MP₀.toMatrix.submatrix Sum.inl Sum.inl)
  let lam : Fin N → ℝ := fun i ↦ γ₀⁻¹ * MP₀.toMatrix (Sum.inl i) (Sum.inr ())
  let ν : ℝ := γ₀⁻¹ * MP₀.toMatrix (Sum.inr ()) (Sum.inr ())
  let α : Fin N → ℝ := γ₀⁻¹ • α₀
  let ρ : Fin N → ℝ := γ₀⁻¹ • ρ₀
  let π : ℝ := γ₀⁻¹ * π₀
  let ω : Fin N → ℝ := (∑ ℓ : Fin L, a ℓ • β ℓ) + (fun _ ↦ π) + ρ
  have hB_psd : ∀ ℓ : Fin L,
      (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
        (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef := by
    intro ℓ
    have heq : Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
        (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ) =
        γ₀⁻¹ • (M₀ ℓ).toMatrix := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rfl
      · rfl
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.smul_apply,
          smul_eq_mul, β]
        rw [(M₀ ℓ).isSymm_toMatrix.apply (Sum.inl j) (Sum.inr ())]
      · rfl
    rw [heq]
    exact (ProperCone.mem_psdCone_iff.mp (hM₀ ℓ)).smul (inv_nonneg.mpr hγ₀.le)
  have hBsymm : ∀ ℓ : Fin L, (B ℓ).IsSymm := fun ℓ ↦
    ((M₀ ℓ).isSymm_toMatrix.submatrix Sum.inl).smul γ₀⁻¹
  have hMP_psd : (Matrix.fromBlocks Λ (Matrix.replicateCol Unit lam)
      (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ ν)).PosSemidef := by
    have heq : Matrix.fromBlocks Λ (Matrix.replicateCol Unit lam)
        (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ ν) =
        γ₀⁻¹ • MP₀.toMatrix := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rfl
      · rfl
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, Matrix.smul_apply,
          smul_eq_mul, lam]
        rw [MP₀.isSymm_toMatrix.apply (Sum.inl j) (Sum.inr ())]
      · rfl
    rw [heq]
    exact (ProperCone.mem_psdCone_iff.mp hMP₀).smul (inv_nonneg.mpr hγ₀.le)
  have hbound : ∀ (x p q : Fin N → ℝ) (P Q : Matrix.SymmFrobenius (Fin N)) (r s : ℝ),
      0 ≤ α ⬝ᵥ (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat) -
        (∑ ℓ : Fin L, ((B ℓ * Q.toMatrix).trace +
          2 * (β ℓ ⬝ᵥ ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)))) +
          η ℓ * (r + b ℓ))) -
        ((Λ * P.toMatrix).trace + 2 * (lam ⬝ᵥ p) + ν * s) -
        ρ ⬝ᵥ (diagSupportMatrix z *ᵥ x) +
        π * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) +
        (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P.toMatrix Q.toMatrix p r s - pStar) := by
    intro x p q P Q r s
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := mul_nonneg (inv_nonneg.mpr hγ₀.le)
      (hsep (x := x) (p := p) (q := q) (P := P) (Q := Q) (r := r) (s := s)
        (fun _ ↦ (ProperCone.psdCone _).zero_mem) (ProperCone.psdCone _).zero_mem
        (fun _ _ ↦ le_rfl) hε)
    have hL_term : γ₀⁻¹ * ∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (0 - blockArrowSymm Q
        ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) (r + b ℓ)) =
        -(∑ ℓ : Fin L, ((B ℓ * Q.toMatrix).trace +
          2 * (β ℓ ⬝ᵥ ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)))) +
          η ℓ * (r + b ℓ))) := by
      simp only [zero_sub, inner_neg_right, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum,
        blockArrowSymm_inner, B, β, η, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        dotProduct]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hsum : γ₀⁻¹ * ∑ i : Fin N, 2 *
          (Matrix.SymmFrobenius.toMatrix (M₀ ℓ) (Sum.inl i) (Sum.inr ()) *
            ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) i) =
          ∑ i : Fin N, 2 *
            (γ₀⁻¹ * Matrix.SymmFrobenius.toMatrix (M₀ ℓ) (Sum.inl i) (Sum.inr ()) *
              ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [mul_add, mul_add, hsum]
      ring
    have hP_term : γ₀⁻¹ * inner ℝ MP₀ (0 - blockArrowSymm P p s) =
        -((Λ * P.toMatrix).trace + 2 * (lam ⬝ᵥ p) + ν * s) := by
      simp only [zero_sub, inner_neg_right, mul_neg, blockArrowSymm_inner,
        Λ, lam, ν, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, dotProduct]
      have hsum : γ₀⁻¹ * (2 * ∑ x : Fin N,
          Matrix.SymmFrobenius.toMatrix MP₀ (Sum.inl x) (Sum.inr ()) * p x) =
          2 * ∑ x : Fin N,
          γ₀⁻¹ * Matrix.SymmFrobenius.toMatrix MP₀ (Sum.inl x) (Sum.inr ()) * p x := by
        rw [← mul_assoc, mul_comm γ₀⁻¹ 2, mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [mul_add, mul_add, hsum]
      ring
    have hα_term : γ₀⁻¹ * (α₀ ⬝ᵥ (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat)) =
        α ⬝ᵥ (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat) := by
      simp [α, smul_dotProduct]
      ring
    have hρ_term : γ₀⁻¹ * (ρ₀ ⬝ᵥ ((fun _ ↦ 0) - diagSupportMatrix z *ᵥ x)) =
        -(ρ ⬝ᵥ (diagSupportMatrix z *ᵥ x)) := by
      simp [ρ, smul_dotProduct]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, hα_term, hL_term, hP_term, hρ_term,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hγ₀.ne', one_mul] at hle
    linarith
  have eq_zero_of_all_mul_add_nonneg : ∀ (A K : ℝ), (∀ t : ℝ, 0 ≤ t * A + K) → A = 0 := by
    intro A K hA
    by_contra hne
    have h0 := hA (-(|K| + 1) / A)
    rw [div_mul_cancel₀ _ hne] at h0
    linarith only [h0, le_abs_self K]
  have hΛ_eq : Λ = sigmaHat := by
    symm
    refine sub_eq_zero.mp (eq_zero_of_trace_mul_pair_eq_zero (hSigmaSymm.sub
      ((MP₀.isSymm_toMatrix.submatrix Sum.inl).smul γ₀⁻¹)) fun i j ↦ ?_)
    classical
    let dP_raw : Matrix (Fin N) (Fin N) ℝ := Matrix.single i j 1 + Matrix.single j i 1
    have hdP_symm : dP_raw.IsSymm := by
      ext a' b'
      simp only [dP_raw, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
        and_comm]
      ring
    refine eq_zero_of_all_mul_add_nonneg _ (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) fun t ↦ ?_
    let tdP : Matrix.SymmFrobenius (Fin N) :=
      Matrix.SymmFrobenius.ofIsSymm (t • dP_raw) (hdP_symm.smul t)
    have ht := hbound 0 0 0 tdP 0 0 0
    dsimp [tdP] at ht
    simp only [lowerPrimalObj_def, innerDualObj_def, map_zero, Matrix.mulVec_zero,
      Matrix.zero_mulVec, dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero,
      add_zero, sub_zero, zero_add, Matrix.trace_zero, mul_zero, smul_zero,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at ht
    have hsub : ((sigmaHat - Λ) * dP_raw).trace =
        (sigmaHat * dP_raw).trace - (Λ * dP_raw).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
    have heq : t * ((sigmaHat - Λ) * dP_raw).trace + (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) =
        -∑ x : Fin L, η x * b x - t * (Λ * dP_raw).trace + π +
          (t * (sigmaHat * dP_raw).trace - pStar) := by
      rw [hsub]; ring
    linarith only [ht, heq]
  have hα_eq : α = (2 : ℝ) • ∑ ℓ : Fin L, β ℓ := by
    ext i
    classical
    have h0 : (1 / 2 : ℝ) * α i - ∑ ℓ : Fin L, β ℓ i = 0 := by
      refine eq_zero_of_all_mul_add_nonneg _ (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) fun t ↦ ?_
      have ht := hbound 0 0 (t • Pi.single i 1) 0 0 0 0
      simp only [lowerPrimalObj_def, innerDualObj_def, map_zero, Matrix.mulVec_zero,
        Matrix.zero_mulVec, dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        sub_zero, zero_add, Matrix.trace_zero, mul_zero, mul_one, smul_zero, smul_smul,
        dotProduct_smul, smul_eq_mul, dotProduct_single, Finset.sum_add_distrib,
        ← Finset.mul_sum] at ht
      have heq : t * ((1 / 2 : ℝ) * α i - ∑ ℓ : Fin L, β ℓ i) +
          (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) =
          t * (1 / 2) * α i - (2 * (t * (1 / 2)) * ∑ x : Fin L, β x i + ∑ x : Fin L, η x * b x) +
            π - pStar := by ring
      linarith only [ht, heq]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    linarith only [h0]
  have hβeq : ∑ ℓ : Fin L, β ℓ = lam + μhat := by
    ext i
    classical
    have h0 : α i - 2 * lam i - 2 * μhat i = 0 := by
      refine eq_zero_of_all_mul_add_nonneg _ (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) fun t ↦ ?_
      have ht := hbound 0 (t • Pi.single i 1) 0 0 0 0 0
      simp only [lowerPrimalObj_def, innerDualObj_def, map_zero, Matrix.mulVec_zero,
        Matrix.zero_mulVec, dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero,
        sub_zero, zero_add, Matrix.trace_zero, mul_zero, mul_one, smul_zero,
        dotProduct_smul, smul_eq_mul, dotProduct_single] at ht
      have heq : t * (α i - 2 * lam i - 2 * μhat i) + (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) =
          t * α i - ∑ x : Fin L, η x * b x - 2 * (t * lam i) + π +
            (0 - 2 * (t * μhat i) - pStar) := by ring
      linarith only [ht, heq]
    have hαi := congrFun hα_eq i
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul] at hαi ⊢
    linarith only [h0, hαi]
  have hηeq : 1 - ∑ ℓ : Fin L, η ℓ = 0 := by
    refine eq_zero_of_all_mul_add_nonneg _ (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) fun t ↦ ?_
    have ht := hbound 0 0 0 0 0 t 0
    simp only [lowerPrimalObj_def, innerDualObj_def, map_zero, Matrix.mulVec_zero,
      Matrix.zero_mulVec, dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero,
      add_zero, sub_zero, zero_add, Matrix.trace_zero, mul_zero, mul_one, smul_zero,
      mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at ht
    have heq : t * (1 - ∑ ℓ : Fin L, η ℓ) + (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) =
        0 - ((∑ x : Fin L, η x) * t + ∑ x : Fin L, η x * b x) + π + (t - pStar) := by ring
    linarith only [ht, heq]
  have hν_eq : ν = κ₁ := by
    have h0 : κ₁ - ν = 0 := by
      refine eq_zero_of_all_mul_add_nonneg _ (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) fun t ↦ ?_
      have ht := hbound 0 0 0 0 0 0 t
      simp only [lowerPrimalObj_def, innerDualObj_def, map_zero, Matrix.mulVec_zero,
        Matrix.zero_mulVec, dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero,
        add_zero, sub_zero, zero_add, Matrix.trace_zero, mul_zero, mul_one, smul_zero] at ht
      have heq : t * (κ₁ - ν) + (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) =
          0 - ∑ x : Fin L, η x * b x - ν * t + π + (κ₁ * t - pStar) := by ring
      linarith only [ht, heq]
    linarith only [h0]
  have hBeq : ∑ ℓ : Fin L, B ℓ =
      κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
        Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
        Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat := by
    let M_Q := κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
      Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
      Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat - ∑ ℓ : Fin L, B ℓ
    have hsumB_symm : (∑ ℓ : Fin L, B ℓ).IsSymm :=
      Finset.sum_induction _ Matrix.IsSymm (fun _ _ ha hb ↦ ha.add hb) Matrix.isSymm_zero
        fun ℓ _ ↦ hBsymm ℓ
    have hMQ_symm : M_Q.IsSymm := by
      ext r c
      simp only [M_Q, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      rw [hSigmaSymm.apply r c, hsumB_symm.apply c r]
      ring
    have hMQ_zero : M_Q = 0 := by
      refine eq_zero_of_trace_mul_pair_eq_zero hMQ_symm fun i j ↦ ?_
      classical
      let dQ_raw : Matrix (Fin N) (Fin N) ℝ := Matrix.single i j 1 + Matrix.single j i 1
      have hdQ_symm : dQ_raw.IsSymm := by
        ext a' b'
        simp only [dQ_raw, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
          and_comm]
        ring
      let dQ : Matrix.SymmFrobenius (Fin N) := Matrix.SymmFrobenius.ofIsSymm dQ_raw hdQ_symm
      have hα_tr : α ⬝ᵥ (dQ_raw *ᵥ μhat) =
          (Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) * dQ_raw).trace +
            (Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat * dQ_raw).trace := by
        rw [hα_eq, smul_dotProduct, smul_eq_mul,
          trace_mul_eq_sum_of_isSymm _ hdQ_symm, trace_mul_eq_sum_of_isSymm _ hdQ_symm]
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
        have hc : ∑ r : Fin N, ∑ c : Fin N,
            (∑ ℓ : Fin L, β ℓ r) * μhat c * dQ_raw r c =
            ∑ r : Fin N, ∑ c : Fin N,
            μhat r * (∑ ℓ : Fin L, β ℓ c) * dQ_raw r c := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
            rw [hdQ_symm.apply c r]; ring
        have h1 : (∑ r : Fin N, ∑ c : Fin N,
            2 * ((∑ ℓ : Fin L, β ℓ) r * (dQ_raw r c * μhat c))) =
            2 * ∑ r : Fin N, ∑ c : Fin N,
            (∑ ℓ : Fin L, β ℓ r) * μhat c * dQ_raw r c := by
          simp only [Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        have h2 : (∑ r : Fin N, ∑ c : Fin N,
            (∑ ℓ : Fin L, β ℓ) r * μhat c * dQ_raw r c) =
            ∑ r : Fin N, ∑ c : Fin N,
            (∑ ℓ : Fin L, β ℓ r) * μhat c * dQ_raw r c := by
          simp only [Finset.sum_apply]
        have h3 : (∑ r : Fin N, ∑ c : Fin N,
            μhat r * (∑ ℓ : Fin L, β ℓ) c * dQ_raw r c) =
            ∑ r : Fin N, ∑ c : Fin N,
            μhat r * (∑ ℓ : Fin L, β ℓ c) * dQ_raw r c := by
          simp only [Finset.sum_apply]
        linarith [hc, h1, h2, h3]
      have hMQ_tr : (M_Q * dQ_raw).trace =
          ((κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat) * dQ_raw).trace +
            (Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) * dQ_raw).trace +
            (Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat * dQ_raw).trace -
            ∑ ℓ : Fin L, (B ℓ * dQ_raw).trace := by
        dsimp [M_Q]
        rw [Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
          Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
      have hlin_t : ∀ t : ℝ,
          0 ≤ t * (M_Q * dQ_raw).trace + (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) := by
        intro t
        let tdQ : Matrix.SymmFrobenius (Fin N) :=
          Matrix.SymmFrobenius.ofIsSymm (t • dQ_raw) (hdQ_symm.smul t)
        have ht := hbound 0 0 0 0 tdQ 0 0
        dsimp [tdQ] at ht
        simp only [lowerPrimalObj_def, innerDualObj_def, map_zero, Matrix.mulVec_zero,
          dotProduct_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, sub_zero,
          zero_add, Matrix.trace_zero, mul_zero, mul_one, smul_zero, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul, Matrix.mul_smul, Matrix.trace_smul,
          Finset.sum_add_distrib, ← Finset.mul_sum] at ht
        have heq : t * (M_Q * dQ_raw).trace + (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar) =
            t * (α ⬝ᵥ (dQ_raw *ᵥ μhat)) -
              (t * ∑ i : Fin L, (B i * dQ_raw).trace + ∑ x : Fin L, η x * b x) + π +
              (t * ((κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat) * dQ_raw).trace - pStar) := by
          rw [hMQ_tr, hα_tr]; ring
        linarith [ht, heq]
      by_contra hne
      let c : ℝ := -∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar
      have h0 := hlin_t (-(|c| + 1) / (M_Q * dQ_raw).trace)
      rw [div_mul_cancel₀ _ hne] at h0
      dsimp [c] at h0
      linarith [le_abs_self (-∑ ℓ : Fin L, η ℓ * b ℓ + π - pStar)]
    ext r c
    have hrc := congrFun (congrFun hMQ_zero r) c
    simp only [M_Q, Matrix.sub_apply, Matrix.zero_apply] at hrc
    linarith
  have hLMI_Sig : (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
      (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef := by
    rw [← hΛ_eq, ← hν_eq]; exact hMP_psd
  have hω : ∀ n : Fin N, (∑ ℓ : Fin L, a ℓ • β ℓ) n + π ≤ ω n := by
    intro n
    have hnonneg : 0 ≤ ρ n := mul_nonneg (inv_nonneg.mpr hγ₀.le) (hρ₀ n)
    have hdef : ω n = (∑ ℓ : Fin L, a ℓ • β ℓ) n + π + ρ n := rfl
    linarith
  have hobj_ge : pStar ≤ lowerDualObj γ b z ω η π := by
    let xOpt : Fin N → ℝ := γ • (diagSupportMatrix z *ᵥ ω)
    have h1 := hbound xOpt 0 0 0 0 0 0
    simp only [map_zero, dotProduct_zero, add_zero, sub_zero, zero_add,
      Matrix.trace_zero, mul_zero, smul_zero, Finset.sum_add_distrib] at h1
    have hZx : diagSupportMatrix z *ᵥ xOpt = γ • (diagSupportMatrix z *ᵥ ω) := by
      ext n; simp only [diagSupportMatrix_mulVec_apply, xOpt, Pi.smul_apply, smul_eq_mul]
      rcases hz n with h0 | h1z
      · simp [h0]
      · simp [h1z]
    have hquad : (1 / (2 * γ)) * (xOpt ⬝ᵥ xOpt) = (γ / 2) * (z ⬝ᵥ (ω * ω)) := by
      simp only [xOpt, dotProduct, Pi.smul_apply, Pi.mul_apply, diagSupportMatrix_mulVec_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases hz n with h0 | h1z
      · simp [h0]
      · rw [h1z]; field_simp [hγ.ne']
    have hlin : -(∑ ℓ : Fin L, 2 * (β ℓ ⬝ᵥ ((1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ xOpt))))) -
        ρ ⬝ᵥ (diagSupportMatrix z *ᵥ xOpt) +
        π * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ xOpt) n) =
        π - γ * (z ⬝ᵥ (ω * ω)) := by
      rw [hZx]
      simp only [dotProduct, Pi.smul_apply, Pi.mul_apply, diagSupportMatrix_mulVec_apply,
        smul_eq_mul, Finset.mul_sum]
      have hswap : (∑ ℓ : Fin L, ∑ n : Fin N,
          2 * (β ℓ n * ((1 / 2 : ℝ) * (a ℓ * (γ * (z n * ω n)))))) =
          ∑ n : Fin N, (∑ ℓ : Fin L, a ℓ * β ℓ n) * (γ * (z n * ω n)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [hswap]
      have hcomb : (∑ n : Fin N, (∑ ℓ : Fin L, a ℓ * β ℓ n) * (γ * (z n * ω n))) +
          (∑ n : Fin N, ρ n * (γ * (z n * ω n))) +
          π * (∑ n : Fin N, γ * (z n * ω n)) =
          ∑ n : Fin N, γ * (z n * (ω n * ω n)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [ω]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith [hcomb]
    rw [lowerPrimalObj_def, innerDualObj_def] at h1
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, Matrix.mul_zero,
      Matrix.trace_zero] at h1
    rw [lowerDualObj_def]
    linarith [hquad, hlin]
  exact ⟨ω, B, β, η, lam, π, isLowerDualFeasible_iff.mpr
    ⟨hBsymm, hω, hBeq, hβeq, hηeq, hB_psd, hLMI_Sig⟩, hobj_ge⟩

private lemma exists_sepPack_eq {N L : ℕ} (v : SepSpace N L) :
    ∃ (α₀ : Fin N → ℝ) (M₀ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit))
      (MP₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (ρ₀ : Fin N → ℝ) (π₀ γ₀ : ℝ),
      sepPack α₀ M₀ MP₀ ρ₀ π₀ γ₀ = v := by
  let V := (Fin N → ℝ) × (Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)) ×
    Matrix.SymmFrobenius (Fin N ⊕ Unit) × (Fin N → ℝ) × ℝ × ℝ
  let T : V →ₗ[ℝ] SepSpace N L :=
    { toFun := fun p ↦ sepPack p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      map_add' := by
        rintro ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩ ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩
        have h := sepPack_add_smul (1 : ℝ) 1 a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂
        simp only [one_smul, one_mul] at h
        exact h.symm
      map_smul' := by
        rintro c ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩
        have h := sepPack_add_smul c 0 a₁ 0 b₁ 0 c₁ 0 d₁ 0 e₁ 0 f₁ 0
        simp only [zero_smul, add_zero, zero_mul] at h
        exact h.symm }
  have hfin : Module.finrank ℝ V = Module.finrank ℝ (SepSpace N L) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq]
    simp only [V, Module.finrank_prod, (WithLp.linearEquiv 2 ℝ _).finrank_eq]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨α₀, M₀, MP₀, ρ₀, π₀, γ₀⟩ h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sepPack_eq_zero_iff.mp h
    rfl
  obtain ⟨⟨α₀, M₀, MP₀, ρ₀, π₀, γ₀⟩, hv⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj v
  exact ⟨α₀, M₀, MP₀, ρ₀, π₀, γ₀, hv⟩

/-- **Theorem 1 (Strong Duality and Dual Attainment)**: for every `z ∈ binaryCardSet N k` with
`1 ≤ k`, `sigmaHat.PosDef`, `0 < κ₁`, `0 < κ₂`, and `0 < γ`, there exists a feasible dual solution
to `\eqref{prob:lower_dual}` achieving `lowerPrimalVal`. -/
theorem exists_lowerDual_eq_lowerPrimalVal {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ binaryCardSet N k) :
    ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ)
      (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
        lowerDualObj γ b z ω η π = lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z := by
  let pStar : ℝ := lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z
  obtain ⟨ωL, BL, βL, ηL, lamL, πL, hDualL, -, -, -⟩ :=
    exists_lowerDual_slater μhat hSigma hκ₁ hκ₂ a
  have hbdd_P : BddBelow {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
      (p q : Fin N → ℝ) (r s : ℝ),
      IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
        v = lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} := by
    refine ⟨lowerDualObj γ b z ωL ηL πL, ?_⟩
    rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal hDualL
  let W : Set (SepSpace N L) :=
    {w | ∃ (x p q : Fin N → ℝ) (P Q : Matrix.SymmFrobenius (Fin N)) (r s : ℝ)
      (SQ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit))
      (SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (sx : Fin N → ℝ) (ε : ℝ),
      (∀ ℓ : Fin L, SQ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit)) ∧
      SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) ∧
      (∀ n : Fin N, z n = 1 → 0 ≤ sx n) ∧ 0 < ε ∧
      w = sepPack (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat)
        (fun ℓ ↦ SQ ℓ - blockArrowSymm Q
          ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) (r + b ℓ))
        (SP - blockArrowSymm P p s)
        (sx - diagSupportMatrix z *ᵥ x)
        (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n)
        (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P.toMatrix Q.toMatrix p r s - pStar + ε)}
  have hW_ne : W.Nonempty :=
    ⟨_, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ 0, 0, 0, 1,
      fun _ ↦ (ProperCone.psdCone _).zero_mem, (ProperCone.psdCone _).zero_mem,
      fun _ _ ↦ le_rfl, zero_lt_one, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, p₁, q₁, P₁, Q₁, r₁, s₁, SQ₁, SP₁, sx₁, ε₁, hSQ₁, hSP₁, hsx₁, hε₁, rfl⟩
      _ ⟨x₂, p₂, q₂, P₂, Q₂, r₂, s₂, SQ₂, SP₂, sx₂, ε₂, hSQ₂, hSP₂, hsx₂, hε₂, rfl⟩
      u v hu hv huv
    let x := u • x₁ + v • x₂
    let p := u • p₁ + v • p₂
    let q := u • q₁ + v • q₂
    let P := u • P₁ + v • P₂
    let Q := u • Q₁ + v • Q₂
    let r := u * r₁ + v * r₂
    let s := u * s₁ + v * s₂
    let SQ := fun ℓ ↦ u • SQ₁ ℓ + v • SQ₂ ℓ
    let SP := u • SP₁ + v • SP₂
    let sx := u • sx₁ + v • sx₂
    let δ : ℝ := (1 / (2 * γ)) * (u * (x₁ ⬝ᵥ x₁) + v * (x₂ ⬝ᵥ x₂) - (x ⬝ᵥ x))
    have hδ : 0 ≤ δ :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (dotProduct_self_convex_comb x₁ x₂ hu hv huv))
    let ε : ℝ := u * ε₁ + v * ε₂ + δ
    have hε : 0 < ε := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; dsimp [ε]; linarith
      · have hpos1 : 0 < u * ε₁ := mul_pos hu' hε₁
        have hnonneg2 : 0 ≤ v * ε₂ := mul_nonneg hv hε₂.le
        dsimp [ε]; linarith
    refine ⟨x, p, q, P, Q, r, s, SQ, SP, sx, ε,
      fun ℓ ↦ (ProperCone.psdCone _).convex (hSQ₁ ℓ) (hSQ₂ ℓ) hu hv huv,
      (ProperCone.psdCone _).convex hSP₁ hSP₂ hu hv huv,
      fun n hn ↦ add_nonneg (mul_nonneg hu (hsx₁ n hn)) (mul_nonneg hv (hsx₂ n hn)),
      hε, ?_⟩
    rw [sepPack_add_smul]
    congr 1
    · ext i; simp [p, q, Q, map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec]; ring
    · funext ℓ
      have hv_comb :
          (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)) =
          u • ((1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x₁))) +
            v • ((1 / 2 : ℝ) • q₂ + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x₂))) := by
        ext i; simp [q, x, diagSupportMatrix_mulVec_apply]; ring
      have hrb : r + b ℓ = u * (r₁ + b ℓ) + v * (r₂ + b ℓ) := by
        dsimp [r]; linear_combination b ℓ * huv.symm
      rw [hv_comb, hrb]
      dsimp [SQ, Q]
      rw [blockArrowSymm_comb]
      module
    · dsimp [SP, P, p, s]
      rw [blockArrowSymm_comb]
      module
    · ext i; simp [sx, x, diagSupportMatrix_mulVec_apply]; ring
    · dsimp [x]
      simp only [diagSupportMatrix_mulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib]
      have h1 : (∑ n : Fin N, z n * (u * x₁ n)) = u * ∑ n : Fin N, z n * x₁ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      have h2 : (∑ n : Fin N, z n * (v * x₂ n)) = v * ∑ n : Fin N, z n * x₂ n := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [h1, h2]
      linear_combination huv
    · dsimp [P, Q, p, r, s, ε, δ]
      rw [lowerPrimalObj_def, lowerPrimalObj_def, lowerPrimalObj_def,
        innerDualObj_def, innerDualObj_def, innerDualObj_def]
      simp only [map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linear_combination (-pStar) * huv
  have h0_not_mem : (0 : SepSpace N L) ∉ W := by
    rintro ⟨x, p, q, P, Q, r, s, SQ, SP, sx, ε, hSQ, hSP, hsx, hε, heq⟩
    obtain ⟨hp_eq0, hL_eq0, hP_eq0, hsx_eq0, hsum_eq0, hobj_eq0⟩ :=
      sepPack_eq_zero_iff.mp heq.symm
    have hp_eq : p = -((1 / 2 : ℝ) • q) - Q.toMatrix *ᵥ μhat := by
      ext i; have hi := congrFun hp_eq0 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      linarith
    have hLMI_L : ∀ ℓ : Fin L,
        (Matrix.fromBlocks Q.toMatrix
          (Matrix.replicateCol Unit
            ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))))
          (Matrix.replicateRow Unit
            ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))))
          (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosSemidef := by
      intro ℓ
      have hℓ := congrFun hL_eq0 ℓ
      simp only [Pi.zero_apply, sub_eq_zero] at hℓ
      rw [← toMatrix_blockArrowSymm, ← hℓ]
      exact ProperCone.mem_psdCone_iff.mp (hSQ ℓ)
    have hLMI_P : (Matrix.fromBlocks P.toMatrix (Matrix.replicateCol Unit p)
        (Matrix.replicateRow Unit p) (Matrix.of fun (_ _ : Unit) ↦ s)).PosSemidef := by
      rw [sub_eq_zero] at hP_eq0
      rw [← toMatrix_blockArrowSymm, ← hP_eq0]
      exact ProperCone.mem_psdCone_iff.mp hSP
    have hx_simp : (diagSupportMatrix z *ᵥ x) ∈ portfolioSimplex N := by
      rw [mem_portfolioSimplex_iff]
      refine ⟨by linarith, fun n ↦ ?_⟩
      rcases hz.1 n with hn0 | hn1
      · simp [diagSupportMatrix_mulVec_apply, hn0]
      · have hn := congrFun hsx_eq0 n
        simp only [Pi.sub_apply, Pi.zero_apply] at hn
        linarith [hsx n hn1]
    have hPrimal : IsLowerPrimalFeasible μhat a b z x P.toMatrix Q.toMatrix p q r s :=
      isLowerPrimalFeasible_iff.mpr
        ⟨isInnerDualFeasible_iff.mpr
          ⟨P.isSymm_toMatrix, Q.isSymm_toMatrix, hp_eq, hLMI_L, hLMI_P⟩, hx_simp⟩
    have hle : pStar ≤ lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P.toMatrix Q.toMatrix p r s := by
      dsimp [pStar]; rw [lowerPrimalVal_def]
      exact csInf_le hbdd_P ⟨x, P.toMatrix, Q.toMatrix, p, q, r, s, hPrimal, rfl⟩
    linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  obtain ⟨α₀, M₀, MP₀, ρ₀, π₀, γ₀, hv_eq⟩ := exists_sepPack_eq v
  have hne0 : ¬(α₀ = 0 ∧ M₀ = 0 ∧ MP₀ = 0 ∧ ρ₀ = 0 ∧ π₀ = 0 ∧ γ₀ = 0) := by
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    apply hv0
    rw [← hv_eq, h1, h2, h3, h4, h5, h6]
    exact sepPack_eq_zero_iff.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsep : ∀ {x p q : Fin N → ℝ} {P Q : Matrix.SymmFrobenius (Fin N)} {r s : ℝ}
      {SQ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)}
      {SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)} {sx : Fin N → ℝ} {ε : ℝ},
      (∀ ℓ : Fin L, SQ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit)) →
      SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) →
      (∀ n : Fin N, z n = 1 → 0 ≤ sx n) →
      0 < ε →
      0 ≤ α₀ ⬝ᵥ (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat) +
        (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (SQ ℓ - blockArrowSymm Q
          ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) (r + b ℓ))) +
        inner ℝ MP₀ (SP - blockArrowSymm P p s) +
        ρ₀ ⬝ᵥ (sx - diagSupportMatrix z *ᵥ x) +
        π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) +
        γ₀ * (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P.toMatrix Q.toMatrix p r s - pStar + ε) := by
    intro x p q P Q r s SQ SP sx ε hSQ hSP hsx hε
    have hle := hvW _ ⟨x, p, q, P, Q, r, s, SQ, SP, sx, ε, hSQ, hSP, hsx, hε, rfl⟩
    rw [← hv_eq, inner_sepPack] at hle
    exact hle
  obtain ⟨hM₀, hMP₀, hρ₀, hγ₀⟩ := sep_multipliers_conic_and_pos hk hz hne0 hsep
  obtain ⟨ω, B, β, η, lam, π, hDual, hge⟩ := extract_lowerDual_of_sep
    (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian) hγ hz.1 hM₀ hMP₀ hρ₀ hγ₀ hsep
  obtain ⟨P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hz
  have hle_pStar : lowerDualObj γ b z ω η π ≤ pStar := by
    dsimp [pStar]; rw [lowerPrimalVal_def]
    refine le_csInf ⟨_, (k : ℝ)⁻¹ • z, P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, rfl⟩ ?_
    rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal hDual
  exact ⟨ω, B, β, η, lam, π, hDual, le_antisymm hle_pStar hge⟩

/-- **Theorem 1 (`f_dual = f_primal`)**: for every `z ∈ binaryCardSet N k` with `1 ≤ k`,
`lowerDualVal` equals `lowerPrimalVal`. -/
theorem lowerDualVal_eq_lowerPrimalVal {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ binaryCardSet N k) :
    lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z =
      lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z := by
  obtain ⟨ω, B, β, η, lam, π, hDual, heq⟩ :=
    exists_lowerDual_eq_lowerPrimalVal hk μhat hSigma hκ₁ hκ₂ hγ a b hz
  obtain ⟨P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hz
  have hbdd_D : BddAbove {v : ℝ | ∃ (ω' : Fin N → ℝ) (B' : Fin L → Matrix (Fin N) (Fin N) ℝ)
      (β' : Fin L → Fin N → ℝ) (η' : Fin L → ℝ) (lam' : Fin N → ℝ) (π' : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω' B' β' η' lam' π' ∧
        v = lowerDualObj γ b z ω' η' π'} := by
    refine ⟨lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ ((k : ℝ)⁻¹ • z) P₀ Q₀ p₀ r₀ s₀, ?_⟩
    rintro _ ⟨ω', B', β', η', lam', π', hDual', rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal₀ hDual'
  refine le_antisymm ?_ ?_
  · rw [lowerDualVal_def]
    refine csSup_le ⟨_, ω, B, β, η, lam, π, hDual, rfl⟩ ?_
    rintro _ ⟨ω', B', β', η', lam', π', hDual', rfl⟩
    rw [lowerPrimalVal_def]
    refine le_csInf ⟨_, (k : ℝ)⁻¹ • z, P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, rfl⟩ ?_
    rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal hDual'
  · rw [← heq, lowerDualVal_def]
    exact le_csSup hbdd_D ⟨ω, B, β, η, lam, π, hDual, rfl⟩

/-- **Primal Attainment of `\eqref{prob:lower_primal}`**: for every `z ∈ binaryCardSet N k` with
`1 ≤ k`, there exists a lower-level primal feasible tuple attaining `lowerPrimalVal`. -/
theorem exists_lowerPrimal_eq_lowerPrimalVal {N L k : ℕ} [NeZero L] (hk : 1 ≤ k)
    (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ binaryCardSet N k) :
    ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
      IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
        x = diagSupportMatrix z *ᵥ x ∧
        lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s =
          lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z := by
  obtain ⟨xStar, hxMem, hxMin⟩ := exists_isMinOn_droPortfolio_of_mem_binaryCardSet hk
    measurable_id hSigma hκ₁.le hκ₂.le ⟨μhat, rfl⟩ γ a b hz
  obtain ⟨PStar, QStar, pStar, qStar, rStar, sStar, hInnerStar, hObjStar⟩ :=
    exists_innerDual_eq_worstCaseExpectedLoss_id hSigma hκ₁ hκ₂ a b xStar
  have hZxStar : xStar = diagSupportMatrix z *ᵥ xStar :=
    (eq_diagSupportMatrix_mulVec_iff_zero_imp hz.1 xStar).mp hxMem.2
  have hPrimalStar :
      IsLowerPrimalFeasible μhat a b z xStar PStar QStar pStar qStar rStar sStar := by
    rw [isLowerPrimalFeasible_iff, ← hZxStar]; exact ⟨hInnerStar, hxMem.1⟩
  obtain ⟨ωL, BL, βL, ηL, lamL, πL, hDualL, -, -, -⟩ :=
    exists_lowerDual_slater μhat hSigma hκ₁ hκ₂ a
  have hbdd_P : BddBelow {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
      (p q : Fin N → ℝ) (r s : ℝ),
      IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
        v = lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} := by
    refine ⟨lowerDualObj γ b z ωL ηL πL, ?_⟩
    rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal hDualL
  refine ⟨xStar, PStar, QStar, pStar, qStar, rStar, sStar, hPrimalStar, hZxStar, ?_⟩
  rw [lowerPrimalVal_def]
  refine le_antisymm ?_ (csInf_le hbdd_P
    ⟨xStar, PStar, QStar, pStar, qStar, rStar, sStar, hPrimalStar, rfl⟩)
  obtain ⟨P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hz
  refine le_csInf ⟨_, (k : ℝ)⁻¹ • z, P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, rfl⟩ ?_
  rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
  have hPrimal_iff := isLowerPrimalFeasible_iff.mp hPrimal
  obtain ⟨hPrimal', hle'⟩ := diagSupportMatrix_mulVec_lowerPrimal_le hγ hz.1 hPrimal
  have hZx_idemp : diagSupportMatrix z *ᵥ (diagSupportMatrix z *ᵥ x) =
      diagSupportMatrix z *ᵥ x := by
    ext n; simp only [diagSupportMatrix_mulVec_apply]
    rcases hz.1 n with h0 | h1
    · simp [h0]
    · simp [h1]
  have hZx_mem : (diagSupportMatrix z *ᵥ x) ∈
      {x' : Fin N → ℝ | x' ∈ portfolioSimplex N ∧ ∀ n : Fin N, z n = 0 → x' n = 0} :=
    ⟨hPrimal_iff.2, fun n hn ↦ by simp [diagSupportMatrix_mulVec_apply, hn]⟩
  have hdro_le' : droPortfolioObj id μhat sigmaHat κ₁ κ₂ γ a b xStar ≤
      droPortfolioObj id μhat sigmaHat κ₁ κ₂ γ a b (diagSupportMatrix z *ᵥ x) := by
    simpa only [Set.mem_ofPred_eq, id_eq, droPortfolioObj_def] using hxMin hZx_mem
  have hwc_le : worstCaseExpectedLoss id μhat sigmaHat κ₁ κ₂ a b (diagSupportMatrix z *ᵥ x) ≤
      innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s :=
    worstCaseExpectedLoss_le_innerDualObj measurable_id hSigma hκ₁.le hκ₂.le ⟨μhat, rfl⟩
      hPrimal_iff.1
  rw [droPortfolioObj_def, droPortfolioObj_def, ← hObjStar] at hdro_le'
  rw [lowerPrimalObj_def, lowerPrimalObj_def]
  have hreg_le : (1 / (2 * γ)) * ((diagSupportMatrix z *ᵥ x) ⬝ᵥ (diagSupportMatrix z *ᵥ x)) ≤
      (1 / (2 * γ)) * (x ⬝ᵥ x) := by
    rw [lowerPrimalObj_def, lowerPrimalObj_def] at hle'
    linarith
  linarith

end LowerLevelStrongDuality

/-! ### Convexity on `[0, 1]^N \ {0}`, Subgradients, and Cuts -/

section ConvexityAndSubgradient

private lemma arrow_psd_diag_nonneg {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} {β : Fin N → ℝ}
    {η : ℝ}
    (hPSD : (Matrix.fromBlocks B (Matrix.replicateCol Unit β) (Matrix.replicateRow Unit β)
      (Matrix.of fun (_ _ : Unit) ↦ η)).PosSemidef) :
    0 ≤ η ∧ ∀ n : Fin N, 0 ≤ B n n ∧ (β n) ^ 2 ≤ B n n * η := by
  have hη : 0 ≤ η := by
    have h := hPSD.dotProduct_mulVec_nonneg (Sum.elim 0 (fun _ ↦ 1))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.replicateCol_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
      one_mul, mul_one] at h
    exact h
  refine ⟨hη, fun n ↦ ?_⟩
  have hB : 0 ≤ B n n := by
    classical
    have h := hPSD.dotProduct_mulVec_nonneg (Sum.elim (Pi.single n 1) (fun _ ↦ 0))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.replicateRow_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, zero_mul,
      Pi.single_apply, mul_ite, mul_one, ite_mul, one_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  refine ⟨hB, ?_⟩
  by_cases hη0 : η = 0
  · subst hη0
    rw [mul_zero]
    by_contra hpos; push Not at hpos
    have hβ_ne : β n ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    classical
    let t : ℝ := -(B n n + 1) / (2 * β n)
    have h2 := hPSD.dotProduct_mulVec_nonneg (Sum.elim (Pi.single n 1) (fun _ ↦ t))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero] at h2
    have hcancel : 2 * β n * t = -(B n n + 1) := by
      dsimp [t]; field_simp [hβ_ne]
    linarith
  · classical
    have h2 := hPSD.dotProduct_mulVec_nonneg
      (Sum.elim ((-η) • Pi.single n 1) (fun _ ↦ β n))
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
    have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hid : (-η) * (B n n * (-η) + β n * β n) + β n * (β n * (-η) + η * β n) =
        η * (B n n * η - (β n) ^ 2) := by ring
    rw [hid] at h2
    have hnonneg : 0 ≤ B n n * η - (β n) ^ 2 := nonneg_of_mul_nonneg_right h2 hη_pos
    linarith

private lemma coord_sq_le_of_quadOverLin_le {N : ℕ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {lam : Fin N → ℝ} {κ₁ : ℝ}
    (hquad : lam ⬝ᵥ (sigmaHat⁻¹ *ᵥ lam) ≤ κ₁) (n : Fin N) :
    (lam n) ^ 2 ≤ κ₁ * sigmaHat n n := by
  classical
  let e : Fin N → ℝ := Pi.single n 1
  have he_ne : e ≠ 0 := by
    intro h0
    have := congrFun h0 n
    simp [e] at this
  have hS_nn : 0 < sigmaHat n n := by
    have hp := hSigma.dotProduct_mulVec_pos he_ne
    simpa [star_trivial, dotProduct, Matrix.mulVec, e, Pi.single_apply] using hp
  let v : Fin N → ℝ := sigmaHat *ᵥ e
  have hSinv_v : sigmaHat⁻¹ *ᵥ v = e := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSigma.isUnit),
      Matrix.one_mulVec]
  have hSinv_symm : sigmaHat⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hSigma.inv.isHermitian
  have hv_lam : v ⬝ᵥ (sigmaHat⁻¹ *ᵥ lam) = lam n := by
    have hcomm : v ⬝ᵥ (sigmaHat⁻¹ *ᵥ lam) = lam ⬝ᵥ (sigmaHat⁻¹ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hSinv_symm.apply i j]; ring
    rw [hcomm, hSinv_v]
    simp [e]
  have hv_v : v ⬝ᵥ (sigmaHat⁻¹ *ᵥ v) = sigmaHat n n := by
    rw [hSinv_v]
    simp [v, dotProduct, e, Pi.single_apply]
  let t : ℝ := -(lam n) / sigmaHat n n
  have hpsd := hSigma.inv.posSemidef.dotProduct_mulVec_nonneg (lam + t • v)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hv_lam, hv_v] at hpsd
  have hcomm2 : lam ⬝ᵥ (sigmaHat⁻¹ *ᵥ v) = lam n := by rw [hSinv_v]; simp [e]
  rw [hcomm2] at hpsd
  have ht_eq : t * sigmaHat n n = -(lam n) := div_mul_cancel₀ _ hS_nn.ne'
  have hcalc : lam ⬝ᵥ (sigmaHat⁻¹ *ᵥ lam) + t * lam n + (t * lam n + t * (t * sigmaHat n n)) ≤
      κ₁ - (lam n) ^ 2 / sigmaHat n n := by
    have : t * (t * sigmaHat n n) = t * (-(lam n)) := by rw [ht_eq]
    rw [this]
    have hsq : t * lam n = (lam n) ^ 2 / sigmaHat n n * (-1) := by dsimp [t]; ring
    nlinarith
  have hdiv : (lam n) ^ 2 / sigmaHat n n ≤ κ₁ := by linarith
  exact (div_le_iff₀ hS_nn).mp hdiv

/-- **Boundedness of Dual Lower-Level Objective on `[0, 1]^N \ {0}`**: for any
`z ∈ [0, 1]^N` with `z ≠ 0` (`∃ n₀, 0 < z n₀`), the objective set of `\eqref{prob:lower_dual}`
is bounded above (`BddAbove`). -/
theorem bddAbove_lowerDualObj_of_ne_zero {N L : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ)
    {z : Fin N → ℝ} (hz : Optimization.IsUnitIntervalVec z) (hz_ne : z ≠ 0) :
    BddAbove {v : ℝ | ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
      (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
        v = lowerDualObj γ b z ω η π} := by
  have hex : ∃ n₀ : Fin N, 0 < z n₀ := by
    by_contra hall; push Not at hall
    apply hz_ne; ext n
    exact le_antisymm (hall n) (hz n).1
  obtain ⟨n₀, hn₀⟩ := hex
  let C_lam : ℝ := Real.sqrt (κ₁ * sigmaHat n₀ n₀)
  let C_B : ℝ := κ₂ * sigmaHat n₀ n₀ + 2 * |μhat n₀| * (C_lam + |μhat n₀|)
  let C_β : ℝ := (∑ ℓ : Fin L, |a ℓ|) * Real.sqrt (max 0 C_B)
  let C_b : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ |b ℓ|
  let c : ℝ := (γ / 2) * z n₀
  have hc : 0 < c := mul_pos (half_pos hγ) hn₀
  have hκ_pos : 0 < κ₁ + κ₂ := add_pos hκ₁ hκ₂
  refine ⟨max (C_b + C_β) (C_b + C_β + 1 / (4 * c)), ?_⟩
  rintro _ ⟨ω, B, β, η, lam, π, hDual, rfl⟩
  rcases isLowerDualFeasible_iff.mp hDual with ⟨_, hω, hBeq, hβeq, hηeq, hLMI_B, hLMI_Sig⟩
  have hη_sum : ∑ ℓ : Fin L, η ℓ = 1 := by linarith
  have hη_props : ∀ ℓ : Fin L, 0 ≤ η ℓ ∧ 0 ≤ B ℓ n₀ n₀ ∧ (β ℓ n₀) ^ 2 ≤ B ℓ n₀ n₀ * η ℓ := by
    intro ℓ
    obtain ⟨hηℓ, hn⟩ := arrow_psd_diag_nonneg (hLMI_B ℓ)
    exact ⟨hηℓ, (hn n₀).1, (hn n₀).2⟩
  have hquad : lam ⬝ᵥ (sigmaHat⁻¹ *ᵥ lam) ≤ κ₁ :=
    (quadOverLin_inv_le_iff_fromBlocks hSigma lam κ₁).mpr hLMI_Sig
  have hlam_sq : (lam n₀) ^ 2 ≤ κ₁ * sigmaHat n₀ n₀ :=
    coord_sq_le_of_quadOverLin_le hSigma hquad n₀
  have hlam_abs : |lam n₀| ≤ C_lam := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hlam_sq
  have hsumβ_abs : |∑ ℓ : Fin L, β ℓ n₀| ≤ C_lam + |μhat n₀| := by
    have h1 := congrFun hβeq n₀
    simp only [Finset.sum_apply, Pi.add_apply] at h1
    rw [h1]
    linarith [abs_add_le (lam n₀) (μhat n₀), hlam_abs]
  have hB_sum_le : ∑ ℓ : Fin L, B ℓ n₀ n₀ ≤ C_B := by
    have h1 := congrFun (congrFun hBeq n₀) n₀
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Finset.sum_apply, smul_eq_mul] at h1
    rw [h1]
    have hsq_nn : 0 ≤ μhat n₀ * μhat n₀ := mul_self_nonneg _
    have hcross : 2 * (μhat n₀ * ∑ ℓ : Fin L, β ℓ n₀) ≤
        2 * |μhat n₀| * (C_lam + |μhat n₀|) := by
      have habs : μhat n₀ * ∑ ℓ : Fin L, β ℓ n₀ ≤ |μhat n₀| * (C_lam + |μhat n₀|) :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left hsumβ_abs (abs_nonneg _)))
      linarith
    dsimp [C_B]
    linarith
  have hβ_abs : ∀ ℓ : Fin L, |β ℓ n₀| ≤ Real.sqrt (max 0 C_B) := by
    intro ℓ
    have hη_le1 : η ℓ ≤ 1 := by
      rw [← hη_sum]
      exact Finset.single_le_sum (fun ℓ' _ ↦ (hη_props ℓ').1) (Finset.mem_univ ℓ)
    have hB_le : B ℓ n₀ n₀ ≤ C_B :=
      (Finset.single_le_sum (fun ℓ' _ ↦ (hη_props ℓ').2.1) (Finset.mem_univ ℓ)).trans hB_sum_le
    have hsq : (β ℓ n₀) ^ 2 ≤ max 0 C_B :=
      (hη_props ℓ).2.2.trans ((mul_le_of_le_one_right (hη_props ℓ).2.1 hη_le1).trans
        (hB_le.trans (le_max_right 0 C_B)))
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have haβ_abs : |(∑ ℓ : Fin L, a ℓ • β ℓ) n₀| ≤ C_β := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc |∑ ℓ : Fin L, a ℓ * β ℓ n₀|
        ≤ ∑ ℓ : Fin L, |a ℓ * β ℓ n₀| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ℓ : Fin L, |a ℓ| * |β ℓ n₀| := Finset.sum_congr rfl fun ℓ _ ↦ abs_mul _ _
      _ ≤ ∑ ℓ : Fin L, |a ℓ| * Real.sqrt (max 0 C_B) :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hβ_abs ℓ) (abs_nonneg _)
      _ = C_β := (Finset.sum_mul _ _ _).symm
  have hω_lb : π - C_β ≤ ω n₀ := by
    linarith [hω n₀, (abs_le.mp haβ_abs).1]
  have hzω_ge : z n₀ * (ω n₀) ^ 2 ≤ z ⬝ᵥ (ω * ω) := by
    have hterm : z n₀ * (ω n₀ * ω n₀) ≤ ∑ n : Fin N, z n * (ω n * ω n) :=
      Finset.single_le_sum (fun n _ ↦ mul_nonneg (hz n).1 (mul_self_nonneg _))
        (Finset.mem_univ n₀)
    simpa only [dotProduct, Pi.mul_apply, sq] using hterm
  have hηb_lb : -C_b ≤ ∑ ℓ : Fin L, η ℓ * b ℓ := by
    have habs : |∑ ℓ : Fin L, η ℓ * b ℓ| ≤ C_b := by
      calc |∑ ℓ : Fin L, η ℓ * b ℓ|
          ≤ ∑ ℓ : Fin L, |η ℓ * b ℓ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ℓ : Fin L, η ℓ * |b ℓ| := Finset.sum_congr rfl fun ℓ _ ↦ by
            rw [abs_mul, abs_of_nonneg (hη_props ℓ).1]
        _ ≤ ∑ ℓ : Fin L, η ℓ * C_b := Finset.sum_le_sum fun ℓ _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun ℓ' : Fin L ↦ |b ℓ'|) (Finset.mem_univ ℓ))
              (hη_props ℓ).1
        _ = C_b := by rw [← Finset.sum_mul, hη_sum, one_mul]
    linarith [(abs_le.mp habs).1]
  have hobj_le1 : lowerDualObj γ b z ω η π ≤ -c * (ω n₀) ^ 2 + C_b + π := by
    rw [lowerDualObj_def]
    dsimp [c]
    nlinarith [half_pos hγ]
  by_cases hπ : π ≤ C_β
  · have hsq_nn : 0 ≤ c * (ω n₀) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    exact (by linarith : lowerDualObj γ b z ω η π ≤ C_b + C_β).trans (le_max_left _ _)
  · push Not at hπ
    have hsq_ge : (π - C_β) ^ 2 ≤ (ω n₀) ^ 2 := by nlinarith
    have hcomp : -c * (π - C_β) ^ 2 + π ≤ C_β + 1 / (4 * c) := by
      have hsq_comp : 0 ≤ c * ((π - C_β) - 1 / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      have hid : C_β + 1 / (4 * c) - (-c * (π - C_β) ^ 2 + π) =
          c * ((π - C_β) - 1 / (2 * c)) ^ 2 := by field_simp [hc.ne']; ring
      linarith
    exact (by nlinarith : lowerDualObj γ b z ω η π ≤ C_b + C_β + 1 / (4 * c)).trans
      (le_max_right _ _)

/-- **Convexity of `lowerDualVal` on `[0, 1]^N \ {0}`**: as a pointwise supremum of affine
functions of `z`, `lowerDualVal` is convex on `{z : Fin N → ℝ | IsUnitIntervalVec z ∧ z ≠ 0}`. -/
theorem convexOn_lowerDualVal {N L : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ) :
    ConvexOn ℝ {z : Fin N → ℝ | Optimization.IsUnitIntervalVec z ∧ z ≠ 0}
      (lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b) := by
  refine ⟨?_, ?_⟩
  · rintro z₁ ⟨hz₁, hz₁_ne⟩ z₂ ⟨hz₂, hz₂_ne⟩ u v hu hv huv
    refine ⟨fun n ↦ ⟨add_nonneg (mul_nonneg hu (hz₁ n).1) (mul_nonneg hv (hz₂ n).1), ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hz₁ n).2, (hz₂ n).2]
    · intro h0
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv
        simp only [zero_smul, zero_add, one_smul] at h0
        exact hz₂_ne h0
      · obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Fin N, 0 < z₁ n₀ := by
          by_contra hall; push Not at hall
          exact hz₁_ne (funext fun n ↦ le_antisymm (hall n) (hz₁ n).1)
        have hn₀_comb := congrFun h0 n₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hn₀_comb
        nlinarith [mul_pos hu' hn₀, mul_nonneg hv (hz₂ n₀).1]
  · rintro z₁ ⟨hz₁, hz₁_ne⟩ z₂ ⟨hz₂, hz₂_ne⟩ u v hu hv huv
    have hz_comb : Optimization.IsUnitIntervalVec (u • z₁ + v • z₂) ∧ (u • z₁ + v • z₂) ≠ 0 := by
      refine ⟨fun n ↦ ⟨add_nonneg (mul_nonneg hu (hz₁ n).1) (mul_nonneg hv (hz₂ n).1), ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [(hz₁ n).2, (hz₂ n).2]
      · intro h0
        rcases eq_or_lt_of_le hu with rfl | hu'
        · rw [zero_add] at huv; subst huv
          simp only [zero_smul, zero_add, one_smul] at h0
          exact hz₂_ne h0
        · obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Fin N, 0 < z₁ n₀ := by
            by_contra hall; push Not at hall
            exact hz₁_ne (funext fun n ↦ le_antisymm (hall n) (hz₁ n).1)
          have hn₀_comb := congrFun h0 n₀
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hn₀_comb
          nlinarith [mul_pos hu' hn₀, mul_nonneg hv (hz₂ n₀).1]
    obtain ⟨ω₀, B₀, β₀, η₀, lam₀, π₀, hDual₀, -, -, -⟩ :=
      exists_lowerDual_slater μhat hSigma hκ₁ hκ₂ a
    have hbdd₁ := bddAbove_lowerDualObj_of_ne_zero μhat hSigma hκ₁ hκ₂ hγ a b hz₁ hz₁_ne
    have hbdd₂ := bddAbove_lowerDualObj_of_ne_zero μhat hSigma hκ₁ hκ₂ hγ a b hz₂ hz₂_ne
    rw [lowerDualVal_def]
    refine csSup_le ⟨_, ω₀, B₀, β₀, η₀, lam₀, π₀, hDual₀, rfl⟩ ?_
    rintro _ ⟨ω, B, β, η, lam, π, hDual, rfl⟩
    have haff : lowerDualObj γ b (u • z₁ + v • z₂) ω η π =
        u * lowerDualObj γ b z₁ ω η π + v * lowerDualObj γ b z₂ ω η π := by
      rw [lowerDualObj_def, lowerDualObj_def, lowerDualObj_def]
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib]
      have hs1 : (∑ n : Fin N, u * z₁ n * (ω n * ω n)) =
          u * ∑ n : Fin N, z₁ n * (ω n * ω n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hs2 : (∑ n : Fin N, v * z₂ n * (ω n * ω n)) =
          v * ∑ n : Fin N, z₂ n * (ω n * ω n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hs1, hs2]
      linear_combination (-(∑ ℓ : Fin L, η ℓ * b ℓ) + π) * huv.symm
    have hle₁ : lowerDualObj γ b z₁ ω η π ≤ lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z₁ := by
      rw [lowerDualVal_def]; exact le_csSup hbdd₁ ⟨ω, B, β, η, lam, π, hDual, rfl⟩
    have hle₂ : lowerDualObj γ b z₂ ω η π ≤ lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z₂ := by
      rw [lowerDualVal_def]; exact le_csSup hbdd₂ ⟨ω, B, β, η, lam, π, hDual, rfl⟩
    rw [haff]
    exact add_le_add (mul_le_mul_of_nonneg_left hle₁ hu) (mul_le_mul_of_nonneg_left hle₂ hv)

/-- Subgradient vector $g(z) = -\frac{\gamma}{2}(\omega^\star(z) \circ \omega^\star(z))$
(`\eqref{eq:subgradient}`, line 425). -/
@[expose] noncomputable def subgradient {N : ℕ} (γ : ℝ) (ω : Fin N → ℝ) : Fin N → ℝ :=
  -((γ / 2) • (ω * ω))

lemma subgradient_def {N : ℕ} (γ : ℝ) (ω : Fin N → ℝ) :
    subgradient γ ω = -((γ / 2) • (ω * ω)) := rfl

@[simp, grind =] lemma subgradient_apply {N : ℕ} (γ : ℝ) (ω : Fin N → ℝ) (n : Fin N) :
    subgradient γ ω n = -((γ / 2) * (ω n * ω n)) := rfl

/-- **Cutting-Plane Linear Underestimator (`\eqref{eq:cut}`, line 430)**: for any `zHat` with
an optimal dual solution `(ωStar, BStar, βStar, ηStar, lamStar, πStar)` and any
`z ∈ [0, 1]^N \ {0}`,
`lowerDualVal ... z ≥ lowerDualVal ... zHat + subgradient γ ωStar ⬝ᵥ (z - zHat)`. -/
theorem lowerDualVal_ge_add_subgradient {N L : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ)
    {zHat : Fin N → ℝ} {ωStar : Fin N → ℝ} {BStar : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {βStar : Fin L → Fin N → ℝ} {ηStar : Fin L → ℝ} {lamStar : Fin N → ℝ} {πStar : ℝ}
    (hDualOpt : IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ωStar BStar βStar ηStar lamStar πStar)
    (hValOpt : lowerDualObj γ b zHat ωStar ηStar πStar =
      lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b zHat)
    {z : Fin N → ℝ} (hz : Optimization.IsUnitIntervalVec z) (hz_ne : z ≠ 0) :
    lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b zHat + subgradient γ ωStar ⬝ᵥ (z - zHat) ≤
      lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z := by
  have hbdd := bddAbove_lowerDualObj_of_ne_zero μhat hSigma hκ₁ hκ₂ hγ a b hz hz_ne
  have hle : lowerDualObj γ b z ωStar ηStar πStar ≤ lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z := by
    rw [lowerDualVal_def]
    exact le_csSup hbdd ⟨ωStar, BStar, βStar, ηStar, lamStar, πStar, hDualOpt, rfl⟩
  have hlin : lowerDualObj γ b z ωStar ηStar πStar =
      lowerDualObj γ b zHat ωStar ηStar πStar + subgradient γ ωStar ⬝ᵥ (z - zHat) := by
    rw [lowerDualObj_def, lowerDualObj_def, subgradient_def]
    simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.mul_sum]
    have hsum : ∑ n : Fin N, -(γ / 2 * (ωStar n * ωStar n)) * (z n - zHat n) =
        -(∑ n : Fin N, γ / 2 * (z n * (ωStar n * ωStar n))) +
          ∑ n : Fin N, γ / 2 * (zHat n * (ωStar n * ωStar n)) := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    linarith [hsum]
  linarith

/-- **Unboundedness of Dual Lower-Level Problem at `z = 0 ∈ [0, 1]^N`**: when `1 ≤ N` and
`z = 0`, the feasible objective set of `\eqref{prob:lower_dual}` is unbounded above because
`π` and `ω` can be increased together without bound while keeping `z ⬝ᵥ (ω * ω) = 0`. -/
theorem not_bddAbove_lowerDualObj_zero {N L : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (a b : Fin L → ℝ) :
    ¬ BddAbove {v : ℝ | ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
      (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
        v = lowerDualObj γ b (0 : Fin N → ℝ) ω η π} := by
  rintro ⟨M, hM⟩
  obtain ⟨ω₀, B₀, β₀, η₀, lam₀, π₀, hDual₀, -, -, -⟩ :=
    exists_lowerDual_slater μhat hSigma hκ₁ hκ₂ a
  rcases isLowerDualFeasible_iff.mp hDual₀ with ⟨hBsymm, hω₀, hBeq, hβeq, hηeq, hLMI_B, hLMI_Sig⟩
  let t : ℝ := max 0 (M + (∑ ℓ : Fin L, η₀ ℓ * b ℓ) - π₀ + 1)
  have ht : 0 ≤ t := le_max_left _ _
  let ω' : Fin N → ℝ := fun n ↦ ω₀ n + t
  let π' : ℝ := π₀ + t
  have hDual' : IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω' B₀ β₀ η₀ lam₀ π' := by
    refine isLowerDualFeasible_iff.mpr ⟨hBsymm, fun n ↦ ?_, hBeq, hβeq, hηeq, hLMI_B, hLMI_Sig⟩
    dsimp [ω', π']
    linarith [hω₀ n]
  have hle := hM ⟨ω', B₀, β₀, η₀, lam₀, π', hDual', rfl⟩
  rw [lowerDualObj_def] at hle
  simp only [zero_dotProduct, mul_zero, neg_zero, zero_sub] at hle
  have ht_ge : M + (∑ ℓ : Fin L, η₀ ℓ * b ℓ) - π₀ + 1 ≤ t := le_max_right _ _
  dsimp [π'] at hle
  linarith

end ConvexityAndSubgradient

end Papers.arxiv_2112_12454

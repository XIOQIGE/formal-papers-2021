module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sribalaji C. Anand, André M. H. Teixeira,
   "Stealthy Cyber-Attack Design Using Dynamic Programming", arXiv:2109.02954 (v1),
   https://arxiv.org/abs/2109.02954, DOI: https://doi.org/10.1109/CDC45484.2021.9683451.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02954.Defs
public import PaperLib.Optimization.Conic.YakubovichSLemma
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Attack Impact Assessment, S-Lemma Strong Duality, and Kernel Boundedness

Formalizes Section III (`3_Framework_impact.tex`) and the Appendix proof of Theorem 3.1
(`proof.tex:1-70`) of Sribalaji C. Anand and André M. H. Teixeira, *Stealthy Cyber-Attack Design
Using Dynamic Programming* (`arXiv:2109.02954v1`):

1. **Lemma A.1 (``, `proof.tex:3-5`, Yakubovich 1997 Theorem 2)**:
   Inhomogeneous Yakubovich $\mathcal{S}$-lemma on canonical `Matrix.inhomogQuad` with strict
   Slater feasibility $\exists \bar{x},\; q_a(\bar{x}) > 0$ and nonnegative multiplier
   $\gamma \ge 0$ (`yakubovich_s_lemma_iff`), together with explicit `Fin 2` counterexamples
   demonstrating that weak Slater feasibility $\exists \bar{x},\; q_a(\bar{x}) \ge 0$ (as printed
   in Lemma A.1) is insufficient both for $\gamma \ge 0$ and for unconstrained $\gamma \in
   \mathbb{R}$ (`s_lemma_weak_slater_counterexample`).
2. **Appendix Proof of Theorem 3.1 (`proof.tex:6-70`)**:
   - The constraint and objective quadratic functions
     $q_a(\mathbf{a}) = 1 - \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a}$
     (`oogConstraintQuad`) and
     $q_b(\mathbf{a}) = -\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} - t$
     (`oogObjectiveQuad`), and the strict Slater witness $q_a(0) = 1 > 0$.
   - The hypograph and implication reformulations (`\eqref{inter_2}`, `\eqref{s5}`,
     `\eqref{duality_proof_ref_1}`): `oog_hypograph_implication_iff`.
   - The $\mathcal{S}$-lemma epigraph reformulation (`\eqref{f1}`):
     `oog_s_lemma_reformulation_iff`.
   - The inner minimization dichotomy for
     $\kappa(\gamma) = \inf_{\mathbf{a}} \{ -\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a}
     - \gamma + \gamma \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a} \}$
     (`\eqref{duality_proof_ref_2}`): $\kappa(\gamma) = -\gamma$ attained at $\mathbf{a} = 0$
     when $\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$
     (`isLeast_range_oogLagrangian_iff_posSemidef`, `sInf_range_oogLagrangian_of_posSemidef`), and
     unbounded below (`¬ BddBelow`) otherwise
     (`not_bddBelow_range_oogLagrangian_of_not_posSemidef`).
3. **Theorem 3.1 (``, `3_Framework_impact.tex:11-19`)**:
   Zero-duality-gap equivalence between the nonconvex primal stealthy attack problem
   `\eqref{opti_oog_primal}` / `\eqref{oog_toep}` and the convex dual SDP `\eqref{opti_oog_dual}`
   (`oogDualFeasibleSet_eq_upperBounds_primal`, `thm_OOG_strong_duality`,
   `thm_OOG_isLeast_dual`, `thm_OOG_isLUB_primal`, `thm_OOG_unbounded_iff`,
   `thm_OOG_closedLoop_strong_duality`, `thm_OOG_closedLoop_isLUB_and_isLeast`), together with
   redundancy of $\gamma \ge 0$ when $\mathcal{T}_r \ne 0$ and necessity when $\mathcal{T}_p = 0$
   and $\mathcal{T}_r = 0$.
4. **Lemma 3.2 (``, `3_Framework_impact.tex:25-30`)**:
   Necessary and sufficient condition for boundedness of the primal/dual attack impact problem via
   Moore–Penrose pseudoinverse factorization $\mathcal{T}_p = \mathcal{T}_p \mathcal{T}_r^+
   \mathcal{T}_r$ (`ker_mulVecLin_le_iff_eq_mul_pinv_mul`, `lemma_bound_T_iff`,
   `lemma_bound_T_bddAbove_iff`).

## Main declarations

- `Papers.arxiv_2109_02954.yakubovich_s_lemma_iff`
- `Papers.arxiv_2109_02954.s_lemma_weak_slater_counterexample`
- `Papers.arxiv_2109_02954.oogConstraintQuad`, `Papers.arxiv_2109_02954.oogObjectiveQuad`,
  `Papers.arxiv_2109_02954.oogLagrangian`
- `Papers.arxiv_2109_02954.oog_hypograph_implication_iff`,
  `Papers.arxiv_2109_02954.oog_s_lemma_reformulation_iff`,
  `Papers.arxiv_2109_02954.isLeast_range_oogLagrangian_iff_posSemidef`,
  `Papers.arxiv_2109_02954.not_bddBelow_range_oogLagrangian_of_not_posSemidef`
- `Papers.arxiv_2109_02954.mem_oogDualFeasibleSet_iff_forall_primal_le`,
  `Papers.arxiv_2109_02954.oogDualFeasibleSet_eq_upperBounds_primal`,
  `Papers.arxiv_2109_02954.thm_OOG_strong_duality`,
  `Papers.arxiv_2109_02954.thm_OOG_isLeast_dual`,
  `Papers.arxiv_2109_02954.thm_OOG_isLUB_primal`,
  `Papers.arxiv_2109_02954.thm_OOG_unbounded_iff`,
  `Papers.arxiv_2109_02954.thm_OOG_closedLoop_strong_duality`,
  `Papers.arxiv_2109_02954.thm_OOG_closedLoop_isLUB_and_isLeast`
- `Papers.arxiv_2109_02954.ker_mulVecLin_le_iff_eq_mul_pinv_mul`,
  `Papers.arxiv_2109_02954.lemma_bound_T_iff`,
  `Papers.arxiv_2109_02954.lemma_bound_T_bddAbove_iff`

## Source correspondence

- Lemma A.1 (``, `proof.tex:3-5`): `yakubovich_s_lemma_iff`,
  `s_lemma_weak_slater_counterexample`.
- Proof of Theorem 3.1 (`\eqref{inter_2}`, `\eqref{s5}`, `\eqref{duality_proof_ref_1}`,
  `\eqref{f1}`, `\eqref{duality_proof_ref_2}`, `proof.tex:6-70`): `oogConstraintQuad`,
  `oogObjectiveQuad`, `oogLagrangian`, `oogConstraintQuad_zero_pos`,
  `oog_hypograph_implication_iff`, `oog_s_lemma_reformulation_iff`,
  `isLeast_range_oogLagrangian_iff_posSemidef`,
  `not_bddBelow_range_oogLagrangian_of_not_posSemidef`.
- Theorem 3.1 (``, `3_Framework_impact.tex:11-19`):
  `mem_oogDualFeasibleSet_iff_forall_primal_le`, `oogDualFeasibleSet_eq_upperBounds_primal`,
  `thm_OOG_strong_duality`, `thm_OOG_isLeast_dual`, `thm_OOG_isLUB_primal`,
  `thm_OOG_unbounded_iff`, `thm_OOG_closedLoop_strong_duality`,
  `thm_OOG_closedLoop_isLUB_and_isLeast`.
- Lemma 3.2 (``, `3_Framework_impact.tex:25-30`):
  `ker_mulVecLin_le_iff_eq_mul_pinv_mul`, `lemma_bound_T_iff`, `lemma_bound_T_bddAbove_iff`.

## Formalization Notes

- In Lemma A.1 (``, `proof.tex:3-5`), the printed Slater hypothesis states weak
  inequality $\exists \bar{x},\; q_a(\bar{x}) \ge 0$ and omits the nonnegativity condition
  $\gamma \ge 0$ on the multiplier. Under weak inequality $q_a(\bar{x}) \ge 0$, the implication
  $(\forall x,\; q_a(x) \ge 0 \to q_b(x) \ge 0) \implies \exists \gamma,\; \forall x,\; q_b(x)
  \ge \gamma q_a(x)$ fails (`s_lemma_weak_slater_counterexample`), and without $\gamma \ge 0$ the
  converse direction $(\exists \gamma,\; \forall x,\; q_b(x) \ge \gamma q_a(x)) \implies
  (\forall x,\; q_a(x) \ge 0 \to q_b(x) \ge 0)$ also fails whenever $\gamma < 0$. The cited theorem
  (Yakubovich 1997, Theorem 2) requires strict Slater feasibility $\exists \bar{x},\; q_a(\bar{x})
  > 0$ and $\gamma \ge 0$ (`yakubovich_s_lemma_iff`); in the application to Theorem 3.1,
  $q_a(\mathbf{a}) = 1 - \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a}$ automatically
  satisfies strict Slater feasibility at $\bar{\mathbf{a}} = 0$ with $q_a(0) = 1 > 0$
  (`oogConstraintQuad_zero_pos`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

/-! ### Appendix Lemma A.1: Inhomogeneous Yakubovich $\mathcal{S}$-Lemma and Slater Sharpness -/

section YakubovichSLemma

variable {β : Type*} [Fintype β]

/-- **Lemma A.1 (``, `proof.tex:3-5`, Yakubovich 1997 Theorem 2)**:
for symmetric matrices $Q_a, Q_b$, linear vectors $b_a, b_b$, and scalars $c_a, c_b$ satisfying
strict Slater feasibility $\exists x_0,\; 0 < q_a(x_0)$, the quadratic implication
$\forall x,\; 0 \le q_a(x) \to 0 \le q_b(x)$ holds if and only if there exists a nonnegative
multiplier $\gamma \ge 0$ such that $\gamma q_a(x) \le q_b(x)$ for all $x$. -/
theorem yakubovich_s_lemma_iff
    {Qa Qb : Matrix β β ℝ} (hQa : Qa.IsSymm) (hQb : Qb.IsSymm)
    {ba bb : β → ℝ} {ca cb : ℝ}
    (hSlater : ∃ x₀ : β → ℝ, 0 < inhomogQuad Qa ba ca x₀) :
    (∀ x : β → ℝ, 0 ≤ inhomogQuad Qa ba ca x → 0 ≤ inhomogQuad Qb bb cb x) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧
        ∀ x : β → ℝ, γ * inhomogQuad Qa ba ca x ≤ inhomogQuad Qb bb cb x := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  have hSlater_neg : ∃ x₀ : β → ℝ, inhomogQuad (-Qa) (-ba) (-ca) x₀ < 0 := by
    refine ⟨x₀, ?_⟩
    rw [inhomogQuad_neg]
    linarith
  have hiff := sLemma_inhomog_iff (a := -bb) (b := -ba) (α := -cb) (β := -ca)
    hQb.neg hQa.neg hSlater_neg
  have hlhs :
      (∀ x : β → ℝ, 0 ≤ inhomogQuad Qa ba ca x → 0 ≤ inhomogQuad Qb bb cb x) ↔
        (∀ x : β → ℝ,
          inhomogQuad (-Qa) (-ba) (-ca) x ≤ 0 → inhomogQuad (-Qb) (-bb) (-cb) x ≤ 0) := by
    refine forall_congr' fun x ↦ ?_
    rw [inhomogQuad_neg, inhomogQuad_neg, neg_nonpos, neg_nonpos]
  rw [hlhs, hiff]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [inhomogQuad_neg, inhomogQuad_neg]
  constructor <;> intro h <;> linarith

/-- **Weak-Slater counterexample to Lemma A.1 as printed (`proof.tex:3-5`)**:
for $q_a(x) = -x_0^2 - x_1^2$ and $q_b(x) = -x_0$ on `Fin 2 → ℝ`, weak Slater feasibility holds at
$\bar{x} = 0$ ($q_a(0) = 0 \ge 0$) and the implication $\forall x,\; 0 \le q_a(x) \to 0 \le
q_b(x)$ holds, yet there exists no multiplier $\gamma \in \mathbb{R}$ (and in particular no
$\gamma \ge 0$) satisfying $\forall x,\; \gamma q_a(x) \le q_b(x)$. -/
theorem s_lemma_weak_slater_counterexample :
    ∃ (Qa Qb : Matrix (Fin 2) (Fin 2) ℝ) (ba bb : Fin 2 → ℝ) (ca cb : ℝ),
      Qa.IsSymm ∧ Qb.IsSymm ∧
      (∃ x₀ : Fin 2 → ℝ, 0 ≤ inhomogQuad Qa ba ca x₀) ∧
      (¬ ∃ x₀ : Fin 2 → ℝ, 0 < inhomogQuad Qa ba ca x₀) ∧
      (∀ x : Fin 2 → ℝ, 0 ≤ inhomogQuad Qa ba ca x → 0 ≤ inhomogQuad Qb bb cb x) ∧
      (¬ ∃ γ : ℝ, ∀ x : Fin 2 → ℝ, γ * inhomogQuad Qa ba ca x ≤ inhomogQuad Qb bb cb x) ∧
      (¬ ∃ γ : ℝ, 0 ≤ γ ∧
        ∀ x : Fin 2 → ℝ, γ * inhomogQuad Qa ba ca x ≤ inhomogQuad Qb bb cb x) := by
  let Qa : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Qb : Matrix (Fin 2) (Fin 2) ℝ := 0
  let ba : Fin 2 → ℝ := 0
  let bb : Fin 2 → ℝ := ![-1 / 2, 0]
  let ca : ℝ := 0
  let cb : ℝ := 0
  have hQa : Qa.IsSymm := isSymm_one.neg
  have hQb : Qb.IsSymm := isSymm_zero
  have hQuadA : ∀ x : Fin 2 → ℝ, inhomogQuad Qa ba ca x = -(x 0 ^ 2 + x 1 ^ 2) := fun x ↦ by
    simp [inhomogQuad_apply, Qa, ba, ca, neg_mulVec, one_mulVec, dotProduct, Fin.sum_univ_two, sq]
  have hQuadB : ∀ x : Fin 2 → ℝ, inhomogQuad Qb bb cb x = -x 0 := fun x ↦ by
    simp [inhomogQuad_apply, Qb, bb, cb, dotProduct, Fin.sum_univ_two]
    ring
  have hNoGamma :
      ¬ ∃ γ : ℝ, ∀ x : Fin 2 → ℝ, γ * inhomogQuad Qa ba ca x ≤ inhomogQuad Qb bb cb x := by
    rintro ⟨γ, hle⟩
    have h1 := hle ![1, 0]
    rw [hQuadA, hQuadB] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hγ_ge : 1 ≤ γ := by linarith
    have h2γ_pos : 0 < 2 * γ := by linarith
    have h2γ_ne : 2 * γ ≠ 0 := ne_of_gt h2γ_pos
    have h2 := hle ![(2 * γ)⁻¹, 0]
    rw [hQuadA, hQuadB] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h2
    have hmul : (2 * γ) ^ 2 * (γ * -((2 * γ)⁻¹ ^ 2)) ≤ (2 * γ) ^ 2 * (-(2 * γ)⁻¹) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * γ))
    have hrhs : (2 * γ) ^ 2 * (-(2 * γ)⁻¹) = -(2 * γ) := by
      calc (2 * γ) ^ 2 * (-(2 * γ)⁻¹)
          = -(2 * γ) * ((2 * γ) * (2 * γ)⁻¹) := by ring
        _ = -(2 * γ) * 1 := by rw [mul_inv_cancel₀ h2γ_ne]
        _ = -(2 * γ) := mul_one _
    have hlhs : (2 * γ) ^ 2 * (γ * -((2 * γ)⁻¹ ^ 2)) = -γ := by
      calc (2 * γ) ^ 2 * (γ * -((2 * γ)⁻¹ ^ 2))
          = -γ * ((2 * γ) * (2 * γ)⁻¹) ^ 2 := by ring
        _ = -γ * 1 ^ 2 := by rw [mul_inv_cancel₀ h2γ_ne]
        _ = -γ := by ring
    rw [hlhs, hrhs] at hmul
    linarith
  refine ⟨Qa, Qb, ba, bb, ca, cb, hQa, hQb, ⟨0, by simp [ca]⟩, ?_, ?_, hNoGamma, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    rw [hQuadA] at hx₀
    linarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1)]
  · intro x hx
    rw [hQuadA] at hx
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    rw [hQuadB, hx0, neg_zero]
  · rintro ⟨γ, _, hle⟩
    exact hNoGamma ⟨γ, hle⟩

end YakubovichSLemma

/-! ### Appendix Proof Steps of Theorem 3.1 (``, `proof.tex:6-70`) -/

section Theorem31AppendixSteps

variable {αp αr β : Type*} [Fintype αp] [Fintype αr]

private lemma isSymm_transpose_mul_self (𝒯 : Matrix αr β ℝ) :
    (𝒯ᵀ * 𝒯).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma isSymm_dualMatrix (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).IsSymm :=
  ((isSymm_transpose_mul_self 𝒯r).smul γ).sub (isSymm_transpose_mul_self 𝒯p)

variable [Fintype β]

private lemma dotProduct_transpose_mul_self_mulVec (𝒯 : Matrix αr β ℝ) (a : β → ℝ) :
    a ⬝ᵥ (𝒯ᵀ * 𝒯) *ᵥ a = (𝒯 *ᵥ a) ⬝ᵥ (𝒯 *ᵥ a) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

private lemma dotProduct_transpose_mul_self_mulVec_nonneg (𝒯 : Matrix αr β ℝ) (a : β → ℝ) :
    0 ≤ a ⬝ᵥ (𝒯ᵀ * 𝒯) *ᵥ a := by
  rw [dotProduct_transpose_mul_self_mulVec]
  exact dotProduct_self_star_nonneg (𝒯 *ᵥ a)

/-- Constraint quadratic function
$q_a(\mathbf{a}) = 1 - \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a}$ from the Appendix
proof of Theorem 3.1 (`proof.tex:30`). -/
def oogConstraintQuad (𝒯r : Matrix αr β ℝ) (a : β → ℝ) : ℝ :=
  1 - a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a

theorem oogConstraintQuad_def (𝒯r : Matrix αr β ℝ) :
    oogConstraintQuad 𝒯r = fun a ↦ 1 - a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a := by rfl

@[simp, grind =]
lemma oogConstraintQuad_apply (𝒯r : Matrix αr β ℝ) (a : β → ℝ) :
    oogConstraintQuad 𝒯r a = 1 - a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a := by rfl

/-- Objective hypograph quadratic function
$q_b(\mathbf{a}) = -\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} - t$ from the Appendix
proof of Theorem 3.1 (`proof.tex:30`). -/
def oogObjectiveQuad (𝒯p : Matrix αp β ℝ) (t : ℝ) (a : β → ℝ) : ℝ :=
  -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - t

theorem oogObjectiveQuad_def (𝒯p : Matrix αp β ℝ) (t : ℝ) :
    oogObjectiveQuad 𝒯p t = fun a ↦ -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - t := by rfl

@[simp, grind =]
lemma oogObjectiveQuad_apply (𝒯p : Matrix αp β ℝ) (t : ℝ) (a : β → ℝ) :
    oogObjectiveQuad 𝒯p t a = -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - t := by rfl

/-- Representation of `oogConstraintQuad` as a canonical `Matrix.inhomogQuad`. -/
theorem oogConstraintQuad_eq_inhomogQuad (𝒯r : Matrix αr β ℝ) (a : β → ℝ) :
    oogConstraintQuad 𝒯r a = inhomogQuad (-(𝒯rᵀ * 𝒯r)) 0 1 a := by
  simp [oogConstraintQuad, inhomogQuad_apply, neg_mulVec, dotProduct_neg]
  ring

/-- Representation of `oogObjectiveQuad` as a canonical `Matrix.inhomogQuad`. -/
theorem oogObjectiveQuad_eq_inhomogQuad (𝒯p : Matrix αp β ℝ) (t : ℝ) (a : β → ℝ) :
    oogObjectiveQuad 𝒯p t a = inhomogQuad (-(𝒯pᵀ * 𝒯p)) 0 (-t) a := by
  simp [oogObjectiveQuad, inhomogQuad_apply, neg_mulVec, dotProduct_neg]
  ring

/-- Strict Slater witness at $\bar{\mathbf{a}} = 0$: $q_a(0) = 1$. -/
theorem oogConstraintQuad_zero (𝒯r : Matrix αr β ℝ) :
    oogConstraintQuad 𝒯r 0 = 1 := by
  simp [oogConstraintQuad]

/-- Strict Slater feasibility $0 < q_a(0)$ for `oogConstraintQuad` (`proof.tex:30`). -/
theorem oogConstraintQuad_zero_pos (𝒯r : Matrix αr β ℝ) :
    0 < oogConstraintQuad 𝒯r 0 := by
  simp

/-- Existence of a strict Slater point $\exists \bar{\mathbf{a}},\; 0 < q_a(\bar{\mathbf{a}})$
for `oogConstraintQuad`. -/
theorem exists_oogConstraintQuad_pos (𝒯r : Matrix αr β ℝ) :
    ∃ a₀ : β → ℝ, 0 < oogConstraintQuad 𝒯r a₀ :=
  ⟨0, oogConstraintQuad_zero_pos 𝒯r⟩

/-- Nonnegativity $0 \le q_a(\mathbf{a})$ characterizes membership in `oogPrimalFeasibleSet 𝒯r`. -/
theorem oogConstraintQuad_nonneg_iff_mem_oogPrimalFeasibleSet
    {𝒯r : Matrix αr β ℝ} {a : β → ℝ} :
    0 ≤ oogConstraintQuad 𝒯r a ↔ a ∈ oogPrimalFeasibleSet 𝒯r := by
  rw [oogConstraintQuad_apply, mem_oogPrimalFeasibleSet_iff, sub_nonneg]

/-- Nonnegativity $0 \le q_b(\mathbf{a})$ is equivalent to
$\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} \le -t$ (`\eqref{s5}` and
`\eqref{duality_proof_ref_1}`). -/
theorem oogObjectiveQuad_nonneg_iff {𝒯p : Matrix αp β ℝ} {t : ℝ} {a : β → ℝ} :
    0 ≤ oogObjectiveQuad 𝒯p t a ↔ a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a ≤ -t := by
  rw [oogObjectiveQuad_apply]
  constructor <;> intro h <;> linarith

/-- **Hypograph / implication reformulation (`\eqref{inter_2}`, `\eqref{s5}`,
`\eqref{duality_proof_ref_1}`, `proof.tex:8-28`)**: for any $t \in \mathbb{R}$,
$-\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} \ge t$ whenever
$\mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a} \le 1$ is equivalent to the quadratic
implication $\forall \mathbf{a},\; 0 \le q_a(\mathbf{a}) \to 0 \le q_b(\mathbf{a})$. -/
theorem oog_hypograph_implication_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (t : ℝ) :
    (∀ a ∈ oogPrimalFeasibleSet 𝒯r, a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a ≤ -t) ↔
      (∀ a : β → ℝ, 0 ≤ oogConstraintQuad 𝒯r a → 0 ≤ oogObjectiveQuad 𝒯p t a) := by
  refine forall_congr' fun a ↦ ?_
  rw [oogConstraintQuad_nonneg_iff_mem_oogPrimalFeasibleSet, oogObjectiveQuad_nonneg_iff]

/-- **$\mathcal{S}$-lemma epigraph reformulation (`\eqref{f1}`, `proof.tex:30-44`)**:
by Lemma A.1 (`yakubovich_s_lemma_iff`) with strict Slater point $\bar{\mathbf{a}} = 0$, the
implication $\forall \mathbf{a},\; 0 \le q_a(\mathbf{a}) \to 0 \le q_b(\mathbf{a})$ holds if and
only if there exists $\gamma \ge 0$ such that
$t \le -\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} - \gamma +
\gamma \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a}$ for all $\mathbf{a}$. -/
theorem oog_s_lemma_reformulation_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (t : ℝ) :
    (∀ a : β → ℝ, 0 ≤ oogConstraintQuad 𝒯r a → 0 ≤ oogObjectiveQuad 𝒯p t a) ↔
      ∃ γ : ℝ, 0 ≤ γ ∧
        ∀ a : β → ℝ,
          t ≤ -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - γ + γ * (a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a) := by
  have hSlater : ∃ a₀ : β → ℝ, 0 < inhomogQuad (-(𝒯rᵀ * 𝒯r)) 0 1 a₀ := by
    refine ⟨0, ?_⟩
    rw [← oogConstraintQuad_eq_inhomogQuad]
    exact oogConstraintQuad_zero_pos 𝒯r
  have hS := yakubovich_s_lemma_iff (Qb := -(𝒯pᵀ * 𝒯p)) (bb := 0) (cb := -t)
    (isSymm_transpose_mul_self 𝒯r).neg (isSymm_transpose_mul_self 𝒯p).neg hSlater
  simp only [← oogConstraintQuad_eq_inhomogQuad, ← oogObjectiveQuad_eq_inhomogQuad] at hS
  rw [hS]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  rw [oogConstraintQuad_apply, oogObjectiveQuad_apply]
  constructor <;> intro h <;> linarith

/-- Inner minimization objective
$\mathbf{a} \mapsto -\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} - \gamma +
\gamma \mathbf{a}^T \mathcal{T}_r^T \mathcal{T}_r \mathbf{a}$ defining $\kappa(\gamma)$ in
`\eqref{duality_proof_ref_2}` (`proof.tex:47-60`). -/
def oogLagrangian (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) (a : β → ℝ) : ℝ :=
  -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - γ + γ * (a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a)

theorem oogLagrangian_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    oogLagrangian 𝒯p 𝒯r γ =
      fun a ↦ -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - γ + γ * (a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a) := by rfl

@[simp, grind =]
lemma oogLagrangian_apply (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) (a : β → ℝ) :
    oogLagrangian 𝒯p 𝒯r γ a =
      -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - γ + γ * (a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a) := by rfl

/-- Decomposition of `oogLagrangian` into $-\gamma$ plus the quadratic form of
$\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p$. -/
theorem oogLagrangian_eq_neg_add_quad
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) (a : β → ℝ) :
    oogLagrangian 𝒯p 𝒯r γ a = -γ + a ⬝ᵥ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a := by
  simp only [oogLagrangian_apply, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  ring

theorem oogLagrangian_zero (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    oogLagrangian 𝒯p 𝒯r γ 0 = -γ := by
  simp [oogLagrangian]

/-- Characterization of `(γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef` via nonnegativity of its
quadratic form (`proof.tex:54-60`). -/
theorem posSemidef_dualMatrix_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef ↔
      ∀ a : β → ℝ, 0 ≤ a ⬝ᵥ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp [IsHermitian, (isSymm_dualMatrix 𝒯p 𝒯r γ).eq]

/-- **Inner minimization PSD branch (`\eqref{duality_proof_ref_2}`, `proof.tex:53-60`)**:
$-\gamma$ is a lower bound of `oogLagrangian 𝒯p 𝒯r γ` if and only if
$\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$. -/
theorem neg_le_oogLagrangian_iff_posSemidef
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    (∀ a : β → ℝ, -γ ≤ -(a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) - γ + γ * (a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a)) ↔
      (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef := by
  rw [posSemidef_dualMatrix_iff]
  refine forall_congr' fun a ↦ ?_
  have hEq := oogLagrangian_eq_neg_add_quad 𝒯p 𝒯r γ a
  rw [oogLagrangian_apply] at hEq
  rw [hEq, le_add_iff_nonneg_right]

/-- **Inner minimum attainment (`\eqref{duality_proof_ref_2}`, `proof.tex:53-60`)**:
$\kappa(\gamma) = -\gamma$ is the minimum (`IsLeast`) of the range of `oogLagrangian 𝒯p 𝒯r γ` if
and only if $\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$. -/
theorem isLeast_range_oogLagrangian_iff_posSemidef
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    IsLeast (Set.range (oogLagrangian 𝒯p 𝒯r γ)) (-γ) ↔
      (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef := by
  rw [IsLeast, Set.mem_range, mem_lowerBounds]
  have h0 : ∃ a : β → ℝ, oogLagrangian 𝒯p 𝒯r γ a = -γ := ⟨0, oogLagrangian_zero 𝒯p 𝒯r γ⟩
  rw [and_iff_right h0, Set.forall_mem_range]
  exact neg_le_oogLagrangian_iff_posSemidef 𝒯p 𝒯r γ

/-- When $\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$, the
infimum $\kappa(\gamma) = \inf_{\mathbf{a}} \mathrm{oogLagrangian}\; \mathcal{T}_p\;
\mathcal{T}_r\; \gamma\; \mathbf{a}$ equals $-\gamma$ (`proof.tex:55-57`). -/
theorem sInf_range_oogLagrangian_of_posSemidef
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {γ : ℝ}
    (h : (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef) :
    sInf (Set.range (oogLagrangian 𝒯p 𝒯r γ)) = -γ :=
  ((isLeast_range_oogLagrangian_iff_posSemidef 𝒯p 𝒯r γ).mpr h).csInf_eq

/-- **Inner minimization unbounded branch (`\eqref{duality_proof_ref_2}`, `proof.tex:58-60`)**:
if $\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p$ is not positive
semidefinite, then `oogLagrangian 𝒯p 𝒯r γ` takes values strictly below any real bound $M$ (so
$\kappa(\gamma) = -\infty$). -/
theorem exists_oogLagrangian_lt_of_not_posSemidef
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {γ : ℝ}
    (h : ¬ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef) (M : ℝ) :
    ∃ a : β → ℝ, oogLagrangian 𝒯p 𝒯r γ a < M := by
  rw [posSemidef_dualMatrix_iff] at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  let q : ℝ := a ⬝ᵥ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a
  have hq_neg : q < 0 := ha
  let s : ℝ := |M + γ| / (-q) + 1
  have hdiv_nonneg : 0 ≤ |M + γ| / (-q) := div_nonneg (abs_nonneg _) (by linarith)
  have hs_ge_one : 1 ≤ s := by
    change 1 ≤ |M + γ| / (-q) + 1
    linarith
  refine ⟨s • a, ?_⟩
  rw [oogLagrangian_eq_neg_add_quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  have hquad : s * (s * q) = s ^ 2 * q := by ring
  rw [hquad]
  have hs_le_sq : s ≤ s ^ 2 := by nlinarith
  have hsq_q_le : s ^ 2 * q ≤ s * q := mul_le_mul_of_nonpos_right hs_le_sq (le_of_lt hq_neg)
  have hsq_lt : s * q < -|M + γ| := by
    have hmul : s * (-q) > |M + γ| := by
      dsimp [s]
      rw [add_mul, div_mul_cancel₀ _ (by linarith), one_mul]
      linarith
    linarith
  have habs : -(M + γ) ≤ |M + γ| := neg_le_abs (M + γ)
  linarith

/-- **Inner minimization unboundedness (`\eqref{duality_proof_ref_2}`, `proof.tex:58-60`)**:
when $\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p$ is not positive
semidefinite, the range of `oogLagrangian 𝒯p 𝒯r γ` is not bounded below. -/
theorem not_bddBelow_range_oogLagrangian_of_not_posSemidef
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {γ : ℝ}
    (h : ¬ (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef) :
    ¬ BddBelow (Set.range (oogLagrangian 𝒯p 𝒯r γ)) := by
  rintro ⟨M, hM⟩
  obtain ⟨a, ha⟩ := exists_oogLagrangian_lt_of_not_posSemidef h M
  have hle : M ≤ oogLagrangian 𝒯p 𝒯r γ a := hM (Set.mem_range_self a)
  linarith

/-- The range of `oogLagrangian 𝒯p 𝒯r γ` is bounded below if and only if
$\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$, in which case
$t$ is a lower bound of `oogLagrangian 𝒯p 𝒯r γ` if and only if $t \le -\gamma$. -/
theorem forall_le_oogLagrangian_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (t γ : ℝ) :
    (∀ a : β → ℝ, t ≤ oogLagrangian 𝒯p 𝒯r γ a) ↔
      (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef ∧ t ≤ -γ := by
  constructor
  · intro h
    have hbdd : BddBelow (Set.range (oogLagrangian 𝒯p 𝒯r γ)) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact h a
    have hPSD : (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef := by
      by_contra hnot
      exact not_bddBelow_range_oogLagrangian_of_not_posSemidef hnot hbdd
    have ht : t ≤ -γ := by simpa using h 0
    exact ⟨hPSD, ht⟩
  · rintro ⟨hPSD, ht⟩ a
    have hmin := (neg_le_oogLagrangian_iff_posSemidef 𝒯p 𝒯r γ).mpr hPSD a
    rw [← oogLagrangian_apply] at hmin
    linarith

end Theorem31AppendixSteps

/-! ### Section III: Theorem 3.1 (Convex Dual SDP and Zero Duality Gap) -/

section Theorem31StrongDuality

variable {αp αr β : Type*} [Fintype αp] [Fintype αr]

/-- Monotonicity of `oogDualFeasibleSet`: if $\gamma \in \mathrm{oogDualFeasibleSet}\;
\mathcal{T}_p\; \mathcal{T}_r$ and $\gamma \le \gamma'$, then
$\gamma' \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$. -/
theorem mem_oogDualFeasibleSet_of_le [Finite β]
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {γ γ' : ℝ}
    (hγ : γ ∈ oogDualFeasibleSet 𝒯p 𝒯r) (hle : γ ≤ γ') :
    γ' ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
  cases nonempty_fintype β
  rw [mem_oogDualFeasibleSet_iff] at hγ ⊢
  obtain ⟨hγ0, hPSD⟩ := hγ
  refine ⟨le_trans hγ0 hle, ?_⟩
  rw [posSemidef_dualMatrix_iff] at hPSD ⊢
  intro a
  have ha := hPSD a
  have hTr : 0 ≤ a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a := dotProduct_transpose_mul_self_mulVec_nonneg 𝒯r a
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at ha ⊢
  nlinarith

variable [Fintype β]

/-- **Pointwise primal upper-bound characterization of `oogDualFeasibleSet` (`proof.tex:6-69`)**:
$\gamma \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$ if and only if
$\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} \le \gamma$ for every feasible attack
$\mathbf{a} \in \mathrm{oogPrimalFeasibleSet}\; \mathcal{T}_r$. -/
theorem mem_oogDualFeasibleSet_iff_forall_primal_le
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (γ : ℝ) :
    γ ∈ oogDualFeasibleSet 𝒯p 𝒯r ↔
      ∀ a ∈ oogPrimalFeasibleSet 𝒯r, a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a ≤ γ := by
  have h1 := oog_hypograph_implication_iff 𝒯p 𝒯r (-γ)
  rw [neg_neg] at h1
  rw [h1, oog_s_lemma_reformulation_iff]
  constructor
  · intro hγ
    obtain ⟨hγ0, hPSD⟩ := mem_oogDualFeasibleSet_iff.mp hγ
    refine ⟨γ, hγ0, ?_⟩
    exact (forall_le_oogLagrangian_iff 𝒯p 𝒯r (-γ) γ).mpr ⟨hPSD, le_rfl⟩
  · rintro ⟨γ₀, hγ₀_nonneg, hγ₀⟩
    obtain ⟨hPSD, hle⟩ := (forall_le_oogLagrangian_iff 𝒯p 𝒯r (-γ) γ₀).mp hγ₀
    exact mem_oogDualFeasibleSet_of_le
      (mem_oogDualFeasibleSet_iff.mpr ⟨hγ₀_nonneg, hPSD⟩) (by linarith)

/-- **Equality of dual feasible set and primal upper bounds (``)**:
the convex SDP feasible set `oogDualFeasibleSet 𝒯p 𝒯r` coincides with the set of upper bounds of
`oogPrimalObjectiveSet 𝒯p 𝒯r`. -/
theorem oogDualFeasibleSet_eq_upperBounds_primal
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    oogDualFeasibleSet 𝒯p 𝒯r = upperBounds (oogPrimalObjectiveSet 𝒯p 𝒯r) := by
  ext γ
  rw [mem_oogDualFeasibleSet_iff_forall_primal_le, mem_upperBounds, oogPrimalObjectiveSet_def,
    Set.forall_mem_image]

/-- Weak duality: every dual feasible $\gamma \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\;
\mathcal{T}_r$ upper-bounds the primal optimal value `oogPrimalValue 𝒯p 𝒯r`. -/
theorem oogPrimalValue_le_of_mem_oogDualFeasibleSet
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {γ : ℝ}
    (hγ : γ ∈ oogDualFeasibleSet 𝒯p 𝒯r) :
    oogPrimalValue 𝒯p 𝒯r ≤ γ := by
  rw [oogPrimalValue_def]
  refine csSup_le (oogPrimalObjectiveSet_nonempty 𝒯p 𝒯r) ?_
  rwa [← mem_upperBounds, ← oogDualFeasibleSet_eq_upperBounds_primal]

/-- **Theorem 3.1 (Least Dual Element / Minimum Attainment, ``,
`3_Framework_impact.tex:11-19`)**: when `IsBoundedOOGDual 𝒯p 𝒯r` holds, the primal optimal value
$\gamma^* = \mathrm{oogPrimalValue}\; \mathcal{T}_p\; \mathcal{T}_r$ is the minimum (`IsLeast`) of
the convex dual SDP feasible set `oogDualFeasibleSet 𝒯p 𝒯r`. -/
theorem thm_OOG_isLeast_dual
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ}
    (hBdd : IsBoundedOOGDual 𝒯p 𝒯r) :
    IsLeast (oogDualFeasibleSet 𝒯p 𝒯r) (oogPrimalValue 𝒯p 𝒯r) := by
  have hBddAbove : BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) := by
    rw [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal]
    exact isBoundedOOGDual_iff.mp hBdd
  rw [oogDualFeasibleSet_eq_upperBounds_primal, oogPrimalValue_def]
  exact isLUB_csSup (oogPrimalObjectiveSet_nonempty 𝒯p 𝒯r) hBddAbove

/-- **Theorem 3.1 (Zero Duality Gap / Strong Duality, ``,
`3_Framework_impact.tex:11-19`)**: the primal optimal attack impact `oogPrimalValue 𝒯p 𝒯r` of
`\eqref{oog_toep}` equals the dual SDP optimal value `oogDualValue 𝒯p 𝒯r` of
`\eqref{opti_oog_dual}`. -/
theorem thm_OOG_strong_duality
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    oogPrimalValue 𝒯p 𝒯r = oogDualValue 𝒯p 𝒯r := by
  by_cases hBdd : IsBoundedOOGDual 𝒯p 𝒯r
  · rw [oogDualValue_def]
    exact ((thm_OOG_isLeast_dual hBdd).csInf_eq).symm
  · have hNotNonempty : ¬ (oogDualFeasibleSet 𝒯p 𝒯r).Nonempty := by
      rwa [← isBoundedOOGDual_iff]
    have hEmpty : oogDualFeasibleSet 𝒯p 𝒯r = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hNotNonempty
    have hNotBddAbove : ¬ BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) := by
      rwa [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal]
    rw [oogPrimalValue_def, Real.sSup_of_not_bddAbove hNotBddAbove, oogDualValue_def, hEmpty,
      Real.sInf_empty]

/-- **Theorem 3.1 (Primal Supremum Characterization, ``,
`3_Framework_impact.tex:11-19`)**: when `IsBoundedOOGDual 𝒯p 𝒯r` holds, `oogDualValue 𝒯p 𝒯r` is
the least upper bound (`IsLUB`) of the primal achievable attack impact set
`oogPrimalObjectiveSet 𝒯p 𝒯r`, avoiding `Real.sSup` totalization ambiguity. -/
theorem thm_OOG_isLUB_primal
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ}
    (hBdd : IsBoundedOOGDual 𝒯p 𝒯r) :
    IsLUB (oogPrimalObjectiveSet 𝒯p 𝒯r) (oogDualValue 𝒯p 𝒯r) := by
  rw [IsLUB, ← oogDualFeasibleSet_eq_upperBounds_primal, ← thm_OOG_strong_duality]
  exact thm_OOG_isLeast_dual hBdd

/-- **Theorem 3.1 (Unbounded / Dual-Infeasible Dichotomy, ``,
`3_Framework_impact.tex:11-19`)**: the dual SDP fails to be bounded (`¬ IsBoundedOOGDual 𝒯p 𝒯r`)
if and only if `oogPrimalObjectiveSet 𝒯p 𝒯r` is unbounded above and `oogDualFeasibleSet 𝒯p 𝒯r` is
empty. -/
theorem thm_OOG_unbounded_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    ¬ IsBoundedOOGDual 𝒯p 𝒯r ↔
      ¬ BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) ∧ oogDualFeasibleSet 𝒯p 𝒯r = ∅ := by
  rw [isBoundedOOGDual_iff, BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal,
    Set.not_nonempty_iff_eq_empty, and_self]

end Theorem31StrongDuality

section Theorem31DualProperties

variable {αp αr β : Type*} [Fintype αp] [Fintype αr]

/-- Under `IsBoundedOOGDual 𝒯p 𝒯r`, the dual SDP optimal value `oogDualValue 𝒯p 𝒯r` is attained in
`oogDualFeasibleSet 𝒯p 𝒯r` (`\min` in `\eqref{opti_oog_dual}`). -/
theorem thm_OOG_oogDualValue_mem [Finite β]
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ}
    (hBdd : IsBoundedOOGDual 𝒯p 𝒯r) :
    oogDualValue 𝒯p 𝒯r ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
  cases nonempty_fintype β
  rw [← thm_OOG_strong_duality]
  exact (thm_OOG_isLeast_dual hBdd).1

/-- When $\mathcal{T}_r \ne 0$, the nonnegativity condition $0 \le \gamma$ in `oogDualFeasibleSet`
follows automatically from the LMI
`(γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef` (`3_Framework_impact.tex:13-18`). -/
theorem mem_oogDualFeasibleSet_iff_posSemidef_of_ne_zero [Finite β]
    (𝒯p : Matrix αp β ℝ) {𝒯r : Matrix αr β ℝ} (h𝒯r : 𝒯r ≠ 0) (γ : ℝ) :
    γ ∈ oogDualFeasibleSet 𝒯p 𝒯r ↔
      (γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef := by
  cases nonempty_fintype β
  classical
  rw [mem_oogDualFeasibleSet_iff, and_iff_right_iff_imp]
  intro hPSD
  have hExists : ∃ i : αr, ∃ j : β, 𝒯r i j ≠ 0 := by
    by_contra! hZero
    exact h𝒯r (ext fun i j ↦ hZero i j)
  obtain ⟨i, j, hij⟩ := hExists
  let ej : β → ℝ := Pi.single j 1
  have hej_pos : 0 < ej ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ ej := by
    rw [dotProduct_transpose_mul_self_mulVec]
    have hval : (𝒯r *ᵥ ej) i = 𝒯r i j := by simp [ej]
    have hsq_pos : 0 < ((𝒯r *ᵥ ej) i) ^ 2 := by
      rw [hval]
      exact sq_pos_of_ne_zero hij
    have hle : ((𝒯r *ᵥ ej) i) ^ 2 ≤ (𝒯r *ᵥ ej) ⬝ᵥ (𝒯r *ᵥ ej) := by
      simpa [dotProduct, sq] using
        (Finset.single_le_sum (f := fun k : αr ↦ ((𝒯r *ᵥ ej) k) ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i))
    linarith
  have hTp_nonneg : 0 ≤ ej ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ ej :=
    dotProduct_transpose_mul_self_mulVec_nonneg 𝒯p ej
  have hLMI := (posSemidef_dualMatrix_iff 𝒯p 𝒯r γ).mp hPSD ej
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hLMI
  nlinarith

variable [Fintype β]

/-- When $\mathcal{T}_p = 0$ and $\mathcal{T}_r = 0$, the primal value is $0$ while every
$\gamma < 0$ satisfies the unguarded LMI `(γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p).PosSemidef`, showing why
$0 \le \gamma$ is required in general (`proof.tex:102`). -/
theorem oogPrimalValue_zero_and_neg_satisfies_unguarded_lmi :
    oogPrimalValue (0 : Matrix αp β ℝ) (0 : Matrix αr β ℝ) = 0 ∧
      oogDualValue (0 : Matrix αp β ℝ) (0 : Matrix αr β ℝ) = 0 ∧
      ∀ γ : ℝ, γ < 0 →
        (γ • ((0 : Matrix αr β ℝ)ᵀ * (0 : Matrix αr β ℝ)) -
          (0 : Matrix αp β ℝ)ᵀ * (0 : Matrix αp β ℝ)).PosSemidef := by
  have h0_mem : (0 : ℝ) ∈ oogDualFeasibleSet (0 : Matrix αp β ℝ) (0 : Matrix αr β ℝ) := by
    rw [mem_oogDualFeasibleSet_iff]
    exact ⟨le_rfl, by simp [PosSemidef.zero]⟩
  have hPrimal : oogPrimalValue (0 : Matrix αp β ℝ) (0 : Matrix αr β ℝ) = 0 := by
    apply le_antisymm
    · exact oogPrimalValue_le_of_mem_oogDualFeasibleSet h0_mem
    · rw [oogPrimalValue_def]
      refine le_csSup ?_ (zero_mem_oogPrimalObjectiveSet 0 0)
      rw [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal]
      exact ⟨0, h0_mem⟩
  refine ⟨hPrimal, by rw [← thm_OOG_strong_duality, hPrimal], fun γ _ ↦ ?_⟩
  simp [PosSemidef.zero]

end Theorem31DualProperties

section Theorem31ClosedLoop

variable {nx na np nr : Type*} [Fintype nx] [DecidableEq nx] [Fintype na] [Fintype np] [Fintype nr]

/-- Under Assumption 2.1 (`IsAtEquilibrium x₀`), the set of achievable closed-loop performance
output energies subject to the stealthiness constraint
$\|y_r\|_{\ell_2,[0, N_h]}^2 \le 1$ (`\eqref{opti_oog_primal}`) coincides with
`oogPrimalObjectiveSet` of the block Toeplitz matrices $\mathcal{T}_p$ and $\mathcal{T}_r$
(`\eqref{oog_toep}`). -/
theorem closedLoop_stealthy_impact_set_eq_oogPrimalObjectiveSet
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (Nh : ℕ)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) :
    {e : ℝ | ∃ a : ℕ → na → ℝ,
      l2HorizonEnergy Nh (linearOutput Acl Bcl Cr Dr x₀ a) ≤ 1 ∧
      l2HorizonEnergy Nh (linearOutput Acl Bcl Cp Dp x₀ a) = e} =
      oogPrimalObjectiveSet
        (blockToeplitz Acl Bcl Cp Dp Nh)
        (blockToeplitz Acl Bcl Cr Dr Nh) := by
  ext e
  rw [oogPrimalObjectiveSet_def]
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_oogPrimalFeasibleSet_iff]
  constructor
  · rintro ⟨a, hr, rfl⟩
    refine ⟨stackSignal Nh a, ?_, ?_⟩
    · rwa [← l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cr Dr Nh hx₀ a]
    · exact (l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cp Dp Nh hx₀ a).symm
  · rintro ⟨aStack, hr, rfl⟩
    refine ⟨unstackSignal Nh aStack, ?_, ?_⟩
    · rw [l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cr Dr Nh hx₀ (unstackSignal Nh aStack),
        stackSignal_unstackSignal]
      exact hr
    · rw [l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cp Dp Nh hx₀ (unstackSignal Nh aStack),
        stackSignal_unstackSignal]

/-- **Theorem 3.1 (Closed-Loop Formulation, ``, `3_Framework_impact.tex:11-19`)**:
when Assumption 2.1 (`IsAtEquilibrium x₀`) holds, the supremum of the finite-horizon performance
output energy $\|y_p\|_{\ell_2,[0, N_h]}^2$ over all stealthy attack sequences satisfying
$\|y_r\|_{\ell_2,[0, N_h]}^2 \le 1$ (`\eqref{opti_oog_primal}`) equals the optimal value
`oogDualValue` of the convex dual SDP `\eqref{opti_oog_dual}`. -/
theorem thm_OOG_closedLoop_strong_duality
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (Nh : ℕ)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) :
    sSup {e : ℝ | ∃ a : ℕ → na → ℝ,
      l2HorizonEnergy Nh (linearOutput Acl Bcl Cr Dr x₀ a) ≤ 1 ∧
      l2HorizonEnergy Nh (linearOutput Acl Bcl Cp Dp x₀ a) = e} =
      oogDualValue
        (blockToeplitz Acl Bcl Cp Dp Nh)
        (blockToeplitz Acl Bcl Cr Dr Nh) := by
  rw [closedLoop_stealthy_impact_set_eq_oogPrimalObjectiveSet Acl Bcl Cp Dp Cr Dr Nh hx₀,
    ← oogPrimalValue_def, thm_OOG_strong_duality]

/-- **Theorem 3.1 (Closed-Loop `IsLUB` / `IsLeast` Duality, ``,
`3_Framework_impact.tex:11-19`)**: under Assumption 2.1 (`IsAtEquilibrium x₀`) and dual
boundedness `IsBoundedOOGDual`, the dual optimal value `oogDualValue` is simultaneously the
least upper bound (`IsLUB`) of the achievable closed-loop stealthy performance energies
`\eqref{opti_oog_primal}` and the minimum (`IsLeast`) of the convex dual SDP feasible set
`\eqref{opti_oog_dual}`. -/
theorem thm_OOG_closedLoop_isLUB_and_isLeast
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (Nh : ℕ)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀)
    (hBdd : IsBoundedOOGDual
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh)) :
    IsLUB {e : ℝ | ∃ a : ℕ → na → ℝ,
      l2HorizonEnergy Nh (linearOutput Acl Bcl Cr Dr x₀ a) ≤ 1 ∧
      l2HorizonEnergy Nh (linearOutput Acl Bcl Cp Dp x₀ a) = e}
      (oogDualValue (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh)) ∧
    IsLeast
      (oogDualFeasibleSet (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
      (oogDualValue (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh)) := by
  refine ⟨?_, ?_⟩
  · rw [closedLoop_stealthy_impact_set_eq_oogPrimalObjectiveSet Acl Bcl Cp Dp Cr Dr Nh hx₀]
    exact thm_OOG_isLUB_primal hBdd
  · rw [← thm_OOG_strong_duality]
    exact thm_OOG_isLeast_dual hBdd

end Theorem31ClosedLoop

/-! ### Section III: Lemma 3.2 (Kernel Inclusion Criterion for Bounded Attack Impact) -/

section Lemma32KernelBoundedness

variable {αp αr β : Type*} [Fintype αr] [Fintype β]

private lemma mulVec_sub_pinv_mul_mulVec_mem_ker
    (𝒯r : Matrix αr β ℝ) (a : β → ℝ) :
    a - (𝒯r.pinv * 𝒯r) *ᵥ a ∈ LinearMap.ker 𝒯r.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_pinv_mul_self, sub_self]

/-- **Moore–Penrose pseudoinverse kernel inclusion criterion**:
$\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$ holds if and only if
$\mathcal{T}_p = \mathcal{T}_p \mathcal{T}_r^+ \mathcal{T}_r$. -/
theorem ker_mulVecLin_le_iff_eq_mul_pinv_mul
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin ↔
      𝒯p = 𝒯p * 𝒯r.pinv * 𝒯r := by
  classical
  constructor
  · intro hker
    ext i j
    have hz := hker (mulVec_sub_pinv_mul_mulVec_mem_ker 𝒯r (Pi.single j 1))
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      sub_eq_zero] at hz
    have hcol := congrFun hz i
    simpa using hcol
  · rintro hEq a ha
    rw [LinearMap.mem_ker, mulVecLin_apply] at ha ⊢
    calc 𝒯p *ᵥ a
        = (𝒯p * 𝒯r.pinv * 𝒯r) *ᵥ a := by rw [← hEq]
      _ = (𝒯p * 𝒯r.pinv) *ᵥ (𝒯r *ᵥ a) := by rw [mulVec_mulVec]
      _ = 0 := by rw [ha, mulVec_zero]

/-- **Orthogonal-projector form of the kernel inclusion criterion**:
$\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$ holds if and only if
$\mathcal{T}_p (I - \mathcal{T}_r^+ \mathcal{T}_r) = 0$. -/
theorem ker_mulVecLin_le_iff_mul_one_sub_pinv_mul_eq_zero [DecidableEq β]
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin ↔
      𝒯p * (1 - 𝒯r.pinv * 𝒯r) = 0 := by
  rw [ker_mulVecLin_le_iff_eq_mul_pinv_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    sub_eq_zero]

variable [Fintype αp]

private lemma dotProduct_mulVec_le_frobenius_mul_dotProduct
    (M : Matrix αp αr ℝ) (w : αr → ℝ) :
    (M *ᵥ w) ⬝ᵥ (M *ᵥ w) ≤ (∑ i : αp, ∑ j : αr, (M i j) ^ 2) * (w ⬝ᵥ w) := by
  have hrow : ∀ i : αp,
      ((M *ᵥ w) i) ^ 2 ≤ (∑ j : αr, (M i j) ^ 2) * (∑ j : αr, (w j) ^ 2) := fun i ↦ by
    simpa [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) w
  calc (M *ᵥ w) ⬝ᵥ (M *ᵥ w)
      = ∑ i : αp, ((M *ᵥ w) i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i : αp, (∑ j : αr, (M i j) ^ 2) * (∑ j : αr, (w j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : αp, ∑ j : αr, (M i j) ^ 2) * (w ⬝ᵥ w) := by
        rw [← Finset.sum_mul]
        simp [dotProduct, sq]

/-- Explicit dual feasible upper bound constructed from the Moore–Penrose pseudoinverse when
$\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$: the Frobenius squared norm
$\gamma = \|\mathcal{T}_p \mathcal{T}_r^+\|_F^2$ belongs to `oogDualFeasibleSet 𝒯p 𝒯r`. -/
theorem frobenius_pinv_mem_oogDualFeasibleSet_of_ker_le
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ}
    (hker : LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin) :
    (∑ i : αp, ∑ j : αr, ((𝒯p * 𝒯r.pinv) i j) ^ 2) ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
  let M : Matrix αp αr ℝ := 𝒯p * 𝒯r.pinv
  let γ : ℝ := ∑ i : αp, ∑ j : αr, (M i j) ^ 2
  have hEq : 𝒯p = M * 𝒯r := (ker_mulVecLin_le_iff_eq_mul_pinv_mul 𝒯p 𝒯r).mp hker
  have hγ_nonneg : 0 ≤ γ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mem_oogDualFeasibleSet_iff]
  refine ⟨hγ_nonneg, (posSemidef_dualMatrix_iff 𝒯p 𝒯r γ).mpr fun a ↦ ?_⟩
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg,
    dotProduct_transpose_mul_self_mulVec]
  calc (𝒯p *ᵥ a) ⬝ᵥ (𝒯p *ᵥ a)
      = (M *ᵥ (𝒯r *ᵥ a)) ⬝ᵥ (M *ᵥ (𝒯r *ᵥ a)) := by rw [hEq, mulVec_mulVec]
    _ ≤ γ * ((𝒯r *ᵥ a) ⬝ᵥ (𝒯r *ᵥ a)) :=
        dotProduct_mulVec_le_frobenius_mul_dotProduct M (𝒯r *ᵥ a)

/-- **Lemma 3.2 (``, `3_Framework_impact.tex:25-30`)**:
the value of the dual SDP `\eqref{opti_oog_dual}` is bounded (`IsBoundedOOGDual 𝒯p 𝒯r`) if and only
if $\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$. -/
theorem lemma_bound_T_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    IsBoundedOOGDual 𝒯p 𝒯r ↔
      LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin := by
  rw [isBoundedOOGDual_iff]
  constructor
  · rintro ⟨γ, hγ⟩ a ha
    obtain ⟨_, hPSD⟩ := mem_oogDualFeasibleSet_iff.mp hγ
    rw [LinearMap.mem_ker, mulVecLin_apply] at ha ⊢
    have hLMI := (posSemidef_dualMatrix_iff 𝒯p 𝒯r γ).mp hPSD a
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg,
      dotProduct_transpose_mul_self_mulVec, ha, dotProduct_zero, mul_zero] at hLMI
    have hNonneg : 0 ≤ (𝒯p *ᵥ a) ⬝ᵥ (𝒯p *ᵥ a) := dotProduct_self_star_nonneg (𝒯p *ᵥ a)
    exact dotProduct_self_eq_zero.mp (le_antisymm hLMI hNonneg)
  · intro hker
    exact ⟨_, frobenius_pinv_mem_oogDualFeasibleSet_of_ker_le hker⟩

/-- **Lemma 3.2 (Primal Boundedness Form, ``, `3_Framework_impact.tex:25-30`,
Teixeira et al. 2015 Lemma 1)**: the primal achievable attack impact set
`oogPrimalObjectiveSet 𝒯p 𝒯r` is bounded above if and only if
$\ker(\mathcal{T}_r) \subseteq \ker(\mathcal{T}_p)$. -/
theorem lemma_bound_T_bddAbove_iff
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) :
    BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) ↔
      LinearMap.ker 𝒯r.mulVecLin ≤ LinearMap.ker 𝒯p.mulVecLin := by
  rw [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal, ← isBoundedOOGDual_iff,
    lemma_bound_T_iff]

end Lemma32KernelBoundedness

end Papers.arxiv_2109_02954

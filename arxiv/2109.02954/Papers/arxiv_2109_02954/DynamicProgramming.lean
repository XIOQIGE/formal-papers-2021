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
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# Dynamic Programming for Indefinite LQ Stealthy Attack Design

Formalizes the Lagrangian soft-constrained formulation, Generalized Riccati Equation (GRE),
completion of squares, and Theorem 4.1 (`4_Framework_attack.tex:1-51`) of Sribalaji C. Anand and
André M. H. Teixeira, *Stealthy Cyber-Attack Design Using Dynamic Programming*
(`arXiv:2109.02954v1`):

1. **Lagrangian Soft-Constrained and Indefinite Quadratic Cost (`\eqref{lagrange}`,
   `\eqref{indefinite_formulation}`)**: the stage weighting matrices $Q$, $S$, $R$, and block
   matrix $\Pi$ parameterized by the dual multiplier $\gamma$, the general indefinite stage cost
   and finite-horizon cost, the identities connecting the Lagrangian cost to the difference of
   finite-horizon $\ell_{2,[0, N_h]}$ output energies and the block Toeplitz quadratic form, and
   attainment of the soft-constrained Lagrangian supremum $\gamma$ under dual feasibility.
2. **Generalized Riccati Equation (`\eqref{ricatti}`)**: backward-in-time Generalized Riccati
   Equation (GRE) sequence $X_k$ using the Moore-Penrose pseudoinverse `Matrix.pinv`, feedback gain
   matrices $K_k$, and nullspace orthogonal projection matrices $G_k$.
3. **Optimal Attack Policy via Dynamic Programming (`Theorem 4.1`, ``,
   `\eqref{attack_DP}`)**: single-step and finite-horizon completion of squares under full-space
   GRE admissibility `IsAdmissibleGRE` (Ferrante–Ntogramatzidis 2015, Theorem 2.1), the
   parameterized optimal attack sequence $a^*[k] = -K_k x[k] + G_k v[k]$, and the optimal value
   $-x[0]^T X_0 x[0]$ for arbitrary initial state $x[0]$.

Reachable-subspace GRE admissibility and the equilibrium version of Theorem 4.1 under
Assumption 2.1 and Assumption 4.1 alone (without `IsAdmissibleGRE`) are proved in
`Papers.arxiv_2109_02954.ReachableRiccati`, while Lemma 4.3 (``) and
Lemma 4.4 (``) are proved in `Papers.arxiv_2109_02954.BoundedImpactDP`.

## Main declarations

- `Papers.arxiv_2109_02954.lagrangeQ`, `Papers.arxiv_2109_02954.lagrangeS`,
  `Papers.arxiv_2109_02954.lagrangeR`, `Papers.arxiv_2109_02954.lagrangePi`.
- `Papers.arxiv_2109_02954.indefiniteStageCost`,
  `Papers.arxiv_2109_02954.indefiniteHorizonCost`,
  `Papers.arxiv_2109_02954.lagrangeSoftObjective`,
  `Papers.arxiv_2109_02954.indefiniteHorizonCost_lagrange_eq_l2HorizonEnergy`,
  `Papers.arxiv_2109_02954.indefiniteHorizonCost_lagrange_eq_quad`,
  `Papers.arxiv_2109_02954.isGreatest_range_lagrangeSoftObjective`,
  `Papers.arxiv_2109_02954.sSup_range_lagrangeSoftObjective_eq`.
- `Papers.arxiv_2109_02954.greHessian`, `Papers.arxiv_2109_02954.greCross`,
  `Papers.arxiv_2109_02954.greStep`, `Papers.arxiv_2109_02954.greGainStep`,
  `Papers.arxiv_2109_02954.greNullProjStep`, `Papers.arxiv_2109_02954.greBackwardIter`,
  `Papers.arxiv_2109_02954.greMatrix`, `Papers.arxiv_2109_02954.greGain`,
  `Papers.arxiv_2109_02954.greNullProj`.
- `Papers.arxiv_2109_02954.IsAdmissibleGREStep`, `Papers.arxiv_2109_02954.IsAdmissibleGRE`,
  `Papers.arxiv_2109_02954.greBellmanStepCost`,
  `Papers.arxiv_2109_02954.greBellmanStepCost_expand`,
  `Papers.arxiv_2109_02954.indefiniteStageCost_completion_of_squares`,
  `Papers.arxiv_2109_02954.indefiniteHorizonCost_eq_completion_of_squares`.
- `Papers.arxiv_2109_02954.dpAttackTrajectory`, `Papers.arxiv_2109_02954.dpOptimalAttack`,
  `Papers.arxiv_2109_02954.thm_DP_cost_eq`, `Papers.arxiv_2109_02954.thm_DP_le_cost`,
  `Papers.arxiv_2109_02954.thm_DP_optimal_iff`,
  `Papers.arxiv_2109_02954.thm_DP_indefinite_optimal_value`.

## Source correspondence

- `\eqref{lagrange}` and `\eqref{indefinite_formulation}` (`4_Framework_attack.tex:4-30`):
  `lagrangeQ`, `lagrangeS`, `lagrangeR`, `lagrangePi`, `indefiniteStageCost`,
  `indefiniteHorizonCost`, `lagrangeSoftObjective`, `dotProduct_lagrangePi_mulVec`,
  `indefiniteStageCost_lagrange_eq`, `indefiniteHorizonCost_lagrange_eq_l2HorizonEnergy`,
  `indefiniteHorizonCost_lagrange_eq_quad`, `isGreatest_range_lagrangeSoftObjective`,
  `sSup_range_lagrangeSoftObjective_eq`.
- ``, `\eqref{attack_DP}`, `\eqref{ricatti}` (`4_Framework_attack.tex:38-51`):
  `greHessian`, `greCross`, `greStep`, `greGainStep`, `greNullProjStep`, `greMatrix`, `greGain`,
  `greNullProj`, `dpAttackTrajectory`, `dpOptimalAttack`, `thm_DP_cost_eq`, `thm_DP_le_cost`,
  `thm_DP_optimal_iff`, `thm_DP_indefinite_optimal_value`.
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

private lemma mulVec_dotProduct_mulVec {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix m k ℝ) (x : n → ℝ) (y : k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

/-! ### Section IV.A: Lagrangian Weighting Matrices and Indefinite LQ Cost -/

section LagrangianCost

variable {nx na np nr : Type*} [Fintype np] [Fintype nr]

/-- State weighting matrix $Q = \gamma C_r^T C_r - C_p^T C_p$ from `\eqref{lagrange}` and
`\eqref{ricatti}` (`4_Framework_attack.tex:16-19, 47`). -/
def lagrangeQ (Cp : Matrix np nx ℝ) (Cr : Matrix nr nx ℝ) (γ : ℝ) : Matrix nx nx ℝ :=
  γ • (Crᵀ * Cr) - Cpᵀ * Cp

theorem lagrangeQ_def (Cp : Matrix np nx ℝ) (Cr : Matrix nr nx ℝ) (γ : ℝ) :
    lagrangeQ Cp Cr γ = γ • (Crᵀ * Cr) - Cpᵀ * Cp := by rfl

/-- Cross state-attack weighting matrix $S = \gamma C_r^T D_r - C_p^T D_p$ from `\eqref{lagrange}`
and `\eqref{ricatti}` (`4_Framework_attack.tex:16-19, 47`). -/
def lagrangeS (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) : Matrix nx na ℝ :=
  γ • (Crᵀ * Dr) - Cpᵀ * Dp

theorem lagrangeS_def (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) :
    lagrangeS Cp Dp Cr Dr γ = γ • (Crᵀ * Dr) - Cpᵀ * Dp := by rfl

/-- Attack input weighting matrix $R = \gamma D_r^T D_r - D_p^T D_p$ from `\eqref{lagrange}` and
`\eqref{ricatti}` (`4_Framework_attack.tex:16-19, 47`). -/
def lagrangeR (Dp : Matrix np na ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) : Matrix na na ℝ :=
  γ • (Drᵀ * Dr) - Dpᵀ * Dp

theorem lagrangeR_def (Dp : Matrix np na ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) :
    lagrangeR Dp Dr γ = γ • (Drᵀ * Dr) - Dpᵀ * Dp := by rfl

/-- Composite stage weighting block matrix
$\Pi = \begin{bmatrix} Q & S \\ S^T & R \end{bmatrix}$ from `\eqref{lagrange}`
(`4_Framework_attack.tex:16-19`). -/
def lagrangePi (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) :
    Matrix (nx ⊕ na) (nx ⊕ na) ℝ :=
  fromBlocks (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
    (lagrangeS Cp Dp Cr Dr γ)ᵀ (lagrangeR Dp Dr γ)

theorem lagrangePi_def (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) :
    lagrangePi Cp Dp Cr Dr γ =
      fromBlocks (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeS Cp Dp Cr Dr γ)ᵀ (lagrangeR Dp Dr γ) := by rfl

theorem isSymm_lagrangeQ (Cp : Matrix np nx ℝ) (Cr : Matrix nr nx ℝ) (γ : ℝ) :
    (lagrangeQ Cp Cr γ).IsSymm := by
  simp [IsSymm, lagrangeQ, transpose_sub, transpose_smul, transpose_mul]

theorem isSymm_lagrangeR (Dp : Matrix np na ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) :
    (lagrangeR Dp Dr γ).IsSymm := by
  simp [IsSymm, lagrangeR, transpose_sub, transpose_smul, transpose_mul]

theorem isSymm_lagrangePi (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ) :
    (lagrangePi Cp Dp Cr Dr γ).IsSymm := by
  rw [IsSymm, lagrangePi, fromBlocks_transpose, (isSymm_lagrangeQ Cp Cr γ).eq,
    (isSymm_lagrangeR Dp Dr γ).eq, transpose_transpose]

variable [Fintype nx] [Fintype na]

/-- Indefinite quadratic stage cost $x^T Q x + 2 x^T S a + a^T R a$ (`\eqref{lagrange}` and
`\eqref{indefinite_formulation}`). -/
def indefiniteStageCost (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (x : nx → ℝ) (a : na → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ a)) + a ⬝ᵥ (R *ᵥ a)

theorem indefiniteStageCost_def (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (x : nx → ℝ) (a : na → ℝ) :
    indefiniteStageCost Q S R x a =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (S *ᵥ a)) + a ⬝ᵥ (R *ᵥ a) := by rfl

/-- The block quadratic form $[x^T, a^T] \begin{bmatrix} Q & S \\ S^T & R \end{bmatrix}
\begin{bmatrix} x \\ a \end{bmatrix}$ equals `indefiniteStageCost Q S R x a`. -/
theorem dotProduct_fromBlocks_mulVec
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (x : nx → ℝ) (a : na → ℝ) :
    Sum.elim x a ⬝ᵥ (fromBlocks Q S Sᵀ R *ᵥ Sum.elim x a) =
      indefiniteStageCost Q S R x a := by
  have hmul : fromBlocks Q S Sᵀ R *ᵥ Sum.elim x a =
      Sum.elim (Q *ᵥ x + S *ᵥ a) (Sᵀ *ᵥ x + R *ᵥ a) := by
    simp [fromBlocks_mulVec]
  have hdot : ∀ (u₁ w₁ : nx → ℝ) (u₂ w₂ : na → ℝ),
      Sum.elim u₁ u₂ ⬝ᵥ Sum.elim w₁ w₂ = u₁ ⬝ᵥ w₁ + u₂ ⬝ᵥ w₂ := by
    intro u₁ w₁ u₂ w₂
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hmul, hdot, dotProduct_add, dotProduct_add, indefiniteStageCost]
  have hsym : a ⬝ᵥ (Sᵀ *ᵥ x) = x ⬝ᵥ (S *ᵥ a) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  linarith

/-- The block quadratic form $[x^T, a^T] \Pi [x^T, a^T]^T$ of `\eqref{lagrange}` equals
`indefiniteStageCost` for the Lagrangian weighting matrices. -/
theorem dotProduct_lagrangePi_mulVec
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ)
    (x : nx → ℝ) (a : na → ℝ) :
    Sum.elim x a ⬝ᵥ (lagrangePi Cp Dp Cr Dr γ *ᵥ Sum.elim x a) =
      indefiniteStageCost (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeR Dp Dr γ) x a :=
  dotProduct_fromBlocks_mulVec _ _ _ x a

private lemma output_energy_expand {ny : Type*} [Fintype ny]
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (x : nx → ℝ) (a : na → ℝ) :
    (C *ᵥ x + D *ᵥ a) ⬝ᵥ (C *ᵥ x + D *ᵥ a) =
      x ⬝ᵥ ((Cᵀ * C) *ᵥ x) + 2 * (x ⬝ᵥ ((Cᵀ * D) *ᵥ a)) + a ⬝ᵥ ((Dᵀ * D) *ᵥ a) := by
  have hxx : (C *ᵥ x) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * C) *ᵥ x) := mulVec_dotProduct_mulVec C C x x
  have hxa : (C *ᵥ x) ⬝ᵥ (D *ᵥ a) = x ⬝ᵥ ((Cᵀ * D) *ᵥ a) := mulVec_dotProduct_mulVec C D x a
  have hax : (D *ᵥ a) ⬝ᵥ (C *ᵥ x) = x ⬝ᵥ ((Cᵀ * D) *ᵥ a) := by rw [dotProduct_comm, hxa]
  have haa : (D *ᵥ a) ⬝ᵥ (D *ᵥ a) = a ⬝ᵥ ((Dᵀ * D) *ᵥ a) := mulVec_dotProduct_mulVec D D a a
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hxx, hxa, hax, haa]
  ring

/-- The Lagrangian stage cost with weights `(lagrangeQ, lagrangeS, lagrangeR)` equals
$\gamma \|C_r x + D_r a\|_2^2 - \|C_p x + D_p a\|_2^2$ (`\eqref{lagrange}`). -/
theorem indefiniteStageCost_lagrange_eq
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ)
    (x : nx → ℝ) (a : na → ℝ) :
    indefiniteStageCost (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeR Dp Dr γ) x a =
      γ * ((Cr *ᵥ x + Dr *ᵥ a) ⬝ᵥ (Cr *ᵥ x + Dr *ᵥ a)) -
        (Cp *ᵥ x + Dp *ᵥ a) ⬝ᵥ (Cp *ᵥ x + Dp *ᵥ a) := by
  rw [output_energy_expand Cr Dr x a, output_energy_expand Cp Dp x a]
  simp only [indefiniteStageCost, lagrangeQ, lagrangeS, lagrangeR, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- Finite-horizon cumulative indefinite quadratic cost
$\sum_{k=0}^{N_h} (x[k]^T Q x[k] + 2 x[k]^T S a[k] + a[k]^T R a[k])$ along
`Matrix.controlTrajectory Acl Bcl x₀ a` (`\eqref{indefinite_formulation}`). -/
def indefiniteHorizonCost (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (a : ℕ → na → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Nh + 1),
    indefiniteStageCost Q S R (controlTrajectory Acl Bcl x₀ a k) (a k)

theorem indefiniteHorizonCost_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a =
      ∑ k ∈ Finset.range (Nh + 1),
        indefiniteStageCost Q S R (controlTrajectory Acl Bcl x₀ a k) (a k) := by rfl

/-- Soft-constrained Lagrangian objective
$-\sum_{k=0}^{N_h} [x[k]^T, a[k]^T] \Pi [x[k]^T, a[k]^T]^T + \gamma$ from `\eqref{lagrange}`
(`4_Framework_attack.tex:5-15`). -/
def lagrangeSoftObjective (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) (x₀ : nx → ℝ) (a : ℕ → na → ℝ) : ℝ :=
  -indefiniteHorizonCost Acl Bcl (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
      (lagrangeR Dp Dr γ) Nh x₀ a + γ

theorem lagrangeSoftObjective_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    lagrangeSoftObjective Acl Bcl Cp Dp Cr Dr γ Nh x₀ a =
      -indefiniteHorizonCost Acl Bcl (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
          (lagrangeR Dp Dr γ) Nh x₀ a + γ := by rfl

/-- **Lagrangian cumulative cost as weighted output energy difference (`\eqref{lagrange}`)**:
the finite-horizon indefinite cost for `(lagrangeQ, lagrangeS, lagrangeR)` equals
$\gamma \|y_r\|_{\ell_2,[0,N_h]}^2 - \|y_p\|_{\ell_2,[0,N_h]}^2$. -/
theorem indefiniteHorizonCost_lagrange_eq_l2HorizonEnergy
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    indefiniteHorizonCost Acl Bcl (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeR Dp Dr γ) Nh x₀ a =
      γ * l2HorizonEnergy Nh (linearOutput Acl Bcl Cr Dr x₀ a) -
        l2HorizonEnergy Nh (linearOutput Acl Bcl Cp Dp x₀ a) := by
  simp only [indefiniteHorizonCost, indefiniteStageCost_lagrange_eq, l2HorizonEnergy_def,
    linearOutput_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Block Toeplitz representation of the Lagrangian cost (`\eqref{indefinite_formulation}` and
`proof.tex:110-113`)**: under `IsAtEquilibrium x₀`, the finite-horizon Lagrangian cost equals
$\mathbf{a}^T (\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p)
\mathbf{a}$. -/
theorem indefiniteHorizonCost_lagrange_eq_quad [DecidableEq nx]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (a : ℕ → na → ℝ) :
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh
    let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let aStack := stackSignal Nh a
    indefiniteHorizonCost Acl Bcl (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeR Dp Dr γ) Nh x₀ a =
      aStack ⬝ᵥ ((γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ aStack) := by
  intro 𝒯p 𝒯r aStack
  rw [indefiniteHorizonCost_lagrange_eq_l2HorizonEnergy,
    l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cr Dr Nh hx₀ a,
    l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cp Dp Nh hx₀ a]
  change γ * (aStack ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ aStack)) - aStack ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ aStack) =
    aStack ⬝ᵥ ((γ • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ aStack)
  simp [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]

/-- **Soft-constrained Lagrangian optimal value (`\eqref{lagrange}`,
`4_Framework_attack.tex:4-19`)**: when the system starts at equilibrium $x[0] = 0$ and $\gamma$ is
dual-feasible ($\gamma \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$), the
soft-constrained Lagrangian objective attains its maximum value $\gamma$ (for instance at
$a = 0$). -/
theorem isGreatest_range_lagrangeSoftObjective [DecidableEq nx]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀)
    (hDual : γ ∈ oogDualFeasibleSet (blockToeplitz Acl Bcl Cp Dp Nh)
      (blockToeplitz Acl Bcl Cr Dr Nh)) :
    IsGreatest (Set.range (lagrangeSoftObjective Acl Bcl Cp Dp Cr Dr γ Nh x₀)) γ := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · rw [lagrangeSoftObjective_def,
      indefiniteHorizonCost_lagrange_eq_quad Acl Bcl Cp Dp Cr Dr γ Nh hx₀ 0]
    have h0 : stackSignal Nh (0 : ℕ → na → ℝ) = 0 := by
      ext ⟨k, j⟩
      simp [stackSignal_apply]
    simp [h0]
  · rintro _ ⟨a, rfl⟩
    rw [lagrangeSoftObjective_def,
      indefiniteHorizonCost_lagrange_eq_quad Acl Bcl Cp Dp Cr Dr γ Nh hx₀ a]
    have hnn := (mem_oogDualFeasibleSet_iff.mp hDual).2.dotProduct_mulVec_nonneg
      (stackSignal Nh a)
    simp only [star_trivial] at hnn
    linarith

/-- **Supremum of the soft-constrained Lagrangian objective (`\eqref{lagrange}`)**: under
equilibrium initialization and dual feasibility of $\gamma$,
$\sup_a \mathrm{lagrangeSoftObjective}\; \dots\; a = \gamma$. -/
theorem sSup_range_lagrangeSoftObjective_eq [DecidableEq nx]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀)
    (hDual : γ ∈ oogDualFeasibleSet (blockToeplitz Acl Bcl Cp Dp Nh)
      (blockToeplitz Acl Bcl Cr Dr Nh)) :
    sSup (Set.range (lagrangeSoftObjective Acl Bcl Cp Dp Cr Dr γ Nh x₀)) = γ :=
  (isGreatest_range_lagrangeSoftObjective Acl Bcl Cp Dp Cr Dr γ Nh hx₀ hDual).csSup_eq

end LagrangianCost

/-! ### Section IV.A: Generalized Riccati Equation, Gain Matrices, and Nullspace Projectors -/

section GeneralizedRiccati

variable {nx na : Type*} [Fintype nx] [Fintype na]

/-- Single-step Generalized Riccati Equation input Hessian matrix
$R + B_{cl}^T X_{k+1} B_{cl}$ from `\eqref{ricatti}` and `\eqref{con_1}`
(`4_Framework_attack.tex:43-46, 81`). -/
def greHessian (Bcl : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) :
    Matrix na na ℝ :=
  R + Bclᵀ * Xnext * Bcl

omit [Fintype na] in
theorem greHessian_def (Bcl : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) :
    greHessian Bcl R Xnext = R + Bclᵀ * Xnext * Bcl := by rfl

/-- Single-step Generalized Riccati Equation cross-coupling matrix
$S + A_{cl}^T X_{k+1} B_{cl}$ from `\eqref{ricatti}` and `\eqref{con_2}`
(`4_Framework_attack.tex:43-46, 82`). -/
def greCross (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (Xnext : Matrix nx nx ℝ) : Matrix nx na ℝ :=
  S + Aclᵀ * Xnext * Bcl

omit [Fintype na] in
theorem greCross_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (Xnext : Matrix nx nx ℝ) :
    greCross Acl Bcl S Xnext = S + Aclᵀ * Xnext * Bcl := by rfl

/-- Single-step Generalized Riccati Equation (GRE) operator
$$X_k = Q + A_{cl}^T X_{k+1} A_{cl} -
  (S + A_{cl}^T X_{k+1} B_{cl}) (R + B_{cl}^T X_{k+1} B_{cl})^+ (S + A_{cl}^T X_{k+1} B_{cl})^T$$
from `\eqref{ricatti}` (`4_Framework_attack.tex:44-46`). -/
noncomputable def greStep (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Xnext : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Q + Aclᵀ * Xnext * Acl -
    greCross Acl Bcl S Xnext * (greHessian Bcl R Xnext).pinv * (greCross Acl Bcl S Xnext)ᵀ

theorem greStep_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Xnext : Matrix nx nx ℝ) :
    greStep Acl Bcl Q S R Xnext =
      Q + Aclᵀ * Xnext * Acl -
        greCross Acl Bcl S Xnext * (greHessian Bcl R Xnext).pinv *
          (greCross Acl Bcl S Xnext)ᵀ := by rfl

/-- Single-step DP state-feedback gain matrix
$K_k = (R + B_{cl}^T X_{k+1} B_{cl})^+ (S + A_{cl}^T X_{k+1} B_{cl})^T$ from Theorem 4.1
(`4_Framework_attack.tex:43`). -/
noncomputable def greGainStep (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) : Matrix na nx ℝ :=
  (greHessian Bcl R Xnext).pinv * (greCross Acl Bcl S Xnext)ᵀ

theorem greGainStep_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) :
    greGainStep Acl Bcl S R Xnext =
      (greHessian Bcl R Xnext).pinv * (greCross Acl Bcl S Xnext)ᵀ := by rfl

/-- Single-step DP nullspace projection matrix
$G_k = I - (R + B_{cl}^T X_{k+1} B_{cl})^+ (R + B_{cl}^T X_{k+1} B_{cl})$ from Theorem 4.1
(`4_Framework_attack.tex:43`). -/
noncomputable def greNullProjStep [DecidableEq na] (Bcl : Matrix nx na ℝ)
    (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) : Matrix na na ℝ :=
  1 - (greHessian Bcl R Xnext).pinv * greHessian Bcl R Xnext

theorem greNullProjStep_def [DecidableEq na] (Bcl : Matrix nx na ℝ)
    (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) :
    greNullProjStep Bcl R Xnext =
      1 - (greHessian Bcl R Xnext).pinv * greHessian Bcl R Xnext := by rfl

/-- Backward iteration count $m \mapsto X_{N_h + 1 - m}$ of the Generalized Riccati Equation
`\eqref{ricatti}` starting from terminal condition $X_{N_h + 1} = 0$. -/
noncomputable def greBackwardIter (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) :
    ℕ → Matrix nx nx ℝ
  | 0 => 0
  | m + 1 => greStep Acl Bcl Q S R (greBackwardIter Acl Bcl Q S R m)

@[simp, grind =]
lemma greBackwardIter_zero (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) :
    greBackwardIter Acl Bcl Q S R 0 = 0 := by rfl

@[simp, grind =]
lemma greBackwardIter_succ (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (m : ℕ) :
    greBackwardIter Acl Bcl Q S R (m + 1) =
      greStep Acl Bcl Q S R (greBackwardIter Acl Bcl Q S R m) := by rfl

/-- Generalized Riccati Equation solution matrix $X_k$ at time step $k$ over horizon $N_h$ with
terminal condition $X_{N_h + 1} = 0$ (`\eqref{ricatti}`, `4_Framework_attack.tex:43-47`). -/
noncomputable def greMatrix (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh k : ℕ) : Matrix nx nx ℝ :=
  greBackwardIter Acl Bcl Q S R (Nh + 1 - k)

theorem greMatrix_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh k : ℕ) :
    greMatrix Acl Bcl Q S R Nh k = greBackwardIter Acl Bcl Q S R (Nh + 1 - k) := by rfl

@[simp, grind =]
lemma greMatrix_terminal (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Nh : ℕ) :
    greMatrix Acl Bcl Q S R Nh (Nh + 1) = 0 := by
  simp [greMatrix]

/-- For every time step $k \le N_h$, `greMatrix` satisfies the backward Generalized Riccati
Equation $X_k = \mathrm{greStep}(X_{k+1})$ (`\eqref{ricatti}`). -/
theorem greMatrix_step (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) {k : ℕ} (hk : k ≤ Nh) :
    greMatrix Acl Bcl Q S R Nh k =
      greStep Acl Bcl Q S R (greMatrix Acl Bcl Q S R Nh (k + 1)) := by
  have hsub : Nh + 1 - k = (Nh + 1 - (k + 1)) + 1 := by omega
  rw [greMatrix, greMatrix, hsub, greBackwardIter_succ]

/-- Feedback gain matrix $K_k = (R + B_{cl}^T X_{k+1} B_{cl})^+ (S^T + B_{cl}^T X_{k+1} A_{cl})$
at time step $k$ (`\eqref{attack_DP}`, `4_Framework_attack.tex:43`). -/
noncomputable def greGain (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh k : ℕ) : Matrix na nx ℝ :=
  greGainStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1))

theorem greGain_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh k : ℕ) :
    greGain Acl Bcl Q S R Nh k =
      greGainStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1)) := by rfl

/-- Nullspace projection matrix
$G_k = I - (R + B_{cl}^T X_{k+1} B_{cl})^+ (R + B_{cl}^T X_{k+1} B_{cl})$ at time step $k$
(`\eqref{attack_DP}`, `4_Framework_attack.tex:43`). -/
noncomputable def greNullProj [DecidableEq na] (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh k : ℕ) : Matrix na na ℝ :=
  greNullProjStep Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1))

theorem greNullProj_def [DecidableEq na] (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh k : ℕ) :
    greNullProj Acl Bcl Q S R Nh k =
      greNullProjStep Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) := by rfl

private lemma isSymm_pinv {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : H.IsSymm) :
    H.pinv.IsSymm := by
  have h1 : Hᴴ.pinv = H.pinvᴴ := Matrix.pinv_conjTranspose H
  rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at h1
  rw [IsSymm, ← h1, hH.eq]

omit [Fintype na] in
theorem isSymm_greHessian (Bcl : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm) :
    (greHessian Bcl R Xnext).IsSymm := by
  rw [IsSymm, greHessian, transpose_add, hR.eq]
  simp [transpose_mul, hX.eq, Matrix.mul_assoc]

theorem isSymm_greStep (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hX : Xnext.IsSymm) :
    (greStep Acl Bcl Q S R Xnext).IsSymm := by
  have hH : (greHessian Bcl R Xnext).pinv.IsSymm :=
    isSymm_pinv (isSymm_greHessian Bcl hR hX)
  rw [IsSymm, greStep, transpose_sub, transpose_add, hQ.eq]
  simp [transpose_mul, hX.eq, hH.eq, Matrix.mul_assoc]

theorem isSymm_greBackwardIter (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (m : ℕ) :
    (greBackwardIter Acl Bcl Q S R m).IsSymm := by
  induction m with
  | zero => exact isSymm_zero
  | succ m ih => exact isSymm_greStep Acl Bcl S hQ hR ih

theorem isSymm_greMatrix (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (Nh k : ℕ) :
    (greMatrix Acl Bcl Q S R Nh k).IsSymm :=
  isSymm_greBackwardIter Acl Bcl S hQ hR (Nh + 1 - k)

end GeneralizedRiccati

/-! ### Theorem 4.1 and Lemma 4.3: Completion of Squares, DP Optimal Policy, and GRE Existence -/

section CompletionOfSquaresAndTheoremDP

variable {nx na : Type*} [Fintype nx] [Fintype na]

/-- Single-step GRE admissibility conditions `\eqref{con_1}` and `\eqref{con_2}`
(`Lemma 4.3`, `4_Framework_attack.tex:78-90`):
1. $R + B_{cl}^T X_{k+1} B_{cl} \succeq 0$ (`\eqref{con_1}`), and
2. $\ker(R + B_{cl}^T X_{k+1} B_{cl}) \subseteq \ker(S + A_{cl}^T X_{k+1} B_{cl})$
   (`\eqref{con_2}`). -/
def IsAdmissibleGREStep (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) : Prop :=
  (greHessian Bcl R Xnext).PosSemidef ∧
    LinearMap.ker (greHessian Bcl R Xnext).mulVecLin ≤
      LinearMap.ker (greCross Acl Bcl S Xnext).mulVecLin

theorem isAdmissibleGREStep_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) :
    IsAdmissibleGREStep Acl Bcl S R Xnext =
      ((greHessian Bcl R Xnext).PosSemidef ∧
        LinearMap.ker (greHessian Bcl R Xnext).mulVecLin ≤
          LinearMap.ker (greCross Acl Bcl S Xnext).mulVecLin) := by rfl

/-- Full-horizon GRE admissibility condition (`Lemma 4.3`, ``,
`4_Framework_attack.tex:78-90`): `\eqref{con_1}` and `\eqref{con_2}` hold at every backward DP
recursion step $0 \le k \le N_h$. -/
def IsAdmissibleGRE (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Nh : ℕ) : Prop :=
  ∀ k ≤ Nh, IsAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1))

theorem isAdmissibleGRE_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Nh : ℕ) :
    IsAdmissibleGRE Acl Bcl Q S R Nh =
      (∀ k ≤ Nh, IsAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1))) := by rfl

/-- Single-step Bellman cost-to-go
$x^T Q x + 2 x^T S a + a^T R a + (A_{cl} x + B_{cl} a)^T X_{k+1} (A_{cl} x + B_{cl} a)$. -/
def greBellmanStepCost (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Xnext : Matrix nx nx ℝ) (x : nx → ℝ) (a : na → ℝ) : ℝ :=
  indefiniteStageCost Q S R x a +
    (Acl *ᵥ x + Bcl *ᵥ a) ⬝ᵥ (Xnext *ᵥ (Acl *ᵥ x + Bcl *ᵥ a))

theorem greBellmanStepCost_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Xnext : Matrix nx nx ℝ) (x : nx → ℝ) (a : na → ℝ) :
    greBellmanStepCost Acl Bcl Q S R Xnext x a =
      indefiniteStageCost Q S R x a +
        (Acl *ᵥ x + Bcl *ᵥ a) ⬝ᵥ (Xnext *ᵥ (Acl *ᵥ x + Bcl *ᵥ a)) := by rfl

/-- Quadratic expansion of the single-step Bellman cost-to-go in terms of `greCross` and
`greHessian`. -/
theorem greBellmanStepCost_expand (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    {Xnext : Matrix nx nx ℝ} (hX : Xnext.IsSymm) (x : nx → ℝ) (a : na → ℝ) :
    greBellmanStepCost Acl Bcl Q S R Xnext x a =
      x ⬝ᵥ ((Q + Aclᵀ * Xnext * Acl) *ᵥ x) +
        2 * (x ⬝ᵥ (greCross Acl Bcl S Xnext *ᵥ a)) +
        a ⬝ᵥ (greHessian Bcl R Xnext *ᵥ a) := by
  have hxx : (Acl *ᵥ x) ⬝ᵥ (Xnext *ᵥ (Acl *ᵥ x)) = x ⬝ᵥ ((Aclᵀ * Xnext * Acl) *ᵥ x) := by
    rw [mulVec_mulVec, mulVec_dotProduct_mulVec, Matrix.mul_assoc]
  have hxa : (Acl *ᵥ x) ⬝ᵥ (Xnext *ᵥ (Bcl *ᵥ a)) = x ⬝ᵥ ((Aclᵀ * Xnext * Bcl) *ᵥ a) := by
    rw [mulVec_mulVec, mulVec_dotProduct_mulVec, Matrix.mul_assoc]
  have hax : (Bcl *ᵥ a) ⬝ᵥ (Xnext *ᵥ (Acl *ᵥ x)) = x ⬝ᵥ ((Aclᵀ * Xnext * Bcl) *ᵥ a) := by
    calc
      (Bcl *ᵥ a) ⬝ᵥ (Xnext *ᵥ (Acl *ᵥ x))
          = (Xnextᵀ *ᵥ (Bcl *ᵥ a)) ⬝ᵥ (Acl *ᵥ x) := by
            rw [dotProduct_mulVec, mulVec_transpose]
      _ = (Acl *ᵥ x) ⬝ᵥ (Xnext *ᵥ (Bcl *ᵥ a)) := by
            rw [hX.eq, dotProduct_comm]
      _ = x ⬝ᵥ ((Aclᵀ * Xnext * Bcl) *ᵥ a) := hxa
  have haa : (Bcl *ᵥ a) ⬝ᵥ (Xnext *ᵥ (Bcl *ᵥ a)) = a ⬝ᵥ ((Bclᵀ * Xnext * Bcl) *ᵥ a) := by
    rw [mulVec_mulVec, mulVec_dotProduct_mulVec, Matrix.mul_assoc]
  rw [greBellmanStepCost, indefiniteStageCost, greCross, greHessian, mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add, hxx, hxa, hax, haa]
  simp only [add_mulVec, dotProduct_add]
  ring

/-- The nullspace projection $G_k = I - H^+ H$ maps every vector into $\ker(H)$. -/
theorem greHessian_mul_greNullProjStep [DecidableEq na] (Bcl : Matrix nx na ℝ)
    (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) :
    greHessian Bcl R Xnext * greNullProjStep Bcl R Xnext = 0 := by
  rw [greNullProjStep, mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self, sub_self]

theorem greHessian_mulVec_greNullProjStep_mulVec [DecidableEq na] (Bcl : Matrix nx na ℝ)
    (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) (w : na → ℝ) :
    greHessian Bcl R Xnext *ᵥ (greNullProjStep Bcl R Xnext *ᵥ w) = 0 := by
  rw [mulVec_mulVec, greHessian_mul_greNullProjStep, zero_mulVec]

private lemma greCross_mul_pinv_mul_greHessian_mulVec
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ)
    (hAdm : IsAdmissibleGREStep Acl Bcl S R Xnext) (w : na → ℝ) :
    (greCross Acl Bcl S Xnext * (greHessian Bcl R Xnext).pinv *
        greHessian Bcl R Xnext) *ᵥ w =
      greCross Acl Bcl S Xnext *ᵥ w := by
  set H := greHessian Bcl R Xnext
  set M := greCross Acl Bcl S Xnext
  have hker : w - (H.pinv * H) *ᵥ w ∈ LinearMap.ker H.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self, sub_self]
  have hMker : w - (H.pinv * H) *ᵥ w ∈ LinearMap.ker M.mulVecLin := hAdm.2 hker
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero, mulVec_mulVec,
    ← Matrix.mul_assoc] at hMker
  exact hMker.symm

private lemma dotProduct_greHessian_mulVec_greGainStep
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm)
    (hAdm : IsAdmissibleGREStep Acl Bcl S R Xnext)
    (x : nx → ℝ) (w : na → ℝ) :
    w ⬝ᵥ (greHessian Bcl R Xnext *ᵥ (greGainStep Acl Bcl S R Xnext *ᵥ x)) =
      x ⬝ᵥ (greCross Acl Bcl S Xnext *ᵥ w) := by
  set H := greHessian Bcl R Xnext
  set M := greCross Acl Bcl S Xnext
  have hH : H.IsSymm := isSymm_greHessian Bcl hR hX
  have hHp : H.pinv.IsSymm := isSymm_pinv hH
  have hcomm : H * H.pinv = H.pinv * H := by
    have h1 : (H.pinv * H)ᵀ = H.pinv * H := by
      have hh := Matrix.isHermitian_pinv_mul H
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hh
    rw [← h1, transpose_mul, hH.eq, hHp.eq]
  calc
    w ⬝ᵥ (H *ᵥ (greGainStep Acl Bcl S R Xnext *ᵥ x))
        = w ⬝ᵥ ((H * H.pinv * Mᵀ) *ᵥ x) := by
          rw [greGainStep, mulVec_mulVec, ← Matrix.mul_assoc]
    _ = w ⬝ᵥ ((H.pinv * H * Mᵀ) *ᵥ x) := by rw [hcomm]
    _ = ((M * H.pinv * H) *ᵥ w) ⬝ᵥ x := by
          have htr : (M * H.pinv * H)ᵀ = H.pinv * H * Mᵀ := by
            simp only [transpose_mul, hH.eq, hHp.eq]
            rw [← Matrix.mul_assoc, hcomm]
          rw [← htr, dotProduct_mulVec, vecMul_transpose]
    _ = (M *ᵥ w) ⬝ᵥ x := by
          rw [greCross_mul_pinv_mul_greHessian_mulVec Acl Bcl S R Xnext hAdm w]
    _ = x ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _

/-- **Single-step DP completion of squares (`Theorem 4.1`, `4_Framework_attack.tex:38-51`)**:
under the GRE admissibility condition `IsAdmissibleGREStep`, the single-step Bellman cost-to-go
decomposes into $x^T X_k x + (a + K_k x)^T (R + B_{cl}^T X_{k+1} B_{cl}) (a + K_k x)$. -/
theorem indefiniteStageCost_completion_of_squares
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm)
    (hAdm : IsAdmissibleGREStep Acl Bcl S R Xnext)
    (x : nx → ℝ) (a : na → ℝ) :
    indefiniteStageCost Q S R x a +
        (Acl *ᵥ x + Bcl *ᵥ a) ⬝ᵥ (Xnext *ᵥ (Acl *ᵥ x + Bcl *ᵥ a)) =
      x ⬝ᵥ (greStep Acl Bcl Q S R Xnext *ᵥ x) +
        (a + greGainStep Acl Bcl S R Xnext *ᵥ x) ⬝ᵥ
          (greHessian Bcl R Xnext *ᵥ (a + greGainStep Acl Bcl S R Xnext *ᵥ x)) := by
  set H := greHessian Bcl R Xnext
  set M := greCross Acl Bcl S Xnext
  set K := greGainStep Acl Bcl S R Xnext
  have hH : H.IsSymm := isSymm_greHessian Bcl hR hX
  have hbell := greBellmanStepCost_expand Acl Bcl Q S R hX x a
  rw [greBellmanStepCost] at hbell
  have haK : a ⬝ᵥ (H *ᵥ (K *ᵥ x)) = x ⬝ᵥ (M *ᵥ a) :=
    dotProduct_greHessian_mulVec_greGainStep Acl Bcl S hR hX hAdm x a
  have hKa : (K *ᵥ x) ⬝ᵥ (H *ᵥ a) = x ⬝ᵥ (M *ᵥ a) := by
    calc
      (K *ᵥ x) ⬝ᵥ (H *ᵥ a) = (Hᵀ *ᵥ (K *ᵥ x)) ⬝ᵥ a := by
        rw [dotProduct_mulVec, mulVec_transpose]
      _ = a ⬝ᵥ (H *ᵥ (K *ᵥ x)) := by rw [hH.eq, dotProduct_comm]
      _ = x ⬝ᵥ (M *ᵥ a) := haK
  have hKK : (K *ᵥ x) ⬝ᵥ (H *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x) := by
    rw [dotProduct_greHessian_mulVec_greGainStep Acl Bcl S hR hX hAdm x (K *ᵥ x)]
    change x ⬝ᵥ (M *ᵥ ((H.pinv * Mᵀ) *ᵥ x)) = x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x)
    rw [mulVec_mulVec, ← Matrix.mul_assoc]
  have hquad :
      (a + K *ᵥ x) ⬝ᵥ (H *ᵥ (a + K *ᵥ x)) =
        a ⬝ᵥ (H *ᵥ a) + 2 * (x ⬝ᵥ (M *ᵥ a)) + x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, haK, hKa, hKK]
    ring
  have hXstep :
      x ⬝ᵥ (greStep Acl Bcl Q S R Xnext *ᵥ x) =
        x ⬝ᵥ ((Q + Aclᵀ * Xnext * Acl) *ᵥ x) - x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x) := by
    rw [greStep, sub_mulVec, dotProduct_sub]
  rw [hbell, hXstep, hquad]
  ring

/-- **Finite-horizon DP completion of squares (`Theorem 4.1`, `4_Framework_attack.tex:38-51`)**:
under `IsAdmissibleGRE`, the cumulative indefinite cost telescopes into the initial state cost
$x[0]^T X_0 x[0]$ plus the sum of non-negative stage squares
$(a[k] + K_k x[k])^T (R + B_{cl}^T X_{k+1} B_{cl}) (a[k] + K_k x[k])$. -/
theorem indefiniteHorizonCost_eq_completion_of_squares
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    let x := controlTrajectory Acl Bcl x₀ a
    indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a =
      x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) +
        ∑ k ∈ Finset.range (Nh + 1),
          (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) ⬝ᵥ
            (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
              (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k)) := by
  intro x
  let V : ℕ → ℝ := fun k ↦ x k ⬝ᵥ (greMatrix Acl Bcl Q S R Nh k *ᵥ x k)
  let sq : ℕ → ℝ := fun k ↦
    (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) ⬝ᵥ
      (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
        (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k))
  have hterm : ∀ k ∈ Finset.range (Nh + 1),
      indefiniteStageCost Q S R (x k) (a k) = (V k - V (k + 1)) + sq k := by
    intro k hk
    have hkle : k ≤ Nh := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hXsymm : (greMatrix Acl Bcl Q S R Nh (k + 1)).IsSymm :=
      isSymm_greMatrix Acl Bcl S hQ hR Nh (k + 1)
    have hstep := indefiniteStageCost_completion_of_squares Acl Bcl Q S hR hXsymm
      (hAdm k hkle) (x k) (a k)
    have hVsucc : V (k + 1) =
        (Acl *ᵥ x k + Bcl *ᵥ a k) ⬝ᵥ
          (greMatrix Acl Bcl Q S R Nh (k + 1) *ᵥ (Acl *ᵥ x k + Bcl *ᵥ a k)) := by
      dsimp only [V, x]
      rw [controlTrajectory_succ]
    have hVk :
        V k = x k ⬝ᵥ (greStep Acl Bcl Q S R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ x k) := by
      dsimp only [V]
      rw [greMatrix_step Acl Bcl Q S R Nh hkle]
    dsimp only [sq, greGain]
    linarith
  rw [indefiniteHorizonCost, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have htele : ∑ k ∈ Finset.range (Nh + 1), (V k - V (k + 1)) = V 0 - V (Nh + 1) := by
    simpa [sub_eq_add_neg] using Finset.sum_range_sub' V (Nh + 1)
  have hVN : V (Nh + 1) = 0 := by
    dsimp only [V]
    rw [greMatrix_terminal, zero_mulVec, dotProduct_zero]
  have hV0 : V 0 = x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) := by
    dsimp only [V, x]
    rw [controlTrajectory_zero]
  rw [htele, hVN, sub_zero, hV0]

/-- State trajectory under the parameterized DP optimal attack policy
$a^*[k] = -K_k x[k] + G_k v[k]$ of `\eqref{attack_DP}` (`4_Framework_attack.tex:40-43`). -/
noncomputable def dpAttackTrajectory [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (v : ℕ → na → ℝ) : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := dpAttackTrajectory Acl Bcl Q S R Nh x₀ v k
    Acl *ᵥ xk +
      Bcl *ᵥ (-(greGain Acl Bcl Q S R Nh k *ᵥ xk) + greNullProj Acl Bcl Q S R Nh k *ᵥ v k)

/-- Parameterized DP optimal attack sequence $a^*[k] = -K_k x[k] + G_k v[k]$ from Theorem 4.1
(`\eqref{attack_DP}`, `4_Framework_attack.tex:40-43`). -/
noncomputable def dpOptimalAttack [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (v : ℕ → na → ℝ) (k : ℕ) : na → ℝ :=
  -(greGain Acl Bcl Q S R Nh k *ᵥ dpAttackTrajectory Acl Bcl Q S R Nh x₀ v k) +
    greNullProj Acl Bcl Q S R Nh k *ᵥ v k

theorem dpOptimalAttack_def [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (v : ℕ → na → ℝ) (k : ℕ) :
    dpOptimalAttack Acl Bcl Q S R Nh x₀ v k =
      -(greGain Acl Bcl Q S R Nh k *ᵥ dpAttackTrajectory Acl Bcl Q S R Nh x₀ v k) +
        greNullProj Acl Bcl Q S R Nh k *ᵥ v k := by rfl

/-- The closed-loop trajectory `controlTrajectory Acl Bcl x₀ (dpOptimalAttack ...)` coincides with
`dpAttackTrajectory`. -/
@[simp, grind =]
theorem controlTrajectory_dpOptimalAttack [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (v : ℕ → na → ℝ) (k : ℕ) :
    controlTrajectory Acl Bcl x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) k =
      dpAttackTrajectory Acl Bcl Q S R Nh x₀ v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [controlTrajectory_succ, ih]
    rfl

/-- Along `dpOptimalAttack`, the feedback expression $a^*[k] + K_k x[k]$ equals
$G_k v[k]$. -/
theorem dpOptimalAttack_add_greGain_mulVec [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) (x₀ : nx → ℝ) (v : ℕ → na → ℝ) (k : ℕ) :
    dpOptimalAttack Acl Bcl Q S R Nh x₀ v k +
        greGain Acl Bcl Q S R Nh k *ᵥ
          controlTrajectory Acl Bcl x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) k =
      greNullProj Acl Bcl Q S R Nh k *ᵥ v k := by
  rw [controlTrajectory_dpOptimalAttack, dpOptimalAttack_def]
  abel

/-- **Theorem 4.1 (``, `4_Framework_attack.tex:38-51`), Part 1**: for every
parameter sequence $v$, the DP attack policy $a^*[k] = -K_k x[k] + G_k v[k]$ achieves the cost
$x[0]^T X_0 x[0]$. -/
theorem thm_DP_cost_eq [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh)
    (x₀ : nx → ℝ) (v : ℕ → na → ℝ) :
    indefiniteHorizonCost Acl Bcl Q S R Nh x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) =
      x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) := by
  rw [indefiniteHorizonCost_eq_completion_of_squares Acl Bcl S hQ hR hAdm x₀
    (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)]
  suffices hsum :
      ∑ k ∈ Finset.range (Nh + 1),
        (dpOptimalAttack Acl Bcl Q S R Nh x₀ v k +
            greGain Acl Bcl Q S R Nh k *ᵥ
              controlTrajectory Acl Bcl x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) k) ⬝ᵥ
          (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
            (dpOptimalAttack Acl Bcl Q S R Nh x₀ v k +
              greGain Acl Bcl Q S R Nh k *ᵥ
                controlTrajectory Acl Bcl x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) k)) = 0 by
    linarith
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [dpOptimalAttack_add_greGain_mulVec, greNullProj,
    greHessian_mulVec_greNullProjStep_mulVec, dotProduct_zero]

/-- **Theorem 4.1 (``, `4_Framework_attack.tex:38-51`), Part 2**: for every attack
sequence $a$, $x[0]^T X_0 x[0] \le \mathrm{indefiniteHorizonCost}\; A_{cl}\; B_{cl}\; Q\; S\; R\;
N_h\; x_0\; a$. -/
theorem thm_DP_le_cost
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) ≤
      indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a := by
  rw [indefiniteHorizonCost_eq_completion_of_squares Acl Bcl S hQ hR hAdm x₀ a]
  suffices hnonneg :
      0 ≤ ∑ k ∈ Finset.range (Nh + 1),
        (a k + greGain Acl Bcl Q S R Nh k *ᵥ controlTrajectory Acl Bcl x₀ a k) ⬝ᵥ
          (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
            (a k + greGain Acl Bcl Q S R Nh k *ᵥ controlTrajectory Acl Bcl x₀ a k)) by
    linarith
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hkle : k ≤ Nh := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (hAdm k hkle).1.dotProduct_mulVec_nonneg _

/-- **Theorem 4.1 (``, `4_Framework_attack.tex:38-51`), Part 3**: an attack sequence
$a$ achieves the minimum cost $x[0]^T X_0 x[0]$ if and only if it satisfies the parameterized DP
feedback law $a[k] = -K_k x[k] + G_k v[k]$ for all $0 \le k \le N_h$. -/
theorem thm_DP_optimal_iff [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    let x := controlTrajectory Acl Bcl x₀ a
    indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a =
        x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) ↔
      ∃ v : ℕ → na → ℝ, ∀ k ≤ Nh,
        a k = -(greGain Acl Bcl Q S R Nh k *ᵥ x k) + greNullProj Acl Bcl Q S R Nh k *ᵥ v k := by
  intro x
  rw [indefiniteHorizonCost_eq_completion_of_squares Acl Bcl S hQ hR hAdm x₀ a]
  have hnonneg : ∀ k ∈ Finset.range (Nh + 1),
      0 ≤ (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) ⬝ᵥ
        (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
          (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k)) := by
    intro k hk
    exact (hAdm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1.dotProduct_mulVec_nonneg _
  constructor
  · intro hcost
    have hsum :
        ∑ k ∈ Finset.range (Nh + 1),
          (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) ⬝ᵥ
            (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
              (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k)) = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
    refine ⟨fun k ↦ a k + greGain Acl Bcl Q S R Nh k *ᵥ x k, fun k hkle ↦ ?_⟩
    have hk : k ∈ Finset.range (Nh + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkle)
    have hzero :
        greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
          (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) = 0 :=
      ((hAdm k hkle).1.dotProduct_mulVec_zero_iff).mp (hall k hk)
    have hproj :
        greNullProj Acl Bcl Q S R Nh k *ᵥ (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) =
          a k + greGain Acl Bcl Q S R Nh k *ᵥ x k := by
      rw [greNullProj, greNullProjStep, sub_mulVec, one_mulVec, ← mulVec_mulVec, hzero,
        mulVec_zero, sub_zero]
    rw [hproj]
    abel
  · rintro ⟨v, hv⟩
    suffices hsum :
        ∑ k ∈ Finset.range (Nh + 1),
          (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) ⬝ᵥ
            (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
              (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k)) = 0 by linarith
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ Nh := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hak : a k + greGain Acl Bcl Q S R Nh k *ᵥ x k =
        greNullProj Acl Bcl Q S R Nh k *ᵥ v k := by
      rw [hv k hkle]
      abel
    rw [hak, greNullProj, greHessian_mulVec_greNullProjStep_mulVec, dotProduct_zero]

/-- **Theorem 4.1 (``, `\eqref{indefinite_formulation}`,
`4_Framework_attack.tex:47`)**: the optimal value
$-\inf_a \mathrm{indefiniteHorizonCost}\; A_{cl}\; B_{cl}\; Q\; S\; R\; N_h\; x_0\; a$ of
`\eqref{indefinite_formulation}` equals $-x[0]^T X_0 x[0]$. -/
theorem thm_DP_indefinite_optimal_value
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh) (x₀ : nx → ℝ) :
    -sInf (Set.range (indefiniteHorizonCost Acl Bcl Q S R Nh x₀)) =
      -(x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀)) := by
  classical
  congr 1
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀), ?_⟩
      ⟨dpOptimalAttack Acl Bcl Q S R Nh x₀ 0,
        thm_DP_cost_eq Acl Bcl S hQ hR hAdm x₀ 0⟩
    rintro _ ⟨a, rfl⟩
    exact thm_DP_le_cost Acl Bcl S hQ hR hAdm x₀ a
  · refine le_csInf ⟨_, ⟨dpOptimalAttack Acl Bcl Q S R Nh x₀ 0, rfl⟩⟩ ?_
    rintro _ ⟨a, rfl⟩
    exact thm_DP_le_cost Acl Bcl S hQ hR hAdm x₀ a

end CompletionOfSquaresAndTheoremDP

end Papers.arxiv_2109_02954

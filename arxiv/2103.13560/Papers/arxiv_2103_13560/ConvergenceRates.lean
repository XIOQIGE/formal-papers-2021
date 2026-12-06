module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.SynchronousPCPM

/-!
# Global Convergence of Synchronous N-Block PCPM

This module formalizes the standing Lipschitz coupling assumptions, admissible step-size bounds,
Young's inequality, Lyapunov descent, residual convergence, and global convergence (Theorem 2.4) of
the synchronous $N$-block Predictor-Corrector Proximal Multiplier (PCPM) algorithm from
`arXiv:2103.13560v1`, in Lean with standard Lean axioms.

## Main declarations

- **Lipschitz coupling, step-size conditions, and saddle-point distance**:
  - `Papers.arxiv_2103_13560.HasLipschitzCoupling`,
    `Papers.arxiv_2103_13560.IsAdmissibleStepSize`,
    `Papers.arxiv_2103_13560.isAdmissibleStepSize_iff_le_min`,
    `Papers.arxiv_2103_13560.exists_isAdmissibleStepSize`,
    `Papers.arxiv_2103_13560.pcpmSaddleDistSq`.
- **Young's inequality, Lyapunov descent, and vanishing residuals**:
  - `Papers.arxiv_2103_13560.inner_le_young_sq`,
    `Papers.arxiv_2103_13560.pcpmIter_x_mem`,
    `Papers.arxiv_2103_13560.pcpm_lyapunov_descent_le`,
    `Papers.arxiv_2103_13560.pcpm_residuals_tendsto_zero`.
- **Global convergence (Theorem 2.4)**:
  - `Papers.arxiv_2103_13560.pcpm_global_convergence`,
    `Papers.arxiv_2103_13560.pcpm_global_convergence_of_hasSlaterCQ`.

## Source correspondence

- Standing Lipschitz assumption (Assumption 2.2, `main.tex` line 245) and admissible step sizes
  `eq: step size` (Equation (18)): `HasLipschitzCoupling`, `IsAdmissibleStepSize`.
- Vector Young inequality `eq: N-PCPM Young's Inequality` (Equation (40)), Lyapunov descent
  `eq: N-PCPM sequence inequality` (Equation (46)), and residual convergence
  `eq: 5 sequence convergence` (Equation (49)): `inner_le_young_sq`,
  `pcpm_lyapunov_descent_le`, `pcpm_residuals_tendsto_zero`.
- Global convergence (`thm: N-PCPM global convergence`, Theorem 2.4, Appendix A.2):
  `pcpm_global_convergence`, `pcpm_global_convergence_of_hasSlaterCQ`.

## Formalization Notes

- In Appendix A.2 (`app: N-PCPM Proof_2`), the squared-norm chain inequalities in
  Equations (50) and (52) (`main.tex` lines 857–862 and 870–876) write
  $\lVert a - c \rVert^2 \le \lVert a - b \rVert^2 + \lVert b - c \rVert^2$, omitting the factor of
  $2$ (or cross term $2\langle a - b, b - c \rangle$). The Lean proof of
  `pcpm_global_convergence` replaces this step with the exact inner-product identity
  $\lVert a - c \rVert^2 - \lVert b - c \rVert^2 - \lVert b - a \rVert^2 =
  2\langle a - b, b - c \rangle$, whose right-hand side vanishes along the convergent subsequence
  since $a - b \to 0$ and $b - c$ is bounded.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

/-! ### 1. Standing Lipschitz Coupling, Step-Size Conditions, and Saddle Distance -/

section AssumptionsAndDistance

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Blockwise Lipschitz continuity (Assumption 2.2, `main.tex:245-247`) of each coupling
inequality summand $g_{ji}$ on $\mathcal{X}_i$ with nonnegative modulus $L_{ji} \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def HasLipschitzCoupling (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (L : Fin M → Fin N → ℝ) : Prop :=
  ∀ (j : Fin M) (i : Fin N), 0 ≤ L j i ∧
    ∀ x₁ ∈ X i, ∀ x₂ ∈ X i, |g j i x₁ - g j i x₂| ≤ L j i * ‖x₁ - x₂‖

theorem hasLipschitzCoupling_def (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (L : Fin M → Fin N → ℝ) :
    HasLipschitzCoupling X g L =
      (∀ (j : Fin M) (i : Fin N), 0 ≤ L j i ∧
        ∀ x₁ ∈ X i, ∀ x₂ ∈ X i, |g j i x₁ - g j i x₂| ≤ L j i * ‖x₁ - x₂‖) := rfl

/-- Admissible synchronous PCPM step-size condition (`eq: step size`, `main.tex:306-308`)
in cleared-denominator form: $\rho > 0$ and $\rho (A_{\max} + M L_{\max}) \le 1 - \varepsilon$,
$\rho (N A_{\max}) \le 1 - \varepsilon$, and $\rho (N L_{\max}) \le 1 - \varepsilon$. -/
@[expose, nolint defsWithUnderscore]
def IsAdmissibleStepSize (N M : ℕ) (aMaxVal lMaxVal ε ρ : ℝ) : Prop :=
  0 < ρ ∧
    ρ * (aMaxVal + (M : ℝ) * lMaxVal) ≤ 1 - ε ∧
    ρ * ((N : ℝ) * aMaxVal) ≤ 1 - ε ∧
    ρ * ((N : ℝ) * lMaxVal) ≤ 1 - ε

theorem isAdmissibleStepSize_def (N M : ℕ) (aMaxVal lMaxVal ε ρ : ℝ) :
    IsAdmissibleStepSize N M aMaxVal lMaxVal ε ρ =
      (0 < ρ ∧
        ρ * (aMaxVal + (M : ℝ) * lMaxVal) ≤ 1 - ε ∧
        ρ * ((N : ℝ) * aMaxVal) ≤ 1 - ε ∧
        ρ * ((N : ℝ) * lMaxVal) ≤ 1 - ε) := rfl

/-- When $N > 0$, $A_{\max} > 0$, and $L_{\max} > 0$, `IsAdmissibleStepSize` coincides with the
explicit minimum ratio bound on $\rho$. -/
theorem isAdmissibleStepSize_iff_le_min {N M : ℕ} {aMaxVal lMaxVal ε ρ : ℝ}
    (hN : 0 < N) (ha : 0 < aMaxVal) (hl : 0 < lMaxVal) :
    IsAdmissibleStepSize N M aMaxVal lMaxVal ε ρ ↔
      0 < ρ ∧
        ρ ≤ min ((1 - ε) / (aMaxVal + (M : ℝ) * lMaxVal))
          (min ((1 - ε) / ((N : ℝ) * aMaxVal)) ((1 - ε) / ((N : ℝ) * lMaxVal))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have h1 : 0 < aMaxVal + (M : ℝ) * lMaxVal := by positivity
  have h2 : 0 < (N : ℝ) * aMaxVal := by positivity
  have h3 : 0 < (N : ℝ) * lMaxVal := by positivity
  rw [isAdmissibleStepSize_def, le_min_iff, le_min_iff, le_div_iff₀ h1, le_div_iff₀ h2,
    le_div_iff₀ h3]

/-- Existence of an admissible step size $\rho > 0$ for any $\varepsilon < 1$ and real bounds
$A_{\max}, L_{\max}$. -/
theorem exists_isAdmissibleStepSize (N M : ℕ) (aMaxVal lMaxVal : ℝ) {ε : ℝ} (hε1 : ε < 1) :
    ∃ ρ : ℝ, IsAdmissibleStepSize N M aMaxVal lMaxVal ε ρ := by
  let D : ℝ := max 1 (max (aMaxVal + (M : ℝ) * lMaxVal)
    (max ((N : ℝ) * aMaxVal) ((N : ℝ) * lMaxVal)))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : aMaxVal + (M : ℝ) * lMaxVal ≤ D :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h2 : (N : ℝ) * aMaxVal ≤ D :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h3 : (N : ℝ) * lMaxVal ≤ D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let ρ : ℝ := (1 - ε) / D
  have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hε1) hD_pos
  have hD_prod : ρ * D = 1 - ε := div_mul_cancel₀ (1 - ε) hD_pos.ne'
  refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h1 hρ_pos.le).trans hD_prod.le
  · exact (mul_le_mul_of_nonneg_left h2 hρ_pos.le).trans hD_prod.le
  · exact (mul_le_mul_of_nonneg_left h3 hρ_pos.le).trans hD_prod.le

/-- Squared primal-dual distance $\sum_{i=1}^N \lVert \mathbf{x}_i - \mathbf{x}_i^* \rVert_2^2 +
\lVert \bm{\lambda} - \bm{\lambda}^* \rVert_2^2 + \lVert \bm{\mu} - \bm{\mu}^* \rVert_2^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pcpmSaddleDistSq (s : PCPMState N m M n) (xStar : BlockVec n)
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M)) : ℝ :=
  blockNormSq (s.x - xStar) + ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2

theorem pcpmSaddleDistSq_def (s : PCPMState N m M n) (xStar : BlockVec n)
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M)) :
    pcpmSaddleDistSq s xStar lamStar muStar =
      blockNormSq (s.x - xStar) + ‖s.lam - lamStar‖ ^ 2 + ‖s.mu - muStar‖ ^ 2 := rfl

theorem pcpmSaddleDistSq_nonneg (s : PCPMState N m M n) (xStar : BlockVec n)
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M)) :
    0 ≤ pcpmSaddleDistSq s xStar lamStar muStar := by
  have h1 : 0 ≤ blockNormSq (s.x - xStar) := blockNormSq_nonneg _
  have h2 : 0 ≤ ‖s.lam - lamStar‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖s.mu - muStar‖ ^ 2 := sq_nonneg _
  linarith [pcpmSaddleDistSq_def s xStar lamStar muStar]

@[simp]
theorem pcpmSaddleDistSq_eq_zero_iff (s : PCPMState N m M n) (xStar : BlockVec n)
    (lamStar : EuclideanSpace ℝ (Fin m)) (muStar : EuclideanSpace ℝ (Fin M)) :
    pcpmSaddleDistSq s xStar lamStar muStar = 0 ↔
      s.x = xStar ∧ s.lam = lamStar ∧ s.mu = muStar := by
  rw [pcpmSaddleDistSq_def]
  have h1 : 0 ≤ blockNormSq (s.x - xStar) := blockNormSq_nonneg _
  have h2 : 0 ≤ ‖s.lam - lamStar‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖s.mu - muStar‖ ^ 2 := sq_nonneg _
  constructor
  · intro hz
    have hb : blockNormSq (s.x - xStar) = 0 := by linarith
    have hl : ‖s.lam - lamStar‖ ^ 2 = 0 := by linarith
    have hm : ‖s.mu - muStar‖ ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (blockNormSq_eq_zero_iff.mp hb),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hl)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm))⟩
  · rintro ⟨hx, hlam, hmu⟩
    simp [hx, hlam, hmu]

end AssumptionsAndDistance

/-! ### 2. Vector Young's Inequality, Lyapunov Descent, and Residual Convergence -/

section LyapunovAndResiduals

/-- **Vector Young's inequality** (`eq: N-PCPM Young's Inequality`, `main.tex:785-787`):
for any vectors $\mathbf{z}_1, \mathbf{z}_2$ in a real inner product space and $\delta \ne 0$,
$\langle \mathbf{z}_1, \mathbf{z}_2 \rangle \le \frac{1}{2\delta^2}\lVert \mathbf{z}_1 \rVert^2
+ \frac{\delta^2}{2}\lVert \mathbf{z}_2 \rVert^2$. -/
theorem inner_le_young_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₁ z₂ : E) {δ : ℝ} (hδ : δ ≠ 0) :
    ⟪z₁, z₂⟫_ℝ ≤ (1 / (2 * δ ^ 2)) * ‖z₁‖ ^ 2 + (δ ^ 2 / 2) * ‖z₂‖ ^ 2 := by
  have hcs : ⟪z₁, z₂⟫_ℝ ≤ ‖z₁‖ * ‖z₂‖ := real_inner_le_norm z₁ z₂
  have hsq : 0 ≤ ((1 / |δ|) * ‖z₁‖ - |δ| * ‖z₂‖) ^ 2 := sq_nonneg _
  have hδ2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
  have hdiv : ((1 / |δ|) * ‖z₁‖ - |δ| * ‖z₂‖) ^ 2 =
      2 * ((1 / (2 * δ ^ 2)) * ‖z₁‖ ^ 2 + (δ ^ 2 / 2) * ‖z₂‖ ^ 2 - ‖z₁‖ * ‖z₂‖) := by
    have habs : |δ| ≠ 0 := abs_ne_zero.mpr hδ
    field_simp [habs, hδ]
    rw [hδ2]; ring
  linarith

private lemma two_mul_inner_le_norm_mul_add_sq {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (z₁ z₂ : E) (u : F) (v : G) {c : ℝ} (hc : 0 ≤ c)
    (hz₁ : ‖z₁‖ ≤ ‖u‖) (hz₂ : ‖z₂‖ ≤ c * ‖v‖) :
    2 * ⟪z₁, z₂⟫_ℝ ≤ c * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hcs : ⟪z₁, z₂⟫_ℝ ≤ ‖z₁‖ * ‖z₂‖ := real_inner_le_norm z₁ z₂
  have hprod : ‖z₁‖ * ‖z₂‖ ≤ c * (‖u‖ * ‖v‖) := by
    calc ‖z₁‖ * ‖z₂‖ ≤ ‖u‖ * (c * ‖v‖) :=
          mul_le_mul hz₁ hz₂ (norm_nonneg z₂) (norm_nonneg u)
      _ = c * (‖u‖ * ‖v‖) := by ring
  have hsq : 2 * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  calc 2 * ⟪z₁, z₂⟫_ℝ ≤ 2 * (c * (‖u‖ * ‖v‖)) := by linarith
    _ = c * (2 * (‖u‖ * ‖v‖)) := by ring
    _ ≤ c * (‖u‖ ^ 2 + ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsq hc

variable {N m M : ℕ} {n : Fin N → ℕ}

/-- Every synchronous PCPM iterate `pcpmIter` with $k \ge 1$ has all primal blocks in
$\mathcal{X}_i$, even when the initial point $\mathbf{x}^0$ is arbitrary. -/
theorem pcpmIter_x_mem
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    {ρ : ℝ} (hρ : 0 < ρ) (s₀ : PCPMState N m M n) {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    (pcpmIter X f A b g ρ s₀ k).x i ∈ X i := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [pcpmIter_succ, pcpmStep_def]
  exact (pcpmPrimalStep_mem_and_isMinOn A _ _ hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont
    (pcpmPredictorNu_mem_nonnegOrthant _ _ _ _) hρ i).1

/-- **One-step Lyapunov descent inequality** (`eq: N-PCPM sequence inequality`,
`main.tex:827-829`): starting from any primal-feasible state
$\mathbf{x} \in \prod_{i=1}^N \mathcal{X}_i$ and an admissible step size $\rho$, the squared
distance to any saddle point drops by at least $\varepsilon$ times the sum of all five squared step
residuals. -/
theorem pcpm_lyapunov_descent_le
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    {ε ρ : ℝ} (hstep : IsAdmissibleStepSize N M (aMax A) (lMax L) ε ρ)
    {s : PCPMState N m M n} (hsx : ∀ i : Fin N, s.x i ∈ X i) :
    let gam := pcpmPredictorGam A b ρ s.x s.lam
    let nu := pcpmPredictorNu g ρ s.x s.mu
    let sNext := pcpmStep X f A b g ρ s
    pcpmSaddleDistSq sNext xStar lamStar muStar ≤
      pcpmSaddleDistSq s xStar lamStar muStar -
        ε * (blockNormSq (sNext.x - s.x) + ‖gam - sNext.lam‖ ^ 2 + ‖nu - sNext.mu‖ ^ 2 +
          ‖gam - s.lam‖ ^ 2 + ‖nu - s.mu‖ ^ 2) := by
  intro gam nu sNext
  have hρ : 0 < ρ := hstep.1
  have hcomb := pcpm_combined_dist_le hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hρ s
  dsimp only at hcomb
  have hnu : nu ∈ nonnegOrthant M := pcpmPredictorNu_mem_nonnegOrthant g ρ s.x s.mu
  have hsNext_mem : ∀ i : Fin N, sNext.x i ∈ X i := fun i ↦
    (pcpmPrimalStep_mem_and_isMinOn A gam s.x hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont
      hnu hρ i).1
  have hcross_A : 2 * ρ * ⟪gam - sNext.lam, linearCoupling A (s.x - sNext.x)⟫_ℝ ≤
      ρ * aMax A * ((N : ℝ) * ‖gam - sNext.lam‖ ^ 2 + blockNormSq (sNext.x - s.x)) := by
    rw [linearCoupling_def, inner_sum, Finset.mul_sum]
    have hterm : ∀ i : Fin N,
        2 * ρ * ⟪gam - sNext.lam, toEuclideanCLM (A i) (s.x i - sNext.x i)⟫_ℝ ≤
          ρ * aMax A * (‖gam - sNext.lam‖ ^ 2 + ‖sNext.x i - s.x i‖ ^ 2) := by
      intro i
      have hAi : ‖toEuclideanCLM (A i) (s.x i - sNext.x i)‖ ≤ aMax A * ‖sNext.x i - s.x i‖ := by
        rw [norm_sub_rev (sNext.x i) (s.x i)]
        exact norm_toEuclideanCLM_apply_le_aMax A i (s.x i - sNext.x i)
      have hin := two_mul_inner_le_norm_mul_add_sq (gam - sNext.lam)
        (toEuclideanCLM (A i) (s.x i - sNext.x i)) (gam - sNext.lam) (sNext.x i - s.x i)
        (aMax_nonneg A) le_rfl hAi
      have hmul := mul_le_mul_of_nonneg_left hin hρ.le
      linarith
    calc ∑ i : Fin N, 2 * ρ * ⟪gam - sNext.lam, toEuclideanCLM (A i) (s.x i - sNext.x i)⟫_ℝ
        ≤ ∑ i : Fin N, ρ * aMax A * (‖gam - sNext.lam‖ ^ 2 + ‖sNext.x i - s.x i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ρ * aMax A * ∑ i : Fin N, (‖gam - sNext.lam‖ ^ 2 + ‖sNext.x i - s.x i‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = ρ * aMax A * ((N : ℝ) * ‖gam - sNext.lam‖ ^ 2 + blockNormSq (sNext.x - s.x)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            blockNormSq_def]
          simp only [Pi.sub_apply]
  have hcross_g : 2 * ρ * ∑ j : Fin M, (nu.ofLp j - sNext.mu.ofLp j) *
        ∑ i : Fin N, (g j i (s.x i) - g j i (sNext.x i)) ≤
      ρ * lMax L * ((N : ℝ) * ‖nu - sNext.mu‖ ^ 2 + (M : ℝ) * blockNormSq (sNext.x - s.x)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin M,
        2 * ρ * ((nu.ofLp j - sNext.mu.ofLp j) *
            ∑ i : Fin N, (g j i (s.x i) - g j i (sNext.x i))) ≤
          ρ * lMax L * ((N : ℝ) * (nu.ofLp j - sNext.mu.ofLp j) ^ 2 +
            blockNormSq (sNext.x - s.x)) := by
      intro j
      rw [Finset.mul_sum, Finset.mul_sum]
      have hinner : ∀ i : Fin N,
          2 * ρ * ((nu.ofLp j - sNext.mu.ofLp j) * (g j i (s.x i) - g j i (sNext.x i))) ≤
            ρ * lMax L * ((nu.ofLp j - sNext.mu.ofLp j) ^ 2 + ‖sNext.x i - s.x i‖ ^ 2) := by
        intro i
        have hLip_ji := (hg_lip j i).2 (s.x i) (hsx i) (sNext.x i) (hsNext_mem i)
        have hL_le : L j i ≤ lMax L := le_lMax (hg_lip j i).1
        have hbd : |g j i (s.x i) - g j i (sNext.x i)| ≤ lMax L * ‖sNext.x i - s.x i‖ := by
          calc |g j i (s.x i) - g j i (sNext.x i)|
              ≤ L j i * ‖s.x i - sNext.x i‖ := hLip_ji
            _ = L j i * ‖sNext.x i - s.x i‖ := by rw [norm_sub_rev]
            _ ≤ lMax L * ‖sNext.x i - s.x i‖ :=
                mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
        have hsc := two_mul_inner_le_norm_mul_add_sq
          (nu.ofLp j - sNext.mu.ofLp j) (g j i (s.x i) - g j i (sNext.x i))
          (nu.ofLp j - sNext.mu.ofLp j) (sNext.x i - s.x i)
          (lMax_nonneg L) le_rfl (by simpa only [Real.norm_eq_abs] using hbd)
        simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hsc
        have hmul := mul_le_mul_of_nonneg_left hsc hρ.le
        linarith
      calc ∑ i : Fin N,
              2 * ρ * ((nu.ofLp j - sNext.mu.ofLp j) * (g j i (s.x i) - g j i (sNext.x i)))
          ≤ ∑ i : Fin N,
              ρ * lMax L * ((nu.ofLp j - sNext.mu.ofLp j) ^ 2 + ‖sNext.x i - s.x i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hinner i
        _ = ρ * lMax L * ∑ i : Fin N,
              ((nu.ofLp j - sNext.mu.ofLp j) ^ 2 + ‖sNext.x i - s.x i‖ ^ 2) := by
            rw [← Finset.mul_sum]
        _ = ρ * lMax L * ((N : ℝ) * (nu.ofLp j - sNext.mu.ofLp j) ^ 2 +
              blockNormSq (sNext.x - s.x)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              blockNormSq_def]
            simp only [Pi.sub_apply]
    calc ∑ j : Fin M,
            2 * ρ * ((nu.ofLp j - sNext.mu.ofLp j) *
              ∑ i : Fin N, (g j i (s.x i) - g j i (sNext.x i)))
        ≤ ∑ j : Fin M,
            ρ * lMax L * ((N : ℝ) * (nu.ofLp j - sNext.mu.ofLp j) ^ 2 +
              blockNormSq (sNext.x - s.x)) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ρ * lMax L * ∑ j : Fin M,
            ((N : ℝ) * (nu.ofLp j - sNext.mu.ofLp j) ^ 2 + blockNormSq (sNext.x - s.x)) := by
          rw [← Finset.mul_sum]
      _ = ρ * lMax L * ((N : ℝ) * ‖nu - sNext.mu‖ ^ 2 + (M : ℝ) * blockNormSq (sNext.x - s.x)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, EuclideanSpace.norm_sq_eq]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have h1_c : ε ≤ 1 - ρ * (aMax A + (M : ℝ) * lMax L) := by linarith [hstep.2.1]
  have h2_c : ε ≤ 1 - ρ * ((N : ℝ) * aMax A) := by linarith [hstep.2.2.1]
  have h3_c : ε ≤ 1 - ρ * ((N : ℝ) * lMax L) := by linarith [hstep.2.2.2]
  have hterm1 : ε * blockNormSq (sNext.x - s.x) ≤
      (1 - ρ * (aMax A + (M : ℝ) * lMax L)) * blockNormSq (sNext.x - s.x) :=
    mul_le_mul_of_nonneg_right h1_c (blockNormSq_nonneg _)
  have hterm2 : ε * ‖gam - sNext.lam‖ ^ 2 ≤ (1 - ρ * ((N : ℝ) * aMax A)) * ‖gam - sNext.lam‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2_c (sq_nonneg _)
  have hterm3 : ε * ‖nu - sNext.mu‖ ^ 2 ≤ (1 - ρ * ((N : ℝ) * lMax L)) * ‖nu - sNext.mu‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h3_c (sq_nonneg _)
  have hε1 : ε ≤ 1 := by
    have hnn : 0 ≤ ρ * (aMax A + (M : ℝ) * lMax L) :=
      mul_nonneg hρ.le (add_nonneg (aMax_nonneg A) (mul_nonneg (Nat.cast_nonneg M) (lMax_nonneg L)))
    linarith [hstep.2.1]
  have hterm4 : ε * ‖gam - s.lam‖ ^ 2 ≤ ‖gam - s.lam‖ ^ 2 := by nlinarith [sq_nonneg ‖gam - s.lam‖]
  have hterm5 : ε * ‖nu - s.mu‖ ^ 2 ≤ ‖nu - s.mu‖ ^ 2 := by nlinarith [sq_nonneg ‖nu - s.mu‖]
  rw [pcpmSaddleDistSq_def, pcpmSaddleDistSq_def]
  linarith [hcomb, hcross_A, hcross_g, hterm1, hterm2, hterm3, hterm4, hterm5]

/-- Lyapunov telescoping convergence of step residuals (`eq: 5 sequence convergence`,
`main.tex:848-850`): for any $0 < \varepsilon$, admissible step
size $\rho$, and saddle point, all five squared step residuals (as well as
$\lVert \bm{\lambda}^{k+1} - \bm{\lambda}^k \rVert_2^2$ and
$\lVert \bm{\mu}^{k+1} - \bm{\mu}^k \rVert_2^2$) vanish as $k \to \infty$. -/
theorem pcpm_residuals_tendsto_zero
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    {ε ρ : ℝ} (hε : 0 < ε) (hstep : IsAdmissibleStepSize N M (aMax A) (lMax L) ε ρ)
    (s₀ : PCPMState N m M n) :
    let seq := pcpmIter X f A b g ρ s₀
    let gam := fun k ↦ pcpmPredictorGam A b ρ (seq k).x (seq k).lam
    let nu := fun k ↦ pcpmPredictorNu g ρ (seq k).x (seq k).mu
    Tendsto (fun k ↦ blockNormSq ((seq (k + 1)).x - (seq k).x)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖gam k - (seq (k + 1)).lam‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖nu k - (seq (k + 1)).mu‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖gam k - (seq k).lam‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖nu k - (seq k).mu‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖(seq (k + 1)).lam - (seq k).lam‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖(seq (k + 1)).mu - (seq k).mu‖ ^ 2) atTop (𝓝 0) := by
  intro seq gam nu
  let V : ℕ → ℝ := fun k ↦ pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar
  let R : ℕ → ℝ := fun k ↦
    blockNormSq ((seq (k + 1)).x - (seq k).x) + ‖gam k - (seq (k + 1)).lam‖ ^ 2 +
      ‖nu k - (seq (k + 1)).mu‖ ^ 2 + ‖gam k - (seq k).lam‖ ^ 2 + ‖nu k - (seq k).mu‖ ^ 2
  have hR_nn : ∀ k, 0 ≤ R k := fun k ↦ by
    have h1 := blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x)
    have h2 : 0 ≤ ‖gam k - (seq (k + 1)).lam‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖nu k - (seq (k + 1)).mu‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖gam k - (seq k).lam‖ ^ 2 := sq_nonneg _
    have h5 : 0 ≤ ‖nu k - (seq k).mu‖ ^ 2 := sq_nonneg _
    dsimp only [R]; linarith
  have hstep_drop : ∀ k, V (k + 1) ≤ V k - ε * R (k + 1) := fun k ↦ by
    have hmem : ∀ i : Fin N, (seq (k + 1)).x i ∈ X i := fun i ↦
      pcpmIter_x_mem A b hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hstep.1 s₀
        (Nat.succ_pos k) i
    exact pcpm_lyapunov_descent_le hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hg_lip
      hstep hmem
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun k ↦ by
    have := hstep_drop k
    have hnn := mul_nonneg hε.le (hR_nn (k + 1))
    linarith
  have hV_bdd : BddBelow (Set.range V) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact pcpmSaddleDistSq_nonneg _ _ _ _⟩
  have hV_lim : Tendsto V atTop (𝓝 (⨅ k, V k)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_shift : Tendsto (fun k ↦ V (k + 1)) atTop (𝓝 (⨅ k, V k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hV_lim
  have hV_diff : Tendsto (fun k ↦ V k - V (k + 1)) atTop (𝓝 0) := by
    simpa only [sub_self] using hV_lim.sub hV_shift
  have hR_shift_zero : Tendsto (fun k ↦ R (k + 1)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k ↦ (V k - V (k + 1)) / ε) atTop (𝓝 (0 / ε)) :=
      hV_diff.div_const ε
    rw [zero_div] at hbound
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun k ↦ hR_nn (k + 1)) fun k ↦ by
        rw [le_div_iff₀ hε]; linarith [hstep_drop k]
  have hR_zero : Tendsto R atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp hR_shift_zero
  have h1 : Tendsto (fun k ↦ blockNormSq ((seq (k + 1)).x - (seq k).x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_zero
      (fun k ↦ blockNormSq_nonneg _) fun k ↦ by
        have : 0 ≤ ‖gam k - (seq (k + 1)).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq (k + 1)).mu‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖gam k - (seq k).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq k).mu‖ ^ 2 := sq_nonneg _
        dsimp only [R]; linarith
  have h2 : Tendsto (fun k ↦ ‖gam k - (seq (k + 1)).lam‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_zero
      (fun k ↦ sq_nonneg _) fun k ↦ by
        have := blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x)
        have : 0 ≤ ‖nu k - (seq (k + 1)).mu‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖gam k - (seq k).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq k).mu‖ ^ 2 := sq_nonneg _
        dsimp only [R]; linarith
  have h3 : Tendsto (fun k ↦ ‖nu k - (seq (k + 1)).mu‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_zero
      (fun k ↦ sq_nonneg _) fun k ↦ by
        have := blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x)
        have : 0 ≤ ‖gam k - (seq (k + 1)).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖gam k - (seq k).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq k).mu‖ ^ 2 := sq_nonneg _
        dsimp only [R]; linarith
  have h4 : Tendsto (fun k ↦ ‖gam k - (seq k).lam‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_zero
      (fun k ↦ sq_nonneg _) fun k ↦ by
        have := blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x)
        have : 0 ≤ ‖gam k - (seq (k + 1)).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq (k + 1)).mu‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq k).mu‖ ^ 2 := sq_nonneg _
        dsimp only [R]; linarith
  have h5 : Tendsto (fun k ↦ ‖nu k - (seq k).mu‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR_zero
      (fun k ↦ sq_nonneg _) fun k ↦ by
        have := blockNormSq_nonneg ((seq (k + 1)).x - (seq k).x)
        have : 0 ≤ ‖gam k - (seq (k + 1)).lam‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖nu k - (seq (k + 1)).mu‖ ^ 2 := sq_nonneg _
        have : 0 ≤ ‖gam k - (seq k).lam‖ ^ 2 := sq_nonneg _
        dsimp only [R]; linarith
  have h6 : Tendsto (fun k ↦ ‖(seq (k + 1)).lam - (seq k).lam‖ ^ 2) atTop (𝓝 0) := by
    have htri : Tendsto (fun k ↦
        2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 + 2 * ‖gam k - (seq k).lam‖ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (h2.const_mul 2).add (h4.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htri
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    have hnorm : ‖(seq (k + 1)).lam - (seq k).lam‖ ≤
        ‖gam k - (seq k).lam‖ + ‖gam k - (seq (k + 1)).lam‖ := by
      rw [show (seq (k + 1)).lam - (seq k).lam =
        (gam k - (seq k).lam) - (gam k - (seq (k + 1)).lam) by abel]
      exact norm_sub_le _ _
    have hsq : (‖gam k - (seq k).lam‖ + ‖gam k - (seq (k + 1)).lam‖) ^ 2 ≤
        2 * ‖gam k - (seq (k + 1)).lam‖ ^ 2 + 2 * ‖gam k - (seq k).lam‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gam k - (seq k).lam‖ - ‖gam k - (seq (k + 1)).lam‖)]
    nlinarith [norm_nonneg ((seq (k + 1)).lam - (seq k).lam)]
  have h7 : Tendsto (fun k ↦ ‖(seq (k + 1)).mu - (seq k).mu‖ ^ 2) atTop (𝓝 0) := by
    have htri : Tendsto (fun k ↦
        2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 + 2 * ‖nu k - (seq k).mu‖ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (h3.const_mul 2).add (h5.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htri
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    have hnorm : ‖(seq (k + 1)).mu - (seq k).mu‖ ≤
        ‖nu k - (seq k).mu‖ + ‖nu k - (seq (k + 1)).mu‖ := by
      rw [show (seq (k + 1)).mu - (seq k).mu =
        (nu k - (seq k).mu) - (nu k - (seq (k + 1)).mu) by abel]
      exact norm_sub_le _ _
    have hsq : (‖nu k - (seq k).mu‖ + ‖nu k - (seq (k + 1)).mu‖) ^ 2 ≤
        2 * ‖nu k - (seq (k + 1)).mu‖ ^ 2 + 2 * ‖nu k - (seq k).mu‖ ^ 2 := by
      nlinarith [sq_nonneg (‖nu k - (seq k).mu‖ - ‖nu k - (seq (k + 1)).mu‖)]
    nlinarith [norm_nonneg ((seq (k + 1)).mu - (seq k).mu)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end LyapunovAndResiduals

/-! ### 3. Global Convergence (Theorem 2.4) -/

section GlobalConvergence

variable {N m M : ℕ} {n : Fin N → ℕ}

private lemma tendsto_zero_of_norm_sq_tendsto_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} (hf : Tendsto (fun k ↦ ‖f k‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖f k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hf
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma inner_sub_sq_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 - ‖b - a‖ ^ 2 = 2 * ⟪a - b, b - c⟫_ℝ := by
  have h := norm_add_sq_real (a - b) (b - c)
  rw [show (a - b) + (b - c) = a - c by abel] at h
  rw [norm_sub_rev b a]
  linarith

private lemma antitone_pcpmSaddleDistSq_succ
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    {ε ρ : ℝ} (hε : 0 < ε) (hstep : IsAdmissibleStepSize N M (aMax A) (lMax L) ε ρ)
    (s₀ : PCPMState N m M n) :
    Antitone (fun k ↦ pcpmSaddleDistSq (pcpmIter X f A b g ρ s₀ (k + 1)) xStar lamStar muStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hmem : ∀ i : Fin N, (pcpmIter X f A b g ρ s₀ (k + 1)).x i ∈ X i := fun i ↦
      pcpmIter_x_mem A b hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hstep.1 s₀
        (Nat.succ_pos k) i
    have hdesc := pcpm_lyapunov_descent_le hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont
      hg_lip hstep hmem
    have h1 := blockNormSq_nonneg
      ((pcpmStep X f A b g ρ (pcpmIter X f A b g ρ s₀ (k + 1))).x -
        (pcpmIter X f A b g ρ s₀ (k + 1)).x)
    have h2 : 0 ≤ ‖pcpmPredictorGam A b ρ (pcpmIter X f A b g ρ s₀ (k + 1)).x
        (pcpmIter X f A b g ρ s₀ (k + 1)).lam -
      (pcpmStep X f A b g ρ (pcpmIter X f A b g ρ s₀ (k + 1))).lam‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖pcpmPredictorNu g ρ (pcpmIter X f A b g ρ s₀ (k + 1)).x
        (pcpmIter X f A b g ρ s₀ (k + 1)).mu -
      (pcpmStep X f A b g ρ (pcpmIter X f A b g ρ s₀ (k + 1))).mu‖ ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ‖pcpmPredictorGam A b ρ (pcpmIter X f A b g ρ s₀ (k + 1)).x
        (pcpmIter X f A b g ρ s₀ (k + 1)).lam -
      (pcpmIter X f A b g ρ s₀ (k + 1)).lam‖ ^ 2 := sq_nonneg _
    have h5 : 0 ≤ ‖pcpmPredictorNu g ρ (pcpmIter X f A b g ρ s₀ (k + 1)).x
        (pcpmIter X f A b g ρ s₀ (k + 1)).mu -
      (pcpmIter X f A b g ρ s₀ (k + 1)).mu‖ ^ 2 := sq_nonneg _
    change pcpmSaddleDistSq (pcpmStep X f A b g ρ (pcpmIter X f A b g ρ s₀ (k + 1)))
      xStar lamStar muStar ≤ _
    nlinarith

/-- **Global convergence of synchronous $N$-block PCPM** (Theorem 2.4,
`thm: N-PCPM global convergence`, `main.tex:304-311`): given a saddle point, nonempty closed
convex block sets $\mathcal{X}_i$, continuous convex block objectives and Lipschitz convex coupling
functions, and an admissible step size $\rho$, every trajectory from an arbitrary starting point
$(\mathbf{x}^0, \bm{\lambda}^0, \bm{\mu}^0)$ converges to a saddle point
$(\mathbf{x}^\infty, \bm{\lambda}^\infty, \bm{\mu}^\infty)$. -/
theorem pcpm_global_convergence
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    {xStar : BlockVec n} {lamStar : EuclideanSpace ℝ (Fin m)}
    {muStar : EuclideanSpace ℝ (Fin M)}
    (hs : IsSaddlePoint X f A b g xStar lamStar muStar)
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    {ε ρ : ℝ} (hε : 0 < ε) (hstep : IsAdmissibleStepSize N M (aMax A) (lMax L) ε ρ)
    (s₀ : PCPMState N m M n) :
    ∃ (xInf : BlockVec n) (lamInf : EuclideanSpace ℝ (Fin m)) (muInf : EuclideanSpace ℝ (Fin M)),
      IsSaddlePoint X f A b g xInf lamInf muInf ∧
      Tendsto (fun k ↦ pcpmSaddleDistSq (pcpmIter X f A b g ρ s₀ k) xInf lamInf muInf)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (pcpmIter X f A b g ρ s₀ k).x) atTop (𝓝 xInf) ∧
      Tendsto (fun k ↦ (pcpmIter X f A b g ρ s₀ k).lam) atTop (𝓝 lamInf) ∧
      Tendsto (fun k ↦ (pcpmIter X f A b g ρ s₀ k).mu) atTop (𝓝 muInf) := by
  let seq := pcpmIter X f A b g ρ s₀
  let gam := fun k ↦ pcpmPredictorGam A b ρ (seq k).x (seq k).lam
  let nu := fun k ↦ pcpmPredictorNu g ρ (seq k).x (seq k).mu
  have hρ : 0 < ρ := hstep.1
  have hV_anti := antitone_pcpmSaddleDistSq_succ hs hX_ne hX_closed hf_conv hf_cont hg_conv
    hg_cont hg_lip hε hstep s₀
  let R₀ : ℝ := Real.sqrt (pcpmSaddleDistSq (seq 1) xStar lamStar muStar)
  have hbdd_dist : ∀ k : ℕ,
      pcpmSaddleDistSq (seq (k + 1)) xStar lamStar muStar ≤ R₀ ^ 2 := fun k ↦ by
    rw [Real.sq_sqrt (pcpmSaddleDistSq_nonneg _ _ _ _)]
    exact hV_anti (Nat.zero_le k)
  let tuple : ℕ → BlockVec n × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M) :=
    fun k ↦ ((seq (k + 1)).x, (seq (k + 1)).lam, (seq (k + 1)).mu)
  let center : BlockVec n × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin M) :=
    (xStar, lamStar, muStar)
  have hmem_ball : ∀ k : ℕ, tuple k ∈ Metric.closedBall center R₀ := fun k ↦ by
    have hbd := hbdd_dist k
    rw [pcpmSaddleDistSq_def] at hbd
    have hx_le : ∀ i : Fin N, ‖(seq (k + 1)).x i - xStar i‖ ≤ R₀ := fun i ↦ by
      have hi : ‖(seq (k + 1)).x i - xStar i‖ ^ 2 ≤ blockNormSq ((seq (k + 1)).x - xStar) :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(seq (k + 1)).x j - xStar j‖) (Finset.mem_univ i)
      have hsq : ‖(seq (k + 1)).x i - xStar i‖ ^ 2 ≤ R₀ ^ 2 := by
        linarith [sq_nonneg ‖(seq (k + 1)).lam - lamStar‖, sq_nonneg ‖(seq (k + 1)).mu - muStar‖]
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    have hlam_le : ‖(seq (k + 1)).lam - lamStar‖ ≤ R₀ := by
      have hsq : ‖(seq (k + 1)).lam - lamStar‖ ^ 2 ≤ R₀ ^ 2 := by
        linarith [blockNormSq_nonneg ((seq (k + 1)).x - xStar),
          sq_nonneg ‖(seq (k + 1)).mu - muStar‖]
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    have hmu_le : ‖(seq (k + 1)).mu - muStar‖ ≤ R₀ := by
      have hsq : ‖(seq (k + 1)).mu - muStar‖ ^ 2 ≤ R₀ ^ 2 := by
        linarith [blockNormSq_nonneg ((seq (k + 1)).x - xStar),
          sq_nonneg ‖(seq (k + 1)).lam - lamStar‖]
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _)).2
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
      intro i; exact (dist_eq_norm _ _).trans_le (hx_le i)
    · exact (dist_eq_norm _ _).trans_le hlam_le
    · exact (dist_eq_norm _ _).trans_le hmu_le
  obtain ⟨⟨xInf, lamInf, muInf⟩, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall center R₀).tendsto_subseq hmem_ball
  have hx_sub : Tendsto (fun j ↦ (seq (φ j + 1)).x) atTop (𝓝 xInf) :=
    continuous_fst.continuousAt.tendsto.comp hφ_tendsto
  have hlam_sub : Tendsto (fun j ↦ (seq (φ j + 1)).lam) atTop (𝓝 lamInf) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_tendsto)
  have hmu_sub : Tendsto (fun j ↦ (seq (φ j + 1)).mu) atTop (𝓝 muInf) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_tendsto)
  obtain ⟨hres_x, hres_gam_lam, hres_nu_mu, _, _, hres_lam, hres_mu⟩ :=
    pcpm_residuals_tendsto_zero hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont
      hg_lip hε hstep s₀
  have hx_diff_zero : Tendsto (fun k ↦ (seq (k + 1)).x - (seq k).x) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_zero_of_norm_sq_tendsto_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres_x
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(seq (k + 1)).x j - (seq k).x j‖)
      (Finset.mem_univ i)
  have hgam_lam_zero : Tendsto (fun k ↦ gam k - (seq (k + 1)).lam) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hres_gam_lam
  have hnu_mu_zero : Tendsto (fun k ↦ nu k - (seq (k + 1)).mu) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hres_nu_mu
  have hlam_diff_zero : Tendsto (fun k ↦ (seq (k + 1)).lam - (seq k).lam) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hres_lam
  have hmu_diff_zero : Tendsto (fun k ↦ (seq (k + 1)).mu - (seq k).mu) atTop (𝓝 0) :=
    tendsto_zero_of_norm_sq_tendsto_zero hres_mu
  have hgam_sub : Tendsto (fun j ↦ gam (φ j)) atTop (𝓝 lamInf) := by
    have h := hlam_sub.add (hgam_lam_zero.comp hφ_mono.tendsto_atTop)
    simp only [add_zero] at h
    exact h.congr fun j ↦ by simp [add_sub_cancel]
  have hnu_sub : Tendsto (fun j ↦ nu (φ j)) atTop (𝓝 muInf) := by
    have h := hmu_sub.add (hnu_mu_zero.comp hφ_mono.tendsto_atTop)
    simp only [add_zero] at h
    exact h.congr fun j ↦ by simp [add_sub_cancel]
  have hxInf_mem : ∀ i : Fin N, xInf i ∈ X i := fun i ↦
    (hX_closed i).mem_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hx_sub)
      (Eventually.of_forall fun j ↦
        pcpmIter_x_mem A b hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hρ s₀
          (Nat.succ_pos (φ j)) i)
  have hmuInf_mem : muInf ∈ nonnegOrthant M :=
    (isClosed_nonnegOrthant M).mem_of_tendsto hmu_sub (Eventually.of_forall fun j ↦ by
      rw [show seq (φ j + 1) = pcpmStep X f A b g ρ (seq (φ j)) from rfl, pcpmStep_def]
      exact pcpmCorrectorMu_mem_nonnegOrthant _ _ _ _)
  have hmin_sad : ∀ x : BlockVec n, (∀ i : Fin N, x i ∈ X i) →
      lagrangian f A b g xInf lamInf muInf ≤ lagrangian f A b g x lamInf muInf := by
    intro x hx
    have hineq : ∀ j : ℕ,
        2 * ρ * (lagrangian f A b g (seq (φ j + 1)).x (gam (φ j)) (nu (φ j)) -
          lagrangian f A b g x (gam (φ j)) (nu (φ j))) ≤
        ∑ i : Fin N, 2 * ⟪(seq (φ j)).x i - (seq (φ j + 1)).x i,
          (seq (φ j + 1)).x i - x i⟫_ℝ := by
      intro j
      have hnu_j : nu (φ j) ∈ nonnegOrthant M := pcpmPredictorNu_mem_nonnegOrthant _ _ _ _
      have hblock : ∀ i : Fin N,
          2 * ρ * ((f i ((seq (φ j + 1)).x i) +
              ⟪gam (φ j), toEuclideanCLM (A i) ((seq (φ j + 1)).x i)⟫_ℝ +
              ∑ r : Fin M, (nu (φ j)).ofLp r * g r i ((seq (φ j + 1)).x i)) -
            (f i (x i) + ⟪gam (φ j), toEuclideanCLM (A i) (x i)⟫_ℝ +
              ∑ r : Fin M, (nu (φ j)).ofLp r * g r i (x i))) ≤
            ‖(seq (φ j)).x i - x i‖ ^ 2 - ‖(seq (φ j + 1)).x i - x i‖ ^ 2 -
              ‖(seq (φ j + 1)).x i - (seq (φ j)).x i‖ ^ 2 := fun i ↦ by
        have hstep_i := pcpmPrimalStep_mem_and_isMinOn A (gam (φ j)) (seq (φ j)).x
          hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hnu_j hρ i
        have hconv_i := convexOn_pcpmBlockNonProx A (gam (φ j)) hnu_j i
          (hf_conv i) (fun r ↦ hg_conv r i)
        exact prox_min_three_point_le hconv_i hρ hstep_i.1 hstep_i.2 (hx i)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblock i
      rw [← Finset.mul_sum] at hsum
      have hsum_lhs : (∑ i : Fin N,
            ((f i ((seq (φ j + 1)).x i) +
                ⟪gam (φ j), toEuclideanCLM (A i) ((seq (φ j + 1)).x i)⟫_ℝ +
                ∑ r : Fin M, (nu (φ j)).ofLp r * g r i ((seq (φ j + 1)).x i)) -
              (f i (x i) + ⟪gam (φ j), toEuclideanCLM (A i) (x i)⟫_ℝ +
                ∑ r : Fin M, (nu (φ j)).ofLp r * g r i (x i)))) =
          lagrangian f A b g (seq (φ j + 1)).x (gam (φ j)) (nu (φ j)) -
            lagrangian f A b g x (gam (φ j)) (nu (φ j)) := by
        have hswap : ∀ z : BlockVec n,
            (∑ i : Fin N, ∑ r : Fin M, (nu (φ j)).ofLp r * g r i (z i)) =
              ∑ r : Fin M, (nu (φ j)).ofLp r * ∑ i : Fin N, g r i (z i) := fun z ↦ by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_add_distrib, ← inner_sum, ← linearCoupling_def, hswap]
        rw [lagrangian_def, lagrangian_def, inner_sub_right, inner_sub_right]; ring
      rw [hsum_lhs] at hsum
      refine hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact inner_sub_sq_identity ((seq (φ j)).x i) ((seq (φ j + 1)).x i) (x i)
    have hlim_lhs : Tendsto (fun j ↦
        2 * ρ * (lagrangian f A b g (seq (φ j + 1)).x (gam (φ j)) (nu (φ j)) -
          lagrangian f A b g x (gam (φ j)) (nu (φ j)))) atTop
        (𝓝 (2 * ρ * (lagrangian f A b g xInf lamInf muInf -
          lagrangian f A b g x lamInf muInf))) := by
      have hL1 : Tendsto
          (fun j ↦ lagrangian f A b g (seq (φ j + 1)).x (gam (φ j)) (nu (φ j)))
          atTop (𝓝 (lagrangian f A b g xInf lamInf muInf)) := by
        simp_rw [lagrangian_def]
        have hsum_f : Tendsto (fun j ↦ ∑ i : Fin N, f i ((seq (φ j + 1)).x i)) atTop
            (𝓝 (∑ i : Fin N, f i (xInf i))) := by
          have hfin : ∀ s : Finset (Fin N), Tendsto
              (fun j ↦ ∑ i ∈ s, f i ((seq (φ j + 1)).x i)) atTop
              (𝓝 (∑ i ∈ s, f i (xInf i))) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              have ha_tend : Tendsto (fun j ↦ f a ((seq (φ j + 1)).x a)) atTop
                  (𝓝 (f a (xInf a))) := by
                have hc : ContinuousWithinAt (f a) (X a) (xInf a) :=
                  (hf_cont a) (xInf a) (hxInf_mem a)
                exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
                  ⟨(continuous_apply a).continuousAt.tendsto.comp hx_sub,
                    Eventually.of_forall fun j ↦ pcpmIter_x_mem A b hX_ne hX_closed hf_conv hf_cont
                      hg_conv hg_cont hρ s₀ (Nat.succ_pos (φ j)) a⟩)
              exact ha_tend.add ih
          exact hfin Finset.univ
        have hlin_tend : Tendsto (fun j ↦ linearCoupling A (seq (φ j + 1)).x - b) atTop
            (𝓝 (linearCoupling A xInf - b)) := by
          simp_rw [linearCoupling_def]
          have hfin : ∀ s : Finset (Fin N), Tendsto
              (fun j ↦ ∑ i ∈ s, toEuclideanCLM (A i) ((seq (φ j + 1)).x i)) atTop
              (𝓝 (∑ i ∈ s, toEuclideanCLM (A i) (xInf i))) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (((toEuclideanCLM (A a)).continuous.continuousAt.tendsto).comp
                ((continuous_apply a).continuousAt.tendsto.comp hx_sub)).add ih
          exact (hfin Finset.univ).sub tendsto_const_nhds
        have hsum_g : Tendsto (fun j ↦ ∑ r : Fin M, (nu (φ j)).ofLp r *
              ∑ i : Fin N, g r i ((seq (φ j + 1)).x i)) atTop
            (𝓝 (∑ r : Fin M, muInf.ofLp r * ∑ i : Fin N, g r i (xInf i))) := by
          have hfinM : ∀ s : Finset (Fin M), Tendsto
              (fun j ↦ ∑ r ∈ s, (nu (φ j)).ofLp r * ∑ i : Fin N, g r i ((seq (φ j + 1)).x i))
              atTop (𝓝 (∑ r ∈ s, muInf.ofLp r * ∑ i : Fin N, g r i (xInf i))) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
            | insert r s hr ih =>
              simp_rw [Finset.sum_insert hr]
              have hnu_r : Tendsto (fun j ↦ (nu (φ j)).ofLp r) atTop (𝓝 (muInf.ofLp r)) :=
                ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) r).continuousAt.tendsto).comp hnu_sub
              have hfinN : ∀ t : Finset (Fin N), Tendsto
                  (fun j ↦ ∑ i ∈ t, g r i ((seq (φ j + 1)).x i)) atTop
                  (𝓝 (∑ i ∈ t, g r i (xInf i))) := fun t ↦ by
                induction t using Finset.induction_on with
                | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
                | insert a t ha iht =>
                  simp_rw [Finset.sum_insert ha]
                  have hga : Tendsto (fun j ↦ g r a ((seq (φ j + 1)).x a)) atTop
                      (𝓝 (g r a (xInf a))) := by
                    have hc : ContinuousWithinAt (g r a) (X a) (xInf a) :=
                      (hg_cont r a) (xInf a) (hxInf_mem a)
                    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
                      ⟨(continuous_apply a).continuousAt.tendsto.comp hx_sub,
                        Eventually.of_forall fun j ↦ pcpmIter_x_mem A b hX_ne hX_closed hf_conv
                          hf_cont hg_conv hg_cont hρ s₀ (Nat.succ_pos (φ j)) a⟩)
                  exact hga.add iht
              exact (hnu_r.mul (hfinN Finset.univ)).add ih
          exact hfinM Finset.univ
        exact (hsum_f.add (hgam_sub.inner hlin_tend)).add hsum_g
      have hL2 : Tendsto (fun j ↦ lagrangian f A b g x (gam (φ j)) (nu (φ j)))
          atTop (𝓝 (lagrangian f A b g x lamInf muInf)) := by
        simp_rw [lagrangian_def]
        refine (tendsto_const_nhds.add (hgam_sub.inner tendsto_const_nhds)).add ?_
        have hfinM : ∀ s : Finset (Fin M), Tendsto
            (fun j ↦ ∑ r ∈ s, (nu (φ j)).ofLp r * ∑ i : Fin N, g r i (x i))
            atTop (𝓝 (∑ r ∈ s, muInf.ofLp r * ∑ i : Fin N, g r i (x i))) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | insert r s hr ih =>
            simp_rw [Finset.sum_insert hr]
            have hcoord : Tendsto (fun j ↦ (nu (φ j)).ofLp r) atTop (𝓝 (muInf.ofLp r)) :=
              ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) r).continuousAt.tendsto).comp hnu_sub
            exact (hcoord.mul tendsto_const_nhds).add ih
        exact hfinM Finset.univ
      exact (hL1.sub hL2).const_mul (2 * ρ)
    have hlim_rhs : Tendsto (fun j ↦
        ∑ i : Fin N, 2 * ⟪(seq (φ j)).x i - (seq (φ j + 1)).x i,
          (seq (φ j + 1)).x i - x i⟫_ℝ) atTop (𝓝 0) := by
      have hfinN : ∀ s : Finset (Fin N), Tendsto (fun j ↦
          ∑ i ∈ s, 2 * ⟪(seq (φ j)).x i - (seq (φ j + 1)).x i,
            (seq (φ j + 1)).x i - x i⟫_ℝ) atTop (𝓝 (∑ _i ∈ s, (0 : ℝ))) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          have ha : Tendsto (fun j ↦ (seq (φ j)).x i - (seq (φ j + 1)).x i) atTop (𝓝 0) := by
            have h := ((tendsto_pi_nhds.mp hx_diff_zero i).comp hφ_mono.tendsto_atTop).neg
            rw [Pi.zero_apply, neg_zero] at h
            refine h.congr fun j ↦ ?_
            dsimp only [Function.comp_apply, Pi.sub_apply]; abel
          have hb : Tendsto (fun j ↦ (seq (φ j + 1)).x i - x i) atTop (𝓝 (xInf i - x i)) :=
            ((tendsto_pi_nhds.mp hx_sub i).sub tendsto_const_nhds)
          have ht : Tendsto (fun j ↦
              (2 : ℝ) * ⟪(seq (φ j)).x i - (seq (φ j + 1)).x i, (seq (φ j + 1)).x i - x i⟫_ℝ)
              atTop (𝓝 0) := by
            simpa only [inner_zero_left, mul_zero] using (ha.inner hb).const_mul (2 : ℝ)
          exact ht.add ih
      simpa only [Finset.sum_const_zero] using hfinN Finset.univ
    have hdiff_le : 2 * ρ * (lagrangian f A b g xInf lamInf muInf -
        lagrangian f A b g x lamInf muInf) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hineq)
    have hle0 : lagrangian f A b g xInf lamInf muInf - lagrangian f A b g x lamInf muInf ≤ 0 :=
      nonpos_of_mul_nonpos_right hdiff_le (by positivity)
    linarith
  have hmax_sad : ∀ lam : EuclideanSpace ℝ (Fin m), ∀ mu ∈ nonnegOrthant M,
      lagrangian f A b g xInf lam mu ≤ lagrangian f A b g xInf lamInf muInf := by
    intro lam mu hmu
    have hineq : ∀ j : ℕ,
        2 * ρ * (lagrangian f A b g (seq (φ j + 1)).x lam mu -
          lagrangian f A b g (seq (φ j + 1)).x (seq (φ j + 1)).lam (seq (φ j + 1)).mu) ≤
        2 * ⟪(seq (φ j)).lam - (seq (φ j + 1)).lam, (seq (φ j + 1)).lam - lam⟫_ℝ +
          2 * ⟪(seq (φ j)).mu - (seq (φ j + 1)).mu, (seq (φ j + 1)).mu - mu⟫_ℝ := fun j ↦ by
      have h3 := dual_prox_three_point_le f A b g hρ (seq (φ j + 1)).x (seq (φ j)).lam
        (seq (φ j)).mu lam hmu
      have heq_lam : pcpmPredictorGam A b ρ (seq (φ j + 1)).x (seq (φ j)).lam =
          (seq (φ j + 1)).lam := rfl
      have heq_mu : pcpmPredictorNu g ρ (seq (φ j + 1)).x (seq (φ j)).mu =
          (seq (φ j + 1)).mu := rfl
      dsimp only at h3
      rw [heq_lam, heq_mu] at h3
      rw [← inner_sub_sq_identity ((seq (φ j)).lam) ((seq (φ j + 1)).lam) lam,
        ← inner_sub_sq_identity ((seq (φ j)).mu) ((seq (φ j + 1)).mu) mu]
      exact h3
    have hsum_f : Tendsto (fun j ↦ ∑ i : Fin N, f i ((seq (φ j + 1)).x i)) atTop
        (𝓝 (∑ i : Fin N, f i (xInf i))) := by
      have hfin : ∀ s : Finset (Fin N), Tendsto
          (fun j ↦ ∑ i ∈ s, f i ((seq (φ j + 1)).x i)) atTop
          (𝓝 (∑ i ∈ s, f i (xInf i))) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have ha_tend : Tendsto (fun j ↦ f a ((seq (φ j + 1)).x a)) atTop
              (𝓝 (f a (xInf a))) := by
            have hc : ContinuousWithinAt (f a) (X a) (xInf a) := (hf_cont a) (xInf a) (hxInf_mem a)
            exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
              ⟨(continuous_apply a).continuousAt.tendsto.comp hx_sub,
                Eventually.of_forall fun j ↦ pcpmIter_x_mem A b hX_ne hX_closed hf_conv hf_cont
                  hg_conv hg_cont hρ s₀ (Nat.succ_pos (φ j)) a⟩)
          exact ha_tend.add ih
      exact hfin Finset.univ
    have hlin_tend : Tendsto (fun j ↦ linearCoupling A (seq (φ j + 1)).x - b) atTop
        (𝓝 (linearCoupling A xInf - b)) := by
      simp_rw [linearCoupling_def]
      have hfin : ∀ s : Finset (Fin N), Tendsto
          (fun j ↦ ∑ i ∈ s, toEuclideanCLM (A i) ((seq (φ j + 1)).x i)) atTop
          (𝓝 (∑ i ∈ s, toEuclideanCLM (A i) (xInf i))) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (((toEuclideanCLM (A a)).continuous.continuousAt.tendsto).comp
            ((continuous_apply a).continuousAt.tendsto.comp hx_sub)).add ih
      exact (hfin Finset.univ).sub tendsto_const_nhds
    have hg_tend : ∀ r : Fin M, Tendsto (fun j ↦ ∑ i : Fin N, g r i ((seq (φ j + 1)).x i)) atTop
        (𝓝 (∑ i : Fin N, g r i (xInf i))) := fun r ↦ by
      have hfinN : ∀ t : Finset (Fin N), Tendsto
          (fun j ↦ ∑ i ∈ t, g r i ((seq (φ j + 1)).x i)) atTop
          (𝓝 (∑ i ∈ t, g r i (xInf i))) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert a t ha iht =>
          simp_rw [Finset.sum_insert ha]
          have hga : Tendsto (fun j ↦ g r a ((seq (φ j + 1)).x a)) atTop
              (𝓝 (g r a (xInf a))) := by
            have hc : ContinuousWithinAt (g r a) (X a) (xInf a) :=
              (hg_cont r a) (xInf a) (hxInf_mem a)
            exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
              ⟨(continuous_apply a).continuousAt.tendsto.comp hx_sub,
                Eventually.of_forall fun j ↦ pcpmIter_x_mem A b hX_ne hX_closed hf_conv
                  hf_cont hg_conv hg_cont hρ s₀ (Nat.succ_pos (φ j)) a⟩)
          exact hga.add iht
      exact hfinN Finset.univ
    have hlim_lhs : Tendsto (fun j ↦
        2 * ρ * (lagrangian f A b g (seq (φ j + 1)).x lam mu -
          lagrangian f A b g (seq (φ j + 1)).x (seq (φ j + 1)).lam (seq (φ j + 1)).mu)) atTop
        (𝓝 (2 * ρ * (lagrangian f A b g xInf lam mu -
          lagrangian f A b g xInf lamInf muInf))) := by
      have hL1 : Tendsto (fun j ↦ lagrangian f A b g (seq (φ j + 1)).x lam mu)
          atTop (𝓝 (lagrangian f A b g xInf lam mu)) := by
        simp_rw [lagrangian_def]
        refine (hsum_f.add (tendsto_const_nhds.inner hlin_tend)).add ?_
        have hfinM : ∀ s : Finset (Fin M), Tendsto
            (fun j ↦ ∑ r ∈ s, mu.ofLp r * ∑ i : Fin N, g r i ((seq (φ j + 1)).x i))
            atTop (𝓝 (∑ r ∈ s, mu.ofLp r * ∑ i : Fin N, g r i (xInf i))) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | insert r s hr ih =>
            simp_rw [Finset.sum_insert hr]
            exact (tendsto_const_nhds.mul (hg_tend r)).add ih
        exact hfinM Finset.univ
      have hL2 : Tendsto
          (fun j ↦ lagrangian f A b g (seq (φ j + 1)).x (seq (φ j + 1)).lam (seq (φ j + 1)).mu)
          atTop (𝓝 (lagrangian f A b g xInf lamInf muInf)) := by
        simp_rw [lagrangian_def]
        refine (hsum_f.add (hlam_sub.inner hlin_tend)).add ?_
        have hfinM : ∀ s : Finset (Fin M), Tendsto
            (fun j ↦ ∑ r ∈ s, (seq (φ j + 1)).mu.ofLp r *
              ∑ i : Fin N, g r i ((seq (φ j + 1)).x i))
            atTop (𝓝 (∑ r ∈ s, muInf.ofLp r * ∑ i : Fin N, g r i (xInf i))) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | insert r s hr ih =>
            simp_rw [Finset.sum_insert hr]
            have hmu_r : Tendsto (fun j ↦ (seq (φ j + 1)).mu.ofLp r) atTop (𝓝 (muInf.ofLp r)) :=
              ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) r).continuousAt.tendsto).comp hmu_sub
            exact (hmu_r.mul (hg_tend r)).add ih
        exact hfinM Finset.univ
      exact (hL1.sub hL2).const_mul (2 * ρ)
    have hlim_rhs : Tendsto (fun j ↦
        (2 : ℝ) * ⟪(seq (φ j)).lam - (seq (φ j + 1)).lam, (seq (φ j + 1)).lam - lam⟫_ℝ +
          (2 : ℝ) * ⟪(seq (φ j)).mu - (seq (φ j + 1)).mu, (seq (φ j + 1)).mu - mu⟫_ℝ)
        atTop (𝓝 0) := by
      have ha1 : Tendsto (fun j ↦ (seq (φ j)).lam - (seq (φ j + 1)).lam) atTop (𝓝 0) := by
        have h := (hlam_diff_zero.comp hφ_mono.tendsto_atTop).neg
        rw [neg_zero] at h
        refine h.congr fun j ↦ ?_
        dsimp only [Function.comp_apply]; abel
      have hb1 : Tendsto (fun j ↦ (seq (φ j + 1)).lam - lam) atTop (𝓝 (lamInf - lam)) :=
        hlam_sub.sub tendsto_const_nhds
      have ha2 : Tendsto (fun j ↦ (seq (φ j)).mu - (seq (φ j + 1)).mu) atTop (𝓝 0) := by
        have h := (hmu_diff_zero.comp hφ_mono.tendsto_atTop).neg
        rw [neg_zero] at h
        refine h.congr fun j ↦ ?_
        dsimp only [Function.comp_apply]; abel
      have hb2 : Tendsto (fun j ↦ (seq (φ j + 1)).mu - mu) atTop (𝓝 (muInf - mu)) :=
        hmu_sub.sub tendsto_const_nhds
      simpa only [inner_zero_left, mul_zero, add_zero] using
        ((ha1.inner hb1).const_mul (2 : ℝ)).add ((ha2.inner hb2).const_mul (2 : ℝ))
    have hdiff_le : 2 * ρ * (lagrangian f A b g xInf lam mu -
        lagrangian f A b g xInf lamInf muInf) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hineq)
    have hle0 : lagrangian f A b g xInf lam mu - lagrangian f A b g xInf lamInf muInf ≤ 0 :=
      nonpos_of_mul_nonpos_right hdiff_le (by positivity)
    linarith
  have hsInf : IsSaddlePoint X f A b g xInf lamInf muInf :=
    ⟨hxInf_mem, hmuInf_mem, hmax_sad, hmin_sad⟩
  have hVInf_anti := antitone_pcpmSaddleDistSq_succ hsInf hX_ne hX_closed hf_conv hf_cont hg_conv
    hg_cont hg_lip hε hstep s₀
  have hVInf_bdd :
      BddBelow (Set.range (fun k ↦ pcpmSaddleDistSq (seq (k + 1)) xInf lamInf muInf)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact pcpmSaddleDistSq_nonneg _ _ _ _⟩
  let ξInf := ⨅ k, pcpmSaddleDistSq (seq (k + 1)) xInf lamInf muInf
  have hVInf_lim : Tendsto (fun k ↦ pcpmSaddleDistSq (seq (k + 1)) xInf lamInf muInf)
      atTop (𝓝 ξInf) := tendsto_atTop_ciInf hVInf_anti hVInf_bdd
  have hsub_zero : Tendsto (fun j ↦ pcpmSaddleDistSq (seq (φ j + 1)) xInf lamInf muInf)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ blockNormSq ((seq (φ j + 1)).x - xInf)) atTop (𝓝 0) := by
      have hfin : ∀ s : Finset (Fin N), Tendsto
          (fun j ↦ ∑ i ∈ s, ‖(seq (φ j + 1)).x i - xInf i‖ ^ 2)
          atTop (𝓝 (∑ _i ∈ s, (0 : ℝ))) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          have hii : Tendsto (fun j ↦ (seq (φ j + 1)).x i - xInf i) atTop (𝓝 0) := by
            have h := (tendsto_pi_nhds.mp hx_sub i).sub (tendsto_const_nhds (x := xInf i))
            rwa [sub_self] at h
          have hsq : Tendsto (fun j ↦ ‖(seq (φ j + 1)).x i - xInf i‖ ^ 2) atTop (𝓝 0) := by
            simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
              (hii.norm.pow 2)
          exact hsq.add ih
      simpa only [blockNormSq_def, Pi.sub_apply, Finset.sum_const_zero] using hfin Finset.univ
    have h2 : Tendsto (fun j ↦ ‖(seq (φ j + 1)).lam - lamInf‖ ^ 2) atTop (𝓝 0) := by
      have hl : Tendsto (fun j ↦ (seq (φ j + 1)).lam - lamInf) atTop (𝓝 0) := by
        have h := hlam_sub.sub (tendsto_const_nhds (x := lamInf))
        rwa [sub_self] at h
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hl.norm.pow 2)
    have h3 : Tendsto (fun j ↦ ‖(seq (φ j + 1)).mu - muInf‖ ^ 2) atTop (𝓝 0) := by
      have hm : Tendsto (fun j ↦ (seq (φ j + 1)).mu - muInf) atTop (𝓝 0) := by
        have h := hmu_sub.sub (tendsto_const_nhds (x := muInf))
        rwa [sub_self] at h
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hm.norm.pow 2)
    simpa only [pcpmSaddleDistSq_def, add_zero] using (h1.add h2).add h3
  have hξ_zero : ξInf = 0 :=
    tendsto_nhds_unique (hVInf_lim.comp hφ_mono.tendsto_atTop) hsub_zero
  rw [hξ_zero] at hVInf_lim
  have hdist_tendsto : Tendsto (fun k ↦ pcpmSaddleDistSq (seq k) xInf lamInf muInf) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hVInf_lim
  have hx_tendsto : Tendsto (fun k ↦ (seq k).x) atTop (𝓝 xInf) := by
    rw [tendsto_pi_nhds]; intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_norm_sq_tendsto_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tendsto
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    have hi : ‖(seq k).x i - xInf i‖ ^ 2 ≤ blockNormSq ((seq k).x - xInf) :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(seq k).x j - xInf j‖) (Finset.mem_univ i)
    rw [pcpmSaddleDistSq_def]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖(seq k).lam - lamInf‖, sq_nonneg ‖(seq k).mu - muInf‖]
  have hlam_tendsto : Tendsto (fun k ↦ (seq k).lam) atTop (𝓝 lamInf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_norm_sq_tendsto_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tendsto
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    rw [pcpmSaddleDistSq_def]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [blockNormSq_nonneg ((seq k).x - xInf), sq_nonneg ‖(seq k).mu - muInf‖]
  have hmu_tendsto : Tendsto (fun k ↦ (seq k).mu) atTop (𝓝 muInf) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_norm_sq_tendsto_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tendsto
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    rw [pcpmSaddleDistSq_def]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [blockNormSq_nonneg ((seq k).x - xInf), sq_nonneg ‖(seq k).lam - lamInf‖]
  exact ⟨xInf, lamInf, muInf, hsInf, hdist_tendsto, hx_tendsto, hlam_tendsto, hmu_tendsto⟩

/-- **Global convergence under Slater's constraint qualification and primal attainment**
(Theorem 2.4, `thm: N-PCPM global convergence`, `main.tex:304-311`):
Slater's relative-interior condition and convexity yield a saddle point via
`exists_isSaddlePoint_of_hasSlaterCQ_of_isPrimalOptimal`, so every synchronous PCPM trajectory
converges globally to a saddle point. -/
theorem pcpm_global_convergence_of_hasSlaterCQ
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {A : ∀ i : Fin N, Matrix (Fin m) (Fin (n i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {g : Fin M → ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {L : Fin M → Fin N → ℝ}
    {xOpt : BlockVec n}
    (hX_ne : ∀ i : Fin N, (X i).Nonempty) (hX_closed : ∀ i : Fin N, IsClosed (X i))
    (hX_conv : ∀ i : Fin N, Convex ℝ (X i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ (X i) (f i))
    (hf_cont : ∀ i : Fin N, ContinuousOn (f i) (X i))
    (hg_conv : ∀ (j : Fin M) (i : Fin N), ConvexOn ℝ (X i) (g j i))
    (hg_cont : ∀ (j : Fin M) (i : Fin N), ContinuousOn (g j i) (X i))
    (hg_lip : HasLipschitzCoupling X g L)
    (hslater : HasSlaterCQ X A b g) (hopt : IsPrimalOptimal X f A b g xOpt)
    {ε ρ : ℝ} (hε : 0 < ε) (hstep : IsAdmissibleStepSize N M (aMax A) (lMax L) ε ρ)
    (s₀ : PCPMState N m M n) :
    ∃ (xInf : BlockVec n) (lamInf : EuclideanSpace ℝ (Fin m)) (muInf : EuclideanSpace ℝ (Fin M)),
      IsSaddlePoint X f A b g xInf lamInf muInf ∧
      Tendsto (fun k ↦ pcpmSaddleDistSq (pcpmIter X f A b g ρ s₀ k) xInf lamInf muInf)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (pcpmIter X f A b g ρ s₀ k).x) atTop (𝓝 xInf) ∧
      Tendsto (fun k ↦ (pcpmIter X f A b g ρ s₀ k).lam) atTop (𝓝 lamInf) ∧
      Tendsto (fun k ↦ (pcpmIter X f A b g ρ s₀ k).mu) atTop (𝓝 muInf) := by
  obtain ⟨lamStar, muStar, hs⟩ :=
    exists_isSaddlePoint_of_hasSlaterCQ_of_isPrimalOptimal hX_conv hf_conv hg_conv hslater hopt
  exact pcpm_global_convergence hs hX_ne hX_closed hf_conv hf_cont hg_conv hg_cont hg_lip
    hε hstep s₀

end GlobalConvergence

end Papers.arxiv_2103_13560

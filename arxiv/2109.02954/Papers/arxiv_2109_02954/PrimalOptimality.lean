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

public import Papers.arxiv_2109_02954.BoundedImpactDP

/-!
# Primal Attack Optimality, Parameterized Closed-Loop Toeplitz Matrices, and KKT Conditions

Formalizes the primal optimality characterization of Section IV.A (`4_Framework_attack.tex:53-75`)
and the Appendix proof of Lemma 4.2 (`proof.tex:72-120`) of Sribalaji C. Anand and André M. H.
Teixeira, *Stealthy Cyber-Attack Design Using Dynamic Programming* (`arXiv:2109.02954v1`):

1. **Parameterized Closed-Loop Feedback Matrices $\mathcal{A}_k$ and $\mathcal{T}_{\alpha v}$
   (`4_Framework_attack.tex:55, 66-74`, `\eqref{toeplitz_rpv}`)**:
   - The time-varying closed-loop state feedback matrix $\mathcal{A}_k = A_{cl} - B_{cl} K_k$
     (`dpClosedLoopA`) and state-transition matrix product
     $\prod_{k=i-1}^{j+1} \mathcal{A}_k$ (`dpTransitionFrom`).
   - Explicit summation formula for the closed-loop trajectory and output under feedback law
     $a[k] = -K_k x[k] + G_k v[k]$ starting from equilibrium $x[0] = 0$.
   - The lower-triangular parameterized block matrix $\mathcal{T}_{\alpha v}$
     (`dpBlockToeplitz`, `\eqref{toeplitz_rpv}`) and the input-output identities
     $\mathbf{y}_\alpha = \mathcal{T}_\alpha \mathbf{a} = \mathcal{T}_{\alpha v} \mathbf{v}$ and
     $\|y_\alpha\|_{\ell_2,[0,N_h]}^2 = \mathbf{v}^T \mathcal{T}_{\alpha v}^T
     \mathcal{T}_{\alpha v} \mathbf{v}$ along `dpOptimalAttack`.
2. **Lemma A.2 (``, `\eqref{opti_KKT}`, `proof.tex:74-90`,
   Jeyakumar–Rubinov–Wu 2007 Proposition 3.3)**:
   - Global minimizer predicate (`IsQCQPGlobalMinimizer`) and five-part Karush–Kuhn–Tucker
     optimality predicate (`IsQCQPKKT`: primal feasibility, dual feasibility, complementary
     slackness, stationarity, and positive semidefinite Hessian) for inequality-constrained
     quadratically constrained quadratic programs (QCQPs).
   - Necessity and sufficiency of the KKT conditions under strict Slater feasibility
     $\exists x_0,\; x_0^T A_1 x_0 + c_1 < 0$ (`isQCQPGlobalMinimizer_of_isQCQPKKT`,
     `exists_isQCQPKKT_of_isQCQPGlobalMinimizer`, `lemma_KKT_iff`).
3. **Lemma 4.2 (``, `4_Framework_attack.tex:57-62` and
   `proof.tex:91-120`)**:
   - Primal optimality predicate `IsOptimalOOGAttack` for `\eqref{opti_oog_primal}` /
     `\eqref{oog_toep}` and its equivalence with `IsQCQPGlobalMinimizer`.
   - Appendix proof steps `\eqref{proof_KKT_1}`, `\eqref{KKT_4_s2}`
     (`dpOptimalAttack_lagrange_quad_eq_zero`), `\eqref{KKT_4_s1}`
     (`dpOptimalAttack_stationarity` and `dpBlockToeplitz_stationarity`), and `\eqref{KKT_p1}`
     (`dpOptimalAttack_isQCQPKKT_of_unit_energy`).
   - Full characterization of primal optimal DP attacks (`lemma_primal_attack_iff`) when
     $0 < \gamma^*$, together with the degenerate $\gamma^* = 0$ counterexample
     (`lemma_primal_attack_zero_gamma_counterexample`) showing that when $\mathcal{T}_p = 0$
     ($\gamma^* = 0$), $\mathbf{v} = 0$ yields an optimal primal attack $\mathbf{a} = 0$ with
     detector energy $0 \ne 1$.

## Main declarations

- `Papers.arxiv_2109_02954.dpClosedLoopA`, `Papers.arxiv_2109_02954.dpTransitionFrom`,
  `Papers.arxiv_2109_02954.dpBlockToeplitz`.
- `Papers.arxiv_2109_02954.stackSignal_dpOptimalAttack_output_eq_dpBlockToeplitz_mulVec`,
  `Papers.arxiv_2109_02954.blockToeplitz_mulVec_stackSignal_dpOptimalAttack`,
  `Papers.arxiv_2109_02954.quad_blockToeplitz_dpOptimalAttack_eq`,
  `Papers.arxiv_2109_02954.l2HorizonEnergy_dpOptimalAttack_eq_quad`.
- `Papers.arxiv_2109_02954.IsQCQPGlobalMinimizer`, `Papers.arxiv_2109_02954.IsQCQPKKT`,
  `Papers.arxiv_2109_02954.isQCQPGlobalMinimizer_of_isQCQPKKT`,
  `Papers.arxiv_2109_02954.exists_isQCQPKKT_of_isQCQPGlobalMinimizer`,
  `Papers.arxiv_2109_02954.lemma_KKT_iff`.
- `Papers.arxiv_2109_02954.IsOptimalOOGAttack`,
  `Papers.arxiv_2109_02954.isOptimalOOGAttack_iff_isQCQPGlobalMinimizer`,
  `Papers.arxiv_2109_02954.dpOptimalAttack_lagrange_quad_eq_zero`,
  `Papers.arxiv_2109_02954.dpOptimalAttack_stationarity`,
  `Papers.arxiv_2109_02954.dpBlockToeplitz_stationarity`,
  `Papers.arxiv_2109_02954.dpOptimalAttack_isQCQPKKT_of_unit_energy`,
  `Papers.arxiv_2109_02954.lemma_primal_attack_of_unit_energy`,
  `Papers.arxiv_2109_02954.lemma_primal_attack_iff`,
  `Papers.arxiv_2109_02954.lemma_primal_attack_zero_gamma_counterexample`.

## Source correspondence

- `\eqref{toeplitz_rpv}` (`4_Framework_attack.tex:55, 66-74`): `dpClosedLoopA`,
  `dpTransitionFrom`, `dpBlockToeplitz`,
  `stackSignal_dpOptimalAttack_output_eq_dpBlockToeplitz_mulVec`,
  `blockToeplitz_mulVec_stackSignal_dpOptimalAttack`,
  `quad_blockToeplitz_dpOptimalAttack_eq`, `l2HorizonEnergy_dpOptimalAttack_eq_quad`.
- Lemma A.2 (``, `\eqref{opti_KKT}`, `proof.tex:74-90`):
  `IsQCQPGlobalMinimizer`, `IsQCQPKKT`, `isQCQPGlobalMinimizer_of_isQCQPKKT`,
  `exists_isQCQPKKT_of_isQCQPGlobalMinimizer`, `lemma_KKT_iff`.
- Lemma 4.2 and Appendix proof (``, `\eqref{proof_KKT_1}`,
  `\eqref{KKT_4_s1}`, `\eqref{KKT_4_s2}`, `\eqref{KKT_p1}`, `4_Framework_attack.tex:57-62` and
  `proof.tex:91-120`): `IsOptimalOOGAttack`, `isOptimalOOGAttack_iff_isQCQPGlobalMinimizer`,
  `dpOptimalAttack_lagrange_quad_eq_zero`, `dpOptimalAttack_stationarity`,
  `dpBlockToeplitz_stationarity`, `dpOptimalAttack_isQCQPKKT_of_unit_energy`,
  `lemma_primal_attack_of_unit_energy`, `lemma_primal_attack_iff`,
  `lemma_primal_attack_zero_gamma_counterexample`.

## Formalization Notes

- In Lemma 4.2 (``, `4_Framework_attack.tex:57-59`), the sufficiency
  direction ($\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1 \implies
  \mathbf{a}$ is optimal for `\eqref{opti_oog_primal}`) proved in the Appendix (`proof.tex:91-120`)
  holds for every dual optimal multiplier $\gamma^* \ge 0$ (`lemma_primal_attack_of_unit_energy`),
  whereas the necessity direction ($\mathbf{a}$ optimal $\implies
  \mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1$) requires $0 < \gamma^*$
  (equivalently $\mathcal{T}_p \ne 0$, `lemma_primal_attack_iff`). In the degenerate case
  $\gamma^* = 0$ ($\mathcal{T}_p = 0$), every feasible attack achieves the optimal objective value
  $0$, so $\mathbf{v} = 0$ produces the DP attack $\mathbf{a} = 0$, which is optimal for
  `\eqref{opti_oog_primal}` while $\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v}
  = 0 \ne 1$ (`lemma_primal_attack_zero_gamma_counterexample`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

private lemma mulVec_dotProduct_mulVec {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix m k ℝ) (x : n → ℝ) (y : k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

/-! ### Section IV.A: Parameterized Closed-Loop Matrices and DP Block Toeplitz -/

section ParameterizedBlockToeplitz

variable {nx na ny : Type*}

/-- Closed-loop state matrix $\mathcal{A}_k \triangleq A_{cl} - B_{cl} K_k$ under time-varying
state-feedback gain $K_k$ (`4_Framework_attack.tex:55`). -/
def dpClosedLoopA [Fintype na] (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (K : ℕ → Matrix na nx ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  Acl - Bcl * K k

theorem dpClosedLoopA_def [Fintype na] (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (K : ℕ → Matrix na nx ℝ) (k : ℕ) :
    dpClosedLoopA Acl Bcl K k = Acl - Bcl * K k := by rfl

variable [Fintype nx]

/-- Time-varying state-transition matrix product
$\Phi(\mathrm{start}, m) = \prod_{k = \mathrm{start} + m - 1}^{\mathrm{start}} \mathcal{A}_k$
over $m$ steps starting at time index `start` (`\eqref{toeplitz_rpv}`,
`4_Framework_attack.tex:66-74`). -/
def dpTransitionFrom [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (K : ℕ → Matrix na nx ℝ) (start : ℕ) : ℕ → Matrix nx nx ℝ
  | 0 => 1
  | m + 1 => dpClosedLoopA Acl Bcl K (start + m) * dpTransitionFrom Acl Bcl K start m

@[simp, grind =]
lemma dpTransitionFrom_zero [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (K : ℕ → Matrix na nx ℝ) (start : ℕ) :
    dpTransitionFrom Acl Bcl K start 0 = 1 := by rfl

@[simp, grind =]
lemma dpTransitionFrom_succ [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (K : ℕ → Matrix na nx ℝ) (start m : ℕ) :
    dpTransitionFrom Acl Bcl K start (m + 1) =
      dpClosedLoopA Acl Bcl K (start + m) * dpTransitionFrom Acl Bcl K start m := by rfl

/-- Closed-loop state trajectory representation under time-varying feedback
$a[k] = -K_k x[k] + G_k v[k]$ starting from equilibrium $x[0] = 0$:
$$x[i] = \sum_{j=0}^{i-1} \left(\prod_{k=i-1}^{j+1} \mathcal{A}_k\right) B_{cl} G_j v[j].$$ -/
theorem dpFeedbackTrajectory_eq_sum [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (K : ℕ → Matrix na nx ℝ) (G : ℕ → Matrix na na ℝ)
    (v : ℕ → na → ℝ) (x : ℕ → nx → ℝ)
    (hx0 : x 0 = 0)
    (hstep : ∀ k, x (k + 1) = dpClosedLoopA Acl Bcl K k *ᵥ x k + (Bcl * G k) *ᵥ v k)
    (i : ℕ) :
    x i =
      ∑ j ∈ Finset.range i,
        (dpTransitionFrom Acl Bcl K (j + 1) (i - 1 - j) * Bcl * G j) *ᵥ v j := by
  induction i with
  | zero => simp [hx0]
  | succ i ih =>
    rw [hstep i, ih, mulVec_sum, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < i := Finset.mem_range.mp hj
      have hsub : i + 1 - 1 - j = (i - 1 - j) + 1 := by omega
      have hidx : (j + 1) + (i - 1 - j) = i := by omega
      rw [hsub, dpTransitionFrom_succ, hidx]
      simp only [← mulVec_mulVec, Matrix.mul_assoc]
    · simp

/-- Explicit convolution formula for `dpAttackTrajectory` starting from equilibrium $x_0 = 0$
(`4_Framework_attack.tex:55, 66-74`). -/
theorem dpAttackTrajectory_eq_sum [DecidableEq nx] [Fintype na] [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) (i : ℕ) :
    let K := greGain Acl Bcl Q S R Nh
    let G := greNullProj Acl Bcl Q S R Nh
    dpAttackTrajectory Acl Bcl Q S R Nh x₀ v i =
      ∑ j ∈ Finset.range i,
        (dpTransitionFrom Acl Bcl K (j + 1) (i - 1 - j) * Bcl * G j) *ᵥ v j := by
  intro K G
  refine dpFeedbackTrajectory_eq_sum Acl Bcl K G v
    (dpAttackTrajectory Acl Bcl Q S R Nh x₀ v) ?_ ?_ i
  · rw [← controlTrajectory_dpOptimalAttack, controlTrajectory_zero]
    exact isAtEquilibrium_iff.mp hx₀
  · intro k
    rw [← controlTrajectory_dpOptimalAttack, controlTrajectory_succ,
      controlTrajectory_dpOptimalAttack, dpOptimalAttack_def, dpClosedLoopA, sub_mulVec,
      mulVec_add, mulVec_neg, ← mulVec_mulVec, ← mulVec_mulVec]
    abel

/-- Lower-triangular parameterized block matrix
$\mathcal{T}_{\alpha v} \in \mathbb{R}^{n_y (N_h + 1) \times n_a (N_h + 1)}$ mapping the stacked
free parameter vector $\mathbf{v}$ to the stacked output $\mathbf{y}_\alpha$ under the DP optimal
attack law $a^*[k] = -K_k x[k] + G_k v[k]$ (`\eqref{toeplitz_rpv}`,
`4_Framework_attack.tex:66-74`). -/
def dpBlockToeplitz [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (K : ℕ → Matrix na nx ℝ) (G : ℕ → Matrix na na ℝ) (Nh : ℕ) :
    Matrix (Fin (Nh + 1) × ny) (Fin (Nh + 1) × na) ℝ :=
  of fun ir jc ↦
    if jc.1.1 = ir.1.1 then
      (D * G ir.1.1) ir.2 jc.2
    else if jc.1.1 < ir.1.1 then
      ((C - D * K ir.1.1) *
        dpTransitionFrom Acl Bcl K (jc.1.1 + 1) (ir.1.1 - 1 - jc.1.1) *
        Bcl * G jc.1.1) ir.2 jc.2
    else
      0

theorem dpBlockToeplitz_def [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (K : ℕ → Matrix na nx ℝ) (G : ℕ → Matrix na na ℝ) (Nh : ℕ) :
    dpBlockToeplitz Acl Bcl C D K G Nh =
      of fun ir jc ↦
        if jc.1.1 = ir.1.1 then
          (D * G ir.1.1) ir.2 jc.2
        else if jc.1.1 < ir.1.1 then
          ((C - D * K ir.1.1) *
            dpTransitionFrom Acl Bcl K (jc.1.1 + 1) (ir.1.1 - 1 - jc.1.1) *
            Bcl * G jc.1.1) ir.2 jc.2
        else
          0 := by rfl

@[simp, grind =]
lemma dpBlockToeplitz_apply_diag [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (K : ℕ → Matrix na nx ℝ) (G : ℕ → Matrix na na ℝ) (Nh : ℕ)
    (k : Fin (Nh + 1)) (r : ny) (c : na) :
    dpBlockToeplitz Acl Bcl C D K G Nh (k, r) (k, c) = (D * G k.1) r c := by
  simp [dpBlockToeplitz]

lemma dpBlockToeplitz_apply_lt [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (K : ℕ → Matrix na nx ℝ) (G : ℕ → Matrix na na ℝ) (Nh : ℕ)
    {i j : Fin (Nh + 1)} (hij : j.1 < i.1) (r : ny) (c : na) :
    dpBlockToeplitz Acl Bcl C D K G Nh (i, r) (j, c) =
      ((C - D * K i.1) *
        dpTransitionFrom Acl Bcl K (j.1 + 1) (i.1 - 1 - j.1) *
        Bcl * G j.1) r c := by
  have hne : j.1 ≠ i.1 := ne_of_lt hij
  have hij' : j < i := hij
  simp [dpBlockToeplitz, hne, hij']

lemma dpBlockToeplitz_apply_gt [DecidableEq nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (K : ℕ → Matrix na nx ℝ) (G : ℕ → Matrix na na ℝ) (Nh : ℕ)
    {i j : Fin (Nh + 1)} (hij : i.1 < j.1) (r : ny) (c : na) :
    dpBlockToeplitz Acl Bcl C D K G Nh (i, r) (j, c) = 0 := by
  have hne : j.1 ≠ i.1 := ne_of_gt hij
  have hle : i ≤ j := le_of_lt hij
  simp [dpBlockToeplitz, hne, hle]

/-- **Parameterized DP block Toeplitz input-output representation (`\eqref{toeplitz_rpv}`,
`4_Framework_attack.tex:55, 66-74`)**: when the system starts at equilibrium $x[0] = 0$, the
stacked output vector $\mathbf{y}_\alpha$ under `dpOptimalAttack` equals
$\mathcal{T}_{\alpha v} \mathbf{v}$. -/
theorem stackSignal_dpOptimalAttack_output_eq_dpBlockToeplitz_mulVec
    [DecidableEq nx] [Fintype na] [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let K := greGain Acl Bcl Q S R Nh
    let G := greNullProj Acl Bcl Q S R Nh
    stackSignal Nh
        (linearOutput Acl Bcl C D x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)) =
      dpBlockToeplitz Acl Bcl C D K G Nh *ᵥ stackSignal Nh v := by
  intro K G
  ext ⟨i, r⟩
  rw [stackSignal_apply, linearOutput_apply, controlTrajectory_dpOptimalAttack,
    dpOptimalAttack_def]
  have hout :
      C *ᵥ dpAttackTrajectory Acl Bcl Q S R Nh x₀ v i.1 +
          D *ᵥ (-(K i.1 *ᵥ dpAttackTrajectory Acl Bcl Q S R Nh x₀ v i.1) + G i.1 *ᵥ v i.1) =
        (C - D * K i.1) *ᵥ dpAttackTrajectory Acl Bcl Q S R Nh x₀ v i.1 +
          (D * G i.1) *ᵥ v i.1 := by
    rw [sub_mulVec, mulVec_add, mulVec_neg, ← mulVec_mulVec, ← mulVec_mulVec]
    abel
  rw [hout, dpAttackTrajectory_eq_sum Acl Bcl Q S R Nh hx₀ v i.1, mulVec_sum]
  let term : ℕ → ℝ := fun k ↦
    if k = i.1 then ((D * G i.1) *ᵥ v k) r
    else if k < i.1 then
      (((C - D * K i.1) *
        dpTransitionFrom Acl Bcl K (k + 1) (i.1 - 1 - k) * Bcl * G k) *ᵥ v k) r
    else 0
  have hrow :
      (dpBlockToeplitz Acl Bcl C D K G Nh *ᵥ stackSignal Nh v) (i, r) =
        ∑ j : Fin (Nh + 1), term j.1 := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, term]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjeq : j.1 = i.1
    · have hjeq' : j = i := Fin.ext hjeq
      simp [dpBlockToeplitz, hjeq']
    · by_cases hjlt : j.1 < i.1
      · have hjlt' : j < i := hjlt
        simp [dpBlockToeplitz, hjeq, hjlt']
      · have hjlt' : ¬ j < i := hjlt
        simp [dpBlockToeplitz, hjeq, hjlt']
  rw [hrow, Fin.sum_univ_eq_sum_range term]
  have hsub : Finset.range (i.1 + 1) ⊆ Finset.range (Nh + 1) := Finset.range_mono i.2
  have hzero : ∀ k ∈ Finset.range (Nh + 1), k ∉ Finset.range (i.1 + 1) → term k = 0 := by
    intro k _ hk
    have hgt : i.1 < k := by rw [Finset.mem_range, not_lt] at hk; omega
    have hne : k ≠ i.1 := ne_of_gt hgt
    have hnotlt : ¬ k < i.1 := not_lt_of_ge (le_of_lt hgt)
    simp [term, hne, hnotlt]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_range_succ]
  have hdiag : term i.1 = ((D * G i.1) *ᵥ v i.1) r := by simp [term]
  have hlt :
      ∑ k ∈ Finset.range i.1, term k =
        (∑ k ∈ Finset.range i.1,
          (C - D * K i.1) *ᵥ
            ((dpTransitionFrom Acl Bcl K (k + 1) (i.1 - 1 - k) * Bcl * G k) *ᵥ v k)) r := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < i.1 := Finset.mem_range.mp hk
    have hkne : k ≠ i.1 := ne_of_lt hklt
    simp only [term, hkne, hklt, ↓reduceIte, ← mulVec_mulVec, Matrix.mul_assoc]
  rw [hdiag, hlt, Pi.add_apply]

/-- **Relation between $\mathcal{T}_\alpha \mathbf{a}$ and $\mathcal{T}_{\alpha v} \mathbf{v}$
(`4_Framework_attack.tex:55` and `proof.tex:96-113`)**: under `IsAtEquilibrium x₀`, for the stacked
DP attack vector $\mathbf{a} = \mathrm{stackSignal}\; N_h\; (\mathrm{dpOptimalAttack}\; \dots)$,
$\mathcal{T}_\alpha \mathbf{a} = \mathcal{T}_{\alpha v} \mathbf{v}$. -/
theorem blockToeplitz_mulVec_stackSignal_dpOptimalAttack
    [DecidableEq nx] [Fintype na] [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let K := greGain Acl Bcl Q S R Nh
    let G := greNullProj Acl Bcl Q S R Nh
    blockToeplitz Acl Bcl C D Nh *ᵥ
        stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) =
      dpBlockToeplitz Acl Bcl C D K G Nh *ᵥ stackSignal Nh v := by
  intro K G
  rw [← stackSignal_linearOutput_eq_blockToeplitz_mulVec Acl Bcl C D Nh hx₀,
    stackSignal_dpOptimalAttack_output_eq_dpBlockToeplitz_mulVec Acl Bcl C D Q S R Nh hx₀ v]

/-- **Quadratic form equivalence between $\mathbf{a}^T \mathcal{T}_\alpha^T \mathcal{T}_\alpha
\mathbf{a}$ and $\mathbf{v}^T \mathcal{T}_{\alpha v}^T \mathcal{T}_{\alpha v} \mathbf{v}$
(`proof.tex:97-100, 111-113`)**: under `IsAtEquilibrium x₀`, the quadratic output energy in the
stacked DP attack vector $\mathbf{a}$ equals the quadratic form in $\mathbf{v}$ with matrix
$\mathcal{T}_{\alpha v}^T \mathcal{T}_{\alpha v}$. -/
theorem quad_blockToeplitz_dpOptimalAttack_eq
    [DecidableEq nx] [Fintype na] [DecidableEq na] [Fintype ny]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let K := greGain Acl Bcl Q S R Nh
    let G := greNullProj Acl Bcl Q S R Nh
    let 𝒯 := blockToeplitz Acl Bcl C D Nh
    let 𝒯v := dpBlockToeplitz Acl Bcl C D K G Nh
    let aStack := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    let vStack := stackSignal Nh v
    aStack ⬝ᵥ ((𝒯ᵀ * 𝒯) *ᵥ aStack) = vStack ⬝ᵥ ((𝒯vᵀ * 𝒯v) *ᵥ vStack) := by
  intro K G 𝒯 𝒯v aStack vStack
  rw [← mulVec_dotProduct_mulVec 𝒯 𝒯 aStack aStack,
    ← mulVec_dotProduct_mulVec 𝒯v 𝒯v vStack vStack,
    blockToeplitz_mulVec_stackSignal_dpOptimalAttack Acl Bcl C D Q S R Nh hx₀ v]

/-- Under `IsAtEquilibrium x₀`, the finite-horizon $\ell_{2,[0,N_h]}$ output energy along
`dpOptimalAttack` equals $\mathbf{v}^T \mathcal{T}_{\alpha v}^T \mathcal{T}_{\alpha v}
\mathbf{v}$. -/
theorem l2HorizonEnergy_dpOptimalAttack_eq_quad
    [DecidableEq nx] [Fintype na] [DecidableEq na] [Fintype ny]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (Nh : ℕ) {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let K := greGain Acl Bcl Q S R Nh
    let G := greNullProj Acl Bcl Q S R Nh
    let 𝒯v := dpBlockToeplitz Acl Bcl C D K G Nh
    let vStack := stackSignal Nh v
    l2HorizonEnergy Nh
        (linearOutput Acl Bcl C D x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)) =
      vStack ⬝ᵥ ((𝒯vᵀ * 𝒯v) *ᵥ vStack) := by
  intro K G 𝒯v vStack
  rw [l2HorizonEnergy_linearOutput_eq_quad Acl Bcl C D Nh hx₀,
    quad_blockToeplitz_dpOptimalAttack_eq Acl Bcl C D Q S R Nh hx₀ v]

end ParameterizedBlockToeplitz

/-! ### Appendix Lemma A.2: KKT Optimality Conditions for Nonconvex Homogeneous QCQPs -/

section LemmaKKT

variable {β : Type*} [Fintype β]

/-- Global minimizer of the inequality-constrained QCQP `\eqref{opti_KKT}` (`proof.tex:75-82`):
$$\min_{x} \; x^T A_0 x \quad \text{s.t.} \quad x^T A_1 x + c_1 \le 0.$$ -/
def IsQCQPGlobalMinimizer (A₀ A₁ : Matrix β β ℝ) (c₁ : ℝ) (xStar : β → ℝ) : Prop :=
  xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁ ≤ 0 ∧
    ∀ x : β → ℝ, x ⬝ᵥ (A₁ *ᵥ x) + c₁ ≤ 0 → xStar ⬝ᵥ (A₀ *ᵥ xStar) ≤ x ⬝ᵥ (A₀ *ᵥ x)

theorem isQCQPGlobalMinimizer_def (A₀ A₁ : Matrix β β ℝ) (c₁ : ℝ) (xStar : β → ℝ) :
    IsQCQPGlobalMinimizer A₀ A₁ c₁ xStar =
      (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁ ≤ 0 ∧
        ∀ x : β → ℝ, x ⬝ᵥ (A₁ *ᵥ x) + c₁ ≤ 0 →
          xStar ⬝ᵥ (A₀ *ᵥ xStar) ≤ x ⬝ᵥ (A₀ *ᵥ x)) := by rfl

@[simp, grind =]
lemma isQCQPGlobalMinimizer_iff {A₀ A₁ : Matrix β β ℝ} {c₁ : ℝ} {xStar : β → ℝ} :
    IsQCQPGlobalMinimizer A₀ A₁ c₁ xStar ↔
      xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁ ≤ 0 ∧
        ∀ x : β → ℝ, x ⬝ᵥ (A₁ *ᵥ x) + c₁ ≤ 0 →
          xStar ⬝ᵥ (A₀ *ᵥ xStar) ≤ x ⬝ᵥ (A₀ *ᵥ x) := Iff.rfl

/-- Five-part Karush–Kuhn–Tucker (KKT) optimality conditions for the inequality-constrained QCQP
`\eqref{opti_KKT}` from Lemma A.2 (``, `proof.tex:82-89`,
Jeyakumar–Rubinov–Wu 2007 Proposition 3.3):
1. Primal feasibility: $x_*^T A_1 x_* + c_1 \le 0$,
2. Dual feasibility: $0 \le \lambda_*$,
3. Complementary slackness: $\lambda_* (x_*^T A_1 x_* + c_1) = 0$,
4. Stationarity: $(\lambda_* A_1 + A_0) x_* = 0$,
5. Second-order condition: $\lambda_* A_1 + A_0 \succeq 0$. -/
def IsQCQPKKT (A₀ A₁ : Matrix β β ℝ) (c₁ : ℝ) (xStar : β → ℝ) (lamStar : ℝ) : Prop :=
  xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁ ≤ 0 ∧
    0 ≤ lamStar ∧
    lamStar * (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁) = 0 ∧
    (lamStar • A₁ + A₀) *ᵥ xStar = 0 ∧
    (lamStar • A₁ + A₀).PosSemidef

theorem isQCQPKKT_def (A₀ A₁ : Matrix β β ℝ) (c₁ : ℝ) (xStar : β → ℝ) (lamStar : ℝ) :
    IsQCQPKKT A₀ A₁ c₁ xStar lamStar =
      (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁ ≤ 0 ∧
        0 ≤ lamStar ∧
        lamStar * (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁) = 0 ∧
        (lamStar • A₁ + A₀) *ᵥ xStar = 0 ∧
        (lamStar • A₁ + A₀).PosSemidef) := by rfl

@[simp, grind =]
lemma isQCQPKKT_iff {A₀ A₁ : Matrix β β ℝ} {c₁ : ℝ} {xStar : β → ℝ} {lamStar : ℝ} :
    IsQCQPKKT A₀ A₁ c₁ xStar lamStar ↔
      xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁ ≤ 0 ∧
        0 ≤ lamStar ∧
        lamStar * (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁) = 0 ∧
        (lamStar • A₁ + A₀) *ᵥ xStar = 0 ∧
        (lamStar • A₁ + A₀).PosSemidef := Iff.rfl

private lemma posSemidef_of_isSymm_of_forall_le_quad
    {M : Matrix β β ℝ} (hM : M.IsSymm) {B : ℝ}
    (hB : ∀ x : β → ℝ, B ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  · intro v
    simp only [star_trivial]
    by_contra hlt
    push Not at hlt
    set d := v ⬝ᵥ (M *ᵥ v)
    have hd_lt : d < 0 := hlt
    have hd_ne : d ≠ 0 := ne_of_lt hd_lt
    have hquad : ∀ t : ℝ, B ≤ t ^ 2 * d := fun t ↦ by
      have ht := hB (t • v)
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at ht
      linarith
    have hB0 : B ≤ 0 := by
      have h0 := hquad 0
      linarith
    have hdiv : 0 ≤ B / d := div_nonneg_of_nonpos hB0 (le_of_lt hd_lt)
    let t := 1 + B / d
    have ht1 : 1 ≤ t := by dsimp only [t]; linarith
    have hsq : t ≤ t ^ 2 := by nlinarith
    have hmul : t ^ 2 * d ≤ t * d := mul_le_mul_of_nonpos_right hsq (le_of_lt hd_lt)
    have hsimp : t * d = d + B := by
      dsimp only [t]
      rw [add_mul, one_mul, div_mul_cancel₀ _ hd_ne]
    have h2 := hquad t
    linarith

/-- **Lemma A.2 Sufficiency (``, `proof.tex:74-90`)**: any primal-dual pair
$(x_*, \lambda_*)$ satisfying `IsQCQPKKT A₀ A₁ c₁ xStar lamStar` is a global minimizer of the
QCQP `\eqref{opti_KKT}`. -/
theorem isQCQPGlobalMinimizer_of_isQCQPKKT
    {A₀ A₁ : Matrix β β ℝ} {c₁ : ℝ} {xStar : β → ℝ} {lamStar : ℝ}
    (hKKT : IsQCQPKKT A₀ A₁ c₁ xStar lamStar) :
    IsQCQPGlobalMinimizer A₀ A₁ c₁ xStar := by
  rcases hKKT with ⟨hPrimal, hDual, hCompl, hStat, hPSD⟩
  refine ⟨hPrimal, fun x hx ↦ ?_⟩
  have hStarZero : xStar ⬝ᵥ ((lamStar • A₁ + A₀) *ᵥ xStar) = 0 := by
    rw [hStat, dotProduct_zero]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hStarZero
  have hnn := hPSD.dotProduct_mulVec_nonneg x
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hnn
  have hle : lamStar * (x ⬝ᵥ (A₁ *ᵥ x) + c₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hDual hx
  linarith

/-- **Lemma A.2 Necessity (``, `proof.tex:74-90`)**: for symmetric matrices $A_0, A_1$
satisfying strict Slater feasibility $\exists x_0,\; x_0^T A_1 x_0 + c_1 < 0$, every global
minimizer $x_*$ of `\eqref{opti_KKT}` admits a multiplier $\lambda_* \ge 0$ satisfying
`IsQCQPKKT A₀ A₁ c₁ xStar lamStar`. -/
theorem exists_isQCQPKKT_of_isQCQPGlobalMinimizer
    {A₀ A₁ : Matrix β β ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {c₁ : ℝ}
    (hSlater : ∃ x₀ : β → ℝ, x₀ ⬝ᵥ (A₁ *ᵥ x₀) + c₁ < 0)
    {xStar : β → ℝ} (hMin : IsQCQPGlobalMinimizer A₀ A₁ c₁ xStar) :
    ∃ lamStar : ℝ, IsQCQPKKT A₀ A₁ c₁ xStar lamStar := by
  rcases hMin with ⟨hPrimal, hOpt⟩
  let vStar : ℝ := xStar ⬝ᵥ (A₀ *ᵥ xStar)
  have hSlaterQ : ∃ x₀ : β → ℝ, 0 < inhomogQuad (-A₁) 0 (-c₁) x₀ := by
    rcases hSlater with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    simp only [inhomogQuad_apply, neg_mulVec, dotProduct_neg, zero_dotProduct, mul_zero, add_zero]
    linarith
  have hImp :
      ∀ x : β → ℝ, 0 ≤ inhomogQuad (-A₁) 0 (-c₁) x → 0 ≤ inhomogQuad A₀ 0 (-vStar) x := by
    intro x hx
    simp only [inhomogQuad_apply, neg_mulVec, dotProduct_neg, zero_dotProduct, mul_zero,
      add_zero] at hx ⊢
    have hfeas : x ⬝ᵥ (A₁ *ᵥ x) + c₁ ≤ 0 := by linarith
    have hle := hOpt x hfeas
    dsimp only [vStar]
    linarith
  obtain ⟨lamStar, hDual, hS⟩ :=
    (yakubovich_s_lemma_iff hA₁.neg hA₀ hSlaterQ).mp hImp
  have hBound :
      ∀ x : β → ℝ, vStar - lamStar * c₁ ≤ x ⬝ᵥ ((lamStar • A₁ + A₀) *ᵥ x) := by
    intro x
    have hx := hS x
    simp only [inhomogQuad_apply, neg_mulVec, dotProduct_neg, zero_dotProduct, mul_zero,
      add_zero, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hx ⊢
    linarith
  have hSymm : (lamStar • A₁ + A₀).IsSymm := (hA₁.smul lamStar).add hA₀
  have hPSD : (lamStar • A₁ + A₀).PosSemidef :=
    posSemidef_of_isSymm_of_forall_le_quad hSymm hBound
  have hAtZero : vStar - lamStar * c₁ ≤ 0 := by
    have h0 := hBound 0
    simpa using h0
  have hStarNN : 0 ≤ xStar ⬝ᵥ ((lamStar • A₁ + A₀) *ᵥ xStar) := by
    simpa using hPSD.dotProduct_mulVec_nonneg xStar
  have hStarExpand :
      xStar ⬝ᵥ ((lamStar • A₁ + A₀) *ᵥ xStar) =
        (vStar - lamStar * c₁) + lamStar * (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, vStar]
    ring
  have hComplLe : lamStar * (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hDual hPrimal
  have hCompl : lamStar * (xStar ⬝ᵥ (A₁ *ᵥ xStar) + c₁) = 0 := by linarith
  have hStarQuadZero : xStar ⬝ᵥ ((lamStar • A₁ + A₀) *ᵥ xStar) = 0 := by linarith
  have hStat : (lamStar • A₁ + A₀) *ᵥ xStar = 0 :=
    hPSD.dotProduct_mulVec_zero_iff.mp hStarQuadZero
  exact ⟨lamStar, hPrimal, hDual, hCompl, hStat, hPSD⟩

/-- **Lemma A.2 (``, `\eqref{opti_KKT}`, `proof.tex:74-90`,
Jeyakumar–Rubinov–Wu 2007 Proposition 3.3)**: for symmetric matrices $A_0, A_1$ and $c_1 \in
\mathbb{R}$ satisfying the strict Slater condition $\exists x_0,\; x_0^T A_1 x_0 + c_1 < 0$, a
vector $x_*$ is a global minimizer of `\eqref{opti_KKT}` if and only if there exists a Lagrange
multiplier $\lambda_* \in \mathbb{R}$ satisfying all five KKT conditions `IsQCQPKKT`. -/
theorem lemma_KKT_iff
    {A₀ A₁ : Matrix β β ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {c₁ : ℝ}
    (hSlater : ∃ x₀ : β → ℝ, x₀ ⬝ᵥ (A₁ *ᵥ x₀) + c₁ < 0) (xStar : β → ℝ) :
    IsQCQPGlobalMinimizer A₀ A₁ c₁ xStar ↔
      ∃ lamStar : ℝ, IsQCQPKKT A₀ A₁ c₁ xStar lamStar :=
  ⟨exists_isQCQPKKT_of_isQCQPGlobalMinimizer hA₀ hA₁ hSlater,
    fun ⟨_, hKKT⟩ ↦ isQCQPGlobalMinimizer_of_isQCQPKKT hKKT⟩

end LemmaKKT

/-! ### Section IV.A & Appendix: Lemma 4.2 (Primal Optimal Stealthy Attack Characterization) -/

section LemmaPrimalAttack

variable {αp αr β : Type*} [Fintype αr]

private lemma isSymm_transpose_mul_self (𝒯 : Matrix αr β ℝ) :
    (𝒯ᵀ * 𝒯).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

variable [Fintype αp] [Fintype β]

/-- Global optimality of a stacked attack vector $\mathbf{a} : \beta \to \mathbb{R}$ for the primal
stealthy attack problem `\eqref{opti_oog_primal}` / `\eqref{oog_toep}`
(`2_Problembackground.tex:92-97` and `3_Framework_impact.tex:3-8`). -/
def IsOptimalOOGAttack (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (a : β → ℝ) : Prop :=
  a ∈ oogPrimalFeasibleSet 𝒯r ∧
    ∀ a' ∈ oogPrimalFeasibleSet 𝒯r, a' ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a' ≤ a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a

theorem isOptimalOOGAttack_def (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (a : β → ℝ) :
    IsOptimalOOGAttack 𝒯p 𝒯r a =
      (a ∈ oogPrimalFeasibleSet 𝒯r ∧
        ∀ a' ∈ oogPrimalFeasibleSet 𝒯r,
          a' ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a' ≤ a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a) := by rfl

@[simp, grind =]
lemma isOptimalOOGAttack_iff {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {a : β → ℝ} :
    IsOptimalOOGAttack 𝒯p 𝒯r a ↔
      a ∈ oogPrimalFeasibleSet 𝒯r ∧
        ∀ a' ∈ oogPrimalFeasibleSet 𝒯r,
          a' ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a' ≤ a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a := Iff.rfl

/-- **Equivalence between primal stealthy attack maximization `\eqref{oog_toep}` and QCQP
minimization `\eqref{inter_2}` (`proof.tex:92-93`)**: $\mathbf{a}$ is an optimal stealthy attack
(`IsOptimalOOGAttack 𝒯p 𝒯r a`) if and only if $\mathbf{a}$ is a global minimizer of the QCQP
`\eqref{opti_KKT}` with $A_0 = -\mathcal{T}_p^T \mathcal{T}_p$,
$A_1 = \mathcal{T}_r^T \mathcal{T}_r$, and $c_1 = -1$. -/
theorem isOptimalOOGAttack_iff_isQCQPGlobalMinimizer
    (𝒯p : Matrix αp β ℝ) (𝒯r : Matrix αr β ℝ) (a : β → ℝ) :
    IsOptimalOOGAttack 𝒯p 𝒯r a ↔
      IsQCQPGlobalMinimizer (-(𝒯pᵀ * 𝒯p)) (𝒯rᵀ * 𝒯r) (-1) a := by
  rw [isOptimalOOGAttack_iff, isQCQPGlobalMinimizer_iff, mem_oogPrimalFeasibleSet_iff]
  have hfeas : a ⬝ᵥ (𝒯rᵀ * 𝒯r) *ᵥ a ≤ 1 ↔ a ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ a) + -1 ≤ 0 := by
    constructor <;> intro h <;> linarith
  rw [hfeas]
  refine and_congr_right fun _ ↦ forall_congr' fun a' ↦ ?_
  rw [mem_oogPrimalFeasibleSet_iff]
  simp only [neg_mulVec, dotProduct_neg]
  constructor
  · intro h ha'
    have hle := h (by linarith)
    linarith
  · intro h ha'
    have hle := h (by linarith)
    linarith

/-- Any optimal stealthy attack $\mathbf{a}$ achieves the primal supremum
$\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} = \mathrm{oogPrimalValue}\; \mathcal{T}_p\;
\mathcal{T}_r$ (and the dual SDP value `oogDualValue 𝒯p 𝒯r`). -/
theorem IsOptimalOOGAttack.quad_eq_oogPrimalValue
    {𝒯p : Matrix αp β ℝ} {𝒯r : Matrix αr β ℝ} {a : β → ℝ}
    (hOpt : IsOptimalOOGAttack 𝒯p 𝒯r a) :
    a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a = oogPrimalValue 𝒯p 𝒯r := by
  rcases hOpt with ⟨hFeas, hMax⟩
  have hUpper : a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a ∈ upperBounds (oogPrimalObjectiveSet 𝒯p 𝒯r) := by
    rw [mem_upperBounds, oogPrimalObjectiveSet_def, Set.forall_mem_image]
    exact hMax
  have hBdd : BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) := ⟨_, hUpper⟩
  have hMem : a ⬝ᵥ (𝒯pᵀ * 𝒯p) *ᵥ a ∈ oogPrimalObjectiveSet 𝒯p 𝒯r := by
    rw [oogPrimalObjectiveSet_def]
    exact ⟨a, hFeas, rfl⟩
  rw [oogPrimalValue_def]
  exact le_antisymm (le_csSup hBdd hMem)
    (csSup_le (oogPrimalObjectiveSet_nonempty 𝒯p 𝒯r) hUpper)

end LemmaPrimalAttack

section LemmaPrimalAttackDP

variable {nx na np nr : Type*}
  [Fintype nx] [DecidableEq nx] [Fintype na] [DecidableEq na] [Fintype np] [Fintype nr]

/-- **Appendix Proof Equation `\eqref{KKT_4_s2}` (`proof.tex:110-113`)**: under dual LMI feasibility
$(\gamma^* \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p) \succeq 0$ and
equilibrium initial state $x_0 = 0$, the Lagrangian quadratic form vanishes for every parameter
sequence $v$:
$$\mathbf{v}^T (\gamma^* \mathcal{T}_{rv}^T \mathcal{T}_{rv} -
  \mathcal{T}_{pv}^T \mathcal{T}_{pv}) \mathbf{v} =
  \mathbf{a}^T (\gamma^* \mathcal{T}_r^T \mathcal{T}_r -
  \mathcal{T}_p^T \mathcal{T}_p) \mathbf{a} = 0.$$ -/
theorem dpOptimalAttack_lagrange_quad_eq_zero
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γStar : ℝ) (Nh : ℕ)
    (hPSD : (γStar • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
      (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar; let K := greGain Acl Bcl Q S R Nh
    let G := greNullProj Acl Bcl Q S R Nh
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh; let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let 𝒯pv := dpBlockToeplitz Acl Bcl Cp Dp K G Nh
    let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G Nh
    let a := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    let vStack := stackSignal Nh v
    vStack ⬝ᵥ ((γStar • (𝒯rvᵀ * 𝒯rv) - 𝒯pvᵀ * 𝒯pv) *ᵥ vStack) =
        a ⬝ᵥ ((γStar • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a) ∧
      a ⬝ᵥ ((γStar • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a) = 0 := by
  intro Q S R K G 𝒯p 𝒯r 𝒯pv 𝒯rv a vStack
  have hQr : a ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ a) = vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) :=
    quad_blockToeplitz_dpOptimalAttack_eq Acl Bcl Cr Dr Q S R Nh hx₀ v
  have hQp : a ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ a) = vStack ⬝ᵥ ((𝒯pvᵀ * 𝒯pv) *ᵥ vStack) :=
    quad_blockToeplitz_dpOptimalAttack_eq Acl Bcl Cp Dp Q S R Nh hx₀ v
  have hEq :
      vStack ⬝ᵥ ((γStar • (𝒯rvᵀ * 𝒯rv) - 𝒯pvᵀ * 𝒯pv) *ᵥ vStack) =
        a ⬝ᵥ ((γStar • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a) := by
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hQr, hQp]
  refine ⟨hEq, ?_⟩
  rw [← indefiniteHorizonCost_lagrange_eq_quad Acl Bcl Cp Dp Cr Dr γStar Nh hx₀
    (dpOptimalAttack Acl Bcl Q S R Nh x₀ v),
    thm_DP_equilibrium_cost_eq Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ v,
    isAtEquilibrium_iff.mp hx₀, mulVec_zero, dotProduct_zero]

/-- **KKT Stationarity in $\mathbf{a}$ (`proof.tex:106-113`)**: under dual LMI feasibility
$(\gamma^* \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p) \succeq 0$
(`\eqref{KKT_p1}`) and equilibrium initial state $x_0 = 0$, the stacked DP attack vector
$\mathbf{a}$ satisfies the KKT stationarity equation
$(\gamma^* \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p) \mathbf{a} = 0$. -/
theorem dpOptimalAttack_stationarity
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γStar : ℝ) (Nh : ℕ)
    (hPSD : (γStar • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
      (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh; let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let a := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    (γStar • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a = 0 := by
  intro Q S R 𝒯p 𝒯r a
  have hZero :=
    (dpOptimalAttack_lagrange_quad_eq_zero Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ v).2
  exact hPSD.dotProduct_mulVec_zero_iff.mp hZero

/-- **Appendix Proof Equation `\eqref{KKT_4_s1}` (`proof.tex:107-109`)**: under dual LMI
feasibility $(\gamma^* \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p) \succeq 0$,
$(\gamma^* \mathcal{T}_{rv}^T \mathcal{T}_{rv} - \mathcal{T}_{pv}^T \mathcal{T}_{pv}) \mathbf{v}
= 0$ for every parameter sequence $v$. -/
theorem dpBlockToeplitz_stationarity
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γStar : ℝ) (Nh : ℕ)
    (hPSD : (γStar • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
      (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef)
    (v : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let K := greGain Acl Bcl Q S R Nh; let G := greNullProj Acl Bcl Q S R Nh
    let 𝒯pv := dpBlockToeplitz Acl Bcl Cp Dp K G Nh
    let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G Nh
    let vStack := stackSignal Nh v
    (γStar • (𝒯rvᵀ * 𝒯rv) - 𝒯pvᵀ * 𝒯pv) *ᵥ vStack = 0 := by
  intro Q S R K G 𝒯pv 𝒯rv vStack
  let Mv := γStar • (𝒯rvᵀ * 𝒯rv) - 𝒯pvᵀ * 𝒯pv
  have hSymm : Mv.IsSymm :=
    ((isSymm_transpose_mul_self 𝒯rv).smul γStar).sub (isSymm_transpose_mul_self 𝒯pv)
  have hQuadZero : ∀ w : Fin (Nh + 1) × na → ℝ, w ⬝ᵥ (Mv *ᵥ w) = 0 := fun w ↦ by
    have h0 := dpOptimalAttack_lagrange_quad_eq_zero Acl Bcl Cp Dp Cr Dr γStar Nh hPSD
      (isAtEquilibrium_zero (nx := nx)) (unstackSignal Nh w)
    have h1 : stackSignal Nh (unstackSignal Nh w) ⬝ᵥ
        (Mv *ᵥ stackSignal Nh (unstackSignal Nh w)) = 0 := h0.1.trans h0.2
    rwa [stackSignal_unstackSignal] at h1
  have hPSDv : Mv.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
    · rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    · simp [hQuadZero w]
  exact hPSDv.dotProduct_mulVec_zero_iff.mp (hQuadZero vStack)

/-- **Verification of all five KKT conditions (`\eqref{proof_KKT_1}`, `\eqref{KKT_4_s1}`,
`\eqref{KKT_4_s2}`, `\eqref{KKT_p1}`, `proof.tex:96-119`)**: when $\gamma^* \in
\mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$, $x_0 = 0$, and
$\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1$, the stacked DP attack vector
$\mathbf{a}$ and multiplier $\gamma^*$ satisfy
`IsQCQPKKT (-(𝒯pᵀ * 𝒯p)) (𝒯rᵀ * 𝒯r) (-1) a γStar` (with no additional `IsAdmissibleGRE`
hypothesis). -/
theorem dpOptimalAttack_isQCQPKKT_of_unit_energy
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γStar : ℝ) (Nh : ℕ)
    (hDual : γStar ∈ oogDualFeasibleSet
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀)
    {v : ℕ → na → ℝ}
    (hv :
      let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
      let R := lagrangeR Dp Dr γStar
      let K := greGain Acl Bcl Q S R Nh; let G := greNullProj Acl Bcl Q S R Nh
      let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G Nh; let vStack := stackSignal Nh v
      vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) = 1) :
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh; let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let a := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    IsQCQPKKT (-(𝒯pᵀ * 𝒯p)) (𝒯rᵀ * 𝒯r) (-1) a γStar := by
  intro Q S R 𝒯p 𝒯r a
  obtain ⟨hγNonneg, hPSD⟩ := mem_oogDualFeasibleSet_iff.mp hDual
  have haTr : a ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ a) = 1 := by
    rw [quad_blockToeplitz_dpOptimalAttack_eq Acl Bcl Cr Dr Q S R Nh hx₀ v]
    exact hv
  have hStat : (γStar • (𝒯rᵀ * 𝒯r) + -(𝒯pᵀ * 𝒯p)) *ᵥ a = 0 := by
    rw [← sub_eq_add_neg]
    exact dpOptimalAttack_stationarity Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ v
  have hPSD' : (γStar • (𝒯rᵀ * 𝒯r) + -(𝒯pᵀ * 𝒯p)).PosSemidef := by
    rwa [← sub_eq_add_neg]
  refine ⟨by linarith, hγNonneg, ?_, hStat, hPSD'⟩
  rw [haTr]
  ring

/-- **Lemma 4.2 Sufficiency (``, `4_Framework_attack.tex:57-62` and
`proof.tex:91-120`)**: for any dual feasible multiplier $\gamma^* \in
\mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$ (in particular the dual optimal value
$\gamma^* = \mathrm{oogDualValue}\; \mathcal{T}_p\; \mathcal{T}_r$), if $x_0 = 0$ and
$\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1$, then the stacked DP attack
vector $\mathbf{a}$ is a globally optimal primal stealthy attack (`IsOptimalOOGAttack 𝒯p 𝒯r a`)
and achieves performance energy $\mathbf{a}^T \mathcal{T}_p^T \mathcal{T}_p \mathbf{a} = \gamma^*
= \mathrm{oogPrimalValue}\; \mathcal{T}_p\; \mathcal{T}_r$ (with no additional `IsAdmissibleGRE`
hypothesis). -/
theorem lemma_primal_attack_of_unit_energy
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γStar : ℝ) (Nh : ℕ)
    (hDual : γStar ∈ oogDualFeasibleSet
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀)
    {v : ℕ → na → ℝ}
    (hv :
      let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
      let R := lagrangeR Dp Dr γStar
      let K := greGain Acl Bcl Q S R Nh; let G := greNullProj Acl Bcl Q S R Nh
      let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G Nh; let vStack := stackSignal Nh v
      vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) = 1) :
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh; let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let a := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    IsOptimalOOGAttack 𝒯p 𝒯r a ∧
      a ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ a) = γStar ∧
      oogPrimalValue 𝒯p 𝒯r = γStar := by
  intro Q S R 𝒯p 𝒯r a
  have hKKT :=
    dpOptimalAttack_isQCQPKKT_of_unit_energy Acl Bcl Cp Dp Cr Dr γStar Nh hDual hx₀ hv
  have hOpt : IsOptimalOOGAttack 𝒯p 𝒯r a :=
    (isOptimalOOGAttack_iff_isQCQPGlobalMinimizer 𝒯p 𝒯r a).mpr
      (isQCQPGlobalMinimizer_of_isQCQPKKT hKKT)
  have hPSD := (mem_oogDualFeasibleSet_iff.mp hDual).2
  have hLagZero : a ⬝ᵥ ((γStar • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a) = 0 :=
    (dpOptimalAttack_lagrange_quad_eq_zero Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ v).2
  have haTr : a ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ a) = 1 := by
    rw [quad_blockToeplitz_dpOptimalAttack_eq Acl Bcl Cr Dr Q S R Nh hx₀ v]
    exact hv
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, haTr,
    mul_one] at hLagZero
  have haTp : a ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ a) = γStar := by linarith
  exact ⟨hOpt, haTp, hOpt.quad_eq_oogPrimalValue.symm.trans haTp⟩

/-- **Lemma 4.2 (``, `4_Framework_attack.tex:57-62` and
`proof.tex:91-120`)**: let $\gamma^* = \mathrm{oogDualValue}\; \mathcal{T}_p\; \mathcal{T}_r$ be
the optimal value of the dual SDP `\eqref{opti_oog_dual}` under Assumption 4.1
(`IsBoundedOOGDual 𝒯p 𝒯r`), Assumption 2.1 (`IsAtEquilibrium x₀`), and $0 < \gamma^*$ (with no
additional `IsAdmissibleGRE` hypothesis). Then an attack vector $\mathbf{a}$ generated by the DP
optimal policy `\eqref{attack_DP}` with parameter sequence $v$ is optimal for the primal problem
`\eqref{opti_oog_primal}` / `\eqref{oog_toep}` if and only if
$\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 1$. -/
theorem lemma_primal_attack_iff
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (Nh : ℕ)
    (hBdd : IsBoundedOOGDual
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
    {γStar : ℝ}
    (hγStar : γStar = oogDualValue
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
    (hγPos : 0 < γStar)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let K := greGain Acl Bcl Q S R Nh; let G := greNullProj Acl Bcl Q S R Nh
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh; let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G Nh
    let a := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    let vStack := stackSignal Nh v
    IsOptimalOOGAttack 𝒯p 𝒯r a ↔ vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) = 1 := by
  intro Q S R K G 𝒯p 𝒯r 𝒯rv a vStack
  have hDual : γStar ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
    rw [hγStar]
    exact thm_OOG_oogDualValue_mem hBdd
  have hPSD := (mem_oogDualFeasibleSet_iff.mp hDual).2
  constructor
  · intro hOpt
    have haTp : a ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ a) = γStar := by
      rw [hOpt.quad_eq_oogPrimalValue, thm_OOG_strong_duality, ← hγStar]
    have hLagZero : a ⬝ᵥ ((γStar • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a) = 0 :=
      (dpOptimalAttack_lagrange_quad_eq_zero Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ v).2
    have haTr : a ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ a) = vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) :=
      quad_blockToeplitz_dpOptimalAttack_eq Acl Bcl Cr Dr Q S R Nh hx₀ v
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, haTp,
      haTr] at hLagZero
    have hγNe : γStar ≠ 0 := ne_of_gt hγPos
    exact mul_left_cancel₀ hγNe (by linarith)
  · intro hv
    exact (lemma_primal_attack_of_unit_energy Acl Bcl Cp Dp Cr Dr γStar Nh hDual hx₀ hv).1

/-- **Degenerate $\gamma^* = 0$ counterexample to necessity in Lemma 4.2
(``, `4_Framework_attack.tex:57-59`)**: when $C_p = 0$ and $D_p = 0$
(so $\mathcal{T}_p = 0$ and $\gamma^* = \mathrm{oogDualValue}\; \mathcal{T}_p\; \mathcal{T}_r =
0$), all standing hypotheses of Lemma 4.2 (`IsBoundedOOGDual`, `IsAdmissibleGRE`, and
`IsAtEquilibrium`) hold, and the parameter sequence $v = 0$ produces the DP attack vector
$\mathbf{a} = 0$, which is optimal for `\eqref{opti_oog_primal}` (`IsOptimalOOGAttack 𝒯p 𝒯r a`)
even though $\mathbf{v}^T \mathcal{T}_{rv}^T \mathcal{T}_{rv} \mathbf{v} = 0 \ne 1$. -/
theorem lemma_primal_attack_zero_gamma_counterexample
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (Nh : ℕ) :
    let Cp : Matrix np nx ℝ := 0; let Dp : Matrix np na ℝ := 0
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh; let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    let γStar := oogDualValue 𝒯p 𝒯r
    let Q := lagrangeQ Cp Cr γStar; let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    let K := greGain Acl Bcl Q S R Nh; let G := greNullProj Acl Bcl Q S R Nh
    let 𝒯rv := dpBlockToeplitz Acl Bcl Cr Dr K G Nh
    let x₀ : nx → ℝ := 0; let v : ℕ → na → ℝ := 0
    let a := stackSignal Nh (dpOptimalAttack Acl Bcl Q S R Nh x₀ v)
    let vStack := stackSignal Nh v
    IsAtEquilibrium x₀ ∧
      IsBoundedOOGDual 𝒯p 𝒯r ∧
      γStar = 0 ∧
      γStar ∈ oogDualFeasibleSet 𝒯p 𝒯r ∧
      IsAdmissibleGRE Acl Bcl Q S R Nh ∧
      IsOptimalOOGAttack 𝒯p 𝒯r a ∧
      vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) = 0 ∧
      vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) ≠ 1 := by
  intro Cp Dp 𝒯p 𝒯r γStar Q S R K G 𝒯rv x₀ v a vStack
  have hTpZero : 𝒯p = 0 := by
    dsimp only [𝒯p, Cp, Dp]
    rw [blockToeplitz_def]
    ext ⟨i, r⟩ ⟨j, c⟩
    simp
  have h0Mem : (0 : ℝ) ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
    rw [mem_oogDualFeasibleSet_iff, hTpZero]
    exact ⟨le_rfl, by simp [PosSemidef.zero]⟩
  have hBdd : IsBoundedOOGDual 𝒯p 𝒯r := isBoundedOOGDual_iff.mpr ⟨0, h0Mem⟩
  have hγStarZero : γStar = 0 := by
    change oogDualValue 𝒯p 𝒯r = 0
    rw [← thm_OOG_strong_duality]
    refine le_antisymm (oogPrimalValue_le_of_mem_oogDualFeasibleSet h0Mem) ?_
    rw [oogPrimalValue_def]
    refine le_csSup ?_ (zero_mem_oogPrimalObjectiveSet 𝒯p 𝒯r)
    rw [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal]
    exact ⟨0, h0Mem⟩
  have hQZero : Q = 0 := by
    dsimp only [Q, Cp]
    rw [lagrangeQ_def, hγStarZero]
    simp
  have hSZero : S = 0 := by
    dsimp only [S, Cp, Dp]
    rw [lagrangeS_def, hγStarZero]
    simp
  have hRZero : R = 0 := by
    dsimp only [R, Dp]
    rw [lagrangeR_def, hγStarZero]
    simp
  have hIterZero : ∀ m, greBackwardIter Acl Bcl Q S R m = 0 := by
    intro m
    induction m with
    | zero => exact greBackwardIter_zero Acl Bcl Q S R
    | succ m ih =>
      rw [greBackwardIter_succ, ih, greStep_def, greCross_def, greHessian_def, hQZero, hSZero,
        hRZero]
      simp
  have hXZero : ∀ k, greMatrix Acl Bcl Q S R Nh k = 0 := fun k ↦ by
    rw [greMatrix_def, hIterZero]
  have hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh := by
    rw [isAdmissibleGRE_def]
    intro k _
    rw [isAdmissibleGREStep_def, hXZero (k + 1), greHessian_def, greCross_def, hRZero, hSZero]
    simp [PosSemidef.zero]
  have hTrajZero : ∀ k, dpAttackTrajectory Acl Bcl Q S R Nh x₀ v k = 0 := fun k ↦ by
    rw [dpAttackTrajectory_eq_sum Acl Bcl Q S R Nh isAtEquilibrium_zero v k]
    simp [v]
  have haZero : a = 0 := by
    ext ⟨k, c⟩
    dsimp only [a]
    rw [stackSignal_apply, dpOptimalAttack_def, hTrajZero k.1]
    simp [v]
  have hOpt : IsOptimalOOGAttack 𝒯p 𝒯r a := by
    rw [isOptimalOOGAttack_iff, haZero, hTpZero]
    refine ⟨zero_mem_oogPrimalFeasibleSet 𝒯r, fun a' _ ↦ ?_⟩
    simp
  have hvQuadZero : vStack ⬝ᵥ ((𝒯rvᵀ * 𝒯rv) *ᵥ vStack) = 0 := by
    simp [vStack, v]
  refine ⟨isAtEquilibrium_zero, hBdd, hγStarZero, hγStarZero ▸ h0Mem, hAdm, hOpt, hvQuadZero, ?_⟩
  rw [hvQuadZero]
  exact zero_ne_one

end LemmaPrimalAttackDP

end Papers.arxiv_2109_02954

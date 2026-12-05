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

public import Papers.arxiv_2109_02954.DynamicProgramming
public import Papers.arxiv_2109_02954.ImpactAssessment

/-!
# Reachable-Subspace GRE Equivalence and Equilibrium Theorem 4.1

Formalizes the reachable-subspace Generalized Riccati Equation (GRE) equivalence at equilibrium
$x[0] = 0$ and the equilibrium version of Theorem 4.1 (``,
`4_Framework_attack.tex:38-51`) under Assumption 2.1 and Assumption 4.1 alone (without assuming
full-space `IsAdmissibleGRE`), for Sribalaji C. Anand and André M. H. Teixeira, *Stealthy
Cyber-Attack Design Using Dynamic Programming* (`arXiv:2109.02954v1`):

1. **Reachable-Subspace GRE Admissibility (`IsReachableAdmissibleGRE`)**:
   - At equilibrium initialization $x[0] = 0$, nonnegativity of the indefinite horizon cost
     $\forall a,\; 0 \le J_{N_h}(0, a)$ holds if and only if at every step $0 \le k \le N_h$,
     $R + B_{cl}^T X_{k+1} B_{cl} \succeq 0$ and $x^T (S + A_{cl}^T X_{k+1} B_{cl}) w = 0$ for
     every state $x$ reachable at step $k$ from $x[0] = 0$ and every
     $w \in \ker(R + B_{cl}^T X_{k+1} B_{cl})$ (`isReachableAdmissibleGRE_iff_forall_nonneg`).
   - For the Lagrangian weights `(lagrangeQ, lagrangeS, lagrangeR)`, this holds if and only if
     $(\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p) \succeq 0$
     (`isReachableAdmissibleGRE_lagrange_iff_posSemidef`), so dual feasibility
     $\gamma \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$ automatically
     implies `IsReachableAdmissibleGRE` (`isReachableAdmissibleGRE_of_mem_oogDualFeasibleSet`).
   - Conversely, full-space `IsAdmissibleGRE` at any $\gamma \ge 0$ implies dual feasibility and
     bounded attack impact (`mem_oogDualFeasibleSet_of_isAdmissibleGRE`,
     `4_Framework_attack.tex:103`).
2. **Theorem 4.1 at Equilibrium (``, `4_Framework_attack.tex:38-51`)**:
   - Under Assumption 2.1 (`IsAtEquilibrium x₀`) and dual LMI feasibility (in particular,
     Assumption 4.1 `IsBoundedOOGDual 𝒯p 𝒯r` at $\gamma^* = \mathrm{oogDualValue}\;
     \mathcal{T}_p\; \mathcal{T}_r$), the DP attack policy $a^*[k] = -K_k x[k] + G_k v[k]$
     achieves and characterizes the exact minimum of `\eqref{indefinite_formulation}`
     (`thm_DP_equilibrium_cost_eq`, `thm_DP_equilibrium_le_cost`,
     `thm_DP_equilibrium_optimal_iff`, `thm_DP_equilibrium_indefinite_optimal_value`), with no
     unwritten `IsAdmissibleGRE` hypothesis.
   - A 1-state counterexample (`thm_DP_nonEquilibrium_counterexample`) demonstrates that at the
     exact dual optimum $\gamma^* = 1 > 0$, full-space `IsAdmissibleGRE` can fail at $k = 0$
     (making the cost unbounded below for $x_0 \ne 0$) even while `IsBoundedOOGDual` and
     `IsReachableAdmissibleGRE` both hold.

## Main declarations

- `Papers.arxiv_2109_02954.IsReachableState`,
  `Papers.arxiv_2109_02954.IsReachableAdmissibleGREStep`,
  `Papers.arxiv_2109_02954.IsReachableAdmissibleGRE`.
- `Papers.arxiv_2109_02954.indefiniteHorizonCost_succ_eq_stage_add_shift`,
  `Papers.arxiv_2109_02954.isReachableAdmissibleGRE_iff_forall_nonneg`,
  `Papers.arxiv_2109_02954.isReachableAdmissibleGRE_lagrange_iff_posSemidef`,
  `Papers.arxiv_2109_02954.isReachableAdmissibleGRE_of_mem_oogDualFeasibleSet`,
  `Papers.arxiv_2109_02954.mem_oogDualFeasibleSet_of_isAdmissibleGRE`.
- `Papers.arxiv_2109_02954.thm_DP_equilibrium_cost_eq`,
  `Papers.arxiv_2109_02954.thm_DP_equilibrium_le_cost`,
  `Papers.arxiv_2109_02954.thm_DP_equilibrium_optimal_iff`,
  `Papers.arxiv_2109_02954.thm_DP_equilibrium_indefinite_optimal_value`,
  `Papers.arxiv_2109_02954.thm_DP_equilibrium`,
  `Papers.arxiv_2109_02954.thm_DP_nonEquilibrium_counterexample`.

## Source correspondence

- `` at equilibrium (`4_Framework_attack.tex:38-51`): `IsReachableAdmissibleGRE`,
  `isReachableAdmissibleGRE_of_mem_oogDualFeasibleSet`, `thm_DP_equilibrium_cost_eq`,
  `thm_DP_equilibrium_le_cost`, `thm_DP_equilibrium_optimal_iff`,
  `thm_DP_equilibrium_indefinite_optimal_value`, `thm_DP_equilibrium`.
- `4_Framework_attack.tex:103`: `mem_oogDualFeasibleSet_of_isAdmissibleGRE`.

## Formalization Notes

- At `4_Framework_attack.tex:95`, the paper remarks that when the full-space GRE admissibility
  conditions `\eqref{con_1}`–`\eqref{con_2}` fail, the values of `\eqref{lagrange}` and
  `\eqref{opti_oog_primal}` are unbounded. Under equilibrium initialization $x[0] = 0$, the exact
  necessary and sufficient condition for `\eqref{lagrange}` to be bounded above is
  reachable-subspace GRE admissibility `IsReachableAdmissibleGRE`
  (`isReachableAdmissibleGRE_lagrange_iff_posSemidef`), which is strictly weaker than full-space
  `IsAdmissibleGRE` at the exact dual optimum $\gamma^*$ (`thm_DP_nonEquilibrium_counterexample`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

private lemma isSymm_pinv {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : H.IsSymm) :
    H.pinv.IsSymm := by
  have h1 : Hᴴ.pinv = H.pinvᴴ := Matrix.pinv_conjTranspose H
  rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at h1
  rw [IsSymm, ← h1, hH.eq]

/-! ### Reachable-Subspace GRE Admissibility and Equilibrium Theorem 4.1 -/

section ReachableGRE

variable {nx na : Type*} [Fintype nx] [Fintype na]

/-- State reachability predicate at step `k` starting from equilibrium $x[0] = 0$ under
$(A_{cl}, B_{cl})$. -/
def IsReachableState (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (k : ℕ) (x : nx → ℝ) : Prop :=
  ∃ a : ℕ → na → ℝ, controlTrajectory Acl Bcl 0 a k = x

theorem isReachableState_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (k : ℕ) (x : nx → ℝ) :
    IsReachableState Acl Bcl k x = (∃ a : ℕ → na → ℝ, controlTrajectory Acl Bcl 0 a k = x) := by
  rfl

theorem isReachableState_zero_vec (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ) (k : ℕ) :
    IsReachableState Acl Bcl k 0 :=
  ⟨0, controlTrajectory_zero_init_zero_control Acl Bcl k⟩

theorem IsReachableState.step {Acl : Matrix nx nx ℝ} {Bcl : Matrix nx na ℝ}
    {k : ℕ} {x : nx → ℝ} (hx : IsReachableState Acl Bcl k x) (w : na → ℝ) :
    IsReachableState Acl Bcl (k + 1) (Acl *ᵥ x + Bcl *ᵥ w) := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨fun j ↦ if j < k then a j else w, ?_⟩
  rw [controlTrajectory_succ, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl k h))]
  have hcongr : controlTrajectory Acl Bcl 0 (fun j ↦ if j < k then a j else w) k =
      controlTrajectory Acl Bcl 0 a k :=
    controlTrajectory_congr fun j hj ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj))
  rw [hcongr]

/-- Single-step reachable-subspace GRE admissibility at time index `k`:
1. $R + B_{cl}^T X_{k+1} B_{cl} \succeq 0$ (`\eqref{con_1}`), and
2. for every state $x$ reachable at step $k$ from $x[0] = 0$ and every
   $w \in \ker(R + B_{cl}^T X_{k+1} B_{cl})$, $x^T (S + A_{cl}^T X_{k+1} B_{cl}) w = 0$. -/
def IsReachableAdmissibleGREStep (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) (k : ℕ) : Prop :=
  (greHessian Bcl R Xnext).PosSemidef ∧
    ∀ x : nx → ℝ, IsReachableState Acl Bcl k x →
      ∀ w : na → ℝ, greHessian Bcl R Xnext *ᵥ w = 0 →
        x ⬝ᵥ (greCross Acl Bcl S Xnext *ᵥ w) = 0

theorem isReachableAdmissibleGREStep_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Xnext : Matrix nx nx ℝ) (k : ℕ) :
    IsReachableAdmissibleGREStep Acl Bcl S R Xnext k =
      ((greHessian Bcl R Xnext).PosSemidef ∧
        ∀ x : nx → ℝ, IsReachableState Acl Bcl k x →
          ∀ w : na → ℝ, greHessian Bcl R Xnext *ᵥ w = 0 →
            x ⬝ᵥ (greCross Acl Bcl S Xnext *ᵥ w) = 0) := by rfl

/-- Full-horizon reachable-subspace GRE admissibility over $0 \le k \le N_h$. -/
def IsReachableAdmissibleGRE (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Nh : ℕ) : Prop :=
  ∀ k ≤ Nh, IsReachableAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1)) k

theorem isReachableAdmissibleGRE_def (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (Nh : ℕ) :
    IsReachableAdmissibleGRE Acl Bcl Q S R Nh =
      (∀ k ≤ Nh, IsReachableAdmissibleGREStep Acl Bcl S R
        (greMatrix Acl Bcl Q S R Nh (k + 1)) k) := by rfl

theorem IsAdmissibleGREStep.toReachable {Acl : Matrix nx nx ℝ} {Bcl : Matrix nx na ℝ}
    {S : Matrix nx na ℝ} {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hAdm : IsAdmissibleGREStep Acl Bcl S R Xnext) (k : ℕ) :
    IsReachableAdmissibleGREStep Acl Bcl S R Xnext k := by
  rw [isAdmissibleGREStep_def] at hAdm
  refine ⟨hAdm.1, fun x _ w hw ↦ ?_⟩
  have hker : w ∈ LinearMap.ker (greHessian Bcl R Xnext).mulVecLin := by
    rwa [LinearMap.mem_ker, mulVecLin_apply]
  have hM := hAdm.2 hker
  rw [LinearMap.mem_ker, mulVecLin_apply] at hM
  rw [hM, dotProduct_zero]

theorem IsAdmissibleGRE.toReachable {Acl : Matrix nx nx ℝ} {Bcl : Matrix nx na ℝ}
    {Q : Matrix nx nx ℝ} {S : Matrix nx na ℝ} {R : Matrix na na ℝ} {Nh : ℕ}
    (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh) :
    IsReachableAdmissibleGRE Acl Bcl Q S R Nh := by
  rw [isAdmissibleGRE_def] at hAdm
  exact fun k hk ↦ (hAdm k hk).toReachable k

private lemma dotProduct_greHessian_mulVec_greGainStep_of_reachable
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm) {k : ℕ}
    (hAdm : IsReachableAdmissibleGREStep Acl Bcl S R Xnext k)
    {x : nx → ℝ} (hx : IsReachableState Acl Bcl k x) (w : na → ℝ) :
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
  have hker : H *ᵥ (w - (H.pinv * H) *ᵥ w) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
  have horth : x ⬝ᵥ (M *ᵥ ((H.pinv * H) *ᵥ w)) = x ⬝ᵥ (M *ᵥ w) := by
    have h0 := hAdm.2 x hx (w - (H.pinv * H) *ᵥ w) hker
    rw [mulVec_sub, dotProduct_sub, sub_eq_zero] at h0
    exact h0.symm
  calc
    w ⬝ᵥ (H *ᵥ (greGainStep Acl Bcl S R Xnext *ᵥ x))
        = w ⬝ᵥ ((H * H.pinv * Mᵀ) *ᵥ x) := by
          rw [greGainStep_def, mulVec_mulVec, ← Matrix.mul_assoc]
    _ = w ⬝ᵥ ((H.pinv * H * Mᵀ) *ᵥ x) := by rw [hcomm]
    _ = ((M * H.pinv * H) *ᵥ w) ⬝ᵥ x := by
          have htr : (M * H.pinv * H)ᵀ = H.pinv * H * Mᵀ := by
            simp only [transpose_mul, hH.eq, hHp.eq]
            rw [← Matrix.mul_assoc, hcomm]
          rw [← htr, dotProduct_mulVec, vecMul_transpose]
    _ = x ⬝ᵥ (M *ᵥ ((H.pinv * H) *ᵥ w)) := by
          rw [dotProduct_comm, Matrix.mul_assoc, mulVec_mulVec]
    _ = x ⬝ᵥ (M *ᵥ w) := horth

/-- **Single-step DP completion of squares on reachable states**: under
`IsReachableAdmissibleGREStep` at step `k`, for any state `x` reachable at step `k`, the Bellman
cost-to-go completes the square identically. -/
theorem indefiniteStageCost_completion_of_squares_of_reachable
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm) {k : ℕ}
    (hAdm : IsReachableAdmissibleGREStep Acl Bcl S R Xnext k)
    {x : nx → ℝ} (hx : IsReachableState Acl Bcl k x) (a : na → ℝ) :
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
  rw [greBellmanStepCost_def] at hbell
  have haK : a ⬝ᵥ (H *ᵥ (K *ᵥ x)) = x ⬝ᵥ (M *ᵥ a) :=
    dotProduct_greHessian_mulVec_greGainStep_of_reachable Acl Bcl S hR hX hAdm hx a
  have hKa : (K *ᵥ x) ⬝ᵥ (H *ᵥ a) = x ⬝ᵥ (M *ᵥ a) := by
    calc
      (K *ᵥ x) ⬝ᵥ (H *ᵥ a) = (Hᵀ *ᵥ (K *ᵥ x)) ⬝ᵥ a := by
        rw [dotProduct_mulVec, mulVec_transpose]
      _ = a ⬝ᵥ (H *ᵥ (K *ᵥ x)) := by rw [hH.eq, dotProduct_comm]
      _ = x ⬝ᵥ (M *ᵥ a) := haK
  have hKK : (K *ᵥ x) ⬝ᵥ (H *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x) := by
    rw [dotProduct_greHessian_mulVec_greGainStep_of_reachable Acl Bcl S hR hX hAdm hx (K *ᵥ x)]
    rw [show K = H.pinv * Mᵀ from greGainStep_def Acl Bcl S R Xnext, mulVec_mulVec,
      ← Matrix.mul_assoc]
  have hquad :
      (a + K *ᵥ x) ⬝ᵥ (H *ᵥ (a + K *ᵥ x)) =
        a ⬝ᵥ (H *ᵥ a) + 2 * (x ⬝ᵥ (M *ᵥ a)) + x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, haK, hKa, hKK]
    ring
  have hXstep :
      x ⬝ᵥ (greStep Acl Bcl Q S R Xnext *ᵥ x) =
        x ⬝ᵥ ((Q + Aclᵀ * Xnext * Acl) *ᵥ x) - x ⬝ᵥ ((M * H.pinv * Mᵀ) *ᵥ x) := by
    rw [greStep_def, sub_mulVec, dotProduct_sub]
  rw [hbell, hXstep, hquad]
  ring

/-- **Finite-horizon completion of squares at equilibrium $x[0] = 0$**: under
`IsReachableAdmissibleGRE`, the cumulative indefinite cost from $x[0] = 0$ equals the sum of
nonnegative stage squares $(a[k] + K_k x[k])^T (R + B_{cl}^T X_{k+1} B_{cl}) (a[k] + K_k x[k])$. -/
theorem indefiniteHorizonCost_eq_completion_of_squares_of_reachable
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hAdm : IsReachableAdmissibleGRE Acl Bcl Q S R Nh)
    (a : ℕ → na → ℝ) :
    let x := controlTrajectory Acl Bcl 0 a
    indefiniteHorizonCost Acl Bcl Q S R Nh 0 a =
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
    have hxReach : IsReachableState Acl Bcl k (x k) := ⟨a, rfl⟩
    have hstep := indefiniteStageCost_completion_of_squares_of_reachable Acl Bcl Q S hR hXsymm
      (hAdm k hkle) hxReach (a k)
    have hVsucc : V (k + 1) =
        (Acl *ᵥ x k + Bcl *ᵥ a k) ⬝ᵥ
          (greMatrix Acl Bcl Q S R Nh (k + 1) *ᵥ (Acl *ᵥ x k + Bcl *ᵥ a k)) := by
      dsimp only [V, x]
      rw [controlTrajectory_succ]
    have hVk :
        V k = x k ⬝ᵥ (greStep Acl Bcl Q S R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ x k) := by
      dsimp only [V]
      rw [greMatrix_step Acl Bcl Q S R Nh hkle]
    have hsq : sq k =
        (a k + greGainStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ x k) ⬝ᵥ
          (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
            (a k + greGainStep Acl Bcl S R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ x k)) := by
      dsimp only [sq]
      rw [greGain_def]
    linarith
  rw [indefiniteHorizonCost_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have htele : ∑ k ∈ Finset.range (Nh + 1), (V k - V (k + 1)) = V 0 - V (Nh + 1) := by
    simpa [sub_eq_add_neg] using Finset.sum_range_sub' V (Nh + 1)
  have hVN : V (Nh + 1) = 0 := by
    dsimp only [V]
    rw [greMatrix_terminal, zero_mulVec, dotProduct_zero]
  have hV0 : V 0 = 0 := by
    dsimp only [V, x]
    rw [controlTrajectory_zero, mulVec_zero, dotProduct_zero]
  rw [htele, hVN, hV0, sub_zero, zero_add]

/-- Single-step reachable-subspace GRE admissibility at step `k` holds if and only if the Bellman
cost-to-go is bounded below for every state `x` reachable at step `k`. -/
theorem isReachableAdmissibleGREStep_iff_bddBelow
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm) (k : ℕ) :
    IsReachableAdmissibleGREStep Acl Bcl S R Xnext k ↔
      ∀ x : nx → ℝ, IsReachableState Acl Bcl k x →
        BddBelow (Set.range (greBellmanStepCost Acl Bcl Q S R Xnext x)) := by
  set H := greHessian Bcl R Xnext
  set M := greCross Acl Bcl S Xnext
  have hHsymm : H.IsSymm := isSymm_greHessian Bcl hR hX
  constructor
  · intro hAdm x hx
    refine ⟨x ⬝ᵥ (greStep Acl Bcl Q S R Xnext *ᵥ x), ?_⟩
    rintro _ ⟨a, rfl⟩
    rw [greBellmanStepCost_def,
      indefiniteStageCost_completion_of_squares_of_reachable Acl Bcl Q S hR hX hAdm hx a]
    have hnn := hAdm.1.dotProduct_mulVec_nonneg (a + greGainStep Acl Bcl S R Xnext *ᵥ x)
    simp only [star_trivial] at hnn
    linarith
  · intro hBdd
    refine ⟨?_, ?_⟩
    · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      · intro v
        simp only [star_trivial]
        obtain ⟨B, hB⟩ := hBdd 0 (isReachableState_zero_vec Acl Bcl k)
        by_contra hlt
        push Not at hlt
        set d := v ⬝ᵥ (H *ᵥ v)
        have hd_lt : d < 0 := hlt
        have hd_ne : d ≠ 0 := ne_of_lt hd_lt
        have hquad : ∀ t : ℝ, B ≤ t ^ 2 * d := by
          intro t
          have ht := hB ⟨t • v, rfl⟩
          rw [greBellmanStepCost_expand Acl Bcl Q S R hX 0 (t • v)] at ht
          simp only [mulVec_zero, zero_dotProduct, mul_zero, zero_add, mulVec_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul] at ht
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
    · intro x hx w hw
      obtain ⟨B, hB⟩ := hBdd x hx
      let c := x ⬝ᵥ ((Q + Aclᵀ * Xnext * Acl) *ᵥ x)
      let p := x ⬝ᵥ (M *ᵥ w)
      have hlin : ∀ t : ℝ, B ≤ c + 2 * t * p := by
        intro t
        have ht := hB ⟨t • w, rfl⟩
        rw [greBellmanStepCost_expand Acl Bcl Q S R hX x (t • w)] at ht
        have hHw : H *ᵥ (t • w) = 0 := by rw [mulVec_smul, hw, smul_zero]
        have hMw : x ⬝ᵥ (M *ᵥ (t • w)) = t * p := by
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
        rw [hHw, dotProduct_zero, add_zero, hMw] at ht
        dsimp only [c]
        linarith
      by_contra hp
      have hp' : p ≠ 0 := hp
      have h2p : 2 * p ≠ 0 := by exact mul_ne_zero two_ne_zero hp'
      have ht := hlin ((B - c - 1) / (2 * p))
      have hcancel : 2 * ((B - c - 1) / (2 * p)) * p = B - c - 1 := by
        calc
          2 * ((B - c - 1) / (2 * p)) * p
              = ((B - c - 1) / (2 * p)) * (2 * p) := by ring
          _ = B - c - 1 := div_mul_cancel₀ _ h2p
      linarith

private lemma greMatrix_succ_succ (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (m k : ℕ) :
    greMatrix Acl Bcl Q S R (m + 1) (k + 1) = greMatrix Acl Bcl Q S R m k := by
  simp only [greMatrix_def]
  congr 1
  omega

private lemma controlTrajectory_succ_shift
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (x₀ : nx → ℝ) (a : ℕ → na → ℝ) (k : ℕ) :
    controlTrajectory Acl Bcl x₀ a (k + 1) =
      controlTrajectory Acl Bcl (Acl *ᵥ x₀ + Bcl *ᵥ a 0) (fun j ↦ a (j + 1)) k := by
  induction k with
  | zero => simp [controlTrajectory_succ, controlTrajectory_zero]
  | succ k ih => rw [controlTrajectory_succ, ih, controlTrajectory_succ]

/-- Single-step dynamic programming decomposition of `indefiniteHorizonCost`: splitting off stage
$k = 0$ leaves the horizon-$m$ cost from the successor state $A_{cl} x_0 + B_{cl} a[0]$ under the
shifted attack sequence $k \mapsto a[k + 1]$. -/
theorem indefiniteHorizonCost_succ_eq_stage_add_shift
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    (m : ℕ) (x₀ : nx → ℝ) (a : ℕ → na → ℝ) :
    indefiniteHorizonCost Acl Bcl Q S R (m + 1) x₀ a =
      indefiniteStageCost Q S R x₀ (a 0) +
        indefiniteHorizonCost Acl Bcl Q S R m (Acl *ᵥ x₀ + Bcl *ᵥ a 0)
          (fun k ↦ a (k + 1)) := by
  rw [indefiniteHorizonCost_def, indefiniteHorizonCost_def, Finset.sum_range_succ']
  simp only [controlTrajectory_zero, controlTrajectory_succ_shift]
  ring

private lemma controlTrajectory_splice
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (aPre u : ℕ → na → ℝ) (s j : ℕ) :
    controlTrajectory Acl Bcl 0 (fun n ↦ if n < s then aPre n else u (n - s)) (s + j) =
      controlTrajectory Acl Bcl (controlTrajectory Acl Bcl 0 aPre s) u j := by
  induction j with
  | zero =>
    rw [Nat.add_zero, controlTrajectory_zero]
    exact controlTrajectory_congr fun i hi ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))
  | succ j ih =>
    rw [← Nat.add_assoc, controlTrajectory_succ, controlTrajectory_succ, ih]
    have hnot : ¬ (s + j < s) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Nat.add_sub_cancel_left]

private lemma indefiniteHorizonCost_splice
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    {Nh m : ℕ} (hm : m ≤ Nh) (aPre u : ℕ → na → ℝ) :
    let s := Nh - m
    let b : ℕ → na → ℝ := fun n ↦ if n < s then aPre n else u (n - s)
    indefiniteHorizonCost Acl Bcl Q S R Nh 0 b =
      (∑ j ∈ Finset.range s,
        indefiniteStageCost Q S R (controlTrajectory Acl Bcl 0 aPre j) (aPre j)) +
        indefiniteHorizonCost Acl Bcl Q S R m (controlTrajectory Acl Bcl 0 aPre s) u := by
  intro s b
  have hNh : Nh + 1 = s + (m + 1) := by omega
  rw [indefiniteHorizonCost_def, hNh, Finset.sum_range_add, indefiniteHorizonCost_def]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < s := Finset.mem_range.mp hj
    have hb : b j = aPre j := ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjlt))
    have htraj : controlTrajectory Acl Bcl 0 b j = controlTrajectory Acl Bcl 0 aPre j :=
      controlTrajectory_congr fun i hi ↦
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (lt_trans hi hjlt)))
    rw [hb, htraj]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (s + j < s) := by omega
    have hb : b (s + j) = u j := by
      dsimp only [b]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Nat.add_sub_cancel_left]
    rw [hb, controlTrajectory_splice]

private lemma reachable_tail_bddBelow_of_forall_nonneg
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) {Nh : ℕ}
    (hNonneg : ∀ a : ℕ → na → ℝ, 0 ≤ indefiniteHorizonCost Acl Bcl Q S R Nh 0 a)
    {m : ℕ} (hm : m ≤ Nh) {x : nx → ℝ} (hx : IsReachableState Acl Bcl (Nh - m) x) :
    BddBelow (Set.range (indefiniteHorizonCost Acl Bcl Q S R m x)) := by
  rcases hx with ⟨aPre, rfl⟩
  let C : ℝ :=
    ∑ j ∈ Finset.range (Nh - m),
      indefiniteStageCost Q S R (controlTrajectory Acl Bcl 0 aPre j) (aPre j)
  refine ⟨-C, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hsplice := indefiniteHorizonCost_splice Acl Bcl Q S R hm aPre u
  have h0 := hNonneg (fun n ↦ if n < Nh - m then aPre n else u (n - (Nh - m)))
  dsimp only at hsplice
  linarith

private lemma reachable_backward_induction
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) {Nh : ℕ}
    (hNonneg : ∀ a : ℕ → na → ℝ, 0 ≤ indefiniteHorizonCost Acl Bcl Q S R Nh 0 a) :
    ∀ m ≤ Nh,
      (∀ j ≤ m,
        IsReachableAdmissibleGREStep Acl Bcl S R
          (greMatrix Acl Bcl Q S R m (j + 1)) (Nh - m + j)) ∧
      (∀ x : nx → ℝ, IsReachableState Acl Bcl (Nh - m) x →
        (∀ u : ℕ → na → ℝ,
          x ⬝ᵥ (greMatrix Acl Bcl Q S R m 0 *ᵥ x) ≤ indefiniteHorizonCost Acl Bcl Q S R m x u) ∧
        (∃ u : ℕ → na → ℝ,
          indefiniteHorizonCost Acl Bcl Q S R m x u =
            x ⬝ᵥ (greMatrix Acl Bcl Q S R m 0 *ᵥ x))) := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hAdm0 : IsReachableAdmissibleGREStep Acl Bcl S R 0 Nh := by
      refine (isReachableAdmissibleGREStep_iff_bddBelow Acl Bcl Q S hR isSymm_zero Nh).mpr
        fun x hx ↦ ?_
      have hx' : IsReachableState Acl Bcl (Nh - 0) x := by simpa using hx
      obtain ⟨B, hB⟩ := reachable_tail_bddBelow_of_forall_nonneg Acl Bcl Q S R hNonneg hm hx'
      refine ⟨B, ?_⟩
      rintro _ ⟨w, rfl⟩
      have hcost : indefiniteHorizonCost Acl Bcl Q S R 0 x (fun _ ↦ w) =
          greBellmanStepCost Acl Bcl Q S R 0 x w := by
        simp [indefiniteHorizonCost_def, greBellmanStepCost_def, controlTrajectory_zero]
      rw [← hcost]
      exact hB ⟨fun _ ↦ w, rfl⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      simpa [greMatrix_terminal] using hAdm0
    · intro x hx
      have hx' : IsReachableState Acl Bcl Nh x := by simpa using hx
      have hX0 : greMatrix Acl Bcl Q S R 0 0 = greStep Acl Bcl Q S R 0 := by
        rw [greMatrix_step Acl Bcl Q S R 0 (le_refl 0), greMatrix_terminal]
      constructor
      · intro u
        have hcost : indefiniteHorizonCost Acl Bcl Q S R 0 x u =
            indefiniteStageCost Q S R x (u 0) +
              (Acl *ᵥ x + Bcl *ᵥ u 0) ⬝ᵥ ((0 : Matrix nx nx ℝ) *ᵥ (Acl *ᵥ x + Bcl *ᵥ u 0)) := by
          simp [indefiniteHorizonCost_def, controlTrajectory_zero]
        rw [hcost,
          indefiniteStageCost_completion_of_squares_of_reachable Acl Bcl Q S hR isSymm_zero
            hAdm0 hx' (u 0), ← hX0]
        have hnn := hAdm0.1.dotProduct_mulVec_nonneg (u 0 + greGainStep Acl Bcl S R 0 *ᵥ x)
        simp only [star_trivial] at hnn
        linarith
      · refine ⟨fun _ ↦ -(greGainStep Acl Bcl S R 0 *ᵥ x), ?_⟩
        have hcost :
            indefiniteHorizonCost Acl Bcl Q S R 0 x (fun _ ↦ -(greGainStep Acl Bcl S R 0 *ᵥ x)) =
              indefiniteStageCost Q S R x (-(greGainStep Acl Bcl S R 0 *ᵥ x)) +
                (Acl *ᵥ x + Bcl *ᵥ (-(greGainStep Acl Bcl S R 0 *ᵥ x))) ⬝ᵥ
                  ((0 : Matrix nx nx ℝ) *ᵥ
                    (Acl *ᵥ x + Bcl *ᵥ (-(greGainStep Acl Bcl S R 0 *ᵥ x)))) := by
          simp [indefiniteHorizonCost_def, controlTrajectory_zero]
        rw [hcost,
          indefiniteStageCost_completion_of_squares_of_reachable Acl Bcl Q S hR isSymm_zero
            hAdm0 hx' (-(greGainStep Acl Bcl S R 0 *ᵥ x)), ← hX0]
        simp
  | succ m ih =>
    intro hm
    have hm_le : m ≤ Nh := Nat.le_of_succ_le hm
    obtain ⟨ihAdm, ihVal⟩ := ih hm_le
    have hXsymm : (greMatrix Acl Bcl Q S R m 0).IsSymm :=
      isSymm_greMatrix Acl Bcl S hQ hR m 0
    have hStepIdx : Nh - (m + 1) + 1 = Nh - m := by omega
    have hAdmStep :
        IsReachableAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R m 0) (Nh - (m + 1)) := by
      refine (isReachableAdmissibleGREStep_iff_bddBelow Acl Bcl Q S hR hXsymm (Nh - (m + 1))).mpr
        fun x hx ↦ ?_
      obtain ⟨B, hB⟩ := reachable_tail_bddBelow_of_forall_nonneg Acl Bcl Q S R hNonneg hm hx
      refine ⟨B, ?_⟩
      rintro _ ⟨w, rfl⟩
      let x₁ : nx → ℝ := Acl *ᵥ x + Bcl *ᵥ w
      have hx₁ : IsReachableState Acl Bcl (Nh - m) x₁ := by
        rw [← hStepIdx]
        exact hx.step w
      obtain ⟨uTail, huTail⟩ := (ihVal x₁ hx₁).2
      let u : ℕ → na → ℝ := fun n ↦ match n with | 0 => w | k + 1 => uTail k
      have hcost : indefiniteHorizonCost Acl Bcl Q S R (m + 1) x u =
          greBellmanStepCost Acl Bcl Q S R (greMatrix Acl Bcl Q S R m 0) x w := by
        rw [indefiniteHorizonCost_succ_eq_stage_add_shift, greBellmanStepCost_def]
        have hu0 : u 0 = w := rfl
        have hushift : (fun k ↦ u (k + 1)) = uTail := rfl
        rw [hu0, hushift]
        exact congrArg (indefiniteStageCost Q S R x w + ·) huTail
      rw [← hcost]
      exact hB ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, greMatrix_succ_succ]
        exact hAdmStep
      | succ j' =>
        have hj' : j' ≤ m := Nat.succ_le_succ_iff.mp hj
        have hidx : Nh - (m + 1) + (j' + 1) = Nh - m + j' := by omega
        rw [greMatrix_succ_succ, hidx]
        exact ihAdm j' hj'
    · intro x hx
      have hXm1 :
          greMatrix Acl Bcl Q S R (m + 1) 0 =
            greStep Acl Bcl Q S R (greMatrix Acl Bcl Q S R m 0) := by
        rw [greMatrix_step Acl Bcl Q S R (m + 1) (Nat.zero_le _), greMatrix_succ_succ]
      constructor
      · intro u
        let x₁ : nx → ℝ := Acl *ᵥ x + Bcl *ᵥ u 0
        have hx₁ : IsReachableState Acl Bcl (Nh - m) x₁ := by
          rw [← hStepIdx]
          exact hx.step (u 0)
        have htail := (ihVal x₁ hx₁).1 (fun k ↦ u (k + 1))
        have hsq :=
          indefiniteStageCost_completion_of_squares_of_reachable Acl Bcl Q S hR hXsymm
            hAdmStep hx (u 0)
        have hnn :=
          hAdmStep.1.dotProduct_mulVec_nonneg
            (u 0 + greGainStep Acl Bcl S R (greMatrix Acl Bcl Q S R m 0) *ᵥ x)
        simp only [star_trivial] at hnn
        rw [indefiniteHorizonCost_succ_eq_stage_add_shift, hXm1]
        dsimp only [x₁] at htail
        linarith
      · let w : na → ℝ := -(greGainStep Acl Bcl S R (greMatrix Acl Bcl Q S R m 0) *ᵥ x)
        let x₁ : nx → ℝ := Acl *ᵥ x + Bcl *ᵥ w
        have hx₁ : IsReachableState Acl Bcl (Nh - m) x₁ := by
          rw [← hStepIdx]
          exact hx.step w
        obtain ⟨uTail, huTail⟩ := (ihVal x₁ hx₁).2
        let u : ℕ → na → ℝ := fun n ↦ match n with | 0 => w | k + 1 => uTail k
        refine ⟨u, ?_⟩
        rw [indefiniteHorizonCost_succ_eq_stage_add_shift, hXm1]
        have hu0 : u 0 = w := rfl
        have hushift : (fun k ↦ u (k + 1)) = uTail := rfl
        rw [hu0, hushift]
        change indefiniteStageCost Q S R x w + indefiniteHorizonCost Acl Bcl Q S R m x₁ uTail =
          x ⬝ᵥ (greStep Acl Bcl Q S R (greMatrix Acl Bcl Q S R m 0) *ᵥ x)
        rw [huTail]
        dsimp only [x₁]
        rw [indefiniteStageCost_completion_of_squares_of_reachable Acl Bcl Q S hR hXsymm
          hAdmStep hx w]
        simp [w]

/-- **Exact reachable-subspace GRE equivalence at equilibrium $x[0] = 0$**: for symmetric $Q, R$
and arbitrary $S$, `IsReachableAdmissibleGRE Acl Bcl Q S R Nh` holds if and only if the
finite-horizon indefinite cost from equilibrium $x[0] = 0$ is nonnegative for every attack sequence
$a$. -/
theorem isReachableAdmissibleGRE_iff_forall_nonneg
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (Nh : ℕ) :
    IsReachableAdmissibleGRE Acl Bcl Q S R Nh ↔
      ∀ a : ℕ → na → ℝ, 0 ≤ indefiniteHorizonCost Acl Bcl Q S R Nh 0 a := by
  constructor
  · intro hAdm a
    rw [indefiniteHorizonCost_eq_completion_of_squares_of_reachable Acl Bcl S hQ hR hAdm a]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hkle : k ≤ Nh := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hAdm k hkle).1.dotProduct_mulVec_nonneg _
  · intro hNonneg k hk
    have hbase := (reachable_backward_induction Acl Bcl S hQ hR hNonneg Nh (le_refl Nh)).1 k hk
    simpa [Nat.sub_self] using hbase

end ReachableGRE

section EquilibriumTheoremDP

variable {nx na np nr : Type*}
  [Fintype nx] [DecidableEq nx] [Fintype na] [Fintype np] [Fintype nr]

/-- **Equivalence between reachable-subspace GRE admissibility and the dual LMI**: for the
Lagrangian weighting matrices `(lagrangeQ, lagrangeS, lagrangeR)` at multiplier $\gamma$,
`IsReachableAdmissibleGRE` holds if and only if
$\gamma \mathcal{T}_r^T \mathcal{T}_r - \mathcal{T}_p^T \mathcal{T}_p \succeq 0$. -/
theorem isReachableAdmissibleGRE_lagrange_iff_posSemidef
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ) :
    IsReachableAdmissibleGRE Acl Bcl (lagrangeQ Cp Cr γ)
        (lagrangeS Cp Dp Cr Dr γ) (lagrangeR Dp Dr γ) Nh ↔
      (γ • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
        (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef := by
  rw [isReachableAdmissibleGRE_iff_forall_nonneg Acl Bcl _
    (isSymm_lagrangeQ Cp Cr γ) (isSymm_lagrangeR Dp Dr γ) Nh, posSemidef_dualMatrix_iff]
  constructor
  · intro h aStack
    have h0 := h (unstackSignal Nh aStack)
    rw [indefiniteHorizonCost_lagrange_eq_quad Acl Bcl Cp Dp Cr Dr γ Nh isAtEquilibrium_zero,
      stackSignal_unstackSignal] at h0
    exact h0
  · intro h a
    rw [indefiniteHorizonCost_lagrange_eq_quad Acl Bcl Cp Dp Cr Dr γ Nh isAtEquilibrium_zero]
    exact h (stackSignal Nh a)

/-- Any dual-feasible multiplier $\gamma \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\;
\mathcal{T}_r$ automatically satisfies `IsReachableAdmissibleGRE` (with no extra hypothesis). -/
theorem isReachableAdmissibleGRE_of_mem_oogDualFeasibleSet
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    {γ : ℝ} (Nh : ℕ)
    (hDual : γ ∈ oogDualFeasibleSet
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh)) :
    IsReachableAdmissibleGRE Acl Bcl (lagrangeQ Cp Cr γ)
      (lagrangeS Cp Dp Cr Dr γ) (lagrangeR Dp Dr γ) Nh :=
  (isReachableAdmissibleGRE_lagrange_iff_posSemidef Acl Bcl Cp Dp Cr Dr γ Nh).mpr
    (mem_oogDualFeasibleSet_iff.mp hDual).2

/-- **Sufficiency of full-space GRE admissibility for bounded impact
(`4_Framework_attack.tex:103`)**: if $\gamma \ge 0$ and `IsAdmissibleGRE` holds for the Lagrangian
weights at $\gamma$, then $\gamma \in \mathrm{oogDualFeasibleSet}\; \mathcal{T}_p\; \mathcal{T}_r$
(so `IsBoundedOOGDual 𝒯p 𝒯r` holds and $\gamma^* \le \gamma$). -/
theorem mem_oogDualFeasibleSet_of_isAdmissibleGRE
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (Nh : ℕ)
    (hAdm : IsAdmissibleGRE Acl Bcl (lagrangeQ Cp Cr γ)
      (lagrangeS Cp Dp Cr Dr γ) (lagrangeR Dp Dr γ) Nh) :
    γ ∈ oogDualFeasibleSet
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh) :=
  mem_oogDualFeasibleSet_iff.mpr
    ⟨hγ, (isReachableAdmissibleGRE_lagrange_iff_posSemidef Acl Bcl Cp Dp Cr Dr γ Nh).mp
      hAdm.toReachable⟩

/-- **Theorem 4.1 at Equilibrium (``, `4_Framework_attack.tex:38-51`), Part 1**:
under Assumption 2.1 (`IsAtEquilibrium x₀`) and dual LMI feasibility (in particular, Assumption 4.1
`IsBoundedOOGDual` at $\gamma^* = \mathrm{oogDualValue}$), the DP attack policy
$a^*[k] = -K_k x[k] + G_k v[k]$ achieves cost $x[0]^T X_0 x[0] = 0$ for every parameter sequence
$v$, with no additional `IsAdmissibleGRE` hypothesis. -/
theorem thm_DP_equilibrium_cost_eq [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ)
    (hPSD : (γ • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
      (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (v : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γ; let S := lagrangeS Cp Dp Cr Dr γ; let R := lagrangeR Dp Dr γ
    indefiniteHorizonCost Acl Bcl Q S R Nh x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) =
      x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) := by
  intro Q S R
  have hx0 : x₀ = 0 := isAtEquilibrium_iff.mp hx₀
  subst hx0
  have hAdm := (isReachableAdmissibleGRE_lagrange_iff_posSemidef Acl Bcl Cp Dp Cr Dr γ Nh).mpr hPSD
  rw [indefiniteHorizonCost_eq_completion_of_squares_of_reachable Acl Bcl S
    (isSymm_lagrangeQ Cp Cr γ) (isSymm_lagrangeR Dp Dr γ) hAdm
    (dpOptimalAttack Acl Bcl Q S R Nh 0 v)]
  simp only [mulVec_zero, dotProduct_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [dpOptimalAttack_add_greGain_mulVec, greNullProj_def,
    greHessian_mulVec_greNullProjStep_mulVec, dotProduct_zero]

/-- **Theorem 4.1 at Equilibrium (``, `4_Framework_attack.tex:38-51`), Part 2**:
under Assumption 2.1 (`IsAtEquilibrium x₀`) and dual LMI feasibility, every attack sequence $a$
satisfies $x[0]^T X_0 x[0] \le \mathrm{indefiniteHorizonCost}\; \dots\; x_0\; a$. -/
theorem thm_DP_equilibrium_le_cost
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ)
    (hPSD : (γ • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
      (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (a : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γ; let S := lagrangeS Cp Dp Cr Dr γ; let R := lagrangeR Dp Dr γ
    x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) ≤ indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a := by
  intro Q S R
  have hx0 : x₀ = 0 := isAtEquilibrium_iff.mp hx₀
  subst hx0
  have hAdm := (isReachableAdmissibleGRE_lagrange_iff_posSemidef Acl Bcl Cp Dp Cr Dr γ Nh).mpr hPSD
  simp only [mulVec_zero, dotProduct_zero]
  exact (isReachableAdmissibleGRE_iff_forall_nonneg Acl Bcl S
    (isSymm_lagrangeQ Cp Cr γ) (isSymm_lagrangeR Dp Dr γ) Nh).mp hAdm a

/-- **Theorem 4.1 at Equilibrium (``, `4_Framework_attack.tex:38-51`), Part 3**:
under Assumption 2.1 (`IsAtEquilibrium x₀`) and dual LMI feasibility, an attack sequence $a$
minimizes the indefinite horizon cost `\eqref{indefinite_formulation}` if and only if it satisfies
the DP parameterization $a[k] = -K_k x[k] + G_k v[k]$ (`\eqref{attack_DP}`) for all
$0 \le k \le N_h$. -/
theorem thm_DP_equilibrium_optimal_iff [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ)
    (hPSD : (γ • ((blockToeplitz Acl Bcl Cr Dr Nh)ᵀ * blockToeplitz Acl Bcl Cr Dr Nh) -
      (blockToeplitz Acl Bcl Cp Dp Nh)ᵀ * blockToeplitz Acl Bcl Cp Dp Nh).PosSemidef)
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) (a : ℕ → na → ℝ) :
    let Q := lagrangeQ Cp Cr γ; let S := lagrangeS Cp Dp Cr Dr γ; let R := lagrangeR Dp Dr γ
    let x := controlTrajectory Acl Bcl x₀ a
    indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a =
        x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) ↔
      ∃ v : ℕ → na → ℝ, ∀ k ≤ Nh,
        a k = -(greGain Acl Bcl Q S R Nh k *ᵥ x k) + greNullProj Acl Bcl Q S R Nh k *ᵥ v k := by
  intro Q S R x
  have hx0 : x₀ = 0 := isAtEquilibrium_iff.mp hx₀
  subst hx0
  have hAdm := (isReachableAdmissibleGRE_lagrange_iff_posSemidef Acl Bcl Cp Dp Cr Dr γ Nh).mpr hPSD
  rw [indefiniteHorizonCost_eq_completion_of_squares_of_reachable Acl Bcl S
    (isSymm_lagrangeQ Cp Cr γ) (isSymm_lagrangeR Dp Dr γ) hAdm a]
  simp only [mulVec_zero, dotProduct_zero]
  have hnonneg : ∀ k ∈ Finset.range (Nh + 1),
      0 ≤ (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k) ⬝ᵥ
        (greHessian Bcl R (greMatrix Acl Bcl Q S R Nh (k + 1)) *ᵥ
          (a k + greGain Acl Bcl Q S R Nh k *ᵥ x k)) := by
    intro k hk
    exact (hAdm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1.dotProduct_mulVec_nonneg _
  constructor
  · intro hsum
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
      rw [greNullProj_def, greNullProjStep_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hzero,
        mulVec_zero, sub_zero]
    rw [hproj]
    abel
  · rintro ⟨v, hv⟩
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkle : k ≤ Nh := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hak : a k + greGain Acl Bcl Q S R Nh k *ᵥ x k =
        greNullProj Acl Bcl Q S R Nh k *ᵥ v k := by
      rw [hv k hkle]
      abel
    rw [hak, greNullProj_def, greHessian_mulVec_greNullProjStep_mulVec, dotProduct_zero]

/-- **Theorem 4.1 at Equilibrium (``, `\eqref{indefinite_formulation}`,
`4_Framework_attack.tex:47`)**: under Assumption 2.1 (`IsAtEquilibrium x₀`) and Assumption 4.1
(`IsBoundedOOGDual 𝒯p 𝒯r`) with $\gamma^* = \mathrm{oogDualValue}\; \mathcal{T}_p\; \mathcal{T}_r$,
the optimal value $-\inf_a \mathrm{indefiniteHorizonCost}\; \dots\; x_0\; a$ equals
$-x[0]^T X_0 x[0]$ (with no additional `IsAdmissibleGRE` hypothesis). -/
theorem thm_DP_equilibrium_indefinite_optimal_value
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (Nh : ℕ)
    (hBdd : IsBoundedOOGDual
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) :
    let γStar := oogDualValue (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh)
    let Q := lagrangeQ Cp Cr γStar
    let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar;
    -sInf (Set.range (indefiniteHorizonCost Acl Bcl Q S R Nh x₀)) =
      -(x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀)) := by
  classical
  intro γStar Q S R
  have hPSD := (mem_oogDualFeasibleSet_iff.mp (thm_OOG_oogDualValue_mem hBdd)).2
  congr 1
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀), ?_⟩
      ⟨dpOptimalAttack Acl Bcl Q S R Nh x₀ 0,
        thm_DP_equilibrium_cost_eq Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ 0⟩
    rintro _ ⟨a, rfl⟩
    exact thm_DP_equilibrium_le_cost Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ a
  · refine le_csInf ⟨_, ⟨dpOptimalAttack Acl Bcl Q S R Nh x₀ 0, rfl⟩⟩ ?_
    rintro _ ⟨a, rfl⟩
    exact thm_DP_equilibrium_le_cost Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ a

/-- **Theorem 4.1 (Combined Equilibrium Statement, ``,
`4_Framework_attack.tex:38-51`)**: under Assumption 2.1 (`IsAtEquilibrium x₀`) and Assumption 4.1
(`IsBoundedOOGDual 𝒯p 𝒯r`) alone with $\gamma^* = \mathrm{oogDualValue}\; \mathcal{T}_p\;
\mathcal{T}_r$, the DP optimal policy $a^*[k] = -K_k x[k] + G_k v[k]$ achieves and characterizes all
minimizers of the indefinite cost in `\eqref{indefinite_formulation}`, and its optimal value equals
$-x[0]^T X_0 x[0]$. -/
theorem thm_DP_equilibrium [DecidableEq na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (Nh : ℕ)
    (hBdd : IsBoundedOOGDual
      (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh))
    {x₀ : nx → ℝ} (hx₀ : IsAtEquilibrium x₀) :
    let γStar := oogDualValue (blockToeplitz Acl Bcl Cp Dp Nh) (blockToeplitz Acl Bcl Cr Dr Nh)
    let Q := lagrangeQ Cp Cr γStar
    let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    (∀ v : ℕ → na → ℝ,
      indefiniteHorizonCost Acl Bcl Q S R Nh x₀ (dpOptimalAttack Acl Bcl Q S R Nh x₀ v) =
        x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀)) ∧
    (∀ a : ℕ → na → ℝ,
      x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) ≤ indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a) ∧
    (∀ a : ℕ → na → ℝ,
      let x := controlTrajectory Acl Bcl x₀ a
      indefiniteHorizonCost Acl Bcl Q S R Nh x₀ a =
          x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀) ↔
        ∃ v : ℕ → na → ℝ, ∀ k ≤ Nh,
          a k = -(greGain Acl Bcl Q S R Nh k *ᵥ x k) + greNullProj Acl Bcl Q S R Nh k *ᵥ v k) ∧
    -sInf (Set.range (indefiniteHorizonCost Acl Bcl Q S R Nh x₀)) =
      -(x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₀)) := by
  intro γStar Q S R
  have hPSD := (mem_oogDualFeasibleSet_iff.mp (thm_OOG_oogDualValue_mem hBdd)).2
  exact ⟨fun v ↦ thm_DP_equilibrium_cost_eq Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ v,
    fun a ↦ thm_DP_equilibrium_le_cost Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ a,
    fun a ↦ thm_DP_equilibrium_optimal_iff Acl Bcl Cp Dp Cr Dr γStar Nh hPSD hx₀ a,
    thm_DP_equilibrium_indefinite_optimal_value Acl Bcl Cp Dp Cr Dr Nh hBdd hx₀⟩

/-- **Separation between `IsBoundedOOGDual` / `IsReachableAdmissibleGRE` and full-space
`IsAdmissibleGRE`**: for the 1-state system $A_{cl} = 1$, $B_{cl} = 1$, $C_p = 1$, $D_p = 0$,
$C_r = 0$, $D_r = 1$ over horizon $N_h = 1$, Assumption 4.1 holds with exact dual optimum
$\gamma^* = 1 > 0$ and `IsReachableAdmissibleGRE` holds, yet full-space `IsAdmissibleGRE` fails
at $k = 0$ ($H_0 = 0$ while $M_0 = -1 \ne 0$) and the indefinite cost from $x_0 = 1$ is unbounded
below. -/
theorem thm_DP_nonEquilibrium_counterexample :
    let Acl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bcl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Dp : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Cr : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Dr : Matrix (Fin 1) (Fin 1) ℝ := 1
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp 1
    let 𝒯r := blockToeplitz Acl Bcl Cr Dr 1
    let γStar := oogDualValue 𝒯p 𝒯r
    let Q := lagrangeQ Cp Cr γStar
    let S := lagrangeS Cp Dp Cr Dr γStar
    let R := lagrangeR Dp Dr γStar
    IsBoundedOOGDual 𝒯p 𝒯r ∧
      γStar = 1 ∧
      IsReachableAdmissibleGRE Acl Bcl Q S R 1 ∧
      ¬ IsAdmissibleGRE Acl Bcl Q S R 1 ∧
      ¬ BddBelow (Set.range (indefiniteHorizonCost Acl Bcl Q S R 1 (fun _ ↦ 1))) := by
  intro Acl Bcl Cp Dp Cr Dr 𝒯p 𝒯r γStar Q S R
  have h1Mem : (1 : ℝ) ∈ oogDualFeasibleSet 𝒯p 𝒯r := by
    rw [mem_oogDualFeasibleSet_iff]
    refine ⟨zero_le_one, (posSemidef_dualMatrix_iff 𝒯p 𝒯r 1).mpr fun a ↦ ?_⟩
    have ha := l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cp Dp 1
      (isAtEquilibrium_zero (nx := Fin 1)) (unstackSignal 1 a)
    have hr := l2HorizonEnergy_linearOutput_eq_quad Acl Bcl Cr Dr 1
      (isAtEquilibrium_zero (nx := Fin 1)) (unstackSignal 1 a)
    dsimp only at ha hr
    rw [stackSignal_unstackSignal] at ha hr
    have hQuad : a ⬝ᵥ ((1 : ℝ) • (𝒯rᵀ * 𝒯r) - 𝒯pᵀ * 𝒯p) *ᵥ a =
        l2HorizonEnergy 1 (linearOutput Acl Bcl Cr Dr 0 (unstackSignal 1 a)) -
          l2HorizonEnergy 1 (linearOutput Acl Bcl Cp Dp 0 (unstackSignal 1 a)) := by
      rw [ha, hr]
      simp [𝒯p, 𝒯r, sub_mulVec, dotProduct_sub]
    rw [hQuad]
    simp only [l2HorizonEnergy_def, Finset.sum_range_succ, Finset.sum_range_zero,
      linearOutput_apply, controlTrajectory_zero, controlTrajectory_succ, Acl, Bcl, Cp, Dp, Cr, Dr,
      mulVec_zero, zero_mulVec, one_mulVec, Pi.zero_apply, zero_add, add_zero, dotProduct,
      Fin.sum_univ_one]
    nlinarith [sq_nonneg (unstackSignal 1 a 1 0)]
  have hBdd : IsBoundedOOGDual 𝒯p 𝒯r := isBoundedOOGDual_iff.mpr ⟨1, h1Mem⟩
  have hγ1 : γStar = 1 := by
    change oogDualValue 𝒯p 𝒯r = 1
    rw [← thm_OOG_strong_duality]
    refine le_antisymm (oogPrimalValue_le_of_mem_oogDualFeasibleSet h1Mem) ?_
    have hMemObj : (1 : ℝ) ∈ oogPrimalObjectiveSet 𝒯p 𝒯r := by
      rw [← closedLoop_stealthy_impact_set_eq_oogPrimalObjectiveSet Acl Bcl Cp Dp Cr Dr 1
        (isAtEquilibrium_zero (nx := Fin 1))]
      refine ⟨fun k _ ↦ if k = 0 then 1 else 0, ?_, ?_⟩
      · simp [l2HorizonEnergy_def, linearOutput_apply, Cr, Dr, dotProduct]
      · simp [l2HorizonEnergy_def, Finset.sum_range_succ, linearOutput_apply,
          controlTrajectory_zero, controlTrajectory_succ, Acl, Bcl, Cp, Dp, dotProduct]
    rw [oogPrimalValue_def]
    refine le_csSup ?_ hMemObj
    rw [BddAbove, ← oogDualFeasibleSet_eq_upperBounds_primal]
    exact ⟨1, h1Mem⟩
  have hReach : IsReachableAdmissibleGRE Acl Bcl Q S R 1 := by
    have hDual : γStar ∈ oogDualFeasibleSet 𝒯p 𝒯r := hγ1 ▸ h1Mem
    exact isReachableAdmissibleGRE_of_mem_oogDualFeasibleSet Acl Bcl Cp Dp Cr Dr 1 hDual
  have hQeq : Q = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [Q, Cp, Cr]
    rw [lagrangeQ_def, hγ1]
    simp
  have hSeq : S = 0 := by
    dsimp only [S, Cp, Dp, Cr, Dr]
    rw [lagrangeS_def, hγ1]
    simp
  have hReq : R = 1 := by
    dsimp only [R, Dp, Dr]
    rw [lagrangeR_def, hγ1]
    simp
  have hX1 : greMatrix Acl Bcl Q S R 1 1 = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [greMatrix_step Acl Bcl Q S R 1 (le_refl 1), greMatrix_terminal, greStep_def, greCross_def,
      hQeq, hSeq]
    simp
  have hNotAdm : ¬ IsAdmissibleGRE Acl Bcl Q S R 1 := by
    intro hAdm
    rw [isAdmissibleGRE_def] at hAdm
    have hstep0 := hAdm 0 (Nat.zero_le 1)
    rw [isAdmissibleGREStep_def] at hstep0
    have hker0 := hstep0.2
    have hv : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        LinearMap.ker (greHessian Bcl R (greMatrix Acl Bcl Q S R 1 1)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, greHessian_def, hX1, hReq]
      simp [Bcl]
    have hM := hker0 hv
    rw [LinearMap.mem_ker, mulVecLin_apply, greCross_def, hX1, hSeq] at hM
    have h0 := congrFun hM 0
    simp [Acl, Bcl, neg_mulVec, one_mulVec] at h0
  have hNotBdd :
      ¬ BddBelow (Set.range (indefiniteHorizonCost Acl Bcl Q S R 1 (fun _ ↦ 1))) := by
    rintro ⟨B, hB⟩
    let t : ℝ := (|B| + 3) / 2
    let a : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then t else 0
    have hle := hB ⟨a, rfl⟩
    have hcost :
        indefiniteHorizonCost Acl Bcl Q S R 1 (fun _ ↦ 1) a = -2 - 2 * t := by
      rw [indefiniteHorizonCost_def, Finset.sum_range_succ, Finset.sum_range_one]
      have hx0 : controlTrajectory Acl Bcl (fun _ ↦ 1) a 0 = fun _ ↦ 1 := rfl
      have hx1 : controlTrajectory Acl Bcl (fun _ ↦ 1) a 1 = fun _ ↦ 1 + t := by
        rw [controlTrajectory_succ, hx0]
        ext i
        fin_cases i
        simp [Acl, Bcl, a]
      rw [hx0, hx1, hQeq, hSeq, hReq]
      simp [indefiniteStageCost_def, a, dotProduct, neg_mulVec, one_mulVec]
      ring
    rw [hcost] at hle
    dsimp only [t] at hle
    linarith [neg_abs_le B, abs_nonneg B]
  exact ⟨hBdd, hγ1, hReach, hNotAdm, hNotBdd⟩

end EquilibriumTheoremDP

end Papers.arxiv_2109_02954

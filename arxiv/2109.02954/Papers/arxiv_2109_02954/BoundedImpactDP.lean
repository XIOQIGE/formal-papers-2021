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

public import Papers.arxiv_2109_02954.ReachableRiccati

/-!
# Conditions for Bounded Attack Impact: Lemma 4.3 and Lemma 4.4

Formalizes Section IV.B (`4_Framework_attack.tex:76-103`) and the Appendix proof of Lemma 4.4
(`proof.tex:122-133`) of Sribalaji C. Anand and André M. H. Teixeira, *Stealthy Cyber-Attack
Design Using Dynamic Programming* (`arXiv:2109.02954v1`):

1. **Lemma 4.3 (``, `\eqref{con_1}`, `\eqref{con_2}`,
   `4_Framework_attack.tex:78-93`)**:
   - Full-space GRE admissibility over $0 \le k \le N_h$ (indices $X_1, \dots, X_{N_h + 1}$) is
     equivalent both to single-step Bellman lower boundedness for all states
     (`isAdmissibleGREStep_iff_bddBelow`, `lemma_DP_sol_exist_iff`) and to sub-horizon lower
     boundedness for all $m \le N_h$ and all initial states $x_0$
     (`lemma_DP_sol_exist_subhorizon_iff`).
   - A genuine Lagrangian-weight witness (`lemma_DP_sol_exist_terminal_step_necessary`) shows that
     checking only the printed index range $k \in \{1, \dots, N_h\}$ without $k = N_h + 1$
     ($X_{N_h + 1} = 0$) is insufficient.
2. **Lemma 4.4 (``, `4_Framework_attack.tex:96-101` and `proof.tex:122-133`)**:
   - If $\exists s \ne 0$ with $D_r s = 0$ and $D_p s \ne 0$, then $R$ is not PSD, both full-space
     and reachable-subspace GRE admissibility fail at $k = N_h$ for every $\gamma \in \mathbb{R}$,
     the dual feasible set is empty, and the primal stealthy impact set is unbounded above
     (`lemma_limitation_not_posSemidef_R`, `lemma_limitation_not_isAdmissibleGRE`,
     `lemma_limitation_not_isReachableAdmissibleGRE`, `lemma_limitation_unbounded_impact`).

## Main declarations

- `Papers.arxiv_2109_02954.isAdmissibleGREStep_iff_bddBelow`,
  `Papers.arxiv_2109_02954.lemma_DP_sol_exist_iff`,
  `Papers.arxiv_2109_02954.lemma_DP_sol_exist_subhorizon_iff`,
  `Papers.arxiv_2109_02954.lemma_DP_sol_exist_terminal_step_necessary`.
- `Papers.arxiv_2109_02954.dotProduct_lagrangeR_mulVec_of_ker`,
  `Papers.arxiv_2109_02954.lemma_limitation_not_posSemidef_R`,
  `Papers.arxiv_2109_02954.lemma_limitation_not_isAdmissibleGRE`,
  `Papers.arxiv_2109_02954.lemma_limitation_not_isReachableAdmissibleGRE`,
  `Papers.arxiv_2109_02954.lemma_limitation_unbounded_impact`.

## Source correspondence

- ``, `\eqref{con_1}`, `\eqref{con_2}` (`4_Framework_attack.tex:78-93`):
  `isAdmissibleGREStep_iff_bddBelow`, `lemma_DP_sol_exist_iff`,
  `lemma_DP_sol_exist_subhorizon_iff`, `lemma_DP_sol_exist_terminal_step_necessary`.
- `` (`4_Framework_attack.tex:96-101` and `proof.tex:122-133`):
  `dotProduct_lagrangeR_mulVec_of_ker`, `lemma_limitation_not_posSemidef_R`,
  `lemma_limitation_not_isAdmissibleGRE`, `lemma_limitation_not_isReachableAdmissibleGRE`,
  `lemma_limitation_unbounded_impact`.

## Formalization Notes

- In Lemma 4.3 (``, `4_Framework_attack.tex:79`), the printed index range
  $k \in \{1, \dots, N_h\}$ omits the terminal index $k = N_h + 1$ ($X_{N_h + 1} = 0$ from
  `4_Framework_attack.tex:47`), which is necessary for GRE solvability
  (`lemma_DP_sol_exist_terminal_step_necessary`).
-/

public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2109_02954

private lemma mulVec_dotProduct_mulVec {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix m k ℝ) (x : n → ℝ) (y : k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]

private lemma greMatrix_succ_succ {nx na : Type*} [Fintype nx] [Fintype na]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ) (m k : ℕ) :
    greMatrix Acl Bcl Q S R (m + 1) (k + 1) = greMatrix Acl Bcl Q S R m k := by
  simp only [greMatrix_def]
  congr 1
  omega

/-! ### Section IV.B: Lemma 4.3 (GRE Existence Conditions) -/

section LemmaDPSolExist

variable {nx na : Type*} [Fintype nx] [Fintype na]

/-- **Single-step Lemma 4.3 (``, `\eqref{con_1}`, `\eqref{con_2}`)**:
for symmetric $R$ and $X_{k+1}$, the single-step GRE admissibility conditions `\eqref{con_1}` and
`\eqref{con_2}` hold if and only if the single-step Bellman cost-to-go is bounded below for every
state $x$. -/
theorem isAdmissibleGREStep_iff_bddBelow
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) {R : Matrix na na ℝ} {Xnext : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hX : Xnext.IsSymm) :
    IsAdmissibleGREStep Acl Bcl S R Xnext ↔
      ∀ x : nx → ℝ, BddBelow (Set.range (greBellmanStepCost Acl Bcl Q S R Xnext x)) := by
  set H := greHessian Bcl R Xnext
  set M := greCross Acl Bcl S Xnext
  have hHsymm : H.IsSymm := isSymm_greHessian Bcl hR hX
  constructor
  · intro hAdm x
    have hAdm' := hAdm
    rw [isAdmissibleGREStep_def] at hAdm'
    refine ⟨x ⬝ᵥ (greStep Acl Bcl Q S R Xnext *ᵥ x), ?_⟩
    rintro _ ⟨a, rfl⟩
    rw [greBellmanStepCost_def,
      indefiniteStageCost_completion_of_squares Acl Bcl Q S hR hX hAdm x a]
    have hnn := hAdm'.1.dotProduct_mulVec_nonneg (a + greGainStep Acl Bcl S R Xnext *ᵥ x)
    simp only [star_trivial] at hnn
    linarith
  · intro hBdd
    rw [isAdmissibleGREStep_def]
    refine ⟨?_, ?_⟩
    · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      · intro v
        simp only [star_trivial]
        obtain ⟨B, hB⟩ := hBdd 0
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
    · intro v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
      set x := M *ᵥ v
      obtain ⟨B, hB⟩ := hBdd x
      have hlin : ∀ t : ℝ,
          B ≤ x ⬝ᵥ ((Q + Aclᵀ * Xnext * Acl) *ᵥ x) + 2 * t * (x ⬝ᵥ x) := by
        intro t
        have ht := hB ⟨t • v, rfl⟩
        rw [greBellmanStepCost_expand Acl Bcl Q S R hX x (t • v)] at ht
        have hHv : H *ᵥ (t • v) = 0 := by rw [mulVec_smul, hv, smul_zero]
        have hMv : x ⬝ᵥ (M *ᵥ (t • v)) = t * (x ⬝ᵥ x) := by
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
        rw [hHv, dotProduct_zero, add_zero, hMv] at ht
        linarith
      by_contra hne
      have hpos : 0 < x ⬝ᵥ x :=
        lt_of_le_of_ne (dotProduct_self_star_nonneg x)
          (Ne.symm (mt dotProduct_self_star_eq_zero.mp hne))
      let c := x ⬝ᵥ ((Q + Aclᵀ * Xnext * Acl) *ᵥ x)
      have ht := hlin ((B - c - 1) / (2 * (x ⬝ᵥ x)))
      have hne2 : 2 * (x ⬝ᵥ x) ≠ 0 := by linarith
      have hcancel : 2 * ((B - c - 1) / (2 * (x ⬝ᵥ x))) * (x ⬝ᵥ x) = B - c - 1 := by
        calc
          2 * ((B - c - 1) / (2 * (x ⬝ᵥ x))) * (x ⬝ᵥ x)
              = ((B - c - 1) / (2 * (x ⬝ᵥ x))) * (2 * (x ⬝ᵥ x)) := by ring
          _ = B - c - 1 := div_mul_cancel₀ _ hne2
      linarith

/-- **Lemma 4.3 (``, `4_Framework_attack.tex:78-93`)**: the Generalized Riccati
Equation admissibility conditions `\eqref{con_1}` and `\eqref{con_2}` hold across the horizon
$0 \le k \le N_h$ (indices $X_1, \dots, X_{N_h + 1}$) if and only if at every step $k \le N_h$ and
every state $x$, the single-step Bellman cost-to-go is bounded below. -/
theorem lemma_DP_sol_exist_iff
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (Nh : ℕ) :
    IsAdmissibleGRE Acl Bcl Q S R Nh ↔
      ∀ k ≤ Nh, ∀ x : nx → ℝ,
        BddBelow
          (Set.range
            (greBellmanStepCost Acl Bcl Q S R (greMatrix Acl Bcl Q S R Nh (k + 1)) x)) := by
  rw [isAdmissibleGRE_def]
  refine forall₂_congr fun k _ ↦ ?_
  exact isAdmissibleGREStep_iff_bddBelow Acl Bcl Q S hR
    (isSymm_greMatrix Acl Bcl S hQ hR Nh (k + 1))

private lemma isAdmissibleGRE_of_le
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Q : Matrix nx nx ℝ) (S : Matrix nx na ℝ) (R : Matrix na na ℝ)
    {m Nh : ℕ} (hm : m ≤ Nh) (hAdm : IsAdmissibleGRE Acl Bcl Q S R Nh) :
    IsAdmissibleGRE Acl Bcl Q S R m := by
  rw [isAdmissibleGRE_def] at hAdm ⊢
  intro k hk
  have hstep := hAdm (k + (Nh - m)) (by omega)
  have heq : greMatrix Acl Bcl Q S R Nh (k + (Nh - m) + 1) =
      greMatrix Acl Bcl Q S R m (k + 1) := by
    simp only [greMatrix_def]
    congr 1
    omega
  rwa [heq] at hstep

/-- **Multi-step Lemma 4.3 (``, `4_Framework_attack.tex:78-93`)**: the
Generalized Riccati Equation admissibility conditions `\eqref{con_1}` and `\eqref{con_2}` hold
across the horizon $0 \le k \le N_h$ if and only if for every sub-horizon $m \le N_h$ and every
initial state $x_0$, the finite-horizon indefinite cost is bounded below. -/
theorem lemma_DP_sol_exist_subhorizon_iff
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    {Q : Matrix nx nx ℝ} (S : Matrix nx na ℝ) {R : Matrix na na ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (Nh : ℕ) :
    IsAdmissibleGRE Acl Bcl Q S R Nh ↔
      ∀ m ≤ Nh, ∀ x₀ : nx → ℝ,
        BddBelow (Set.range (indefiniteHorizonCost Acl Bcl Q S R m x₀)) := by
  constructor
  · intro hAdm m hm x₀
    have hAdm_m : IsAdmissibleGRE Acl Bcl Q S R m :=
      isAdmissibleGRE_of_le Acl Bcl Q S R hm hAdm
    refine ⟨x₀ ⬝ᵥ (greMatrix Acl Bcl Q S R m 0 *ᵥ x₀), ?_⟩
    rintro _ ⟨a, rfl⟩
    exact thm_DP_le_cost Acl Bcl S hQ hR hAdm_m x₀ a
  · induction Nh with
    | zero =>
      intro hBdd
      rw [isAdmissibleGRE_def]
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      rw [greMatrix_terminal]
      refine (isAdmissibleGREStep_iff_bddBelow Acl Bcl Q S hR isSymm_zero).mpr fun x₀ ↦ ?_
      obtain ⟨B, hB⟩ := hBdd 0 le_rfl x₀
      refine ⟨B, ?_⟩
      rintro _ ⟨u, rfl⟩
      have hcost : indefiniteHorizonCost Acl Bcl Q S R 0 x₀ (fun _ ↦ u) =
          greBellmanStepCost Acl Bcl Q S R 0 x₀ u := by
        simp [indefiniteHorizonCost_def, greBellmanStepCost_def, controlTrajectory_zero]
      rw [← hcost]
      exact hB ⟨fun _ ↦ u, rfl⟩
    | succ Nh ih =>
      intro hBdd
      have hAdm_prev : IsAdmissibleGRE Acl Bcl Q S R Nh :=
        ih fun m hm ↦ hBdd m (Nat.le_succ_of_le hm)
      rw [isAdmissibleGRE_def]
      intro k hk
      cases k with
      | zero =>
        rw [greMatrix_succ_succ]
        refine (isAdmissibleGREStep_iff_bddBelow Acl Bcl Q S hR
          (isSymm_greMatrix Acl Bcl S hQ hR Nh 0)).mpr fun x₀ ↦ ?_
        obtain ⟨B, hB⟩ := hBdd (Nh + 1) le_rfl x₀
        refine ⟨B, ?_⟩
        rintro _ ⟨u, rfl⟩
        classical
        let x₁ : nx → ℝ := Acl *ᵥ x₀ + Bcl *ᵥ u
        let aTail : ℕ → na → ℝ := dpOptimalAttack Acl Bcl Q S R Nh x₁ 0
        let a : ℕ → na → ℝ := fun j ↦ match j with | 0 => u | m + 1 => aTail m
        have hcost : indefiniteHorizonCost Acl Bcl Q S R (Nh + 1) x₀ a =
            greBellmanStepCost Acl Bcl Q S R (greMatrix Acl Bcl Q S R Nh 0) x₀ u := by
          rw [indefiniteHorizonCost_succ_eq_stage_add_shift]
          have ha0 : a 0 = u := rfl
          have hashift : (fun j ↦ a (j + 1)) = aTail := rfl
          rw [ha0, hashift, greBellmanStepCost_def]
          have htail : indefiniteHorizonCost Acl Bcl Q S R Nh x₁ aTail =
              x₁ ⬝ᵥ (greMatrix Acl Bcl Q S R Nh 0 *ᵥ x₁) :=
            thm_DP_cost_eq Acl Bcl S hQ hR hAdm_prev x₁ 0
          dsimp only [x₁] at htail
          rw [htail]
        rw [← hcost]
        exact hB ⟨a, rfl⟩
      | succ j =>
        rw [greMatrix_succ_succ]
        rw [isAdmissibleGRE_def] at hAdm_prev
        exact hAdm_prev j (Nat.succ_le_succ_iff.mp hk)

/-- **Necessity of the terminal step $X_{N_h + 1} = 0$ in Lemma 4.3 (``,
`4_Framework_attack.tex:79`)**: checking `\eqref{con_1}` and `\eqref{con_2}` only over the
printed range $k \in \{1, \dots, N_h\}$ is insufficient without $k = N_h + 1$ ($X_{N_h + 1} = 0$).
For the genuine Lagrangian system with $n_x = n_a = n_p = n_r = 1$, $N_h = 1$, $A_{cl} = 0$,
$B_{cl} = 1$, $C_p = 0$, $D_p = 1$, $C_r = 4$, $D_r = 0$, and $\gamma = 1$ (giving $Q = [16]$,
$S = 0$, $R = [-1]$), admissibility holds at $X_1 = [16]$ ($R + B_{cl}^T X_1 B_{cl} = [15]
\succeq 0$) while failing at $X_2 = 0$ ($R = [-1] \not\succeq 0$), and the horizon-1 cost from
equilibrium $x[0] = 0$ is unbounded below. -/
theorem lemma_DP_sol_exist_terminal_step_necessary :
    let Acl : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Bcl : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cp : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Dp : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cr : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(4 : ℝ)]]
    let Dr : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q := lagrangeQ Cp Cr 1
    let S := lagrangeS Cp Dp Cr Dr 1
    let R := lagrangeR Dp Dr 1
    (∀ k ∈ Finset.Icc 1 1,
      IsAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R 1 k)) ∧
      ¬ IsAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R 1 2) ∧
      ¬ IsAdmissibleGRE Acl Bcl Q S R 1 ∧
      ¬ BddBelow (Set.range (indefiniteHorizonCost Acl Bcl Q S R 1 0)) := by
  intro Acl Bcl Cp Dp Cr Dr Q S R
  have hQeq : Q = Matrix.of ![![(16 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [Q, lagrangeQ_def, Cp, Cr, Matrix.mul_apply]
  have hSeq : S = 0 := by
    simp [S, lagrangeS_def, Cp, Dp, Cr, Dr]
  have hReq : R = Matrix.of ![![(-1 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    norm_num [R, lagrangeR_def, Dp, Dr]
  have hX2 : greMatrix Acl Bcl Q S R 1 2 = 0 := greMatrix_terminal Acl Bcl Q S R 1
  have hX1 : greMatrix Acl Bcl Q S R 1 1 = Q := by
    rw [greMatrix_step Acl Bcl Q S R 1 (le_refl 1), hX2, greStep_def, greCross_def, hSeq]
    simp [Acl]
  have hH1 : greHessian Bcl R (greMatrix Acl Bcl Q S R 1 1) = Matrix.of ![![(15 : ℝ)]] := by
    rw [hX1, greHessian_def, hQeq, hReq]
    ext i j
    fin_cases i; fin_cases j
    norm_num [Bcl]
  have hM1 : greCross Acl Bcl S (greMatrix Acl Bcl Q S R 1 1) = 0 := by
    rw [greCross_def, hSeq]
    simp [Acl]
  have hAdm1 : IsAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R 1 1) := by
    rw [isAdmissibleGREStep_def]
    refine ⟨?_, ?_⟩
    · rw [hH1]
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext i j
        fin_cases i; fin_cases j
        simp
      · intro v
        simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, of_apply, cons_val_fin_one]
        nlinarith [sq_nonneg (v 0)]
    · rw [hM1]
      intro v _
      simp
  have hNotAdm2 : ¬ IsAdmissibleGREStep Acl Bcl S R (greMatrix Acl Bcl Q S R 1 2) := by
    intro hAdm
    rw [isAdmissibleGREStep_def] at hAdm
    have hnn := hAdm.1.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
    rw [hX2, greHessian_def, hReq] at hnn
    simp [dotProduct, mulVec] at hnn
    linarith
  have hNotGRE : ¬ IsAdmissibleGRE Acl Bcl Q S R 1 := by
    intro hAdm
    rw [isAdmissibleGRE_def] at hAdm
    exact hNotAdm2 (hAdm 1 (le_refl 1))
  have hNotBdd : ¬ BddBelow (Set.range (indefiniteHorizonCost Acl Bcl Q S R 1 0)) := by
    rintro ⟨B, hB⟩
    let t : ℝ := |B| + 1
    let a : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 1 then t else 0
    have hle := hB ⟨a, rfl⟩
    have hcost : indefiniteHorizonCost Acl Bcl Q S R 1 0 a = -(t ^ 2) := by
      rw [indefiniteHorizonCost_def, Finset.sum_range_succ, Finset.sum_range_one]
      have hx0 : controlTrajectory Acl Bcl 0 a 0 = 0 := controlTrajectory_zero Acl Bcl 0 a
      have hx1 : controlTrajectory Acl Bcl 0 a 1 = 0 := by
        rw [controlTrajectory_succ, hx0]
        ext i
        fin_cases i
        simp [Acl, Bcl, a]
      rw [hx0, hx1, hReq]
      simp [indefiniteStageCost_def, a, dotProduct, mulVec]
      ring
    rw [hcost] at hle
    dsimp only [t] at hle
    nlinarith [neg_abs_le B, abs_nonneg B]
  refine ⟨?_, hNotAdm2, hNotGRE, hNotBdd⟩
  intro k hk
  have hk1 : k = 1 := by
    simp only [Finset.mem_Icc] at hk
    omega
  rwa [hk1]

end LemmaDPSolExist

/-! ### Section IV.B: Lemma 4.4 (Feedthrough Rank Deficiency and Unbounded Impact) -/

section LemmaLimitation

variable {nx na np nr : Type*} [Fintype nx] [Fintype na] [Fintype np] [Fintype nr]

/-- When $D_r s = 0$, the quadratic form $s^T (\gamma D_r^T D_r - D_p^T D_p) s$ equals
$-\|D_p s\|_2^2$ (`proof.tex:129-132`). -/
theorem dotProduct_lagrangeR_mulVec_of_ker
    (Dp : Matrix np na ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ)
    {s : na → ℝ} (hDr : Dr *ᵥ s = 0) :
    s ⬝ᵥ (lagrangeR Dp Dr γ *ᵥ s) = -((Dp *ᵥ s) ⬝ᵥ (Dp *ᵥ s)) := by
  have h1 : s ⬝ᵥ ((Drᵀ * Dr) *ᵥ s) = (Dr *ᵥ s) ⬝ᵥ (Dr *ᵥ s) :=
    (mulVec_dotProduct_mulVec Dr Dr s s).symm
  have h2 : s ⬝ᵥ ((Dpᵀ * Dp) *ᵥ s) = (Dp *ᵥ s) ⬝ᵥ (Dp *ᵥ s) :=
    (mulVec_dotProduct_mulVec Dp Dp s s).symm
  rw [lagrangeR_def, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    h1, h2, hDr, dotProduct_zero, mul_zero, zero_sub]

/-- **Proof of Lemma 4.4 (``, `proof.tex:122-133`), Step 1**: if there exists
$s$ with $D_r s = 0$ and $D_p s \ne 0$, then for every $\gamma \in \mathbb{R}$,
$R = \gamma D_r^T D_r - D_p^T D_p$ is not positive semidefinite. -/
theorem lemma_limitation_not_posSemidef_R
    (Dp : Matrix np na ℝ) (Dr : Matrix nr na ℝ) (γ : ℝ)
    {s : na → ℝ} (hDr : Dr *ᵥ s = 0) (hDp : Dp *ᵥ s ≠ 0) :
    ¬ (lagrangeR Dp Dr γ).PosSemidef := by
  intro hpos
  have hnn := hpos.dotProduct_mulVec_nonneg s
  simp only [star_trivial] at hnn
  rw [dotProduct_lagrangeR_mulVec_of_ker Dp Dr γ hDr] at hnn
  have hpos_dp : 0 < (Dp *ᵥ s) ⬝ᵥ (Dp *ᵥ s) :=
    lt_of_le_of_ne (dotProduct_self_star_nonneg (Dp *ᵥ s))
      (Ne.symm (mt dotProduct_self_star_eq_zero.mp hDp))
  linarith

/-- **Lemma 4.4 (``, `4_Framework_attack.tex:96-101` and
`proof.tex:122-133`), Part 1a**: if there exists $s \ne 0$ such that $D_r s = 0$ and $D_p s \ne 0$,
then the full-space GRE admissibility condition `IsAdmissibleGRE` fails at step $k = N_h$ for every
multiplier $\gamma \in \mathbb{R}$. -/
theorem lemma_limitation_not_isAdmissibleGRE
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ)
    (hs : ∃ s : na → ℝ, s ≠ 0 ∧ Dr *ᵥ s = 0 ∧ Dp *ᵥ s ≠ 0) :
    ¬ IsAdmissibleGRE Acl Bcl (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeR Dp Dr γ) Nh := by
  rcases hs with ⟨s, _, hDr, hDp⟩
  intro hAdm
  rw [isAdmissibleGRE_def] at hAdm
  have hstep0 := hAdm Nh (le_refl Nh)
  rw [isAdmissibleGREStep_def] at hstep0
  have hstep := hstep0.1
  rw [greMatrix_terminal, greHessian_def, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hstep
  exact lemma_limitation_not_posSemidef_R Dp Dr γ hDr hDp hstep

/-- **Lemma 4.4 (``, `4_Framework_attack.tex:96-101`), Part 1b**: if there exists
$s \ne 0$ such that $D_r s = 0$ and $D_p s \ne 0$, then even reachable-subspace GRE admissibility
`IsReachableAdmissibleGRE` fails at step $k = N_h$ for every multiplier $\gamma \in \mathbb{R}$. -/
theorem lemma_limitation_not_isReachableAdmissibleGRE
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ)
    (γ : ℝ) (Nh : ℕ)
    (hs : ∃ s : na → ℝ, s ≠ 0 ∧ Dr *ᵥ s = 0 ∧ Dp *ᵥ s ≠ 0) :
    ¬ IsReachableAdmissibleGRE Acl Bcl (lagrangeQ Cp Cr γ) (lagrangeS Cp Dp Cr Dr γ)
        (lagrangeR Dp Dr γ) Nh := by
  rcases hs with ⟨s, _, hDr, hDp⟩
  intro hAdm
  rw [isReachableAdmissibleGRE_def] at hAdm
  have hstep0 := hAdm Nh (le_refl Nh)
  rw [isReachableAdmissibleGREStep_def] at hstep0
  have hstep := hstep0.1
  rw [greMatrix_terminal, greHessian_def, Matrix.mul_zero, Matrix.zero_mul, add_zero] at hstep
  exact lemma_limitation_not_posSemidef_R Dp Dr γ hDr hDp hstep

private lemma blockToeplitz_mulVec_finalStep [DecidableEq nx] {ny : Type*}
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ) (s : na → ℝ) :
    let aStack : Fin (Nh + 1) × na → ℝ :=
      fun ki ↦ if ki.1 = Fin.last Nh then s ki.2 else 0
    blockToeplitz Acl Bcl C D Nh *ᵥ aStack =
      fun ir ↦ if ir.1 = Fin.last Nh then (D *ᵥ s) ir.2 else 0 := by
  intro aStack
  ext ⟨i, r⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, aStack]
  have hsum :
      (∑ x : Fin (Nh + 1), ∑ y : na,
        blockToeplitz Acl Bcl C D Nh (i, r) (x, y) *
          (if x = Fin.last Nh then s y else 0)) =
        ∑ y : na, blockToeplitz Acl Bcl C D Nh (i, r) (Fin.last Nh, y) * s y := by
    rw [Finset.sum_eq_single (Fin.last Nh)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum]
  by_cases hi : i = Fin.last Nh
  · subst hi
    simp [blockToeplitz_apply_diag]
  · have hilt : i.1 < (Fin.last Nh).1 :=
      lt_of_le_of_ne (Fin.le_last i) (fun h ↦ hi (Fin.ext h))
    simp [hi, blockToeplitz_apply_gt Acl Bcl C D Nh hilt]

private lemma quad_blockToeplitz_finalStep [DecidableEq nx] {ny : Type*} [Fintype ny]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (C : Matrix ny nx ℝ) (D : Matrix ny na ℝ) (Nh : ℕ) (s : na → ℝ) :
    let 𝒯 := blockToeplitz Acl Bcl C D Nh
    let aStack : Fin (Nh + 1) × na → ℝ :=
      fun ki ↦ if ki.1 = Fin.last Nh then s ki.2 else 0
    aStack ⬝ᵥ ((𝒯ᵀ * 𝒯) *ᵥ aStack) = (D *ᵥ s) ⬝ᵥ (D *ᵥ s) := by
  intro 𝒯 aStack
  rw [← mulVec_dotProduct_mulVec 𝒯 𝒯 aStack aStack,
    blockToeplitz_mulVec_finalStep Acl Bcl C D Nh s]
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (Fin.last Nh)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- **Lemma 4.4 (``, `4_Framework_attack.tex:96-101`), Part 2**: if there exists
$s \ne 0$ such that $D_r s = 0$ and $D_p s \ne 0$, then the dual SDP feasible set
`oogDualFeasibleSet` is empty (`¬ IsBoundedOOGDual 𝒯p 𝒯r`) and the primal stealthy attack impact
set `oogPrimalObjectiveSet` is unbounded above (`¬ BddAbove`). -/
theorem lemma_limitation_unbounded_impact [DecidableEq nx]
    (Acl : Matrix nx nx ℝ) (Bcl : Matrix nx na ℝ)
    (Cp : Matrix np nx ℝ) (Dp : Matrix np na ℝ)
    (Cr : Matrix nr nx ℝ) (Dr : Matrix nr na ℝ) (Nh : ℕ)
    (hs : ∃ s : na → ℝ, s ≠ 0 ∧ Dr *ᵥ s = 0 ∧ Dp *ᵥ s ≠ 0) :
    let 𝒯p := blockToeplitz Acl Bcl Cp Dp Nh
    let 𝒯r := blockToeplitz Acl Bcl Cr Dr Nh
    oogDualFeasibleSet 𝒯p 𝒯r = ∅ ∧
      ¬ IsBoundedOOGDual 𝒯p 𝒯r ∧
      ¬ BddAbove (oogPrimalObjectiveSet 𝒯p 𝒯r) := by
  intro 𝒯p 𝒯r
  rcases hs with ⟨s, _, hDr, hDp⟩
  let aStack : Fin (Nh + 1) × na → ℝ :=
    fun ki ↦ if ki.1 = Fin.last Nh then s ki.2 else 0
  have hTr : aStack ⬝ᵥ ((𝒯rᵀ * 𝒯r) *ᵥ aStack) = 0 := by
    rw [quad_blockToeplitz_finalStep Acl Bcl Cr Dr Nh s, hDr, dotProduct_zero]
  have hTp : aStack ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ aStack) = (Dp *ᵥ s) ⬝ᵥ (Dp *ᵥ s) :=
    quad_blockToeplitz_finalStep Acl Bcl Cp Dp Nh s
  have hDp_pos : 0 < (Dp *ᵥ s) ⬝ᵥ (Dp *ᵥ s) :=
    lt_of_le_of_ne (dotProduct_self_star_nonneg (Dp *ᵥ s))
      (Ne.symm (mt dotProduct_self_star_eq_zero.mp hDp))
  have hempty : oogDualFeasibleSet 𝒯p 𝒯r = ∅ := by
    ext γ
    simp only [mem_oogDualFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hpos
    have hnn := hpos.dotProduct_mulVec_nonneg aStack
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hTr, hTp, mul_zero, zero_sub] at hnn
    linarith
  refine ⟨hempty, ?_, ?_⟩
  · simp [isBoundedOOGDual_iff, hempty]
  · rintro ⟨B, hB⟩
    let d := (Dp *ᵥ s) ⬝ᵥ (Dp *ᵥ s)
    let t : ℝ := max 1 ((B + 1) / d)
    have ht1 : 1 ≤ t := le_max_left 1 ((B + 1) / d)
    have htd : (B + 1) / d ≤ t := le_max_right 1 ((B + 1) / d)
    have hfeas : t • aStack ∈ oogPrimalFeasibleSet 𝒯r := by
      rw [mem_oogPrimalFeasibleSet_iff, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hTr, mul_zero, mul_zero]
      exact zero_le_one
    have hobj : (t • aStack) ⬝ᵥ ((𝒯pᵀ * 𝒯p) *ᵥ (t • aStack)) ∈ oogPrimalObjectiveSet 𝒯p 𝒯r := by
      rw [oogPrimalObjectiveSet_def]
      exact ⟨t • aStack, hfeas, rfl⟩
    have hle := hB hobj
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hTp] at hle
    have hgeB : B + 1 ≤ t * d := by
      have hmul := mul_le_mul_of_nonneg_right htd (le_of_lt hDp_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hDp_pos)] at hmul
    have hsq : t * d ≤ t * (t * d) := by
      have htd_nonneg : 0 ≤ t * d := mul_nonneg (le_trans zero_le_one ht1) (le_of_lt hDp_pos)
      nlinarith
    linarith

end LemmaLimitation

end Papers.arxiv_2109_02954

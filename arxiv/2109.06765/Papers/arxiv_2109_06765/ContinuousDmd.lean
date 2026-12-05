module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2109_06765.DiscreteDmd
public import Papers.arxiv_2109_06765.RungeKuttaConvergence

import Papers.arxiv_2109_06765.BlockTriangularSystem

/-!
# Continuous-Time DMD Identification, Error Analysis, and One-Stage Generator Recovery

Formalization of Section 3.3 (Corollary 3.9 ``, full-rank exponential
recovery, Theorem 3.10 ``, controllability transfer,
Lemma 3.11 `` `\eqref{eq:reverseRKs1}`, and Table 1
``) of Jan Heiland and Benjamin Unger, *Identification of
linear time-invariant systems with Dynamic Mode Decomposition* (`arXiv:2109.06765`,
`HeiU21-ArXiv.tex`).

## Main declarations

- **Exact continuous-time sampling and Corollary 3.9**:
  `Papers.arxiv_2109_06765.isUnit_exp`,
  `Papers.arxiv_2109_06765.isDiscreteTrajectory_linearFlow`,
  `Papers.arxiv_2109_06765.range_snapshotMatrixX_linearFlow_eq_span`,
  `Papers.arxiv_2109_06765.dmdMatrix_linearFlow_eq_exp_of_rank_eq`,
  `Papers.arxiv_2109_06765.exactDMD_flow_iff_of_pos`,
  `Papers.arxiv_2109_06765.exactDMD_flow_iff_forall`,
  `Papers.arxiv_2109_06765.cor39_zero_step_counterexample`.
- **Runge–Kutta DMD error bounds (Theorem 3.10)**:
  `Papers.arxiv_2109_06765.dmdMatrix_pow_eq_rkStepMatrix_pow`,
  `Papers.arxiv_2109_06765.dmd_rk_approximation_error_uniform`,
  `Papers.arxiv_2109_06765.dmd_rk_approximation_error`.
- **Controllability transfer and 1-stage generator recovery (Lemma 3.11 & Table 1)**:
  `Papers.arxiv_2109_06765.controllable_of_rk_controllable`,
  `Papers.arxiv_2109_06765.exact_rk_dmd_recovery`,
  `Papers.arxiv_2109_06765.exact_rk_dmd_forwardEuler`,
  `Papers.arxiv_2109_06765.exact_rk_dmd_backwardEuler`,
  `Papers.arxiv_2109_06765.exact_rk_dmd_implicitMidpoint`,
  `Papers.arxiv_2109_06765.exact_rk_dmd_implicitMidpoint_witness_fin_two`.

## Source correspondence

- `HeiU21-ArXiv.tex`, Section 3.3 (`lines 635–738`):
  - Corollary 3.9 (``, lines 640–652): `isDiscreteTrajectory_linearFlow`,
    `range_snapshotMatrixX_linearFlow_eq_span`, `exactDMD_flow_iff_of_pos`,
    `exactDMD_flow_iff_forall`, `cor39_zero_step_counterexample`.
  - Line 654 (matrix-exponential recovery when `rank X = n`):
    `dmdMatrix_linearFlow_eq_exp_of_rank_eq`.
  - Theorem 3.10 (``, lines 663–694):
    `dmdMatrix_pow_eq_rkStepMatrix_pow`, `dmd_rk_approximation_error_uniform`,
    `dmd_rk_approximation_error`.
  - Line 696 (controllability transfer): `controllable_of_rk_controllable`.
  - Lemma 3.11 (``, `\eqref{eq:reverseRKs1}`, lines 710–720):
    `exact_rk_dmd_recovery`.
  - Table 1 (``, lines 724–735):
    `exact_rk_dmd_forwardEuler`, `exact_rk_dmd_backwardEuler`, `exact_rk_dmd_implicitMidpoint`,
    `exact_rk_dmd_implicitMidpoint_witness_fin_two`.

## Formalization Notes

- On `HeiU21-ArXiv.tex`, line 642, Corollary 3.9 indexes the snapshot sequence from `i = 1` to `m`
  instead of `i = 0` to `m` and omits the quantifier on `i`; at `i = 0` both sides equal `y₀` for
  every `y₀` (`cor39_zero_step_counterexample`), while equivalence holds for every `i > 0`
  (`exactDMD_flow_iff_of_pos`) and universally over `i : ℕ` (`exactDMD_flow_iff_forall`).
- On `HeiU21-ArXiv.tex`, line 733, Table 1 prints `1 / (2h)` instead of `2 / h` for the implicit
  midpoint rule; `exact_rk_dmd_implicitMidpoint` proves the corrected factor `2 / h` and is
  witnessed jointly on a 2D harmonic oscillator in `exact_rk_dmd_implicitMidpoint_witness_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

/-! ### 1. Continuous-Time Exact Sampling and Error Analysis -/

section ContinuousAndError

/-- The matrix exponential `NormedSpace.exp M` is invertible with inverse `NormedSpace.exp (-M)`. -/
theorem isUnit_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (NormedSpace.exp M) := by
  have hcomm : Commute M (-M) := (Commute.refl M).neg_right
  have hR : NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
    rw [← Matrix.exp_add_of_commute M (-M) hcomm, add_neg_cancel, NormedSpace.exp_zero]
  have hL : NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
    rw [← Matrix.exp_add_of_commute (-M) M hcomm.symm, neg_add_cancel, NormedSpace.exp_zero]
  exact ⟨⟨NormedSpace.exp M, NormedSpace.exp (-M), hR, hL⟩, rfl⟩

/-- Exact uniform sampling `i ↦ linearFlow F (i * h) x₀` forms a discrete trajectory of
`NormedSpace.exp (h • F)`. -/
theorem isDiscreteTrajectory_linearFlow {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : Fin n → ℝ) :
    IsDiscreteTrajectory (NormedSpace.exp (h • F))
      (fun i : Fin (m + 1) ↦ linearFlow F ((i : ℕ) * h) x₀) := by
  rw [isDiscreteTrajectory_iff]
  intro i
  simp only [Fin.val_succ, Fin.val_castSucc, linearFlow_nat_mul, pow_succ', Matrix.mulVec_mulVec]

/-- Under `n ≤ m`, the column space of `snapshotMatrixX` for exact flow snapshots equals the span
of all `m + 1` snapshots. -/
theorem range_snapshotMatrixX_linearFlow_eq_span {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (x₀ : Fin n → ℝ) (hm : n ≤ m) :
    let x : Fin (m + 1) → Fin n → ℝ := fun i ↦ linearFlow F ((i : ℕ) * h) x₀
    LinearMap.range (snapshotMatrixX x).mulVecLin = Submodule.span ℝ (Set.range x) :=
  range_snapshotMatrixX_eq_span_of_le (isDiscreteTrajectory_linearFlow F h x₀) hm

/-- When the exact flow snapshot matrix `snapshotMatrixX x` has full row rank `n`, DMD recovers the
exact flow transition matrix `NormedSpace.exp (h • F)`. -/
theorem dmdMatrix_linearFlow_eq_exp_of_rank_eq {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (x₀ : Fin n → ℝ)
    (hrank :
      (snapshotMatrixX (fun i : Fin (m + 1) ↦ linearFlow F ((i : ℕ) * h) x₀)).rank = n) :
    dmdMatrix (fun i : Fin (m + 1) ↦ linearFlow F ((i : ℕ) * h) x₀) =
      NormedSpace.exp (h • F) :=
  dmdMatrix_eq_of_rank_eq (isDiscreteTrajectory_linearFlow F h x₀) hrank

/-- Exact-sampling DMD characterization for every positive step `i > 0`: under `n ≤ m`,
`linearFlow F (i * h) y₀ = dmdMatrix x ^ i *ᵥ y₀` if and only if
`y₀ ∈ Submodule.span ℝ (Set.range x)`. -/
theorem exactDMD_flow_iff_of_pos {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : Fin n → ℝ) (hm : n ≤ m) {i : ℕ} (hi : 0 < i) (y₀ : Fin n → ℝ) :
    let x : Fin (m + 1) → Fin n → ℝ := fun j ↦ linearFlow F ((j : ℕ) * h) x₀
    linearFlow F ((i : ℕ) * h) y₀ = dmdMatrix x ^ i *ᵥ y₀ ↔
      y₀ ∈ Submodule.span ℝ (Set.range x) := by
  intro x
  let A : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (h • F)
  have hx : IsDiscreteTrajectory A x := isDiscreteTrajectory_linearFlow F h x₀
  have hrange : LinearMap.range (snapshotMatrixX x).mulVecLin = Submodule.span ℝ (Set.range x) :=
    range_snapshotMatrixX_linearFlow_eq_span F h x₀ hm
  have hspan_eq :
      Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) =
        Submodule.span ℝ (Set.range x) := by
    rw [← range_snapshotMatrixX_eq_span, hrange]
  have hinvA : ∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin,
      A *ᵥ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin :=
    range_snapshotMatrixX_invariant_of_span_eq hx hspan_eq
  obtain ⟨D, hsvd⟩ := exists_isTrimmedSVD (snapshotMatrixX x)
  have hinvU : ∀ v ∈ LinearMap.range D.U.mulVecLin,
      dmdMatrix x *ᵥ v ∈ LinearMap.range D.U.mulVecLin :=
    (dmd_invariant_iff_matrix_invariant hx hsvd).mpr fun v hv ↦
      hsvd.range_mulVecLin_eq ▸ hinvA v (hsvd.range_mulVecLin_eq.symm ▸ hv)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨hsplit, hxU_mem, hxPerp_orth⟩ := orthogonal_decomp_of_isTrimmedSVD hsvd y₀
  set xU : Fin n → ℝ := (D.U * D.Uᵀ) *ᵥ y₀
  set xPerp : Fin n → ℝ := y₀ - xU
  have hdmd_xU : dmdMatrix x ^ (k + 1) *ᵥ xU = A ^ (k + 1) *ᵥ xU := by
    have h0 := exactDMD_of_mem_range hx hsvd hinvU (k + 1) xU hxU_mem
    rw [Matrix.sub_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hdmd_xPerp : dmdMatrix x ^ (k + 1) *ᵥ xPerp = 0 :=
    dmdMatrix_pow_succ_mulVec_eq_zero_of_orthogonal x
      (fun u hu ↦ hxPerp_orth u (hsvd.range_mulVecLin_eq ▸ hu)) k
  have hdmd_eq : dmdMatrix x ^ (k + 1) *ᵥ y₀ = A ^ (k + 1) *ᵥ xU := by
    conv_lhs => rw [hsplit]
    rw [Matrix.mulVec_add, hdmd_xU, hdmd_xPerp, add_zero]
  rw [linearFlow_nat_mul, hdmd_eq, ← hrange, hsvd.range_mulVecLin_eq]
  constructor
  · intro heq
    have hpow_unit : IsUnit (A ^ (k + 1)) := (isUnit_exp (h • F)).pow (k + 1)
    have hdet : IsUnit (A ^ (k + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp hpow_unit
    have hmul := congrArg ((A ^ (k + 1))⁻¹ *ᵥ ·) heq
    change (A ^ (k + 1))⁻¹ *ᵥ (A ^ (k + 1) *ᵥ y₀) =
      (A ^ (k + 1))⁻¹ *ᵥ (A ^ (k + 1) *ᵥ xU) at hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul
    exact hmul ▸ hxU_mem
  · intro hy₀
    have h0 := exactDMD_of_mem_range hx hsvd hinvU (k + 1) y₀ hy₀
    rw [Matrix.sub_mulVec, sub_eq_zero] at h0
    calc NormedSpace.exp (h • F) ^ k.succ *ᵥ y₀ = dmdMatrix x ^ (k + 1) *ᵥ y₀ := h0
      _ = A ^ (k + 1) *ᵥ xU := hdmd_eq

/-- Exact-sampling DMD characterization across all steps `i : ℕ`: under `n ≤ m`,
`(∀ i : ℕ, linearFlow F (i * h) y₀ = dmdMatrix x ^ i *ᵥ y₀)` if and only if
`y₀ ∈ Submodule.span ℝ (Set.range x)`. -/
theorem exactDMD_flow_iff_forall {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x₀ : Fin n → ℝ) (hm : n ≤ m) (y₀ : Fin n → ℝ) :
    let x : Fin (m + 1) → Fin n → ℝ := fun j ↦ linearFlow F ((j : ℕ) * h) x₀
    (∀ i : ℕ, linearFlow F ((i : ℕ) * h) y₀ = dmdMatrix x ^ i *ᵥ y₀) ↔
      y₀ ∈ Submodule.span ℝ (Set.range x) := by
  intro x
  refine ⟨fun hall ↦ ?_, fun hy₀ i ↦ ?_⟩
  · exact (exactDMD_flow_iff_of_pos F h x₀ hm zero_lt_one y₀).mp (hall 1)
  · cases i with
    | zero => simp [Matrix.one_mulVec]
    | succ k => exact (exactDMD_flow_iff_of_pos F h x₀ hm (Nat.succ_pos k) y₀).mpr hy₀

/-- Zero-step (`i = 0`) counterexample for Corollary 3.9: on `n = 2`, `m = 2`, `F = 0`, `h = 1`,
`x₀ = ![1, 0]`, `y₀ = ![0, 1]`, we have `0 < h` and `n ≤ m`,
`linearFlow F (0 * h) y₀ = dmdMatrix x ^ 0 *ᵥ y₀` holds trivially, while
`y₀ ∉ Submodule.span ℝ (Set.range x)` and `linearFlow F (1 * h) y₀ ≠ dmdMatrix x ^ 1 *ᵥ y₀`. -/
theorem cor39_zero_step_counterexample :
    let F : Matrix (Fin 2) (Fin 2) ℝ := 0
    let h : ℝ := 1
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let y₀ : Fin 2 → ℝ := ![0, 1]
    let x : Fin 3 → Fin 2 → ℝ := fun j ↦ linearFlow F ((j : ℕ) * h) x₀
    0 < h ∧ (2 : ℕ) ≤ 2 ∧
      linearFlow F ((0 : ℕ) * h) y₀ = dmdMatrix x ^ 0 *ᵥ y₀ ∧
      y₀ ∉ Submodule.span ℝ (Set.range x) ∧
      linearFlow F ((1 : ℕ) * h) y₀ ≠ dmdMatrix x ^ 1 *ᵥ y₀ := by
  intro F h x₀ y₀ x
  have hx_const : ∀ j : Fin 3, x j = x₀ := fun j ↦ by
    simp [x, F, linearFlow_def, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hspan_coord : ∀ v ∈ Submodule.span ℝ (Set.range x), v 1 = 0 := by
    intro v hv
    refine Submodule.span_induction
      (fun u hu ↦ by rcases hu with ⟨j, rfl⟩; simp [hx_const j, x₀])
      rfl (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hv
  have hy₀_notin : y₀ ∉ Submodule.span ℝ (Set.range x) := fun hy ↦ by
    have h1 := hspan_coord y₀ hy
    simp [y₀] at h1
  have horth : ∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin, dotProduct v y₀ = 0 := by
    intro v hv
    rw [range_snapshotMatrixX_eq_span] at hv
    have hv_mem : v ∈ Submodule.span ℝ (Set.range x) :=
      Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩) hv
    have hv1 := hspan_coord v hv_mem
    simp [dotProduct, Fin.sum_univ_two, y₀, hv1]
  have hdmd_zero : dmdMatrix x ^ 1 *ᵥ y₀ = 0 := by
    rw [pow_one]
    exact dmdMatrix_mulVec_eq_zero_of_orthogonal x horth
  have hne1 : linearFlow F ((1 : ℕ) * h) y₀ ≠ dmdMatrix x ^ 1 *ᵥ y₀ := by
    intro heq
    rw [hdmd_zero] at heq
    have h1 := congrFun heq 1
    simp [F, linearFlow_def, smul_zero, NormedSpace.exp_zero, Matrix.one_mulVec, y₀] at h1
  exact ⟨zero_lt_one, le_rfl, by simp [Matrix.one_mulVec], hy₀_notin, hne1⟩

/-- Algebraic identification for Runge–Kutta DMD: if `x` is a discrete trajectory of
`rkStepMatrix T F h` whose first `m` snapshots span all `m + 1` snapshots, then
`dmdMatrix x ^ i *ᵥ y₀ = rkStepMatrix T F h ^ i *ᵥ y₀` for every `i : ℕ` and every
`y₀` in the span of the first `m` snapshots. -/
theorem dmdMatrix_pow_eq_rkStepMatrix_pow {s n m : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (x : Fin (m + 1) → Fin n → ℝ)
    (hx : IsDiscreteTrajectory (rkStepMatrix T F h) x)
    (hspan :
      Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) = Submodule.span ℝ (Set.range x))
    (i : ℕ) {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc)) :
    dmdMatrix x ^ i *ᵥ y₀ = rkStepMatrix T F h ^ i *ᵥ y₀ := by
  obtain ⟨D, hsvd⟩ := exists_isTrimmedSVD (snapshotMatrixX x)
  have hinv_range := range_snapshotMatrixX_invariant_of_span_eq hx hspan
  have hinvU : ∀ w ∈ LinearMap.range D.U.mulVecLin,
      dmdMatrix x *ᵥ w ∈ LinearMap.range D.U.mulVecLin :=
    (dmd_invariant_iff_matrix_invariant hx hsvd).mpr fun w hw ↦
      hsvd.range_mulVecLin_eq ▸ hinv_range w (hsvd.range_mulVecLin_eq.symm ▸ hw)
  have hy₀_U : y₀ ∈ LinearMap.range D.U.mulVecLin := by
    rw [← hsvd.range_mulVecLin_eq, range_snapshotMatrixX_eq_span]
    exact hy₀
  have hdiff := exactDMD_of_mem_range hx hsvd hinvU i y₀ hy₀_U
  rw [Matrix.sub_mulVec, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- Uniform `O(h ^ p)` DMD approximation error for a Runge–Kutta method of order `p` on `[0, T]`.
-/
theorem dmd_rk_approximation_error_uniform {s n p : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} (hord : HasRKOrder T F p) {T_end : ℝ} (hT : 0 ≤ T_end) :
    ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
      ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ {m : ℕ} (x : Fin (m + 1) → Fin n → ℝ),
        IsDiscreteTrajectory (rkStepMatrix T F h) x →
        Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) =
          Submodule.span ℝ (Set.range x) →
        ∀ i : ℕ, (i : ℝ) * h ≤ T_end →
        ∀ y₀ ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc),
          ‖WithLp.toLp 2 (linearFlow F ((i : ℕ) * h) y₀) -
              WithLp.toLp 2 (dmdMatrix x ^ i *ᵥ y₀)‖ ≤
            C * ‖WithLp.toLp 2 y₀‖ * h ^ p := by
  obtain ⟨h₀, hh₀, hs, C, hC, hbound⟩ := rk_global_error_bound_uniform hord hT
  refine ⟨h₀, hh₀, hs, C, hC, fun h hh m x hx hspan i hiT y₀ hy₀ ↦ ?_⟩
  rw [dmdMatrix_pow_eq_rkStepMatrix_pow T F h x hx hspan i hy₀]
  exact hbound h hh i hiT y₀

/-- Pointwise `O(h ^ p)` DMD approximation error for a Runge–Kutta method of order `p` at a fixed
initial state `y₀` on `[0, T]`. -/
theorem dmd_rk_approximation_error {s n p : ℕ} {T : ButcherTableau s} {F : Matrix (Fin n) (Fin n) ℝ}
    (hord : HasRKOrder T F p) (y₀ : Fin n → ℝ) {T_end : ℝ} (hT : 0 ≤ T_end) :
    ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
      ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ {m : ℕ} (x : Fin (m + 1) → Fin n → ℝ),
        IsDiscreteTrajectory (rkStepMatrix T F h) x →
        Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) =
          Submodule.span ℝ (Set.range x) →
        ∀ i : ℕ, (i : ℝ) * h ≤ T_end →
        y₀ ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) →
          ‖WithLp.toLp 2 (linearFlow F ((i : ℕ) * h) y₀) -
              WithLp.toLp 2 (dmdMatrix x ^ i *ᵥ y₀)‖ ≤
            C * h ^ p := by
  obtain ⟨h₀, hh₀, hs, C, hC, hbound⟩ := dmd_rk_approximation_error_uniform hord hT
  refine ⟨h₀, hh₀, hs, C * ‖WithLp.toLp 2 y₀‖, mul_nonneg hC (norm_nonneg _),
    fun h hh m x hx hspan i hiT hy₀ ↦ ?_⟩
  exact hbound h hh x hx hspan i hiT y₀ hy₀

end ContinuousAndError

/-! ### 2. Controllability Transfer and One-Stage Generator Recovery -/

section ControllabilityAndRecovery

/-- Controllability of `(rkStepMatrix T F h, x₀)` at a suitable step size implies
controllability of `(F, x₀)`. -/
theorem controllable_of_rk_controllable {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} (hs : IsSuitableStepsize T F h)
    {x₀ : Fin n → ℝ}
    (hctrl :
      Module.finrank ℝ (LinearMap.range
        (Matrix.controllabilityVectorMatrix (rkStepMatrix T F h) x₀).mulVecLin) = n) :
    Module.finrank ℝ (LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin) = n := by
  obtain ⟨q, _, hq⟩ := exists_poly_rkStepMatrix_eq T F h hs
  have hle :
      LinearMap.range (Matrix.controllabilityVectorMatrix (rkStepMatrix T F h) x₀).mulVecLin ≤
        LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin := by
    rw [hq]
    exact controllabilitySubspace_aeval_le F q x₀
  have hfin_ge : n ≤
      Module.finrank ℝ (LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin) := by
    calc n = Module.finrank ℝ (LinearMap.range
          (Matrix.controllabilityVectorMatrix (rkStepMatrix T F h) x₀).mulVecLin) := hctrl.symm
      _ ≤ Module.finrank ℝ (LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin) :=
        Submodule.finrank_mono hle
  have hfin_le :
      Module.finrank ℝ
          (LinearMap.range (Matrix.controllabilityVectorMatrix F x₀).mulVecLin) ≤ n := by
    simpa only [Matrix.rank, Fintype.card_fin] using
      (Matrix.controllabilityVectorMatrix F x₀).rank_le_height
  omega

/-- Exact generator recovery from full-rank DMD snapshots of a 1-stage Runge–Kutta method. -/
theorem exact_rk_dmd_recovery {n m : ℕ} (T : ButcherTableau 1) (F : Matrix (Fin n) (Fin n) ℝ)
    {h : ℝ} (hh : 0 < h) (hsuit : IsSuitableStepsize T F h) (x : Fin (m + 1) → Fin n → ℝ)
    (hx : IsDiscreteTrajectory (rkStepMatrix T F h) x)
    (hrank : (snapshotMatrixX x).rank = n)
    (hinv : IsUnit (T.matrix 0 0 • dmdMatrix x + (T.weights 0 - T.matrix 0 0) • 1)) :
    F = (-h⁻¹) • ((1 - dmdMatrix x) *
      (T.matrix 0 0 • dmdMatrix x + (T.weights 0 - T.matrix 0 0) • 1)⁻¹) := by
  rw [dmdMatrix_eq_of_rank_eq hx hrank] at hinv ⊢
  exact recover_generator_of_oneStage T F hh.ne' hsuit hinv

/-- Explicit Euler generator recovery `F = (-h⁻¹) • (1 - dmdMatrix x)` from full-rank DMD
snapshots. -/
theorem exact_rk_dmd_forwardEuler {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    {h : ℝ} (hh : 0 < h) (x : Fin (m + 1) → Fin n → ℝ)
    (hx : IsDiscreteTrajectory (rkStepMatrix forwardEulerTableau F h) x)
    (hrank : (snapshotMatrixX x).rank = n) : F = (-h⁻¹) • (1 - dmdMatrix x) := by
  rw [dmdMatrix_eq_of_rank_eq hx hrank]
  exact recover_generator_forwardEuler F hh.ne'

/-- Implicit Euler generator recovery `F = h⁻¹ • (1 - (dmdMatrix x)⁻¹)` from full-rank DMD
snapshots under `IsSuitableStepsize`. -/
theorem exact_rk_dmd_backwardEuler {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    {h : ℝ} (hh : 0 < h) (hs : IsSuitableStepsize backwardEulerTableau F h)
    (x : Fin (m + 1) → Fin n → ℝ)
    (hx : IsDiscreteTrajectory (rkStepMatrix backwardEulerTableau F h) x)
    (hrank : (snapshotMatrixX x).rank = n) : F = h⁻¹ • (1 - (dmdMatrix x)⁻¹) := by
  rw [dmdMatrix_eq_of_rank_eq hx hrank]
  exact recover_generator_backwardEuler F hh.ne'
    ((isSuitableStepsize_backwardEuler_iff F h).mp hs)

/-- Implicit midpoint generator recovery `F = (2 / h) • ((dmdMatrix x - 1) * (dmdMatrix x + 1)⁻¹)`
from full-rank DMD snapshots under `IsSuitableStepsize` and `IsUnit (dmdMatrix x + 1)`. -/
theorem exact_rk_dmd_implicitMidpoint {n m : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    {h : ℝ} (hh : 0 < h) (hs : IsSuitableStepsize implicitMidpointTableau F h)
    (x : Fin (m + 1) → Fin n → ℝ)
    (hx : IsDiscreteTrajectory (rkStepMatrix implicitMidpointTableau F h) x)
    (hrank : (snapshotMatrixX x).rank = n) (hu₂ : IsUnit (dmdMatrix x + 1)) :
    F = (2 / h) • ((dmdMatrix x - 1) * (dmdMatrix x + 1)⁻¹) := by
  rw [dmdMatrix_eq_of_rank_eq hx hrank] at hu₂ ⊢
  exact recover_generator_implicitMidpoint F hh.ne'
    ((isSuitableStepsize_implicitMidpoint_iff F h).mp hs) hu₂

/-- Non-degenerate 2D joint-satisfiability witness for `exact_rk_dmd_implicitMidpoint`: on the
harmonic oscillator `F = ![![0, 1], ![-1, 0]]`, `x₀ = ![1, 0]`, `h = 1`, `m = 2`, all hypotheses of
implicit-midpoint DMD recovery hold simultaneously and `F` is recovered exactly. -/
theorem exact_rk_dmd_implicitMidpoint_witness_fin_two :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let h : ℝ := 1
    let x : Fin 3 → Fin 2 → ℝ :=
      discreteTrajectory (rkStepMatrix implicitMidpointTableau F h) x₀
    0 < h ∧ IsSuitableStepsize implicitMidpointTableau F h ∧
      IsDiscreteTrajectory (rkStepMatrix implicitMidpointTableau F h) x ∧
      (snapshotMatrixX x).rank = 2 ∧ IsUnit (dmdMatrix x + 1) ∧
      F = (2 / h) • ((dmdMatrix x - 1) * (dmdMatrix x + 1)⁻¹) := by
  intro F x₀ h x
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - (h / 2) • F
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M, F, h]
    norm_num
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hM_det)
  have hs : IsSuitableStepsize implicitMidpointTableau F h :=
    (isSuitableStepsize_implicitMidpoint_iff F h).mpr hM_unit
  have hMinv : M⁻¹ = Matrix.of ![![(4 / 5 : ℝ), 2 / 5], ![-2 / 5, 4 / 5]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, F, h, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAh :
      rkStepMatrix implicitMidpointTableau F h =
        Matrix.of ![![(3 / 5 : ℝ), 4 / 5], ![-4 / 5, 3 / 5]] := by
    rw [rkStepMatrix_implicitMidpoint F h hM_unit, hMinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, h] <;> norm_num
  have hx_traj : IsDiscreteTrajectory (rkStepMatrix implicitMidpointTableau F h) x :=
    isDiscreteTrajectory_discreteTrajectory _ _
  have hX : snapshotMatrixX x = Matrix.of ![![(1 : ℝ), 3 / 5], ![0, -4 / 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, x₀, hAh, snapshotMatrixX_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hX_det : (snapshotMatrixX x).det ≠ 0 := by rw [hX, Matrix.det_fin_two]; norm_num
  have hX_rank : (snapshotMatrixX x).rank = 2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hX_det
  have hdmd : dmdMatrix x = rkStepMatrix implicitMidpointTableau F h :=
    dmdMatrix_eq_of_rank_eq hx_traj hX_rank
  have hA1_det : (dmdMatrix x + 1).det ≠ 0 := by
    rw [hdmd, hAh, Matrix.det_fin_two]
    simp
    norm_num
  have hu₂ : IsUnit (dmdMatrix x + 1) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hA1_det)
  exact ⟨zero_lt_one, hs, hx_traj, hX_rank, hu₂,
    exact_rk_dmd_implicitMidpoint F zero_lt_one hs x hx_traj hX_rank hu₂⟩

end ControllabilityAndRecovery

end Papers.arxiv_2109_06765

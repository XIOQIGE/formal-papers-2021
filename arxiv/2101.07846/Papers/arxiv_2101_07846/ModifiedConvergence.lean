module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.HighOrder
public import Papers.arxiv_2101_07846.ModifiedAlg

/-!
# Third-Order Predictor and Sweep-Wise High-Order Convergence of Algorithm 2

Analytical convergence proofs for Algorithm 2 (``, Section 6,
`sec_results_modifications.tex:8, 33, 237, 244`) of Schütz–Seal–Zeifang (*Parallel-in-time
high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`): global $O(\Delta t^3)$ accuracy of
all sweeps (including the modified predictor `k = 0` seeded from `w^{n-1, [1], s}`), blockwise
Gauss–Seidel error recurrence with base order `p₀ = 3`, sweep-wise convergence
$O(\Delta t^{\min(3 + k, 2(M + 1))})$ for `k < k_max` and $O(\Delta t^{\min(2 + k_max, 2(M + 1))})$
at `k = k_max`, concrete 4th-, 6th-, and 8th-order specializations (`hbTableau4`, `hbTableau6`,
`hbTableau8`), and a closed nonlinear witness achieving 6th-order accuracy on `sinCosSplitODE` at
`kmax = 4` (one fewer sweep than Algorithm 1).

## Main declarations

- `exists_modHBPC_third_order`: global $O(\Delta t^3)$ convergence of all sweeps of Algorithm 2
  (including predictor `k = 0`) under `IsSmoothLipschitz` (`1 ≤ M`, `1 ≤ kmax`).
- `exists_modHBPC_blockError_recurrence`: blockwise error recurrence for Algorithm 2 with base
  order `p₀ = 3` and stage collocation order `q = 2 * (M + 1)`.
- `exists_modHBPC_highOrder_convergence`, `mod_last_sweep_order_eq_prev`,
  `abs_modApprox_sub_le_blockError`, `modApprox_highOrder_error`: sweep-wise
  $O(\Delta t^{\min(3 + k, 2(M + 1))})$ (`k < kmax`) and endpoint
  $O(\Delta t^{\min(2 + kmax, 2(M + 1))})$ convergence of Algorithm 2.
- `modApprox_hbTableau4_error`, `modApprox_hbTableau6_error`, `modApprox_hbTableau8_error`,
  `sinCosSplitODE_modApprox_hbTableau6_sixth_order`: specializations to `hbTableau4`/`hbTableau6`/
  `hbTableau8` and 6th-order nonlinear IMEX witness at `kmax = 4`.

## Source correspondence

- `sec_results_modifications.tex`:
  - `L8, L33, L244` (`exists_modHBPC_third_order`: global 3rd-order accuracy of modified predictor)
  - `L237, L244, L250` (`exists_modHBPC_highOrder_convergence`, `mod_last_sweep_order_eq_prev`,
    `modApprox_highOrder_error`, `modApprox_hbTableau{4,6,8}_error`).

## Formalization Notes

None.
-/

public section

open scoped NNReal ContDiff Matrix

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Global $O(\Delta t^3)$ Predictor Accuracy and High-Order Convergence of Algorithm 2 -/

section ModConvergence

private lemma abs_add_three (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma iterSrcIdx_succ_inner (kmax j : ℕ) (k : Fin (kmax + 1)) :
    iterSrcIdx kmax (j + 1) k = iterSrcIdx kmax j (matASrcIdx kmax k) := by
  simp only [iterSrcIdx_def, Function.iterate_succ_apply]

private lemma telescope_along_matASrcIdx {kmax M : ℕ}
    (Z : ℕ → Fin (kmax + 1) × Fin (M + 1) → ℝ) (hZ0 : Z 0 = 0) :
    ∀ (n : ℕ) (k : Fin (kmax + 1)) (l : Fin (M + 1)),
      Z n (k, l) = ∑ j ∈ Finset.range n,
        (Z (n - j) (iterSrcIdx kmax j k, if j = 0 then l else Fin.last M) -
          Z (n - 1 - j) (matASrcIdx kmax (iterSrcIdx kmax j k), Fin.last M)) := by
  intro n
  induction n with
  | zero => intro k l; simp [hZ0]
  | succ n ih =>
    intro k l
    rw [Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range n,
        (Z (n + 1 - (j + 1)) (iterSrcIdx kmax (j + 1) k,
            if j + 1 = 0 then l else Fin.last M) -
          Z (n + 1 - 1 - (j + 1)) (matASrcIdx kmax (iterSrcIdx kmax (j + 1) k), Fin.last M)) =
        Z n (matASrcIdx kmax k, Fin.last M) := by
      rw [ih (matASrcIdx kmax k) (Fin.last M)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
      have h2 : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      have h3 : (if j + 1 = 0 then l else Fin.last M) =
          (if j = 0 then Fin.last M else Fin.last M) := by simp
      rw [h1, h2, h3, iterSrcIdx_succ_inner]
    rw [htail]
    simp only [Nat.sub_zero, iterSrcIdx_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma mod_step_bounds (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M kmax : ℕ} (hM : 1 ≤ M) (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ K₀ D₀ Kflux CQ dt₀ : ℝ, 0 < K₀ ∧ 0 < D₀ ∧ 0 < Kflux ∧ 0 < CQ ∧ 0 < dt₀ ∧ dt₀ ≤ 1 ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsModHBPCTrajectory ode T kmax hkmax (stepSize ode.tend N) sol →
        let dt := stepSize ode.tend N
        let Y := solVec sol
        let W := exactVec T kmax dt ode.w0 w
        let Z := fun n ↦ Y n - W n
        let eps := trajBlockError T kmax dt ode.w0 w sol
        Z 0 = 0 ∧
          (∀ m : ℕ, m + 1 ≤ N →
            eps (m + 1) 0 ≤ (1 + K₀ * dt) * eps m (modPredIdx kmax hkmax) + D₀ * dt ^ 3) ∧
          (∀ m : ℕ, m + 1 ≤ N → ∀ (r : Fin (kmax + 1)), 1 ≤ r.1 → ∀ s : Fin (M + 1),
            |Z (m + 1) (r, s) - Z m (matASrcIdx kmax r, Fin.last M)| ≤
              Kflux * dt * (eps (m + 1) r + eps (m + 1) ⟨r.1 - 1, by omega⟩) +
                CQ * dt ^ (2 * (M + 1) + 1)) := by
  intro T
  rcases isSmoothLipschitz_iff.mp hreg with ⟨hI_cd, hE_cd, hI_lip, hE_lip, hdI_lip, hdE_lip⟩
  let hΦ := lipschitzWith_phi hI_lip hE_lip
  have hdΦ := lipschitzWith_dotPhi hdI_lip hdE_lip
  let wStar := ode.exactSol hΦ
  have hwStar_cd : ContDiff ℝ ∞ wStar := contDiff_exactSol ode hΦ hI_cd hE_cd
  have hw_eq : ∀ t ∈ Set.Icc 0 ode.tend, w t = wStar t := eq_exactSol_on_Icc ode hΦ hw htend.le
  have hprops := equidistant_hermiteBirkhoff_properties hM
  have hc0 : T.nodes 0 = 0 := hprops.2.2.2.1.1
  have hunit : T.IsInUnitInterval := hprops.2.2.2.2
  have hlast : T.nodes (Fin.last M) = 1 :=
    (TwoDerivativeButcherTableau.hermiteBirkhoff_nodes_apply _ _).trans
      (Quadrature.equidistantUnitNodes_last (by omega))
  obtain ⟨CE, hCE_pos, hCE⟩ := exists_localError_block_bound ode htend hreg hM kmax hw
  let fStar : ℝ → ℝ := fun τ ↦ ode.phi (wStar τ)
  have hfStar_cd : ContDiff ℝ ∞ fStar := (contDiff_phi hI_cd hE_cd).comp hwStar_cd
  let q := 2 * (M + 1)
  obtain ⟨Bq', hBq'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 ode.tend) (hfStar_cd.continuous_iteratedDeriv q (by simp)).continuousOn
  let Bq : ℝ := max Bq' 0
  have hBq : ∀ t ∈ Set.Icc 0 ode.tend, ‖iteratedDeriv q fStar t‖ ≤ Bq := fun t ht ↦
    (hBq' t ht).trans (le_max_left _ _)
  have hr1 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix1_le_rowSumNorm1 0)
  have hr2 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (T.sum_abs_matrix2_le_rowSumNorm2 0)
  let K₀ : ℝ := 2 * ((L_E : ℝ) + (L_dE : ℝ) + (L_I : ℝ) + (L_dI : ℝ)) + 1
  let D₀ : ℝ := 2 * CE + 1
  let Kflux : ℝ := (L_I : ℝ) + (L_dI : ℝ) + T.rowSumNorm1 * ((L_I : ℝ) + (L_E : ℝ)) +
    T.rowSumNorm2 * ((L_dI : ℝ) + (L_dE : ℝ)) + 1
  let CQ : ℝ := (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
    ((q.factorial : ℕ) : ℝ) * Bq + 1
  let Lsum : ℝ := (L_I : ℝ) + (L_dI : ℝ) + 1
  let dt₀ : ℝ := min 1 (1 / (2 * Lsum))
  have hBq_nn : 0 ≤ Bq := le_max_right _ _
  refine ⟨K₀, D₀, Kflux, CQ, dt₀, by positivity, by positivity, by positivity, by positivity,
    lt_min zero_lt_one (by positivity), min_le_left _ _,
    fun {N sol} hN hdt_le hsol ↦ ?_⟩
  intro dt Y W Z eps
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := hdt_le.trans (min_le_left _ _)
  have hdt_sq : dt ^ 2 ≤ dt := by nlinarith
  have hθ_half : |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI ≤ (1 / 2 : ℝ) := by
    rw [abs_of_pos hdt_pos]
    have hLsum_pos : 0 < Lsum := by positivity
    have hle : dt * Lsum ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (hdt_le.trans (min_le_right _ _)) hLsum_pos.le).trans_eq
        (by have := hLsum_pos.ne'; field_simp)
    dsimp only [Lsum] at hle
    nlinarith [L_I.coe_nonneg, L_dI.coe_nonneg]
  have hW_eq : ∀ n : ℕ, n ≤ N → W n = exactVec T kmax dt ode.w0 wStar n := fun n hn ↦ by
    rcases n with _ | r
    · ext ⟨k', l⟩; simp [W]
    · ext ⟨k', l⟩; simp only [W, exactVec_succ]
      exact hw_eq _ (step_Icc_subset_Icc htend.le hN hn
        ⟨by nlinarith [(hunit l).1], by nlinarith [(hunit l).2]⟩)
  have hZ0 : Z 0 = 0 := by
    ext ⟨k, l⟩; rw [isModHBPCTrajectory_iff] at hsol; simp [Z, Y, W, solVec_apply, hsol.1]
  have hW_prev : ∀ (m : ℕ), m ≤ N → ∀ k' : Fin (kmax + 1),
      W m (k', Fin.last M) = wStar (timeNode dt m) := fun m hm k' ↦ by
    rw [hW_eq m hm]
    rcases m with _ | r
    · simp [wStar, timeNode_apply]
    · simp [exactVec_succ, hlast, timeNode_apply, add_mul]
  refine ⟨hZ0, ?_, ?_⟩
  · intro m hm1
    dsimp only [eps]
    rw [trajBlockError_apply, blockError_apply]
    refine (pi_norm_le_iff_of_nonneg (by
      have := trajBlockError_nonneg T kmax dt ode.w0 w sol m (modPredIdx kmax hkmax)
      positivity)).2 fun l ↦ ?_
    rw [Real.norm_eq_abs]
    let t₀ := timeNode dt m
    let τ := T.nodes l * dt
    have hτ_nn : 0 ≤ τ := mul_nonneg (hunit l).1 hdt_pos.le
    have hτ_le : τ ≤ dt := by nlinarith [(hunit l).2]
    have hτ2_le : τ ^ 2 / 2 ≤ dt := by nlinarith
    let u₁ := sol m (modPredIdx kmax hkmax) (Fin.last M)
    have hu₁_err : |u₁ - wStar t₀| ≤ eps m (modPredIdx kmax hkmax) := by
      have h1 : u₁ - wStar t₀ = Z m (modPredIdx kmax hkmax, Fin.last M) := by
        simp [Z, Y, u₁, t₀, hW_prev m (Nat.le_of_succ_le hm1)]
      dsimp only [eps, Z, Y, W] at h1 ⊢
      rw [h1, trajBlockError_apply]
      exact abs_le_blockError _ (modPredIdx kmax hkmax) (Fin.last M)
    have hz_fp : hbpcPredictMap ode T dt u₁ l (sol (m + 1) 0 l) = sol (m + 1) 0 l :=
      isHBPCPredict_iff.mp (isModHBPCStep_iff.mp ((isModHBPCTrajectory_iff.mp hsol).2 m)).1 l
    have hW_ml : W (m + 1) (0, l) = wStar (t₀ + τ) := by
      rw [hW_eq (m + 1) hm1]; simp [exactVec_succ, t₀, τ]
    rw [Pi.sub_apply, solVec_apply]
    change |sol (m + 1) 0 l - W (m + 1) (0, l)| ≤ _
    rw [hW_ml]
    have hloc_eq : hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ)) - wStar (t₀ + τ) =
        localError ode T kmax dt W (m + 1) (0, l) := by
      rw [localError_succ, hW_eq m (Nat.le_of_succ_le hm1), hW_eq (m + 1) hm1]
      have hAW : (matA kmax M *ᵥ exactVec T kmax dt ode.w0 wStar m) (0, l) = wStar t₀ := by
        rw [matA_mulVec_apply, ← hW_eq m (Nat.le_of_succ_le hm1)]
        exact hW_prev m (Nat.le_of_succ_le hm1) _
      have hW00 : exactVec T kmax dt ode.w0 wStar (m + 1) (0, 0) = wStar t₀ := by
        simp [exactVec_succ, hc0, t₀]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAW,
        matBE_mulVec_zero, matBI_mulVec_zero, matTildeBE_mulVec_zero, matTildeBI_mulVec_zero,
        Function.comp_apply, hW00, exactVec_succ, hbpcPredictMap_apply, t₀, τ]
      ring
    have hloc_bnd : |hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ)) - wStar (t₀ + τ)| ≤
        CE * dt ^ 3 := by
      rw [hloc_eq]
      have hmin : min (2 + (0 : Fin (kmax + 1)).1) (2 * (M + 1)) + 1 = 3 := by
        change min 2 (2 * (M + 1)) + 1 = 3; omega
      have hCE0 := hCE hN hm1 0
      rw [hmin] at hCE0
      exact (abs_le_blockError _ 0 l).trans hCE0
    have hshift : |hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ)) -
        hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ))| ≤
        (1 + ((L_E : ℝ) + (L_dE : ℝ)) * dt) * eps m (modPredIdx kmax hkmax) := by
      have hid : hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ)) -
          hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ)) =
          (u₁ - wStar t₀) + τ * (ode.phiE u₁ - ode.phiE (wStar t₀)) +
            (τ ^ 2 / 2) * (ode.dPhie u₁ - ode.dPhie (wStar t₀)) := by
        simp only [hbpcPredictMap_apply, smul_eq_mul, τ]; ring
      rw [hid]
      refine (abs_add_three _ _ _).trans ?_
      have h1 : |ode.phiE u₁ - ode.phiE (wStar t₀)| ≤ (L_E : ℝ) * eps m (modPredIdx kmax hkmax) :=
        ((by simpa [Real.dist_eq] using hE_lip.dist_le_mul u₁ (wStar t₀) :
          |ode.phiE u₁ - ode.phiE (wStar t₀)| ≤ _).trans
          (mul_le_mul_of_nonneg_left hu₁_err L_E.coe_nonneg))
      have h2 : |ode.dPhie u₁ - ode.dPhie (wStar t₀)| ≤
          (L_dE : ℝ) * eps m (modPredIdx kmax hkmax) :=
        ((by simpa [Real.dist_eq] using hdE_lip.dist_le_mul u₁ (wStar t₀) :
          |ode.dPhie u₁ - ode.dPhie (wStar t₀)| ≤ _).trans
          (mul_le_mul_of_nonneg_left hu₁_err L_dE.coe_nonneg))
      rw [abs_mul τ, abs_mul (τ ^ 2 / 2), abs_of_nonneg hτ_nn,
        abs_of_nonneg (by positivity : 0 ≤ τ ^ 2 / 2)]
      have hm₁ : τ * |ode.phiE u₁ - ode.phiE (wStar t₀)| ≤
          dt * ((L_E : ℝ) * eps m (modPredIdx kmax hkmax)) :=
        mul_le_mul hτ_le h1 (abs_nonneg _) hdt_pos.le
      have hm₂ : τ ^ 2 / 2 * |ode.dPhie u₁ - ode.dPhie (wStar t₀)| ≤
          dt * ((L_dE : ℝ) * eps m (modPredIdx kmax hkmax)) :=
        mul_le_mul hτ2_le h2 (abs_nonneg _) hdt_pos.le
      have hrhs : (1 + ((L_E : ℝ) + (L_dE : ℝ)) * dt) * eps m (modPredIdx kmax hkmax) =
          eps m (modPredIdx kmax hkmax) + dt * ((L_E : ℝ) * eps m (modPredIdx kmax hkmax)) +
            dt * ((L_dE : ℝ) * eps m (modPredIdx kmax hkmax)) := by ring
      linarith
    let θ_cur : ℝ := |dt| * ↑L_I + |dt| ^ 2 / 2 * ↑L_dI
    have hθ_nn : 0 ≤ θ_cur := by positivity
    have hθ_le_half : θ_cur ≤ 1 / 2 := hθ_half
    have h1mθ_pos : 0 < 1 - θ_cur := by linarith
    have hc := contractingWith_hbpcPredictMap ode T (dt := dt) hI_lip hdI_lip hunit
      ⟨hθ_nn, by linarith⟩ le_rfl u₁ l
    have hd : |hbpcPredictMap ode T dt u₁ l (sol (m + 1) 0 l) -
        hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ))| ≤
        θ_cur * |sol (m + 1) 0 l - wStar (t₀ + τ)| := by
      have hd0 := hc.2.dist_le_mul (sol (m + 1) 0 l) (wStar (t₀ + τ))
      rw [Real.dist_eq, Real.dist_eq] at hd0
      exact hd0
    have hsp1 : sol (m + 1) 0 l - wStar (t₀ + τ) =
        (hbpcPredictMap ode T dt u₁ l (sol (m + 1) 0 l) -
          hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ))) +
        (hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ)) -
          hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ))) +
        (hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ)) - wStar (t₀ + τ)) := by
      rw [hz_fp]; ring
    have htri_all := hsp1 ▸ abs_add_three
      (hbpcPredictMap ode T dt u₁ l (sol (m + 1) 0 l) -
        hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ)))
      (hbpcPredictMap ode T dt u₁ l (wStar (t₀ + τ)) -
        hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ)))
      (hbpcPredictMap ode T dt (wStar t₀) l (wStar (t₀ + τ)) - wStar (t₀ + τ))
    have hθ_lin : θ_cur ≤ ((L_I : ℝ) + (L_dI : ℝ)) * dt := by
      dsimp only [θ_cur]
      rw [abs_of_pos hdt_pos]
      have hsq_term : dt ^ 2 / 2 * (L_dI : ℝ) ≤ dt * (L_dI : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) L_dI.coe_nonneg
      linarith
    have h1mθ : (1 - θ_cur) * |sol (m + 1) 0 l - wStar (t₀ + τ)| ≤
        (1 + ((L_E : ℝ) + (L_dE : ℝ)) * dt) * eps m (modPredIdx kmax hkmax) + CE * dt ^ 3 := by
      linarith
    have hinv_le : 1 / (1 - θ_cur) ≤ 1 + 2 * θ_cur := by
      rw [div_le_iff₀ h1mθ_pos]
      have hprod_nn : 0 ≤ θ_cur * (1 - 2 * θ_cur) := mul_nonneg hθ_nn (by linarith)
      have hid_alg : (1 + 2 * θ_cur) * (1 - θ_cur) = 1 + θ_cur * (1 - 2 * θ_cur) := by ring
      linarith
    have he_nn : 0 ≤ eps m (modPredIdx kmax hkmax) :=
      trajBlockError_nonneg T kmax dt ode.w0 w sol m (modPredIdx kmax hkmax)
    have hdiv : |sol (m + 1) 0 l - wStar (t₀ + τ)| ≤
        (1 + 2 * θ_cur) *
          ((1 + ((L_E : ℝ) + (L_dE : ℝ)) * dt) * eps m (modPredIdx kmax hkmax) + CE * dt ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_left h1mθ (one_div_nonneg.mpr h1mθ_pos.le)
      have hcancel : 1 / (1 - θ_cur) * ((1 - θ_cur) * |sol (m + 1) 0 l - wStar (t₀ + τ)|) =
          |sol (m + 1) 0 l - wStar (t₀ + τ)| := by
        have := h1mθ_pos.ne'; field_simp
      rw [hcancel] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))
    have h1p2θ_le : 1 + 2 * θ_cur ≤ 2 := by linarith
    have hprod_le : (1 + 2 * θ_cur) * (1 + ((L_E : ℝ) + (L_dE : ℝ)) * dt) ≤ 1 + K₀ * dt := by
      have hexp_eq : (1 + 2 * θ_cur) * (1 + ((L_E : ℝ) + (L_dE : ℝ)) * dt) =
          1 + 2 * θ_cur + (1 + 2 * θ_cur) * (((L_E : ℝ) + (L_dE : ℝ)) * dt) := by ring
      have h2_le : (1 + 2 * θ_cur) * (((L_E : ℝ) + (L_dE : ℝ)) * dt) ≤
          2 * (((L_E : ℝ) + (L_dE : ℝ)) * dt) :=
        mul_le_mul_of_nonneg_right h1p2θ_le (by positivity)
      dsimp only [K₀]
      linarith
    have hCE_part : (1 + 2 * θ_cur) * (CE * dt ^ 3) ≤ D₀ * dt ^ 3 :=
      calc (1 + 2 * θ_cur) * (CE * dt ^ 3)
          ≤ 2 * (CE * dt ^ 3) := mul_le_mul_of_nonneg_right h1p2θ_le (by positivity)
        _ = (2 * CE) * dt ^ 3 := by ring
        _ ≤ D₀ * dt ^ 3 :=
          mul_le_mul_of_nonneg_right (by dsimp only [D₀]; linarith) (by positivity)
    have he_part := mul_le_mul_of_nonneg_right hprod_le he_nn
    rw [mul_add, ← mul_assoc] at hdiv
    linarith
  · intro m hm1 r hr1 s
    let u : Fin kmax := ⟨r.1 - 1, by omega⟩
    have hu_succ : u.succ = r := Fin.ext (by simp [u]; omega)
    have hu_cast : u.castSucc = ⟨r.1 - 1, by omega⟩ := rfl
    have hsrc : matASrcIdx kmax r = hbpcPrevIdx kmax u := by
      rw [← hu_succ, matASrcIdx_succ]
    have hcorr : IsModHBPCCorrect ode T dt (sol (m + 1) u.castSucc) (sol (m + 1) u.succ)
        (sol m (hbpcPrevIdx kmax u) (Fin.last M)) :=
      (isModHBPCStep_iff.mp ((isModHBPCTrajectory_iff.mp hsol).2 m)).2 u
    let t₀ := timeNode dt m
    have hsub_Icc : Set.Icc t₀ (t₀ + dt) ⊆ Set.Icc 0 ode.tend :=
      step_Icc_subset_Icc htend.le hN hm1
    by_cases hs0 : s = 0
    · subst hs0
      have hsol0 : sol (m + 1) r 0 = sol m (matASrcIdx kmax r) (Fin.last M) := by
        rw [hsrc, ← hu_succ]
        have h0 := isModHBPCCorrect_iff.mp hcorr 0
        simpa using h0.symm
      have hW0 : W (m + 1) (r, 0) = W m (matASrcIdx kmax r, Fin.last M) := by
        rw [hW_prev m (Nat.le_of_succ_le hm1), hW_eq (m + 1) hm1]
        simp [exactVec_succ, hc0]
      have hdiff0 : Z (m + 1) (r, 0) - Z m (matASrcIdx kmax r, Fin.last M) = 0 := by
        simp [Z, Y, solVec_apply, hsol0, hW0]
      rw [hdiff0, abs_zero]
      have := trajBlockError_nonneg T kmax dt ode.w0 w sol (m + 1) r
      have := trajBlockError_nonneg T kmax dt ode.w0 w sol (m + 1) ⟨r.1 - 1, by omega⟩
      positivity
    · let WstarStep : Fin (M + 1) → ℝ := fun j ↦ wStar (t₀ + dt * T.nodes j)
      have hW_step : ∀ (k' : Fin (kmax + 1)) (j : Fin (M + 1)),
          W (m + 1) (k', j) = WstarStep j := fun k' j ↦ by
        rw [hW_eq (m + 1) hm1]; simp [exactVec_succ, WstarStep, t₀, mul_comm]
      let Wgs := gsStageFlux (sol (m + 1) u.castSucc) (sol (m + 1) u.succ) s
      have hsol_s : sol (m + 1) r s =
          sol m (matASrcIdx kmax r) (Fin.last M) +
            dt * (ode.phiI (sol (m + 1) r s) - ode.phiI (sol (m + 1) u.castSucc s)) -
            (dt ^ 2 / 2) * (ode.dPhii (sol (m + 1) r s) - ode.dPhii (sol (m + 1) u.castSucc s)) +
            rkQuad T dt (fun j ↦ ode.phi (Wgs j)) (fun j ↦ ode.dotPhi (Wgs j)) s := by
        have hs_eq := (isModHBPCCorrect_iff.mp hcorr s).symm
        rw [modCorrectMap_apply_ne_zero _ _ _ _ _ _ hs0] at hs_eq
        simpa only [hu_succ, hsrc, smul_eq_mul, Wgs] using hs_eq
      have hftc : WstarStep s - wStar t₀ = ∫ t in t₀..(t₀ + dt * T.nodes s), ode.phi (wStar t) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ hasDerivAt_exactSol ode hΦ x)
          (hfStar_cd.continuous.intervalIntegrable _ _)).symm
      have hZ_diff : Z (m + 1) (r, s) - Z m (matASrcIdx kmax r, Fin.last M) =
          (dt * ((ode.phiI (sol (m + 1) r s) - ode.phiI (WstarStep s)) -
              (ode.phiI (sol (m + 1) u.castSucc s) - ode.phiI (WstarStep s))) -
            (dt ^ 2 / 2) * ((ode.dPhii (sol (m + 1) r s) - ode.dPhii (WstarStep s)) -
              (ode.dPhii (sol (m + 1) u.castSucc s) - ode.dPhii (WstarStep s)))) +
          rkQuad T dt ((fun j ↦ ode.phi (Wgs j)) - fun j ↦ ode.phi (WstarStep j))
            ((fun j ↦ ode.dotPhi (Wgs j)) - fun j ↦ ode.dotPhi (WstarStep j)) s +
          (rkQuad T dt (fun j ↦ ode.phi (WstarStep j)) (fun j ↦ ode.dotPhi (WstarStep j)) s -
            ∫ t in t₀..(t₀ + dt * T.nodes s), ode.phi (wStar t)) := by
        dsimp only [Z, Y]
        rw [Pi.sub_apply, Pi.sub_apply, solVec_apply, solVec_apply, hW_step,
          hW_prev m (Nat.le_of_succ_le hm1), ← hftc, ← rkQuad_sub]
        conv_lhs => rw [hsol_s]
        dsimp only [t₀]
        ring
      rw [hZ_diff]
      let ep := eps (m + 1) r + eps (m + 1) ⟨r.1 - 1, by omega⟩
      have hep_nn : 0 ≤ ep := add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _)
        (trajBlockError_nonneg _ _ _ _ _ _ _ _)
      have h_er_blk : ∀ (k' : Fin (kmax + 1)) (j : Fin (M + 1)),
          |Z (m + 1) (k', j)| ≤ eps (m + 1) k' := fun k' j ↦ by
        dsimp only [Z, Y, W, eps]; rw [trajBlockError_apply]; exact abs_le_blockError _ k' j
      have h_er : |sol (m + 1) r s - WstarStep s| ≤ eps (m + 1) r := by
        have : sol (m + 1) r s - WstarStep s = Z (m + 1) (r, s) := by
          simp [Z, Y, solVec_apply, hW_step]
        rw [this]; exact h_er_blk r s
      have h_eprev :
          |sol (m + 1) u.castSucc s - WstarStep s| ≤ eps (m + 1) ⟨r.1 - 1, by omega⟩ := by
        have : sol (m + 1) u.castSucc s - WstarStep s = Z (m + 1) (⟨r.1 - 1, by omega⟩, s) := by
          rw [hu_cast]; simp [Z, Y, solVec_apply, hW_step]
        rw [this]; exact h_er_blk ⟨r.1 - 1, by omega⟩ s
      have hWgs_err : ∀ j : Fin (M + 1), |Wgs j - WstarStep j| ≤ ep := fun j ↦ by
        dsimp only [Wgs, ep]
        rw [gsStageFlux_apply]
        split_ifs with hjs
        · have : sol (m + 1) u.succ j - WstarStep j = Z (m + 1) (r, j) := by
            rw [hu_succ]; simp [Z, Y, solVec_apply, hW_step]
          rw [this]
          linarith [h_er_blk r j,
            trajBlockError_nonneg T kmax dt ode.w0 w sol (m + 1) ⟨r.1 - 1, by omega⟩]
        · have : sol (m + 1) u.castSucc j - WstarStep j =
              Z (m + 1) (⟨r.1 - 1, by omega⟩, j) := by
            rw [hu_cast]; simp [Z, Y, solVec_apply, hW_step]
          rw [this]
          linarith [h_er_blk ⟨r.1 - 1, by omega⟩ j,
            trajBlockError_nonneg T kmax dt ode.w0 w sol (m + 1) r]
      have hI1 : |ode.phiI (sol (m + 1) r s) - ode.phiI (WstarStep s)| ≤
          (L_I : ℝ) * eps (m + 1) r :=
        ((by simpa [Real.dist_eq] using hI_lip.dist_le_mul _ _ :
          |ode.phiI _ - ode.phiI _| ≤ _).trans
          (mul_le_mul_of_nonneg_left h_er L_I.coe_nonneg))
      have hI2 : |ode.phiI (sol (m + 1) u.castSucc s) - ode.phiI (WstarStep s)| ≤
          (L_I : ℝ) * eps (m + 1) ⟨r.1 - 1, by omega⟩ :=
        ((by simpa [Real.dist_eq] using hI_lip.dist_le_mul _ _ :
          |ode.phiI _ - ode.phiI _| ≤ _).trans
          (mul_le_mul_of_nonneg_left h_eprev L_I.coe_nonneg))
      have hdI1 : |ode.dPhii (sol (m + 1) r s) - ode.dPhii (WstarStep s)| ≤
          (L_dI : ℝ) * eps (m + 1) r :=
        ((by simpa [Real.dist_eq] using hdI_lip.dist_le_mul _ _ :
          |ode.dPhii _ - ode.dPhii _| ≤ _).trans
          (mul_le_mul_of_nonneg_left h_er L_dI.coe_nonneg))
      have hdI2 : |ode.dPhii (sol (m + 1) u.castSucc s) - ode.dPhii (WstarStep s)| ≤
          (L_dI : ℝ) * eps (m + 1) ⟨r.1 - 1, by omega⟩ :=
        ((by simpa [Real.dist_eq] using hdI_lip.dist_le_mul _ _ :
          |ode.dPhii _ - ode.dPhii _| ≤ _).trans
          (mul_le_mul_of_nonneg_left h_eprev L_dI.coe_nonneg))
      have himp_bnd : |dt * ((ode.phiI (sol (m + 1) r s) - ode.phiI (WstarStep s)) -
              (ode.phiI (sol (m + 1) u.castSucc s) - ode.phiI (WstarStep s))) -
            (dt ^ 2 / 2) * ((ode.dPhii (sol (m + 1) r s) - ode.dPhii (WstarStep s)) -
              (ode.dPhii (sol (m + 1) u.castSucc s) - ode.dPhii (WstarStep s)))| ≤
          ((L_I : ℝ) + (L_dI : ℝ)) * dt * ep := by
        have htri₁ := abs_sub
          (dt * ((ode.phiI (sol (m + 1) r s) - ode.phiI (WstarStep s)) -
            (ode.phiI (sol (m + 1) u.castSucc s) - ode.phiI (WstarStep s))))
          ((dt ^ 2 / 2) * ((ode.dPhii (sol (m + 1) r s) - ode.dPhii (WstarStep s)) -
            (ode.dPhii (sol (m + 1) u.castSucc s) - ode.dPhii (WstarStep s))))
        rw [abs_mul, abs_mul, abs_of_pos hdt_pos,
          abs_of_pos (by positivity : 0 < dt ^ 2 / 2)] at htri₁
        have hsub₁ := abs_sub (ode.phiI (sol (m + 1) r s) - ode.phiI (WstarStep s))
          (ode.phiI (sol (m + 1) u.castSucc s) - ode.phiI (WstarStep s))
        have hsub₂ := abs_sub (ode.dPhii (sol (m + 1) r s) - ode.dPhii (WstarStep s))
          (ode.dPhii (sol (m + 1) u.castSucc s) - ode.dPhii (WstarStep s))
        have hb₁ : dt * |(ode.phiI (sol (m + 1) r s) - ode.phiI (WstarStep s)) -
            (ode.phiI (sol (m + 1) u.castSucc s) - ode.phiI (WstarStep s))| ≤
            dt * ((L_I : ℝ) * ep) :=
          mul_le_mul_of_nonneg_left (hsub₁.trans (by dsimp only [ep]; linarith)) hdt_pos.le
        have hb₂ : dt ^ 2 / 2 * |(ode.dPhii (sol (m + 1) r s) - ode.dPhii (WstarStep s)) -
            (ode.dPhii (sol (m + 1) u.castSucc s) - ode.dPhii (WstarStep s))| ≤
            dt * ((L_dI : ℝ) * ep) :=
          (mul_le_mul_of_nonneg_right (by linarith : dt ^ 2 / 2 ≤ dt) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (hsub₂.trans (by dsimp only [ep]; linarith)) hdt_pos.le)
        linarith
      have hrk_bnd := norm_rkQuad_le T dt
        (fVals := (fun j ↦ ode.phi (Wgs j)) - fun j ↦ ode.phi (WstarStep j))
        (dfVals := (fun j ↦ ode.dotPhi (Wgs j)) - fun j ↦ ode.dotPhi (WstarStep j))
        (M₁ := ((L_I : ℝ) + (L_E : ℝ)) * ep) (M₂ := ((L_dI : ℝ) + (L_dE : ℝ)) * ep)
        (fun j ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs]
          exact ((by simpa [Real.dist_eq] using hΦ.dist_le_mul (Wgs j) (WstarStep j) :
            |ode.phi (Wgs j) - ode.phi (WstarStep j)| ≤ _).trans
            ((mul_le_mul_of_nonneg_left (hWgs_err j) (by positivity)).trans_eq (by ring))))
        (fun j ↦ by
          rw [Pi.sub_apply, Real.norm_eq_abs]
          exact ((by simpa [Real.dist_eq] using hdΦ.dist_le_mul (Wgs j) (WstarStep j) :
            |ode.dotPhi (Wgs j) - ode.dotPhi (WstarStep j)| ≤ _).trans
            ((mul_le_mul_of_nonneg_left (hWgs_err j) (by positivity)).trans_eq (by ring)))) s
      rw [Real.norm_eq_abs, abs_of_pos hdt_pos] at hrk_bnd
      have hrk_dt : dt ^ 2 * T.rowSumNorm2 * (((L_dI : ℝ) + (L_dE : ℝ)) * ep) ≤
          dt * T.rowSumNorm2 * (((L_dI : ℝ) + (L_dE : ℝ)) * ep) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdt_sq hr2) (by positivity)
      have hq_le : ((2 * (M + 1) : ℕ) : ℕ∞ω) ≤ ∞ :=
        WithTop.coe_le_coe.mpr (le_top : ((2 * (M + 1) : ℕ) : ℕ∞) ≤ ⊤)
      have hquad := norm_integral_sub_rkQuad_hermiteBirkhoff ode M (t₀ := t₀) (dt := dt) (B := Bq)
        hdt_pos hI_cd hE_cd (w := wStar) ((hwStar_cd.of_le hq_le).contDiffOn)
        (fun t _ ↦ (hasDerivAt_exactSol ode hΦ t).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
            (hfStar_cd.contDiffAt.of_le hq_le) ht]
          exact hBq t (hsub_Icc ht)) s
      have hquad' : |rkQuad T dt (fun j ↦ ode.phi (WstarStep j))
            (fun j ↦ ode.dotPhi (WstarStep j)) s -
          ∫ t in t₀..(t₀ + dt * T.nodes s), ode.phi (wStar t)| ≤
          CQ * dt ^ (2 * (M + 1) + 1) := by
        dsimp only [WstarStep]
        have hq1 : |rkQuad T dt (fun j ↦ ode.phi (wStar (t₀ + dt * T.nodes j)))
              (fun j ↦ ode.dotPhi (wStar (t₀ + dt * T.nodes j))) s -
            ∫ t in t₀..(t₀ + dt * T.nodes s), ode.phi (wStar t)| ≤
            (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
              ((q.factorial : ℕ) : ℝ) * Bq * dt ^ (q + 1) := by
          dsimp only at hquad
          rw [Real.norm_eq_abs, abs_sub_comm] at hquad
          exact hquad
        have hcq_ge : (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
            ((q.factorial : ℕ) : ℝ) * Bq ≤ CQ := by
          have hsub_cq : CQ - (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
              ((q.factorial : ℕ) : ℝ) * Bq = 1 := by dsimp only [CQ]; ring
          linarith
        exact hq1.trans (mul_le_mul_of_nonneg_right hcq_ge (by positivity))
      have hflux_le : ((L_I : ℝ) + (L_dI : ℝ)) * dt * ep +
          (dt * T.rowSumNorm1 * (((L_I : ℝ) + (L_E : ℝ)) * ep) +
            dt * T.rowSumNorm2 * (((L_dI : ℝ) + (L_dE : ℝ)) * ep)) ≤
          Kflux * dt * ep := by
        have hsub_kf : Kflux * dt * ep - (((L_I : ℝ) + (L_dI : ℝ)) * dt * ep +
            (dt * T.rowSumNorm1 * (((L_I : ℝ) + (L_E : ℝ)) * ep) +
              dt * T.rowSumNorm2 * (((L_dI : ℝ) + (L_dE : ℝ)) * ep))) = dt * ep := by
          dsimp only [Kflux]; ring
        have hdt_ep_nn : 0 ≤ dt * ep := mul_nonneg hdt_pos.le hep_nn
        linarith
      refine (abs_add_three _ _ _).trans ?_
      change _ ≤ Kflux * dt * ep + CQ * dt ^ (2 * (M + 1) + 1)
      linarith

/-- Global third-order convergence (`O(Δt^3)`) of ALL sweeps of Algorithm 2 (including predictor
`k = 0`, `sec_results_modifications.tex:8, 33, 244`) under `IsSmoothLipschitz` (`1 ≤ M`,
`1 ≤ kmax`). -/
theorem exists_modHBPC_third_order (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M kmax : ℕ} (hM : 1 ≤ M) (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C₃ dt₀ : ℝ, 0 < C₃ ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsModHBPCTrajectory ode T kmax hkmax (stepSize ode.tend N) sol →
        ∀ n ≤ N, ∀ k : Fin (kmax + 1),
          trajBlockError T kmax (stepSize ode.tend N) ode.w0 w sol n k ≤
            C₃ * (stepSize ode.tend N) ^ 3 := by
  intro T
  obtain ⟨K₀, D₀, Kflux, CQ, dt₀₀, hK₀, hD₀, hKflux, hCQ, hdt₀₀, hdt₀₀_le, hstep⟩ :=
    mod_step_bounds ode htend hreg hM hkmax hw
  let Km : ℝ := (kmax : ℝ)
  have hKm_pos : 0 < Km := Nat.cast_pos.mpr (by omega)
  let dt₀ : ℝ := min dt₀₀ (min (1 / K₀) (1 / (8 * Km * Kflux)))
  let Bcorr : ℝ := 2 * Km * ode.tend * (Kflux * D₀ + CQ)
  let Ccorr : ℝ := Bcorr * Real.exp (8 * Km * Kflux * ode.tend)
  let C₃ : ℝ := max Ccorr (2 * Ccorr + D₀) + 1
  refine ⟨C₃, dt₀, by positivity,
    lt_min hdt₀₀ (lt_min (by positivity) (by positivity)),
    fun {N sol} hN hdt_le hsol ↦ ?_⟩
  let dt := stepSize ode.tend N
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := (hdt_le.trans (min_le_left _ _)).trans hdt₀₀_le
  have hNdt : (N : ℝ) * dt = ode.tend := by
    dsimp only [dt]; rw [stepSize_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  have hK₀_dt : K₀ * dt ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (hdt_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hK₀.le).trans_eq (by field_simp)
  have hKf_dt : 4 * Km * Kflux * dt ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left
      (hdt_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by positivity)).trans_eq (by field_simp; norm_num)
  rcases hstep hN (hdt_le.trans (min_le_left _ _)) hsol with ⟨hZ0, hpred, hcorr⟩
  let eps := trajBlockError T kmax dt ode.w0 w sol
  let Fpos := Finset.univ.filter (fun h : Fin (kmax + 1) ↦ 1 ≤ h.1)
  have hFpos_card : (Fpos.card : ℝ) ≤ Km := by
    have hbij : Fpos = Finset.univ.map ⟨Fin.succ, Fin.succ_injective kmax⟩ := by
      ext h; simp only [Fpos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨fun hh ↦ ⟨⟨h.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩, ?_⟩
      rintro ⟨m, rfl⟩; simp
    rw [hbij, Finset.card_map, Finset.card_fin]
  let Spos (n : ℕ) : ℝ := ∑ h ∈ Fpos, eps n h
  have heps0 : ∀ k : Fin (kmax + 1), eps 0 k = 0 := fun k ↦ by
    dsimp only [eps, dt, T] at hZ0 ⊢
    rw [trajBlockError_apply, hZ0]
    simp [blockError_apply]
  have hSpos0 : Spos 0 = 0 := Finset.sum_eq_zero fun h _ ↦ heps0 h
  have hSpos_nn : ∀ n, 0 ≤ Spos n := fun n ↦
    Finset.sum_nonneg fun h _ ↦ trajBlockError_nonneg _ _ _ _ _ _ n h
  have hle_Spos : ∀ n (h : Fin (kmax + 1)), 1 ≤ h.1 → eps n h ≤ Spos n := fun n h hh ↦
    Finset.single_le_sum (fun j _ ↦ trajBlockError_nonneg _ _ _ _ _ _ n j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩)
  have hpred_Spos : ∀ r : ℕ, 1 ≤ r → r ≤ N → eps r 0 ≤ 2 * Spos (r - 1) + D₀ * dt ^ 3 := by
    intro r hr1 hrN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr1
    have hp := hpred m hrN
    have hm1 : eps m (modPredIdx kmax hkmax) ≤ Spos m := hle_Spos m _ (by simp)
    have he_nn := trajBlockError_nonneg T kmax dt ode.w0 w sol m (modPredIdx kmax hkmax)
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hrow_Spos : ∀ r : ℕ, 1 ≤ r → r ≤ N → ∀ k ∈ Fpos,
      eps r k ≤ 4 * Kflux * dt * (Spos r + ∑ i ∈ Finset.range r, Spos i) +
        ode.tend * (Kflux * D₀ + CQ) * dt ^ 3 := by
    intro r hr1 hrN k hk
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    dsimp only [eps]
    rw [trajBlockError_apply, blockError_apply]
    refine (pi_norm_le_iff_of_nonneg (by
      have h1 := hSpos_nn r
      have h2 : 0 ≤ ∑ i ∈ Finset.range r, Spos i := Finset.sum_nonneg fun i _ ↦ hSpos_nn i
      positivity)).2 fun l ↦ ?_
    rw [Real.norm_eq_abs]
    have htel := telescope_along_matASrcIdx
      (fun n ↦ solVec sol n - exactVec T kmax dt ode.w0 w n) hZ0 r k l
    rw [htel]
    have hterm_le : ∀ j ∈ Finset.range r,
        |(solVec sol (r - j) - exactVec T kmax dt ode.w0 w (r - j))
            (iterSrcIdx kmax j k, if j = 0 then l else Fin.last M) -
          (solVec sol (r - 1 - j) - exactVec T kmax dt ode.w0 w (r - 1 - j))
            (matASrcIdx kmax (iterSrcIdx kmax j k), Fin.last M)| ≤
        Kflux * dt * (2 * Spos (r - j) + 2 * Spos (r - 1 - j)) +
          (Kflux * D₀ + CQ) * dt ^ 4 := by
      intro j hj
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hrj_eq : (r - 1 - j) + 1 = r - j := by omega
      let rj := iterSrcIdx kmax j k
      have hrj1 : 1 ≤ rj.1 := by rw [iterSrcIdx_val_of_ne_zero j (by omega)]; omega
      have hstep_j := hcorr (r - 1 - j) (by omega) rj hrj1 (if j = 0 then l else Fin.last M)
      dsimp only [dt] at hstep_j
      rw [hrj_eq] at hstep_j
      have h1 : eps (r - j) rj ≤ Spos (r - j) := hle_Spos (r - j) rj hrj1
      let rPrev : Fin (kmax + 1) := ⟨rj.1 - 1, by have := rj.2; omega⟩
      have h2 : eps (r - j) rPrev ≤ Spos (r - j) + 2 * Spos (r - 1 - j) + D₀ * dt ^ 3 := by
        by_cases hp0 : rPrev.1 = 0
        · have hrp : rPrev = 0 := Fin.ext hp0
          rw [hrp]
          have hp_le := hpred_Spos (r - j) (by omega) (by omega)
          have hsub : r - j - 1 = r - 1 - j := by omega
          rw [hsub] at hp_le
          linarith [hSpos_nn (r - j)]
        · linarith [hle_Spos (r - j) rPrev (by omega), hSpos_nn (r - 1 - j),
            (by positivity : 0 ≤ D₀ * dt ^ 3)]
      have hpow_q : dt ^ (2 * (M + 1) + 1) ≤ dt ^ 4 :=
        pow_le_pow_of_le_one hdt_pos.le hdt_le_one (by omega)
      have hflux_j : Kflux * dt * (eps (r - j) rj + eps (r - j) rPrev) ≤
          Kflux * dt * (2 * Spos (r - j) + 2 * Spos (r - 1 - j)) + Kflux * D₀ * dt ^ 4 := by
        have hsum_le : eps (r - j) rj + eps (r - j) rPrev ≤
            2 * Spos (r - j) + 2 * Spos (r - 1 - j) + D₀ * dt ^ 3 := by linarith
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_left hpow_q hCQ.le]
    have hsum_abs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_abs
    have hsum1 : ∑ j ∈ Finset.range r, Spos (r - j) = Spos r + ∑ i ∈ Finset.range r, Spos i := by
      rw [sum_range_eq_add_Ico hr1, Nat.sub_zero, sum_Ico_reflect_sub r Spos,
        sum_Ico_eq_sum_range_of_zero hSpos0]
    have hsum2 : ∑ j ∈ Finset.range r, Spos (r - 1 - j) ≤ ∑ i ∈ Finset.range r, Spos i := by
      have hbij : ∑ j ∈ Finset.range r, Spos (r - 1 - j) = ∑ i ∈ Finset.range r, Spos i := by
        refine Finset.sum_bij (fun j _ ↦ r - 1 - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj; have := Finset.mem_range.mp hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ _; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂
          omega
        · intro i hi; have := Finset.mem_range.mp hi
          exact ⟨r - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
      exact hbij.le
    have hsplit_sum : ∑ j ∈ Finset.range r, (2 * Spos (r - j) + 2 * Spos (r - 1 - j)) ≤
        4 * (Spos r + ∑ i ∈ Finset.range r, Spos i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1]
      linarith [hSpos_nn r]
    have hdt4_sum : (r : ℝ) * ((Kflux * D₀ + CQ) * dt ^ 4) ≤
        ode.tend * (Kflux * D₀ + CQ) * dt ^ 3 := by
      have hrN_cast : (r : ℝ) ≤ (N : ℝ) := (Nat.cast_le (α := ℝ)).mpr hrN
      exact (mul_le_mul_of_nonneg_right hrN_cast (by positivity)).trans_eq
        (by rw [pow_succ _ 3, ← hNdt]; ring)
    nlinarith [mul_le_mul_of_nonneg_left hsplit_sum (mul_nonneg hKflux.le hdt_pos.le)]
  have hSpos_rec : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      Spos r ≤ (8 * Km * Kflux * dt) * (∑ i ∈ Finset.range r, Spos i) + Bcorr * dt ^ 3 := by
    intro r hr1 hrN
    have hsum := (Finset.sum_le_sum fun k hk ↦ hrow_Spos r hr1 hrN k hk)
    change Spos r ≤ _ at hsum
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul] at hsum
    have hnn1 : 0 ≤ 4 * Kflux * dt * (Spos r + ∑ i ∈ Finset.range r, Spos i) :=
      mul_nonneg (by positivity)
        (add_nonneg (hSpos_nn r) (Finset.sum_nonneg fun i _ ↦ hSpos_nn i))
    have hnn2 : 0 ≤ ode.tend * (Kflux * D₀ + CQ) * dt ^ 3 := by positivity
    have hc1 := mul_le_mul_of_nonneg_right hFpos_card hnn1
    have hc2 := mul_le_mul_of_nonneg_right hFpos_card hnn2
    dsimp only [Bcorr]
    nlinarith [mul_le_mul_of_nonneg_right hKf_dt (hSpos_nn r)]
  have hgron := (gronwall_sum_bound (x := Spos) hSpos0.le (by positivity) (by positivity)
    hSpos_rec).2
  have hSpos_bnd : ∀ n ≤ N, Spos n ≤ Ccorr * dt ^ 3 := fun n hn ↦ by
    have hg := hgron n hn
    have hexp : (N : ℝ) * (8 * Km * Kflux * dt) = 8 * Km * Kflux * ode.tend := by
      rw [← hNdt]; ring
    rw [hexp] at hg
    exact hg.trans_eq (by dsimp only [Ccorr]; ring)
  intro n hn k
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    rw [hk_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · change eps 0 0 ≤ _; rw [heps0 0]; positivity
    · have hp := hpred_Spos n hn_pos hn
      have hs := hSpos_bnd (n - 1) (by omega)
      have hC_le : 2 * Ccorr + D₀ ≤ C₃ := (le_max_right _ _).trans (by linarith)
      calc eps n 0 ≤ 2 * (Ccorr * dt ^ 3) + D₀ * dt ^ 3 := by linarith
        _ = (2 * Ccorr + D₀) * dt ^ 3 := by ring
        _ ≤ C₃ * dt ^ 3 := mul_le_mul_of_nonneg_right hC_le (by positivity)
  · have hC_le : Ccorr ≤ C₃ := (le_max_left _ _).trans (by linarith)
    exact (hle_Spos n k (by omega)).trans ((hSpos_bnd n hn).trans
      (mul_le_mul_of_nonneg_right hC_le (by positivity)))

/-- Blockwise error recurrence for Algorithm 2 (``) with base predictor
order `p₀ = 3` (`eps n 0 ≤ C * dt ^ 3`) and stage collocation order `q = 2 * (M + 1)`. -/
theorem exists_modHBPC_blockError_recurrence (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M kmax : ℕ} (hM : 1 ≤ M) (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsModHBPCTrajectory ode T kmax hkmax (stepSize ode.tend N) sol →
        let dt := stepSize ode.tend N
        let eps := trajBlockError T kmax dt ode.w0 w sol
        (∀ k : Fin (kmax + 1), eps 0 k = 0) ∧
          (∀ n : ℕ, n ≤ N → eps n 0 ≤ C * dt ^ 3) ∧
          (∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ k : Fin (kmax + 1), 1 ≤ k.1 → k.1 < kmax →
            eps n k ≤ C * dt * (eps n k + eps n ⟨k.1 - 1, by omega⟩) +
              C * dt * (∑ j ∈ Finset.Ico 1 n,
                ∑ h ∈ Finset.univ.filter (fun h : Fin (kmax + 1) ↦ k.1 ≤ h.1), eps (n - j) h) +
              C * dt ^ min (3 + k.1) (2 * (M + 1))) ∧
          (∀ (_ : 1 ≤ kmax) (n : ℕ), 1 ≤ n → n ≤ N →
            eps n (Fin.last kmax) ≤
              C * dt * (∑ j ∈ Finset.range n,
                (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax))) +
              C * dt ^ min (3 + kmax) (2 * (M + 1))) := by
  intro T
  obtain ⟨_, _, Kflux, CQ, dt₀₁, _, _, hKflux, hCQ, hdt₀₁, hdt₀₁_le, hstep⟩ :=
    mod_step_bounds ode htend hreg hM hkmax hw
  obtain ⟨C₃, dt₀₂, hC₃, hdt₀₂, hconv₃⟩ :=
    exists_modHBPC_third_order ode htend hreg hM hkmax hw
  let C : ℝ := max C₃ (max Kflux (ode.tend * CQ)) + 1
  let dt₀ : ℝ := min dt₀₁ dt₀₂
  have hC₃_le : C₃ ≤ C := (le_max_left _ _).trans (by linarith)
  have hKf_le : Kflux ≤ C := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (by linarith)
  have hCQ_le : ode.tend * CQ ≤ C :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans (by linarith)
  refine ⟨C, dt₀, by positivity, lt_min hdt₀₁ hdt₀₂, fun {N sol} hN hdt_le hsol ↦ ?_⟩
  intro dt eps
  have hdt_pos : 0 < dt := stepSize_pos htend hN
  have hdt_le_one : dt ≤ 1 := (hdt_le.trans (min_le_left _ _)).trans hdt₀₁_le
  have hNdt : (N : ℝ) * dt = ode.tend := by
    dsimp only [dt]; rw [stepSize_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
  rcases hstep hN (hdt_le.trans (min_le_left _ _)) hsol with ⟨hZ0, _, hcorr⟩
  have heps0 : ∀ k : Fin (kmax + 1), eps 0 k = 0 := fun k ↦ by
    dsimp only [eps, dt, T] at hZ0 ⊢
    rw [trajBlockError_apply, hZ0]
    simp [blockError_apply]
  have heps_zero_blk : ∀ n ≤ N, eps n 0 ≤ C * dt ^ 3 := fun n hn ↦
    (hconv₃ hN (hdt_le.trans (min_le_right _ _)) hsol n hn 0).trans
      (mul_le_mul_of_nonneg_right hC₃_le (by positivity))
  have hrow_master : ∀ {n : ℕ}, 1 ≤ n → n ≤ N → ∀ {k : Fin (kmax + 1)}, 1 ≤ k.1 →
      eps n k ≤ Kflux * dt * (∑ j ∈ Finset.range n,
          (eps (n - j) (iterSrcIdx kmax j k) +
            eps (n - j) ⟨(iterSrcIdx kmax j k).1 - 1, by
              have := (iterSrcIdx kmax j k).2; omega⟩)) +
        (ode.tend * CQ) * dt ^ min (3 + k.1) (2 * (M + 1)) := by
    intro n hn1 hnN k hk1
    dsimp only [eps]
    rw [trajBlockError_apply, blockError_apply]
    refine (pi_norm_le_iff_of_nonneg (by
      have h1 : 0 ≤ ∑ j ∈ Finset.range n,
          (eps (n - j) (iterSrcIdx kmax j k) +
            eps (n - j) ⟨(iterSrcIdx kmax j k).1 - 1, by
              have := (iterSrcIdx kmax j k).2; omega⟩) :=
        Finset.sum_nonneg fun j _ ↦ add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _)
          (trajBlockError_nonneg _ _ _ _ _ _ _ _)
      positivity)).2 fun l ↦ ?_
    rw [Real.norm_eq_abs]
    have htel := telescope_along_matASrcIdx
      (fun m ↦ solVec sol m - exactVec T kmax dt ode.w0 w m) hZ0 n k l
    rw [htel]
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j hj ↦ by
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hnj_eq : (n - 1 - j) + 1 = n - j := by omega
        have hrj1 : 1 ≤ (iterSrcIdx kmax j k).1 := by
          rw [iterSrcIdx_val_of_ne_zero j (by omega)]; omega
        have hs := hcorr (n - 1 - j) (by omega) (iterSrcIdx kmax j k) hrj1
          (if j = 0 then l else Fin.last M)
        dsimp only [dt] at hs
        rw [hnj_eq] at hs
        exact hs)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have hq_term : (n : ℝ) * (CQ * dt ^ (2 * (M + 1) + 1)) ≤
        (ode.tend * CQ) * dt ^ min (3 + k.1) (2 * (M + 1)) := by
      have hn_le : (n : ℝ) ≤ (N : ℝ) := (Nat.cast_le (α := ℝ)).mpr hnN
      have h1 : (n : ℝ) * (CQ * dt ^ (2 * (M + 1) + 1)) ≤ (ode.tend * CQ) * dt ^ (2 * (M + 1)) :=
        (mul_le_mul_of_nonneg_right hn_le (by positivity)).trans_eq
          (by rw [pow_succ _ (2 * (M + 1)), ← hNdt]; ring)
      have hpow : dt ^ (2 * (M + 1)) ≤ dt ^ min (3 + k.1) (2 * (M + 1)) :=
        pow_le_pow_of_le_one hdt_pos.le hdt_le_one (min_le_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    linarith
  refine ⟨heps0, heps_zero_blk, ?_, ?_⟩
  · intro n hn1 hnN k hk1 hk_lt
    have hmaster := hrow_master hn1 hnN hk1
    rw [sum_range_eq_add_Ico hn1, mul_add] at hmaster
    have hj0 : eps (n - 0) (iterSrcIdx kmax 0 k) +
        eps (n - 0) ⟨(iterSrcIdx kmax 0 k).1 - 1, by omega⟩ =
        eps n k + eps n ⟨k.1 - 1, by omega⟩ := by simp
    rw [hj0] at hmaster
    let Sk := Finset.univ.filter (fun h : Fin (kmax + 1) ↦ k.1 ≤ h.1)
    have htail : ∑ j ∈ Finset.Ico 1 n,
        (eps (n - j) (iterSrcIdx kmax j k) +
          eps (n - j) ⟨(iterSrcIdx kmax j k).1 - 1, by
            have := (iterSrcIdx kmax j k).2; omega⟩) ≤
        ∑ j ∈ Finset.Ico 1 n, ∑ h ∈ Sk, eps (n - j) h :=
      Finset.sum_le_sum fun j hj ↦ by
        have := (Finset.mem_Ico.mp hj).1
        have hval := iterSrcIdx_val_of_ne_zero (kmax := kmax) j (by omega : k.1 ≠ 0)
        let a := iterSrcIdx kmax j k
        let b : Fin (kmax + 1) := ⟨a.1 - 1, by have := a.2; omega⟩
        have hne : a ≠ b := fun heq ↦ by
          have hv := congr_arg Fin.val heq; dsimp only [a, b] at hv; omega
        rw [← Finset.sum_pair hne]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_)
          (fun h _ _ ↦ trajBlockError_nonneg _ _ _ _ _ _ _ h)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hh with rfl | rfl <;> dsimp only [a, b] <;> omega
    have h0a : 0 ≤ eps n k + eps n ⟨k.1 - 1, by omega⟩ :=
      add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _) (trajBlockError_nonneg _ _ _ _ _ _ _ _)
    have h0b : 0 ≤ ∑ j ∈ Finset.Ico 1 n, ∑ h ∈ Sk, eps (n - j) h :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ trajBlockError_nonneg _ _ _ _ _ _ _ _
    linarith [mul_le_mul_of_nonneg_left htail (mul_nonneg hKflux.le hdt_pos.le),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKf_le hdt_pos.le) h0a,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKf_le hdt_pos.le) h0b,
      mul_le_mul_of_nonneg_right hCQ_le (by positivity : 0 ≤ dt ^ min (3 + k.1) (2 * (M + 1)))]
  · intro _ n hn1 hnN
    have hlast_val : (Fin.last kmax).1 = kmax := Fin.val_last kmax
    have hmaster := hrow_master hn1 hnN (k := Fin.last kmax) (by omega)
    have hsum_eq : ∑ j ∈ Finset.range n,
        (eps (n - j) (iterSrcIdx kmax j (Fin.last kmax)) +
          eps (n - j) ⟨(iterSrcIdx kmax j (Fin.last kmax)).1 - 1, by
            have := (iterSrcIdx kmax j (Fin.last kmax)).2; omega⟩) =
        ∑ j ∈ Finset.range n, (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hiter_val : (iterSrcIdx kmax j (Fin.last kmax)).1 = kmax := by
          rw [iterSrcIdx_val_of_ne_zero j (by rw [hlast_val]; omega), hlast_val]; omega
        have hiter : iterSrcIdx kmax j (Fin.last kmax) = Fin.last kmax :=
          Fin.ext (hiter_val.trans hlast_val.symm)
        have hprev : (⟨(iterSrcIdx kmax j (Fin.last kmax)).1 - 1,
            by have := (iterSrcIdx kmax j (Fin.last kmax)).2; omega⟩ : Fin (kmax + 1)) =
            ⟨kmax - 1, by omega⟩ := Fin.ext (by simp [hiter_val])
        have h1 : eps (n - j) (iterSrcIdx kmax j (Fin.last kmax)) =
            eps (n - j) (Fin.last kmax) := congr_arg (eps (n - j)) hiter
        have h2 : eps (n - j) ⟨(iterSrcIdx kmax j (Fin.last kmax)).1 - 1,
            by have := (iterSrcIdx kmax j (Fin.last kmax)).2; omega⟩ =
            eps (n - j) ⟨kmax - 1, by omega⟩ := congr_arg (eps (n - j)) hprev
        rw [h1, h2, add_comm]
    rw [hsum_eq, hlast_val] at hmaster
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n,
        (eps (n - j) ⟨kmax - 1, by omega⟩ + eps (n - j) (Fin.last kmax)) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (trajBlockError_nonneg _ _ _ _ _ _ _ _)
        (trajBlockError_nonneg _ _ _ _ _ _ _ _)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKf_le hdt_pos.le) hsum_nn,
      mul_le_mul_of_nonneg_right hCQ_le (by positivity : 0 ≤ dt ^ min (3 + kmax) (2 * (M + 1)))]

/-- Sweep-wise high-order convergence of Algorithm 2 (`sec_results_modifications.tex:8, 33, 237,
244`): under `IsSmoothLipschitz` and `(M + 1)`-stage equidistant Hermite–Birkhoff collocation
(`q = 2 * (M + 1)`, `1 ≤ M`, `1 ≤ kmax`), Algorithm 2 converges with order `O(Δt^{\min(3 + k, q)})`
for `k < kmax` (starting at `O(Δt^3)` for predictor `k = 0`) and `O(Δt^{\min(2 + kmax, q)})` at the
final correction sweep `k = kmax`. -/
theorem exists_modHBPC_highOrder_convergence (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M kmax : ℕ} (hM : 1 ≤ M) (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ} {sol : ℕ → Fin (kmax + 1) → Fin (M + 1) → ℝ},
        0 < N → stepSize ode.tend N ≤ dt₀ →
        IsModHBPCTrajectory ode T kmax hkmax (stepSize ode.tend N) sol →
        let dt := stepSize ode.tend N
        let eps := trajBlockError T kmax dt ode.w0 w sol
        (∀ n ≤ N, ∀ k : Fin (kmax + 1), k.1 < kmax →
          eps n k ≤ C * dt ^ min (3 + k.1) (2 * (M + 1))) ∧
        (∀ n ≤ N,
          eps n (Fin.last kmax) ≤ C * dt ^ min (2 + kmax) (2 * (M + 1))) := by
  intro T
  obtain ⟨C₀, dt₀, hC₀, hdt₀, hrec⟩ :=
    exists_modHBPC_blockError_recurrence ode htend hreg hM hkmax hw
  obtain ⟨C', dt₁, hC', hdt₁, hdt₁_le, hhigh⟩ :=
    highOrder_of_blockError_recurrence (kmax := kmax) (p₀ := 3) (q := 2 * (M + 1))
      (by omega) htend hC₀ hdt₀
  refine ⟨C', dt₁, hC', hdt₁, fun {N sol} hN hdt_le hsol ↦ ?_⟩
  rcases hrec hN (hdt_le.trans hdt₁_le) hsol with ⟨he0, he_zero, he_mid, he_last⟩
  rcases hhigh hN hdt_le (fun n _ k ↦ trajBlockError_nonneg _ _ _ _ _ _ n k)
    he0 he_zero he_mid he_last with ⟨hm, hl⟩
  exact ⟨hm, hl hkmax⟩

/-- Order-gain and final-sweep saturation in Algorithm 2 (`sec_results_modifications.tex:8, 237`):
the final sweep exponent `min (2 + kmax) q` equals `min (3 + (kmax - 1)) q` (`1 ≤ kmax`), reaching
full collocation order `q` whenever `kmax ≥ q - 2` (one fewer sweep than Algorithm 1). -/
theorem mod_last_sweep_order_eq_prev {kmax : ℕ} (hkmax : 1 ≤ kmax) (q : ℕ) :
    min (2 + kmax) q = min (3 + (kmax - 1)) q ∧
      (q - 2 ≤ kmax → min (2 + kmax) q = q) :=
  ⟨by congr 1; omega, fun h ↦ Nat.min_eq_right (by omega)⟩

/-- Endpoint error reduction for `modApprox` at `t = ode.tend` (`0 < N`, `1 ≤ M`, `1 ≤ kmax`). -/
theorem abs_modApprox_sub_le_blockError (ode : SplitODE ℝ) {M kmax : ℕ} (hM : 1 ≤ M)
    (hkmax : 1 ≤ kmax) {L_I L_dI : ℝ≥0} (hI : LipschitzWith L_I ode.phiI)
    (hdI : LipschitzWith L_dI ode.dPhii) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N)
    (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ)
    (hT : (TwoDerivativeButcherTableau.hermiteBirkhoff
      (Quadrature.equidistantUnitNodes M)).IsInUnitInterval)
    (w : ℝ → ℝ) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    let dt := stepSize ode.tend N
    |modApprox ode T dt hI hdI hθ hdt hT hkmax N - w ode.tend| ≤
      trajBlockError T kmax dt ode.w0 w (modTraj ode T dt hI hdI hθ hdt hT hkmax) N
        (Fin.last kmax) := by
  intro T dt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hlast : T.nodes (Fin.last M) = 1 :=
    (TwoDerivativeButcherTableau.hermiteBirkhoff_nodes_apply _ _).trans
      (Quadrature.equidistantUnitNodes_last (by omega))
  have htime : timeNode dt m + T.nodes (Fin.last M) * dt = ode.tend := by
    rw [hlast, one_mul, timeNode_apply]; dsimp only [dt]; rw [stepSize_apply]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc (m : ℝ) * (ode.tend / ((m + 1 : ℕ) : ℝ)) + ode.tend / ((m + 1 : ℕ) : ℝ)
        = ((m + 1 : ℕ) : ℝ) * (ode.tend / ((m + 1 : ℕ) : ℝ)) := by push_cast; ring
      _ = ode.tend := mul_div_cancel₀ _ hne
  have hentry :
      (solVec (modTraj ode T dt hI hdI hθ hdt hT hkmax) (m + 1) -
          exactVec T kmax dt ode.w0 w (m + 1)) (Fin.last kmax, Fin.last M) =
        modApprox ode T dt hI hdI hθ hdt hT hkmax (m + 1) - w ode.tend := by
    rw [Pi.sub_apply, solVec_apply, modApprox_def, exactVec_succ, htime]
  rw [trajBlockError_apply, ← hentry]
  exact abs_le_blockError _ (Fin.last kmax) (Fin.last M)

/-- Endpoint high-order global error bound for Algorithm 2 (`modApprox`) at `t = T_end`:
`|modApprox ... N - w T_end| ≤ C * Δt^{\min(2 + kmax, 2(M + 1))}`. -/
theorem modApprox_highOrder_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {M kmax : ℕ} (hM : 1 ≤ M) (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ)
          (hT : T.IsInUnitInterval),
          |modApprox ode T (stepSize ode.tend N) hI hdI hθ hdt hT hkmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (2 + kmax) (2 * (M + 1)) := by
  intro T
  obtain ⟨C, dt₀, hC, hdt₀, hhigh⟩ :=
    exists_modHBPC_highOrder_convergence ode htend hreg hM hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI {θ} hθ hdt hT ↦ ?_⟩
  have htraj := isModHBPCTrajectory_modTraj ode T (stepSize ode.tend N) hI hdI hθ hdt hT hkmax
  exact (abs_modApprox_sub_le_blockError ode hM hkmax hI hdI hθ hN hdt hT w).trans
    ((hhigh hN hle htraj).2 N le_rfl)

/-- Algorithm 2 endpoint error bound specialized to `hbTableau4` (`q = 4`,
`\eqref{eq:butcher4}`). -/
theorem modApprox_hbTableau4_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {kmax : ℕ} (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ)
          (hT : hbTableau4.IsInUnitInterval),
          |modApprox ode hbTableau4 (stepSize ode.tend N) hI hdI hθ hdt hT hkmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (2 + kmax) 4 := by
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    modApprox_highOrder_error ode htend hreg (le_rfl : 1 ≤ 1) hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI {θ} hθ hdt hT ↦ ?_⟩
  revert hT; rw [hbTableau4_eq_hermiteBirkhoff]; intro hT
  simpa using hbnd hN hle hI hdI hθ hdt hT

/-- Algorithm 2 endpoint error bound specialized to `hbTableau6` (`q = 6`,
`\eqref{eq:butcher6}`). -/
theorem modApprox_hbTableau6_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {kmax : ℕ} (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ)
          (hT : hbTableau6.IsInUnitInterval),
          |modApprox ode hbTableau6 (stepSize ode.tend N) hI hdI hθ hdt hT hkmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (2 + kmax) 6 := by
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    modApprox_highOrder_error ode htend hreg (by omega : 1 ≤ 2) hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI {θ} hθ hdt hT ↦ ?_⟩
  revert hT; rw [hbTableau6_eq_hermiteBirkhoff]; intro hT
  simpa using hbnd hN hle hI hdI hθ hdt hT

/-- Algorithm 2 endpoint error bound specialized to `hbTableau8` (`q = 8`,
`\eqref{eq:butcher8}`). -/
theorem modApprox_hbTableau8_error (ode : SplitODE ℝ) {L_I L_E L_dI L_dE : ℝ≥0}
    (htend : 0 < ode.tend) (hreg : IsSmoothLipschitz ode L_I L_E L_dI L_dE)
    {kmax : ℕ} (hkmax : 1 ≤ kmax) {w : ℝ → ℝ} (hw : IsSplitODESolution ode w) :
    ∃ C dt₀ : ℝ, 0 < C ∧ 0 < dt₀ ∧
      ∀ {N : ℕ}, 0 < N → stepSize ode.tend N ≤ dt₀ →
        ∀ (hI : LipschitzWith L_I ode.phiI) (hdI : LipschitzWith L_dI ode.dPhii)
          {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
          (hdt : |stepSize ode.tend N| * ↑L_I + |stepSize ode.tend N| ^ 2 / 2 * ↑L_dI ≤ θ)
          (hT : hbTableau8.IsInUnitInterval),
          |modApprox ode hbTableau8 (stepSize ode.tend N) hI hdI hθ hdt hT hkmax N - w ode.tend| ≤
            C * (stepSize ode.tend N) ^ min (2 + kmax) 8 := by
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    modApprox_highOrder_error ode htend hreg (by omega : 1 ≤ 3) hkmax hw
  refine ⟨C, dt₀, hC, hdt₀, fun {N} hN hle hI hdI {θ} hθ hdt hT ↦ ?_⟩
  revert hT; rw [hbTableau8_eq_hermiteBirkhoff]; intro hT
  simpa using hbnd hN hle hI hdI hθ hdt hT

/-- Closed non-vacuity and 6th-order convergence witness for Algorithm 2 (`\methodt{6, 4}`) on the
genuine nonlinear split ODE `sinCosSplitODE` (`w' = sin(w) + cos(w)`): achieves full `O(Δt^6)`
accuracy at **`kmax = 4`** (one fewer correction sweep than `kmax = 5` in Algorithm 1). -/
theorem sinCosSplitODE_modApprox_hbTableau6_sixth_order :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < N₀ ∧
      ∃ w : ℝ → ℝ, IsSplitODESolution sinCosSplitODE w ∧
        ∀ N : ℕ, N₀ ≤ N →
          ∃ (hI : LipschitzWith 1 sinCosSplitODE.phiI)
            (hdI : LipschitzWith 2 sinCosSplitODE.dPhii)
            (hdt : |stepSize sinCosSplitODE.tend N| * ↑(1 : ℝ≥0) +
              |stepSize sinCosSplitODE.tend N| ^ 2 / 2 * ↑(2 : ℝ≥0) ≤ (1 / 2 : ℝ)),
            |modApprox sinCosSplitODE hbTableau6 (stepSize sinCosSplitODE.tend N)
                hI hdI ⟨by norm_num, by norm_num⟩ hdt hbTableau6_isInUnitInterval
                (by omega : 1 ≤ 4) N - w 1| ≤
              C * (stepSize sinCosSplitODE.tend N) ^ 6 := by
  have hreg := isSmoothLipschitz_sinCosSplitODE
  have hw := isSplitODESolution_exactSol sinCosSplitODE lipschitzWith_sinCosSplitODE_phi
  have htend_pos : 0 < sinCosSplitODE.tend := by simp
  obtain ⟨C, dt₀, hC, hdt₀, hbnd⟩ :=
    modApprox_hbTableau6_error sinCosSplitODE htend_pos hreg (kmax := 4) (by omega) hw
  let δ : ℝ := min dt₀ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hdt₀ (by positivity)
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (1 / δ)
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hzero : N₀ = 0 := by omega
    subst hzero; linarith [one_div_pos.mpr hδ_pos, (by simpa using hN₀_gt : (1 / δ : ℝ) < 0)]
  refine ⟨C, N₀, hC, hN₀_pos, sinCosSplitODE.exactSol lipschitzWith_sinCosSplitODE_phi, hw,
    fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀_pos hN
  have hdt_pos : 0 < stepSize sinCosSplitODE.tend N := stepSize_pos htend_pos hN_pos
  have hdt_le_δ : stepSize sinCosSplitODE.tend N ≤ δ := by
    rw [sinCosSplitODE_tend, stepSize_apply, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have h2 := mul_le_mul_of_nonneg_right (hN₀_gt.le.trans (Nat.cast_le.mpr hN)) hδ_pos.le
    rw [one_div_mul_cancel hδ_pos.ne'] at h2; linarith
  have hdt_le_quarter : stepSize sinCosSplitODE.tend N ≤ 1 / 4 := hdt_le_δ.trans (min_le_right _ _)
  have hdt_contr : |stepSize sinCosSplitODE.tend N| * ↑(1 : ℝ≥0) +
      |stepSize sinCosSplitODE.tend N| ^ 2 / 2 * ↑(2 : ℝ≥0) ≤ (1 / 2 : ℝ) := by
    rw [abs_of_pos hdt_pos, NNReal.coe_one, NNReal.coe_two]; nlinarith
  rcases isSmoothLipschitz_iff.mp hreg with ⟨_, _, hI, _, hdI, _⟩
  exact ⟨hI, hdI, hdt_contr, by
    simpa [sinCosSplitODE_tend] using hbnd hN_pos (hdt_le_δ.trans (min_le_left _ _)) hI hdI
      ⟨by norm_num, by norm_num⟩ hdt_contr hbTableau6_isInUnitInterval⟩

end ModConvergence

end Papers.arxiv_2101_07846

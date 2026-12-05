module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Miyatake, Tomohiro Sogabe, "Adaptive
   projected SOR algorithms for nonnegative quadratic programming", arXiv:2112.05311,
   https://arxiv.org/abs/2112.05311. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05311.Convergence

/-!
# Safeguards and Convergence for Algorithms 3, 4, and 5 (Wolfe, Averaging, Pseudo-Regularization)

Theoretical guarantees for the concrete adaptive PSOR algorithms in Sections 3.2 and 3.3 of
Yuto Miyatake and Tomohiro Sogabe, *"Adaptive projected SOR algorithms for nonnegative quadratic
programming"* (`arXiv:2112.05311`, 2021):

1. **Algorithm 3: Wolfe-condition APSOR**: parameter validity of
   `defaultWolfeParams`, step-size relation `wolfeApsorH_pos_and_eq`, safeguard enclosure
   (`wolfeApsorOmega_mem_Icc`, `wolfeApsorOmega_mem_Ioo`), uniform dissipation
   (`wolfeApsorIter_dissipation`), and global convergence for both SPD and feasible SPSD problems
   (`wolfeApsorIter_tendsto_of_posDef`, `wolfeApsorIter_tendsto_of_posSemidef`).
2. **Algorithm 4: Log-decrement averaging, trigger, and freezing**:
   guarded log-decrement threshold equivalences (`alg4Decrement_lt_iff`,
   `alg4Decrement_lt_neg_two_iff`, `alg4WarmupCond_iff`), guarded telescoping identity and bounds
   (`alg4MeanSlope_eq_sum`, `alg4MeanSlope_mem_Icc`, `alg4MeanSlope_lt_iff`), non-clamped moving
   averages (`alg4MeanOmega_eq_sum_Ico`, `alg4MeanH_eq_sum_Ico`, `alg4MeanOmega_mem_Icc`,
   `alg4MeanOmega_mem_Ioo`, `alg4MeanH_mem_Icc`, `alg4MeanH_pos`), frozen schedule enclosures
   (`alg4FreezeSchedule_mem_Icc`, `alg4FreezeSchedule_mem_Ioo`), causal prefix agreement for
   `alg4TriggeredIter` (`alg4TriggerCond_bounds`, `alg4TriggeredOmega_mem_Icc`,
   `alg4TriggeredOmega_mem_Ioo`, `alg4TriggeredIter_prefix_eq`), and global convergence of both
   arbitrary-horizon (`m + 1 ≤ kFreeze`) frozen trajectories and the triggered Algorithm 4
   trajectory for SPD and feasible SPSD problems (`alg4_tendsto_of_posDef`,
   `alg4_tendsto_of_posSemidef`, `alg4_wolfe_tendsto_of_posDef`,
   `alg4_wolfe_tendsto_of_posSemidef`, `alg4_triggered_tendsto_of_posDef`,
   `alg4_triggered_tendsto_of_posSemidef`, `alg4_triggered_wolfe_tendsto_of_posDef`,
   `alg4_triggered_wolfe_tendsto_of_posSemidef`).
3. **Algorithm 5: Pseudo-regularization (`A + σ • 1`)**: strict positive
   definiteness of `shiftedMatrix A σ` (`posDef_shiftedMatrix`, `posDef_shiftedMatrix_minDiag`),
   Stage-1 convergence (`alg5Iter_stage1_tendsto`), Stage-2 convergence
   (`alg5Iter_tendsto_of_posDef`, `alg5Iter_tendsto_of_posSemidef`), and two-stage
   Wolfe-instantiated convergence (`alg5_wolfe_tendsto_of_posDef`,
   `alg5_wolfe_tendsto_of_posSemidef`).

## Source correspondence

`draft_nqp.tex` (`arXiv:2112.05311`):

- Section 3.2, `\label{algo:asor2}`: `defaultWolfeParams_valid`, `wolfeApsorH_pos_and_eq`,
  `wolfeApsorOmega_mem_Icc`, `wolfeApsorOmega_mem_Ioo`, `wolfeApsorIter_dissipation`,
  `wolfeApsorIter_tendsto_of_posDef`, `wolfeApsorIter_tendsto_of_posSemidef`.
- Section 3.3, `\label{algo:asor3}`: `alg4Decrement_lt_iff`, `alg4Decrement_lt_neg_two_iff`,
  `alg4WarmupCond_iff`, `alg4MeanSlope_eq_sum`, `alg4MeanSlope_mem_Icc`, `alg4MeanSlope_lt_iff`,
  `alg4MeanOmega_eq_sum_Ico`, `alg4MeanH_eq_sum_Ico`, `alg4MeanOmega_mem_Icc`,
  `alg4MeanOmega_mem_Ioo`, `alg4MeanH_mem_Icc`, `alg4MeanH_pos`, `alg4FreezeSchedule_mem_Icc`,
  `alg4FreezeSchedule_mem_Ioo`, `alg4TriggerCond_bounds`, `alg4TriggeredOmega_mem_Icc`,
  `alg4TriggeredOmega_mem_Ioo`, `alg4TriggeredIter_prefix_eq`, `alg4_tendsto_of_posDef`,
  `alg4_tendsto_of_posSemidef`, `alg4_wolfe_tendsto_of_posDef`,
  `alg4_wolfe_tendsto_of_posSemidef`, `alg4_triggered_tendsto_of_posDef`,
  `alg4_triggered_tendsto_of_posSemidef`, `alg4_triggered_wolfe_tendsto_of_posDef`,
  `alg4_triggered_wolfe_tendsto_of_posSemidef`.
- Section 3.3, `\label{algo:asor4}`: `posDef_shiftedMatrix`, `posDef_shiftedMatrix_minDiag`,
  `alg5Iter_stage1_tendsto`, `alg5Iter_tendsto_of_posDef`, `alg5Iter_tendsto_of_posSemidef`,
  `alg5_wolfe_tendsto_of_posDef`, `alg5_wolfe_tendsto_of_posSemidef`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05311

open Filter Matrix Set
open scoped BigOperators Topology

/-! ### Algorithm 3: Wolfe-Condition APSOR Safeguards and Convergence -/

section Algorithm3

/-- The default parameter tuple `defaultWolfeParams = (0.89, 0.95, 1.15, 1.4, 0.85)` satisfies
all strict ordering constraints required by Algorithm 3:
`0 < c₁ < c₂ < 1`, `1 < lam₁ < lam₂`, and `0 < rho < 1`. -/
theorem defaultWolfeParams_valid :
    let (c₁, c₂, lam₁, lam₂, rho) := defaultWolfeParams
    0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧ 1 < lam₁ ∧ lam₁ < lam₂ ∧ 0 < rho ∧ rho < 1 := by
  rw [defaultWolfeParams_def]
  norm_num

/-- Global safeguard enclosure for `wolfeApsorOmega`: for every choice of parameters and iterate
index `k`, `wolfeApsorOmega A b ε_ω M_ω ... k` lies in `[min ε_ω 1, max M_ω 1]`. -/
theorem wolfeApsorOmega_mem_Icc {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ε_ω M_ω c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    min ε_ω 1 ≤ wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k ∧
      wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k ≤ max M_ω 1 := by
  cases k with
  | zero =>
    rw [wolfeApsorOmega_def, wolfeApsorState_zero]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  | succ k =>
    rw [wolfeApsorOmega_def, wolfeApsorState_succ]
    dsimp only
    rw [wolfeSafeguard_def]
    dsimp only
    split_ifs with h
    · exact ⟨(min_le_left _ _).trans h.1.le, h.2.le.trans (le_max_left _ _)⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- Strict open-interval enclosure for `wolfeApsorOmega` when `ε_ω < 1 < M_ω`. -/
theorem wolfeApsorOmega_mem_Ioo {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) {ε_ω M_ω : ℝ} (hε1 : ε_ω < 1) (h1M : 1 < M_ω)
    (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    ε_ω < wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k ∧
      wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k < M_ω := by
  cases k with
  | zero =>
    rw [wolfeApsorOmega_def, wolfeApsorState_zero]
    exact ⟨hε1, h1M⟩
  | succ k =>
    rw [wolfeApsorOmega_def, wolfeApsorState_succ]
    dsimp only
    rw [wolfeSafeguard_def]
    dsimp only
    split_ifs with h
    · exact h
    · exact ⟨hε1, h1M⟩

/-- The safeguarded step size `wolfeApsorH` is strictly positive and satisfies the exact inverse
relation `h^(k) = 2 * ω^(k) / (2 - ω^(k))` whenever `0 < ε_ω` and `M_ω < 2`. -/
theorem wolfeApsorH_pos_and_eq {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    0 < wolfeApsorH A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k ∧
      wolfeApsorH A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k =
        2 * wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k /
          (2 - wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k) := by
  cases k with
  | zero =>
    rw [wolfeApsorH_def, wolfeApsorOmega_def, wolfeApsorState_zero]
    norm_num
  | succ k =>
    rw [wolfeApsorH_def, wolfeApsorOmega_def, wolfeApsorState_succ]
    dsimp only
    rw [wolfeSafeguard_def]
    dsimp only
    set st := wolfeApsorState A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k
    set xNext := psorStep A b st.2.2 st.1
    set hRaw := wolfeRawNextH A b c₁ c₂ lam₁ lam₂ rho st.2.1 st.1 xNext
    set ωRaw := 2 * hRaw / (2 + hRaw)
    by_cases h : ε_ω < ωRaw ∧ ωRaw < M_ω
    · simp only [h]
      have hω0 : 0 < ωRaw := hε.trans h.1
      have hω2 : ωRaw < 2 := h.2.trans hM
      have h2h_ne : 2 + hRaw ≠ 0 := by
        intro h0
        have hω0' : ωRaw = 0 := by simp [ωRaw, h0]
        linarith
      have h_rel : 2 * ωRaw / (2 - ωRaw) = hRaw := by
        dsimp only [ωRaw]
        field_simp [h2h_ne, (sub_pos.mpr hω2).ne']
        ring
      have hh_pos : 0 < hRaw := by
        rw [← h_rel]
        exact div_pos (by linarith) (sub_pos.mpr hω2)
      exact ⟨hh_pos, h_rel.symm⟩
    · simp only [h, ↓reduceIte]
      norm_num

/-- Uniform energy dissipation for Algorithm 3 (`wolfeApsorIter`) whenever `0 < ε_ω`, `M_ω < 2`,
and `A` is symmetric with positive diagonal entries. -/
theorem wolfeApsorIter_dissipation {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hdiag : ∀ i, 0 < A i i)
    (b : ι → ℝ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) (k : ℕ) (hk : 0 < k ∨ ∀ i, 0 ≤ x₀ i) :
    let M_h : ℝ := 2 * max M_ω 1 / (2 - max M_ω 1)
    let γ_tilde : ℝ := (1 / M_h) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)
    let x := wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀
    nqpObj A b (x (k + 1)) - nqpObj A b (x k) ≤
      -γ_tilde * ∑ i : ι, (x (k + 1) i - x k i) ^ 2 := by
  dsimp only
  let ω := wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀
  have hω_mem : ∀ n, min ε_ω 1 ≤ ω n ∧ ω n ≤ max M_ω 1 := fun n ↦
    wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ n
  have hω_02 : ∀ n, 0 < ω n ∧ ω n < 2 := fun n ↦
    ⟨lt_of_lt_of_le (lt_min hε one_pos) (hω_mem n).1,
      lt_of_le_of_lt (hω_mem n).2 (max_lt hM one_lt_two)⟩
  have hM_lt2 : max M_ω 1 < 2 := max_lt hM one_lt_two
  have hM_bound : ∀ n, 2 * ω n / (2 - ω n) ≤ 2 * max M_ω 1 / (2 - max M_ω 1) := fun n ↦ by
    have h2ω : 0 < 2 - ω n := by linarith [(hω_02 n).2]
    have h2M : 0 < 2 - max M_ω 1 := by linarith
    rw [div_le_div_iff₀ h2ω h2M]
    nlinarith [(hω_mem n).2]
  have hbridge := lemma2_apsor_dissipation hA hdiag b hω_02 hM_bound x₀ k hk
  simpa [ω, wolfeApsorIter_eq_apsorIter] using hbridge

/-- **Algorithm 3 global convergence for SPD problems**: when `A` is symmetric positive definite,
`0 < ε_ω`, and `M_ω < 2`, `wolfeApsorIter` converges from any `x₀` to the unique optimal solution
of `(P1)`. -/
theorem wolfeApsorIter_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) Filter.atTop
        (𝓝 xStar) := by
  have heq : wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ =
      apsorIter A b (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ :=
    funext (wolfeApsorIter_eq_apsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀)
  rw [heq]
  exact apsorIter_tendsto_of_posDef hA b (lt_min hε one_pos) (max_lt hM one_lt_two)
    (fun k ↦ wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k) x₀

/-- **Algorithm 3 convergence for feasible SPSD problems**: when `A` is symmetric positive
semidefinite with positive diagonal entries, the optimal set of `(P1)` is nonempty, `0 < ε_ω`, and
`M_ω < 2`, `wolfeApsorIter` converges from any `x₀` to an optimal solution of `(P1)`. -/
theorem wolfeApsorIter_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2) (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) Filter.atTop
        (𝓝 xLim) := by
  have heq : wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ =
      apsorIter A b (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ :=
    funext (wolfeApsorIter_eq_apsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀)
  rw [heq]
  exact apsorIter_tendsto_of_posSemidef hA hdiag b hXne (lt_min hε one_pos)
    (max_lt hM one_lt_two)
    (fun k ↦ wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ k) x₀

end Algorithm3

/-! ### Algorithm 4: Log-Decrement Averaging, Trigger, and Parameter Freezing -/

section Algorithm4

/-- Guarded log-decrement threshold equivalence: when consecutive iterates are distinct
(`x k ≠ x (k - 1)`, which entails `1 ≤ k` and positivity of `‖x k - x (k - 1)‖₂`),
`alg4Decrement x k < t ↔ ‖WithLp.toLp 2 (x k - x (k - 1))‖ < 10 ^ t`. -/
theorem alg4Decrement_lt_iff {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) {k : ℕ}
    (hneq : x k ≠ x (k - 1)) (t : ℝ) :
    alg4Decrement x k < t ↔ ‖WithLp.toLp 2 (x k - x (k - 1))‖ < (10 : ℝ) ^ t := by
  have hpos : 0 < ‖WithLp.toLp 2 (x k - x (k - 1))‖ :=
    norm_pos_iff.mpr fun h ↦ hneq (sub_eq_zero.mp (congrArg WithLp.ofLp h))
  rw [alg4Decrement_def]
  exact Real.logb_lt_iff_lt_rpow (by norm_num) hpos

/-- Warmup threshold equivalence for Algorithm 4 (`draft_nqp.tex:698`): when `x k ≠ x (k - 1)`,
`alg4Decrement x k < -2 ↔ ‖WithLp.toLp 2 (x k - x (k - 1))‖ < 1 / 100`. -/
theorem alg4Decrement_lt_neg_two_iff {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) {k : ℕ}
    (hneq : x k ≠ x (k - 1)) :
    alg4Decrement x k < -2 ↔ ‖WithLp.toLp 2 (x k - x (k - 1))‖ < (1 / 100 : ℝ) := by
  have heq : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by norm_num
  simpa [heq] using alg4Decrement_lt_iff x hneq (-2)

/-- Equivalent geometric characterization of `alg4WarmupCond`. -/
theorem alg4WarmupCond_iff {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) (l : ℕ) :
    alg4WarmupCond x l ↔
      1 ≤ l ∧ x l ≠ x (l - 1) ∧ ‖WithLp.toLp 2 (x l - x (l - 1))‖ < (1 / 100 : ℝ) := by
  rw [alg4WarmupCond_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hneq, hlt⟩ ↦ ?_, fun ⟨hneq, hlt⟩ ↦ ?_⟩
  · exact ⟨hneq, (alg4Decrement_lt_neg_two_iff x hneq).mp hlt⟩
  · exact ⟨hneq, (alg4Decrement_lt_neg_two_iff x hneq).mpr hlt⟩

private lemma sum_Ioc_eq_sum_range_sub (f : ℕ → ℝ) {m k : ℕ} (hm_le : m ≤ k) :
    ∑ i ∈ Finset.Ioc (k - m) k, f i = ∑ j ∈ Finset.range m, f (k - j) := by
  have hIoc : Finset.Ioc (k - m) k = Finset.Ico (k - m + 1) (k + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hIoc, Finset.sum_Ico_eq_sum_range]
  have hcard : k + 1 - (k - m + 1) = m := by omega
  rw [hcard, ← Finset.sum_range_reflect (fun j ↦ f (k - m + 1 + j)) m]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  congr 1
  omega

/-- Guarded telescoping identity of Section 3.3: for `0 < m` and `m + 1 ≤ k` (ensuring `1 ≤ k - m`
and avoiding `1 / 0` or `ℕ` subtraction clamping at `0`), `(m : ℝ) * alg4MeanSlope x m k` equals
`alg4Decrement x k - alg4Decrement x (k - m)`, and `alg4MeanSlope x m k` equals both the exact
half-open interval average `(1 / m) ∑ i ∈ Ioc (k - m) k, alg4Slope x i` and the descending
sum `(1 / m) ∑ j ∈ range m, alg4Slope x (k - j)`. -/
theorem alg4MeanSlope_eq_sum {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) {m k : ℕ}
    (hm : 0 < m) (hmk : m + 1 ≤ k) :
    (m : ℝ) * alg4MeanSlope x m k = alg4Decrement x k - alg4Decrement x (k - m) ∧
      alg4MeanSlope x m k = (1 / (m : ℝ)) * ∑ i ∈ Finset.Ioc (k - m) k, alg4Slope x i ∧
      alg4MeanSlope x m k = (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, alg4Slope x (k - j) := by
  have hm_le : m ≤ k := Nat.le_of_succ_le hmk
  have htele : ∑ j ∈ Finset.range m, alg4Slope x (k - j) =
      alg4Decrement x k - alg4Decrement x (k - m) := by
    have hsub : ∀ j ∈ Finset.range m,
        alg4Slope x (k - j) = alg4Decrement x (k - j) - alg4Decrement x (k - (j + 1)) :=
      fun j _ ↦ by rw [alg4Slope_def, Nat.sub_sub]
    rw [Finset.sum_congr rfl hsub, Finset.sum_range_sub' (fun j ↦ alg4Decrement x (k - j)) m,
      Nat.sub_zero]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [alg4MeanSlope_def, ← mul_assoc, mul_one_div_cancel hm_ne, one_mul]
  · rw [alg4MeanSlope_def, sum_Ioc_eq_sum_range_sub (alg4Slope x) hm_le, htele]
  · rw [alg4MeanSlope_def, htele]

/-- Moving-average enclosure for `alg4MeanSlope`: for `0 < m` and `m + 1 ≤ k`, if
`alg4Slope x i ∈ [a, b]` for all `i ∈ Ioc (k - m) k`, then `alg4MeanSlope x m k ∈ [a, b]`. -/
theorem alg4MeanSlope_mem_Icc {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) {m k : ℕ}
    (hm : 0 < m) (hmk : m + 1 ≤ k) {a b : ℝ}
    (hs : ∀ i ∈ Finset.Ioc (k - m) k, a ≤ alg4Slope x i ∧ alg4Slope x i ≤ b) :
    a ≤ alg4MeanSlope x m k ∧ alg4MeanSlope x m k ≤ b := by
  have hm_le : m ≤ k := Nat.le_of_succ_le hmk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : (Finset.Ioc (k - m) k).card = m := by rw [Nat.card_Ioc]; omega
  rw [(alg4MeanSlope_eq_sum x hm hmk).2.1, one_div, inv_mul_eq_div]
  have hlo : (m : ℝ) * a ≤ ∑ i ∈ Finset.Ioc (k - m) k, alg4Slope x i := by
    have hconst : (m : ℝ) * a = ∑ _ ∈ Finset.Ioc (k - m) k, a := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    exact Finset.sum_le_sum fun i hi ↦ (hs i hi).1
  have hhi : ∑ i ∈ Finset.Ioc (k - m) k, alg4Slope x i ≤ (m : ℝ) * b := by
    have hconst : (m : ℝ) * b = ∑ _ ∈ Finset.Ioc (k - m) k, b := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    exact Finset.sum_le_sum fun i hi ↦ (hs i hi).2
  exact ⟨(le_div_iff₀' hm_pos).mpr hlo, (div_le_iff₀' hm_pos).mpr hhi⟩

/-- Strict increase of the moving-average slope `alg4MeanSlope x m (k - 1) < alg4MeanSlope x m k`
is equivalent to `alg4Slope x (k - m) < alg4Slope x k` for `0 < m` and `m + 1 ≤ k`. -/
theorem alg4MeanSlope_lt_iff {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ) {m k : ℕ}
    (hm : 0 < m) (hmk : m + 1 ≤ k) :
    alg4MeanSlope x m (k - 1) < alg4MeanSlope x m k ↔
      alg4Slope x (k - m) < alg4Slope x k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1m : 0 < (1 / (m : ℝ)) := one_div_pos.mpr hm_pos
  have hsub_le : (k - 1) - m = k - m - 1 := by omega
  rw [alg4MeanSlope_def, alg4MeanSlope_def, mul_lt_mul_iff_right₀ h1m, alg4Slope_def,
    alg4Slope_def, hsub_le]
  constructor <;> intro h <;> linarith

private lemma sum_range_pred_eq_Ico (f : ℕ → ℝ) {m k : ℕ} (hmk : m + 1 ≤ k) :
    ∑ j ∈ Finset.range (m + 1), f (k - 1 - j) = ∑ i ∈ Finset.Ico (k - (m + 1)) k, f i := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hcard : k - (k - (m + 1)) = m + 1 := by omega
  rw [hcard, ← Finset.sum_range_reflect (fun j ↦ f (k - (m + 1) + j)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m + 1 := Finset.mem_range.mp hj
  congr 1
  omega

/-- Non-clamped half-open interval identity for `alg4MeanOmega` when `m + 1 ≤ k`. -/
theorem alg4MeanOmega_eq_sum_Ico (ω : ℕ → ℝ) {m k : ℕ} (hmk : m + 1 ≤ k) :
    alg4MeanOmega ω m k =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Ico (k - (m + 1)) k, ω i := by
  rw [alg4MeanOmega_def, sum_range_pred_eq_Ico ω hmk]

/-- Non-clamped half-open interval identity for `alg4MeanH` when `m + 1 ≤ k`. -/
theorem alg4MeanH_eq_sum_Ico (h : ℕ → ℝ) {m k : ℕ} (hmk : m + 1 ≤ k) :
    alg4MeanH h m k =
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ i ∈ Finset.Ico (k - (m + 1)) k, h i := by
  rw [alg4MeanH_def, sum_range_pred_eq_Ico h hmk]

/-- Moving average enclosure (`Icc`): when `m + 1 ≤ k` and `ω j ∈ [ε_ω, M_ω]` on the `(m + 1)`-
step window `[k - (m + 1), k)`, `alg4MeanOmega ω m k` lies in `[ε_ω, M_ω]`. -/
theorem alg4MeanOmega_mem_Icc {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} {m k : ℕ} (hmk : m + 1 ≤ k)
    (hω : ∀ j, k - (m + 1) ≤ j → j < k → ε_ω ≤ ω j ∧ ω j ≤ M_ω) :
    ε_ω ≤ alg4MeanOmega ω m k ∧ alg4MeanOmega ω m k ≤ M_ω := by
  have hden : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hcard : (Finset.Ico (k - (m + 1)) k).card = m + 1 := by rw [Nat.card_Ico]; omega
  rw [alg4MeanOmega_eq_sum_Ico ω hmk, one_div, inv_mul_eq_div]
  have hsum_lo : ((m + 1 : ℕ) : ℝ) * ε_ω ≤ ∑ i ∈ Finset.Ico (k - (m + 1)) k, ω i := by
    have hconst : ((m + 1 : ℕ) : ℝ) * ε_ω = ∑ _ ∈ Finset.Ico (k - (m + 1)) k, ε_ω := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    exact Finset.sum_le_sum fun j hj ↦
      (hω j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).1
  have hsum_hi : ∑ i ∈ Finset.Ico (k - (m + 1)) k, ω i ≤ ((m + 1 : ℕ) : ℝ) * M_ω := by
    have hconst : ((m + 1 : ℕ) : ℝ) * M_ω = ∑ _ ∈ Finset.Ico (k - (m + 1)) k, M_ω := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    exact Finset.sum_le_sum fun j hj ↦
      (hω j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2
  exact ⟨(le_div_iff₀' hden).mpr hsum_lo, (div_le_iff₀' hden).mpr hsum_hi⟩

/-- Strict moving average enclosure (`Ioo`): when `m + 1 ≤ k` and `ω j ∈ (ε_ω, M_ω)` on
`[k - (m + 1), k)`, `alg4MeanOmega ω m k ∈ (ε_ω, M_ω)`. -/
theorem alg4MeanOmega_mem_Ioo {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} {m k : ℕ} (hmk : m + 1 ≤ k)
    (hω : ∀ j, k - (m + 1) ≤ j → j < k → ε_ω < ω j ∧ ω j < M_ω) :
    ε_ω < alg4MeanOmega ω m k ∧ alg4MeanOmega ω m k < M_ω := by
  have hden : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hcard : (Finset.Ico (k - (m + 1)) k).card = m + 1 := by rw [Nat.card_Ico]; omega
  have hne : (Finset.Ico (k - (m + 1)) k).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  rw [alg4MeanOmega_eq_sum_Ico ω hmk, one_div, inv_mul_eq_div]
  have hsum_lo : ((m + 1 : ℕ) : ℝ) * ε_ω < ∑ i ∈ Finset.Ico (k - (m + 1)) k, ω i := by
    have hconst : ((m + 1 : ℕ) : ℝ) * ε_ω = ∑ _ ∈ Finset.Ico (k - (m + 1)) k, ε_ω := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj ↦
      (hω j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).1
  have hsum_hi : ∑ i ∈ Finset.Ico (k - (m + 1)) k, ω i < ((m + 1 : ℕ) : ℝ) * M_ω := by
    have hconst : ((m + 1 : ℕ) : ℝ) * M_ω = ∑ _ ∈ Finset.Ico (k - (m + 1)) k, M_ω := by
      simp [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty hne fun j hj ↦
      (hω j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2
  exact ⟨(lt_div_iff₀' hden).mpr hsum_lo, (div_lt_iff₀' hden).mpr hsum_hi⟩

/-- Moving average enclosure (`Icc`) for the Algorithm 4 step size `alg4MeanH` when `m + 1 ≤ k`. -/
theorem alg4MeanH_mem_Icc {h : ℕ → ℝ} {a b : ℝ} {m k : ℕ} (hmk : m + 1 ≤ k)
    (hh : ∀ j, k - (m + 1) ≤ j → j < k → a ≤ h j ∧ h j ≤ b) :
    a ≤ alg4MeanH h m k ∧ alg4MeanH h m k ≤ b := by
  simpa [alg4MeanH_def, alg4MeanOmega_def] using alg4MeanOmega_mem_Icc (ω := h) hmk hh

/-- Positivity of the averaged Algorithm 4 step size `alg4MeanH` when `m + 1 ≤ k` and every
step size in `[k - (m + 1), k)` is strictly positive. -/
theorem alg4MeanH_pos {h : ℕ → ℝ} {m k : ℕ} (hmk : m + 1 ≤ k)
    (hh : ∀ j, k - (m + 1) ≤ j → j < k → 0 < h j) :
    0 < alg4MeanH h m k := by
  have hden : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hne : (Finset.Ico (k - (m + 1)) k).Nonempty := Finset.nonempty_Ico.mpr (by omega)
  rw [alg4MeanH_eq_sum_Ico h hmk, one_div, inv_mul_eq_div]
  refine div_pos ?_ hden
  exact Finset.sum_pos (fun j hj ↦ hh j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2) hne

/-- Frozen relaxation schedule enclosure (`Icc`) requiring `m + 1 ≤ kFreeze` and bounds only on the
pre-freeze window `j < kFreeze`. -/
theorem alg4FreezeSchedule_mem_Icc {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} {m kFreeze : ℕ}
    (hmk : m + 1 ≤ kFreeze) (hω : ∀ j < kFreeze, ε_ω ≤ ω j ∧ ω j ≤ M_ω) (k : ℕ) :
    ε_ω ≤ alg4FreezeSchedule ω m kFreeze k ∧ alg4FreezeSchedule ω m kFreeze k ≤ M_ω := by
  rw [alg4FreezeSchedule_def]
  split_ifs with hk
  · exact hω k hk
  · exact alg4MeanOmega_mem_Icc hmk fun j _ hj ↦ hω j hj

/-- Frozen relaxation schedule enclosure (`Ioo`) requiring `m + 1 ≤ kFreeze` and bounds only on the
pre-freeze window `j < kFreeze`. -/
theorem alg4FreezeSchedule_mem_Ioo {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} {m kFreeze : ℕ}
    (hmk : m + 1 ≤ kFreeze) (hω : ∀ j < kFreeze, ε_ω < ω j ∧ ω j < M_ω) (k : ℕ) :
    ε_ω < alg4FreezeSchedule ω m kFreeze k ∧ alg4FreezeSchedule ω m kFreeze k < M_ω := by
  rw [alg4FreezeSchedule_def]
  split_ifs with hk
  · exact hω k hk
  · exact alg4MeanOmega_mem_Ioo hmk fun j _ hj ↦ hω j hj

/-- Structural bounds implied by the Algorithm 4 trigger condition `alg4TriggerCond x m k`. -/
theorem alg4TriggerCond_bounds {ι : Type*} [Fintype ι] {x : ℕ → ι → ℝ} {m k : ℕ}
    (h : alg4TriggerCond x m k) :
    0 < m ∧ m + 2 ≤ k ∧ m + 1 ≤ k - 1 ∧ m + 1 ≤ k := by
  rcases h with ⟨hm, ⟨l', hl', hlk⟩, _⟩
  have hl1 : 1 ≤ l' := (alg4WarmupCond_def x l' ▸ hl').1
  refine ⟨hm, by omega, by omega, by omega⟩

/-- Closed-interval enclosure for the triggered Algorithm 4 relaxation schedule
`alg4TriggeredOmega`. -/
theorem alg4TriggeredOmega_mem_Icc {ι : Type*} [Fintype ι] {ω : ℕ → ℝ} {ε_ω M_ω : ℝ}
    (hω : ∀ j, ε_ω ≤ ω j ∧ ω j ≤ M_ω) (x : ℕ → ι → ℝ) (m k : ℕ) :
    ε_ω ≤ alg4TriggeredOmega ω x m k ∧ alg4TriggeredOmega ω x m k ≤ M_ω := by
  classical
  by_cases h : ∃ k', alg4TriggerCond x m k'
  · rw [alg4TriggeredOmega_eq_freeze ω x m h]
    have hmk : m + 1 ≤ @Nat.find (fun k' ↦ alg4TriggerCond x m k') (Classical.decPred _) h :=
      (alg4TriggerCond_bounds (@Nat.find_spec _ (Classical.decPred _) h)).2.2.2
    exact alg4FreezeSchedule_mem_Icc hmk (fun j _ ↦ hω j) k
  · rw [alg4TriggeredOmega_eq_base ω x m h]
    exact hω k

/-- Open-interval enclosure for the triggered Algorithm 4 relaxation schedule
`alg4TriggeredOmega`. -/
theorem alg4TriggeredOmega_mem_Ioo {ι : Type*} [Fintype ι] {ω : ℕ → ℝ} {ε_ω M_ω : ℝ}
    (hω : ∀ j, ε_ω < ω j ∧ ω j < M_ω) (x : ℕ → ι → ℝ) (m k : ℕ) :
    ε_ω < alg4TriggeredOmega ω x m k ∧ alg4TriggeredOmega ω x m k < M_ω := by
  classical
  by_cases h : ∃ k', alg4TriggerCond x m k'
  · rw [alg4TriggeredOmega_eq_freeze ω x m h]
    have hmk : m + 1 ≤ @Nat.find (fun k' ↦ alg4TriggerCond x m k') (Classical.decPred _) h :=
      (alg4TriggerCond_bounds (@Nat.find_spec _ (Classical.decPred _) h)).2.2.2
    exact alg4FreezeSchedule_mem_Ioo hmk (fun j _ ↦ hω j) k
  · rw [alg4TriggeredOmega_eq_base ω x m h]
    exact hω k

/-- Causal prefix and minimal-trigger agreement for `alg4TriggeredIter`: when the base trajectory
`xBase = apsorIter A b ω x₀` fires `alg4TriggerCond`, `alg4TriggeredIter A b ω x₀ m` agrees with
`xBase` on the entire pre-trigger horizon `0 ≤ k ≤ kFreeze`, shares the exact minimal trigger step
`kFreeze`, and freezes `ω` to `alg4MeanOmega ω m kFreeze` from `kFreeze` onward; otherwise it
coincides globally with `xBase`. -/
theorem alg4TriggeredIter_prefix_eq {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (ω : ℕ → ℝ) (x₀ : ι → ℝ) (m : ℕ) :
    let xBase := apsorIter A b ω x₀
    let xTrig := alg4TriggeredIter A b ω x₀ m
    (∀ (h : ∃ k, alg4TriggerCond xBase m k),
      let kFreeze := @Nat.find (fun k ↦ alg4TriggerCond xBase m k) (Classical.decPred _) h
      m + 2 ≤ kFreeze ∧
        (∀ k ≤ kFreeze, xTrig k = xBase k) ∧
        alg4TriggerCond xTrig m kFreeze ∧
        (∀ j < kFreeze, ¬ alg4TriggerCond xTrig m j) ∧
        alg4TriggeredOmega ω xBase m = alg4FreezeSchedule ω m kFreeze) ∧
      ((¬ ∃ k, alg4TriggerCond xBase m k) →
        alg4TriggeredOmega ω xBase m = ω ∧ ∀ k, xTrig k = xBase k) := by
  classical
  dsimp only
  let xBase := apsorIter A b ω x₀
  let xTrig := alg4TriggeredIter A b ω x₀ m
  constructor
  · intro h
    set kFreeze := @Nat.find (fun k ↦ alg4TriggerCond xBase m k) (Classical.decPred _) h
    have hspec : alg4TriggerCond xBase m kFreeze :=
      @Nat.find_spec (fun k ↦ alg4TriggerCond xBase m k) (Classical.decPred _) h
    have hmin : ∀ j < kFreeze, ¬ alg4TriggerCond xBase m j := fun j hj ↦
      @Nat.find_min (fun k ↦ alg4TriggerCond xBase m k) (Classical.decPred _) h j hj
    have homega_eq : alg4TriggeredOmega ω xBase m = alg4FreezeSchedule ω m kFreeze :=
      alg4TriggeredOmega_eq_freeze ω xBase m h
    have hprefix : ∀ k ≤ kFreeze, xTrig k = xBase k := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk_lt : k < kFreeze := Nat.lt_of_succ_le hk
        have hstep : alg4TriggeredOmega ω xBase m k = ω k := by
          rw [homega_eq, alg4FreezeSchedule_def]
          split_ifs
          rfl
        change alg4TriggeredIter A b ω x₀ m (k + 1) = xBase (k + 1)
        rw [alg4TriggeredIter_def, apsorIter_succ, hstep, ← alg4TriggeredIter_def]
        change psorStep A b (ω k) (xTrig k) = apsorIter A b ω x₀ (k + 1)
        rw [apsorIter_succ]
        exact congrArg (psorStep A b (ω k)) (ih hk_lt.le)
    have hdec_eq : ∀ {j : ℕ}, j ≤ kFreeze → alg4Decrement xTrig j = alg4Decrement xBase j :=
      fun {j} hj ↦ by
        rw [alg4Decrement_def, alg4Decrement_def, hprefix j hj, hprefix (j - 1) (by omega)]
    have hslope_eq : ∀ {j : ℕ}, j ≤ kFreeze → alg4MeanSlope xTrig m j = alg4MeanSlope xBase m j :=
      fun {j} hj ↦ by
        rw [alg4MeanSlope_def, alg4MeanSlope_def, hdec_eq hj, hdec_eq (by omega)]
    have htrig_iff : ∀ {j : ℕ}, j ≤ kFreeze →
        (alg4TriggerCond xTrig m j ↔ alg4TriggerCond xBase m j) := fun {j} hj ↦ by
      rw [alg4TriggerCond_def, alg4TriggerCond_def]
      refine and_congr_right fun _ ↦ and_congr ?_ ?_
      · constructor
        · rintro ⟨l', hl', hlk⟩
          refine ⟨l', ?_, hlk⟩
          rw [alg4WarmupCond_def] at hl' ⊢
          refine ⟨hl'.1, ?_, ?_⟩
          · rw [← hprefix l' (by omega), ← hprefix (l' - 1) (by omega)]; exact hl'.2.1
          · rw [← hdec_eq (by omega)]; exact hl'.2.2
        · rintro ⟨l', hl', hlk⟩
          refine ⟨l', ?_, hlk⟩
          rw [alg4WarmupCond_def] at hl' ⊢
          refine ⟨hl'.1, ?_, ?_⟩
          · rw [hprefix l' (by omega), hprefix (l' - 1) (by omega)]; exact hl'.2.1
          · rw [hdec_eq (by omega)]; exact hl'.2.2
      · rw [hslope_eq (by omega), hslope_eq hj]
    exact ⟨(alg4TriggerCond_bounds hspec).2.1, hprefix, (htrig_iff le_rfl).mpr hspec,
      fun j hj ↦ (htrig_iff hj.le).not.mpr (hmin j hj), homega_eq⟩
  · intro hno
    have homega_eq : alg4TriggeredOmega ω xBase m = ω := alg4TriggeredOmega_eq_base ω xBase m hno
    refine ⟨homega_eq, fun k ↦ ?_⟩
    rw [alg4TriggeredIter_def, homega_eq]

/-- **Algorithm 4 global convergence for SPD problems (arbitrary freeze horizon
`kFreeze ≥ m + 1`)**: whenever `ω j ∈ [ε_ω, M_ω] ⊂ (0, 2)` for `j < kFreeze` and
`m + 1 ≤ kFreeze`, the frozen-schedule APSOR trajectory converges from any `x₀` to the unique
optimal solution of `(P1)`. -/
theorem alg4_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω)
    (hM : M_ω < 2) {m kFreeze : ℕ} (hmk : m + 1 ≤ kFreeze)
    (hω : ∀ j < kFreeze, ε_ω ≤ ω j ∧ ω j ≤ M_ω) (x₀ : ι → ℝ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (apsorIter A b (alg4FreezeSchedule ω m kFreeze) x₀)
        Filter.atTop (𝓝 xStar) :=
  apsorIter_tendsto_of_posDef hA b hε hM (alg4FreezeSchedule_mem_Icc hmk hω) x₀

/-- **Algorithm 4 convergence for feasible SPSD problems (arbitrary freeze horizon
`kFreeze ≥ m + 1`)**: whenever `A.PosSemidef`, `∀ i, 0 < A i i`, `X*.Nonempty`, `m + 1 ≤ kFreeze`,
and `ω j ∈ [ε_ω, M_ω] ⊂ (0, 2)` for `j < kFreeze`, the frozen-schedule APSOR trajectory converges
from any `x₀` to an optimal solution of `(P1)`. -/
theorem alg4_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2) {m kFreeze : ℕ}
    (hmk : m + 1 ≤ kFreeze) (hω : ∀ j < kFreeze, ε_ω ≤ ω j ∧ ω j ≤ M_ω) (x₀ : ι → ℝ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (apsorIter A b (alg4FreezeSchedule ω m kFreeze) x₀)
        Filter.atTop (𝓝 xLim) :=
  apsorIter_tendsto_of_posSemidef hA hdiag b hXne hε hM
    (alg4FreezeSchedule_mem_Icc hmk hω) x₀

/-- Algorithm 4 convergence instantiated on the Wolfe schedule `wolfeApsorOmega` for SPD problems
with freeze horizon `m + 1 ≤ kFreeze`. -/
theorem alg4_wolfe_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω)
    (hM : M_ω < 2) (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) {m kFreeze : ℕ}
    (hmk : m + 1 ≤ kFreeze) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto
        (apsorIter A b
          (alg4FreezeSchedule (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) m kFreeze) x₀)
        Filter.atTop (𝓝 xStar) :=
  alg4_tendsto_of_posDef hA b (lt_min hε one_pos) (max_lt hM one_lt_two) hmk
    (fun j _ ↦ wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ j) x₀

/-- Algorithm 4 convergence instantiated on the Wolfe schedule `wolfeApsorOmega` for feasible SPSD
problems with freeze horizon `m + 1 ≤ kFreeze`. -/
theorem alg4_wolfe_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) {m kFreeze : ℕ} (hmk : m + 1 ≤ kFreeze) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto
        (apsorIter A b
          (alg4FreezeSchedule (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) m kFreeze) x₀)
        Filter.atTop (𝓝 xLim) :=
  alg4_tendsto_of_posSemidef hA hdiag b hXne (lt_min hε one_pos) (max_lt hM one_lt_two) hmk
    (fun j _ ↦ wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ j) x₀

/-- **Triggered Algorithm 4 global convergence for SPD problems**: when `A`
is symmetric positive definite and `ω j ∈ [ε_ω, M_ω] ⊂ (0, 2)`, `alg4TriggeredIter A b ω x₀ m`
converges from any `x₀` to the unique optimal solution of `(P1)`. -/
theorem alg4_triggered_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω)
    (hM : M_ω < 2) (hω : ∀ j, ε_ω ≤ ω j ∧ ω j ≤ M_ω) (x₀ : ι → ℝ) (m : ℕ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (alg4TriggeredIter A b ω x₀ m) Filter.atTop (𝓝 xStar) := by
  rw [alg4TriggeredIter_def]
  exact apsorIter_tendsto_of_posDef hA b hε hM
    (alg4TriggeredOmega_mem_Icc hω (apsorIter A b ω x₀) m) x₀

/-- **Triggered Algorithm 4 convergence for feasible SPSD problems**: when
`A` is symmetric positive semidefinite with positive diagonal entries, `X*.Nonempty`, and
`ω j ∈ [ε_ω, M_ω] ⊂ (0, 2)`, `alg4TriggeredIter A b ω x₀ m` converges from any `x₀` to an
optimal solution of `(P1)`. -/
theorem alg4_triggered_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ω : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ j, ε_ω ≤ ω j ∧ ω j ≤ M_ω) (x₀ : ι → ℝ) (m : ℕ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (alg4TriggeredIter A b ω x₀ m) Filter.atTop (𝓝 xLim) := by
  rw [alg4TriggeredIter_def]
  exact apsorIter_tendsto_of_posSemidef hA hdiag b hXne hε hM
    (alg4TriggeredOmega_mem_Icc hω (apsorIter A b ω x₀) m) x₀

/-- Triggered Algorithm 4 convergence instantiated directly on the Wolfe schedule `wolfeApsorOmega`
for SPD problems. -/
theorem alg4_triggered_wolfe_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω)
    (hM : M_ω < 2) (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) (m : ℕ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto
        (alg4TriggeredIter A b (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ m)
        Filter.atTop (𝓝 xStar) :=
  alg4_triggered_tendsto_of_posDef hA b (lt_min hε one_pos) (max_lt hM one_lt_two)
    (wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ m

/-- Triggered Algorithm 4 convergence instantiated directly on the Wolfe schedule `wolfeApsorOmega`
for feasible SPSD problems. -/
theorem alg4_triggered_wolfe_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2) (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ)
    (m : ℕ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto
        (alg4TriggeredIter A b (wolfeApsorOmega A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ m)
        Filter.atTop (𝓝 xLim) :=
  alg4_triggered_tendsto_of_posSemidef hA hdiag b hXne (lt_min hε one_pos)
    (max_lt hM one_lt_two) (wolfeApsorOmega_mem_Icc A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀) x₀ m

end Algorithm4

/-! ### Algorithm 5: Pseudo-Regularization (`A + σ • 1`) -/

section Algorithm5

/-- For any symmetric positive semidefinite `A` and `σ > 0`, the shifted matrix
`shiftedMatrix A σ = A + σ • 1` is symmetric positive definite. -/
theorem posDef_shiftedMatrix {ι : Type*} [Finite ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {σ : ℝ} (hσ : 0 < σ) :
    (shiftedMatrix A σ).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    have hSymm : A j i = A i j := by
      simpa [Matrix.conjTranspose] using congrFun (congrFun hA.isHermitian.eq i) j
    by_cases hij : i = j
    · subst hij; simp [shiftedMatrix_def]
    · simp [shiftedMatrix_def, hSymm, hij, Ne.symm hij]
  · simp only [star_trivial, shiftedMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hAx : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hx_pos : 0 < x ⬝ᵥ x := by
      have hsq : (x i) ^ 2 ≤ x ⬝ᵥ x := by
        simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : ι ↦ x j * x j)
          (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      linarith [sq_pos_of_ne_zero hi]
    nlinarith

/-- Particular choice `σ = min_i A_{ii}` from Section 4.2 preserves positive definiteness whenever
all diagonal entries of `A` are positive. -/
theorem posDef_shiftedMatrix_minDiag {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) :
    (shiftedMatrix A (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i))).PosDef :=
  posDef_shiftedMatrix hA ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i)

/-- Stage 1 of Algorithm 5: for any `A.PosSemidef`, `σ > 0`, and
`ωShift k ∈ [ε_ω, M_ω] ⊂ (0, 2)`, the shifted iteration converges to the unique global
minimizer of the pseudo-regularized problem `V_σ`. -/
theorem alg5Iter_stage1_tendsto {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (b : ι → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ωShift : ℕ → ℝ} {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ k, ε_ω ≤ ωShift k ∧ ωShift k ≤ M_ω) (x₀ : ι → ℝ) :
    ∃ xσStar : ι → ℝ,
      Optimization.IsQPPrimalOpt (shiftedMatrix A σ) (-b) (-1 : Matrix ι ι ℝ) 0 xσStar ∧
      Filter.Tendsto (apsorIter (shiftedMatrix A σ) b ωShift x₀)
        Filter.atTop (𝓝 xσStar) :=
  apsorIter_tendsto_of_posDef (posDef_shiftedMatrix hA hσ) b hε hM hω x₀

/-- **Algorithm 5 Stage-2 convergence for SPD problems**: for any real shift `σ`, warm-start
horizon `K : ℕ`, and `ωMain k ∈ [ε_ω, M_ω] ⊂ (0, 2)`, `alg5Iter` converges to the unique
optimal solution of `(P1)`. -/
theorem alg5Iter_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) (σ : ℝ) (ωShift ωMain : ℕ → ℝ)
    {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ k, ε_ω ≤ ωMain k ∧ ωMain k ≤ M_ω) (x₀ : ι → ℝ) (K : ℕ) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
      Filter.Tendsto (alg5Iter A b σ ωShift ωMain x₀ K) Filter.atTop (𝓝 xStar) :=
  apsorIter_tendsto_of_posDef hA b hε hM hω _

/-- **Algorithm 5 Stage-2 convergence for feasible SPSD problems**: for any real shift `σ`,
warm-start horizon `K : ℕ`, `A.PosSemidef` with positive diagonal entries, `X*.Nonempty`, and
`ωMain k ∈ [ε_ω, M_ω] ⊂ (0, 2)`, `alg5Iter` converges to an optimal solution of `(P1)`. -/
theorem alg5Iter_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    (σ : ℝ) (ωShift ωMain : ℕ → ℝ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (hω : ∀ k, ε_ω ≤ ωMain k ∧ ωMain k ≤ M_ω) (x₀ : ι → ℝ) (K : ℕ) :
    ∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
      Filter.Tendsto (alg5Iter A b σ ωShift ωMain x₀ K) Filter.atTop (𝓝 xLim) :=
  apsorIter_tendsto_of_posSemidef hA hdiag b hXne hε hM hω _

/-- **Algorithm 5 full two-stage Wolfe convergence for SPD problems**: when `A` is symmetric
positive definite, `σ > 0`, `0 < ε_ω`, and `M_ω < 2`, Stage 1 (`wolfeApsorIter` on
`shiftedMatrix A σ`) converges to the unique minimizer `xσStar` of `V_σ`, Stage 2 (`wolfeApsorIter`
on `(A, b)`) converges from `xσStar` to the unique optimal solution `xStar` of `(P1)`, and every
finite-horizon `K`-step warm start also converges to `xStar`. -/
theorem alg5_wolfe_tendsto_of_posDef {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b : ι → ℝ) {σ : ℝ} (hσ : 0 < σ) {ε_ω M_ω : ℝ}
    (hε : 0 < ε_ω) (hM : M_ω < 2) (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) :
    ∃ xσStar : ι → ℝ,
      Optimization.IsQPPrimalOpt (shiftedMatrix A σ) (-b) (-1 : Matrix ι ι ℝ) 0 xσStar ∧
      Filter.Tendsto
        (wolfeApsorIter (shiftedMatrix A σ) b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀)
        Filter.atTop (𝓝 xσStar) ∧
      (∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
        Filter.Tendsto (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho xσStar)
          Filter.atTop (𝓝 xStar)) ∧
      (∀ K : ℕ, ∃ xStar : ι → ℝ,
        Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xStar ∧
        Filter.Tendsto
          (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho
            (wolfeApsorIter (shiftedMatrix A σ) b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ K))
          Filter.atTop (𝓝 xStar)) := by
  obtain ⟨xσStar, hxσStar, hstage1⟩ :=
    wolfeApsorIter_tendsto_of_posDef (posDef_shiftedMatrix hA.posSemidef hσ) b hε hM
      c₁ c₂ lam₁ lam₂ rho x₀
  exact ⟨xσStar, hxσStar, hstage1,
    wolfeApsorIter_tendsto_of_posDef hA b hε hM c₁ c₂ lam₁ lam₂ rho xσStar,
    fun K ↦ wolfeApsorIter_tendsto_of_posDef hA b hε hM c₁ c₂ lam₁ lam₂ rho _⟩

/-- **Algorithm 5 full two-stage Wolfe convergence for feasible SPSD problems**: when `A` is
symmetric positive semidefinite with positive diagonal entries, `X*.Nonempty`, `σ > 0`,
`0 < ε_ω`, and `M_ω < 2`, Stage 1 (`wolfeApsorIter` on `shiftedMatrix A σ`) converges to the unique
minimizer `xσStar` of `V_σ`, Stage 2 (`wolfeApsorIter` on `(A, b)`) converges from `xσStar` to an
optimal solution of `(P1)`, and every finite-horizon `K`-step warm start converges to an optimal
solution of `(P1)`. -/
theorem alg5_wolfe_tendsto_of_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (b : ι → ℝ)
    (hXne : {x : ι → ℝ | Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 x}.Nonempty)
    {σ : ℝ} (hσ : 0 < σ) {ε_ω M_ω : ℝ} (hε : 0 < ε_ω) (hM : M_ω < 2)
    (c₁ c₂ lam₁ lam₂ rho : ℝ) (x₀ : ι → ℝ) :
    ∃ xσStar : ι → ℝ,
      Optimization.IsQPPrimalOpt (shiftedMatrix A σ) (-b) (-1 : Matrix ι ι ℝ) 0 xσStar ∧
      Filter.Tendsto
        (wolfeApsorIter (shiftedMatrix A σ) b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀)
        Filter.atTop (𝓝 xσStar) ∧
      (∃ xLim : ι → ℝ, Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
        Filter.Tendsto (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho xσStar)
          Filter.atTop (𝓝 xLim)) ∧
      (∀ K : ℕ, ∃ xLim : ι → ℝ,
        Optimization.IsQPPrimalOpt A (-b) (-1 : Matrix ι ι ℝ) 0 xLim ∧
        Filter.Tendsto
          (wolfeApsorIter A b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho
            (wolfeApsorIter (shiftedMatrix A σ) b ε_ω M_ω c₁ c₂ lam₁ lam₂ rho x₀ K))
          Filter.atTop (𝓝 xLim)) := by
  obtain ⟨xσStar, hxσStar, hstage1⟩ :=
    wolfeApsorIter_tendsto_of_posDef (posDef_shiftedMatrix hA hσ) b hε hM
      c₁ c₂ lam₁ lam₂ rho x₀
  exact ⟨xσStar, hxσStar, hstage1,
    wolfeApsorIter_tendsto_of_posSemidef hA hdiag b hXne hε hM c₁ c₂ lam₁ lam₂ rho xσStar,
    fun K ↦ wolfeApsorIter_tendsto_of_posSemidef hA hdiag b hXne hε hM c₁ c₂ lam₁ lam₂ rho _⟩

end Algorithm5

end Papers.arxiv_2112_05311

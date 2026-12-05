module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Figen Oztoprak, Richard Byrd, Jorge
   Nocedal, "Constrained Optimization in the Presence of Noise", arXiv:2110.04355,
   https://arxiv.org/abs/2110.04355, DOI: https://doi.org/10.1137/21m1450999. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04355.DescentBounds

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Noise-Tolerant SQP Algorithm, Penalty Stabilization, and Backtracking Line Search

Penalty parameter update rule, eventual penalty stabilization, nonpositivity of the noisy
first-order model, relaxed Armijo backtracking line search with termination guarantees, and the
full trajectory specification for Algorithm 1 of Oztoprak, Byrd, and Nocedal (`arXiv:2110.04355`).

## Main declarations

- **Penalty update and stabilization**: `penaltyUpdate`, `leastSquaresMultiplier_l2Norm_le`,
  `leastSquaresMultiplier_linfNorm_le`, `IsPenaltySequence`, `IsPenaltySequence.multiplier_bound`,
  `IsPenaltySequence.exists_stabilizes`.
- **Noisy linear model and relaxed Armijo backtracking**:
  `noisyModel_sqpStep_le_neg_noisyStationarity`, `noisyModel_sqpStep_nonpos`, `RelaxedArmijo`,
  `IsBacktrackingStep`, `IsBacktrackingStep.ge_of_forall_lt`,
  `exists_backtrackingStep_of_forall_lt`, `exists_backtrackingStep_of_continuousAt`,
  `exists_backtrackingStep_of_strict_relaxation`.
- **Algorithm 1 trajectory**: `IsAlgorithmTrajectory` and its step/iterate projections.

## Source correspondence

Anchored to `ConDFO.tex` (`arXiv:2110.04355`):
- Section 2 (`\eqref{updatepi}`, ``, `\eqref{relaxed}`, line 298):
  `penaltyUpdate`, `IsPenaltySequence`, `RelaxedArmijo`, `IsBacktrackingStep`,
  `exists_backtrackingStep_of_continuousAt`, `exists_backtrackingStep_of_strict_relaxation`,
  `IsAlgorithmTrajectory`.
- Section 3.3 (`\eqref{k0}`, lines 622--640, 737--740): `leastSquaresMultiplier_linfNorm_le`,
  `IsPenaltySequence.exists_stabilizes`, `IsBacktrackingStep.ge_of_forall_lt`.

## Formalization Notes

Statement discrepancy noted for `arXiv:2110.04355`:
- In Section 2 (line 298), the relaxed Armijo inequality `\eqref{relaxed}` with exact boundary
  relaxation $\epsilon_R = 2(\epsilon_f + \pi_k \epsilon_c)$ can fail for all $\alpha_k > 0$ when
  $\tilde f, \tilde c$ are discontinuous (see `Counterexamples.lean`). Backtracking termination is
  established here under either continuity of $\tilde f, \tilde c$ at $x_k$
  (`exists_backtrackingStep_of_continuousAt`), strict relaxation
  $\epsilon_R > 2(\epsilon_f + \pi_k \epsilon_c)$ (`exists_backtrackingStep_of_strict_relaxation`),
  or an explicit small-step acceptance threshold (`exists_backtrackingStep_of_forall_lt`).
-/

public section

open Filter Matrix Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2110_04355

/-! ### 1. Penalty Parameter Update and Eventual Stabilization -/

section PenaltyUpdate

/-- Classical SQP penalty parameter update with doubling factor `2`: keeps `πPrev` when
`(1 / (1 - τ)) * ‖lam‖_∞ ≤ πPrev`, and otherwise sets `(2 / (1 - τ)) * ‖lam‖_∞`. -/
noncomputable def penaltyUpdate {m : ℕ} (τ πPrev : ℝ) (lam : Fin m → ℝ) : ℝ :=
  if (1 / (1 - τ)) * linfNorm lam ≤ πPrev then πPrev else (2 / (1 - τ)) * linfNorm lam

theorem penaltyUpdate_def {m : ℕ} (τ πPrev : ℝ) (lam : Fin m → ℝ) :
    penaltyUpdate τ πPrev lam =
      if (1 / (1 - τ)) * linfNorm lam ≤ πPrev then πPrev else (2 / (1 - τ)) * linfNorm lam := by
  rw [penaltyUpdate]

/-- The penalty update never decreases the penalty parameter when `τ < 1` and `0 ≤ πPrev`. -/
theorem le_penaltyUpdate {m : ℕ} {τ πPrev : ℝ} (hτ1 : τ < 1) (hπ : 0 ≤ πPrev) (lam : Fin m → ℝ) :
    πPrev ≤ penaltyUpdate τ πPrev lam := by
  rw [penaltyUpdate_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
    have hnonneg : 0 ≤ (1 / (1 - τ)) * linfNorm lam :=
      mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg lam)
    have hdouble : (2 / (1 - τ)) * linfNorm lam = 2 * ((1 / (1 - τ)) * linfNorm lam) := by ring
    linarith

/-- Positivity of `penaltyUpdate` when `τ < 1` and `0 < πPrev`. -/
theorem penaltyUpdate_pos {m : ℕ} {τ πPrev : ℝ} (hτ1 : τ < 1) (hπ : 0 < πPrev) (lam : Fin m → ℝ) :
    0 < penaltyUpdate τ πPrev lam :=
  lt_of_lt_of_le hπ (le_penaltyUpdate hτ1 hπ.le lam)

/-- The updated penalty parameter always satisfies the multiplier lower bound
`(1 / (1 - τ)) * ‖lam‖_∞ ≤ penaltyUpdate τ πPrev lam`. -/
theorem penalty_lb_le_penaltyUpdate {m : ℕ} {τ : ℝ} (hτ1 : τ < 1) (πPrev : ℝ) (lam : Fin m → ℝ) :
    (1 / (1 - τ)) * linfNorm lam ≤ penaltyUpdate τ πPrev lam := by
  rw [penaltyUpdate_def]
  split_ifs with h
  · exact h
  · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
    have hnonneg : 0 ≤ (1 / (1 - τ)) * linfNorm lam :=
      mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg lam)
    have hdouble : (2 / (1 - τ)) * linfNorm lam = 2 * ((1 / (1 - τ)) * linfNorm lam) := by ring
    linarith

/-- Whenever `penaltyUpdate` increases the penalty parameter, it strictly more than doubles
`πPrev`. -/
theorem penaltyUpdate_eq_self_or_gt_two_mul {m : ℕ} {τ πPrev : ℝ} (lam : Fin m → ℝ) :
    penaltyUpdate τ πPrev lam = πPrev ∨ 2 * πPrev < penaltyUpdate τ πPrev lam := by
  rw [penaltyUpdate_def]
  split_ifs with h
  · exact Or.inl rfl
  · push Not at h
    right
    have hdouble : (2 / (1 - τ)) * linfNorm lam = 2 * ((1 / (1 - τ)) * linfNorm lam) := by ring
    linarith

/-- Upper bound `penaltyUpdate τ πPrev lam ≤ max πPrev ((2 / (1 - τ)) * ‖lam‖_∞)`. -/
theorem penaltyUpdate_le_max {m : ℕ} (τ πPrev : ℝ) (lam : Fin m → ℝ) :
    penaltyUpdate τ πPrev lam ≤ max πPrev ((2 / (1 - τ)) * linfNorm lam) := by
  rw [penaltyUpdate_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- **Least-squares multiplier $\ell_2$ bound**: under bounded noise and singular value lower bound
`γ > εJ`, `l2Norm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x))` is bounded by
`(1 / (γ - P.εJ)) * (l2Norm (exactGrad P.f x) + P.εg)`. -/
theorem leastSquaresMultiplier_l2Norm_le {m n : ℕ} {P : NoisyNLP m n} (hNoise : HasBoundedNoise P)
    {γ : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    l2Norm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤
      (1 / (γ - P.εJ)) * (l2Norm (exactGrad P.f x) + P.εg) := by
  let Jtilde := P.JTilde x
  let gtilde := P.gTilde x
  have hsymm : ((Jtilde * Jtildeᵀ)⁻¹)ᵀ = (Jtilde * Jtildeᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : (rightInverse Jtilde)ᵀ = (Jtilde * Jtildeᵀ)⁻¹ * Jtilde := by
    rw [rightInverse_def, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm]
  have hlam : leastSquaresMultiplier Jtilde gtilde = (rightInverse Jtilde)ᵀ *ᵥ gtilde := by
    rw [leastSquaresMultiplier_def, htr, Matrix.mulVec_mulVec]
  have hop : ‖(rightInverse Jtilde)ᵀ‖ ≤ 1 / (γ - P.εJ) := by
    have heq : ‖(rightInverse Jtilde)ᵀ‖ = ‖rightInverse Jtilde‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (rightInverse Jtilde)
    rw [heq]
    exact l2_opNorm_rightInverse_perturbed_le hγ hεJ_lt hσ (hNoise.J_bound x)
  have hg_le : l2Norm gtilde ≤ l2Norm (exactGrad P.f x) + P.εg := by
    calc l2Norm gtilde = l2Norm (exactGrad P.f x + (gtilde - exactGrad P.f x)) := by
          rw [add_sub_cancel]
      _ ≤ l2Norm (exactGrad P.f x) + l2Norm (gtilde - exactGrad P.f x) := l2Norm_add_le _ _
      _ ≤ l2Norm (exactGrad P.f x) + P.εg := add_le_add le_rfl (hNoise.g_bound x)
  have hδ : 0 ≤ 1 / (γ - P.εJ) := one_div_nonneg.mpr (sub_pos.mpr hεJ_lt).le
  calc l2Norm (leastSquaresMultiplier Jtilde gtilde)
      = l2Norm ((rightInverse Jtilde)ᵀ *ᵥ gtilde) := by rw [hlam]
    _ ≤ ‖(rightInverse Jtilde)ᵀ‖ * l2Norm gtilde := l2Norm_mulVec_le_l2_opNorm _ _
    _ ≤ (1 / (γ - P.εJ)) * (l2Norm (exactGrad P.f x) + P.εg) :=
        mul_le_mul hop hg_le (l2Norm_nonneg _) hδ

/-- **Least-squares multiplier $\ell_\infty$ bound**:
`linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x))` is bounded by
`(1 / (γ - P.εJ)) * (l2Norm (exactGrad P.f x) + P.εg)`. -/
theorem leastSquaresMultiplier_linfNorm_le {m n : ℕ} {P : NoisyNLP m n}
    (hNoise : HasBoundedNoise P) {γ : ℝ} (hγ : 0 < γ) (hεJ_lt : P.εJ < γ) {x : Fin n → ℝ}
    (hσ : γ ≤ sigmaMin (exactJac P.c x)) :
    linfNorm (leastSquaresMultiplier (P.JTilde x) (P.gTilde x)) ≤
      (1 / (γ - P.εJ)) * (l2Norm (exactGrad P.f x) + P.εg) :=
  (linfNorm_le_l2Norm _).trans (leastSquaresMultiplier_l2Norm_le hNoise hγ hεJ_lt hσ)

/-- Penalty parameter sequence generated by the update rule from initial value `πInit > 0`. -/
def IsPenaltySequence {m n : ℕ} (P : NoisyNLP m n) (τ πInit : ℝ)
    (x : ℕ → Fin n → ℝ) (π : ℕ → ℝ) : Prop :=
  0 < πInit ∧
    π 0 = penaltyUpdate τ πInit (leastSquaresMultiplier (P.JTilde (x 0)) (P.gTilde (x 0))) ∧
    ∀ k, π (k + 1) =
      penaltyUpdate τ (π k) (leastSquaresMultiplier (P.JTilde (x (k + 1))) (P.gTilde (x (k + 1))))

theorem isPenaltySequence_def {m n : ℕ} (P : NoisyNLP m n) (τ πInit : ℝ)
    (x : ℕ → Fin n → ℝ) (π : ℕ → ℝ) :
    IsPenaltySequence P τ πInit x π ↔
      0 < πInit ∧
        π 0 = penaltyUpdate τ πInit (leastSquaresMultiplier (P.JTilde (x 0)) (P.gTilde (x 0))) ∧
        ∀ k, π (k + 1) = penaltyUpdate τ (π k)
          (leastSquaresMultiplier (P.JTilde (x (k + 1))) (P.gTilde (x (k + 1)))) := Iff.rfl

section PenaltySequenceAPI

variable {m n : ℕ} {P : NoisyNLP m n} {τ πInit : ℝ} {x : ℕ → Fin n → ℝ} {π : ℕ → ℝ}

theorem IsPenaltySequence.init_pos (h : IsPenaltySequence P τ πInit x π) : 0 < πInit := h.1

theorem IsPenaltySequence.zero_eq (h : IsPenaltySequence P τ πInit x π) :
    π 0 = penaltyUpdate τ πInit (leastSquaresMultiplier (P.JTilde (x 0)) (P.gTilde (x 0))) := h.2.1

theorem IsPenaltySequence.succ_eq (h : IsPenaltySequence P τ πInit x π) (k : ℕ) :
    π (k + 1) = penaltyUpdate τ (π k)
      (leastSquaresMultiplier (P.JTilde (x (k + 1))) (P.gTilde (x (k + 1)))) := h.2.2 k

/-- Every penalty iterate satisfies `πInit ≤ π k` when `τ < 1`. -/
theorem IsPenaltySequence.ge_init (h : IsPenaltySequence P τ πInit x π) (hτ1 : τ < 1) :
    ∀ k, πInit ≤ π k := by
  intro k
  induction k with
  | zero =>
      rw [h.zero_eq]
      exact le_penaltyUpdate hτ1 h.init_pos.le _
  | succ k ih =>
      rw [h.succ_eq]
      exact ih.trans (le_penaltyUpdate hτ1 (h.init_pos.le.trans ih) _)

/-- Every penalty iterate is strictly positive when `τ < 1`. -/
theorem IsPenaltySequence.pos (h : IsPenaltySequence P τ πInit x π) (hτ1 : τ < 1) (k : ℕ) :
    0 < π k :=
  lt_of_lt_of_le h.init_pos (h.ge_init hτ1 k)

/-- The penalty sequence is monotone nondecreasing when `τ < 1`. -/
theorem IsPenaltySequence.monotone (h : IsPenaltySequence P τ πInit x π) (hτ1 : τ < 1) :
    Monotone π :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [h.succ_eq]
    exact le_penaltyUpdate hτ1 (h.pos hτ1 k).le _

/-- Every penalty iterate satisfies the multiplier lower bound
`(1 / (1 - τ)) * ‖λ̂_k‖_∞ ≤ π k`. -/
theorem IsPenaltySequence.multiplier_bound (h : IsPenaltySequence P τ πInit x π) (hτ1 : τ < 1)
    (k : ℕ) :
    (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde (x k)) (P.gTilde (x k))) ≤ π k := by
  cases k with
  | zero =>
      rw [h.zero_eq]
      exact penalty_lb_le_penaltyUpdate hτ1 πInit _
  | succ k =>
      rw [h.succ_eq]
      exact penalty_lb_le_penaltyUpdate hτ1 (π k) _

private lemma penalty_le_of_multiplier_bdd (h : IsPenaltySequence P τ πInit x π) (hτ1 : τ < 1)
    {Mlam : ℝ} (hlam : ∀ k, linfNorm (leastSquaresMultiplier (P.JTilde (x k)) (P.gTilde (x k))) ≤
      Mlam) :
    ∀ k, π k ≤ max πInit ((2 / (1 - τ)) * Mlam) := by
  have hfac : 0 ≤ 2 / (1 - τ) := div_nonneg zero_le_two (sub_pos.mpr hτ1).le
  intro k
  induction k with
  | zero =>
      rw [h.zero_eq]
      exact (penaltyUpdate_le_max τ πInit _).trans
        (max_le_max le_rfl (mul_le_mul_of_nonneg_left (hlam 0) hfac))
  | succ k ih =>
      rw [h.succ_eq]
      exact (penaltyUpdate_le_max τ (π k) _).trans
        (max_le ih ((mul_le_mul_of_nonneg_left (hlam (k + 1)) hfac).trans (le_max_right _ _)))

private lemma exists_jump_step {f : ℕ → ℝ} {k j : ℕ} (hkj : k ≤ j) (hne : f j ≠ f k) :
    ∃ m, k ≤ m ∧ m < j ∧ f (m + 1) ≠ f m := by
  by_contra h
  push Not at h
  have heq : ∀ d, k + d ≤ j → f (k + d) = f k := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hle
        have hlt : k + d < j := Nat.lt_of_succ_le hle
        rw [← Nat.add_assoc, h (k + d) (Nat.le_add_right k d) hlt, ih hlt.le]
  exact hne (by simpa [Nat.add_sub_of_le hkj] using heq (j - k) (by omega))

private lemma exists_eventually_const_of_bdd_jump {f : ℕ → ℝ} {δ M : ℝ}
    (hδ : 0 < δ) (hmono : Monotone f) (hbdd : ∀ k, f k ≤ M)
    (hjump : ∀ k, f (k + 1) = f k ∨ f k + δ < f (k + 1)) :
    ∃ k₀, ∀ k, k₀ ≤ k → f k = f k₀ := by
  suffices h : ∀ n : ℕ, ∀ k : ℕ, M - f k < (n : ℝ) * δ → ∃ k₀, k ≤ k₀ ∧ ∀ j, k₀ ≤ j → f j = f k₀ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - f 0) / δ)
    have hlt : M - f 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    obtain ⟨k₀, _, hk₀⟩ := h n 0 hlt
    exact ⟨k₀, hk₀⟩
  intro n
  induction n with
  | zero =>
      intro k hk
      simp only [Nat.cast_zero, zero_mul] at hk
      linarith [hbdd k]
  | succ n ih =>
      intro k hk
      by_cases hconst : ∀ j, k ≤ j → f j = f k
      · exact ⟨k, le_rfl, hconst⟩
      · push Not at hconst
        obtain ⟨j, hkj, hne⟩ := hconst
        obtain ⟨m, hkm, hmj, hmne⟩ := exists_jump_step hkj hne
        have hstep : f m + δ < f (m + 1) := (hjump m).resolve_left hmne
        have hfk_le_fm : f k ≤ f m := hmono hkm
        have hfm1_le_fj : f (m + 1) ≤ f j := hmono (Nat.succ_le_of_lt hmj)
        have hlt : M - f j < (n : ℝ) * δ := by
          push_cast at hk
          linarith
        obtain ⟨k₀, hjk₀, hk₀⟩ := ih j hlt
        exact ⟨k₀, hkj.trans hjk₀, hk₀⟩

/-- **Eventual stabilization of the penalty parameter**: under bounded noise and trajectory
regularity with `τ ∈ (0, 1)`, there exist `k₀` and `piBar > 0` such that `π k = piBar` and
`(1 / (1 - τ)) * ‖λ̂_k‖_∞ ≤ piBar` for all `k ≥ k₀`. -/
theorem IsPenaltySequence.exists_stabilizes (h : IsPenaltySequence P τ πInit x π)
    (hNoise : HasBoundedNoise P) {bl bu γ : ℝ} {β : ℕ → ℝ}
    (hReg : HasTrajectoryRegularity P bl bu γ x β) (hτ1 : τ < 1) :
    ∃ (k₀ : ℕ) (piBar : ℝ),
      0 < piBar ∧
      (∀ k, k₀ ≤ k → π k = piBar) ∧
      (∀ k, k₀ ≤ k →
        (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier (P.JTilde (x k)) (P.gTilde (x k))) ≤
          piBar) := by
  obtain ⟨Cg, _, hCg⟩ := hReg.exists_g_l2_bound
  have hδ0 : 0 ≤ 1 / (γ - P.εJ) := one_div_nonneg.mpr (sub_pos.mpr hReg.εJ_lt_gamma).le
  have hlam : ∀ k, linfNorm (leastSquaresMultiplier (P.JTilde (x k)) (P.gTilde (x k))) ≤
      (1 / (γ - P.εJ)) * (Cg + P.εg) := fun k ↦
    (leastSquaresMultiplier_linfNorm_le hNoise hReg.gamma_pos hReg.εJ_lt_gamma
      (hReg.sigmaMin_ge k)).trans (mul_le_mul_of_nonneg_left (add_le_add (hCg k) le_rfl) hδ0)
  have hbdd := penalty_le_of_multiplier_bdd h hτ1 hlam
  have hjump : ∀ k, π (k + 1) = π k ∨ π k + πInit < π (k + 1) := fun k ↦ by
    rw [h.succ_eq]
    rcases penaltyUpdate_eq_self_or_gt_two_mul (τ := τ) (πPrev := π k)
      (leastSquaresMultiplier (P.JTilde (x (k + 1))) (P.gTilde (x (k + 1)))) with heq | hgt
    · exact Or.inl heq
    · right; linarith [h.ge_init hτ1 k]
  obtain ⟨k₀, hk₀⟩ :=
    exists_eventually_const_of_bdd_jump h.init_pos (h.monotone hτ1) hbdd hjump
  refine ⟨k₀, π k₀, h.pos hτ1 k₀, hk₀, fun k hk ↦ ?_⟩
  rw [← hk₀ k hk]
  exact h.multiplier_bound hτ1 k

end PenaltySequenceAPI

end PenaltyUpdate

/-! ### 2. Noisy Linear Model Nonpositivity and Relaxed Armijo Backtracking -/

section Backtracking

/-- **Noisy linear model decrease**: when `Jtildeᵀ.mulVec` is injective, `τ < 1`, and
`π ≥ (1 / (1 - τ)) * ‖λ̂‖_∞`, the noisy linear model satisfies
`noisyModel gtilde ctilde Jtilde π d ≤ -((1 / β) * ‖P̃ g̃‖₂² + π * τ * ‖c̃‖₁)`. -/
theorem noisyModel_sqpStep_le_neg_noisyStationarity {m n : ℕ} {β τ π : ℝ}
    {Jtilde : Matrix (Fin m) (Fin n) ℝ} (hJ : Function.Injective Jtildeᵀ.mulVec)
    (hτ1 : τ < 1) (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ)
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier Jtilde gtilde) ≤ π) :
    noisyModel gtilde ctilde Jtilde π (sqpStep β Jtilde gtilde ctilde) ≤
      -((1 / β) * l2Norm (tangentialProj Jtilde *ᵥ gtilde) ^ 2 + π * τ * l1Norm ctilde) := by
  let d := sqpStep β Jtilde gtilde ctilde
  let v := normalStep Jtilde ctilde
  let u := tangentialStep β Jtilde gtilde
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hfeas : ctilde + Jtilde *ᵥ d = 0 := mulVec_sqpStep_add_eq_zero hJ gtilde ctilde
  have hgu : gtilde ⬝ᵥ u = -(1 / β) * l2Norm (tangentialProj Jtilde *ᵥ gtilde) ^ 2 := by
    simp only [u, tangentialStep_def, dotProduct_smul, smul_eq_mul,
      dotProduct_tangentialProj_eq_l2Norm_sq hJ gtilde]
  have hsymm : ((Jtilde * Jtildeᵀ)⁻¹)ᵀ = (Jtilde * Jtildeᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hgv_eq : gtilde ⬝ᵥ v = -(leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde) := by
    have hneg : -(gtilde ⬝ᵥ v) = leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde := by
      rw [← dotProduct_neg, show -v = Jtildeᵀ *ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) by
        simp [v, normalStep_def, rightInverse_def, Matrix.mulVec_mulVec]]
      calc gtilde ⬝ᵥ (Jtildeᵀ *ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde))
          = (gtilde ᵥ* Jtildeᵀ) ⬝ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) := dotProduct_mulVec _ _ _
        _ = (Jtilde *ᵥ gtilde) ⬝ᵥ ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) := by
            rw [Matrix.vecMul_transpose]
        _ = ((Jtilde *ᵥ gtilde) ᵥ* (Jtilde * Jtildeᵀ)⁻¹) ⬝ᵥ ctilde := dotProduct_mulVec _ _ _
        _ = leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde := by
            nth_rw 1 [← hsymm]
            rw [Matrix.vecMul_transpose, leastSquaresMultiplier_def]
    linarith
  have hlam_le : linfNorm (leastSquaresMultiplier Jtilde gtilde) ≤ (1 - τ) * π := by
    have h1 := mul_le_mul_of_nonneg_left hπ h1τ.le
    rwa [one_div, mul_inv_cancel_left₀ h1τ.ne'] at h1
  have hgv : gtilde ⬝ᵥ v ≤ (1 - τ) * π * l1Norm ctilde := by
    calc gtilde ⬝ᵥ v = -(leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde) := hgv_eq
      _ ≤ |leastSquaresMultiplier Jtilde gtilde ⬝ᵥ ctilde| := neg_le_abs _
      _ ≤ linfNorm (leastSquaresMultiplier Jtilde gtilde) * l1Norm ctilde :=
          abs_dotProduct_le_linfNorm_mul_l1Norm _ _
      _ ≤ ((1 - τ) * π) * l1Norm ctilde :=
          mul_le_mul_of_nonneg_right hlam_le (l1Norm_nonneg _)
  have hgd : gtilde ⬝ᵥ d = gtilde ⬝ᵥ v + gtilde ⬝ᵥ u := by
    rw [show d = v + u from sqpStep_def _ _ _ _, dotProduct_add]
  rw [noisyModel_def, hfeas, l1Norm_zero, mul_zero, add_zero, hgd, hgu]
  linarith

/-- Nonpositivity of the noisy linear model at the SQP step when `0 < β`, `0 ≤ τ < 1`, and
`π ≥ (1 / (1 - τ)) * ‖λ̂‖_∞`. -/
theorem noisyModel_sqpStep_nonpos {m n : ℕ} {β τ π : ℝ}
    {Jtilde : Matrix (Fin m) (Fin n) ℝ} (hβ : 0 < β) (hJ : Function.Injective Jtildeᵀ.mulVec)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ)
    (hπ : (1 / (1 - τ)) * linfNorm (leastSquaresMultiplier Jtilde gtilde) ≤ π) :
    noisyModel gtilde ctilde Jtilde π (sqpStep β Jtilde gtilde ctilde) ≤ 0 := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
  have hπ0 : 0 ≤ π := (mul_nonneg (one_div_nonneg.mpr h1τ.le) (linfNorm_nonneg _)).trans hπ
  have hc0 : 0 ≤ l1Norm ctilde := l1Norm_nonneg _
  have hle := noisyModel_sqpStep_le_neg_noisyStationarity (β := β) hJ hτ1 gtilde ctilde hπ
  have hpos : 0 ≤ (1 / β) * l2Norm (tangentialProj Jtilde *ᵥ gtilde) ^ 2 + π * τ * l1Norm ctilde :=
    by positivity
  linarith

/-- Relaxed Armijo line-search acceptance inequality:
$\tilde\phi_\pi(x + \alpha d) \le \tilde\phi_\pi(x) + \nu \alpha \tilde\ell(x; d) + \epsilon_R$. -/
def RelaxedArmijo {m n : ℕ} (P : NoisyNLP m n) (π ν εR : ℝ) (x d : Fin n → ℝ) (α : ℝ) : Prop :=
  noisyMerit P.fTilde P.cTilde π (x + α • d) ≤
    noisyMerit P.fTilde P.cTilde π x +
      ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π d + εR

theorem relaxedArmijo_def {m n : ℕ} (P : NoisyNLP m n) (π ν εR : ℝ) (x d : Fin n → ℝ) (α : ℝ) :
    RelaxedArmijo P π ν εR x d α ↔
      noisyMerit P.fTilde P.cTilde π (x + α • d) ≤
        noisyMerit P.fTilde P.cTilde π x +
          ν * α * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π d + εR := Iff.rfl

/-- Backtracking halving line search starting from trial steplength `1`: `α = (1 / 2)^j` for the
least natural number `j` satisfying `RelaxedArmijo`. -/
def IsBacktrackingStep {m n : ℕ} (P : NoisyNLP m n) (π ν εR : ℝ)
    (x d : Fin n → ℝ) (α : ℝ) : Prop :=
  ∃ j : ℕ,
    α = (1 / 2 : ℝ) ^ j ∧
    RelaxedArmijo P π ν εR x d α ∧
    ∀ i < j, ¬ RelaxedArmijo P π ν εR x d ((1 / 2 : ℝ) ^ i)

theorem isBacktrackingStep_def {m n : ℕ} (P : NoisyNLP m n) (π ν εR : ℝ)
    (x d : Fin n → ℝ) (α : ℝ) :
    IsBacktrackingStep P π ν εR x d α ↔
      ∃ j : ℕ,
        α = (1 / 2 : ℝ) ^ j ∧
        RelaxedArmijo P π ν εR x d α ∧
        ∀ i < j, ¬ RelaxedArmijo P π ν εR x d ((1 / 2 : ℝ) ^ i) := Iff.rfl

section BacktrackingAPI

variable {m n : ℕ} {P : NoisyNLP m n} {π ν εR : ℝ} {x d : Fin n → ℝ} {α : ℝ}

/-- Every backtracking steplength is strictly positive. -/
theorem IsBacktrackingStep.pos (h : IsBacktrackingStep P π ν εR x d α) : 0 < α := by
  obtain ⟨j, rfl, _, _⟩ := h
  positivity

/-- Every backtracking steplength satisfies `α ≤ 1`. -/
theorem IsBacktrackingStep.le_one (h : IsBacktrackingStep P π ν εR x d α) : α ≤ 1 := by
  obtain ⟨j, rfl, _, _⟩ := h
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Every backtracking steplength satisfies the relaxed Armijo inequality. -/
theorem IsBacktrackingStep.relaxedArmijo (h : IsBacktrackingStep P π ν εR x d α) :
    RelaxedArmijo P π ν εR x d α := by
  obtain ⟨_, _, hacc, _⟩ := h
  exact hacc

/-- If the unit steplength `1` satisfies relaxed Armijo, backtracking selects `α = 1`. -/
theorem IsBacktrackingStep.eq_one_of_relaxedArmijo_one (h : IsBacktrackingStep P π ν εR x d α)
    (h1 : RelaxedArmijo P π ν εR x d 1) : α = 1 := by
  obtain ⟨j, rfl, _, hmin⟩ := h
  cases j with
  | zero => simp
  | succ i =>
      exfalso
      exact hmin 0 (Nat.succ_pos i) (by simpa using h1)

/-- **Backtracking steplength lower bound**: if every trial step `t ∈ (0, 1]` with `t < α₀`
satisfies `RelaxedArmijo`, then any backtracking step satisfies `min 1 (α₀ / 2) ≤ α`. -/
theorem IsBacktrackingStep.ge_of_forall_lt (h : IsBacktrackingStep P π ν εR x d α)
    {α₀ : ℝ} (hacc : ∀ t, 0 < t → t ≤ 1 → t < α₀ → RelaxedArmijo P π ν εR x d t) :
    min 1 (α₀ / 2) ≤ α := by
  obtain ⟨j, rfl, _, hmin⟩ := h
  cases j with
  | zero =>
      simp only [pow_zero]
      exact min_le_left _ _
  | succ i =>
      have hfail : ¬ RelaxedArmijo P π ν εR x d ((1 / 2 : ℝ) ^ i) := hmin i (Nat.lt_succ_self i)
      have hpos : 0 < (1 / 2 : ℝ) ^ i := by positivity
      have hle1 : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hge : α₀ ≤ (1 / 2 : ℝ) ^ i := by
        by_contra hlt
        push Not at hlt
        exact hfail (hacc _ hpos hle1 hlt)
      have hhalf : α₀ / 2 ≤ (1 / 2 : ℝ) ^ (i + 1) := by
        rw [pow_succ]
        linarith
      exact (min_le_right _ _).trans hhalf

/-- Existence of a backtracking step whenever some dyadic trial step `(1 / 2)^j` is accepted. -/
theorem exists_backtrackingStep_of_exists_pow
    (hex : ∃ j : ℕ, RelaxedArmijo P π ν εR x d ((1 / 2 : ℝ) ^ j)) :
    ∃ α : ℝ, IsBacktrackingStep P π ν εR x d α := by
  classical
  refine ⟨(1 / 2 : ℝ) ^ Nat.find hex, Nat.find hex, rfl, Nat.find_spec hex, fun i hi ↦ ?_⟩
  exact Nat.find_min hex hi

/-- Existence of a backtracking step whenever all `t ∈ (0, 1]` below a positive threshold `α₀`
satisfy `RelaxedArmijo`. -/
theorem exists_backtrackingStep_of_forall_lt {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hacc : ∀ t, 0 < t → t ≤ 1 → t < α₀ → RelaxedArmijo P π ν εR x d t) :
    ∃ α : ℝ, IsBacktrackingStep P π ν εR x d α := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hα₀ (by norm_num : (1 / 2 : ℝ) < 1)
  exact exists_backtrackingStep_of_exists_pow
    ⟨j, hacc _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hj⟩

/-- **Backtracking termination under continuous noisy oracles**: if `P.fTilde` and each component
`P.cTilde · i` are continuous at `x` and `0 < εR`, then a backtracking step exists. -/
theorem exists_backtrackingStep_of_continuousAt
    (hf : ContinuousAt P.fTilde x) (hc : ∀ i, ContinuousAt (fun z ↦ P.cTilde z i) x)
    (hεR : 0 < εR) :
    ∃ α : ℝ, IsBacktrackingStep P π ν εR x d α := by
  let g : ℝ → ℝ := fun t ↦
    noisyMerit P.fTilde P.cTilde π (x + t • d) - noisyMerit P.fTilde P.cTilde π x -
      ν * t * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π d
  have hline : ContinuousAt (fun t : ℝ ↦ x + t • d) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hline0 : x + (0 : ℝ) • d = x := by simp
  have hf_comp : ContinuousAt (fun t : ℝ ↦ P.fTilde (x + t • d)) 0 := by
    have hf' : ContinuousAt P.fTilde (x + (0 : ℝ) • d) := by rwa [hline0]
    exact ContinuousAt.comp (f := fun t : ℝ ↦ x + t • d) (g := P.fTilde) hf' hline
  have hc_term : ∀ i : Fin m, ContinuousAt (fun t : ℝ ↦ |P.cTilde (x + t • d) i|) 0 := fun i ↦ by
    have hci : ContinuousAt (fun z ↦ P.cTilde z i) (x + (0 : ℝ) • d) := by rw [hline0]; exact hc i
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ x + t • d) (g := fun z ↦ P.cTilde z i)
      hci hline).abs
  have hc_comp : ContinuousAt (fun t : ℝ ↦ l1Norm (P.cTilde (x + t • d))) 0 := by
    have hsum : (fun t : ℝ ↦ l1Norm (P.cTilde (x + t • d))) =
        fun t ↦ ∑ i : Fin m, |P.cTilde (x + t • d) i| := by
      ext t; exact l1Norm_def _
    rw [hsum]
    have hfin : ∀ s : Finset (Fin m), ContinuousAt (fun t : ℝ ↦ ∑ i ∈ s, |P.cTilde (x + t • d) i|)
        0 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0)
      | @insert a s ha ih =>
          have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, |P.cTilde (x + t • d) i|) =
              fun t ↦ |P.cTilde (x + t • d) a| + ∑ i ∈ s, |P.cTilde (x + t • d) i| := by
            ext t; exact Finset.sum_insert ha
          rw [heq]
          exact (hc_term a).add ih
    exact hfin Finset.univ
  have hmerit : ContinuousAt (fun t : ℝ ↦ noisyMerit P.fTilde P.cTilde π (x + t • d)) 0 := by
    have heq : (fun t : ℝ ↦ noisyMerit P.fTilde P.cTilde π (x + t • d)) =
        fun t ↦ P.fTilde (x + t • d) + π * l1Norm (P.cTilde (x + t • d)) := by
      ext t; exact noisyMerit_def _ _ _ _
    rw [heq]
    exact hf_comp.add (continuousAt_const.mul hc_comp)
  have hg_cont : ContinuousAt g 0 :=
    (hmerit.sub continuousAt_const).sub
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
  have hg0 : g 0 = 0 := by simp [g]
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun j : ℕ ↦ g ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa only [hg0, Function.comp_def] using hg_cont.tendsto.comp hpow
  have hev : ∀ᶠ j in atTop, g ((1 / 2 : ℝ) ^ j) < εR :=
    hlim.eventually (gt_mem_nhds hεR)
  obtain ⟨j, hj⟩ := hev.exists
  refine exists_backtrackingStep_of_exists_pow ⟨j, ?_⟩
  rw [relaxedArmijo_def]
  dsimp only [g] at hj
  linarith

/-- **Backtracking termination under strict relaxation margin**: even without continuity of
`P.fTilde` or `P.cTilde`, smoothness, bounded noise, `0 ≤ π`, and `2 * meritError P π < εR`
guarantee the existence of a backtracking step. -/
theorem exists_backtrackingStep_of_strict_relaxation (hLip : HasLipschitzSmoothness P)
    (hNoise : HasBoundedNoise P) (hπ : 0 ≤ π) (hεR : 2 * meritError P π < εR) :
    ∃ α : ℝ, IsBacktrackingStep P π ν εR x d α := by
  let a : ℝ := exactModel P.f P.c π x d - ν * noisyModel (P.gTilde x) (P.cTilde x) (P.JTilde x) π d
  let b : ℝ := (1 / 2 : ℝ) * totalLipschitz P π * l2Norm d ^ 2
  let q : ℝ → ℝ := fun t ↦ t * a + b * t ^ 2
  have hq_cont : ContinuousAt q 0 :=
    (continuousAt_id.mul continuousAt_const).add (continuousAt_const.mul (continuousAt_id.pow 2))
  have hq0 : q 0 = 0 := by simp [q]
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun j : ℕ ↦ q ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa only [hq0, Function.comp_def] using hq_cont.tendsto.comp hpow
  have hmargin : 0 < εR - 2 * meritError P π := sub_pos.mpr hεR
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hmargin)).exists
  refine exists_backtrackingStep_of_exists_pow ⟨j, ?_⟩
  rw [relaxedArmijo_def]
  have ht0 : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
  have ht1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hmerit := noisyMerit_sub_le_exactMerit_sub_add hNoise hπ (x + (1 / 2 : ℝ) ^ j • d) x
  have hdesc := exactMerit_descent_lemma_unit hLip hπ ht0 ht1 x d
  rw [← totalLipschitz_def] at hdesc
  dsimp only [q, a, b] at hj
  linarith

end BacktrackingAPI

end Backtracking

/-! ### 3. Algorithm 1 Trajectory Specification -/

section AlgorithmTrajectory

/-- Full trajectory specification of the noise-tolerant equality-constrained SQP iteration:
parameters `τ, ν ∈ (0, 1)`, penalty sequence updated via `IsPenaltySequence`, positive Hessian
scalars `β k`, backtracking halving steplengths `α k` for the relaxed Armijo condition with
`εR = 2 * meritError P (π k)`, and SQP iterate updates `x (k + 1) = x k + α k • d k`. -/
def IsAlgorithmTrajectory {m n : ℕ} (P : NoisyNLP m n) (πInit τ ν : ℝ)
    (x : ℕ → Fin n → ℝ) (β π α : ℕ → ℝ) : Prop :=
  0 < τ ∧ τ < 1 ∧ 0 < ν ∧ ν < 1 ∧
    IsPenaltySequence P τ πInit x π ∧
    (∀ k, 0 < β k) ∧
    (∀ k, IsBacktrackingStep P (π k) ν (2 * meritError P (π k)) (x k)
      (sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) (α k)) ∧
    (∀ k, x (k + 1) =
      x k + α k • sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k)))

theorem isAlgorithmTrajectory_def {m n : ℕ} (P : NoisyNLP m n) (πInit τ ν : ℝ)
    (x : ℕ → Fin n → ℝ) (β π α : ℕ → ℝ) :
    IsAlgorithmTrajectory P πInit τ ν x β π α ↔
      0 < τ ∧ τ < 1 ∧ 0 < ν ∧ ν < 1 ∧
        IsPenaltySequence P τ πInit x π ∧
        (∀ k, 0 < β k) ∧
        (∀ k, IsBacktrackingStep P (π k) ν (2 * meritError P (π k)) (x k)
          (sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) (α k)) ∧
        (∀ k, x (k + 1) =
          x k + α k • sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) :=
  Iff.rfl

section AlgorithmTrajectoryAPI

variable {m n : ℕ} {P : NoisyNLP m n} {πInit τ ν : ℝ}
variable {x : ℕ → Fin n → ℝ} {β π α : ℕ → ℝ}

theorem IsAlgorithmTrajectory.tau_pos (h : IsAlgorithmTrajectory P πInit τ ν x β π α) :
    0 < τ := h.1

theorem IsAlgorithmTrajectory.tau_lt_one (h : IsAlgorithmTrajectory P πInit τ ν x β π α) :
    τ < 1 := h.2.1

theorem IsAlgorithmTrajectory.nu_pos (h : IsAlgorithmTrajectory P πInit τ ν x β π α) :
    0 < ν := h.2.2.1

theorem IsAlgorithmTrajectory.nu_lt_one (h : IsAlgorithmTrajectory P πInit τ ν x β π α) :
    ν < 1 := h.2.2.2.1

theorem IsAlgorithmTrajectory.penaltySequence (h : IsAlgorithmTrajectory P πInit τ ν x β π α) :
    IsPenaltySequence P τ πInit x π := h.2.2.2.2.1

theorem IsAlgorithmTrajectory.beta_pos (h : IsAlgorithmTrajectory P πInit τ ν x β π α) (k : ℕ) :
    0 < β k := h.2.2.2.2.2.1 k

theorem IsAlgorithmTrajectory.backtrackingStep (h : IsAlgorithmTrajectory P πInit τ ν x β π α)
    (k : ℕ) :
    IsBacktrackingStep P (π k) ν (2 * meritError P (π k)) (x k)
      (sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) (α k) :=
  h.2.2.2.2.2.2.1 k

theorem IsAlgorithmTrajectory.iter_succ (h : IsAlgorithmTrajectory P πInit τ ν x β π α) (k : ℕ) :
    x (k + 1) = x k + α k • sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k)) :=
  h.2.2.2.2.2.2.2 k

/-- Every steplength along a noise-tolerant SQP trajectory is strictly positive. -/
theorem IsAlgorithmTrajectory.step_pos (h : IsAlgorithmTrajectory P πInit τ ν x β π α) (k : ℕ) :
    0 < α k :=
  (h.backtrackingStep k).pos

/-- Every steplength along a noise-tolerant SQP trajectory satisfies `α k ≤ 1`. -/
theorem IsAlgorithmTrajectory.step_le_one (h : IsAlgorithmTrajectory P πInit τ ν x β π α)
    (k : ℕ) : α k ≤ 1 :=
  (h.backtrackingStep k).le_one

/-- Every iterate along a noise-tolerant SQP trajectory satisfies the relaxed Armijo inequality. -/
theorem IsAlgorithmTrajectory.relaxedArmijo (h : IsAlgorithmTrajectory P πInit τ ν x β π α)
    (k : ℕ) :
    RelaxedArmijo P (π k) ν (2 * meritError P (π k)) (x k)
      (sqpStep (β k) (P.JTilde (x k)) (P.gTilde (x k)) (P.cTilde (x k))) (α k) :=
  (h.backtrackingStep k).relaxedArmijo

end AlgorithmTrajectoryAPI

end AlgorithmTrajectory

end Papers.arxiv_2110_04355

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.AlgoCoeff
public import Papers.arxiv_2104_11895.GradientDescent
public import Papers.arxiv_2104_11895.Perturbation
public import Papers.arxiv_2104_11895.Generalization

import Mathlib.Tactic

/-!
# Polynomial-Time Training Algorithm Trajectory and Termination Claims (`algo::main`)

Formalization of Algorithm `algo::main`, `algo::perturb`, inner GD stopping time `innerGDStopTime`,
and Claims `claim::algo::1` and `claim::algo::2` (plus inner-GD step-count bounds) from Section 4
and Appendix H (`text.tex:598-661, 1933-2098, 2125-2127`) of *Achieving Small Test Error in Mildly
Overparameterized Neural Networks* (`arXiv:2104.11895v1`). Generalization and runtime results
(`thm::algo`, `cor::1`) live in `AlgorithmConvergence.lean`, and FNN random-feature optimization
(`algo::opt`, `cor::2`) lives in `FastAlgorithm.lean`.

## Formalization Notes

- `algo::main` (`text.tex:603`): `K = max{⌈L_n(θ(0); λ(0)), 2n⌉}` allows `k₀ = K` when
  `L_init ∈ ℕ` (`2n ≤ L_init`), dipping below `λ₀ / 2`. `K = max (⌊L_init⌋₊ + 1) (2 * n)` ensures
  `L_init < K`, `k₀ < K`, and `λ(k) ∈ [λ₀/2, λ₀]^m`.
- `algo::perturb` (`text.tex:657`): writes `a_r(k+1) = a_r(k), u_r(k+1) = u_r(k) for r ≠ s`
  (conflating neuron index `r` with template index `s` and pre-GD `a_r(k)` with post-GD `α_r(T_k)`).
  The algorithm preserves the post-GD iterates `a_mid r` and `u_r(k)` for `r ≠ j₀`.
- `cor::1` (`text.tex:735, 2125-2127`): inner GD complexity inherits `√n · L_n` and `λ₀` fixes
  (`144 L_k M_k · 256 K² n / λ₀²`, summing to `O(n^{3/2} K^5 / λ₀²)` for `λ₀ ≤ K`).
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory Metric Set Filter Topology TauCeti TauCeti.Probability

namespace Papers.arxiv_2104_11895

/-! ### 1. Outer Budget, Inner Stopping Time, and Algorithm Loop (`algo::main`) -/

/-- Repaired outer iteration budget `K = max (⌊L_init⌋₊ + 1) (2 * n)` (`text.tex:603`). -/
@[nolint defsWithUnderscore]
def algoOuterBudget {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) : ℕ :=
  max (Nat.floor (balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀) + 1) (2 * n)

lemma algoOuterBudget_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) :
    algoOuterBudget ℓ φ x y lambda0 u₀ a₀ =
      max (Nat.floor (balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀) + 1) (2 * n) := by
  rw [algoOuterBudget]

lemma algoOuterBudget_pos {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) :
    0 < algoOuterBudget ℓ φ x y lambda0 u₀ a₀ := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

lemma two_mul_le_algoOuterBudget {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) :
    2 * n ≤ algoOuterBudget ℓ φ x y lambda0 u₀ a₀ := le_max_right _ _

lemma balancedEmpiricalLoss_lt_algoOuterBudget {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) :
    balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀ <
      (algoOuterBudget ℓ φ x y lambda0 u₀ a₀ : ℝ) :=
  (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast le_max_left _ (2 * n))

/-- Repaired GD step size `η_k = 1 / (72 max(√n · L_k, 2n, λ₀))`. -/
@[nolint defsWithUnderscore]
def gdStepSize {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) : ℝ :=
  1 / (72 * max (Real.sqrt (n : ℝ) * balancedEmpiricalLoss ℓ φ x y lam u a₀)
    (max (2 * (n : ℝ)) lambda0))

lemma gdStepSize_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) :
    gdStepSize ℓ φ x y lambda0 lam u a₀ = 1 / (72 * max (Real.sqrt (n : ℝ) *
      balancedEmpiricalLoss ℓ φ x y lam u a₀) (max (2 * (n : ℝ)) lambda0)) := by rw [gdStepSize]

/-- Upper budget `T_max` for inner gradient descent steps (`text.tex:2125`). -/
@[nolint defsWithUnderscore]
def innerGDMaxSteps {d n m : ℕ} (K : ℕ) (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) : ℕ :=
  let L_start := balancedEmpiricalLoss ℓ φ x y lam u a₀
  let M_gd := max (Real.sqrt (n : ℝ) * L_start) (max (2 * (n : ℝ)) lambda0)
  Nat.floor (144 * L_start * M_gd * (256 * (K : ℝ) ^ 2 * (n : ℝ)) / lambda0 ^ 2) + 1

lemma innerGDMaxSteps_def {d n m : ℕ} (K : ℕ) (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) :
    innerGDMaxSteps K ℓ φ x y lambda0 lam u a₀ =
      let L_start := balancedEmpiricalLoss ℓ φ x y lam u a₀
      let M_gd := max (Real.sqrt (n : ℝ) * L_start) (max (2 * (n : ℝ)) lambda0)
      Nat.floor (144 * L_start * M_gd * (256 * (K : ℝ) ^ 2 * (n : ℝ)) / lambda0 ^ 2) + 1 := by
  rw [innerGDMaxSteps]

/-- First time `t` along `gdIterate` at which `‖∇_a L_n(a(t))‖₂ ≤ λ₀ / (16 K √n)`. -/
@[nolint defsWithUnderscore]
def innerGDStopTime {d n m : ℕ} (K : ℕ) (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let eta := gdStepSize ℓ φ x y lambda0 lam u a₀
  let P : ℕ → Prop := fun t ↦ ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u
    (gdIterate ℓ φ x y lam u eta a₀ t))‖ ≤ lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))
  if h : ∃ t : ℕ, P t then Nat.find h else 0

private lemma innerGDStopTime_lt_and_spec {d n m K : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1) {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, ‖x i‖ ≤ 1) {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1) {lambda0 : ℝ}
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0) {lam : Fin m → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc (lambda0 / 2) lambda0) (a₀ : Fin m → ℝ) :
    let T := innerGDStopTime K ℓ φ x y lambda0 lam u a₀
    let a_mid := gdIterate ℓ φ x y lam u (gdStepSize ℓ φ x y lambda0 lam u a₀) a₀ T
    let L_start := balancedEmpiricalLoss ℓ φ x y lam u a₀
    let M_gd := max (Real.sqrt (n : ℝ) * L_start) (max (2 * (n : ℝ)) lambda0)
    T < innerGDMaxSteps K ℓ φ x y lambda0 lam u a₀ ∧
    (T : ℝ) ≤ 144 * L_start * M_gd * (256 * (K : ℝ) ^ 2 * (n : ℝ)) / lambda0 ^ 2 ∧
    ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a_mid)‖ ≤
      lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)) ∧
    balancedEmpiricalLoss ℓ φ x y lam u a_mid ≤ L_start ∧ (∀ j, sgn (a_mid j) = sgn (a₀ j)) := by
  classical
  intro T a_mid L_start M_gd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlam0_pos : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr hn_pos) hlam0
  have hL_nn : 0 ≤ L_start := add_nonneg (Finset.sum_nonneg fun _ _ ↦ hLoss.nonneg _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by linarith [(hlam j).1]) (sq_nonneg _))
  have hM_pos : 0 < M_gd :=
    lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hgd := gradient_descent_repaired hLoss hφ hx hy hu hlam0 hlam a₀
  set T_max := innerGDMaxSteps K ℓ φ x y lambda0 lam u a₀
  have hTmax_pos : 0 < T_max := by dsimp [T_max]; rw [innerGDMaxSteps_def]; exact Nat.succ_pos _
  let traj := gdIterate ℓ φ x y lam u (gdStepSize ℓ φ x y lambda0 lam u a₀) a₀
  let gnorm := fun t ↦ ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u (traj t))‖
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hTmax_pos))
    (fun t : Fin T_max ↦ gnorm t.1 ^ 2)
  set thresh := lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))
  have hthresh_sq : thresh ^ 2 = lambda0 ^ 2 / (256 * (K : ℝ) ^ 2 * (n : ℝ)) := by
    dsimp [thresh]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
  have hbound_Tmax : 144 * L_start * M_gd / (T_max : ℝ) ≤ thresh ^ 2 := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · rw [← hL0]; norm_num; rw [hthresh_sq]; positivity
    · have hX_lt : 144 * L_start * M_gd * (256 * (K : ℝ) ^ 2 * n) / lambda0 ^ 2 < T_max := by
        dsimp [T_max]; rw [innerGDMaxSteps_def]; push_cast; exact Nat.lt_floor_add_one _
      rw [show 144 * L_start * M_gd * (256 * (K : ℝ) ^ 2 * n) / lambda0 ^ 2 =
          (144 * L_start * M_gd) / thresh ^ 2 by rw [hthresh_sq]; field_simp,
        div_lt_iff₀ (by rw [hthresh_sq]; positivity)] at hX_lt
      exact (div_le_iff₀ (Nat.cast_pos.mpr hTmax_pos)).mpr (by linarith [hX_lt])
  have ht₀_grad : gnorm t₀.1 ≤ thresh := by
    have hsqrt := Real.sqrt_le_sqrt ((ht₀ ▸ hgd.2.2 T_max hTmax_pos).trans hbound_Tmax)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  have hex : ∃ t : ℕ, gnorm t ≤ thresh := ⟨t₀.1, ht₀_grad⟩
  have hT_eq : T = Nat.find hex := by
    dsimp [T, innerGDStopTime, thresh]; split_ifs with h'
    · rfl
    · exact absurd hex h'
  have hT_lt : T < T_max := lt_of_le_of_lt (hT_eq ▸ Nat.find_min' hex ht₀_grad) t₀.2
  have hT_floor : (T : ℝ) ≤ 144 * L_start * M_gd * (256 * (K : ℝ) ^ 2 * n) / lambda0 ^ 2 := by
    have hT_lt' := hT_lt; dsimp [T_max] at hT_lt'; rw [innerGDMaxSteps_def] at hT_lt'
    dsimp only [L_start, M_gd] at hT_lt' ⊢
    exact le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hT_lt') (Nat.floor_le (by positivity))
  have hL_le : balancedEmpiricalLoss ℓ φ x y lam u a_mid ≤ L_start := by
    have h2 := hgd.2.1 T
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u
        (gdIterate ℓ φ x y lam u (1 / (72 * M_gd)) a₀ t))‖ ^ 2 / (144 * M_gd) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp only [a_mid, L_start, M_gd] at h2 ⊢; rw [gdStepSize_def]; linarith
  refine ⟨hT_lt, hT_floor, ?_, hL_le, fun j ↦ ?_⟩
  · have hsp := Nat.find_spec hex; dsimp only [gnorm, a_mid, traj] at hsp ⊢; rwa [← hT_eq] at hsp
  · have h1 := (hgd.1 T j).1; rw [gdIterate_zero] at h1
    dsimp only [a_mid, M_gd] at h1 ⊢; rw [gdStepSize_def]; exact h1

private def algoStep {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (st : (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) × Bool) :
    (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) × Bool :=
  let _ := Classical.propDecidable
  if st.2.2.2 then st else
    let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    let lam_cur := algoCoeffUpdate (algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀) hφ hm x y
      st.2.2.1 st.2.1 st.1 hlambda0
    let a_mid := gdIterate ℓ φ x y lam_cur st.2.1 (gdStepSize ℓ φ x y lambda0 lam_cur st.2.1
      st.2.2.1) st.2.2.1 (innerGDStopTime K ℓ φ x y lambda0 lam_cur st.2.1 st.2.2.1)
    let θ_mid := mkBalancedParams a_mid st.2.1
    if hstop : ∀ s : Fin (d - r + 1), dualCorr ℓ φ x y θ_mid (φ s.1) (findDir s θ_mid) ≤ 5 * lambda0
    then (lam_cur, st.2.1, a_mid, true)
    else
      let hnot : ∃ s, 5 * lambda0 < dualCorr ℓ φ x y θ_mid (φ s.1) (findDir s θ_mid) := by
        have h := not_forall.mp hstop; simp only [not_le] at h; exact h
      let s₀ := Classical.choose hnot
      let hne : (blockIndices d r m s₀).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos n) (card_blockIndices_ge hm s₀))
      let j₀ := Classical.choose ((blockIndices d r m s₀).exists_min_image (|a_mid ·|) hne)
      let v₀ := findDir s₀ θ_mid
      let S := ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ_mid (x i))) * y i *
        relu ⟪v₀, maskProd (x i) (φ s₀.1)⟫_ℝ
      (lam_cur, perturbNeuronU st.2.1 j₀ S v₀, perturbNeuronA a_mid j₀ lambda0 S, false)

/-- Outer-loop trajectory `(λ_prev, u_k, a_k, done_k)` for Algorithm `algo::main`. -/
@[nolint defsWithUnderscore]
def algoStateSeq {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) :
    ℕ → (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) × Bool
  | 0 => (fun _ ↦ lambda0, u₀, a₀, false)
  | k + 1 => algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
      (algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k)

/-- Outer stopping iteration index `k₀` at which `algo::perturb` terminates. -/
@[nolint defsWithUnderscore]
def algoStopIndex {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) : ℕ :=
  @dite ℕ
    (∃ k : ℕ, (algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1)).2.2.2 = true)
    (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- Updated regularization vector `λ(k)` produced by `algo::coeff` at outer step `k`. -/
@[nolint defsWithUnderscore]
def algoLamAt {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : Fin m → ℝ :=
  (algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1)).1

/-- Balanced regularized empirical loss `L_n(θ(k); λ(k))` at the start of GD in iteration `k`. -/
@[nolint defsWithUnderscore]
def algoLossAt {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ :=
  let st := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k
  balancedEmpiricalLoss ℓ φ x y (algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k)
    st.2.1 st.2.2.1

/-- Number of inner GD steps `T_k` executed at outer iteration `k`. -/
@[nolint defsWithUnderscore]
def algoGDTimeAt {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℕ :=
  let st := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k
  innerGDStopTime (algoOuterBudget ℓ φ x y lambda0 u₀ a₀) ℓ φ x y lambda0
    (algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k) st.2.1 st.2.2.1

/-- Maximum per-iteration GD step count `max_{k ≤ k₀} T_k`. -/
@[nolint defsWithUnderscore]
def algoMaxGDTime {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) : ℕ :=
  (Finset.range (algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir + 1)).sup
    (algoGDTimeAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir)

/-- Total number of inner GD steps `∑_{k=0}^{k₀} T_k` executed by Algorithm `algo::main`. -/
@[nolint defsWithUnderscore]
def algoTotalGDSteps {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) : ℕ :=
  ∑ k ∈ Finset.range (algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir + 1),
    algoGDTimeAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k

/-- Output parameter vector `θ* = Θ(k₀, T_{k₀})` produced by Algorithm `algo::main`. -/
@[nolint defsWithUnderscore]
def algoOutput {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) :
    NetParams d m :=
  let st1 := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    (algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir + 1)
  mkBalancedParams st1.2.2.1 st1.2.1

/-- Final regularizer vector `λ* = λ(k₀)` at termination of Algorithm `algo::main`. -/
@[nolint defsWithUnderscore]
def algoOutputLam {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) :
    Fin m → ℝ :=
  algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    (algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir)

/-! ### 2. Convergence, Dual Guarantees, and GD Complexity (`claim::algo::1`, `claim::algo::2`) -/

private lemma norm_gradA_le_of_balancedGrad_le {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) {bd : ℝ}
    (h : ‖WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a)‖ ≤ bd) :
    ‖WithLp.toLp 2 (gradA ℓ φ x y lam (mkBalancedParams a u))‖ ≤ bd / 2 := by
  have heq : WithLp.toLp 2 (balancedGrad ℓ φ x y lam u a) =
      (2 : ℝ) • WithLp.toLp 2 (gradA ℓ φ x y lam (mkBalancedParams a u)) := by
    ext j; exact gradA_mkBalancedParams_eq_half_balancedGrad ℓ φ x y lam u a j
  rw [heq, norm_smul, Real.norm_of_nonneg zero_le_two] at h; linarith

private lemma min_abs_block_le_of_gradA_le {d r n m K : ℕ} (hn : 0 < n) (hK : 0 < K)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {ℓ : ℝ → ℝ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) {lambda0 : ℝ}
    (hlambda0 : 0 < lambda0) {a_start a_mid : Fin m → ℝ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (lam_old : Fin m → ℝ) (hsgn : ∀ j : Fin m, sgn (a_mid j) = sgn (a_start j))
    (hgrad : ‖WithLp.toLp 2 (gradA ℓ φ x y (algoCoeffUpdate hK hφ hm x y a_start u lam_old
      hlambda0) (mkBalancedParams a_mid u))‖ ≤ lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)))
    (s₀ : Fin (d - r + 1)) (j₀ : Fin m)
    (hj₀_min : ∀ j ∈ blockIndices d r m s₀, |a_mid j₀| ≤ |a_mid j|) :
    |a_mid j₀| ≤ 1 / Real.sqrt (4 * (n : ℝ)) := by
  let lam_cur := algoCoeffUpdate hK hφ hm x y a_start u lam_old hlambda0
  let p : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet φ (mkBalancedParams a_mid u) (x i)))
  have hgrad_coord : ∀ j ∈ blockIndices d r m s₀,
      gradA ℓ φ x y lam_cur (mkBalancedParams a_mid u) j = (lam_cur j - sgn (a_start j) *
        ∑ i, p i * y i * relu (sgn (a_start j) * ⟪u j, maskProd (x i) (φ s₀.1)⟫_ℝ)) * a_mid j :=
    fun j hj ↦ by
      have hphi : φ j.1 = φ s₀.1 := by
        rw [isPeriodicMaskSeries_mod hφ j.1, (mem_blockIndices s₀ j).mp hj]
      rw [gradA_apply, mkBalancedParams_a, mkBalancedParams_w]
      have hsum : (∑ i : Fin n, p i * y i * relu ⟪a_mid j • u j, maskProd (x i) (φ j.1)⟫_ℝ) =
          (sgn (a_start j) * ∑ i : Fin n, p i * y i *
            relu (sgn (a_start j) * ⟪u j, maskProd (x i) (φ s₀.1)⟫_ℝ)) * a_mid j := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, hphi, relu_mul_eq_abs_mul, hsgn j]
        rcases lt_trichotomy (a_mid j) 0 with ha | ha0 | ha
        · rw [abs_of_neg ha, show sgn (a_start j) = -1 from hsgn j ▸ sgn_neg ha]; ring
        · simp [ha0]
        · rw [abs_of_pos ha, show sgn (a_start j) = 1 from hsgn j ▸ sgn_pos ha]; ring
      change lam_cur j * a_mid j - _ = _; rw [hsum]; ring
  have hblock_le : ∑ j ∈ blockIndices d r m s₀,
      gradA ℓ φ x y lam_cur (mkBalancedParams a_mid u) j ^ 2 ≤
      ‖WithLp.toLp 2 (gradA ℓ φ x y lam_cur (mkBalancedParams a_mid u))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hblock_ge : (a_mid j₀) ^ 2 * (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
      ∑ j ∈ blockIndices d r m s₀, gradA ℓ φ x y lam_cur (mkBalancedParams a_mid u) j ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (algoCoeffUpdate_dist_sq hK hφ hm x y a_start u lam_old
      hlambda0 s₀ p) (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (Finset.sum_congr rfl fun j hj ↦ by rw [hgrad_coord j hj, mul_pow])
    rw [mul_comm ((a_mid j₀) ^ 2)]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs (a_mid j₀), ← sq_abs (a_mid j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hj₀_min j hj) 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmul_sq : (a_mid j₀) ^ 2 * (lambda0 / (8 * (K : ℝ))) ^ 2 ≤
      (1 / (4 * (n : ℝ))) * (lambda0 / (8 * (K : ℝ))) ^ 2 := by
    refine (hblock_ge.trans (hblock_le.trans (pow_le_pow_left₀ (norm_nonneg _) hgrad 2))).trans_eq
      ?_
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp; norm_num
  have hsqrt := Real.sqrt_le_sqrt (le_of_mul_le_mul_right hmul_sq (by positivity))
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

private lemma algoStep_fst_of_not_done {d r n m : ℕ} {ℓ : ℝ → ℝ} {φ : ℕ → Fin d → ℝ}
    {hφ : IsPeriodicMaskSeries d r φ} {hm : (n + 1) * (d - r + 1) ≤ m}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lambda0 : ℝ} {hlambda0 : 0 < lambda0}
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} {a₀ : Fin m → ℝ}
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    {st : (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) × Bool}
    (h : st.2.2.2 = false) :
    (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st).1 = algoCoeffUpdate
      (algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀) hφ hm x y st.2.2.1 st.2.1 st.1 hlambda0 := by
  dsimp [algoStep]; split_ifs <;> simp_all

private lemma algoStep_of_not_done {d r n m : ℕ} {ℓ : ℝ → ℝ} {φ : ℕ → Fin d → ℝ}
    {hφ : IsPeriodicMaskSeries d r φ} {hm : (n + 1) * (d - r + 1) ≤ m}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lambda0 : ℝ} {hlambda0 : 0 < lambda0}
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} {a₀ : Fin m → ℝ}
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    {st : (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) × Bool}
    (h : st.2.2.2 = false) :
    let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    let lam_cur := algoCoeffUpdate (algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀) hφ hm x y
      st.2.2.1 st.2.1 st.1 hlambda0
    let a_mid := gdIterate ℓ φ x y lam_cur st.2.1 (gdStepSize ℓ φ x y lambda0 lam_cur st.2.1
      st.2.2.1) st.2.2.1 (innerGDStopTime K ℓ φ x y lambda0 lam_cur st.2.1 st.2.2.1)
    let θ_mid := mkBalancedParams a_mid st.2.1
    ((∀ s, dualCorr ℓ φ x y θ_mid (φ s.1) (findDir s θ_mid) ≤ 5 * lambda0) ∧
      algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st =
        (lam_cur, st.2.1, a_mid, true)) ∨
    (∃ (s₀ : Fin (d - r + 1)) (j₀ : Fin m),
      5 * lambda0 < dualCorr ℓ φ x y θ_mid (φ s₀.1) (findDir s₀ θ_mid) ∧
      j₀ ∈ blockIndices d r m s₀ ∧ (∀ j ∈ blockIndices d r m s₀, |a_mid j₀| ≤ |a_mid j|) ∧
      let v₀ := findDir s₀ θ_mid
      let S := ∑ i, deriv ℓ (-(y i * reluNet φ θ_mid (x i))) * y i *
        relu ⟪v₀, maskProd (x i) (φ s₀.1)⟫_ℝ
      algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st =
        (lam_cur, perturbNeuronU st.2.1 j₀ S v₀, perturbNeuronA a_mid j₀ lambda0 S, false)) := by
  classical
  intro K lam_cur a_mid θ_mid; dsimp [algoStep]; split_ifs with hdone hstop
  · exact absurd h (by simp [hdone])
  · exact Or.inl ⟨hstop, rfl⟩
  · have hnot := not_forall.mp hstop; simp only [not_le] at hnot
    let s₀ := Classical.choose hnot
    let hne : (blockIndices d r m s₀).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos n) (card_blockIndices_ge hm s₀))
    let hj₀ := Classical.choose_spec
      ((blockIndices d r m s₀).exists_min_image (|a_mid ·|) hne)
    exact Or.inr ⟨s₀, _, Classical.choose_spec hnot, hj₀.1, hj₀.2, rfl⟩

private lemma algoStep_false_descent {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ} (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {hlambda0 : 0 < lambda0} (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1)
    {st : (Fin m → ℝ) × (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → ℝ) × Bool}
    (hfalse : st.2.2.2 = false) (hu : ∀ j : Fin m, ‖st.2.1 j‖ = 1)
    (hlam_Icc : ∀ j : Fin m, algoCoeffUpdate (algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀) hφ hm
      x y st.2.2.1 st.2.1 st.1 hlambda0 j ∈ Set.Icc (lambda0 / 2) lambda0)
    (hnext_false : (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st).2.2.2 = false) :
    let hK := algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀
    let lam_cur := algoCoeffUpdate hK hφ hm x y st.2.2.1 st.2.1 st.1 hlambda0
    let st' := algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st
    (∀ j : Fin m, ‖st'.2.1 j‖ = 1) ∧ balancedEmpiricalLoss ℓ φ x y lam_cur st'.2.1 st'.2.2.1 ≤
      balancedEmpiricalLoss ℓ φ x y lam_cur st.2.1 st.2.2.1 - 1 := by
  intro hK lam_cur st'
  rcases algoStep_of_not_done (findDir := findDir) hfalse with ⟨_, htrue⟩ |
      ⟨s₀, j₀, hs₀, hj₀_mem, hj₀_min, hfalse_eq⟩
  · exfalso; rw [htrue] at hnext_false; simp at hnext_false
  · set K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    set a_mid := gdIterate ℓ φ x y lam_cur st.2.1 (gdStepSize ℓ φ x y lambda0 lam_cur st.2.1
      st.2.2.1) st.2.2.1 (innerGDStopTime K ℓ φ x y lambda0 lam_cur st.2.1 st.2.2.1)
    set θ_mid := mkBalancedParams a_mid st.2.1
    obtain ⟨_, _, hgrad_mid, hL_mid, hsgn_mid⟩ :=
      innerGDStopTime_lt_and_spec hn hK hLoss hφ.binary hx hy hu hlam0 hlam_Icc st.2.2.1
    have hgradA_le : ‖WithLp.toLp 2 (gradA ℓ φ x y lam_cur θ_mid)‖ ≤
        lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)) :=
      (norm_gradA_le_of_balancedGrad_le ℓ φ x y lam_cur st.2.1 a_mid hgrad_mid).trans
        (div_le_self (by positivity) one_le_two)
    have ha_j₀ := min_abs_block_le_of_gradA_le hn hK hφ hm x y hlambda0 st.2.1 st.1 hsgn_mid
      hgradA_le s₀ j₀ hj₀_min
    have hpert := perturbation_loss_decrease hn hLoss hφ.binary hx hy hlam0
      (fun j ↦ ⟨by linarith [(hlam_Icc j).1, hlambda0], (hlam_Icc j).2⟩) hu j₀ ha_j₀
      (hdir_unit s₀ θ_mid).le
    rw [show φ j₀.1 = φ s₀.1 by
      rw [isPeriodicMaskSeries_mod hφ j₀.1, (mem_blockIndices s₀ j₀).mp hj₀_mem]] at hpert
    have hdiv : 5 ≤ dualCorr ℓ φ x y θ_mid (φ s₀.1) (findDir s₀ θ_mid) / lambda0 :=
      (le_div_iff₀ hlambda0).mpr (by linarith)
    dsimp only [st']; rw [hfalse_eq]
    refine ⟨norm_perturbNeuronU j₀ _ (hdir_unit s₀ θ_mid) hu, ?_⟩
    rw [neg_div] at hpert
    dsimp only [θ_mid, a_mid, lam_cur] at hpert hdiv hL_mid ⊢; linarith

private lemma algoStateSeq_invariant {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ} (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    let L_init := balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀
    ∀ k : ℕ, let st := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k
      (∀ j : Fin m, ‖st.2.1 j‖ = 1) ∧
      (∀ j : Fin m, st.1 j ≤ lambda0 ∧ |st.1 j - lambda0| ≤ (k : ℝ) * lambda0 / (2 * (K : ℝ))) ∧
      (st.2.2.2 = false → k < K ∧ balancedEmpiricalLoss ℓ φ x y st.1 st.2.1 st.2.2.1 ≤
        L_init - (k : ℝ)) := by
  intro hlambda0 K L_init k
  have hK := algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hL_lt_K := balancedEmpiricalLoss_lt_algoOuterBudget ℓ φ x y lambda0 u₀ a₀
  induction k with
  | zero => exact ⟨hu₀, fun _ ↦ ⟨le_rfl, by simp [algoStateSeq]⟩,
      fun _ ↦ ⟨hK, by simp [algoStateSeq, L_init]⟩⟩
  | succ k ih =>
    rcases ih with ⟨ihu, ihlam, ihfalse⟩
    set st := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k
    have hsucc : algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1) =
        algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st := rfl
    by_cases hdone : st.2.2.2 = true
    · rw [hsucc, show algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st = st from by
        dsimp [algoStep]; simp [hdone]]
      exact ⟨ihu, fun j ↦ ⟨(ihlam j).1, (ihlam j).2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hlambda0.le)
        (by positivity))⟩, fun h ↦ absurd h (by simp [hdone])⟩
    · have hfalse : st.2.2.2 = false := Bool.eq_false_iff.mpr hdone
      obtain ⟨hk_lt_K, hk_loss⟩ := ihfalse hfalse
      let lam_cur := algoCoeffUpdate hK hφ hm x y st.2.2.1 st.2.1 st.1 hlambda0
      have hlam_cur_le : ∀ j, lam_cur j ≤ lambda0 := fun j ↦
        (algoCoeffUpdate_le hK hφ hm x y st.2.2.1 st.2.1 st.1 hlambda0 j).trans (ihlam j).1
      have hlam_cur_abs : ∀ j,
          |lam_cur j - lambda0| ≤ ((k + 1 : ℕ) : ℝ) * lambda0 / (2 * (K : ℝ)) := fun j ↦ by
        have htri := abs_add_le (lam_cur j - st.1 j) (st.1 j - lambda0)
        rw [sub_add_sub_cancel] at htri
        refine htri.trans ((add_le_add (algoCoeffUpdate_abs_sub_le hK hφ hm x y _ _ _ hlambda0 j)
          (ihlam j).2).trans_eq (by push_cast; ring))
      have hlam_cur_Icc : ∀ j, lam_cur j ∈ Set.Icc (lambda0 / 2) lambda0 := fun j ↦ by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt_K
        have hbd : |lam_cur j - lambda0| ≤ lambda0 / 2 := (hlam_cur_abs j).trans <|
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlambda0.le)
            (by positivity)).trans_eq (by field_simp [hK_pos.ne'])
        exact ⟨by linarith [(abs_le.mp hbd).1], hlam_cur_le j⟩
      rw [hsucc]; refine ⟨?_, fun j ↦ ?_, fun hnf ↦ ?_⟩
      · rcases algoStep_of_not_done (findDir := findDir) hfalse with ⟨_, ht⟩ |
            ⟨s₀, _, _, _, _, hf⟩
        · rw [ht]; exact ihu
        · rw [hf]; exact norm_perturbNeuronU _ _ (hdir_unit s₀ _) ihu
      · rw [algoStep_fst_of_not_done hfalse]; exact ⟨hlam_cur_le j, hlam_cur_abs j⟩
      · obtain ⟨_, hdesc⟩ := algoStep_false_descent hn hLoss hφ hm hx hy hlam0 u₀ a₀
          hdir_unit hfalse ihu hlam_cur_Icc hnf
        have hL_nn : 0 ≤ balancedEmpiricalLoss ℓ φ x y lam_cur
            (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st).2.1
            (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st).2.2.1 := by
          rw [balancedEmpiricalLoss_def]
          exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ hLoss.nonneg _)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by linarith [(hlam_cur_Icc j).1, hlambda0])
              (sq_nonneg _))
        have hL_cur : balancedEmpiricalLoss ℓ φ x y lam_cur st.2.1 st.2.2.1 ≤
            balancedEmpiricalLoss ℓ φ x y st.1 st.2.1 st.2.2.1 := by
          rw [balancedEmpiricalLoss_def, balancedEmpiricalLoss_def]
          exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (algoCoeffUpdate_le hK hφ hm x y _ _ _ hlambda0 j) (sq_nonneg _))
        rw [algoStep_fst_of_not_done hfalse]
        have hL_next : balancedEmpiricalLoss ℓ φ x y lam_cur
            (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st).2.1
            (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir st).2.2.1 ≤
            L_init - ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact ⟨by exact_mod_cast (by linarith : ((k + 1 : ℕ) : ℝ) < (K : ℝ)), hL_next⟩

private lemma algoStopIndex_spec {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1) {y : Fin n → ℝ}
    (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ} (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    let k₀ := algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    let st := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    let lamstar := algoOutputLam ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    k₀ < K ∧ (∀ k ≤ k₀, (st k).2.2.2 = false) ∧ (st (k₀ + 1)).2.2.2 = true ∧
    (∀ k ≤ k₀, ∀ j : Fin m, (algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j ≤ lambda0 ∧
      |algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j - lambda0| ≤
        ((k + 1 : ℕ) : ℝ) * lambda0 / (2 * (K : ℝ))) ∧
      algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j ∈ Set.Icc (lambda0 / 2) lambda0) ∧
    (∀ k < k₀, algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1) ≤
      algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k - 1) ∧
    (∀ k ≤ k₀, algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k ≤
      balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀ - (k : ℝ)) ∧
    (∀ j : Fin m, ‖θstar.w j‖ = |θstar.a j|) ∧
    ‖WithLp.toLp 2 (gradA ℓ φ x y lamstar θstar)‖ ≤
      lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)) ∧
    (∀ s : Fin (d - r + 1), dualCorr ℓ φ x y θstar (φ s.1) (findDir s θstar) ≤ 5 * lambda0) ∧
    balancedEmpiricalLoss ℓ φ x y lamstar (st (k₀ + 1)).2.1 (st (k₀ + 1)).2.2.1 < (K : ℝ) := by
  classical
  intro hlambda0 K k₀ st θstar lamstar
  have hK := algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hinv := algoStateSeq_invariant hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit
  have hK_done : (st K).2.2.2 = true := by
    by_contra hnot; exact (Nat.lt_irrefl K) ((hinv K).2.2 (Bool.eq_false_iff.mpr hnot)).1
  have hex : ∃ k : ℕ, (st (k + 1)).2.2.2 = true :=
    ⟨K - 1, by rw [Nat.sub_add_cancel hK]; exact hK_done⟩
  have hk0_eq : k₀ = Nat.find hex := by
    dsimp only [k₀, algoStopIndex]; split_ifs with h'
    · rfl
    · exact absurd hex h'
  have hk0_true : (st (k₀ + 1)).2.2.2 = true := by
    rw [hk0_eq]; exact Nat.find_spec hex
  have hk0_min : ∀ j < k₀, (st (j + 1)).2.2.2 ≠ true := fun j hj ↦ by
    rw [hk0_eq] at hj; exact Nat.find_min hex hj
  have hk0_lt : k₀ < K := by
    by_contra hge
    have hlt : K - 1 < k₀ := by omega
    exact hk0_min (K - 1) hlt (by rw [Nat.sub_add_cancel hK]; exact hK_done)
  have h_false_le : ∀ k ≤ k₀, (st k).2.2.2 = false := fun k hk ↦ by
    cases k with | zero => rfl | succ j => exact Bool.eq_false_iff.mpr (hk0_min j hk)
  have hlam_spec : ∀ k ≤ k₀, ∀ j : Fin m,
      (algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j ≤ lambda0 ∧
        |algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j - lambda0| ≤
          ((k + 1 : ℕ) : ℝ) * lambda0 / (2 * (K : ℝ))) ∧
        algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j ∈
          Set.Icc (lambda0 / 2) lambda0 := fun k hk j ↦ by
    have h1 := (hinv (k + 1)).2.1 j
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt hk hk0_lt)
    dsimp only [K] at hk1_le hK_pos
    have hbd : |algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j - lambda0| ≤
        lambda0 / 2 := h1.2.trans <| (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk1_le hlambda0.le) (by positivity)).trans_eq
      (by field_simp [hK_pos.ne'])
    exact ⟨h1, ⟨by linarith [(abs_le.mp hbd).1], h1.1⟩⟩
  have hloss_step : ∀ k < k₀, algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1) ≤
      algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k - 1 := fun k hk ↦ by
    have hfk := h_false_le k hk.le; have hfk1 := h_false_le (k + 1) hk
    have hlam_eq := algoStep_fst_of_not_done (ℓ := ℓ) (hφ := hφ) (hm := hm) (x := x) (y := y)
      (hlambda0 := hlambda0) (u₀ := u₀) (a₀ := a₀) (findDir := findDir) hfk
    have hlam_cur : algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k =
        algoCoeffUpdate (algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀) hφ hm x y
          (st k).2.2.1 (st k).2.1 (st k).1 hlambda0 := by
      change (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (st k)).1 = _
      exact hlam_eq
    obtain ⟨_, hdesc⟩ := algoStep_false_descent hn hLoss hφ hm hx hy hlam0 u₀ a₀ hdir_unit
      hfk (hinv k).1 (fun j ↦ hlam_cur ▸ (hlam_spec k hk.le j).2) hfk1
    have hL_cur_next : algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1) ≤
        balancedEmpiricalLoss ℓ φ x y (algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k)
          (st (k + 1)).2.1 (st (k + 1)).2.2.1 := by
      dsimp only [algoLossAt, algoLamAt]; rw [balancedEmpiricalLoss_def, balancedEmpiricalLoss_def]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
        (sq_nonneg _))
      change (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (st (k + 1))).1 j ≤ _
      rw [algoStep_fst_of_not_done (findDir := findDir) hfk1]
      exact algoCoeffUpdate_le hK hφ hm x y _ _ _ hlambda0 j
    dsimp only [algoLossAt] at hL_cur_next ⊢
    rw [hlam_cur] at hL_cur_next ⊢
    exact hL_cur_next.trans hdesc
  have hloss_le : ∀ k ≤ k₀, algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k ≤
      balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀ - (k : ℝ) := fun k hk ↦ by
    induction k with
    | zero =>
      dsimp only [algoLossAt, algoLamAt]; simp only [Nat.cast_zero, sub_zero]
      change balancedEmpiricalLoss ℓ φ x y
        (algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (st 0)).1 u₀ a₀ ≤ _
      rw [algoStep_fst_of_not_done (findDir := findDir) (h_false_le 0 (Nat.zero_le k₀)),
        balancedEmpiricalLoss_def, balancedEmpiricalLoss_def]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (algoCoeffUpdate_le hK hφ hm x y a₀ u₀ (fun _ ↦ lambda0) hlambda0 j) (sq_nonneg _))
    | succ k ih => have hk_lt : k < k₀ := hk; push_cast; linarith [hloss_step k hk_lt, ih hk_lt.le]
  have hsucc_k0 : st (k₀ + 1) = algoStep ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (st k₀) := rfl
  rcases algoStep_of_not_done (findDir := findDir) (h_false_le k₀ le_rfl) with
      ⟨hdual_k0, htrue_k0⟩ | ⟨_, _, _, _, _, hfalse_k0⟩
  · set lam_cur := algoCoeffUpdate hK hφ hm x y (st k₀).2.2.1 (st k₀).2.1 (st k₀).1 hlambda0
    set a_mid := gdIterate ℓ φ x y lam_cur (st k₀).2.1 (gdStepSize ℓ φ x y lambda0 lam_cur
      (st k₀).2.1 (st k₀).2.2.1) (st k₀).2.2.1 (innerGDStopTime K ℓ φ x y lambda0 lam_cur
      (st k₀).2.1 (st k₀).2.2.1)
    have hθ_eq : θstar = mkBalancedParams a_mid (st k₀).2.1 := by
      dsimp [θstar, algoOutput]; change mkBalancedParams (st (k₀ + 1)).2.2.1 (st (k₀ + 1)).2.1 = _
      rw [hsucc_k0, htrue_k0]
    have hlam_eq : lamstar = lam_cur := by
      dsimp [lamstar, algoOutputLam, algoLamAt]; change (st (k₀ + 1)).1 = _; rw [hsucc_k0, htrue_k0]
    have hlam_at : algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k₀ = lam_cur :=
      algoStep_fst_of_not_done (h_false_le k₀ le_rfl)
    obtain ⟨_, _, hgrad_mid, hL_mid, _⟩ := innerGDStopTime_lt_and_spec hn hK hLoss hφ.binary hx hy
      (hinv k₀).1 hlam0 (fun j ↦ by simpa [hlam_at] using (hlam_spec k₀ le_rfl j).2) (st k₀).2.2.1
    have hw_bal : ∀ j : Fin m, ‖θstar.w j‖ = |θstar.a j| := fun j ↦ by
      rw [hθ_eq, mkBalancedParams_w, mkBalancedParams_a, norm_smul, Real.norm_eq_abs,
        (hinv k₀).1 j, mul_one]
    have hgrad_le : ‖WithLp.toLp 2 (gradA ℓ φ x y lamstar θstar)‖ ≤
        lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)) := by
      rw [hθ_eq, hlam_eq]
      exact (norm_gradA_le_of_balancedGrad_le ℓ φ x y lam_cur (st k₀).2.1 a_mid hgrad_mid).trans
        (div_le_self (by positivity) one_le_two)
    have hL_out : balancedEmpiricalLoss ℓ φ x y lamstar (st (k₀ + 1)).2.1 (st (k₀ + 1)).2.2.1 <
        (K : ℝ) := by
      rw [hlam_eq, hsucc_k0, htrue_k0]
      have hloss_k0 := hloss_le k₀ le_rfl
      dsimp only [algoLossAt] at hloss_k0; rw [hlam_at] at hloss_k0
      linarith [hL_mid, hloss_k0, balancedEmpiricalLoss_lt_algoOuterBudget ℓ φ x y lambda0 u₀ a₀,
        (Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]
    exact ⟨hk0_lt, h_false_le, hk0_true, hlam_spec, hloss_step, hloss_le, hw_bal, hgrad_le,
      hθ_eq ▸ hdual_k0, hL_out⟩
  · exfalso; rw [hsucc_k0, hfalse_k0] at hk0_true; simp at hk0_true

/-- **Claim `claim::algo::1` (`text.tex:1981-1988`)**: strict descent of at least `1` per outer
step while `k < k₀`, finite termination `k₀ < K`, and regularizer stability
`λ(k) ∈ [λ₀ / 2, λ₀]^m` for all `k ≤ k₀`. -/
theorem claim_algo_1 {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ} (hn : 0 < n)
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ}
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0) {u₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    let k₀ := algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    (∀ k < k₀, algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir (k + 1) ≤
      algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k - 1) ∧
    (∀ k ≤ k₀, algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k ≤
      balancedEmpiricalLoss ℓ φ x y (fun _ ↦ lambda0) u₀ a₀ - (k : ℝ)) ∧
    k₀ < K ∧ (∀ k ≤ k₀, ∀ j : Fin m,
      |algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j - lambda0| ≤
        ((k : ℝ) + 1) * lambda0 / (2 * (K : ℝ)) ∧
      algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j ∈ Set.Icc (lambda0 / 2) lambda0) :=
  by
  intro hlambda0 K k₀
  rcases algoStopIndex_spec hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit with
    ⟨hk0_lt, _, _, hlam_sp, hstep, hle, _⟩
  exact ⟨hstep, hle, hk0_lt, fun k hk j ↦
    ⟨by simpa [Nat.cast_add, Nat.cast_one] using (hlam_sp k hk j).1.2, (hlam_sp k hk j).2⟩⟩

/-- Shared `claim::algo::2` output guarantees: balanced weights `‖w_j‖ = |a_j|`, small
`a`-gradient norm, `‖a‖₂ ≤ 2√(K/λ₀)`, and regularizers in `[λ₀/2, λ₀]`. -/
@[nolint defsWithUnderscore]
def AlgoStationaryOutput {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) : Prop :=
  let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
  let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
  let lamstar := algoOutputLam ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
  (∀ j : Fin m, ‖θstar.w j‖ = |θstar.a j|) ∧
  ‖WithLp.toLp 2 (gradA ℓ φ x y lamstar θstar)‖ ≤
    lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)) ∧
  ‖WithLp.toLp 2 θstar.a‖ ≤ 2 * Real.sqrt ((K : ℝ) / lambda0) ∧
  (∀ j : Fin m, lamstar j ∈ Set.Icc (lambda0 / 2) lambda0)

lemma algoStationaryOutput_def {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) :
    AlgoStationaryOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir ↔
      let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
      let lamstar := algoOutputLam ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
      (∀ j : Fin m, ‖θstar.w j‖ = |θstar.a j|) ∧
      ‖WithLp.toLp 2 (gradA ℓ φ x y lamstar θstar)‖ ≤
        lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ)) ∧
      ‖WithLp.toLp 2 θstar.a‖ ≤ 2 * Real.sqrt ((K : ℝ) / lambda0) ∧
      (∀ j : Fin m, lamstar j ∈ Set.Icc (lambda0 / 2) lambda0) := Iff.rfl

/-- Base output guarantees at termination of `algo::main` before applying dual solver error. -/
theorem claim_algo_2_base {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ} (hn : 0 < n)
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ}
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0) {u₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    AlgoStationaryOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir ∧
    (∀ s : Fin (d - r + 1), dualCorr ℓ φ x y θstar (φ s.1) (findDir s θstar) ≤ 5 * lambda0) := by
  intro hlambda0 θstar
  let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
  let lamstar := algoOutputLam ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
  rcases algoStopIndex_spec hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit with
    ⟨_, _, _, hlam_sp, _, _, hw_bal, hgrad_le, hdual_out, hL_out⟩
  have hlam_Icc : ∀ j : Fin m, lamstar j ∈ Set.Icc (lambda0 / 2) lambda0 :=
    fun j ↦ (hlam_sp _ le_rfl j).2
  have ha_norm : ‖WithLp.toLp 2 θstar.a‖ ≤ 2 * Real.sqrt ((K : ℝ) / lambda0) := by
    let st1 := algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
      (algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir + 1)
    have hlam_sum : (lambda0 / 2) * ∑ j : Fin m, θstar.a j ^ 2 ≤
        ∑ j : Fin m, lamstar j * θstar.a j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlam_Icc j).1 (sq_nonneg _)
    have hsum_L : ∑ j : Fin m, lamstar j * θstar.a j ^ 2 ≤ (K : ℝ) := by
      rw [balancedEmpiricalLoss_def] at hL_out
      have hloss_nn : 0 ≤ ∑ i : Fin n,
          ℓ (-(y i * reluNet φ (mkBalancedParams st1.2.2.1 st1.2.1) (x i))) :=
        Finset.sum_nonneg fun _ _ ↦ hLoss.nonneg _
      change ∑ j : Fin m, lamstar j * st1.2.2.1 j ^ 2 ≤ (K : ℝ); linarith
    have ha_sq_le : ∑ j : Fin m, θstar.a j ^ 2 ≤ 4 * ((K : ℝ) / lambda0) := by
      have hmul := mul_le_mul_of_nonneg_left (hlam_sum.trans hsum_L)
        (by positivity : 0 ≤ 2 / lambda0)
      have hid : (2 / lambda0) * ((lambda0 / 2) * ∑ j : Fin m, θstar.a j ^ 2) =
          ∑ j : Fin m, θstar.a j ^ 2 := by field_simp [hlambda0.ne']
      linarith [show (2 / lambda0) * (K : ℝ) = 2 * ((K : ℝ) / lambda0) by ring,
        show (0 : ℝ) ≤ (K : ℝ) / lambda0 from div_nonneg (Nat.cast_nonneg K) hlambda0.le]
    have hnorm_sq : ‖WithLp.toLp 2 θstar.a‖ ^ 2 = ∑ j : Fin m, θstar.a j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hsqrt := Real.sqrt_le_sqrt (hnorm_sq ▸ ha_sq_le)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      at hsqrt
  exact ⟨⟨hw_bal, hgrad_le, ha_norm, hlam_Icc⟩, hdual_out⟩

/-- **Claim `claim::algo::2` (`text.tex:2062-2098`)**, additive `C`-approximate solver version. -/
theorem claim_algo_2 {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ} (hn : 0 < n)
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ}
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0) {u₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) {C : ℝ}
    (hdir_approx : ∀ s u, ‖u‖ ≤ 1 →
      let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
      dualCorr ℓ φ x y θstar (φ s.1) u ≤
        dualCorr ℓ φ x y θstar (φ s.1) (findDir s θstar) + C) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    AlgoStationaryOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir ∧
    (∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      dualCorr ℓ φ x y θstar (φ s.1) u ≤ 5 * lambda0 + C) := by
  intro hlambda0 θstar
  obtain ⟨hstat, hdual⟩ := claim_algo_2_base hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit
  exact ⟨hstat, fun s u hu ↦ (hdir_approx s u hu).trans (add_le_add (hdual s) le_rfl)⟩

/-- Multiplicative `α`-approximate solver version of `claim::algo::2` (`0 < α`). -/
theorem claim_algo_2_mul {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ} (hn : 0 < n)
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ}
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0) {u₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) {alpha : ℝ} (halpha : 0 < alpha)
    (hdir_approx : ∀ s u, ‖u‖ ≤ 1 →
      let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
      alpha * dualCorr ℓ φ x y θstar (φ s.1) u ≤
        dualCorr ℓ φ x y θstar (φ s.1) (findDir s θstar)) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    AlgoStationaryOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir ∧
    (∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      dualCorr ℓ φ x y θstar (φ s.1) u ≤ 5 * lambda0 / alpha) := by
  intro hlambda0 θstar
  obtain ⟨hstat, hdual⟩ := claim_algo_2_base hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit
  exact ⟨hstat, fun s u hu ↦
    (le_div_iff₀ halpha).mpr (by rw [mul_comm]; exact (hdir_approx s u hu).trans (hdual s))⟩

/-- Polynomial-time outer stopping and total inner gradient-descent step bound for `algo::main`. -/
@[nolint defsWithUnderscore]
def AlgoPolyTermination {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) : Prop :=
  let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
  algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir < K ∧
    (algoTotalGDSteps ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir : ℝ) ≤
      36864 * (K : ℝ) ^ 4 * (n : ℝ) *
        max (Real.sqrt (n : ℝ) * (K : ℝ)) lambda0 / lambda0 ^ 2

lemma algoPolyTermination_def {d r n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lambda0 : ℝ) (hlambda0 : 0 < lambda0)
    (u₀ : Fin m → EuclideanSpace ℝ (Fin d)) (a₀ : Fin m → ℝ)
    (findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)) :
    AlgoPolyTermination ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir ↔
      let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
      algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir < K ∧
        (algoTotalGDSteps ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir : ℝ) ≤
          36864 * (K : ℝ) ^ 4 * (n : ℝ) *
            max (Real.sqrt (n : ℝ) * (K : ℝ)) lambda0 / lambda0 ^ 2 := Iff.rfl

/-- Repaired per-iteration and total gradient-descent step-count bounds
(`text.tex:735, 2125-2127`). -/
theorem algo_gd_steps_bound {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ} (hn : 0 < n)
    (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    (hm : (n + 1) * (d - r + 1) ≤ m) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) {lambda0 : ℝ}
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0) {u₀ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    {findDir : Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d)}
    (hdir_unit : ∀ s θ, ‖findDir s θ‖ = 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
    let k₀ := algoStopIndex ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir
    (∀ k ≤ k₀, (algoGDTimeAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k : ℝ) ≤
      36864 * (K : ℝ) ^ 3 * (n : ℝ) * max (Real.sqrt (n : ℝ) * (K : ℝ)) lambda0 / lambda0 ^ 2) ∧
    (algoMaxGDTime ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir : ℝ) ≤
      36864 * (K : ℝ) ^ 3 * (n : ℝ) * max (Real.sqrt (n : ℝ) * (K : ℝ)) lambda0 / lambda0 ^ 2 ∧
    AlgoPolyTermination ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir ∧
    (lambda0 ≤ (K : ℝ) →
      (algoTotalGDSteps ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir : ℝ) ≤
        36864 * (n : ℝ) * Real.sqrt (n : ℝ) * (K : ℝ) ^ 5 / lambda0 ^ 2) := by
  intro hlambda0 K k₀
  rcases algoStopIndex_spec hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit with
    ⟨hk0_lt, _, _, hlam_sp, _, hloss_le, _⟩
  have hinv := algoStateSeq_invariant hn hLoss hφ hm hx hy hlam0 hu₀ a₀ hdir_unit
  have hK := algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀
  have hsqrtn_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have h2n_le_K : 2 * (n : ℝ) ≤ K := by
    exact_mod_cast two_mul_le_algoOuterBudget ℓ φ x y lambda0 u₀ a₀
  have hper : ∀ k ≤ k₀, (algoGDTimeAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k : ℝ) ≤
      36864 * (K : ℝ) ^ 3 * n * max (Real.sqrt (n : ℝ) * K) lambda0 / lambda0 ^ 2 :=
    fun k hk ↦ by
      have hlam_Icc : ∀ j, algoLamAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k j ∈
          Set.Icc (lambda0 / 2) lambda0 := fun j ↦ (hlam_sp k hk j).2
      obtain ⟨_, hT_le, _⟩ := innerGDStopTime_lt_and_spec hn hK hLoss hφ.binary hx hy (hinv k).1
        hlam0 hlam_Icc (algoStateSeq ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k).2.2.1
      set L_k := algoLossAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k
      have hL_nn : 0 ≤ L_k := by
        dsimp [L_k, algoLossAt]; rw [balancedEmpiricalLoss_def]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ hLoss.nonneg _) (Finset.sum_nonneg
          fun j _ ↦ mul_nonneg (by linarith [(hlam_Icc j).1, hlambda0]) (sq_nonneg _))
      have hL_lt_K : L_k ≤ K := by
        linarith [hloss_le k hk, balancedEmpiricalLoss_lt_algoOuterBudget ℓ φ x y lambda0 u₀ a₀,
          (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hM_le : max (Real.sqrt (n : ℝ) * L_k) (max (2 * (n : ℝ)) lambda0) ≤
          max (Real.sqrt (n : ℝ) * K) lambda0 :=
        max_le (le_max_of_le_left (mul_le_mul_of_nonneg_left hL_lt_K (Real.sqrt_nonneg _)))
          (max_le (le_max_of_le_left (h2n_le_K.trans ((one_mul _).symm.trans_le
            (mul_le_mul_of_nonneg_right hsqrtn_ge (Nat.cast_nonneg K))))) (le_max_right _ _))
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hL_lt_K (by norm_num : (0 : ℝ) ≤ 144))
        hM_le (by positivity) (by positivity)
      exact hT_le.trans (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hmul
        (by positivity : 0 ≤ 256 * (K : ℝ) ^ 2 * n)).trans_eq (by ring)) (sq_nonneg lambda0))
  have hmax : (algoMaxGDTime ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir : ℝ) ≤
      36864 * (K : ℝ) ^ 3 * n * max (Real.sqrt (n : ℝ) * K) lambda0 / lambda0 ^ 2 := by
    have hne : (Finset.range (k₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k₀)⟩
    obtain ⟨k_m, hkm_mem, hkm_eq⟩ := Finset.exists_mem_eq_sup' hne
      (algoGDTimeAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir)
    have hsup : algoMaxGDTime ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir =
        algoGDTimeAt ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir k_m := by
      dsimp [algoMaxGDTime]; rw [← Finset.sup'_eq_sup hne, hkm_eq]
    exact hsup ▸ hper k_m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm_mem))
  have htot : (algoTotalGDSteps ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ findDir : ℝ) ≤
      36864 * (K : ℝ) ^ 4 * n * max (Real.sqrt (n : ℝ) * K) lambda0 / lambda0 ^ 2 := by
    dsimp [algoTotalGDSteps]; push_cast
    refine (Finset.sum_le_sum fun k hk ↦ hper k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hk1_le : ((k₀ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk0_lt
    dsimp only [K] at hk1_le ⊢
    exact (mul_le_mul_of_nonneg_right hk1_le (by positivity)).trans_eq (by ring)
  refine ⟨hper, hmax, ⟨hk0_lt, htot⟩, fun hlam_le_K ↦ ?_⟩
  have hmax_eq : max (Real.sqrt (n : ℝ) * K) lambda0 = Real.sqrt (n : ℝ) * K :=
    max_eq_left (hlam_le_K.trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hsqrtn_ge (Nat.cast_nonneg K))))
  exact htot.trans_eq (by rw [hmax_eq]; ring)

end Papers.arxiv_2104_11895

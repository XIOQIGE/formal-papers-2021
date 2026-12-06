module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan
   Liu, Hongying Liu, "Learned Interpretable Residual Extragradient ISTA for Sparse Coding",
   arXiv:2106.11970 (v1), https://arxiv.org/abs/2106.11970. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11970.AlgorithmRelations
public import Papers.arxiv_2106_11970.Convergence

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples for `Theorem 1` Boundary Conditions

Formalizes machine-checked counterexamples for the boundary conditions in `Theorem 1`
(`ELISTA_ICMLworkshop.tex:392–414`, `Eq. (8)` at lines 410–413)
of Kong–Sun–Shang–Liu–Liu (`arXiv:2106.11970v1`), documented in
`README.md` (`## Formalization Notes`):

1. `id2_optimalCoherenceWeights_unique` and `id2_isElistaThresholdSchedule_unique`: for
   $A = I_2$, $\mathcal{W}(I_2) = \{I_2\}$ uniquely forces $W^t = I_2$, and for $B = 1$, $s = 2$,
   $x^0 = 0$, `IsElistaThresholdSchedule` uniquely forces $k_1^t = k_2^t = 1$ and
   $\theta_1^t = \theta_2^t = 0$.
2. `elista_step_size_divergence_counterexample` and `elista_step_size_stall_counterexample`: on
   $A = I_2$ ($\tilde{\mu}(A) = 0$) with $s = 2$, $B = 1$, $x^* = (1, 0) \in \mathcal{X}(1, 2)$,
   the step-size range $\alpha_1^t, \alpha_2^t \in (0, \frac{2}{1 + (2s - 1)\tilde{\mu}(A)}) =
   (0, 2)$ alone permits $\alpha_1^t = \alpha_2^t = \frac{3}{2}$ (where
   $\|x^t - x^*\|_2 = (7/4)^t$, violating `Eq. (8)` for every $t \ge 2$) and
   $\alpha_1^t = \alpha_2^t = 1$ (where $x^t = 0$ and $\|x^t - x^*\|_2 = 1$ stalls for all $t$,
   violating uniform decay $s B \exp(c t)$) — not only for $W^t = I_2$, $k_1^t = k_2^t = 1$,
   $\theta_1^t = \theta_2^t = 0$, but universally across all admissible weight sequences
   `W' \in \mathcal{W}(A)$ and schedules `IsElistaThresholdSchedule`. Moreover,
   `elista_step_size_stall_negates_uniform_rate_conclusion` shows that this stall
   configuration satisfies all hypotheses of `elista_linear_convergence` at $\eta_0 = 1$
   except $\eta_0 < 1$ and directly negates the uniform-rate conclusion. Thus uniform
   contraction requires $|1 - \alpha_2^t(1 - \alpha_1^t)| \le \eta_0 < 1$.
3. `elista_exp_sum_eq_at_one_layer_counterexample` and `elista_exp_sum_eq_at_one_layer_forall`:
   at $t = 1$ (for any sequence `cSeq : ℕ → ℝ`, not only constant sequences, as well as for
   $B = 0$), `Eq. (8)` holds with equality
   $s B \exp(\sum_{i=0}^{t-1} c_i^*) = s B \exp(c t)$ rather than strict `<`.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2106_11970

private lemma id2_col_norm (j : Fin 2) :
    ‖((1 : Matrix (Fin 2) (Fin 2) ℝ).colEuclidean j)‖ = 1 := by
  have hsq : ‖((1 : Matrix (Fin 2) (Fin 2) ℝ).colEuclidean j)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.colEuclidean_apply]
    fin_cases j <;> simp [Matrix.one_apply]
  nlinarith [norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℝ).colEuclidean j)]

private lemma id2_isUnitDiag :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitDiagQuasiInverse 1 := by
  rw [Matrix.isUnitDiagQuasiInverse_iff]
  intro i
  simp

private lemma id2_offDiagMax_eq_zero :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1).offDiagMax = 0 := by
  refine le_antisymm ?_ (Matrix.offDiagMax_nonneg _)
  rw [Matrix.offDiagMax_le_iff _ le_rfl]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma id2_generalizedMutualCoherence_eq_zero :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).generalizedMutualCoherence = 0 :=
  le_antisymm
    ((Matrix.generalizedMutualCoherence_le_offDiagMax id2_isUnitDiag).trans
      id2_offDiagMax_eq_zero.le)
    (Matrix.generalizedMutualCoherence_nonneg _)

private lemma id2_mem_optimalCoherenceWeights :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ (1 : Matrix (Fin 2) (Fin 2) ℝ).optimalCoherenceWeights :=
  (Matrix.mem_optimalCoherenceWeights_iff _ _).mpr
    ⟨id2_isUnitDiag, by rw [id2_offDiagMax_eq_zero, id2_generalizedMutualCoherence_eq_zero]⟩

/-- Uniqueness of optimal coherence weights for $A = I_2$: $\mathcal{W}(I_2) = \{I_2\}$. -/
theorem id2_optimalCoherenceWeights_unique :
    ∀ W₀ : Matrix (Fin 2) (Fin 2) ℝ,
      W₀ ∈ (1 : Matrix (Fin 2) (Fin 2) ℝ).optimalCoherenceWeights → W₀ = 1 := by
  intro W₀ hW₀
  rcases (Matrix.mem_optimalCoherenceWeights_iff _ _).mp hW₀ with ⟨hdiag, hoff⟩
  rw [Matrix.isUnitDiagQuasiInverse_iff] at hdiag
  rw [id2_generalizedMutualCoherence_eq_zero, Matrix.mul_one] at hoff
  ext i j
  by_cases hij : i = j
  · subst hij
    have hi := hdiag i
    rw [Matrix.mul_one] at hi
    rw [Matrix.one_apply_eq]
    exact hi
  · have habs : |W₀ i j| ≤ 0 := by
      have hle := Matrix.abs_apply_le_offDiagMax W₀ hij
      linarith [hoff]
    have hzero : W₀ i j = 0 := abs_nonpos_iff.mp habs
    rw [Matrix.one_apply_ne hij]
    exact hzero

private lemma e0_mem_boundedSparseSet :
    (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0) ∈ boundedSparseSet (1 : ℝ) 2 := by
  rw [mem_boundedSparseSet_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> norm_num
  · classical
    rw [l0Norm_def]
    have hsub :
        (Finset.univ.filter fun j : Fin 2 ↦ (if j = 0 then (1 : ℝ) else 0) ≠ 0) ⊆
          ({0} : Finset (Fin 2)) := by
      intro j hj
      fin_cases j
      · simp
      · exfalso
        exact (Finset.mem_filter.mp hj).2 (by norm_num)
    calc
      (Finset.univ.filter fun j : Fin 2 ↦ (if j = 0 then (1 : ℝ) else 0) ≠ 0).card
        ≤ ({0} : Finset (Fin 2)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
      _ ≤ 2 := by norm_num

private lemma id2_isElistaThresholdSchedule (α₁ α₂ : ℕ → ℝ) :
    IsElistaThresholdSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) α₁ α₂
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) 1 2 0 := by
  rw [isElistaThresholdSchedule_def]
  refine ⟨fun _ ↦ ⟨Nat.one_pos, Nat.one_lt_two, Nat.one_pos, Nat.one_lt_two⟩, fun _ ↦ ?_⟩
  simp [id2_generalizedMutualCoherence_eq_zero]

/-- Uniqueness of any admissible `IsElistaThresholdSchedule` for $A = W^t = I_2$, $B = 1$,
$s = 2$, $x^0 = 0$: necessarily $k_1^t = k_2^t = 1$ and $\theta_1^t = \theta_2^t = 0$
for all $t$. -/
theorem id2_isElistaThresholdSchedule_unique :
    ∀ (α₁ α₂ θ₁ θ₂ : ℕ → ℝ) (k₁ k₂ : ℕ → ℕ),
      IsElistaThresholdSchedule (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) α₁ α₂ θ₁ θ₂ k₁ k₂
        1 2 0 →
      ∀ t : ℕ, k₁ t = 1 ∧ k₂ t = 1 ∧ θ₁ t = 0 ∧ θ₂ t = 0 := by
  intro α₁ α₂ θ₁ θ₂ k₁ k₂ hsched t
  rw [isElistaThresholdSchedule_def] at hsched
  rcases hsched.1 t with ⟨hk₁0, hk₁2, hk₂0, hk₂2⟩
  rcases hsched.2 t with ⟨hθ₁, hθ₂⟩
  rw [id2_generalizedMutualCoherence_eq_zero] at hθ₁ hθ₂
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hθ₁]
    ring
  · rw [hθ₂]
    ring

/-- **Counterexample 1a (`Theorem 1`, `Eq. (8)` step-size divergence)**: on $A = W^t = I_2$
($\tilde{\mu}(A) = 0$) with $s = 2$, $B = 1$, $x^* = (1, 0) \in \mathcal{X}(1, 2)$,
$k_1^t = k_2^t = 1$, $\theta_1^t = \theta_2^t = 0$ (satisfying `IsElistaThresholdSchedule`), and
$\alpha_1^t = \alpha_2^t = \frac{3}{2} \in (0, \frac{2}{1 + (2s - 1)\tilde{\mu}(A)}) = (0, 2)$,
the ELISTA error grows as $\|x^t - x^*\|_2 = (7/4)^t$, explicitly violating `Eq. (8)`
for every $t \ge 2$ — not only for this canonical schedule, but universally across every admissible
weight sequence $W' \in \mathcal{W}(A)$ and threshold schedule `IsElistaThresholdSchedule`. -/
theorem elista_step_size_divergence_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let α : ℕ → ℝ := fun _ ↦ (3 / 2 : ℝ)
    let θ : ℕ → ℝ := fun _ ↦ (0 : ℝ)
    let k : ℕ → ℕ := fun _ ↦ 1
    let xStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    (∀ j : Fin 2, ‖A.colEuclidean j‖ = 1) ∧
    A.generalizedMutualCoherence = 0 ∧
    (∀ t : ℕ, W t ∈ A.optimalCoherenceWeights) ∧
    xStar ∈ boundedSparseSet (1 : ℝ) 2 ∧
    IsElistaThresholdSchedule A W α α θ θ k k 1 2 0 ∧
    (∀ t : ℕ,
      0 < α t ∧ α t < 2 / (1 + (2 * (2 : ℝ) - 1) * A.generalizedMutualCoherence)) ∧
    (∀ t : ℕ,
      Real.sqrt (∑ j : Fin 2,
        (elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) =
        (7 / 4 : ℝ) ^ t) ∧
    (∀ t : ℕ, 2 ≤ t →
      ¬ ∃ cSeq : ℕ → ℝ,
        (∀ i ∈ Finset.range t, cSeq i < 0) ∧
        Real.sqrt (∑ j : Fin 2,
          (elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) ≤
          (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i)) ∧
    (∀ (W' : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (k₁' k₂' : ℕ → ℕ) (θ₁' θ₂' : ℕ → ℝ),
      (∀ t : ℕ, W' t ∈ A.optimalCoherenceWeights) →
      IsElistaThresholdSchedule A W' α α θ₁' θ₂' k₁' k₂' 1 2 0 →
      (∀ t : ℕ,
        Real.sqrt (∑ j : Fin 2,
          (elistaSeq A W' α α θ₁' θ₂' (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) =
          (7 / 4 : ℝ) ^ t) ∧
      (∀ t : ℕ, 2 ≤ t →
        ¬ ∃ cSeq : ℕ → ℝ,
          (∀ i ∈ Finset.range t, cSeq i < 0) ∧
          Real.sqrt (∑ j : Fin 2,
            (elistaSeq A W' α α θ₁' θ₂' (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) ≤
            (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i))) := by
  intro A W α θ k xStar
  have hnorm : ∀ t : ℕ,
      Real.sqrt (∑ j : Fin 2,
        (elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) =
        (7 / 4 : ℝ) ^ t := by
    intro t
    have hseq : elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t - xStar =
        (∏ i ∈ Finset.range t, (1 - α i * (1 - α i))) • ((0 : Fin 2 → ℝ) - xStar) :=
      elistaSeq_orthogonal_sub_eq (fun _ ↦ by simp [A, W]) α α xStar 0 t
    have hprod :
        ∏ _i ∈ Finset.range t, (1 - (3 / 2 : ℝ) * (1 - (3 / 2 : ℝ))) = (7 / 4 : ℝ) ^ t := by
      have hfactor : 1 - (3 / 2 : ℝ) * (1 - (3 / 2 : ℝ)) = 7 / 4 := by norm_num
      rw [Finset.prod_const, Finset.card_range, hfactor]
    have hcoord0 :
        elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t 0 - xStar 0 =
          -((7 / 4 : ℝ) ^ t) := by
      have h0 := congr_fun hseq 0
      dsimp only [α, xStar] at h0 ⊢
      rw [hprod] at h0
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, zero_sub,
        ↓reduceIte] at h0 ⊢
      linarith
    have hcoord1 :
        elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t 1 - xStar 1 = 0 := by
      have h1 := congr_fun hseq 1
      dsimp only [α, xStar] at h1 ⊢
      rw [hprod] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, zero_sub,
        one_ne_zero, ↓reduceIte, neg_zero, mul_zero] at h1 ⊢
      exact h1
    rw [Fin.sum_univ_two, hcoord0, hcoord1]
    simp only [even_two, Even.neg_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact Real.sqrt_sq (by positivity)
  have hdiv : ∀ t : ℕ, 2 ≤ t →
      ¬ ∃ cSeq : ℕ → ℝ,
        (∀ i ∈ Finset.range t, cSeq i < 0) ∧
        Real.sqrt (∑ j : Fin 2,
          (elistaSeq A W α α θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) ≤
          (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) := by
    rintro t ht ⟨cSeq, hcSeq, hle⟩
    rw [hnorm t] at hle
    have hsum_neg : ∑ i ∈ Finset.range t, cSeq i < 0 := by
      have h0 : 0 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      calc
        ∑ i ∈ Finset.range t, cSeq i < ∑ _i ∈ Finset.range t, (0 : ℝ) :=
          Finset.sum_lt_sum (fun i hi ↦ (hcSeq i hi).le) ⟨0, h0, hcSeq 0 h0⟩
        _ = 0 := by simp
    have hexp_lt : Real.exp (∑ i ∈ Finset.range t, cSeq i) < 1 :=
      Real.exp_lt_one_iff.mpr hsum_neg
    have hpow : (49 / 16 : ℝ) ≤ (7 / 4 : ℝ) ^ t := by
      calc
        (49 / 16 : ℝ) = (7 / 4 : ℝ) ^ 2 := by norm_num
        _ ≤ (7 / 4 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
    linarith
  refine ⟨id2_col_norm, id2_generalizedMutualCoherence_eq_zero,
    fun _ ↦ id2_mem_optimalCoherenceWeights, e0_mem_boundedSparseSet,
    id2_isElistaThresholdSchedule α α, ?_, hnorm, hdiv, ?_⟩
  · intro _
    rw [id2_generalizedMutualCoherence_eq_zero]
    norm_num [α]
  · intro W' k₁' k₂' θ₁' θ₂' hW' hsched'
    have hW_eq : W' = W := funext fun t ↦ id2_optimalCoherenceWeights_unique (W' t) (hW' t)
    have hschedW : IsElistaThresholdSchedule A W α α θ₁' θ₂' k₁' k₂' 1 2 0 := by
      rwa [← hW_eq]
    have huniq := id2_isElistaThresholdSchedule_unique α α θ₁' θ₂' k₁' k₂' hschedW
    have hθ₁_eq : θ₁' = θ := funext fun t ↦ (huniq t).2.2.1
    have hθ₂_eq : θ₂' = θ := funext fun t ↦ (huniq t).2.2.2
    rw [hW_eq, hθ₁_eq, hθ₂_eq]
    exact ⟨hnorm, hdiv⟩

/-- **Counterexample 1b (`Theorem 1`, `Eq. (8)` step-size stall)**: on $A = W^t = I_2$
($\tilde{\mu}(A) = 0$) with $s = 2$, $B = 1$, $x^* = (1, 0) \in \mathcal{X}(1, 2)$,
$k_1^t = k_2^t = 1$, $\theta_1^t = \theta_2^t = 0$ (satisfying `IsElistaThresholdSchedule`), and
$\alpha_1^t = \alpha_2^t = 1 \in (0, 2)$, `elistaSeq` stalls at $x^t = 0$ with $\|x^t - x^*\|_2 = 1$
for all $t$, explicitly violating uniform exponential decay $s B \exp(c t)$ for every $c < 0$ —
not only for this canonical schedule, but universally across every admissible weight sequence
$W' \in \mathcal{W}(A)$ and threshold schedule `IsElistaThresholdSchedule`. -/
theorem elista_step_size_stall_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let α₁ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let α₂ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let θ : ℕ → ℝ := fun _ ↦ (0 : ℝ)
    let k : ℕ → ℕ := fun _ ↦ 1
    let xStar : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    (∀ j : Fin 2, ‖A.colEuclidean j‖ = 1) ∧
    A.generalizedMutualCoherence = 0 ∧
    (∀ t : ℕ, W t ∈ A.optimalCoherenceWeights) ∧
    xStar ∈ boundedSparseSet (1 : ℝ) 2 ∧
    IsElistaThresholdSchedule A W α₁ α₂ θ θ k k 1 2 0 ∧
    (∀ t : ℕ,
      0 < α₁ t ∧
      α₁ t < 2 / (1 + (2 * (2 : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧
      α₂ t < 2 / (1 + (2 * (2 : ℝ) - 1) * A.generalizedMutualCoherence)) ∧
    (∀ t : ℕ,
      elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t = 0 ∧
      Real.sqrt (∑ j : Fin 2,
        (elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) = 1) ∧
    (∀ c : ℝ, c < 0 → ∃ t : ℕ, 1 ≤ t ∧
      (2 : ℝ) * 1 * Real.exp (c * (t : ℝ)) <
        Real.sqrt (∑ j : Fin 2,
          (elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2)) ∧
    (∀ (W' : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (k₁' k₂' : ℕ → ℕ) (θ₁' θ₂' : ℕ → ℝ),
      (∀ t : ℕ, W' t ∈ A.optimalCoherenceWeights) →
      IsElistaThresholdSchedule A W' α₁ α₂ θ₁' θ₂' k₁' k₂' 1 2 0 →
      (∀ t : ℕ,
        elistaSeq A W' α₁ α₂ θ₁' θ₂' (noiselessObservation A xStar) 0 t = 0 ∧
        Real.sqrt (∑ j : Fin 2,
          (elistaSeq A W' α₁ α₂ θ₁' θ₂' (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) =
          1) ∧
      (∀ c : ℝ, c < 0 → ∃ t : ℕ, 1 ≤ t ∧
        (2 : ℝ) * 1 * Real.exp (c * (t : ℝ)) <
          Real.sqrt (∑ j : Fin 2,
            (elistaSeq A W' α₁ α₂ θ₁' θ₂' (noiselessObservation A xStar) 0 t j -
              xStar j) ^ 2))) := by
  intro A W α₁ α₂ θ k xStar
  have hstall : ∀ t : ℕ,
      elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t = 0 ∧
      Real.sqrt (∑ j : Fin 2,
        (elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) = 1 := by
    intro t
    have hseq : elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t - xStar =
        (∏ i ∈ Finset.range t, (1 - α₂ i * (1 - α₁ i))) • ((0 : Fin 2 → ℝ) - xStar) :=
      elistaSeq_orthogonal_sub_eq (fun _ ↦ by simp [A, W]) α₁ α₂ xStar 0 t
    have hprod : ∏ _i ∈ Finset.range t, (1 - (1 : ℝ) * (1 - (1 : ℝ))) = 1 := by simp
    dsimp only [α₁, α₂] at hseq
    rw [hprod, one_smul, zero_sub] at hseq
    have hx : elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t = 0 := by
      ext j
      have hj := congr_fun hseq j
      simp only [Pi.sub_apply, Pi.neg_apply] at hj
      simp only [Pi.zero_apply]
      linarith
    refine ⟨hx, ?_⟩
    rw [hx, Fin.sum_univ_two]
    simp [xStar]
  have hno_decay : ∀ c : ℝ, c < 0 → ∃ t : ℕ, 1 ≤ t ∧
      (2 : ℝ) * 1 * Real.exp (c * (t : ℝ)) <
        Real.sqrt (∑ j : Fin 2,
          (elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) := by
    intro c hc
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < Real.log 2 / (-c) := div_pos hlog2 (neg_pos.mpr hc)
    obtain ⟨t, ht⟩ := exists_nat_gt (Real.log 2 / (-c))
    have ht_pos : 1 ≤ t := by
      have ht_cast : (0 : ℝ) < (t : ℝ) := hpos.trans ht
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp ht_cast)
    refine ⟨t, ht_pos, ?_⟩
    rw [(hstall t).2]
    have hmul : Real.log 2 < (t : ℝ) * (-c) := (div_lt_iff₀ (neg_pos.mpr hc)).mp ht
    have hct : c * (t : ℝ) < -Real.log 2 := by linarith
    have hexp_lt : Real.exp (c * (t : ℝ)) < 1 / 2 := by
      calc
        Real.exp (c * (t : ℝ)) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hct
        _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg _
        _ = 1 / 2 := by rw [Real.exp_log (by norm_num)]; norm_num
    linarith
  refine ⟨id2_col_norm, id2_generalizedMutualCoherence_eq_zero,
    fun _ ↦ id2_mem_optimalCoherenceWeights, e0_mem_boundedSparseSet,
    id2_isElistaThresholdSchedule α₁ α₂, ?_, hstall, hno_decay, ?_⟩
  · intro _
    rw [id2_generalizedMutualCoherence_eq_zero]
    norm_num [α₁, α₂]
  · intro W' k₁' k₂' θ₁' θ₂' hW' hsched'
    have hW_eq : W' = W := funext fun t ↦ id2_optimalCoherenceWeights_unique (W' t) (hW' t)
    have hschedW : IsElistaThresholdSchedule A W α₁ α₂ θ₁' θ₂' k₁' k₂' 1 2 0 := by
      rwa [← hW_eq]
    have huniq := id2_isElistaThresholdSchedule_unique α₁ α₂ θ₁' θ₂' k₁' k₂' hschedW
    have hθ₁_eq : θ₁' = θ := funext fun t ↦ (huniq t).2.2.1
    have hθ₂_eq : θ₂' = θ := funext fun t ↦ (huniq t).2.2.2
    rw [hW_eq, hθ₁_eq, hθ₂_eq]
    exact ⟨hstall, hno_decay⟩

/-- **Counterexample 1c (completeness of `η₀ < 1` against the strengthened `Theorem 1`
conclusion)**: the stall configuration of `elista_step_size_stall_counterexample` (`A = W^t = I_2`,
`α₁ = α₂ = 1`, `θ₁ = θ₂ = 0`, `k₁ = k₂ = 1`, `B = 1`, `s = 2`) satisfies every hypothesis of
`elista_linear_convergence` at `η₀ = 1` except `η₀ < 1`, and explicitly negates the uniform-rate
conclusion `∃ (cSeq : ℕ → ℝ) (cMax : ℝ), cMax < 0 ∧ (∀ i, cSeq i ≤ cMax) ∧ ...` even without the
`cMax ≤ Real.log ((1 + η₀) / 2)` clause. -/
theorem elista_step_size_stall_negates_uniform_rate_conclusion :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let α₁ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let α₂ : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let θ : ℕ → ℝ := fun _ ↦ (0 : ℝ)
    let k : ℕ → ℕ := fun _ ↦ 1
    (∀ t : ℕ, W t ∈ A.optimalCoherenceWeights) ∧
    (0 : ℝ) ≤ 1 ∧
    IsElistaThresholdSchedule A W α₁ α₂ θ θ k k 1 2 0 ∧
    (∀ t : ℕ, k t ≤ k (t + 1) ∧ k t ≤ k (t + 1)) ∧
    (∀ t : ℕ,
      0 < α₁ t ∧
      α₁ t < 2 / (1 + (2 * (2 : ℝ) - 1) * A.generalizedMutualCoherence) ∧
      0 < α₂ t ∧
      α₂ t < 2 / (1 + (2 * (2 : ℝ) - 1) * A.generalizedMutualCoherence)) ∧
    (∀ t : ℕ, |1 - α₂ t * (1 - α₁ t)| ≤ (1 : ℝ)) ∧
    (2 : ℝ) * A.generalizedMutualCoherence ≤ (1 - (1 : ℝ)) / 80 ∧
    ¬ ∃ (cSeq : ℕ → ℝ) (cMax : ℝ),
      cMax < 0 ∧
      (∀ i : ℕ, cSeq i ≤ cMax) ∧
      ∀ t : ℕ, 1 ≤ t →
        ∀ xStar ∈ boundedSparseSet (1 : ℝ) 2,
          Real.sqrt (∑ j : Fin 2,
            (elistaSeq A W α₁ α₂ θ θ (noiselessObservation A xStar) 0 t j - xStar j) ^ 2) ≤
            (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) := by
  intro A W α₁ α₂ θ k
  rcases elista_step_size_stall_counterexample with
    ⟨_, hμ0, hW, hxStar, hsched, hα, _, hno_decay, _⟩
  refine ⟨hW, zero_le_one, hsched, fun _ ↦ ⟨le_rfl, le_rfl⟩, hα, ?_, ?_, ?_⟩
  · intro _; dsimp only [α₁, α₂]; norm_num
  · rw [hμ0]; norm_num
  · rintro ⟨cSeq, cMax, hcMax, hcSeq_le, hbound⟩
    obtain ⟨t, ht, hlt⟩ := hno_decay cMax hcMax
    have hle := hbound t ht _ hxStar
    have hsum_le : ∑ i ∈ Finset.range t, cSeq i ≤ cMax * (t : ℝ) := by
      calc
        ∑ i ∈ Finset.range t, cSeq i
          ≤ ∑ _i ∈ Finset.range t, cMax := Finset.sum_le_sum fun i _ ↦ hcSeq_le i
        _ = (t : ℝ) * cMax := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = cMax * (t : ℝ) := by ring
    have hexp_le : (2 : ℝ) * 1 * Real.exp (∑ i ∈ Finset.range t, cSeq i) ≤
        (2 : ℝ) * 1 * Real.exp (cMax * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (by norm_num)
    linarith

/-- **Counterexample 2 (`Theorem 1`, `Eq. (8)` equality at $t = 1$)**: for $t = 1$
and a constant sequence $c_i^* = c_0$, `Eq. (8)` (`ELISTA_ICMLworkshop.tex:410–413`)
holds with equality $s B \exp(\sum_{i=0}^{t-1} c_i^*) = s B \exp(c t)$ rather than strict
`<`. -/
theorem elista_exp_sum_eq_at_one_layer_counterexample (s : ℕ) (B c₀ : ℝ) :
    let cSeq : ℕ → ℝ := fun _ ↦ c₀
    let c := (Finset.range 1).sup' ⟨0, Finset.mem_range.mpr Nat.one_pos⟩ cSeq
    (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range 1, cSeq i) =
      (s : ℝ) * B * Real.exp (c * ((1 : ℕ) : ℝ)) ∧
    ¬ ((s : ℝ) * B * Real.exp (∑ i ∈ Finset.range 1, cSeq i) <
      (s : ℝ) * B * Real.exp (c * ((1 : ℕ) : ℝ))) := by
  intro cSeq c
  have heq : (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range 1, cSeq i) =
      (s : ℝ) * B * Real.exp (c * ((1 : ℕ) : ℝ)) := by
    simp [cSeq, c]
  exact ⟨heq, not_lt_of_ge heq.ge⟩

/-- **Counterexample 2 (universal form at $t = 1$)**: for any sequence `cSeq : ℕ → ℝ` (not only
constant sequences), at $t = 1$ with $c = \max_{0 \le i < 1} c_i = c_0$, `Eq. (8)`
(`ELISTA_ICMLworkshop.tex:410–413`) holds with equality
$s B \exp(\sum_{i=0}^{0} c_i) = s B \exp(c \cdot 1)$ rather than strict `<`. -/
theorem elista_exp_sum_eq_at_one_layer_forall (s : ℕ) (B : ℝ) (cSeq : ℕ → ℝ) :
    let c := (Finset.range 1).sup' ⟨0, Finset.mem_range.mpr Nat.one_pos⟩ cSeq
    (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range 1, cSeq i) =
      (s : ℝ) * B * Real.exp (c * ((1 : ℕ) : ℝ)) ∧
    ¬ ((s : ℝ) * B * Real.exp (∑ i ∈ Finset.range 1, cSeq i) <
      (s : ℝ) * B * Real.exp (c * ((1 : ℕ) : ℝ))) := by
  intro c
  have heq : (s : ℝ) * B * Real.exp (∑ i ∈ Finset.range 1, cSeq i) =
      (s : ℝ) * B * Real.exp (c * ((1 : ℕ) : ℝ)) := by
    simp [c]
  exact ⟨heq, not_lt_of_ge heq.ge⟩

end Papers.arxiv_2106_11970

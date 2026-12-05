module

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2101_01302.Backpropagation

import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Regularized Neural Network Training and Gradient Descent Updates

This module formalizes the `L1`- and `L2`-regularized training objectives, exact weight gradients,
mini-batch gradient descent updates, and multi-step training iteration from Section IV (Algorithm 2
and Eqs. (28)--(33)) of `arXiv:2101.01302v1`:

1. **`L2`-Regularized Loss and Gradient Descent**:
   Defines `LayerParams.l2RegLoss` (Eq. (32)), proves exact `HasDerivAt` weight derivatives
   (`LayerParams.hasDerivAt_l2RegLoss_weight` and `LayerParams.hasDerivAt_relu_l2RegLoss_weight`),
   and bridges `LayerParams.gdStepL2Weight` directly to the gradient step of `l2RegLoss`
   (`LayerParams.hasDerivAt_gdStepL2Weight_sub`, Eq. (33)).
2. **`L1`-Regularized Loss and Repaired Weight Update**:
   Defines `LayerParams.l1RegLoss` (Eq. (30)), proves off-zero `HasDerivAt` weight derivatives
   (`LayerParams.hasDerivAt_l1RegLoss_weight` and `LayerParams.hasDerivAt_relu_l1RegLoss_weight`),
   bridges `LayerParams.gdStepL1Weight` directly to the off-zero gradient step of `l1RegLoss`
   (`LayerParams.hasDerivAt_gdStepL1Weight_sub`), and provides a constructive counterexample
   `LayerParams.eq31_l1_update_counterexample` to the printed Eq. (31) update formula.
3. **Gradient Descent Steps and Multi-Step Training Loop (Algorithm 2)**:
   Defines single-step coordinate updates `gdStepL2Weight`, `gdStepBias`, `gdStepL1Weight`, full
   parameter step `gdStepParams` (with exact specializations for unregularized, `L1`, and `L2`
   training, `HasDerivAt` step bridges, and zero-learning-rate invariance), multi-step training
   iteration `trainSteps`, and a nontrivial depth-`3` positive-loss training witness
   `sectionIV_nonzero_training_witness`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_01302.LayerParams.l2RegLoss`,
  `Papers.arxiv_2101_01302.LayerParams.l2RegLoss_def`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_l2RegLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_relu_l2RegLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_gdStepL2Weight_sub`: `L2`-regularized loss and
  exact gradient descent weight update.
* `Papers.arxiv_2101_01302.LayerParams.l1RegLoss`,
  `Papers.arxiv_2101_01302.LayerParams.l1RegLoss_def`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_l1RegLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_relu_l1RegLoss_weight`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_gdStepL1Weight_sub`,
  `Papers.arxiv_2101_01302.LayerParams.eq31_l1_update_counterexample`: `L1`-regularized loss,
  off-zero gradient update, and Eq. (31) counterexample.
* `Papers.arxiv_2101_01302.LayerParams.gdStepL2Weight`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepL2Weight_def`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepBias`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepBias_def`,
  `Papers.arxiv_2101_01302.LayerParams.hasDerivAt_gdStepBias_sub`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepL1Weight`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepL1Weight_def`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepParams`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepParams_def`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepParams_unreg`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepParams_l2`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepParams_l1`,
  `Papers.arxiv_2101_01302.LayerParams.gdStepParams_zero_lr`,
  `Papers.arxiv_2101_01302.LayerParams.trainSteps`,
  `Papers.arxiv_2101_01302.LayerParams.trainSteps_def`,
  `Papers.arxiv_2101_01302.LayerParams.trainSteps_zero`,
  `Papers.arxiv_2101_01302.LayerParams.trainSteps_succ`,
  `Papers.arxiv_2101_01302.LayerParams.trainSteps_zero_lr`,
  `Papers.arxiv_2101_01302.LayerParams.sectionIV_nonzero_training_witness`: mini-batch gradient
  descent steps, Algorithm 2 multi-step iteration, and nontrivial training witness.

## Source correspondence

* Section IV (`L1_reg`, `L1:weights`, Eqs. (30)--(31)): `l1RegLoss`,
  `hasDerivAt_l1RegLoss_weight`, `hasDerivAt_gdStepL1Weight_sub`,
  `eq31_l1_update_counterexample`.
* Section IV (`L2_reg`, `L2_weights`, Eqs. (32)--(33)): `l2RegLoss`,
  `hasDerivAt_l2RegLoss_weight`, `hasDerivAt_gdStepL2Weight_sub`.
* Section IV (`alg:NN`, Eqs. (28)--(29)): `gdStepL2Weight`, `gdStepBias`, `gdStepL1Weight`,
  `gdStepParams`, `trainSteps`, `sectionIV_nonzero_training_witness`.

## Formalization Notes

* In Section IV (``, Eq. (31), lines 425--431), the printed `L1`-regularized
  weight update omits the previous iterate `W^(l)`, the entrywise sign factor `sign(W^(l))`, and
  the factor `1 / 2` from `(regParam / (2 * M)) * sign(W^(l))`, as witnessed constructively by
  `LayerParams.eq31_l1_update_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01302

namespace LayerParams

/-! ### Private Calculus and Sum-Splitting Helpers -/

private lemma sum_updateWeight_eq {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (P : LayerParams L dims) (l₀ : Fin L) (i₀ : Fin (dims l₀.succ))
    (j₀ : Fin (dims l₀.castSucc)) (w : ℝ) (f : ℝ → ℝ) :
    (∑ l : Fin L, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
        f ((P.updateWeight l₀ i₀ j₀ w).weight l i j)) =
      (∑ l : Fin L, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
        f (P.weight l i j)) + (f w - f (P.weight l₀ i₀ j₀)) := by
  have hl_split : ∀ l : Fin L,
      (∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
        f ((P.updateWeight l₀ i₀ j₀ w).weight l i j)) =
      (∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc), f (P.weight l i j)) +
        if l = l₀ then f w - f (P.weight l₀ i₀ j₀) else 0 := by
    intro l
    by_cases hl : l = l₀
    · subst hl
      simp only [↓reduceIte, updateWeight_weight_same]
      have hi_split : ∀ i : Fin (dims l.succ),
          (∑ j : Fin (dims l.castSucc),
            f (if i = i₀ ∧ j = j₀ then w else P.weight l i j)) =
          (∑ j : Fin (dims l.castSucc), f (P.weight l i j)) +
            if i = i₀ then f w - f (P.weight l i j₀) else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, true_and]
          have hj_split : ∀ j : Fin (dims l.castSucc),
              f (if j = j₀ then w else P.weight l i j) =
                f (P.weight l i j) + if j = j₀ then f w - f (P.weight l i j₀) else 0 := by
            intro j
            by_cases hj : j = j₀
            · subst hj; simp
            · simp [hj]
          simp_rw [hj_split]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        · simp [hi]
      simp_rw [hi_split]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    · simp [updateWeight_weight_ne P l₀ i₀ j₀ w hl, hl]
  simp_rw [hl_split]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma hasDerivAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt abs (Real.sign x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    refine (hasDerivAt_neg x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hneg] with y hy
    exact abs_of_neg hy
  · rw [Real.sign_of_pos hpos]
    refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hpos] with y hy
    exact abs_of_pos hy

/-! ### `L2`-Regularized Loss and Gradient Descent Weight Update -/

/-- `L2`-regularized batch MSE loss for a nonempty batch (`0 < M`):
`batchMseLoss P hM act x P_star + (regParam / (2 * M)) * ∑ l, ∑ i, ∑ j, (P.weight l i j) ^ 2`.
-/
noncomputable def l2RegLoss {L M : ℕ} (hM : 0 < M) {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) (regParam : ℝ) : ℝ :=
  P.batchMseLoss hM act x P_star +
    (regParam / (2 * (M : ℝ))) *
      ∑ l : Fin L, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc), (P.weight l i j) ^ 2

/-- Definitional unfolding lemma for `LayerParams.l2RegLoss`. -/
theorem l2RegLoss_def {L M : ℕ} (hM : 0 < M) {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) (regParam : ℝ) :
    P.l2RegLoss hM act x P_star regParam =
      P.batchMseLoss hM act x P_star +
        (regParam / (2 * (M : ℝ))) *
          ∑ l : Fin L, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
            (P.weight l i j) ^ 2 := rfl

/-- Derivative of `l2RegLoss` with respect to `P.weight l i j` for `0 < M`:
`(1 / M) * ∑ m, sampleDelta_m^(l+1)_i * a_m^(l)_j + (regParam / M) * P.weight l i j`. -/
theorem hasDerivAt_l2RegLoss_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).l2RegLoss hM act x P_star regParam)
      ((1 / (M : ℝ)) * (∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j) +
        (regParam / (M : ℝ)) * P.weight l i j)
      (P.weight l i j) := by
  simp only [l2RegLoss_def, sum_updateWeight_eq P l i j _ (fun u ↦ u ^ 2)]
  have hmse := P.hasDerivAt_batchMseLoss_weight hM act actDeriv x P_star l i j hact
  let c : ℝ := ∑ l' : Fin (k + 1), ∑ i' : Fin (dims l'.succ), ∑ j' : Fin (dims l'.castSucc),
    P.weight l' i' j' ^ 2
  have hpen : HasDerivAt
      (fun w ↦ (regParam / (2 * (M : ℝ))) * (c + (w ^ 2 - P.weight l i j ^ 2)))
      ((regParam / (M : ℝ)) * P.weight l i j) (P.weight l i j) := by
    have hsq : HasDerivAt (fun w ↦ w ^ 2 - P.weight l i j ^ 2) (2 * P.weight l i j)
        (P.weight l i j) := by
      simpa using (hasDerivAt_pow 2 (P.weight l i j)).sub_const (P.weight l i j ^ 2)
    have hmul := (hsq.const_add c).const_mul (regParam / (2 * (M : ℝ)))
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hcoef : (regParam / (2 * (M : ℝ))) * (2 * P.weight l i j) =
        (regParam / (M : ℝ)) * P.weight l i j := by
      field_simp
    rwa [hcoef] at hmul
  exact hmse.add hpen

/-- ReLU specialization of the `L2`-regularized batch MSE weight gradient theorem for a nonempty
batch (`0 < M`) under nonzero hidden pre-activations. -/
theorem hasDerivAt_relu_l2RegLoss_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hne : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      P.forwardPre NeuralNetwork.relu (x m) l'.castSucc i' ≠ 0) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).l2RegLoss hM NeuralNetwork.relu x P_star regParam)
      ((1 / (M : ℝ)) * (∑ m : Fin M,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) l i *
          P.forwardAct NeuralNetwork.relu (x m) l.castSucc j) +
        (regParam / (M : ℝ)) * P.weight l i j)
      (P.weight l i j) :=
  P.hasDerivAt_l2RegLoss_weight hM NeuralNetwork.relu reluDeriv x P_star regParam l i j
    (fun m l' hl' i' ↦ hasDerivAt_relu_of_ne_zero (hne m l' hl' i'))

/-! ### `L1`-Regularized Loss, Off-Zero Gradient, and Weight-Update Counterexample -/

/-- `L1`-regularized batch MSE loss for a nonempty batch (`0 < M`):
`batchMseLoss P hM act x P_star + (regParam / (2 * M)) * ∑ l, ∑ i, ∑ j, |P.weight l i j|`. -/
noncomputable def l1RegLoss {L M : ℕ} (hM : 0 < M) {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) (regParam : ℝ) : ℝ :=
  P.batchMseLoss hM act x P_star +
    (regParam / (2 * (M : ℝ))) *
      ∑ l : Fin L, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc), |P.weight l i j|

/-- Definitional unfolding lemma for `LayerParams.l1RegLoss`. -/
theorem l1RegLoss_def {L M : ℕ} (hM : 0 < M) {dims : Fin (L + 1) → ℕ} (P : LayerParams L dims)
    (act : ℝ → ℝ) (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last L)) → ℝ) (regParam : ℝ) :
    P.l1RegLoss hM act x P_star regParam =
      P.batchMseLoss hM act x P_star +
        (regParam / (2 * (M : ℝ))) *
          ∑ l : Fin L, ∑ i : Fin (dims l.succ), ∑ j : Fin (dims l.castSucc),
            |P.weight l i j| := rfl

/-- Off-zero derivative of `l1RegLoss` with respect to `P.weight l i j` (`0 < M` and
`P.weight l i j ≠ 0`):
`(1 / M) * ∑ m, sampleDelta_m^(l+1)_i * a_m^(l)_j + (regParam / (2 * M)) * sign (P.weight l i j)`.
-/
theorem hasDerivAt_l1RegLoss_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hw : P.weight l i j ≠ 0)
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).l1RegLoss hM act x P_star regParam)
      ((1 / (M : ℝ)) * (∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j) +
        (regParam / (2 * (M : ℝ))) * Real.sign (P.weight l i j))
      (P.weight l i j) := by
  simp only [l1RegLoss_def, sum_updateWeight_eq P l i j _ abs]
  have hmse := P.hasDerivAt_batchMseLoss_weight hM act actDeriv x P_star l i j hact
  let c : ℝ := ∑ l' : Fin (k + 1), ∑ i' : Fin (dims l'.succ), ∑ j' : Fin (dims l'.castSucc),
    |P.weight l' i' j'|
  have habs : HasDerivAt (fun w ↦ |w| - |P.weight l i j|) (Real.sign (P.weight l i j))
      (P.weight l i j) := by
    simpa using (hasDerivAt_abs_of_ne_zero hw).sub_const |P.weight l i j|
  exact hmse.add ((habs.const_add c).const_mul (regParam / (2 * (M : ℝ))))

/-- ReLU specialization of the `L1`-regularized batch MSE weight gradient theorem for a nonempty
batch (`0 < M`) under nonzero weights and nonzero hidden pre-activations. -/
theorem hasDerivAt_relu_l1RegLoss_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hw : P.weight l i j ≠ 0)
    (hne : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      P.forwardPre NeuralNetwork.relu (x m) l'.castSucc i' ≠ 0) :
    HasDerivAt
      (fun w ↦ (P.updateWeight l i j w).l1RegLoss hM NeuralNetwork.relu x P_star regParam)
      ((1 / (M : ℝ)) * (∑ m : Fin M,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) l i *
          P.forwardAct NeuralNetwork.relu (x m) l.castSucc j) +
        (regParam / (2 * (M : ℝ))) * Real.sign (P.weight l i j))
      (P.weight l i j) :=
  P.hasDerivAt_l1RegLoss_weight hM NeuralNetwork.relu reluDeriv x P_star regParam l i j hw
    (fun m l' hl' i' ↦ hasDerivAt_relu_of_ne_zero (hne m l' hl' i'))

/-- Constructive counterexample showing that dropping the previous iterate `W`, `sign W`, and
factor `1 / 2` from the `L1` weight update yields a wrong next iterate: on a `1`-layer `1 × 1`
zero-error ReLU network with `W = 2`, `b = 0`, `x = 0`, `P_star = 0`, `M = 1`, `α = 1`, and
`regParam = 1`, the exact `L1`-regularized gradient step equals `3 / 2`, whereas the truncated
formula without `W`, `sign W`, and `1 / 2` evaluates to `-1 ≠ 3 / 2`. -/
theorem eq31_l1_update_counterexample :
    ∃ (P : LayerParams 1 (fun _ ↦ 1)) (x : Fin 1 → Fin 1 → ℝ) (P_star : Fin 1 → Fin 1 → ℝ)
      (α regParam grad : ℝ),
      let hM : 0 < (1 : ℕ) := Nat.zero_lt_one
      P.weight 0 0 0 = 2 ∧
      P.bias 0 0 = 0 ∧
      x 0 0 = 0 ∧
      P_star 0 0 = 0 ∧
      α = 1 ∧
      regParam = 1 ∧
      P.batchMseLoss hM NeuralNetwork.relu x P_star = 0 ∧
      HasDerivAt
        (fun w ↦ (P.updateWeight 0 0 0 w).l1RegLoss hM NeuralNetwork.relu x P_star regParam)
        grad (P.weight 0 0 0) ∧
      P.weight 0 0 0 - α * grad = 3 / 2 ∧
      -(α / (1 : ℝ)) * (∑ m : Fin 1,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 *
          P.forwardAct NeuralNetwork.relu (x m) 0 0) - α * regParam / (1 : ℝ) = -1 ∧
      (3 / 2 : ℝ) ≠ -1 := by
  let P : LayerParams 1 (fun _ ↦ 1) :=
    ⟨fun _ ↦ Matrix.of (fun _ _ ↦ (2 : ℝ)), fun _ _ ↦ 0⟩
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let P_star : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hM : 0 < (1 : ℕ) := Nat.zero_lt_one
  refine ⟨P, x, P_star, 1, 1, 1 / 2, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [batchMseLoss_def]
    simp_rw [sampleLoss_def, forwardFinal_def, forwardPre_def]
    simp [P, x, P_star, Matrix.mulVec, dotProduct]
  · have hderiv := P.hasDerivAt_l1RegLoss_weight hM NeuralNetwork.relu reluDeriv x P_star 1 0 0 0
      (by norm_num [P]) (fun _ l' _ ↦ Fin.elim0 l')
    have hdelta : ∀ m : Fin 1,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 =
          2 * (P.forwardPre NeuralNetwork.relu (x m) 0 0 - P_star m 0) :=
      fun m ↦ P.sampleDelta_last NeuralNetwork.relu reluDeriv (x m) (P_star m) 0
    have hact0 : ∀ m : Fin 1,
        P.forwardAct NeuralNetwork.relu (x m) (Fin.castSucc 0) 0 = x m 0 := fun m ↦ by
      rw [show (0 : Fin 1).castSucc = 0 from rfl, P.forwardAct_zero]
    have hval : (1 / ((1 : ℕ) : ℝ)) * (∑ m : Fin 1,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 *
          P.forwardAct NeuralNetwork.relu (x m) (Fin.castSucc 0) 0) +
        ((1 : ℝ) / (2 * ((1 : ℕ) : ℝ))) * Real.sign (P.weight 0 0 0) = 1 / 2 := by
      have hsign : Real.sign (P.weight 0 0 0) = 1 := Real.sign_of_pos (by norm_num [P])
      rw [hsign]
      simp_rw [hdelta, hact0, forwardPre_def]
      simp [P, x, P_star, Matrix.mulVec, dotProduct]
    rwa [hval] at hderiv
  · norm_num [P]
  · have hdelta : ∀ m : Fin 1,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 =
          2 * (P.forwardPre NeuralNetwork.relu (x m) 0 0 - P_star m 0) :=
      fun m ↦ P.sampleDelta_last NeuralNetwork.relu reluDeriv (x m) (P_star m) 0
    simp_rw [hdelta, forwardPre_def]
    simp [P, x]

/-! ### Gradient Descent Steps and Multi-Step Training Loop -/

/-- Single mini-batch gradient descent weight update for unregularized (`regParam = 0`) or
`L2`-regularized training over a nonempty batch (`0 < M`). -/
noncomputable def gdStepL2Weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    ℝ :=
  if h : 0 < M then
    (1 - α * regParam / (M : ℝ)) * P.weight l i j -
      (α / (M : ℝ)) * ∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j
  else False.elim (h hM)

/-- Definitional unfolding lemma for `LayerParams.gdStepL2Weight`. -/
theorem gdStepL2Weight_def {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    P.gdStepL2Weight hM act actDeriv x P_star α regParam l i j =
      (1 - α * regParam / (M : ℝ)) * P.weight l i j -
        (α / (M : ℝ)) * ∑ m : Fin M,
          P.sampleDelta act actDeriv (x m) (P_star m) l i *
            P.forwardAct act (x m) l.castSucc j := by
  rw [gdStepL2Weight, dite_eq_left hM]

/-- Exact gradient-step theorem for `gdStepL2Weight`: there exists a derivative `grad` of
`l2RegLoss` at `P.weight l i j` such that `gdStepL2Weight` equals `P.weight l i j - α * grad`. -/
theorem hasDerivAt_gdStepL2Weight_sub {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    ∃ grad : ℝ,
      HasDerivAt
        (fun w ↦ (P.updateWeight l i j w).l2RegLoss hM act x P_star regParam)
        grad (P.weight l i j) ∧
      P.gdStepL2Weight hM act actDeriv x P_star α regParam l i j =
        P.weight l i j - α * grad := by
  refine ⟨_, P.hasDerivAt_l2RegLoss_weight hM act actDeriv x P_star regParam l i j hact, ?_⟩
  rw [gdStepL2Weight_def]
  ring

/-- Single mini-batch gradient descent bias update over a nonempty batch (`0 < M`). -/
noncomputable def gdStepBias {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) : ℝ :=
  P.bias l i - α * P.batchDelta hM act actDeriv x P_star l i

/-- Definitional unfolding lemma for `LayerParams.gdStepBias`. -/
theorem gdStepBias_def {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) :
    P.gdStepBias hM act actDeriv x P_star α l i =
      P.bias l i - α * P.batchDelta hM act actDeriv x P_star l i := rfl

/-- Exact gradient-step theorem for `gdStepBias`: there exists a derivative `grad` of
`batchMseLoss` at `P.bias l i` such that `gdStepBias` equals `P.bias l i - α * grad`. -/
theorem hasDerivAt_gdStepBias_sub {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ))
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    ∃ grad : ℝ,
      HasDerivAt
        (fun β ↦ (P.updateBias l i β).batchMseLoss hM act x P_star)
        grad (P.bias l i) ∧
      P.gdStepBias hM act actDeriv x P_star α l i = P.bias l i - α * grad :=
  ⟨_, P.hasDerivAt_batchMseLoss_bias hM act actDeriv x P_star l i hact, rfl⟩

/-- Single mini-batch subgradient weight update for `L1`-regularized training over a nonempty batch
(`0 < M`), using `Real.sign` (which matches the exact derivative whenever `P.weight l i j ≠ 0` and
chooses the zero subgradient `0 ∈ [-1, 1]` at `0`). -/
noncomputable def gdStepL1Weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    ℝ :=
  if h : 0 < M then
    P.weight l i j -
      (α / (M : ℝ)) * (∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j) -
      (α * regParam / (2 * (M : ℝ))) * Real.sign (P.weight l i j)
  else False.elim (h hM)

/-- Definitional unfolding lemma for `LayerParams.gdStepL1Weight`. -/
theorem gdStepL1Weight_def {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    P.gdStepL1Weight hM act actDeriv x P_star α regParam l i j =
      P.weight l i j -
        (α / (M : ℝ)) * (∑ m : Fin M,
          P.sampleDelta act actDeriv (x m) (P_star m) l i * P.forwardAct act (x m) l.castSucc j) -
        (α * regParam / (2 * (M : ℝ))) * Real.sign (P.weight l i j) := by
  rw [gdStepL1Weight, dite_eq_left hM]

/-- Exact gradient-step theorem for `gdStepL1Weight` when `P.weight l i j ≠ 0`: there exists a
derivative `grad` of `l1RegLoss` at `P.weight l i j` such that `gdStepL1Weight` equals
`P.weight l i j - α * grad`. -/
theorem hasDerivAt_gdStepL1Weight_sub {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc))
    (hw : P.weight l i j ≠ 0)
    (hact : ∀ m (l' : Fin k), l.val ≤ l'.val → ∀ i',
      HasDerivAt act (actDeriv (P.forwardPre act (x m) l'.castSucc i'))
        (P.forwardPre act (x m) l'.castSucc i')) :
    ∃ grad : ℝ,
      HasDerivAt
        (fun w ↦ (P.updateWeight l i j w).l1RegLoss hM act x P_star regParam)
        grad (P.weight l i j) ∧
      P.gdStepL1Weight hM act actDeriv x P_star α regParam l i j =
        P.weight l i j - α * grad := by
  refine ⟨_, P.hasDerivAt_l1RegLoss_weight hM act actDeriv x P_star regParam l i j hw hact, ?_⟩
  rw [gdStepL1Weight_def]
  ring

/-- Complete mini-batch gradient descent parameter update across all layers for unregularized,
`L1`-regularized, or `L2`-regularized training over a nonempty batch (`0 < M`). -/
noncomputable def gdStepParams {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) : LayerParams (k + 1) dims where
  weight l := Matrix.of fun i j ↦
    if h : 0 < M then
      (1 - α * regL2 / (M : ℝ)) * P.weight l i j -
        (α / (M : ℝ)) * (∑ m : Fin M,
          P.sampleDelta act actDeriv (x m) (P_star m) l i *
            P.forwardAct act (x m) l.castSucc j) -
        (α * regL1 / (2 * (M : ℝ))) * Real.sign (P.weight l i j)
    else False.elim (h hM)
  bias l i := P.gdStepBias hM act actDeriv x P_star α l i

/-- Definitional unfolding lemma for `LayerParams.gdStepParams`. -/
theorem gdStepParams_def {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) :
    P.gdStepParams hM act actDeriv x P_star α regL1 regL2 =
      { weight := fun l ↦ Matrix.of fun i j ↦
          (1 - α * regL2 / (M : ℝ)) * P.weight l i j -
            (α / (M : ℝ)) * (∑ m : Fin M,
              P.sampleDelta act actDeriv (x m) (P_star m) l i *
                P.forwardAct act (x m) l.castSucc j) -
            (α * regL1 / (2 * (M : ℝ))) * Real.sign (P.weight l i j)
        bias := fun l i ↦ P.gdStepBias hM act actDeriv x P_star α l i } := by
  ext l i j <;> simp [gdStepParams, dite_eq_left hM]

/-- Weight matrix entry after one `gdStepParams` update. -/
@[simp, grind =]
theorem gdStepParams_weight {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    (P.gdStepParams hM act actDeriv x P_star α regL1 regL2).weight l i j =
      (1 - α * regL2 / (M : ℝ)) * P.weight l i j -
        (α / (M : ℝ)) * (∑ m : Fin M,
          P.sampleDelta act actDeriv (x m) (P_star m) l i *
            P.forwardAct act (x m) l.castSucc j) -
        (α * regL1 / (2 * (M : ℝ))) * Real.sign (P.weight l i j) := by
  rw [gdStepParams_def]
  simp

/-- Bias entry after one `gdStepParams` update. -/
@[simp, grind =]
theorem gdStepParams_bias {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) :
    (P.gdStepParams hM act actDeriv x P_star α regL1 regL2).bias l i =
      P.gdStepBias hM act actDeriv x P_star α l i := by
  rw [gdStepParams_def]

/-- Unregularized weight specialization (`regL1 = 0`, `regL2 = 0`) of `gdStepParams`. -/
theorem gdStepParams_unreg {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    (P.gdStepParams hM act actDeriv x P_star α 0 0).weight l i j =
      P.weight l i j - (α / (M : ℝ)) * ∑ m : Fin M,
        P.sampleDelta act actDeriv (x m) (P_star m) l i *
          P.forwardAct act (x m) l.castSucc j := by
  rw [gdStepParams_weight]
  ring

/-- `L2`-regularized specialization (`regL1 = 0`) of `gdStepParams` agrees with `gdStepL2Weight`.
-/
theorem gdStepParams_l2 {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    (P.gdStepParams hM act actDeriv x P_star α 0 regParam).weight l i j =
      P.gdStepL2Weight hM act actDeriv x P_star α regParam l i j := by
  rw [gdStepParams_weight, gdStepL2Weight_def]
  ring

/-- `L1`-regularized specialization (`regL2 = 0`) of `gdStepParams` agrees with `gdStepL1Weight`.
-/
theorem gdStepParams_l1 {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regParam : ℝ) (l : Fin (k + 1)) (i : Fin (dims l.succ)) (j : Fin (dims l.castSucc)) :
    (P.gdStepParams hM act actDeriv x P_star α regParam 0).weight l i j =
      P.gdStepL1Weight hM act actDeriv x P_star α regParam l i j := by
  rw [gdStepParams_weight, gdStepL1Weight_def]
  ring

/-- With zero learning rate (`α = 0`), a single gradient descent step leaves `P` unchanged. -/
@[simp, grind =]
theorem gdStepParams_zero_lr {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (x : Fin M → Fin (dims 0) → ℝ)
    (P_star : Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (regL1 regL2 : ℝ) :
    P.gdStepParams hM act actDeriv x P_star 0 regL1 regL2 = P := by
  ext l i j
  · rw [gdStepParams_weight]
    ring
  · rw [gdStepParams_bias, gdStepBias_def]
    ring

/-- Multi-step mini-batch gradient descent training iteration over an indexed sequence of nonempty
mini-batches `(xBatch n, targetBatch n)` (`0 < M`). -/
noncomputable def trainSteps {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (xBatch : ℕ → Fin M → Fin (dims 0) → ℝ)
    (targetBatch : ℕ → Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) : ℕ → LayerParams (k + 1) dims
  | 0 => P
  | n + 1 =>
    (P.trainSteps hM act actDeriv xBatch targetBatch α regL1 regL2 n).gdStepParams
      hM act actDeriv (xBatch n) (targetBatch n) α regL1 regL2

/-- Definitional unfolding lemma for `LayerParams.trainSteps`. -/
theorem trainSteps_def {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (xBatch : ℕ → Fin M → Fin (dims 0) → ℝ)
    (targetBatch : ℕ → Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) (n : ℕ) :
    P.trainSteps hM act actDeriv xBatch targetBatch α regL1 regL2 n =
      match n with
      | 0 => P
      | m + 1 =>
        (P.trainSteps hM act actDeriv xBatch targetBatch α regL1 regL2 m).gdStepParams
          hM act actDeriv (xBatch m) (targetBatch m) α regL1 regL2 := by
  cases n <;> rfl

/-- Zero iterations of `trainSteps` returns the initial parameter bundle `P`. -/
@[simp, grind =]
theorem trainSteps_zero {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (xBatch : ℕ → Fin M → Fin (dims 0) → ℝ)
    (targetBatch : ℕ → Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) :
    P.trainSteps hM act actDeriv xBatch targetBatch α regL1 regL2 0 = P := rfl

/-- Successor step of `trainSteps`: step `n + 1` applies `gdStepParams` to step `n` on batch `n`.
-/
@[simp, grind =]
theorem trainSteps_succ {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (xBatch : ℕ → Fin M → Fin (dims 0) → ℝ)
    (targetBatch : ℕ → Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (α regL1 regL2 : ℝ) (n : ℕ) :
    P.trainSteps hM act actDeriv xBatch targetBatch α regL1 regL2 (n + 1) =
      (P.trainSteps hM act actDeriv xBatch targetBatch α regL1 regL2 n).gdStepParams
        hM act actDeriv (xBatch n) (targetBatch n) α regL1 regL2 := rfl

/-- With zero learning rate (`α = 0`), any number of training steps leaves `P` unchanged. -/
@[simp, grind =]
theorem trainSteps_zero_lr {k M : ℕ} (hM : 0 < M) {dims : Fin (k + 2) → ℕ}
    (P : LayerParams (k + 1) dims) (act actDeriv : ℝ → ℝ)
    (xBatch : ℕ → Fin M → Fin (dims 0) → ℝ)
    (targetBatch : ℕ → Fin M → Fin (dims (Fin.last (k + 1))) → ℝ)
    (regL1 regL2 : ℝ) (n : ℕ) :
    P.trainSteps hM act actDeriv xBatch targetBatch 0 regL1 regL2 n = P := by
  induction n with
  | zero => exact P.trainSteps_zero hM act actDeriv xBatch targetBatch 0 regL1 regL2
  | succ m ih => rw [trainSteps_succ, ih, gdStepParams_zero_lr]

/-- Concrete nontrivial 3-layer (`k = 2`), `M = 2` ReLU training witness with nonzero weights,
nonzero biases, strictly nonzero hidden pre-activations, positive MSE loss, exact `L1`/`L2`
`HasDerivAt` gradients, and a strictly modified parameter update under `gdStepParams`. -/
theorem sectionIV_nonzero_training_witness :
    ∃ (P : LayerParams 3 (fun _ : Fin 4 ↦ 1)) (x P_star : Fin 2 → Fin 1 → ℝ),
      let hM : 0 < (2 : ℕ) := by norm_num
      0 < P.batchMseLoss hM NeuralNetwork.relu x P_star ∧
      (∀ (m : Fin 2) (l' : Fin 2) (i' : Fin 1),
        P.forwardPre NeuralNetwork.relu (x m) l'.castSucc i' ≠ 0) ∧
      (∃ g₁ g₂ : ℝ,
        HasDerivAt
          (fun w ↦ (P.updateWeight 0 0 0 w).l1RegLoss hM NeuralNetwork.relu x P_star 1)
          g₁ (P.weight 0 0 0) ∧
        HasDerivAt
          (fun w ↦ (P.updateWeight 0 0 0 w).l2RegLoss hM NeuralNetwork.relu x P_star 1)
          g₂ (P.weight 0 0 0)) ∧
      (P.gdStepParams hM NeuralNetwork.relu reluDeriv x P_star (1 / 10) 0 1).weight 0 0 0 ≠
        P.weight 0 0 0 := by
  let dims : Fin 4 → ℕ := fun _ ↦ 1
  let P : LayerParams 3 dims :=
    { weight := fun _ ↦ Matrix.of (fun _ _ ↦ (1 : ℝ))
      bias := fun _ _ ↦ (1 : ℝ) }
  let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 2]
  let P_star : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
  have hM : 0 < (2 : ℕ) := by norm_num
  have hpre0 : ∀ m : Fin 2, P.forwardPre NeuralNetwork.relu (x m) 0 0 =
      if m = 0 then 2 else 3 := fun m ↦ by
    rw [forwardPre_def, show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl, forwardAct_zero]
    fin_cases m <;> simp [P, x, Matrix.mulVec, dotProduct] <;> norm_num
  have hact1 : ∀ m : Fin 2, P.forwardAct NeuralNetwork.relu (x m) 1 0 =
      if m = 0 then 2 else 3 := fun m ↦ by
    have hsucc : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    rw [hsucc, forwardAct_succ, NeuralNetwork.multidimAct_apply, hpre0 m, NeuralNetwork.relu_def]
    fin_cases m <;> norm_num
  have hpre1 : ∀ m : Fin 2, P.forwardPre NeuralNetwork.relu (x m) 1 0 =
      if m = 0 then 3 else 4 := fun m ↦ by
    rw [forwardPre_def]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, dims, Fin.sum_univ_one]
    rw [show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, hact1 m]
    fin_cases m <;> simp [P] <;> norm_num
  have hact2 : ∀ m : Fin 2, P.forwardAct NeuralNetwork.relu (x m) 2 0 =
      if m = 0 then 3 else 4 := fun m ↦ by
    have hsucc : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    rw [hsucc, forwardAct_succ, NeuralNetwork.multidimAct_apply, hpre1 m, NeuralNetwork.relu_def]
    fin_cases m <;> norm_num
  have hpre2 : ∀ m : Fin 2, P.forwardPre NeuralNetwork.relu (x m) 2 0 =
      if m = 0 then 4 else 5 := fun m ↦ by
    rw [forwardPre_def]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, dims, Fin.sum_univ_one]
    rw [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, hact2 m]
    fin_cases m <;> simp [P] <;> norm_num
  have hne : ∀ (m : Fin 2) (l' : Fin 2) (i' : Fin 1),
      P.forwardPre NeuralNetwork.relu (x m) l'.castSucc i' ≠ 0 := by
    intro m l' i'
    have hi' : i' = 0 := Fin.ext (by omega)
    rw [hi']
    fin_cases l'
    · rw [show (⟨0, by omega⟩ : Fin 2).castSucc = (0 : Fin 3) from rfl, hpre0 m]
      fin_cases m <;> norm_num
    · rw [show (⟨1, by omega⟩ : Fin 2).castSucc = (1 : Fin 3) from rfl, hpre1 m]
      fin_cases m <;> norm_num
  have hloss : 0 < P.batchMseLoss hM NeuralNetwork.relu x P_star := by
    rw [batchMseLoss_def]
    have hfin : ∀ m : Fin 2, P.forwardFinal NeuralNetwork.relu (x m) 0 =
        if m = 0 then 4 else 5 := fun m ↦ by
      rw [forwardFinal_def]
      exact hpre2 m
    simp_rw [sampleLoss_def, dims, Fin.sum_univ_one, hfin]
    norm_num [P_star]
  have hg1 := P.hasDerivAt_relu_l1RegLoss_weight hM x P_star 1 0 0 0
    (by simp [P]) (fun m l' _ i' ↦ hne m l' i')
  have hg2 := P.hasDerivAt_relu_l2RegLoss_weight hM x P_star 1 0 0 0
    (fun m l' _ i' ↦ hne m l' i')
  have hstep :
      (P.gdStepParams hM NeuralNetwork.relu reluDeriv x P_star (1 / 10) 0 1).weight 0 0 0 ≠
        P.weight 0 0 0 := by
    rw [gdStepParams_weight]
    have hpos_sum : 0 < ∑ m : Fin 2,
        P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 *
          P.forwardAct NeuralNetwork.relu (x m) (0 : Fin 3).castSucc 0 := by
      have hd2 : ∀ m : Fin 2,
          P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 2 0 =
            if m = 0 then 6 else 8 := fun m ↦ by
        rw [show (2 : Fin 3) = Fin.last 2 from rfl, P.sampleDelta_last,
          show (Fin.last 2 : Fin 3) = (2 : Fin 3) from rfl, hpre2 m]
        fin_cases m <;> norm_num [P_star]
      have hd1 : ∀ m : Fin 2,
          P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 1 0 =
            if m = 0 then 6 else 8 := fun m ↦ by
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, P.sampleDelta_succ,
          show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hpre1 m, reluDeriv_def]
        have hpos : 0 < if m = 0 then (3 : ℝ) else 4 := by fin_cases m <;> norm_num
        dsimp only [dims]
        rw [ite_eq_left hpos, one_mul, Fin.sum_univ_one]
        have hd2' := hd2 m
        simpa [P] using hd2'
      have hd0 : ∀ m : Fin 2,
          P.sampleDelta NeuralNetwork.relu reluDeriv (x m) (P_star m) 0 0 =
            if m = 0 then 6 else 8 := fun m ↦ by
        rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, P.sampleDelta_succ,
          show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, hpre0 m, reluDeriv_def]
        have hpos : 0 < if m = 0 then (2 : ℝ) else 3 := by fin_cases m <;> norm_num
        dsimp only [dims]
        rw [ite_eq_left hpos, one_mul, Fin.sum_univ_one]
        have hd1' := hd1 m
        simpa [P] using hd1'
      have ha0 : ∀ m : Fin 2, P.forwardAct NeuralNetwork.relu (x m) (0 : Fin 3).castSucc 0 =
          if m = 0 then 1 else 2 := fun m ↦ by
        rw [show (0 : Fin 3).castSucc = 0 from rfl, P.forwardAct_zero]
        fin_cases m <;> rfl
      simp_rw [hd0, ha0]
      norm_num
    have hP00 : P.weight 0 0 0 = 1 := rfl
    rw [hP00]
    nlinarith
  exact ⟨P, x, P_star, hloss, hne, ⟨_, _, hg1, hg2⟩, hstep⟩

end LayerParams

end Papers.arxiv_2101_01302

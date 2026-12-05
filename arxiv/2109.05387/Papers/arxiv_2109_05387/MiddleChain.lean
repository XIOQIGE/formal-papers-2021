module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Levin, Chandan Tankala, "Fast
   mixing of a randomized shift-register Markov chain", arXiv:2109.05387,
   https://arxiv.org/abs/2109.05387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05387.Defs

/-!
# Middle-Coordinate Shift-Register Markov Chain on Even-Dimensional Hypercubes

Exact finite-time uniform mixing of the middle-coordinate shift-register Markov chain $Q_2$ on the
even-dimensional hypercube $(\mathbb{Z}/2\mathbb{Z})^{2m}$ (`Fin (2 * m) → ZMod 2`). At each step,
an independent uniform bit $R \in \mathbb{Z}/2\mathbb{Z}$ is added to the middle coordinate
(1-indexed coordinate $m$, i.e., 0-indexed `⟨m - 1, _⟩ : Fin (2 * m)`) and the linear
shift-register bijection $f$ (`shiftRegisterMap`) is applied.

After $t = 2m$ steps from any starting state $x_0 \in (\mathbb{Z}/2\mathbb{Z})^{2m}$, the state is
an affine transformation $B R + \vec{x}$ of the $2m$ driving bits
$R \in (\mathbb{Z}/2\mathbb{Z})^{2m}$
whose block matrix $B = \begin{bmatrix} I_m & C_m \\ I_m & I_m \end{bmatrix}$ has explicit inverse
$\begin{bmatrix} U_m & I_m + U_m \\ U_m & U_m \end{bmatrix}$ and determinant $1$ over
$\mathbb{Z}/2\mathbb{Z}$. Consequently, $Q_2^{2m}(x, \cdot)$ is exactly uniform on
$(\mathbb{Z}/2\mathbb{Z})^{2m}$ for every $m \ge 1$, whereas for $t < 2m$ the reachable support from
any $x$ has cardinality at most $2^t \le 2^{2m - 1}$ and total-variation distance at least $1 / 2$,
yielding exact total-variation mixing times equal to $2m$.

## Main declarations

* `middleFlipWalk`, `isStochasticMatrix_middleFlipWalk`,
  `Papers.arxiv_2109_05387.isReversibleMeasure_middleFlipWalk`,
  `Papers.arxiv_2109_05387.isStationaryMeasure_middleFlipWalk`.
* `Papers.arxiv_2109_05387.middleShiftRegisterChain`,
  `Papers.arxiv_2109_05387.isStochasticMatrix_middleShiftRegisterChain`,
  `Papers.arxiv_2109_05387.isStationaryMeasure_middleShiftRegisterChain`.
* `Papers.arxiv_2109_05387.middleStep`, `Papers.arxiv_2109_05387.middleTrajectory`,
  `Papers.arxiv_2109_05387.middleTrajectory_eq_shiftRegisterTrajectory`,
  `Papers.arxiv_2109_05387.sum_middleShiftRegisterChain_pow_mul_of_pos`,
  `Papers.arxiv_2109_05387.middleTrajectory_eq_add_sum`,
  `Papers.arxiv_2109_05387.middleTrajectory_zero_dim_six_table`.
* `middleShiftInit`, `shiftRegisterMatrix_pow_self_mulVec`,
  `middleTransformMatrix`, `middleTrajectory_two_mul_eq`,
  `Papers.arxiv_2109_05387.middleTransformInv`,
  `Papers.arxiv_2109_05387.middleTransformMatrix_mul_middleTransformInv`,
  `Papers.arxiv_2109_05387.middleTransformInv_mul_middleTransformMatrix`,
  `Papers.arxiv_2109_05387.det_middleTransformMatrix`,
  `Papers.arxiv_2109_05387.bijective_middleTrajectory_two_mul`.
* `Papers.arxiv_2109_05387.middleShiftRegisterChain_pow_two_mul_apply`,
  `Papers.arxiv_2109_05387.tvDistVec_middleShiftRegisterChain_pow_two_mul`,
  `Papers.arxiv_2109_05387.maxTvDist_middleShiftRegisterChain_two_mul`,
  `Papers.arxiv_2109_05387.maxTvDist_middleShiftRegisterChain_of_two_mul_le`,
  `Papers.arxiv_2109_05387.half_le_tvDistVec_middleShiftRegisterChain_pow_of_lt`,
  `Papers.arxiv_2109_05387.half_le_maxTvDist_middleShiftRegisterChain_of_lt`,
  `Papers.arxiv_2109_05387.strictMixingTime_middleShiftRegisterChain`,
  `Papers.arxiv_2109_05387.stdStrictMixingTime_middleShiftRegisterChain`,
  `Papers.arxiv_2109_05387.mixingTime_middleShiftRegisterChain`.

## Source correspondence

`hypercube_revised.tex`:
* `\label{section:6}`: `Papers.arxiv_2109_05387.middleFlipWalk`,
  `Papers.arxiv_2109_05387.middleShiftRegisterChain`, `Papers.arxiv_2109_05387.middleStep`,
  `Papers.arxiv_2109_05387.middleTrajectory`,
  `Papers.arxiv_2109_05387.sum_middleShiftRegisterChain_pow_mul_of_pos`,
  `Papers.arxiv_2109_05387.middleTrajectory_eq_add_sum`, `Papers.arxiv_2109_05387.middleShiftInit`,
  `Papers.arxiv_2109_05387.shiftRegisterMatrix_pow_self_mulVec`,
  `middleTransformMatrix`, `middleTrajectory_two_mul_eq`,
  `Papers.arxiv_2109_05387.middleTransformInv`, `Papers.arxiv_2109_05387.det_middleTransformMatrix`,
  `Papers.arxiv_2109_05387.bijective_middleTrajectory_two_mul`.
* `\label{table:1}`: `Papers.arxiv_2109_05387.middleTrajectory_zero_dim_six_table`.
* `\label{t2}`: `Papers.arxiv_2109_05387.middleShiftRegisterChain_pow_two_mul_apply`,
  `Papers.arxiv_2109_05387.tvDistVec_middleShiftRegisterChain_pow_two_mul`,
  `Papers.arxiv_2109_05387.maxTvDist_middleShiftRegisterChain_two_mul`,
  `Papers.arxiv_2109_05387.maxTvDist_middleShiftRegisterChain_of_two_mul_le`,
  `Papers.arxiv_2109_05387.half_le_tvDistVec_middleShiftRegisterChain_pow_of_lt`,
  `Papers.arxiv_2109_05387.half_le_maxTvDist_middleShiftRegisterChain_of_lt`,
  `Papers.arxiv_2109_05387.strictMixingTime_middleShiftRegisterChain`,
  `Papers.arxiv_2109_05387.stdStrictMixingTime_middleShiftRegisterChain`,
  `Papers.arxiv_2109_05387.mixingTime_middleShiftRegisterChain`.

## Formalization notes

In Section 5 (lines 1124, 1135, 1139, 1149, 1155), the coordinate display contains minor index
typos (`Z_1, \ldots, Z_m` for `Z_1, \ldots, Z_n`, `Z_m = R_n \oplus x_{m-1}` for
`Z_m = R_m \oplus x_{m-1}`, `Z_{2n}` for `Z_{2m} = R_m \oplus R_{2m} \oplus x_{2m-1}`,
`R_{n+2}` for `R_{m+2}`, and `R = (R_1, \ldots, Z_n)^T` for `R = (R_1, \ldots, R_n)^T`); the
matrix $B$, shift vector $\vec{x}$ in lines 1162–1170, and the main theorem hold verbatim.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2109_05387

/-! ### 1. Middle-coordinate chain `Q₂` and driving-bit trajectories -/

section MiddleChain

/-- Transition matrix of the random half-step on `Fin (2 * m) → ZMod 2` that adds a uniform random
bit `r : ZMod 2` to the middle coordinate `⟨m - 1, _⟩` when `0 < m` (and is the identity matrix when
`m = 0`). -/
noncomputable def middleFlipWalk (m : ℕ) :
    Matrix (Fin (2 * m) → ZMod 2) (Fin (2 * m) → ZMod 2) ℝ :=
  fun x y ↦ if hm : 0 < m then
    (1 / 2 : ℝ) * ∑ r : ZMod 2, (if y = x + Pi.single ⟨m - 1, by omega⟩ r then 1 else 0)
  else if y = x then 1 else 0

lemma middleFlipWalk_def (m : ℕ) : middleFlipWalk m = fun x y ↦
    if hm : 0 < m then
      (1 / 2 : ℝ) * ∑ r : ZMod 2, (if y = x + Pi.single ⟨m - 1, by omega⟩ r then 1 else 0)
    else if y = x then 1 else 0 := rfl

@[simp, grind =] lemma middleFlipWalk_apply (m : ℕ) (x y : Fin (2 * m) → ZMod 2) :
    middleFlipWalk m x y = if hm : 0 < m then
      (1 / 2 : ℝ) * ∑ r : ZMod 2, (if y = x + Pi.single ⟨m - 1, by omega⟩ r then 1 else 0)
    else if y = x then 1 else 0 := rfl

/-- One-step expectation formula for `middleFlipWalk m` when `0 < m`. -/
theorem sum_middleFlipWalk_mul_of_pos {m : ℕ} (hm : 0 < m) (x : Fin (2 * m) → ZMod 2)
    (g : (Fin (2 * m) → ZMod 2) → ℝ) :
    ∑ y, middleFlipWalk m x y * g y =
      (1 / 2 : ℝ) * ∑ r : ZMod 2, g (x + Pi.single ⟨m - 1, by omega⟩ r) := by
  simp only [middleFlipWalk_apply, hm, ↓reduceDIte, mul_assoc, ← mul_sum]
  congr 1
  rw [sum_congr rfl fun _ _ ↦ sum_mul _ _ _, sum_comm]
  exact sum_congr rfl fun r _ ↦ by
    rw [Fintype.sum_eq_single (x + Pi.single ⟨m - 1, by omega⟩ r) (fun y hy ↦ by simp [hy])]
    simp

private lemma isSymm_middleFlipWalk (m : ℕ) : (middleFlipWalk m).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, middleFlipWalk_apply]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    have hiff :
        x = y + Pi.single ⟨m - 1, by omega⟩ r ↔ y = x + Pi.single ⟨m - 1, by omega⟩ r := by
      constructor <;> intro h <;> subst h <;> ext j <;>
        simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]
    simp [hiff]
  · simp [hm, eq_comm]

/-- `middleFlipWalk m` is row-stochastic for every `m : ℕ`. -/
theorem isStochasticMatrix_middleFlipWalk (m : ℕ) : IsStochasticMatrix (middleFlipWalk m) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [middleFlipWalk_apply]
    split_ifs
    · exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    all_goals norm_num
  · by_cases hm : 0 < m
    · have h := sum_middleFlipWalk_mul_of_pos hm x (fun _ ↦ 1)
      simp only [mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
      linarith
    · simp [middleFlipWalk_apply, hm]

/-- `middleFlipWalk m` is reversible with respect to `uniformDist (Fin (2 * m) → ZMod 2)`. -/
theorem isReversibleMeasure_middleFlipWalk (m : ℕ) :
    IsReversibleMeasure (middleFlipWalk m) (uniformDist (Fin (2 * m) → ZMod 2)) :=
  (isReversibleMeasure_iff _ _).mpr fun x y ↦ by
    rw [uniformDist_apply, uniformDist_apply, (isSymm_middleFlipWalk m).apply x y]

/-- `uniformDist (Fin (2 * m) → ZMod 2)` is stationary for `middleFlipWalk m`. -/
theorem isStationaryMeasure_middleFlipWalk (m : ℕ) :
    IsStationaryMeasure (middleFlipWalk m) (uniformDist (Fin (2 * m) → ZMod 2)) :=
  (isReversibleMeasure_middleFlipWalk m).isStationaryMeasure (isStochasticMatrix_middleFlipWalk m)

/-- Transition matrix `Q₂ = middleFlipWalk m * shiftRegisterPermMatrix (2 * m)` of the
middle-coordinate randomized shift-register Markov chain on `Fin (2 * m) → ZMod 2`. -/
noncomputable def middleShiftRegisterChain (m : ℕ) :
    Matrix (Fin (2 * m) → ZMod 2) (Fin (2 * m) → ZMod 2) ℝ :=
  middleFlipWalk m * shiftRegisterPermMatrix (2 * m)

lemma middleShiftRegisterChain_def (m : ℕ) :
    middleShiftRegisterChain m = middleFlipWalk m * shiftRegisterPermMatrix (2 * m) := rfl

@[simp, grind =] lemma middleShiftRegisterChain_apply (m : ℕ) (x y : Fin (2 * m) → ZMod 2) :
    middleShiftRegisterChain m x y =
      middleFlipWalk m x ((shiftRegisterEquiv (2 * m)).symm y) := by
  rw [middleShiftRegisterChain_def, mul_shiftRegisterPermMatrix_apply]

lemma middleShiftRegisterChain_shiftRegisterMap {m : ℕ} (x y : Fin (2 * m) → ZMod 2) :
    middleShiftRegisterChain m x (shiftRegisterMap y) = middleFlipWalk m x y := by
  rw [middleShiftRegisterChain_def, mul_shiftRegisterPermMatrix_shiftRegisterMap]

/-- `middleShiftRegisterChain m` is row-stochastic for every `m : ℕ`. -/
theorem isStochasticMatrix_middleShiftRegisterChain (m : ℕ) :
    IsStochasticMatrix (middleShiftRegisterChain m) :=
  middleShiftRegisterChain_def m ▸ (isStochasticMatrix_middleFlipWalk m).mul
    (isStochasticMatrix_shiftRegisterPermMatrix (2 * m))

/-- `uniformDist (Fin (2 * m) → ZMod 2)` is stationary for `middleShiftRegisterChain m`. -/
theorem isStationaryMeasure_middleShiftRegisterChain (m : ℕ) :
    IsStationaryMeasure (middleShiftRegisterChain m) (uniformDist (Fin (2 * m) → ZMod 2)) := by
  rw [isStationaryMeasure_iff, middleShiftRegisterChain_def, ← Matrix.vecMul_vecMul,
    (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_middleFlipWalk m),
    (isStationaryMeasure_iff _ _).mp (isStationaryMeasure_shiftRegisterPermMatrix (2 * m))]

/-- Single driving-bit transition step on `Fin (2 * m) → ZMod 2`, adding `r` at coordinate
`⟨m - 1, _⟩` and applying `shiftRegisterMap` when `0 < m` (and fixing `x` when `m = 0`). -/
def middleStep {m : ℕ} (x : Fin (2 * m) → ZMod 2) (r : ZMod 2) : Fin (2 * m) → ZMod 2 :=
  if hm : 0 < m then shiftRegisterMap (x + Pi.single ⟨m - 1, by omega⟩ r) else x

lemma middleStep_def {m : ℕ} (x : Fin (2 * m) → ZMod 2) (r : ZMod 2) :
    middleStep x r =
      if hm : 0 < m then shiftRegisterMap (x + Pi.single ⟨m - 1, by omega⟩ r) else x := rfl

@[simp, grind =] lemma middleStep_eq {m : ℕ} (x : Fin (2 * m) → ZMod 2) (r : ZMod 2) :
    middleStep x r =
      if hm : 0 < m then shiftRegisterMap (x + Pi.single ⟨m - 1, by omega⟩ r) else x := rfl

lemma middleStep_of_pos {m : ℕ} (hm : 0 < m) (x : Fin (2 * m) → ZMod 2) (r : ZMod 2) :
    middleStep x r = shiftRegisterMap (x + Pi.single ⟨m - 1, by omega⟩ r) := by
  simp [hm]

private lemma sum_middleShiftRegisterChain_mul {m : ℕ} (x : Fin (2 * m) → ZMod 2)
    (g : (Fin (2 * m) → ZMod 2) → ℝ) :
    ∑ y, middleShiftRegisterChain m x y * g y =
      ∑ z, middleFlipWalk m x z * g (shiftRegisterMap z) :=
  (Fintype.sum_equiv (shiftRegisterEquiv (2 * m))
    (fun z ↦ middleFlipWalk m x z * g (shiftRegisterMap z))
    (fun y ↦ middleShiftRegisterChain m x y * g y) fun z ↦ by
      rw [shiftRegisterEquiv_apply, middleShiftRegisterChain_shiftRegisterMap]).symm

/-- One-step expectation formula for `middleShiftRegisterChain m` (`0 < m`) over the driving bit
`r : ZMod 2`. -/
theorem sum_middleShiftRegisterChain_mul_of_pos {m : ℕ} (hm : 0 < m)
    (x : Fin (2 * m) → ZMod 2) (g : (Fin (2 * m) → ZMod 2) → ℝ) :
    ∑ y, middleShiftRegisterChain m x y * g y =
      (1 / 2 : ℝ) * ∑ r : ZMod 2, g (middleStep x r) := by
  rw [sum_middleShiftRegisterChain_mul, sum_middleFlipWalk_mul_of_pos hm]
  simp_rw [middleStep_of_pos hm]

/-- Trajectory state in `Fin (2 * m) → ZMod 2` after `t` middle-coordinate driving steps from `x₀`
driven by the bit sequence `r : Fin t → ZMod 2`. -/
def middleTrajectory {m : ℕ} (x₀ : Fin (2 * m) → ZMod 2) :
    ∀ {t : ℕ}, (Fin t → ZMod 2) → (Fin (2 * m) → ZMod 2)
  | 0, _ => x₀
  | t + 1, r => middleStep (middleTrajectory x₀ (Fin.init r)) (r (Fin.last t))

lemma middleTrajectory_def {m : ℕ} (x₀ : Fin (2 * m) → ZMod 2) :
    middleTrajectory (t := 0) x₀ = fun _ ↦ x₀ := rfl

@[simp, grind =] lemma middleTrajectory_zero {m : ℕ} (x₀ : Fin (2 * m) → ZMod 2)
    (r : Fin 0 → ZMod 2) : middleTrajectory x₀ r = x₀ := rfl

lemma middleTrajectory_succ {m t : ℕ} (x₀ : Fin (2 * m) → ZMod 2)
    (r : Fin (t + 1) → ZMod 2) :
    middleTrajectory x₀ r = middleStep (middleTrajectory x₀ (Fin.init r)) (r (Fin.last t)) := rfl

@[simp] lemma middleTrajectory_snoc {m t : ℕ} (x₀ : Fin (2 * m) → ZMod 2)
    (r : Fin t → ZMod 2) (b : ZMod 2) :
    middleTrajectory x₀ (Fin.snoc r b) = middleStep (middleTrajectory x₀ r) b := by
  rw [middleTrajectory_succ, Fin.init_snoc, Fin.snoc_last]

/-- For `0 < m`, `middleTrajectory` agrees with `shiftRegisterTrajectory` evaluated at the constant
coordinate sequence `fun _ ↦ ⟨m - 1, _⟩`. -/
theorem middleTrajectory_eq_shiftRegisterTrajectory {m : ℕ} (hm : 0 < m) {t : ℕ}
    (x₀ : Fin (2 * m) → ZMod 2) (r : Fin t → ZMod 2) :
    middleTrajectory x₀ r =
      shiftRegisterTrajectory x₀ r (fun _ : Fin t ↦ ⟨m - 1, by omega⟩) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [middleTrajectory_succ, shiftRegisterTrajectory_succ, middleStep_of_pos hm,
      shiftRegisterStep_def, ih (Fin.init r)]
    rfl

private def snocBitEquiv (t : ℕ) : ((Fin t → ZMod 2) × ZMod 2) ≃ (Fin (t + 1) → ZMod 2) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last t)),
    fun p ↦ by ext <;> simp, Fin.snoc_init_self⟩

/-- Exact `t`-step expectation identity (`0 < m`) for `middleShiftRegisterChain m` over uniform
driving bit sequences `r : Fin t → ZMod 2`. -/
theorem sum_middleShiftRegisterChain_pow_mul_of_pos {m : ℕ} (hm : 0 < m) (t : ℕ)
    (x₀ : Fin (2 * m) → ZMod 2) (g : (Fin (2 * m) → ZMod 2) → ℝ) :
    ∑ y, (middleShiftRegisterChain m ^ t) x₀ y * g y =
      ((2 : ℝ) ^ t)⁻¹ * ∑ r : Fin t → ZMod 2, g (middleTrajectory x₀ r) := by
  induction t generalizing g with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have hmul : ∑ y, (middleShiftRegisterChain m ^ (t + 1)) x₀ y * g y =
        ∑ z, (middleShiftRegisterChain m ^ t) x₀ z *
          ∑ y, middleShiftRegisterChain m z y * g y := by
      simp_rw [pow_succ, Matrix.mul_apply, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hmul, ih (fun z ↦ ∑ y, middleShiftRegisterChain m z y * g y)]
    simp_rw [sum_middleShiftRegisterChain_mul_of_pos hm, ← mul_sum]
    rw [← mul_assoc, show ((2 : ℝ) ^ t)⁻¹ * (1 / 2 : ℝ) = ((2 : ℝ) ^ (t + 1))⁻¹ by
      rw [one_div, ← mul_inv, ← pow_succ]]
    congr 1
    rw [← sum_product']
    exact Fintype.sum_equiv (snocBitEquiv t) _ _ fun p ↦ by
      change _ = g (middleTrajectory x₀ (Fin.snoc p.1 p.2))
      rw [middleTrajectory_snoc]

/-- Closed-form linear expansion of `middleTrajectory x₀ r` (`0 < m`) over `ZMod 2`. -/
theorem middleTrajectory_eq_add_sum {m : ℕ} (hm : 0 < m) (t : ℕ)
    (x₀ : Fin (2 * m) → ZMod 2) (r : Fin t → ZMod 2) :
    middleTrajectory x₀ r = (shiftRegisterMatrix (2 * m) ^ t) *ᵥ x₀ +
      ∑ j : Fin t, (shiftRegisterMatrix (2 * m) ^ (t - j.val)) *ᵥ
        Pi.single ⟨m - 1, by omega⟩ (r j) := by
  rw [middleTrajectory_eq_shiftRegisterTrajectory hm, shiftRegisterTrajectory_eq_add_sum]

private lemma middleStep_three_vec (a₀ a₁ a₂ a₃ a₄ a₅ b : ZMod 2) :
    middleStep (m := 3) ![a₀, a₁, a₂, a₃, a₄, a₅] b =
      ![a₁, a₂ + b, a₃, a₄, a₅, a₀ + a₁ + (a₂ + b) + a₃ + a₄ + a₅] := by
  rw [middleStep_of_pos (by decide : 0 < 3)]
  set v : Fin (2 * 3) → ZMod 2 :=
    ![a₀, a₁, a₂, a₃, a₄, a₅] + Pi.single ⟨3 - 1, by omega⟩ b
  have hv0 : v 0 = a₀ := by dsimp [v]; rw [Pi.single_eq_of_ne (by decide), add_zero]
  have hv1 : v 1 = a₁ := by dsimp [v]; rw [Pi.single_eq_of_ne (by decide), add_zero]
  have hv2 : v 2 = a₂ + b := by dsimp [v]; rw [Pi.single_eq_same]
  have hv3 : v 3 = a₃ := by dsimp [v]; rw [Pi.single_eq_of_ne (by decide), add_zero]
  have hv4 : v 4 = a₄ := by dsimp [v]; rw [Pi.single_eq_of_ne (by decide), add_zero]
  have hv5 : v 5 = a₅ := by dsimp [v]; rw [Pi.single_eq_of_ne (by decide), add_zero]
  ext ⟨j, hj⟩
  rcases j with _ | _ | _ | _ | _ | _ | j
  · exact (shiftRegisterMap_apply_of_lt v 0 (by decide)).trans hv1
  · exact (shiftRegisterMap_apply_of_lt v 1 (by decide)).trans hv2
  · exact (shiftRegisterMap_apply_of_lt v 2 (by decide)).trans hv3
  · exact (shiftRegisterMap_apply_of_lt v 3 (by decide)).trans hv4
  · exact (shiftRegisterMap_apply_of_lt v 4 (by decide)).trans hv5
  · change shiftRegisterMap v 5 = a₀ + a₁ + (a₂ + b) + a₃ + a₄ + a₅
    rw [shiftRegisterMap_apply_of_eq v 5 rfl, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5]
  · omega

/-- Explicit coordinate evolution of `middleTrajectory (m := 3) 0` on `Fin (2 * 3) → ZMod 2` at
steps `t = 0, 1, 2, 3, 4, 5, 6` for an arbitrary six-bit driving sequence `r : Fin 6 → ZMod 2`. -/
theorem middleTrajectory_zero_dim_six_table (r : Fin 6 → ZMod 2) :
    middleTrajectory (m := 3) 0 (fun i : Fin 0 ↦ r ⟨i.val, by omega⟩) =
      ![0, 0, 0, 0, 0, 0] ∧
    middleTrajectory (m := 3) 0 (fun i : Fin 1 ↦ r ⟨i.val, by omega⟩) =
      ![0, r 0, 0, 0, 0, r 0] ∧
    middleTrajectory (m := 3) 0 (fun i : Fin 2 ↦ r ⟨i.val, by omega⟩) =
      ![r 0, r 1, 0, 0, r 0, r 1] ∧
    middleTrajectory (m := 3) 0 (fun i : Fin 3 ↦ r ⟨i.val, by omega⟩) =
      ![r 1, r 2, 0, r 0, r 1, r 2] ∧
    middleTrajectory (m := 3) 0 (fun i : Fin 4 ↦ r ⟨i.val, by omega⟩) =
      ![r 2, r 3, r 0, r 1, r 2, r 0 + r 3] ∧
    middleTrajectory (m := 3) 0 (fun i : Fin 5 ↦ r ⟨i.val, by omega⟩) =
      ![r 3, r 0 + r 4, r 1, r 2, r 0 + r 3, r 1 + r 4] ∧
    middleTrajectory (m := 3) 0 r =
      ![r 0 + r 4, r 1 + r 5, r 2, r 0 + r 3, r 1 + r 4, r 2 + r 5] := by
  have h0 : middleTrajectory (m := 3) 0 (fun i : Fin 0 ↦ r ⟨i.val, by omega⟩) =
      ![0, 0, 0, 0, 0, 0] := by
    ext ⟨j, hj⟩
    rcases j with _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
  have h1 : middleTrajectory (m := 3) 0 (fun i : Fin 1 ↦ r ⟨i.val, by omega⟩) =
      ![0, r 0, 0, 0, 0, r 0] := by
    rw [middleTrajectory_succ, show Fin.init _ = (fun i : Fin 0 ↦ r ⟨i.val, by omega⟩) from rfl,
      h0, middleStep_three_vec]
    simp
  have h2 : middleTrajectory (m := 3) 0 (fun i : Fin 2 ↦ r ⟨i.val, by omega⟩) =
      ![r 0, r 1, 0, 0, r 0, r 1] := by
    rw [middleTrajectory_succ, show Fin.init _ = (fun i : Fin 1 ↦ r ⟨i.val, by omega⟩) from rfl,
      h1, middleStep_three_vec]
    simp [add_right_comm (r 0) (r 1) (r 0), CharTwo.add_self_eq_zero]
  have h3 : middleTrajectory (m := 3) 0 (fun i : Fin 3 ↦ r ⟨i.val, by omega⟩) =
      ![r 1, r 2, 0, r 0, r 1, r 2] := by
    rw [middleTrajectory_succ, show Fin.init _ = (fun i : Fin 2 ↦ r ⟨i.val, by omega⟩) from rfl,
      h2, middleStep_three_vec]
    have hsum : r 0 + r 1 + (0 + r 2) + 0 + r 0 + r 1 = r 2 := by
      calc r 0 + r 1 + (0 + r 2) + 0 + r 0 + r 1
          = (r 0 + r 0) + (r 1 + r 1) + r 2 := by ring
        _ = r 2 := by simp [CharTwo.add_self_eq_zero]
    simpa [show r ⟨(Fin.last 2).val, _⟩ = r 2 from rfl] using hsum
  have h4 : middleTrajectory (m := 3) 0 (fun i : Fin 4 ↦ r ⟨i.val, by omega⟩) =
      ![r 2, r 3, r 0, r 1, r 2, r 0 + r 3] := by
    rw [middleTrajectory_succ, show Fin.init _ = (fun i : Fin 3 ↦ r ⟨i.val, by omega⟩) from rfl,
      h3, middleStep_three_vec]
    have hsum : r 1 + r 2 + (0 + r 3) + r 0 + r 1 + r 2 = r 0 + r 3 := by
      calc r 1 + r 2 + (0 + r 3) + r 0 + r 1 + r 2
          = (r 1 + r 1) + (r 2 + r 2) + (r 0 + r 3) := by ring
        _ = r 0 + r 3 := by simp [CharTwo.add_self_eq_zero]
    simpa [show r ⟨(Fin.last 3).val, _⟩ = r 3 from rfl] using hsum
  have h5 : middleTrajectory (m := 3) 0 (fun i : Fin 5 ↦ r ⟨i.val, by omega⟩) =
      ![r 3, r 0 + r 4, r 1, r 2, r 0 + r 3, r 1 + r 4] := by
    rw [middleTrajectory_succ, show Fin.init _ = (fun i : Fin 4 ↦ r ⟨i.val, by omega⟩) from rfl,
      h4, middleStep_three_vec]
    have hsum : r 2 + r 3 + (r 0 + r 4) + r 1 + r 2 + (r 0 + r 3) = r 1 + r 4 := by
      calc r 2 + r 3 + (r 0 + r 4) + r 1 + r 2 + (r 0 + r 3)
          = (r 0 + r 0) + (r 2 + r 2) + (r 3 + r 3) + (r 1 + r 4) := by ring
        _ = r 1 + r 4 := by simp [CharTwo.add_self_eq_zero]
    simpa [show r ⟨(Fin.last 4).val, _⟩ = r 4 from rfl] using hsum
  have h6 : middleTrajectory (m := 3) 0 r =
      ![r 0 + r 4, r 1 + r 5, r 2, r 0 + r 3, r 1 + r 4, r 2 + r 5] := by
    rw [middleTrajectory_succ, show Fin.init r = (fun i : Fin 5 ↦ r ⟨i.val, by omega⟩) from rfl,
      h5, middleStep_three_vec]
    have hsum :
        r 3 + (r 0 + r 4) + (r 1 + r 5) + r 2 + (r 0 + r 3) + (r 1 + r 4) = r 2 + r 5 := by
      calc r 3 + (r 0 + r 4) + (r 1 + r 5) + r 2 + (r 0 + r 3) + (r 1 + r 4)
          = (r 0 + r 0) + (r 1 + r 1) + (r 3 + r 3) + (r 4 + r 4) + (r 2 + r 5) := by ring
        _ = r 2 + r 5 := by simp [CharTwo.add_self_eq_zero]
    simpa [show r (Fin.last 5) = r 5 from rfl] using hsum
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

end MiddleChain

/-! ### 2. Explicit `2 * m`-step affine formula `Z = B R + x⃗` and invertibility of `B` -/

section AffineRepresentation

/-- Shifted initial-state contribution `x⃗` after `n` iterations of the shift-register operator on
`Fin n → ZMod 2`: coordinate `0` holds `∑ j, x j`, and coordinate `i > 0` holds `x (i - 1)`. -/
def middleShiftInit {n : ℕ} (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if i.val = 0 then ∑ j : Fin n, x j else x ⟨i.val - 1, by have := i.isLt; omega⟩

lemma middleShiftInit_def {n : ℕ} (x : Fin n → ZMod 2) :
    middleShiftInit x = fun i ↦
      if i.val = 0 then ∑ j : Fin n, x j else x ⟨i.val - 1, by have := i.isLt; omega⟩ := rfl

@[simp, grind =] lemma middleShiftInit_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    middleShiftInit x i =
      if i.val = 0 then ∑ j : Fin n, x j else x ⟨i.val - 1, by have := i.isLt; omega⟩ := rfl

/-- Applying `shiftRegisterMatrix n ^ n` to `x : Fin n → ZMod 2` yields `middleShiftInit x`. -/
theorem shiftRegisterMatrix_pow_self_mulVec {n : ℕ} (x : Fin n → ZMod 2) :
    (shiftRegisterMatrix n ^ n) *ᵥ x = middleShiftInit x := by
  ext i
  rw [← zeroSumEmbed_castSucc ((shiftRegisterMatrix n ^ n) *ᵥ x) i, zeroSumEmbed_pow_mulVec,
    cyclicShiftSucc_iterate_apply, middleShiftInit_apply]
  split_ifs with hi
  · have hidx : (⟨(i.castSucc.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        Fin.last n := by
      ext
      simp [Fin.val_castSucc, hi, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
    rw [hidx, zeroSumEmbed_last]
  · have hidx : (⟨(i.castSucc.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        (⟨i.val - 1, by omega⟩ : Fin n).castSucc := by
      ext
      simp only [Fin.val_castSucc]
      rw [show i.val + n = i.val - 1 + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < n + 1)]
    rw [hidx, zeroSumEmbed_castSucc]

/-- The `(2 * m) × (2 * m)` block matrix `B = [[I_m, C_m], [I_m, I_m]]` over `ZMod 2` governing the
driving-bit contribution after `2 * m` steps of `middleShiftRegisterChain m`. -/
def middleTransformMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) :=
  fun i j ↦
    if i.val < m then
      if j.val = i.val ∨ j.val = m + i.val + 1 then 1 else 0
    else
      if j.val = i.val - m ∨ j.val = i.val then 1 else 0

lemma middleTransformMatrix_def (m : ℕ) : middleTransformMatrix m = fun i j ↦
    if i.val < m then
      if j.val = i.val ∨ j.val = m + i.val + 1 then 1 else 0
    else
      if j.val = i.val - m ∨ j.val = i.val then 1 else 0 := rfl

@[simp, grind =] lemma middleTransformMatrix_apply (m : ℕ) (i j : Fin (2 * m)) :
    middleTransformMatrix m i j =
      if i.val < m then
        if j.val = i.val ∨ j.val = m + i.val + 1 then 1 else 0
      else
        if j.val = i.val - m ∨ j.val = i.val then 1 else 0 := rfl

private lemma shiftRegisterMatrix_pow_sub_mulVec_middle_single {m : ℕ} (hm : 0 < m)
    (i j : Fin (2 * m)) :
    ((shiftRegisterMatrix (2 * m) ^ (2 * m - j.val)) *ᵥ
      Pi.single ⟨m - 1, by omega⟩ (1 : ZMod 2)) i =
      middleTransformMatrix m i j := by
  let v : Fin (2 * m) → ZMod 2 :=
    (shiftRegisterMatrix (2 * m) ^ (2 * m - j.val)) *ᵥ Pi.single ⟨m - 1, by omega⟩ (1 : ZMod 2)
  change v i = middleTransformMatrix m i j
  rw [← zeroSumEmbed_castSucc v i]
  dsimp only [v]
  rw [zeroSumEmbed_pow_mulVec, cyclicShiftSucc_iterate_apply, zeroSumEmbed_single_one_apply]
  have hi := i.isLt
  have hj := j.isLt
  have hmod : (i.castSucc.val + (2 * m - j.val)) % (2 * m + 1) =
      if i.val + (2 * m - j.val) < 2 * m + 1 then i.val + (2 * m - j.val)
      else i.val + (2 * m - j.val) - (2 * m + 1) := by
    rw [Fin.val_castSucc]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  change (if (i.castSucc.val + (2 * m - j.val)) % (2 * m + 1) = m - 1 ∨
      (i.castSucc.val + (2 * m - j.val)) % (2 * m + 1) = 2 * m then (1 : ZMod 2) else 0) =
    middleTransformMatrix m i j
  rw [hmod, middleTransformMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Explicit `2 * m`-step affine formula `Z = B *ᵥ R + x⃗` (`0 < m`) for `middleTrajectory`. -/
theorem middleTrajectory_two_mul_eq {m : ℕ} (hm : 0 < m)
    (x₀ : Fin (2 * m) → ZMod 2) (r : Fin (2 * m) → ZMod 2) :
    middleTrajectory x₀ r = middleTransformMatrix m *ᵥ r + middleShiftInit x₀ := by
  rw [middleTrajectory_eq_add_sum hm, shiftRegisterMatrix_pow_self_mulVec, add_comm]
  congr 1
  ext i
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsmul : (Pi.single ⟨m - 1, by omega⟩ (r j) : Fin (2 * m) → ZMod 2) =
      r j • Pi.single ⟨m - 1, by omega⟩ (1 : ZMod 2) := by
    generalize r j = a
    rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;> ext k <;> simp
  rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    shiftRegisterMatrix_pow_sub_mulVec_middle_single hm i j, mul_comm]

/-- Explicit block inverse `[[U_m, I_m + U_m], [U_m, U_m]]` of `middleTransformMatrix m` over
`ZMod 2`, where `U_m` is the `m × m` upper-triangular all-ones matrix. -/
def middleTransformInv (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) (ZMod 2) :=
  fun i j ↦
    if i.val < m then
      if j.val < m then (if i.val ≤ j.val then 1 else 0)
      else (if m + i.val < j.val then 1 else 0)
    else
      if j.val < m then (if i.val - m ≤ j.val then 1 else 0)
      else (if i.val ≤ j.val then 1 else 0)

lemma middleTransformInv_def (m : ℕ) : middleTransformInv m = fun i j ↦
    if i.val < m then
      if j.val < m then (if i.val ≤ j.val then 1 else 0)
      else (if m + i.val < j.val then 1 else 0)
    else
      if j.val < m then (if i.val - m ≤ j.val then 1 else 0)
      else (if i.val ≤ j.val then 1 else 0) := rfl

@[simp, grind =] lemma middleTransformInv_apply (m : ℕ) (i j : Fin (2 * m)) :
    middleTransformInv m i j =
      if i.val < m then
        if j.val < m then (if i.val ≤ j.val then 1 else 0)
        else (if m + i.val < j.val then 1 else 0)
      else
        if j.val < m then (if i.val - m ≤ j.val then 1 else 0)
        else (if i.val ≤ j.val then 1 else 0) := rfl

private lemma sum_pair_indicator {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [AddCommMonoid R] (a b : α) (hab : a ≠ b) (f : α → R) :
    (∑ k : α, if k = a ∨ k = b then f k else 0) = f a + f b := by
  rw [← Finset.sum_filter, show (univ.filter fun k : α ↦ k = a ∨ k = b) = {a, b} by ext; simp,
    Finset.sum_pair hab]

private lemma zmod2_ite_add_ite (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (h : (P ↔ ¬ Q) ↔ R) :
    (if P then (1 : ZMod 2) else 0) + (if Q then 1 else 0) = if R then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp only [hP, hQ, hR, ↓reduceIte] at h ⊢ <;>
    first | decide | tauto

/-- Right-inverse identity `middleTransformMatrix m * middleTransformInv m = 1` over `ZMod 2`. -/
theorem middleTransformMatrix_mul_middleTransformInv (m : ℕ) :
    middleTransformMatrix m * middleTransformInv m = 1 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Fin.ext_iff]
  by_cases him : i.val < m
  · by_cases hi1 : i.val + 1 < m
    · let k₂ : Fin (2 * m) := ⟨m + i.val + 1, by omega⟩
      have hne : i ≠ k₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₂] at hv; omega
      have hrow (k : Fin (2 * m)) :
          middleTransformMatrix m i k * middleTransformInv m k j =
            if k = i ∨ k = k₂ then middleTransformInv m k j else 0 := by
        rw [middleTransformMatrix_apply]
        simp only [him, ↓reduceIte]
        have hk : (k.val = i.val ∨ k.val = m + i.val + 1) ↔ (k = i ∨ k = k₂) := by
          simp only [Fin.ext_iff, k₂]
        simp only [hk]
        split_ifs <;> simp
      simp_rw [hrow]
      rw [sum_pair_indicator i k₂ hne, middleTransformInv_apply, middleTransformInv_apply]
      have hk₂m : ¬ k₂.val < m := by dsimp [k₂]; omega
      simp only [him, hk₂m, ↓reduceIte]
      dsimp only [k₂]
      by_cases hjm : j.val < m <;> simp only [hjm, ↓reduceIte] <;>
        exact zmod2_ite_add_ite _ _ _ (by omega)
    · rw [Fintype.sum_eq_single i]
      · rw [middleTransformMatrix_apply, middleTransformInv_apply]
        by_cases hjm : j.val < m
        · have hiff : (i.val ≤ j.val) ↔ (i.val = j.val) := by omega
          simp [him, hjm, hiff]
        · have hf1 : ¬ (m + i.val < j.val) := by omega
          have hf2 : ¬ (i.val = j.val) := by omega
          simp [him, hjm, hf1, hf2]
      · intro k hk
        rw [middleTransformMatrix_apply]
        have hkv : k.val ≠ i.val := mt Fin.ext hk
        have hklt := k.isLt
        have hfalse : ¬ (k.val = i.val ∨ k.val = m + i.val + 1) := by omega
        simp [him, hfalse]
  · let k₁ : Fin (2 * m) := ⟨i.val - m, by omega⟩
    have hne : k₁ ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₁] at hv; omega
    have hrow (k : Fin (2 * m)) :
        middleTransformMatrix m i k * middleTransformInv m k j =
          if k = k₁ ∨ k = i then middleTransformInv m k j else 0 := by
      rw [middleTransformMatrix_apply]
      simp only [him, ↓reduceIte]
      have hk : (k.val = i.val - m ∨ k.val = i.val) ↔ (k = k₁ ∨ k = i) := by
        simp only [Fin.ext_iff, k₁]
      simp only [hk]
      split_ifs <;> simp
    simp_rw [hrow]
    rw [sum_pair_indicator k₁ i hne, middleTransformInv_apply, middleTransformInv_apply]
    have hk₁m : k₁.val < m := by dsimp [k₁]; omega
    simp only [hk₁m, him, ↓reduceIte]
    dsimp only [k₁]
    by_cases hjm : j.val < m <;> simp only [hjm, ↓reduceIte] <;>
      exact zmod2_ite_add_ite _ _ _ (by omega)

/-- Left-inverse identity `middleTransformInv m * middleTransformMatrix m = 1` over `ZMod 2`. -/
theorem middleTransformInv_mul_middleTransformMatrix (m : ℕ) :
    middleTransformInv m * middleTransformMatrix m = 1 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Fin.ext_iff]
  by_cases hjm : j.val < m
  · let k₂ : Fin (2 * m) := ⟨j.val + m, by omega⟩
    have hne : j ≠ k₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₂] at hv; omega
    have hcol (k : Fin (2 * m)) :
        middleTransformInv m i k * middleTransformMatrix m k j =
          if k = j ∨ k = k₂ then middleTransformInv m i k else 0 := by
      rw [middleTransformMatrix_apply]
      by_cases hkm : k.val < m
      · have hk : (j.val = k.val ∨ j.val = m + k.val + 1) ↔ (k = j ∨ k = k₂) := by
          simp only [Fin.ext_iff, k₂]; omega
        simp only [hkm, ↓reduceIte, hk]
        split_ifs <;> simp
      · have hk : (j.val = k.val - m ∨ j.val = k.val) ↔ (k = j ∨ k = k₂) := by
          simp only [Fin.ext_iff, k₂]; omega
        simp only [hkm, ↓reduceIte, hk]
        split_ifs <;> simp
    simp_rw [hcol]
    rw [sum_pair_indicator j k₂ hne, middleTransformInv_apply, middleTransformInv_apply]
    have hk₂m : ¬ k₂.val < m := by dsimp [k₂]; omega
    simp only [hjm, hk₂m, ↓reduceIte]
    dsimp only [k₂]
    by_cases him : i.val < m <;> simp only [him, ↓reduceIte] <;>
      exact zmod2_ite_add_ite _ _ _ (by omega)
  · by_cases hj0 : j.val = m
    · rw [Fintype.sum_eq_single j]
      · rw [middleTransformMatrix_apply, middleTransformInv_apply]
        by_cases him : i.val < m
        · have hf1 : ¬ (m + i.val < j.val) := by omega
          have hf2 : ¬ (i.val = j.val) := by omega
          simp [hjm, him, hf1, hf2]
        · have hiff : (i.val ≤ j.val) ↔ (i.val = j.val) := by omega
          simp [hjm, him, hiff]
      · intro k hk
        rw [middleTransformMatrix_apply]
        have hkv : k.val ≠ j.val := mt Fin.ext hk
        by_cases hkm : k.val < m
        · have hf : ¬ (j.val = k.val ∨ j.val = m + k.val + 1) := by omega
          simp [hkm, hf]
        · have hf : ¬ (j.val = k.val - m ∨ j.val = k.val) := by omega
          simp [hkm, hf]
    · let k₁ : Fin (2 * m) := ⟨j.val - m - 1, by omega⟩
      have hne : k₁ ≠ j := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₁] at hv; omega
      have hcol (k : Fin (2 * m)) :
          middleTransformInv m i k * middleTransformMatrix m k j =
            if k = k₁ ∨ k = j then middleTransformInv m i k else 0 := by
        rw [middleTransformMatrix_apply]
        by_cases hkm : k.val < m
        · have hk : (j.val = k.val ∨ j.val = m + k.val + 1) ↔ (k = k₁ ∨ k = j) := by
            simp only [Fin.ext_iff, k₁]; omega
          simp only [hkm, ↓reduceIte, hk]
          split_ifs <;> simp
        · have hk : (j.val = k.val - m ∨ j.val = k.val) ↔ (k = k₁ ∨ k = j) := by
            simp only [Fin.ext_iff, k₁]; omega
          simp only [hkm, ↓reduceIte, hk]
          split_ifs <;> simp
      simp_rw [hcol]
      rw [sum_pair_indicator k₁ j hne, middleTransformInv_apply, middleTransformInv_apply]
      have hk₁m : k₁.val < m := by dsimp [k₁]; omega
      simp only [hk₁m, hjm, ↓reduceIte]
      dsimp only [k₁]
      by_cases him : i.val < m <;> simp only [him, ↓reduceIte] <;>
        exact zmod2_ite_add_ite _ _ _ (by omega)

/-- The determinant of `middleTransformMatrix m` over `ZMod 2` equals `1`. -/
@[simp] theorem det_middleTransformMatrix (m : ℕ) : (middleTransformMatrix m).det = 1 := by
  have hdet := congrArg Matrix.det (middleTransformMatrix_mul_middleTransformInv m)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have ha : (middleTransformMatrix m).det = 0 ∨ (middleTransformMatrix m).det = 1 := by
    generalize (middleTransformMatrix m).det = a
    revert a
    decide
  rcases ha with h0 | h1
  · rw [h0, zero_mul] at hdet
    exact absurd hdet zero_ne_one
  · exact h1

/-- For `0 < m` and any initial state `x₀`, the `2 * m`-step trajectory map
`middleTrajectory x₀ : (Fin (2 * m) → ZMod 2) → (Fin (2 * m) → ZMod 2)` is bijective. -/
theorem bijective_middleTrajectory_two_mul {m : ℕ} (hm : 0 < m)
    (x₀ : Fin (2 * m) → ZMod 2) :
    Function.Bijective
      (middleTrajectory x₀ : (Fin (2 * m) → ZMod 2) → (Fin (2 * m) → ZMod 2)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ middleTransformInv m *ᵥ (y + middleShiftInit x₀), fun r ↦ ?_, fun y ↦ ?_⟩
  · dsimp only
    have hcancel : middleTransformMatrix m *ᵥ r + middleShiftInit x₀ + middleShiftInit x₀ =
        middleTransformMatrix m *ᵥ r := by
      ext i
      simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]
    rw [middleTrajectory_two_mul_eq hm, hcancel, Matrix.mulVec_mulVec,
      middleTransformInv_mul_middleTransformMatrix, Matrix.one_mulVec]
  · dsimp only
    rw [middleTrajectory_two_mul_eq hm, Matrix.mulVec_mulVec,
      middleTransformMatrix_mul_middleTransformInv, Matrix.one_mulVec]
    ext i
    simp [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero]

end AffineRepresentation

/-! ### 3. Exact uniform mixing at step `2 * m` and sharp `(2 * m - 1)`-step lower bound -/

section ExactMixing

/-- For `0 < m`, every `2 * m`-step transition probability of `middleShiftRegisterChain m` equals
`(2 ^ (2 * m))⁻¹`. -/
theorem middleShiftRegisterChain_pow_two_mul_apply {m : ℕ} (hm : 0 < m)
    (x y : Fin (2 * m) → ZMod 2) :
    (middleShiftRegisterChain m ^ (2 * m)) x y = ((2 : ℝ) ^ (2 * m))⁻¹ := by
  let e := Equiv.ofBijective _ (bijective_middleTrajectory_two_mul hm x)
  have hexp := sum_middleShiftRegisterChain_pow_mul_of_pos hm (2 * m) x
    (fun z ↦ if z = y then (1 : ℝ) else 0)
  have hlhs : (∑ z, (middleShiftRegisterChain m ^ (2 * m)) x z *
      (if z = y then (1 : ℝ) else 0)) = (middleShiftRegisterChain m ^ (2 * m)) x y := by
    rw [Fintype.sum_eq_single y (fun z hz ↦ by simp [hz])]
    simp
  have hrhs : (∑ r : Fin (2 * m) → ZMod 2,
      (if middleTrajectory x r = y then (1 : ℝ) else 0)) = 1 := by
    rw [Fintype.sum_eq_single (e.symm y)]
    · have hy : middleTrajectory x (e.symm y) = y := e.apply_symm_apply y
      simp [hy]
    · intro r hr
      have hne : middleTrajectory x r ≠ y := fun h ↦ hr <| by
        exact (e.symm_apply_eq.mpr h.symm).symm
      simp [hne]
  rw [hlhs, hrhs, mul_one] at hexp
  exact hexp

/-- For `0 < m` and every starting state `x`, the `2 * m`-step row distribution of
`middleShiftRegisterChain m` has zero total-variation distance to the uniform distribution. -/
theorem tvDistVec_middleShiftRegisterChain_pow_two_mul {m : ℕ} (hm : 0 < m)
    (x : Fin (2 * m) → ZMod 2) :
    tvDistVec ((middleShiftRegisterChain m ^ (2 * m)) x)
      (uniformDist (Fin (2 * m) → ZMod 2)) = 0 := by
  rw [tvDistVec_eq_zero_iff]
  ext y
  rw [middleShiftRegisterChain_pow_two_mul_apply hm, uniformDist_hypercube_apply]

/-- For `0 < m`, the worst-case total-variation distance of `middleShiftRegisterChain m` to the
uniform distribution at step `2 * m` is zero. -/
theorem maxTvDist_middleShiftRegisterChain_two_mul {m : ℕ} (hm : 0 < m) :
    (middleShiftRegisterChain m).maxTvDist (uniformDist (Fin (2 * m) → ZMod 2)) (2 * m) = 0 := by
  rw [Matrix.maxTvDist_eq_sup']
  simp_rw [tvDistVec_middleShiftRegisterChain_pow_two_mul hm]
  exact sup'_const univ_nonempty 0

/-- For `0 < m` and every `t ≥ 2 * m`, the worst-case total-variation distance of
`middleShiftRegisterChain m` to the uniform distribution at step `t` is zero. -/
theorem maxTvDist_middleShiftRegisterChain_of_two_mul_le {m t : ℕ} (hm : 0 < m)
    (ht : 2 * m ≤ t) :
    (middleShiftRegisterChain m).maxTvDist (uniformDist (Fin (2 * m) → ZMod 2)) t = 0 :=
  le_antisymm
    ((Matrix.maxTvDist_antitone (isStochasticMatrix_middleShiftRegisterChain m)
      (isStationaryMeasure_middleShiftRegisterChain m) ht).trans_eq
      (maxTvDist_middleShiftRegisterChain_two_mul hm))
    (Matrix.maxTvDist_nonneg _ _ _)

private lemma middleShiftRegisterChain_pow_eq_zero_of_not_mem_image {m t : ℕ} (hm : 0 < m)
    (x y : Fin (2 * m) → ZMod 2)
    (hy : y ∉ univ.image (middleTrajectory (t := t) x)) :
    (middleShiftRegisterChain m ^ t) x y = 0 := by
  have hexp := sum_middleShiftRegisterChain_pow_mul_of_pos hm t x
    (fun z ↦ if z = y then (1 : ℝ) else 0)
  rw [Fintype.sum_eq_single y (fun z hz ↦ by simp [hz])] at hexp
  simp only [↓reduceIte, mul_one] at hexp
  rw [hexp, sum_eq_zero fun r _ ↦ by
    simp [show middleTrajectory x r ≠ y from fun h ↦ hy (mem_image.mpr ⟨r, mem_univ r, h⟩)],
    mul_zero]

/-- Sharpness before step `2 * m`: for `0 < m`, `t < 2 * m`, and every starting state `x`, the
total-variation distance from `(middleShiftRegisterChain m ^ t) x` to the uniform distribution is at
least `1 / 2`. -/
theorem half_le_tvDistVec_middleShiftRegisterChain_pow_of_lt {m t : ℕ} (hm : 0 < m)
    (ht : t < 2 * m) (x : Fin (2 * m) → ZMod 2) :
    (1 / 2 : ℝ) ≤ tvDistVec ((middleShiftRegisterChain m ^ t) x)
      (uniformDist (Fin (2 * m) → ZMod 2)) := by
  set S : Finset (Fin (2 * m) → ZMod 2) := univ.image (middleTrajectory (t := t) x)
  have hpow := (isStochasticMatrix_middleShiftRegisterChain m).pow t
  have heq : ∑ y, (middleShiftRegisterChain m ^ t) x y =
      ∑ y, uniformDist (Fin (2 * m) → ZMod 2) y := by
    rw [hpow.row_sum x, (isProbDist_uniformDist (Fin (2 * m) → ZMod 2)).sum_eq_one]
  have hsumP : ∑ y ∈ S, (middleShiftRegisterChain m ^ t) x y = 1 := by
    rw [sum_subset (subset_univ S) fun y _ hy ↦
      middleShiftRegisterChain_pow_eq_zero_of_not_mem_image hm x y hy]
    exact hpow.row_sum x
  have hcard : S.card ≤ 2 ^ (2 * m - 1) := by
    calc S.card ≤ (univ : Finset (Fin t → ZMod 2)).card := card_image_le
      _ = 2 ^ t := by simp
      _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsumU : ∑ y ∈ S, uniformDist (Fin (2 * m) → ZMod 2) y ≤ 1 / 2 := by
    simp_rw [uniformDist_hypercube_apply]
    rw [sum_const, nsmul_eq_mul]
    have hpow2 : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * m - 1) := by exact_mod_cast hcard
    calc (S.card : ℝ) * ((2 : ℝ) ^ (2 * m))⁻¹
        ≤ (2 : ℝ) ^ (2 * m - 1) * ((2 : ℝ) ^ (2 * m))⁻¹ :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = 1 / 2 := by
          rw [hpow2, mul_inv]
          field_simp [pow_ne_zero (2 * m - 1) (by norm_num : (2 : ℝ) ≠ 0)]
  have htv := abs_sum_sub_le_tvDistVec heq S
  rw [sum_sub_distrib, hsumP] at htv
  linarith [le_abs_self (1 - ∑ y ∈ S, uniformDist (Fin (2 * m) → ZMod 2) y)]

/-- For `0 < m` and `t < 2 * m`, the worst-case total-variation distance of
`middleShiftRegisterChain m` to the uniform distribution is at least `1 / 2`. -/
theorem half_le_maxTvDist_middleShiftRegisterChain_of_lt {m t : ℕ} (hm : 0 < m)
    (ht : t < 2 * m) :
    (1 / 2 : ℝ) ≤
      (middleShiftRegisterChain m).maxTvDist (uniformDist (Fin (2 * m) → ZMod 2)) t := by
  rw [Matrix.maxTvDist_eq_sup']
  exact (half_le_tvDistVec_middleShiftRegisterChain_pow_of_lt hm ht 0).trans
    (le_sup' (f := fun x : Fin (2 * m) → ZMod 2 ↦
      tvDistVec ((middleShiftRegisterChain m ^ t) x) (uniformDist (Fin (2 * m) → ZMod 2)))
      (mem_univ 0))

/-- Exact strict total-variation mixing time: for `0 < m` and `0 < ε ≤ 1 / 2`,
`strictMixingTime (middleShiftRegisterChain m) (uniformDist (Fin (2 * m) → ZMod 2)) ε = 2 * m`. -/
theorem strictMixingTime_middleShiftRegisterChain {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    strictMixingTime (middleShiftRegisterChain m)
      (uniformDist (Fin (2 * m) → ZMod 2)) ε = 2 * m := by
  have hat : (middleShiftRegisterChain m).maxTvDist
      (uniformDist (Fin (2 * m) → ZMod 2)) (2 * m) < ε := by
    rw [maxTvDist_middleShiftRegisterChain_two_mul hm]
    exact hε₀
  refine le_antisymm (strictMixingTime_le_of_lt hat) ?_
  by_contra! hlt
  have hge := half_le_maxTvDist_middleShiftRegisterChain_of_lt hm hlt
  have hlt' := apply_strictMixingTime_lt ⟨2 * m, hat⟩
  linarith

/-- For `0 < m`, the standard `1 / 4`-threshold strict mixing time of `middleShiftRegisterChain m`
equals `2 * m`. -/
@[simp] theorem stdStrictMixingTime_middleShiftRegisterChain {m : ℕ} (hm : 0 < m) :
    stdStrictMixingTime (middleShiftRegisterChain m)
      (uniformDist (Fin (2 * m) → ZMod 2)) = 2 * m := by
  rw [stdStrictMixingTime_def]
  exact strictMixingTime_middleShiftRegisterChain hm (by norm_num) (by norm_num)

/-- Exact total-variation mixing time: for `0 < m` and `0 ≤ ε < 1 / 2`,
`(middleShiftRegisterChain m).mixingTime (uniformDist (Fin (2 * m) → ZMod 2)) ε = 2 * m`. -/
theorem mixingTime_middleShiftRegisterChain {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    (middleShiftRegisterChain m).mixingTime
      (uniformDist (Fin (2 * m) → ZMod 2)) ε = 2 * m := by
  have hat : (middleShiftRegisterChain m).maxTvDist
      (uniformDist (Fin (2 * m) → ZMod 2)) (2 * m) ≤ ε := by
    rw [maxTvDist_middleShiftRegisterChain_two_mul hm]
    exact hε₀
  refine le_antisymm (Matrix.mixingTime_le_of_le hat) ?_
  by_contra! hlt
  have hge := half_le_maxTvDist_middleShiftRegisterChain_of_lt hm hlt
  have hle := Matrix.maxTvDist_mixingTime_le ⟨2 * m, hat⟩
  linarith

end ExactMixing

end Papers.arxiv_2109_05387

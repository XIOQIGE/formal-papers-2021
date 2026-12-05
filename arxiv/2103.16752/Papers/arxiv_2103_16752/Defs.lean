module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Definitions for Partial LQP-Based ADMM (`arXiv:2103.16752`)

Core mathematical objects, operators, variational inequality formulations, and algorithm
specifications for the partial Logarithmic Quadratic Proximal (LQP) Alternating Direction Method
of Multipliers (`ADMM-LQP`) and its linearized proximal extension (`eADMM-LQP`).

## Main declarations

- `nonnegOrthant`, `posOrthant`: nonnegative and positive orthants in `EuclideanSpace ℝ (Fin d)`.
- `lqpGrad`, `lqpRegVal`, `lqpReg`: the LQP regularizer `d(v, z)` and its gradient
  `\phi'(\bar{z}, z)`.
- `PrimalX`, `VarW`, `innerW`, `normSqW`, `feasibleSet`, `blockMul`, `thetaObj`, `lagrangian`,
  `augLag`: multi-block separable convex optimization problem carriers and augmented Lagrangian.
- `viOp`, `IsSaddlePoint`, `IsVISol`, `stepsizeRegionK`: saddle-point and monotone variational
  inequality characterization `VI(\Theta, \mathcal{J}, \mathcal{W})` and stepsize region
  `\mathcal{K}`.
- `opN`, `opQ`, `opM`, `opH`, `opG`: block linear operators for prediction-correction analysis.
- `AdmmLqpIterates`, `wTilde`, `resE`, `resExSucc`, `resEySucc`: iterate sequences, predictor
  variables, and residual vectors of `ADMM-LQP`.

## Source correspondence

- `main.tex` Section 1 and Section 2.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

/-- The nonnegative orthant `\mathbb{R}_+^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def nonnegOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, 0 ≤ x j}

lemma mem_nonnegOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonnegOrthant d ↔ ∀ j, 0 ≤ x j :=
  Iff.rfl

/-- The strictly positive orthant `\mathbb{R}_{++}^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
def posOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j, 0 < x j}

lemma mem_posOrthant_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ posOrthant d ↔ ∀ j, 0 < x j :=
  Iff.rfl

lemma posOrthant_subset_nonnegOrthant (d : ℕ) :
    posOrthant d ⊆ nonnegOrthant d :=
  fun _ hx j ↦ le_of_lt (hx j)

lemma convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) := by
  intro x hx y hy a b ha hb _ j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

lemma isClosed_nonnegOrthant (d : ℕ) : IsClosed (nonnegOrthant d) := by
  have h : nonnegOrthant d = ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x j} := by
    ext x
    simp [mem_nonnegOrthant_iff]
  rw [h]
  exact isClosed_iInter fun j ↦
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

lemma nonempty_nonnegOrthant (d : ℕ) : (nonnegOrthant d).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

lemma convex_posOrthant (d : ℕ) : Convex ℝ (posOrthant d) := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab
    subst hab
    simpa using hy j
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx j)) (mul_nonneg hb (le_of_lt (hy j)))

lemma isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  have h : posOrthant d = ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 < x j} := by
    ext x
    simp [mem_posOrthant_iff]
  rw [h]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

lemma nonempty_posOrthant (d : ℕ) : (posOrthant d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one⟩

/-- The gradient term `\phi'(\bar{z}, z) = (z - \bar{z}) + \mu(\bar{z} - \bar{Z}^2 z^{-1})` of the
LQP regularizer at `z` centered at `\bar{z}`. -/
noncomputable def lqpGrad {d : ℕ} (μ : ℝ) (zBar z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (z j - zBar j) + μ * (zBar j - zBar j ^ 2 / z j))

lemma lqpGrad_def {d : ℕ} (μ : ℝ) (zBar z : EuclideanSpace ℝ (Fin d)) :
    lqpGrad μ zBar z = WithLp.toLp 2 (fun j ↦ (z j - zBar j) + μ * (zBar j - zBar j ^ 2 / z j)) :=
  by rfl

@[simp]
lemma lqpGrad_apply {d : ℕ} (μ : ℝ) (zBar z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    lqpGrad μ zBar z j = (z j - zBar j) + μ * (zBar j - zBar j ^ 2 / z j) :=
  by rfl

/-- Finite real value of the Logarithmic Quadratic Proximal (LQP) regularizer on the positive
orthant. -/
noncomputable def lqpRegVal {d : ℕ} (μ : ℝ) (z v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d,
    ((1 / 2 : ℝ) * (v j - z j) ^ 2 + μ * (z j ^ 2 * Real.log (z j / v j) + v j * z j - z j ^ 2))

lemma lqpRegVal_def {d : ℕ} (μ : ℝ) (z v : EuclideanSpace ℝ (Fin d)) :
    lqpRegVal μ z v = ∑ j : Fin d,
      ((1 / 2 : ℝ) * (v j - z j) ^ 2 +
        μ * (z j ^ 2 * Real.log (z j / v j) + v j * z j - z j ^ 2)) :=
  by rfl

/-- Extended-real Logarithmic Quadratic Proximal (LQP) regularizer `d(v, z)`,
taking finite values on `\mathbb{R}_{++}^d` and `+\infty` outside. -/
noncomputable def lqpReg {d : ℕ} (μ : ℝ) (z v : EuclideanSpace ℝ (Fin d)) : EReal := by
  classical
  exact if v ∈ posOrthant d then (lqpRegVal μ z v : EReal) else ⊤

lemma lqpReg_of_mem {d : ℕ} (μ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ posOrthant d) :
    lqpReg μ z v = (lqpRegVal μ z v : EReal) := by
  classical
  simp [lqpReg, hv]

lemma lqpReg_of_not_mem {d : ℕ} (μ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∉ posOrthant d) :
    lqpReg μ z v = ⊤ := by
  classical
  simp [lqpReg, hv]

/-- Multi-block primal variable space `\prod_{i=1}^p \mathbb{R}^{m_i}`. -/
abbrev PrimalX (p : ℕ) (m : Fin p → ℕ) : Type :=
  ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i))

/-- Joint primal-dual space
`\mathcal{W} = (\prod_{i=1}^p \mathbb{R}^{m_i}) \times \mathbb{R}^d \times \mathbb{R}^n`. -/
abbrev VarW (p n d : ℕ) (m : Fin p → ℕ) : Type :=
  PrimalX p m × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)

/-- Canonical Euclidean inner product on `\mathcal{W}`. -/
noncomputable def innerW {p n d : ℕ} {m : Fin p → ℕ} (u v : VarW p n d m) : ℝ :=
  (∑ i : Fin p, inner ℝ (u.1 i) (v.1 i)) + inner ℝ u.2.1 v.2.1 + inner ℝ u.2.2 v.2.2

lemma innerW_def {p n d : ℕ} {m : Fin p → ℕ} (u v : VarW p n d m) :
    innerW u v =
      (∑ i : Fin p, inner ℝ (u.1 i) (v.1 i)) + inner ℝ u.2.1 v.2.1 + inner ℝ u.2.2 v.2.2 :=
  by rfl

/-- Canonical Euclidean squared norm `\|\mathbf{w}\|^2` on `\mathcal{W}`. -/
noncomputable def normSqW {p n d : ℕ} {m : Fin p → ℕ} (w : VarW p n d m) : ℝ :=
  innerW w w

lemma normSqW_def {p n d : ℕ} {m : Fin p → ℕ} (w : VarW p n d m) :
    normSqW w = innerW w w :=
  by rfl

lemma innerW_comm {p n d : ℕ} {m : Fin p → ℕ} (u v : VarW p n d m) :
    innerW u v = innerW v u := by
  simp only [innerW, real_inner_comm]

@[simp]
lemma innerW_zero_left {p n d : ℕ} {m : Fin p → ℕ} (v : VarW p n d m) :
    innerW 0 v = 0 := by
  simp [innerW]

@[simp]
lemma innerW_zero_right {p n d : ℕ} {m : Fin p → ℕ} (u : VarW p n d m) :
    innerW u 0 = 0 := by
  simp [innerW]

lemma innerW_add_left {p n d : ℕ} {m : Fin p → ℕ} (u₁ u₂ v : VarW p n d m) :
    innerW (u₁ + u₂) v = innerW u₁ v + innerW u₂ v := by
  simp only [innerW, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left,
    Finset.sum_add_distrib]
  ring

lemma innerW_add_right {p n d : ℕ} {m : Fin p → ℕ} (u v₁ v₂ : VarW p n d m) :
    innerW u (v₁ + v₂) = innerW u v₁ + innerW u v₂ := by
  simp only [innerW, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right,
    Finset.sum_add_distrib]
  ring

lemma innerW_sub_left {p n d : ℕ} {m : Fin p → ℕ} (u₁ u₂ v : VarW p n d m) :
    innerW (u₁ - u₂) v = innerW u₁ v - innerW u₂ v := by
  simp only [innerW, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, inner_sub_left,
    Finset.sum_sub_distrib]
  ring

lemma innerW_sub_right {p n d : ℕ} {m : Fin p → ℕ} (u v₁ v₂ : VarW p n d m) :
    innerW u (v₁ - v₂) = innerW u v₁ - innerW u v₂ := by
  simp only [innerW, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]
  ring

lemma innerW_neg_left {p n d : ℕ} {m : Fin p → ℕ} (u v : VarW p n d m) :
    innerW (-u) v = -innerW u v := by
  simp [innerW]
  ring

lemma innerW_neg_right {p n d : ℕ} {m : Fin p → ℕ} (u v : VarW p n d m) :
    innerW u (-v) = -innerW u v := by
  simp [innerW]
  ring

lemma innerW_smul_left {p n d : ℕ} {m : Fin p → ℕ} (c : ℝ) (u v : VarW p n d m) :
    innerW (c • u) v = c * innerW u v := by
  simp only [innerW, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inner_smul_left, conj_trivial,
    ← Finset.mul_sum]
  ring

lemma innerW_smul_right {p n d : ℕ} {m : Fin p → ℕ} (c : ℝ) (u v : VarW p n d m) :
    innerW u (c • v) = c * innerW u v := by
  simp only [innerW, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inner_smul_right,
    ← Finset.mul_sum]
  ring

lemma normSqW_eq_sum {p n d : ℕ} {m : Fin p → ℕ} (w : VarW p n d m) :
    normSqW w = (∑ i : Fin p, ‖w.1 i‖ ^ 2) + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2 := by
  simp only [normSqW, innerW, real_inner_self_eq_norm_sq]

lemma normSqW_nonneg {p n d : ℕ} {m : Fin p → ℕ} (w : VarW p n d m) :
    0 ≤ normSqW w := by
  rw [normSqW_eq_sum]
  have h1 : 0 ≤ ∑ i : Fin p, ‖w.1 i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  positivity

lemma normSqW_eq_zero_iff {p n d : ℕ} {m : Fin p → ℕ} (w : VarW p n d m) :
    normSqW w = 0 ↔ w = 0 := by
  rw [normSqW_eq_sum]
  constructor
  · intro h0
    have hsum_nn : 0 ≤ ∑ i : Fin p, ‖w.1 i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h1 : (∑ i : Fin p, ‖w.1 i‖ ^ 2) = 0 := by nlinarith [sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
    have h2 : ‖w.2.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
    have h3 : ‖w.2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
    have h1i := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖w.1 i‖).mp h1
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h1i i (Finset.mem_univ i)))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h3)
  · rintro rfl
    simp

/-- The feasible domain
`\mathcal{W} = (\prod_{i=1}^p \mathbb{R}_+^{m_i}) \times \mathcal{Y} \times \mathbb{R}^n`. -/
@[expose]
def feasibleSet {p n d : ℕ} (m : Fin p → ℕ) (Y : Set (EuclideanSpace ℝ (Fin d))) :
    Set (VarW p n d m) :=
  {w | (∀ i, w.1 i ∈ nonnegOrthant (m i)) ∧ w.2.1 ∈ Y}

lemma mem_feasibleSet_iff {p n d : ℕ} {m : Fin p → ℕ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    {w : VarW p n d m} :
    w ∈ feasibleSet m Y ↔ (∀ i, w.1 i ∈ nonnegOrthant (m i)) ∧ w.2.1 ∈ Y :=
  Iff.rfl

/-- Multi-block linear action `A \mathbf{x} = \sum_{i=1}^p A_i x_i`. -/
noncomputable def blockMul {p n : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ) (x : PrimalX p m) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin p, Matrix.toEuclideanLin (A i) (x i)

lemma blockMul_def {p n : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ) (x : PrimalX p m) :
    blockMul A x = ∑ i : Fin p, Matrix.toEuclideanLin (A i) (x i) :=
  by rfl

@[simp]
lemma blockMul_add {p n : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ) (x₁ x₂ : PrimalX p m) :
    blockMul A (x₁ + x₂) = blockMul A x₁ + blockMul A x₂ := by
  simp [blockMul, map_add, Finset.sum_add_distrib]

@[simp]
lemma blockMul_sub {p n : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ) (x₁ x₂ : PrimalX p m) :
    blockMul A (x₁ - x₂) = blockMul A x₁ - blockMul A x₂ := by
  simp [blockMul, map_sub, Finset.sum_sub_distrib]

/-- Separable primal objective `\sum_{i=1}^p f_i(x_i) + g(y)`. -/
def primalObj {p d : ℕ} {m : Fin p → ℕ}
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : PrimalX p m) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin p, f i (x i)) + g y

lemma primalObj_def {p d : ℕ} {m : Fin p → ℕ}
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : PrimalX p m) (y : EuclideanSpace ℝ (Fin d)) :
    primalObj f g x y = (∑ i : Fin p, f i (x i)) + g y :=
  by rfl

/-- Objective function `\Theta(\mathbf{w}) = \sum_{i=1}^p f_i(x_i) + g(y)`. -/
def thetaObj {p n d : ℕ} {m : Fin p → ℕ}
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : VarW p n d m) : ℝ :=
  primalObj f g w.1 w.2.1

lemma thetaObj_apply {p n d : ℕ} {m : Fin p → ℕ}
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : VarW p n d m) :
    thetaObj f g w = (∑ i : Fin p, f i (w.1 i)) + g w.2.1 :=
  by rfl

/-- Classical Lagrangian `\mathcal{L}(\mathbf{x}, y, \lambda)`. -/
noncomputable def lagrangian {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : PrimalX p m) (y : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin n)) : ℝ :=
  primalObj f g x y - inner ℝ lam (blockMul A x + Matrix.toEuclideanLin B y - b)

lemma lagrangian_def {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : PrimalX p m) (y : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin n)) :
    lagrangian A B b f g x y lam =
      primalObj f g x y - inner ℝ lam (blockMul A x + Matrix.toEuclideanLin B y - b) :=
  by rfl

/-- Augmented Lagrangian `\mathcal{L}_\beta(\mathbf{x}, y, \lambda)`. -/
noncomputable def augLag {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ)
    (x : PrimalX p m) (y : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lagrangian A B b f g x y lam +
    (β / 2) * ‖blockMul A x + Matrix.toEuclideanLin B y - b‖ ^ 2

lemma augLag_def {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ)
    (x : PrimalX p m) (y : EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin n)) :
    augLag A B b f g β x y lam =
      lagrangian A B b f g x y lam +
        (β / 2) * ‖blockMul A x + Matrix.toEuclideanLin B y - b‖ ^ 2 :=
  by rfl

/-- Skew-symmetric affine variational inequality mapping `\mathcal{J}(\mathbf{w})`. -/
noncomputable def viOp {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w : VarW p n d m) : VarW p n d m :=
  (fun i ↦ -(Matrix.toEuclideanLin (A i)ᵀ w.2.2),
   -(Matrix.toEuclideanLin Bᵀ w.2.2),
   blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b)

@[simp]
lemma viOp_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w : VarW p n d m) (i : Fin p) :
    (viOp A B b w).1 i = -(Matrix.toEuclideanLin (A i)ᵀ w.2.2) :=
  by rfl

@[simp]
lemma viOp_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w : VarW p n d m) :
    (viOp A B b w).2.1 = -(Matrix.toEuclideanLin Bᵀ w.2.2) :=
  by rfl

@[simp]
lemma viOp_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w : VarW p n d m) :
    (viOp A B b w).2.2 = blockMul A w.1 + Matrix.toEuclideanLin B w.2.1 - b :=
  by rfl

/-- Saddle-point predicate for `\mathcal{L}` on `\mathcal{W}` (Section 2, lines 285–292). -/
@[expose]
def IsSaddlePoint {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : VarW p n d m) : Prop :=
  wStar ∈ feasibleSet m Y ∧
    (∀ lam : EuclideanSpace ℝ (Fin n),
      lagrangian A B b f g wStar.1 wStar.2.1 lam ≤
        lagrangian A B b f g wStar.1 wStar.2.1 wStar.2.2) ∧
    (∀ x : PrimalX p m, ∀ y : EuclideanSpace ℝ (Fin d),
      (∀ i, x i ∈ nonnegOrthant (m i)) → y ∈ Y →
      lagrangian A B b f g wStar.1 wStar.2.1 wStar.2.2 ≤
        lagrangian A B b f g x y wStar.2.2)

lemma isSaddlePoint_iff {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : VarW p n d m} :
    IsSaddlePoint A B b f g Y wStar ↔
      wStar ∈ feasibleSet m Y ∧
      (∀ lam : EuclideanSpace ℝ (Fin n),
        lagrangian A B b f g wStar.1 wStar.2.1 lam ≤
          lagrangian A B b f g wStar.1 wStar.2.1 wStar.2.2) ∧
      (∀ x : PrimalX p m, ∀ y : EuclideanSpace ℝ (Fin d),
        (∀ i, x i ∈ nonnegOrthant (m i)) → y ∈ Y →
        lagrangian A B b f g wStar.1 wStar.2.1 wStar.2.2 ≤
          lagrangian A B b f g x y wStar.2.2) :=
  Iff.rfl

/-- Variational inequality solution predicate `\mathbf{w}^* \in \mathcal{W}^*` for
`\mathrm{VI}(\Theta, \mathcal{J}, \mathcal{W})`. -/
@[expose]
def IsVISol {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : VarW p n d m) : Prop :=
  wStar ∈ feasibleSet m Y ∧
    ∀ w ∈ feasibleSet m Y,
      0 ≤ thetaObj f g w - thetaObj f g wStar + innerW (w - wStar) (viOp A B b wStar)

lemma isVISol_iff {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : VarW p n d m} :
    IsVISol A B b f g Y wStar ↔
      wStar ∈ feasibleSet m Y ∧
      ∀ w ∈ feasibleSet m Y,
        0 ≤ thetaObj f g w - thetaObj f g wStar + innerW (w - wStar) (viOp A B b wStar) :=
  Iff.rfl

/-- Dual stepsize region `\mathcal{K}` defined in. -/
def stepsizeRegionK : Set (ℝ × ℝ) :=
  {p | -1 < p.1 ∧ p.1 < 1 ∧ 0 < p.1 + p.2 ∧
    0 < 1 + p.1 + p.2 - p.1 * p.2 - p.1 ^ 2 - p.2 ^ 2}

lemma mem_stepsizeRegionK_iff {α τ : ℝ} :
    (α, τ) ∈ stepsizeRegionK ↔
      -1 < α ∧ α < 1 ∧ 0 < α + τ ∧ 0 < 1 + α + τ - α * τ - α ^ 2 - τ ^ 2 :=
  Iff.rfl

/-- Block diagonal operator `N = \mathrm{diag}(N_1, 0)` with
`N_1 = \mu\,\mathrm{diag}(r_1 I, \dots, r_p I)`. -/
noncomputable def opN {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w := (fun i ↦ (μ * r i) • w.1 i, 0, 0)
  map_add' u v := by ext i <;> simp [smul_add]
  map_smul' c w := by ext i <;> simp [smul_smul, mul_left_comm, mul_comm]

@[simp]
lemma opN_apply_fst {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ : ℝ)
    (w : VarW p n d m) (i : Fin p) :
    (opN r μ w).1 i = (μ * r i) • w.1 i :=
  by rfl

@[simp]
lemma opN_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ : ℝ)
    (w : VarW p n d m) :
    (opN r μ w).2.1 = 0 :=
  by rfl

@[simp]
lemma opN_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ : ℝ)
    (w : VarW p n d m) :
    (opN r μ w).2.2 = 0 :=
  by rfl

/-- Prediction-step block operator `Q = \mathrm{diag}(Q_1, Q_2)`
(`\label{Sec2-13}`–`\label{Sec2-14}`). -/
noncomputable def opQ {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w :=
    (fun i ↦ ((1 + μ) * r i) • w.1 i -
       β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j),
     β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 - α • Matrix.toEuclideanLin Bᵀ w.2.2,
     -Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2)
  map_add' u v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Pi.add_apply, map_add]
      have hsum :
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (u.1 j) +
              Matrix.toEuclideanLin ((A i)ᵀ * A j) (v.1 j)) =
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (u.1 j)) +
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (v.1 j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hsum]
      module
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
  map_smul' c w := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul, RingHom.id_apply]
      have hsum :
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else c • Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j)) =
          c • ∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hsum]
      module
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module

@[simp]
lemma opQ_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) (w : VarW p n d m) (i : Fin p) :
    (opQ A B r μ β α w).1 i =
      ((1 + μ) * r i) • w.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j) :=
  by rfl

@[simp]
lemma opQ_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) (w : VarW p n d m) :
    (opQ A B r μ β α w).2.1 =
      β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 - α • Matrix.toEuclideanLin Bᵀ w.2.2 :=
  by rfl

@[simp]
lemma opQ_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) (w : VarW p n d m) :
    (opQ A B r μ β α w).2.2 =
      -Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2 :=
  by rfl

/-- Correction-step lower-triangular block operator `M`. -/
noncomputable def opM {p n d : ℕ} {m : Fin p → ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ) (β α τ : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w := (w.1, w.2.1, -((τ * β) • Matrix.toEuclideanLin B w.2.1) + (α + τ) • w.2.2)
  map_add' u v := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_add, Prod.fst_add, map_add]
    module
  map_smul' c w := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
    module

@[simp]
lemma opM_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ) (β α τ : ℝ) (w : VarW p n d m) :
    (opM B β α τ w).1 = w.1 :=
  by rfl

@[simp]
lemma opM_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ) (β α τ : ℝ) (w : VarW p n d m) :
    (opM B β α τ w).2.1 = w.2.1 :=
  by rfl

@[simp]
lemma opM_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (B : Matrix (Fin n) (Fin d) ℝ) (β α τ : ℝ) (w : VarW p n d m) :
    (opM B β α τ w).2.2 = -((τ * β) • Matrix.toEuclideanLin B w.2.1) + (α + τ) • w.2.2 :=
  by rfl

/-- Metric operator `H = Q M^{-1} = \mathrm{diag}(Q_1, H_2)`. -/
noncomputable def opH {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w :=
    ((opQ A B r μ β α w).1,
     ((1 - α * τ / (α + τ)) * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 -
       (α / (α + τ)) • Matrix.toEuclideanLin Bᵀ w.2.2,
     -(α / (α + τ)) • Matrix.toEuclideanLin B w.2.1 + (1 / ((α + τ) * β)) • w.2.2)
  map_add' u v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · exact congrFun (congrArg Prod.fst ((opQ A B r μ β α).map_add u v)) i
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
  map_smul' c w := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · exact congrFun (congrArg Prod.fst ((opQ A B r μ β α).map_smul c w)) i
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module

@[simp]
lemma opH_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (opH A B r μ β α τ w).1 = (opQ A B r μ β α w).1 :=
  by rfl

@[simp]
lemma opH_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (opH A B r μ β α τ w).2.1 =
      ((1 - α * τ / (α + τ)) * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 -
        (α / (α + τ)) • Matrix.toEuclideanLin Bᵀ w.2.2 :=
  by rfl

@[simp]
lemma opH_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (opH A B r μ β α τ w).2.2 =
      -(α / (α + τ)) • Matrix.toEuclideanLin B w.2.1 + (1 / ((α + τ) * β)) • w.2.2 :=
  by rfl

/-- Symmetric block operator `G = Q^\top + Q - M^\top H M - 2N = \mathrm{diag}(G_1, G_2)`. -/
noncomputable def opG {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) :
    VarW p n d m →ₗ[ℝ] VarW p n d m where
  toFun w :=
    (fun i ↦ ((1 - μ) * r i) • w.1 i -
       β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j),
     ((1 - τ) * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 +
       (τ - 1) • Matrix.toEuclideanLin Bᵀ w.2.2,
     (τ - 1) • Matrix.toEuclideanLin B w.2.1 + ((2 - α - τ) / β) • w.2.2)
  map_add' u v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Pi.add_apply, map_add]
      have hsum :
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (u.1 j) +
              Matrix.toEuclideanLin ((A i)ᵀ * A j) (v.1 j)) =
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (u.1 j)) +
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (v.1 j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hsum]
      module
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      module
  map_smul' c w := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Pi.smul_apply, map_smul, RingHom.id_apply]
      have hsum :
          (∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else c • Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j)) =
          c • ∑ j : Fin p,
            if j = i then (0 : EuclideanSpace ℝ (Fin (m i)))
            else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hsum]
      module
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply]
      module

@[simp]
lemma opG_apply_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) (i : Fin p) :
    (opG A B r μ β α τ w).1 i =
      ((1 - μ) * r i) • w.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j) :=
  by rfl

@[simp]
lemma opG_apply_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (opG A B r μ β α τ w).2.1 =
      ((1 - τ) * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 +
        (τ - 1) • Matrix.toEuclideanLin Bᵀ w.2.2 :=
  by rfl

@[simp]
lemma opG_apply_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) (w : VarW p n d m) :
    (opG A B r μ β α τ w).2.2 =
      (τ - 1) • Matrix.toEuclideanLin B w.2.1 + ((2 - α - τ) / β) • w.2.2 :=
  by rfl

/-- Sequence of iterates `\mathbf{w}^k = (\mathbf{x}^k, y^k, \lambda^k)` generated by
`ADMM-LQP` (Section 1, lines 208–221). -/
structure AdmmLqpIterates {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin d)))
    (r : Fin p → ℝ) (μ β α τ : ℝ) where
  /-- Sequence of primal-dual iterates `\mathbf{w}^k = (\mathbf{x}^k, y^k, \lambda^k)`. -/
  w : ℕ → VarW p n d m
  /-- Intermediate dual variable `\lambda^{k + 1/2}`. -/
  lamHalf : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Initial primal blocks `x_i^0 \in \mathbb{R}_{++}^{m_i}`. -/
  x0_pos : ∀ i : Fin p, (w 0).1 i ∈ posOrthant (m i)
  /-- Updated primal blocks `x_i^{k+1} \in \mathbb{R}_{++}^{m_i}`. -/
  x_succ_pos : ∀ k : ℕ, ∀ i : Fin p, (w (k + 1)).1 i ∈ posOrthant (m i)
  /-- First-order variational inequality for each `x_i^{k+1}` subproblem. -/
  x_succ_vi : ∀ k : ℕ, ∀ i : Fin p, ∀ x : EuclideanSpace ℝ (Fin (m i)),
    x ∈ nonnegOrthant (m i) →
      0 ≤ f i x - f i ((w (k + 1)).1 i) +
        inner ℝ (x - (w (k + 1)).1 i)
          (-(Matrix.toEuclideanLin (A i)ᵀ (w k).2.2) +
            β • Matrix.toEuclideanLin (A i)ᵀ
              (Matrix.toEuclideanLin (A i) ((w (k + 1)).1 i) +
                (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin (A j) ((w k).1 j)) +
                Matrix.toEuclideanLin B (w k).2.1 - b) +
            r i • lqpGrad μ ((w k).1 i) ((w (k + 1)).1 i))
  /-- First dual update
  `\lambda^{k+1/2} = \lambda^k - \alpha\beta(A\mathbf{x}^{k+1} + By^k - b)`. -/
  lamHalf_eq : ∀ k : ℕ,
    lamHalf k = (w k).2.2 -
      (α * β) • (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w k).2.1 - b)
  /-- Second primal update `y^{k+1} \in \mathcal{Y}`. -/
  y_succ_mem : ∀ k : ℕ, (w (k + 1)).2.1 ∈ Y
  /-- First-order variational inequality for `y^{k+1}`. -/
  y_succ_vi : ∀ k : ℕ, ∀ y : EuclideanSpace ℝ (Fin d),
    y ∈ Y →
      0 ≤ g y - g ((w (k + 1)).2.1) +
        inner ℝ (y - (w (k + 1)).2.1)
          (-(Matrix.toEuclideanLin Bᵀ (lamHalf k)) +
            β • Matrix.toEuclideanLin Bᵀ
              (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b))
  /-- Second dual update
  `\lambda^{k+1} = \lambda^{k+1/2} - \tau\beta(A\mathbf{x}^{k+1} + By^{k+1} - b)`. -/
  lam_succ_eq : ∀ k : ℕ,
    (w (k + 1)).2.2 = lamHalf k -
      (τ * β) • (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w (k + 1)).2.1 - b)

/-- Predictor iterate `\tilde{\mathbf{w}}^k = (\mathbf{x}^{k+1}, y^{k+1}, \tilde{\lambda}^k)`
where `\tilde{\lambda}^k = \lambda^k - \beta(A\mathbf{x}^{k+1} + By^k - b)`. -/
@[expose]
noncomputable def wTilde {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (k : ℕ) : VarW p n d m :=
  ((w (k + 1)).1,
   (w (k + 1)).2.1,
   (w k).2.2 - β • (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w k).2.1 - b))

@[simp]
lemma wTilde_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (k : ℕ) :
    (wTilde A B b β w k).1 = (w (k + 1)).1 :=
  by rfl

@[simp]
lemma wTilde_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (k : ℕ) :
    (wTilde A B b β w k).2.1 = (w (k + 1)).2.1 :=
  by rfl

@[simp]
lemma wTilde_snd_snd {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (k : ℕ) :
    (wTilde A B b β w k).2.2 =
      (w k).2.2 - β • (blockMul A (w (k + 1)).1 + Matrix.toEuclideanLin B (w k).2.1 - b) :=
  by rfl

/-- Primal feasibility residual `\mathbf{E}^k = A\mathbf{x}^k +
  By^k - b`. -/
noncomputable def resE {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w : ℕ → VarW p n d m) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  blockMul A (w k).1 + Matrix.toEuclideanLin B (w k).2.1 - b

lemma resE_def {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (w : ℕ → VarW p n d m) (k : ℕ) :
    resE A B b w k = blockMul A (w k).1 + Matrix.toEuclideanLin B (w k).2.1 - b :=
  by rfl

/-- Primal `x`-step difference `\mathbf{E}_{\mathbf{x}}^{k+1} = \mathbf{x}^{k+1} - \mathbf{x}^k`. -/
def resExSucc {p n d : ℕ} {m : Fin p → ℕ}
    (w : ℕ → VarW p n d m) (k : ℕ) : PrimalX p m :=
  (w (k + 1)).1 - (w k).1

@[simp]
lemma resExSucc_apply {p n d : ℕ} {m : Fin p → ℕ}
    (w : ℕ → VarW p n d m) (k : ℕ) (i : Fin p) :
    resExSucc w k i = (w (k + 1)).1 i - (w k).1 i :=
  by rfl

/-- Primal `y`-step difference `\mathbf{E}_y^{k+1} = y^{k+1} - y^k`. -/
@[expose]
def resEySucc {p n d : ℕ} {m : Fin p → ℕ}
    (w : ℕ → VarW p n d m) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (w (k + 1)).2.1 - (w k).2.1

lemma resEySucc_def {p n d : ℕ} {m : Fin p → ℕ}
    (w : ℕ → VarW p n d m) (k : ℕ) :
    resEySucc w k = (w (k + 1)).2.1 - (w k).2.1 :=
  by rfl

end

end Papers.arxiv_2103_16752

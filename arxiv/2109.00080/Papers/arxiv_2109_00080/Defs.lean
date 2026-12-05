module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kostyukova, Tatiana Tchemisova, "Face
   reduction and the immobile indices approaches to regularization of linear Copositive
   Programming problems", arXiv:2109.00080, https://arxiv.org/abs/2109.00080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.CopositiveCone
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import TauCeti.Analysis.Convex.Caratheodory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Linear Copositive Programming Regularization

This module defines the linear copositive programming problem (`LinearCoP`), the standard simplex
$T = \{t \in \mathbb{R}^p_+ : \mathbf{e}^\top t = 1\}$ (`simplexSet`), the equivalent
semi-infinite programming formulation, the normalized immobile index set $T_{im}$, the minimal
face $\mathbf{F}_{min}$ of `ProperCone.copositiveCone`, the support sets $P_+(t)$ and $P_0(t)$,
the $\ell_1$-distance $\rho(l, \mathcal{B})$, the positive threshold $\sigma(V)$, the reduced
index set $\Omega(V)$, and the reformulated feasible set $\mathcal{X}(V)$.

It also establishes Remark 1 (`R-1`), the interior characterization of `copositiveCone` (Eq. (6)),
and the first-order and second-order zero-ray properties of copositive matrices.

## Source correspondence

- Section 2 (`main.tex:208-336`): problem (1)–(5), Remark 1 (`R-1`), Slater condition (6),
  immobile index set (7), supports `P_+(t)`/`P_0(t)`, `ρ`, `σ(V)` (9), `Ω(V)` (10), `X(V)` (11).
- Section 3.1 (`main.tex:351-365`): minimal face `F_min` and constraint image `D`.
- Section 4.1 (`main.tex:606-608`): `Ker A`.
-/

public section

namespace Papers.arxiv_2109_00080

open Matrix ProperCone Set
open scoped BigOperators RealInnerProductSpace

/-! ### Standard Simplex $T$ (Eq. (4)) -/

/-- The standard simplex $T := \{t \in \mathbb{R}^p_+ : \mathbf{e}^\top t = 1\}$ (Eq. (4)). -/
def simplexSet (p : ℕ) : Set (Fin p → ℝ) :=
  {t | (∀ k, 0 ≤ t k) ∧ ∑ k : Fin p, t k = 1}

/-- Definitional equality for `simplexSet`. -/
lemma simplexSet_def (p : ℕ) :
    simplexSet p = {t : Fin p → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k : Fin p, t k = 1} := by rfl

@[simp]
lemma mem_simplexSet_iff {p : ℕ} {t : Fin p → ℝ} :
    t ∈ simplexSet p ↔ (∀ k, 0 ≤ t k) ∧ ∑ k : Fin p, t k = 1 := by rfl

lemma convex_simplexSet (p : ℕ) : Convex ℝ (simplexSet p) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, hv.2, mul_one, hab]

lemma isClosed_simplexSet (p : ℕ) : IsClosed (simplexSet p) := by
  have h1 : IsClosed {t : Fin p → ℝ | ∀ k, 0 ≤ t k} := by
    simpa [Set.ofPred_forall] using
      isClosed_iInter fun k : Fin p ↦ isClosed_le continuous_const (continuous_apply k)
  have h2 : IsClosed {t : Fin p → ℝ | ∑ k : Fin p, t k = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

lemma isCompact_simplexSet (p : ℕ) : IsCompact (simplexSet p) := by
  have hsub : simplexSet p ⊆ Set.pi Set.univ (fun _ : Fin p ↦ Set.Icc (0 : ℝ) 1) := by
    intro t ht k _
    refine ⟨ht.1 k, ?_⟩
    calc t k ≤ ∑ j : Fin p, t j :=
          Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ k)
      _ = 1 := ht.2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_simplexSet p) hsub

lemma single_mem_simplexSet {p : ℕ} (k : Fin p) :
    (Pi.single k (1 : ℝ) : Fin p → ℝ) ∈ simplexSet p := by
  classical
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Pi.single_eq_of_ne hjk]

lemma nonempty_simplexSet {p : ℕ} (hp : 0 < p) : (simplexSet p).Nonempty :=
  ⟨Pi.single ⟨0, hp⟩ 1, single_mem_simplexSet ⟨0, hp⟩⟩

/-! ### Linear Copositive Programming Problem (Eqs. (1)–(5)) -/

/-- Data of a linear copositive programming problem (Eqs. (1)–(2)):
$\min_{x \in \mathbb{R}^n} c^\top x$ subject to
$\mathcal{A}(x) = \sum_{i=1}^n x_i A_i + A_0 \in \mathcal{COP}^p$. -/
@[ext]
structure LinearCoP (n p : ℕ) where
  /-- Objective cost vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Constant symmetric matrix $A_0 \in \mathcal{S}(p)$. -/
  A₀ : Matrix.SymmFrobenius (Fin p)
  /-- Constraint symmetric matrices $A_1, \dots, A_n \in \mathcal{S}(p)$. -/
  A : Fin n → Matrix.SymmFrobenius (Fin p)

variable {n p : ℕ}

/-- Affine matrix constraint map $\mathcal{A}(x) := \sum_{i=1}^n x_i A_i + A_0$ (Eq. (2)). -/
noncomputable def LinearCoP.eval (P : LinearCoP n p) (x : Fin n → ℝ) :
    Matrix.SymmFrobenius (Fin p) :=
  ∑ i : Fin n, x i • P.A i + P.A₀

/-- Definitional expansion of `LinearCoP.eval`. -/
lemma LinearCoP.eval_def (P : LinearCoP n p) (x : Fin n → ℝ) :
    P.eval x = ∑ i : Fin n, x i • P.A i + P.A₀ := by rfl

@[simp]
lemma LinearCoP.eval_zero (P : LinearCoP n p) : P.eval 0 = P.A₀ := by
  simp [LinearCoP.eval_def]

lemma LinearCoP.eval_add_smul (P : LinearCoP n p) (x y : Fin n → ℝ) (a b : ℝ)
    (hab : a + b = 1) : P.eval (a • x + b • y) = a • P.eval x + b • P.eval y := by
  simp only [LinearCoP.eval_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
  rw [add_add_add_comm, ← add_smul, hab, one_smul]

lemma LinearCoP.continuous_eval (P : LinearCoP n p) : Continuous P.eval := by
  unfold LinearCoP.eval
  fun_prop

/-- Linear objective function $c^\top x = \sum_{i=1}^n c_i x_i$. -/
def LinearCoP.obj (P : LinearCoP n p) (x : Fin n → ℝ) : ℝ :=
  dotProduct P.c x

/-- Definitional expansion of `LinearCoP.obj`. -/
lemma LinearCoP.obj_def (P : LinearCoP n p) (x : Fin n → ℝ) :
    P.obj x = dotProduct P.c x := by rfl

lemma LinearCoP.obj_add (P : LinearCoP n p) (x y : Fin n → ℝ) :
    P.obj (x + y) = P.obj x + P.obj y := by
  simp [LinearCoP.obj_def, dotProduct_add]

lemma LinearCoP.obj_sub (P : LinearCoP n p) (x y : Fin n → ℝ) :
    P.obj (x - y) = P.obj x - P.obj y := by
  simp [LinearCoP.obj_def, dotProduct_sub]

/-- Feasible set $X := \{x \in \mathbb{R}^n : \mathcal{A}(x) \in \mathcal{COP}^p\}$ (Eq. (5)). -/
def LinearCoP.feasibleSet (P : LinearCoP n p) : Set (Fin n → ℝ) :=
  {x | P.eval x ∈ copositiveCone (Fin p)}

/-- Definitional equality for `LinearCoP.feasibleSet`. -/
lemma LinearCoP.feasibleSet_def (P : LinearCoP n p) :
    P.feasibleSet = {x | P.eval x ∈ copositiveCone (Fin p)} := by rfl

@[simp]
lemma LinearCoP.mem_feasibleSet_iff (P : LinearCoP n p) {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ P.eval x ∈ copositiveCone (Fin p) := by rfl

/-- Constraint image $\mathcal{D} := \{\mathcal{A}(x) : x \in X\}$ (Eq. (12)). -/
noncomputable def LinearCoP.constraintImage (P : LinearCoP n p) :
    Set (Matrix.SymmFrobenius (Fin p)) :=
  P.eval '' P.feasibleSet

/-- Definitional equality for `LinearCoP.constraintImage`. -/
lemma LinearCoP.constraintImage_def (P : LinearCoP n p) :
    P.constraintImage = P.eval '' P.feasibleSet := by rfl

@[simp]
lemma LinearCoP.mem_constraintImage_iff (P : LinearCoP n p) {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ P.constraintImage ↔ ∃ x ∈ P.feasibleSet, P.eval x = D := by rfl

/-- Kernel subspace $\mathrm{Ker} \mathcal{A} := \{D \in \mathcal{S}(p) : A_j \bullet D = 0
\ \forall j = 0, \dots, n\}$ (Section 4.1, `main.tex:607`). -/
noncomputable def LinearCoP.ker (P : LinearCoP n p) :
    Submodule ℝ (Matrix.SymmFrobenius (Fin p)) where
  carrier := {D | inner ℝ P.A₀ D = 0 ∧ ∀ i : Fin n, inner ℝ (P.A i) D = 0}
  add_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [inner_add_right, h₁.1, h₂.1, add_zero]
    · rw [inner_add_right, h₁.2 i, h₂.2 i, add_zero]
  zero_mem' := ⟨inner_zero_right _, fun _ ↦ inner_zero_right _⟩
  smul_mem' r {D} h := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [inner_smul_right, h.1, mul_zero]
    · rw [inner_smul_right, h.2 i, mul_zero]

/-- Definitional equality for `LinearCoP.ker`. -/
lemma LinearCoP.ker_def (P : LinearCoP n p) :
    (P.ker : Set (Matrix.SymmFrobenius (Fin p))) =
      {D | inner ℝ P.A₀ D = 0 ∧ ∀ i : Fin n, inner ℝ (P.A i) D = 0} := by rfl

@[simp]
lemma LinearCoP.mem_ker_iff (P : LinearCoP n p) {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ P.ker ↔ inner ℝ P.A₀ D = 0 ∧ ∀ i : Fin n, inner ℝ (P.A i) D = 0 := by rfl

lemma LinearCoP.inner_eval_eq_zero_of_mem_ker (P : LinearCoP n p)
    {D : Matrix.SymmFrobenius (Fin p)} (hD : D ∈ P.ker) (x : Fin n → ℝ) :
    inner ℝ (P.eval x) D = 0 := by
  rw [LinearCoP.eval_def, inner_add_left, sum_inner, hD.1, add_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hD.2 i, mul_zero]

/-- The quadratic form $t^\top D t$ for a symmetric matrix $D \in \mathcal{S}(p)$ and vector
$t \in \mathbb{R}^p$. -/
def quadForm (D : Matrix.SymmFrobenius (Fin p)) (t : Fin p → ℝ) : ℝ :=
  dotProduct t (D.toMatrix.mulVec t)

/-- Definitional expansion of `quadForm`. -/
lemma quadForm_def (D : Matrix.SymmFrobenius (Fin p)) (t : Fin p → ℝ) :
    quadForm D t = dotProduct t (D.toMatrix.mulVec t) := by rfl

lemma quadForm_eq_inner_outerSelf (D : Matrix.SymmFrobenius (Fin p)) (t : Fin p → ℝ) :
    quadForm D t = inner ℝ D (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) := by
  rw [quadForm_def, Matrix.SymmFrobenius.inner_outerSelf_right]

lemma quadForm_add_matrix (D₁ D₂ : Matrix.SymmFrobenius (Fin p)) (t : Fin p → ℝ) :
    quadForm (D₁ + D₂) t = quadForm D₁ t + quadForm D₂ t := by
  simp [quadForm_eq_inner_outerSelf, inner_add_left]

lemma quadForm_smul_matrix (r : ℝ) (D : Matrix.SymmFrobenius (Fin p)) (t : Fin p → ℝ) :
    quadForm (r • D) t = r * quadForm D t := by
  simp [quadForm_eq_inner_outerSelf, real_inner_smul_left]

lemma quadForm_smul_vec (D : Matrix.SymmFrobenius (Fin p)) (r : ℝ) (t : Fin p → ℝ) :
    quadForm D (r • t) = r ^ 2 * quadForm D t := by
  simp [quadForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma quadForm_add_vec (D : Matrix.SymmFrobenius (Fin p)) (u v : Fin p → ℝ) :
    quadForm D (u + v) =
      quadForm D u + 2 * dotProduct v (D.toMatrix.mulVec u) + quadForm D v := by
  have hsym : dotProduct u (D.toMatrix.mulVec v) = dotProduct v (D.toMatrix.mulVec u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, D.transpose_toMatrix, dotProduct_comm]
  simp only [quadForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym]
  ring

lemma quadForm_nonneg_of_mem_copositiveCone {D : Matrix.SymmFrobenius (Fin p)}
    (hD : D ∈ copositiveCone (Fin p)) {t : Fin p → ℝ} (ht : ∀ k, 0 ≤ t k) :
    0 ≤ quadForm D t :=
  (mem_copositiveCone_iff.mp hD).dotProduct_mulVec_nonneg ht

lemma continuous_quadForm (D : Matrix.SymmFrobenius (Fin p)) : Continuous (quadForm D) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- Equivalence of copositivity on $\mathbb{R}^p_+$ and on the standard simplex $T$ (Eqs. (1),(3)).
-/
theorem mem_copositiveCone_iff_forall_simplexSet {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ copositiveCone (Fin p) ↔ ∀ t ∈ simplexSet p, 0 ≤ quadForm D t := by
  constructor
  · intro hD t ht
    exact quadForm_nonneg_of_mem_copositiveCone hD ht.1
  · intro h
    rw [mem_copositiveCone_iff]
    intro v hv
    have hv_nonneg : ∀ i, 0 ≤ v i := hv
    by_cases hsum : ∑ i : Fin p, v i = 0
    · have hv0 : v = 0 := by
        ext i
        exact le_antisymm
          ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hv_nonneg j)).mp hsum i
            (Finset.mem_univ i) ▸ le_rfl)
          (hv_nonneg i)
      subst hv0
      simp
    · have hpos : 0 < ∑ i : Fin p, v i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hv_nonneg i) (Ne.symm hsum)
      set s := ∑ i : Fin p, v i
      set t : Fin p → ℝ := s⁻¹ • v
      have ht : t ∈ simplexSet p := by
        refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hv_nonneg i), ?_⟩
        simp only [t, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hpos.ne'
      have hqt : 0 ≤ quadForm D t := h t ht
      have hv_eq : v = s • t := by
        ext i
        simp [t, mul_inv_cancel_left₀ hpos.ne']
      change 0 ≤ quadForm D v
      rw [hv_eq, quadForm_smul_vec]
      exact mul_nonneg (sq_nonneg s) hqt

/-- Equivalence of the feasible sets of (1) and the SIP problem (3) (Eq. (5)). -/
theorem LinearCoP.mem_feasibleSet_iff_forall_simplexSet (P : LinearCoP n p) {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ ∀ t ∈ simplexSet p, 0 ≤ quadForm (P.eval x) t := by
  rw [LinearCoP.mem_feasibleSet_iff, mem_copositiveCone_iff_forall_simplexSet]

/-- The feasible set $X$ is convex (`main.tex:248`). -/
theorem LinearCoP.convex_feasibleSet (P : LinearCoP n p) : Convex ℝ P.feasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [LinearCoP.mem_feasibleSet_iff, P.eval_add_smul x y a b hab]
  exact (copositiveCone (Fin p)).convex hx hy ha hb hab

/-- The feasible set $X$ is closed in $\mathbb{R}^n$. -/
theorem LinearCoP.isClosed_feasibleSet (P : LinearCoP n p) : IsClosed P.feasibleSet :=
  (copositiveCone (Fin p)).isClosed.preimage P.continuous_eval

/-! ### Remark 1 (`R-1`): Shifting by a feasible solution -/

/-- The shifted problem $\bar{\mathcal{A}}(z) := \sum_{i=1}^n z_i A_i + \mathcal{A}(y)$ obtained by
substituting $z := x - y$ (Remark 1, `main.tex:250-265`). -/
noncomputable def LinearCoP.shift (P : LinearCoP n p) (y : Fin n → ℝ) : LinearCoP n p where
  c := P.c
  A₀ := P.eval y
  A := P.A

/-- Definitional constant matrix of `LinearCoP.shift`. -/
lemma LinearCoP.shift_A0 (P : LinearCoP n p) (y : Fin n → ℝ) :
    (P.shift y).A₀ = P.eval y := by rfl

@[simp]
lemma LinearCoP.shift_eval (P : LinearCoP n p) (y z : Fin n → ℝ) :
    (P.shift y).eval z = P.eval (z + y) := by
  simp only [LinearCoP.eval_def, LinearCoP.shift, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- Remark 1 (`R-1`): shifting by $y \in X$ makes $\bar{A}_0 \in \mathcal{COP}^p$, preserves
feasibility via $z = x - y$, and shifts the objective by the constant $c^\top y$. -/
theorem LinearCoP.remark1_shift (P : LinearCoP n p) {y : Fin n → ℝ} (hy : y ∈ P.feasibleSet) :
    (P.shift y).A₀ ∈ copositiveCone (Fin p) ∧
    (0 : Fin n → ℝ) ∈ (P.shift y).feasibleSet ∧
    (∀ x : Fin n → ℝ, x ∈ P.feasibleSet ↔ (x - y) ∈ (P.shift y).feasibleSet) ∧
    (∀ x : Fin n → ℝ, P.obj x = (P.shift y).obj (x - y) + P.obj y) := by
  have hA0 : (P.shift y).A₀ ∈ copositiveCone (Fin p) := by
    rw [LinearCoP.shift_A0]
    exact hy
  refine ⟨hA0, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [LinearCoP.mem_feasibleSet_iff, hA0]
  · simp [LinearCoP.mem_feasibleSet_iff, sub_add_cancel]
  · simp [LinearCoP.obj_def, LinearCoP.shift, dotProduct_sub]

/-! ### Interior of `copositiveCone` and the Slater Condition (Eq. (6)) -/

/-- Interior characterization of $\mathcal{COP}^p$ (Eq. (6), `main.tex:269-270`):
$\mathrm{int} \mathcal{COP}^p = \{D \in \mathcal{S}(p) : t^\top D t > 0 \
\forall t \in \mathbb{R}^p_+ \setminus \{0\}\}$. -/
theorem mem_interior_copositiveCone_iff_pos_nonneg_ne_zero {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ interior (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p))) ↔
      ∀ t : Fin p → ℝ, (∀ k, 0 ≤ t k) → t ≠ 0 → 0 < quadForm D t := by
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, ProperCone.innerDual_copositiveCone]
  constructor
  · intro h t ht hne
    let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 t
    have hv_nn : ∀ i, 0 ≤ v.ofLp i := ht
    have hv_ne : v ≠ 0 := fun h0 ↦ hne (congrArg WithLp.ofLp h0)
    have hY_mem : Matrix.SymmFrobenius.outerSelf v ∈ completelyPositiveCone (Fin p) :=
      ProperCone.outerSelf_mem_completelyPositiveCone hv_nn
    have hY_ne : Matrix.SymmFrobenius.outerSelf v ≠ 0 := by
      rwa [ne_eq, Matrix.SymmFrobenius.outerSelf_eq_zero_iff]
    rw [quadForm_eq_inner_outerSelf]
    exact h _ hY_mem hY_ne
  · intro h Y hY hYne
    rw [ProperCone.mem_completelyPositiveCone_iff_exists_sum_outerSelf] at hY
    rcases hY with ⟨k, v, hv_nn, rfl⟩
    have hex : ∃ j : Fin k, v j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hYne
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, Matrix.SymmFrobenius.outerSelf_zero]
    rcases hex with ⟨j₀, hj₀⟩
    rw [inner_sum]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · rw [Matrix.SymmFrobenius.inner_outerSelf_right]
      by_cases hj : v j = 0
      · simp [hj]
      · exact (h (v j).ofLp (hv_nn j) (fun h0 ↦ hj (by ext i; exact congrFun h0 i))).le
    · rw [Matrix.SymmFrobenius.inner_outerSelf_right]
      exact h (v j₀).ofLp (hv_nn j₀) (fun h0 ↦ hj₀ (by ext i; exact congrFun h0 i))

/-- Interior characterization of $\mathcal{COP}^p$ over the standard simplex $T$. -/
theorem mem_interior_copositiveCone_iff_pos_simplexSet {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ interior (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p))) ↔
      ∀ t ∈ simplexSet p, 0 < quadForm D t := by
  rw [mem_interior_copositiveCone_iff_pos_nonneg_ne_zero]
  constructor
  · intro h t ht
    refine h t ht.1 fun h0 ↦ ?_
    have hsum := ht.2
    simp [h0] at hsum
  · intro h t ht hne
    have hpos : 0 < ∑ i : Fin p, t i := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ ht i) ?_
      intro hsum
      apply hne
      ext i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ht j)).mp hsum.symm i (Finset.mem_univ i)
    set s := ∑ i : Fin p, t i
    have hu : s⁻¹ • t ∈ simplexSet p := by
      refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (ht i), ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    have hq := h (s⁻¹ • t) hu
    have ht_eq : t = s • (s⁻¹ • t) := by
      ext i
      simp [mul_inv_cancel_left₀ hpos.ne']
    rw [ht_eq, quadForm_smul_vec]
    exact mul_pos (sq_pos_of_pos hpos) hq

/-- The Slater condition (Eq. (6), `main.tex:268-270`). -/
def LinearCoP.HasSlater (P : LinearCoP n p) : Prop :=
  ∃ x : Fin n → ℝ,
    P.eval x ∈ interior (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p)))

/-- Definitional equality for `LinearCoP.HasSlater`. -/
lemma LinearCoP.hasSlater_def (P : LinearCoP n p) :
    P.HasSlater =
      (∃ x : Fin n → ℝ,
        P.eval x ∈ interior (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p)))) := by
  rfl

lemma LinearCoP.hasSlater_iff (P : LinearCoP n p) :
    P.HasSlater ↔ ∃ x : Fin n → ℝ, ∀ t ∈ simplexSet p, 0 < quadForm (P.eval x) t := by
  simp [LinearCoP.hasSlater_def, mem_interior_copositiveCone_iff_pos_simplexSet]

/-! ### Immobile Indices, Supports, and First-Order Copositive Zero-Ray Properties -/

/-- Normalized immobile index set $T_{im} := \{t \in T : t^\top \mathcal{A}(x) t = 0 \
\forall x \in X\}$ (Eq. (7), `main.tex:289`). -/
def LinearCoP.immobileIndices (P : LinearCoP n p) : Set (Fin p → ℝ) :=
  {t ∈ simplexSet p | ∀ x ∈ P.feasibleSet, quadForm (P.eval x) t = 0}

/-- Definitional equality for `LinearCoP.immobileIndices`. -/
lemma LinearCoP.immobileIndices_def (P : LinearCoP n p) :
    P.immobileIndices =
      {t ∈ simplexSet p | ∀ x ∈ P.feasibleSet, quadForm (P.eval x) t = 0} := by rfl

@[simp]
lemma LinearCoP.mem_immobileIndices_iff (P : LinearCoP n p) {t : Fin p → ℝ} :
    t ∈ P.immobileIndices ↔
      t ∈ simplexSet p ∧ ∀ x ∈ P.feasibleSet, quadForm (P.eval x) t = 0 := by rfl

/-- Positive support $P_+(t) := \{k \in P : t_k > 0\}$ (`main.tex:306`). -/
noncomputable def posSupport (t : Fin p → ℝ) : Finset (Fin p) :=
  by classical exact Finset.univ.filter fun k ↦ 0 < t k

/-- Zero support $P_0(t) := P \setminus P_+(t)$ (`main.tex:306`). -/
noncomputable def zeroSupport (t : Fin p → ℝ) : Finset (Fin p) :=
  by classical exact Finset.univ \ posSupport t

@[simp]
lemma mem_posSupport_iff {t : Fin p → ℝ} {k : Fin p} : k ∈ posSupport t ↔ 0 < t k := by
  classical simp [posSupport]

@[simp]
lemma mem_zeroSupport_iff {t : Fin p → ℝ} {k : Fin p} : k ∈ zeroSupport t ↔ t k ≤ 0 := by
  classical simp [zeroSupport, posSupport]

lemma eq_zero_of_mem_zeroSupport {t : Fin p → ℝ} (ht : ∀ k, 0 ≤ t k) {k : Fin p}
    (hk : k ∈ zeroSupport t) : t k = 0 :=
  le_antisymm (mem_zeroSupport_iff.mp hk) (ht k)

lemma posSupport_nonempty_of_mem_simplexSet {t : Fin p → ℝ} (ht : t ∈ simplexSet p) :
    (posSupport t).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : ∀ k : Fin p, t k = 0 := fun k ↦ by
    have hk : k ∉ posSupport t := by simp [hemp]
    rw [mem_posSupport_iff, not_lt] at hk
    exact le_antisymm hk (ht.1 k)
  have hsum := ht.2
  simp [h0] at hsum

/-- First-order optimality along any zero ray of a copositive matrix: if $D \in \mathcal{COP}^p$,
$t \in \mathbb{R}^p_+$, and $t^\top D t = 0$, then $(D t)_k \ge 0$ for all $k$ and $(D t)_k = 0$
for all $k \in P_+(t)$. -/
theorem mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero {D : Matrix.SymmFrobenius (Fin p)}
    (hD : D ∈ copositiveCone (Fin p)) {t : Fin p → ℝ} (ht : ∀ k, 0 ≤ t k)
    (h0 : quadForm D t = 0) :
    (∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec t) k) ∧
    (∀ k ∈ posSupport t, (D.toMatrix.mulVec t) k = 0) := by
  classical
  have hge : ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec t) k := by
    intro k
    by_contra hlt
    push Not at hlt
    set c := D.toMatrix k k
    set b := (D.toMatrix.mulVec t) k
    have hα_pos : 0 < (-b) / (|c| + 1) := div_pos (neg_pos.mpr hlt) (by positivity)
    set α := (-b) / (|c| + 1)
    let e : Fin p → ℝ := Pi.single k 1
    have hnn : ∀ j, 0 ≤ (t + α • e) j := fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
      split_ifs
      · linarith [ht j]
      · linarith [ht j]
    have hq := quadForm_nonneg_of_mem_copositiveCone hD hnn
    have hdot_e : dotProduct e (D.toMatrix.mulVec t) = b := by
      simp [e, b, dotProduct, Pi.single_apply]
    have hquad_e : quadForm D e = c := by
      simp [quadForm_def, e, c, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [quadForm_add_vec, h0, quadForm_smul_vec, hquad_e, smul_dotProduct, smul_eq_mul,
      hdot_e] at hq
    have hle_abs : c ≤ |c| := le_abs_self c
    have hneg : 0 + 2 * (α * b) + α ^ 2 * c < 0 := by
      have h1 : α ^ 2 * c ≤ α ^ 2 * (|c| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg α)
      have h2 : α ^ 2 * (|c| + 1) = α * (-b) := by
        have hden : (|c| + 1 : ℝ) ≠ 0 := by positivity
        dsimp [α]
        field_simp [hden]
      nlinarith
    linarith
  refine ⟨hge, fun k hk ↦ ?_⟩
  have hsum_zero : ∑ j : Fin p, t j * (D.toMatrix.mulVec t) j = 0 := h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (ht j) (hge j))).mp
    hsum_zero k (Finset.mem_univ k)
  exact (mul_eq_zero.mp hterm).resolve_left (mem_posSupport_iff.mp hk).ne'

/-- Second-order optimality on the support of a zero ray of a copositive matrix: if
$D \in \mathcal{COP}^p$, $t \ge 0$, and $t^\top D t = 0$, then $v^\top D v \ge 0$ for every
vector $v \in \mathbb{R}^p$ supported in $P_+(t)$. -/
theorem quadForm_nonneg_on_support_of_quadForm_eq_zero {D : Matrix.SymmFrobenius (Fin p)}
    (hD : D ∈ copositiveCone (Fin p)) {t : Fin p → ℝ} (ht : ∀ k, 0 ≤ t k)
    (h0 : quadForm D t = 0) {v : Fin p → ℝ} (hv : ∀ k, k ∉ posSupport t → v k = 0) :
    0 ≤ quadForm D v := by
  have hDt := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hD ht h0).2
  have hcross : dotProduct v (D.toMatrix.mulVec t) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ posSupport t
    · rw [hDt k hk, mul_zero]
    · rw [hv k hk, zero_mul]
  by_cases hv0 : ∀ k, v k = 0
  · have : v = 0 := funext hv0
    subst this
    simp [quadForm_def]
  · push Not at hv0
    have hM_pos : 0 < ∑ k : Fin p, |v k| := by
      rcases hv0 with ⟨k₀, hk₀⟩
      exact Finset.sum_pos' (fun k _ ↦ abs_nonneg _) ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr hk₀⟩
    have hS_ne : (posSupport t).Nonempty := by
      rcases hv0 with ⟨k₀, hk₀⟩
      refine ⟨k₀, ?_⟩
      by_contra hnot
      exact hk₀ (hv k₀ hnot)
    set m := (posSupport t).inf' hS_ne t
    have hm_pos : 0 < m := by
      rcases Finset.exists_mem_eq_inf' hS_ne t with ⟨k₁, hk₁, heq⟩
      have hm_eq : m = t k₁ := heq
      rw [hm_eq]
      exact mem_posSupport_iff.mp hk₁
    set ε := m / (∑ k : Fin p, |v k|)
    have hε_pos : 0 < ε := div_pos hm_pos hM_pos
    have hnn : ∀ k, 0 ≤ (t + ε • v) k := fun k ↦ by
      by_cases hk : k ∈ posSupport t
      · have htk : m ≤ t k := Finset.inf'_le t hk
        have hvk : |v k| ≤ ∑ j : Fin p, |v j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ k)
        have hbound : ε * |v k| ≤ m := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          exact mul_le_mul_of_nonneg_left hvk hm_pos.le
        have hneg : -|v k| ≤ v k := neg_abs_le (v k)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv k hk, mul_zero, add_zero]
        exact ht k
    have hq := quadForm_nonneg_of_mem_copositiveCone hD hnn
    rw [quadForm_add_vec, h0, quadForm_smul_vec, smul_dotProduct, smul_eq_mul, hcross,
      mul_zero, mul_zero, zero_add, zero_add] at hq
    exact nonneg_of_mul_nonneg_right hq (sq_pos_of_pos hε_pos)

/-- If $D \in \mathcal{COP}^p$, $t \ge 0$, $t^\top D t = 0$, and $v$ is supported in $P_+(t)$ with
$v^\top D v = 0$, then $(D v)_k = 0$ for all $k \in P_+(t)$. -/
theorem mulVec_eq_zero_on_support_of_quadForm_eq_zero {D : Matrix.SymmFrobenius (Fin p)}
    (hD : D ∈ copositiveCone (Fin p)) {t : Fin p → ℝ} (ht : ∀ k, 0 ≤ t k)
    (h0 : quadForm D t = 0) {v : Fin p → ℝ} (hv : ∀ k, k ∉ posSupport t → v k = 0)
    (hv0 : quadForm D v = 0) {k : Fin p} (hk : k ∈ posSupport t) :
    (D.toMatrix.mulVec v) k = 0 := by
  classical
  let e : Fin p → ℝ := Pi.single k 1
  have he_supp : ∀ j, j ∉ posSupport t → e j = 0 := fun j hj ↦ by
    have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
    simp [e, hne]
  have hpoly : ∀ α : ℝ, 0 ≤ 2 * α * (D.toMatrix.mulVec v) k + α ^ 2 * D.toMatrix k k := fun α ↦ by
    have hsupp : ∀ j, j ∉ posSupport t → (v + α • e) j = 0 := fun j hj ↦ by
      simp [hv j hj, he_supp j hj]
    have hq := quadForm_nonneg_on_support_of_quadForm_eq_zero hD ht h0 hsupp
    have hdot_e : dotProduct e (D.toMatrix.mulVec v) = (D.toMatrix.mulVec v) k := by
      simp [e, dotProduct, Pi.single_apply]
    have hquad_e : quadForm D e = D.toMatrix k k := by
      simp [quadForm_def, e, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [quadForm_add_vec, hv0, quadForm_smul_vec, hquad_e, smul_dotProduct, smul_eq_mul,
      hdot_e] at hq
    linarith
  set b := (D.toMatrix.mulVec v) k
  set c := D.toMatrix k k
  by_contra hb
  set α := (-b) / (|c| + 1)
  have hden : (|c| + 1 : ℝ) ≠ 0 := by positivity
  have h1 := hpoly α
  have h2 : α ^ 2 * c ≤ α ^ 2 * (|c| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) (sq_nonneg α)
  have h3 : α ^ 2 * (|c| + 1) = b ^ 2 / (|c| + 1) := by
    dsimp [α]
    field_simp [hden]
  have h4 : 2 * α * b = -(2 * (b ^ 2 / (|c| + 1))) := by
    dsimp [α]
    ring
  have hpos : 0 < b ^ 2 / (|c| + 1) := div_pos (sq_pos_of_ne_zero hb) (by positivity)
  linarith

/-! ### $\ell_1$-Distance, $\sigma(V)$, $\Omega(V)$, and $\mathcal{X}(V)$ -/

/-- $\ell_1$-distance $\sum_{k \in P} |u_k - v_k|$ on $\mathbb{R}^p$. -/
def l1Dist (u v : Fin p → ℝ) : ℝ :=
  ∑ k : Fin p, |u k - v k|

/-- Definitional expansion of `l1Dist`. -/
lemma l1Dist_def (u v : Fin p → ℝ) : l1Dist u v = ∑ k : Fin p, |u k - v k| := by rfl

lemma l1Dist_nonneg (u v : Fin p → ℝ) : 0 ≤ l1Dist u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1Dist_self (u : Fin p → ℝ) : l1Dist u u = 0 := by
  simp [l1Dist_def]

lemma l1Dist_comm (u v : Fin p → ℝ) : l1Dist u v = l1Dist v u := by
  simp [l1Dist_def, abs_sub_comm]

lemma l1Dist_triangle (u v w : Fin p → ℝ) : l1Dist u w ≤ l1Dist u v + l1Dist v w := by
  simp only [l1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_sub_le (u k) (v k) (w k)

lemma continuous_l1Dist : Continuous (fun q : (Fin p → ℝ) × (Fin p → ℝ) ↦ l1Dist q.1 q.2) := by
  unfold l1Dist
  fun_prop

/-- Point-to-set $\ell_1$-distance $\rho(l, \mathcal{B}) := \inf_{\tau \in \mathcal{B}}
\sum_{k \in P} |l_k - \tau_k|$ (`main.tex:308`). -/
noncomputable def l1DistSet (l : Fin p → ℝ) (B : Set (Fin p → ℝ)) : ℝ :=
  sInf ((fun τ ↦ l1Dist l τ) '' B)

/-- Definitional expansion of `l1DistSet`. -/
lemma l1DistSet_def (l : Fin p → ℝ) (B : Set (Fin p → ℝ)) :
    l1DistSet l B = sInf ((fun τ ↦ l1Dist l τ) '' B) := by rfl

lemma l1DistSet_le_of_mem {l τ : Fin p → ℝ} {B : Set (Fin p → ℝ)} (hτ : τ ∈ B) :
    l1DistSet l B ≤ l1Dist l τ := by
  refine csInf_le ⟨0, ?_⟩ ⟨τ, hτ, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact l1Dist_nonneg l w

lemma le_l1DistSet_iff {l : Fin p → ℝ} {B : Set (Fin p → ℝ)} (hB : B.Nonempty) {r : ℝ} :
    r ≤ l1DistSet l B ↔ ∀ τ ∈ B, r ≤ l1Dist l τ := by
  rw [l1DistSet_def, le_csInf_iff ⟨0, by rintro _ ⟨w, _, rfl⟩; exact l1Dist_nonneg l w⟩
    (hB.image _)]
  simp

lemma exists_mem_l1Dist_eq_l1DistSet {l : Fin p → ℝ} {B : Set (Fin p → ℝ)}
    (hBne : B.Nonempty) (hBcomp : IsCompact B) :
    ∃ τ ∈ B, l1Dist l τ = l1DistSet l B := by
  have hcont : Continuous (fun τ : Fin p → ℝ ↦ l1Dist l τ) :=
    continuous_l1Dist.comp (continuous_const.prodMk continuous_id)
  rcases hBcomp.exists_isMinOn hBne hcont.continuousOn with ⟨τ, hτB, hmin⟩
  refine ⟨τ, hτB, le_antisymm ?_ (l1DistSet_le_of_mem hτB)⟩
  exact (le_l1DistSet_iff hBne).mpr fun w hw ↦ hmin hw

lemma l1DistSet_eq_zero_of_mem {l : Fin p → ℝ} {B : Set (Fin p → ℝ)} (hl : l ∈ B) :
    l1DistSet l B = 0 := by
  have hle : l1DistSet l B ≤ 0 := by
    simpa [l1Dist_self] using l1DistSet_le_of_mem (l := l) hl
  exact le_antisymm hle ((le_l1DistSet_iff ⟨l, hl⟩).mpr fun τ _ ↦ l1Dist_nonneg l τ)

lemma continuous_l1DistSet {B : Set (Fin p → ℝ)} (hBne : B.Nonempty) :
    Continuous (fun l : Fin p → ℝ ↦ l1DistSet l B) := by
  rw [Metric.continuous_iff]
  intro l ε hε
  refine ⟨ε / ((p : ℝ) + 1), div_pos hε (by positivity), fun l' hl' ↦ ?_⟩
  have hdist : l1Dist l' l < ε := by
    rw [l1Dist_def]
    by_cases hp : p = 0
    · subst hp; simpa using hε
    · calc ∑ k : Fin p, |l' k - l k|
          ≤ ∑ _k : Fin p, dist l' l := Finset.sum_le_sum fun k _ ↦ by
            simpa [Real.dist_eq] using dist_le_pi_dist l' l k
        _ = (p : ℝ) * dist l' l := by simp
        _ < (p : ℝ) * (ε / ((p : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hl' (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
  have hle1 : l1DistSet l' B ≤ l1DistSet l B + l1Dist l' l := by
    have : l1DistSet l' B - l1Dist l' l ≤ l1DistSet l B :=
      (le_l1DistSet_iff hBne).mpr fun τ hτ ↦ by
        linarith [l1DistSet_le_of_mem (l := l') hτ, l1Dist_triangle l' l τ]
    linarith
  have hle2 : l1DistSet l B ≤ l1DistSet l' B + l1Dist l' l := by
    have : l1DistSet l B - l1Dist l' l ≤ l1DistSet l' B :=
      (le_l1DistSet_iff hBne).mpr fun τ hτ ↦ by
        linarith [l1DistSet_le_of_mem (l := l) hτ, l1Dist_triangle l l' τ, l1Dist_comm l l']
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Threshold $\sigma(V) := \min \{\tau_k : \tau \in V, k \in P_+(\tau)\}$ (Eq. (9)).
Returns `0` only on the degenerate case when no positive coordinates exist. -/
noncomputable def sigmaVal (V : Finset (Fin p → ℝ)) : ℝ :=
  by
    classical
    let pairs := (V ×ˢ (Finset.univ : Finset (Fin p))).filter fun q ↦ 0 < q.1 q.2
    exact if h : pairs.Nonempty then pairs.inf' h (fun q ↦ q.1 q.2) else 0

lemma sigmaVal_pos {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) : 0 < sigmaVal V := by
  classical
  let pairs := (V ×ˢ (Finset.univ : Finset (Fin p))).filter fun q ↦ 0 < q.1 q.2
  have hp_ne : pairs.Nonempty := by
    rcases hVne with ⟨τ, hτV⟩
    rcases posSupport_nonempty_of_mem_simplexSet (hV τ hτV) with ⟨k, hk⟩
    exact ⟨(τ, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hτV, Finset.mem_univ k⟩,
      mem_posSupport_iff.mp hk⟩⟩
  change 0 < if h : pairs.Nonempty then pairs.inf' h (fun q ↦ q.1 q.2) else 0
  simp only [hp_ne, ↓reduceDIte]
  rcases Finset.exists_mem_eq_inf' hp_ne (fun q ↦ q.1 q.2) with ⟨q, hq, heq⟩
  rw [heq]
  exact (Finset.mem_filter.mp hq).2

lemma sigmaVal_le_of_pos {V : Finset (Fin p → ℝ)} {τ : Fin p → ℝ} (hτ : τ ∈ V)
    {k : Fin p} (hk : 0 < τ k) : sigmaVal V ≤ τ k := by
  classical
  let pairs := (V ×ˢ (Finset.univ : Finset (Fin p))).filter fun q ↦ 0 < q.1 q.2
  have hmem : (τ, k) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hτ, Finset.mem_univ k⟩, hk⟩
  have hp_ne : pairs.Nonempty := ⟨(τ, k), hmem⟩
  change (if h : pairs.Nonempty then pairs.inf' h (fun q ↦ q.1 q.2) else 0) ≤ τ k
  simp only [hp_ne, ↓reduceDIte]
  exact Finset.inf'_le (fun q ↦ q.1 q.2) hmem

/-- Reduced index set $\Omega(V) := \{t \in T : \rho(t, \mathrm{conv} V) \ge \sigma(V)\}$
(Eq. (10), `main.tex:324`). -/
noncomputable def omegaSet (V : Finset (Fin p → ℝ)) : Set (Fin p → ℝ) :=
  {t ∈ simplexSet p | sigmaVal V ≤ l1DistSet t (convexHull ℝ (V : Set (Fin p → ℝ)))}

/-- Definitional equality for `omegaSet`. -/
lemma omegaSet_def (V : Finset (Fin p → ℝ)) :
    omegaSet V =
      {t ∈ simplexSet p |
        sigmaVal V ≤ l1DistSet t (convexHull ℝ (V : Set (Fin p → ℝ)))} := by rfl

@[simp]
lemma mem_omegaSet_iff {V : Finset (Fin p → ℝ)} {t : Fin p → ℝ} :
    t ∈ omegaSet V ↔
      t ∈ simplexSet p ∧
        sigmaVal V ≤ l1DistSet t (convexHull ℝ (V : Set (Fin p → ℝ))) := by rfl

/-- $\Omega(V)$ is compact for any nonempty finite subset $V \subseteq T$ (`main.tex:443,749`). -/
theorem isCompact_omegaSet {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty) :
    IsCompact (omegaSet V) := by
  have hconv_ne : (convexHull ℝ (V : Set (Fin p → ℝ))).Nonempty :=
    (Finset.coe_nonempty.mpr hVne).convexHull
  have hclosed : IsClosed {t : Fin p → ℝ |
      sigmaVal V ≤ l1DistSet t (convexHull ℝ (V : Set (Fin p → ℝ)))} :=
    isClosed_le continuous_const (continuous_l1DistSet hconv_ne)
  exact (isCompact_simplexSet p).inter_right hclosed

/-- $\Omega(V)$ is disjoint from $\mathrm{conv} V$ whenever $V \subseteq T$ is nonempty
(`main.tex:454`). -/
theorem omegaSet_disjoint_convexHull {V : Finset (Fin p → ℝ)} (hVne : V.Nonempty)
    (hV : ∀ τ ∈ V, τ ∈ simplexSet p) :
    Disjoint (omegaSet V) (convexHull ℝ (V : Set (Fin p → ℝ))) := by
  rw [Set.disjoint_left]
  intro t ht_om ht_conv
  have hpos := sigmaVal_pos hVne hV
  have h0 := l1DistSet_eq_zero_of_mem ht_conv
  linarith [(mem_omegaSet_iff.mp ht_om).2]

/-- Reformulated feasible set $\mathcal{X}(V)$ (Eq. (11), `main.tex:325-326`). -/
def LinearCoP.calX (P : LinearCoP n p) (V : Finset (Fin p → ℝ)) : Set (Fin n → ℝ) :=
  {x | (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ ((P.eval x).toMatrix.mulVec τ) k) ∧
       (∀ t ∈ omegaSet V, 0 ≤ quadForm (P.eval x) t)}

/-- Definitional equality for `LinearCoP.calX`. -/
lemma LinearCoP.calX_def (P : LinearCoP n p) (V : Finset (Fin p → ℝ)) :
    P.calX V =
      {x | (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ ((P.eval x).toMatrix.mulVec τ) k) ∧
           (∀ t ∈ omegaSet V, 0 ≤ quadForm (P.eval x) t)} := by rfl

@[simp]
lemma LinearCoP.mem_calX_iff (P : LinearCoP n p) {V : Finset (Fin p → ℝ)} {x : Fin n → ℝ} :
    x ∈ P.calX V ↔
      (∀ τ ∈ V, ∀ k : Fin p, 0 ≤ ((P.eval x).toMatrix.mulVec τ) k) ∧
      (∀ t ∈ omegaSet V, 0 ≤ quadForm (P.eval x) t) := by rfl

/-! ### Minimal Face $\mathbf{F}_{min}$ of $\mathcal{COP}^p$ (Section 3.1) -/

/-- The pointed cone carrier of `ProperCone.copositiveCone (Fin p)`. -/
noncomputable abbrev copositivePointedCone (p : ℕ) :
    PointedCone ℝ (Matrix.SymmFrobenius (Fin p)) :=
  (copositiveCone (Fin p)).toPointedCone

/-- The minimal face $\mathbf{F}_{min}$ of problem (1): the smallest face of $\mathcal{COP}^p$
containing $\mathcal{D} = \{\mathcal{A}(x) : x \in X\}$ (Section 3.1, `main.tex:361-365`). -/
noncomputable def LinearCoP.minimalFace (P : LinearCoP n p) :
    PointedCone.Face (copositivePointedCone p) :=
  sInf {F : PointedCone.Face (copositivePointedCone p) | P.constraintImage ⊆ (F : Set _)}

/-- Definitional equality for `LinearCoP.minimalFace`. -/
lemma LinearCoP.minimalFace_def (P : LinearCoP n p) :
    P.minimalFace =
      sInf {F : PointedCone.Face (copositivePointedCone p) |
        P.constraintImage ⊆ (F : Set _)} := by rfl

lemma LinearCoP.minimalFace_le (P : LinearCoP n p)
    {F : PointedCone.Face (copositivePointedCone p)} (hF : P.constraintImage ⊆ (F : Set _)) :
    P.minimalFace ≤ F :=
  sInf_le hF

lemma LinearCoP.mem_minimalFace_iff (P : LinearCoP n p) {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ P.minimalFace ↔
      D ∈ copositiveCone (Fin p) ∧
      ∀ F : PointedCone.Face (copositivePointedCone p),
        P.constraintImage ⊆ (F : Set _) → D ∈ F := by
  rw [LinearCoP.minimalFace_def]
  constructor
  · intro hD
    refine ⟨(PointedCone.Face.toPointedCone_le) hD, fun F hF ↦ ?_⟩
    exact (sInf_le hF : _ ≤ F) hD
  · rintro ⟨hDcop, hDall⟩
    change D ∈ copositivePointedCone p ∧
      D ∈ sInf {s : PointedCone ℝ (Matrix.SymmFrobenius (Fin p)) |
        ∃ F : PointedCone.Face (copositivePointedCone p),
          P.constraintImage ⊆ (F : Set _) ∧ F.toPointedCone = s}
    refine ⟨hDcop, Submodule.mem_sInf.mpr ?_⟩
    rintro s ⟨F, hF, rfl⟩
    exact hDall F hF

lemma LinearCoP.constraintImage_subset_minimalFace (P : LinearCoP n p) :
    P.constraintImage ⊆ (P.minimalFace : Set (Matrix.SymmFrobenius (Fin p))) := by
  rintro D ⟨x, hx, rfl⟩
  exact (P.mem_minimalFace_iff).mpr ⟨hx, fun F hF ↦ hF ⟨x, hx, rfl⟩⟩

end Papers.arxiv_2109_00080

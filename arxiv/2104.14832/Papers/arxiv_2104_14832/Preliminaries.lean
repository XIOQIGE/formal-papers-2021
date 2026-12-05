module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_14832.Defs
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Preliminaries on Strictly Quasi-Nonexpansive, Cutter, and Demiclosed Operators

This module formalizes Section 2 (``) of Touraj Nikazad and Mahdi Mirzapour,
*A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation* (`arXiv:2104.14832v1`), building on `Papers.arxiv_2104_14832.Defs`:

- **Strictly quasi-nonexpansive and paracontracting operators** (Definition 2.1) and midpoint
  inner-product characterizations (Remark 2.2).
- **Cutter operators** (Definition 2.3), composition closure of strictly quasi-nonexpansive
  operators with a common fixed point, and the 2D orthogonal projection counterexample
  `exists_isCutter_comp_not_isCutter`.
- **Separating real-line example** `nikazadExampleOp` (Example 2.4), strictly quasi-nonexpansive
  yet neither paracontracting nor a cutter.
- **Generalized relaxation, extrapolation, and relaxation stability** (Definition 2.5, Remark 2.6,
  and Lemma 2.7), including Krasnoselskii relaxation stability on $(0, 1]$.
- **Demiclosedness at zero** (Definition 2.8 and Remark 2.9), including demiclosedness of
  $T - \mathrm{Id}$ for $1$-Lipschitz maps (`lipschitzWith_one_isDemiclosedAtZero_sub_id`).
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Filter Topology
open MonotoneOperator
open scoped InnerProductSpace

/-! ### Strictly Quasi-Nonexpansive and Paracontracting Operators -/

section StrictlyQuasiNonexpansive

variable {H : Type*} [NormedAddCommGroup H]

/-- Definitional equality for `IsStrictlyQuasiNonexpansive`. -/
theorem isStrictlyQuasiNonexpansive_def (T : H → H) :
    IsStrictlyQuasiNonexpansive T = IsStrictlyQuasiNonexpansiveOn Set.univ T :=
  rfl

/-- Every strictly quasi-nonexpansive operator on a normed additive commutative group is
quasi-nonexpansive. -/
theorem IsStrictlyQuasiNonexpansive.isQuasiNonexpansive {T : H → H}
    (hT : IsStrictlyQuasiNonexpansive T) : IsQuasiNonexpansive T := by
  rw [isStrictlyQuasiNonexpansive_iff] at hT
  rw [isQuasiNonexpansive_iff]
  intro x z hz
  by_cases hx : x ∈ Function.fixedPoints T
  · rw [Function.mem_fixedPoints_iff.mp hx]
  · exact (hT x hx z hz).le

/-- The identity operator on a normed additive commutative group is strictly
quasi-nonexpansive. -/
theorem isStrictlyQuasiNonexpansive_id : IsStrictlyQuasiNonexpansive (id : H → H) := by
  rw [isStrictlyQuasiNonexpansive_iff]
  exact fun _ hx _ _ ↦ False.elim (hx rfl)

/-- Every paracontracting operator is continuous. -/
theorem IsParacontracting.continuous {T : H → H} (hT : IsParacontracting T) : Continuous T :=
  hT.1

/-- Every paracontracting operator is strictly quasi-nonexpansive. -/
theorem IsParacontracting.isStrictlyQuasiNonexpansive {T : H → H} (hT : IsParacontracting T) :
    IsStrictlyQuasiNonexpansive T :=
  hT.2

/-- Every paracontracting operator on a normed additive commutative group is paracontracting on
`Set.univ`. -/
theorem IsParacontracting.isParacontractingOn_univ {T : H → H} (hT : IsParacontracting T) :
    IsParacontractingOn Set.univ T := by
  rw [isParacontractingOn_iff, fixedPointsOn_univ]
  have hq := hT.2.isQuasiNonexpansive
  have hsq := isStrictlyQuasiNonexpansive_iff.mp hT.2
  refine ⟨fun z hz x _ ↦ ?_, fun z hz y hy ↦ ?_⟩
  · simpa only [dist_comm z, dist_eq_norm] using hq x z hz
  · simpa only [dist_comm z, dist_eq_norm] using hsq y hy.2 z hz

end StrictlyQuasiNonexpansive

/-! ### Midpoint Inner-Product Characterizations -/

section MidpointCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact squared-norm difference identity in a real inner product space:
$\|x - z\|^2 - \|T(x) - z\|^2 = 2 \langle z - \frac{1}{2}(T(x) + x), T(x) - x \rangle$. -/
theorem norm_sub_sq_sub_norm_apply_sub_sq (T : H → H) (x z : H) :
    ‖x - z‖ ^ 2 - ‖T x - z‖ ^ 2 = 2 * ⟪z - (1 / 2 : ℝ) • (T x + x), T x - x⟫_ℝ := by
  have hx : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real x z
  have hTx : ‖T x - z‖ ^ 2 = ‖T x‖ ^ 2 - 2 * ⟪T x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real (T x) z
  have hin : ⟪z - (1 / 2 : ℝ) • (T x + x), T x - x⟫_ℝ =
      (⟪z, T x⟫_ℝ - ⟪z, x⟫_ℝ) - (1 / 2 : ℝ) * (‖T x‖ ^ 2 - ‖x‖ ^ 2) := by
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (T x) x]
    ring
  rw [hx, hTx, hin, real_inner_comm x z, real_inner_comm (T x) z]
  ring

/-- Expansion of the midpoint inner product:
$\langle z - \frac{1}{2}(T(x) + x), T(x) - x \rangle =
\langle z - x, T(x) - x \rangle - \frac{1}{2} \|T(x) - x\|^2$. -/
theorem inner_sub_midpoint_eq (T : H → H) (x z : H) :
    ⟪z - (1 / 2 : ℝ) • (T x + x), T x - x⟫_ℝ =
      ⟪z - x, T x - x⟫_ℝ - (1 / 2 : ℝ) * ‖T x - x‖ ^ 2 := by
  have hsplit : z - (1 / 2 : ℝ) • (T x + x) = (z - x) - (1 / 2 : ℝ) • (T x - x) := by
    rw [smul_add, smul_sub]
    module
  rw [hsplit, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Inner-product characterization of quasi-nonexpansiveness on a real inner product space:
$T$ is quasi-nonexpansive if and only if $\langle z - \frac{1}{2}(T(x) + x), T(x) - x \rangle \ge 0$
for all $x \in H$ and $z \in \mathrm{Fix}(T)$. -/
theorem isQuasiNonexpansive_iff_inner_nonneg {T : H → H} :
    IsQuasiNonexpansive T ↔
      ∀ x, ∀ z ∈ Function.fixedPoints T, 0 ≤ ⟪z - (1 / 2 : ℝ) • (T x + x), T x - x⟫_ℝ := by
  rw [isQuasiNonexpansive_iff]
  refine forall_congr' fun x ↦ forall₂_congr fun z _ ↦ ?_
  have hsq : ‖T x - z‖ ≤ ‖x - z‖ ↔ ‖T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ by
        have habs := sq_le_sq.mp h
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs⟩
  rw [hsq, ← sub_nonneg, norm_sub_sq_sub_norm_apply_sub_sq]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of strict quasi-nonexpansiveness on a real inner product space:
$T$ is strictly quasi-nonexpansive if and only if
$\langle z - \frac{1}{2}(T(x) + x), T(x) - x \rangle > 0$ for all $x \notin \mathrm{Fix}(T)$ and
$z \in \mathrm{Fix}(T)$. -/
theorem isStrictlyQuasiNonexpansive_iff_inner_pos {T : H → H} :
    IsStrictlyQuasiNonexpansive T ↔
      ∀ x ∉ Function.fixedPoints T, ∀ z ∈ Function.fixedPoints T,
        0 < ⟪z - (1 / 2 : ℝ) • (T x + x), T x - x⟫_ℝ := by
  rw [isStrictlyQuasiNonexpansive_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun z _ ↦ ?_
  have hsq : ‖T x - z‖ < ‖x - z‖ ↔ ‖T x - z‖ ^ 2 < ‖x - z‖ ^ 2 :=
    ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg (T x - z)]) h,
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h⟩
  rw [hsq, ← sub_pos, norm_sub_sq_sub_norm_apply_sub_sq]
  constructor <;> intro h <;> linarith

end MidpointCharacterization

/-! ### Cutter Operators and Composition Closure -/

section Cutter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definitional equality for `IsCutter`. -/
theorem isCutter_def (T : H → H) :
    IsCutter T = (∀ x, ∀ z ∈ Function.fixedPoints T, ⟪z - T x, x - T x⟫_ℝ ≤ 0) :=
  MonotoneOperator.isCutter_def T

/-- An operator on a real inner product space is a cutter if and only if it is $1$-strongly
quasi-nonexpansive. -/
theorem isCutter_iff_isStronglyQuasiNonexpansive_one {T : H → H} :
    IsCutter T ↔ IsStronglyQuasiNonexpansive 1 T :=
  MonotoneOperator.isCutter_iff_isStronglyQuasiNonexpansive_one

/-- Every firmly nonexpansive operator on a real inner product space is a cutter. -/
theorem isFirmlyNonexpansive_isCutter {T : H → H} (hT : IsFirmlyNonexpansive T) : IsCutter T :=
  _root_.IsFirmlyNonexpansive.isCutter hT

/-- Every cutter operator on a real inner product space is strictly quasi-nonexpansive. -/
theorem IsCutter.isStrictlyQuasiNonexpansive {T : H → H} (hT : IsCutter T) :
    IsStrictlyQuasiNonexpansive T :=
  IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive
    (isCutter_iff_isStronglyQuasiNonexpansive_one.mp hT) zero_lt_one

/-- Every cutter operator on a real inner product space is quasi-nonexpansive. -/
theorem IsCutter.isQuasiNonexpansive {T : H → H} (hT : IsCutter T) :
    IsQuasiNonexpansive T :=
  MonotoneOperator.IsCutter.isQuasiNonexpansive hT

/-- The identity operator on a real inner product space is a cutter. -/
theorem isCutter_id : IsCutter (id : H → H) :=
  MonotoneOperator.isCutter_id

end Cutter

section CompositionClosure

variable {H : Type*} [NormedAddCommGroup H]

/-- If $T_1$ is strictly quasi-nonexpansive, $T_2$ is quasi-nonexpansive, and
$\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$ is nonempty, then
$\mathrm{Fix}(T_2 \circ T_1) = \mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$. -/
theorem fixedPoints_comp_of_isStrictlyQuasiNonexpansive {T₂ T₁ : H → H}
    (hT₂ : IsQuasiNonexpansive T₂) (hT₁ : IsStrictlyQuasiNonexpansive T₁)
    (hne : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    Function.fixedPoints (T₂ ∘ T₁) = Function.fixedPoints T₁ ∩ Function.fixedPoints T₂ := by
  ext x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨z, hz₁, hz₂⟩ := hne
    have hcomp : T₂ (T₁ x) = x := Function.mem_fixedPoints_iff.mp hx
    have hx₁ : x ∈ Function.fixedPoints T₁ := by
      by_contra hnot
      have h1 : ‖T₁ x - z‖ < ‖x - z‖ := isStrictlyQuasiNonexpansive_iff.mp hT₁ x hnot z hz₁
      have h2 : ‖T₂ (T₁ x) - z‖ ≤ ‖T₁ x - z‖ := hT₂ (T₁ x) z hz₂
      rw [hcomp] at h2
      exact absurd (h2.trans_lt h1) (lt_irrefl _)
    rw [Function.mem_fixedPoints_iff.mp hx₁] at hcomp
    exact ⟨hx₁, Function.mem_fixedPoints_iff.mpr hcomp⟩
  · rintro ⟨hx₁, hx₂⟩
    rw [Function.mem_fixedPoints_iff, Function.comp_apply, Function.mem_fixedPoints_iff.mp hx₁,
      Function.mem_fixedPoints_iff.mp hx₂]

/-- The composition $T_2 \circ T_1$ of two strictly quasi-nonexpansive operators with a nonempty
common fixed-point set $\mathrm{Fix}(T_1) \cap \mathrm{Fix}(T_2)$ is strictly
quasi-nonexpansive. -/
theorem IsStrictlyQuasiNonexpansive.comp {T₂ T₁ : H → H}
    (hT₂ : IsStrictlyQuasiNonexpansive T₂) (hT₁ : IsStrictlyQuasiNonexpansive T₁)
    (hne : (Function.fixedPoints T₁ ∩ Function.fixedPoints T₂).Nonempty) :
    IsStrictlyQuasiNonexpansive (T₂ ∘ T₁) := by
  rw [isStrictlyQuasiNonexpansive_iff]
  intro x hx z hz
  rw [fixedPoints_comp_of_isStrictlyQuasiNonexpansive hT₂.isQuasiNonexpansive hT₁ hne] at hx hz
  rcases hz with ⟨hz₁, hz₂⟩
  by_cases hx₁ : x ∈ Function.fixedPoints T₁
  · have hx₂ : x ∉ Function.fixedPoints T₂ := fun h ↦ hx ⟨hx₁, h⟩
    rw [Function.comp_apply, Function.mem_fixedPoints_iff.mp hx₁]
    exact isStrictlyQuasiNonexpansive_iff.mp hT₂ x hx₂ z hz₂
  · have h1 : ‖T₁ x - z‖ < ‖x - z‖ := isStrictlyQuasiNonexpansive_iff.mp hT₁ x hx₁ z hz₁
    have h2 : ‖T₂ (T₁ x) - z‖ ≤ ‖T₁ x - z‖ := hT₂.isQuasiNonexpansive (T₁ x) z hz₂
    exact h2.trans_lt h1

end CompositionClosure

section CutterCounterexample

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The class of cutter operators is not closed under composition, even for two orthogonal
projections onto lines through the origin in $\mathbb{R}^2$. -/
theorem exists_isCutter_comp_not_isCutter :
    ∃ P₁ P₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (Function.fixedPoints P₁ ∩ Function.fixedPoints P₂).Nonempty ∧
        IsCutter P₁ ∧ IsCutter P₂ ∧ ¬ IsCutter (P₁ ∘ P₂) := by
  let P₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 0]
  let P₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ ((2 * x.ofLp 0 + x.ofLp 1) / 5) • WithLp.toLp 2 ![2, 1]
  have hP₁0 : P₁ 0 = 0 := by
    ext i
    fin_cases i <;> simp [P₁]
  have hP₂0 : P₂ 0 = 0 := by
    ext i
    fin_cases i <;> simp [P₂]
  have hP₁ : IsCutter P₁ := by
    rw [isCutter_iff]
    intro x z hz
    have hz1 : z.ofLp 1 = 0 := by
      have hz_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
        (Function.mem_fixedPoints_iff.mp hz)
      simpa [P₁] using hz_eq.symm
    rw [inner_fin2]
    change (x.ofLp 0 - x.ofLp 0) * (z.ofLp 0 - x.ofLp 0) + (x.ofLp 1 - 0) * (z.ofLp 1 - 0) ≤ 0
    rw [hz1]
    ring_nf
    exact le_rfl
  have hP₂ : IsCutter P₂ := by
    rw [isCutter_iff]
    intro x z hz
    have hz_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1)
      (Function.mem_fixedPoints_iff.mp hz)
    have hz1 : z.ofLp 1 = (2 * z.ofLp 0 + z.ofLp 1) / 5 := by
      simpa [P₂] using hz_eq.symm
    have hz0 : z.ofLp 0 = 2 * z.ofLp 1 := by linarith
    rw [inner_fin2]
    change (x.ofLp 0 - ((2 * x.ofLp 0 + x.ofLp 1) / 5) * 2) *
        (z.ofLp 0 - ((2 * x.ofLp 0 + x.ofLp 1) / 5) * 2) +
      (x.ofLp 1 - ((2 * x.ofLp 0 + x.ofLp 1) / 5) * 1) *
        (z.ofLp 1 - ((2 * x.ofLp 0 + x.ofLp 1) / 5) * 1) ≤ 0
    rw [hz0]
    ring_nf
    exact le_rfl
  refine ⟨P₁, P₂, ⟨0, hP₁0, hP₂0⟩, hP₁, hP₂, ?_⟩
  rw [isCutter_iff]
  intro hcomp
  have hineq := hcomp (WithLp.toLp 2 ![1, 3]) 0
    (by simp [Function.IsFixedPt, hP₁0, hP₂0])
  rw [inner_fin2] at hineq
  simp [P₁, P₂] at hineq
  norm_num at hineq

end CutterCounterexample

/-! ### Discontinuous Real-Line Separating Example -/

section NikazadExample

/-- Piecewise linear map $T : \mathbb{R} \to \mathbb{R}$ taking $-\frac{1}{2} x$ on $\mathbb{Q}$
and $-\frac{1}{3} x$ on $\mathbb{R} \setminus \mathbb{Q}$. -/
noncomputable def nikazadExampleOp (x : ℝ) : ℝ := by
  classical exact if x ∈ Set.range ((↑) : ℚ → ℝ) then -(1 / 2 : ℝ) * x else -(1 / 3 : ℝ) * x

/-- Definitional equality for `nikazadExampleOp`. -/
theorem nikazadExampleOp_def (x : ℝ) :
    nikazadExampleOp x =
      by classical exact if x ∈ Set.range ((↑) : ℚ → ℝ) then -(1 / 2 : ℝ) * x
        else -(1 / 3 : ℝ) * x :=
  rfl

/-- On rational inputs $q \in \mathbb{Q}$, `nikazadExampleOp q = -(1 / 2) * q`. -/
@[simp]
theorem nikazadExampleOp_rat (q : ℚ) :
    nikazadExampleOp (q : ℝ) = -(1 / 2 : ℝ) * (q : ℝ) := by
  rw [nikazadExampleOp_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (Set.mem_range_self q))

/-- On irrational inputs $x \notin \mathbb{Q}$, `nikazadExampleOp x = -(1 / 3) * x`. -/
@[simp]
theorem nikazadExampleOp_of_irrational {x : ℝ} (hx : Irrational x) :
    nikazadExampleOp x = -(1 / 3 : ℝ) * x := by
  rw [nikazadExampleOp_def]
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- The fixed-point set of `nikazadExampleOp` is `{0}`. -/
theorem fixedPoints_nikazadExampleOp : Function.fixedPoints nikazadExampleOp = {0} := by
  ext x
  simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff, nikazadExampleOp_def]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- The fixed-point set of `nikazadExampleOp` is nonempty. -/
theorem nonempty_fixedPoints_nikazadExampleOp :
    (Function.fixedPoints nikazadExampleOp).Nonempty :=
  ⟨0, by rw [fixedPoints_nikazadExampleOp]; rfl⟩

/-- `nikazadExampleOp` is discontinuous at $1$. -/
theorem not_continuousAt_nikazadExampleOp_one : ¬ ContinuousAt nikazadExampleOp 1 := by
  intro hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 12) (by norm_num)
  obtain ⟨y, hy_irr, hy_gt, hy_lt⟩ :=
    exists_irrational_btwn (lt_min (by linarith : (1 : ℝ) < 1 + δ) (by norm_num : (1 : ℝ) < 5 / 4))
  have hy_dist : dist y 1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
    linarith [min_le_left (1 + δ) (5 / 4)]
  have hval := hball hy_dist
  have h1 : nikazadExampleOp 1 = -(1 / 2 : ℝ) := by
    simpa using nikazadExampleOp_rat 1
  rw [nikazadExampleOp_of_irrational hy_irr, h1, Real.dist_eq] at hval
  have hy_lt' : y < 5 / 4 := hy_lt.trans_le (min_le_right _ _)
  linarith [abs_lt.mp hval]

/-- `nikazadExampleOp` is not continuous on $\mathbb{R}$. -/
theorem not_continuous_nikazadExampleOp : ¬ Continuous nikazadExampleOp :=
  fun h ↦ not_continuousAt_nikazadExampleOp_one h.continuousAt

/-- `nikazadExampleOp` is not paracontracting. -/
theorem not_isParacontracting_nikazadExampleOp : ¬ IsParacontracting nikazadExampleOp :=
  fun h ↦ not_continuous_nikazadExampleOp h.continuous

/-- Cutter-test inner product of `nikazadExampleOp` at $x = 1$ and $z = 0$, equal to $3 / 4 > 0$.
-/
theorem inner_nikazadExampleOp_one :
    ⟪(1 : ℝ) - nikazadExampleOp 1, (0 : ℝ) - nikazadExampleOp 1⟫_ℝ = 3 / 4 := by
  have h1 : nikazadExampleOp 1 = -(1 / 2 : ℝ) := by
    simpa using nikazadExampleOp_rat 1
  rw [h1]
  norm_num [RCLike.inner_apply]

/-- Disproof of the typographical identity $\langle 1 - T(1), 0 - T(1) \rangle = 1/4$ in
`Published_jnca.tex`, lines 217–218 (`arXiv:2104.14832v1`): the actual inner product is
$3/4 \ne 1/4$. -/
theorem inner_nikazadExampleOp_one_ne_quarter :
    ⟪(1 : ℝ) - nikazadExampleOp 1, (0 : ℝ) - nikazadExampleOp 1⟫_ℝ ≠ 1 / 4 := by
  rw [inner_nikazadExampleOp_one]
  norm_num

/-- `nikazadExampleOp` is not a cutter, as witnessed at $x = 1$ and $z = 0$. -/
theorem not_isCutter_nikazadExampleOp : ¬ IsCutter nikazadExampleOp := by
  rw [isCutter_iff]
  intro hcut
  have hineq := hcut 1 0 (by rw [fixedPoints_nikazadExampleOp]; rfl)
  linarith [inner_nikazadExampleOp_one]

/-- Exact midpoint inner product of `nikazadExampleOp` at a rational point $q \in \mathbb{Q}$. -/
theorem inner_nikazadExampleOp_rat (q : ℚ) :
    ⟪(0 : ℝ) - (1 / 2 : ℝ) • (nikazadExampleOp q + q), nikazadExampleOp q - q⟫_ℝ =
      (3 / 8 : ℝ) * (q : ℝ) ^ 2 := by
  rw [nikazadExampleOp_rat]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- Exact midpoint inner product of `nikazadExampleOp` at an irrational point
$x \notin \mathbb{Q}$. -/
theorem inner_nikazadExampleOp_of_irrational {x : ℝ} (hx : Irrational x) :
    ⟪(0 : ℝ) - (1 / 2 : ℝ) • (nikazadExampleOp x + x), nikazadExampleOp x - x⟫_ℝ =
      (4 / 9 : ℝ) * x ^ 2 := by
  rw [nikazadExampleOp_of_irrational hx]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- `nikazadExampleOp` is strictly quasi-nonexpansive on $\mathbb{R}$. -/
theorem isStrictlyQuasiNonexpansive_nikazadExampleOp :
    IsStrictlyQuasiNonexpansive nikazadExampleOp := by
  classical
  rw [isStrictlyQuasiNonexpansive_iff_inner_pos]
  intro x hx z hz
  rw [fixedPoints_nikazadExampleOp, Set.mem_singleton_iff] at hx hz
  subst hz
  by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨q, rfl⟩ := hq
    rw [inner_nikazadExampleOp_rat]
    positivity
  · rw [inner_nikazadExampleOp_of_irrational hq]
    positivity

end NikazadExample

/-! ### Generalized Relaxation, Extrapolation, and Averaged Relaxation -/

section GeneralizedRelaxation

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- At $\lambda = 0$, the generalized relaxation reduces to the identity operator. -/
@[simp]
theorem genRelax_zero (σ : H → ℝ) (T : H → H) : genRelax σ 0 T = id :=
  funext fun x ↦ by simp

/-- For constant unit step-size function $\sigma \equiv 1$, `genRelax (fun _ ↦ 1) lam T` coincides
with `krasnoselskiiAvg lam T`. -/
theorem genRelax_const_one_eq_krasnoselskiiAvg (lam : ℝ) (T : H → H) :
    genRelax (fun _ ↦ 1) lam T = krasnoselskiiAvg lam T :=
  funext fun x ↦ by simp only [genRelax_apply, krasnoselskiiAvg_apply, mul_one]; module

/-- Representation of $T_{\sigma, \lambda}$ as relaxation of $T_{\sigma, 1}$:
$T_{\sigma, \lambda}(x) = x + \lambda (T_{\sigma, 1}(x) - x)$. -/
theorem genRelax_eq_add_smul_genRelax_one (σ : H → ℝ) (lam : ℝ) (T : H → H) (x : H) :
    genRelax σ lam T x = x + lam • (genRelax σ 1 T x - x) := by
  simp only [genRelax_apply, one_mul, add_sub_cancel_left, smul_smul]

/-- Displacement formula $T_{\sigma, \lambda}(x) - x = (\lambda \sigma(x)) (T(x) - x)$. -/
theorem genRelax_sub_self (σ : H → ℝ) (lam : ℝ) (T : H → H) (x : H) :
    genRelax σ lam T x - x = (lam * σ x) • (T x - x) := by
  simp only [genRelax_apply, add_sub_cancel_left]

/-- Pointwise fixed-point equivalence for `genRelax` when $\sigma(x) > 0$ and $\lambda \ne 0$. -/
theorem isFixedPt_genRelax_iff {σ : H → ℝ} (hσ : ∀ x, 0 < σ x) {lam : ℝ} (hlam : lam ≠ 0)
    {T : H → H} {x : H} :
    Function.IsFixedPt (genRelax σ lam T) x ↔ Function.IsFixedPt T x := by
  have hcoeff : lam * σ x ≠ 0 := mul_ne_zero hlam (hσ x).ne'
  rw [Function.IsFixedPt, Function.IsFixedPt, ← sub_eq_zero, genRelax_sub_self, smul_eq_zero]
  simp [hcoeff, sub_eq_zero]

/-- Fixed-point set invariance for `genRelax`: when $\sigma(x) > 0$ everywhere and $\lambda \ne 0$,
$\mathrm{Fix}(T_{\sigma, \lambda}) = \mathrm{Fix}(T)$. -/
theorem fixedPoints_genRelax {σ : H → ℝ} (hσ : ∀ x, 0 < σ x) {lam : ℝ} (hlam : lam ≠ 0)
    (T : H → H) :
    Function.fixedPoints (genRelax σ lam T) = Function.fixedPoints T :=
  Set.ext fun _ ↦ isFixedPt_genRelax_iff hσ hlam

end GeneralizedRelaxation

section CutterRelaxation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Relaxing a cutter operator $T$ with $\lambda \in (0, 2)$ yields a
$\frac{2 - \lambda}{\lambda}$-strongly quasi-nonexpansive operator. -/
theorem IsCutter.isStronglyQuasiNonexpansive_krasnoselskiiAvg {T : H → H} (hT : IsCutter T)
    {lam : ℝ} (h0 : 0 < lam) (h2 : lam < 2) :
    IsStronglyQuasiNonexpansive ((2 - lam) / lam) (krasnoselskiiAvg lam T) := by
  have hsqne : IsStronglyQuasiNonexpansive 1 T :=
    isCutter_iff_isStronglyQuasiNonexpansive_one.mp hT
  intro x z hz
  rw [fixedPoints_krasnoselskiiAvg h0.ne'] at hz
  have hT_ineq : ‖T x - z‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    simpa only [one_mul] using hsqne x z hz
  have havg_sq := norm_krasnoselskiiAvg_sub_fixedPt_sq lam x (Function.mem_fixedPoints_iff.mp hz)
  have hres_sq : ‖x - krasnoselskiiAvg lam T x‖ ^ 2 = lam ^ 2 * ‖x - T x‖ ^ 2 := by
    rw [norm_sub_rev, krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg h0.le, mul_pow,
      norm_sub_rev (T x) x]
  have hwt : (2 - lam) / lam * ‖x - krasnoselskiiAvg lam T x‖ ^ 2 =
      lam * (2 - lam) * ‖x - T x‖ ^ 2 := by
    rw [hres_sq]
    field_simp [h0.ne']
  rw [havg_sq, hwt]
  have hmul : lam * (‖T x - z‖ ^ 2 + ‖x - T x‖ ^ 2) ≤ lam * ‖x - z‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hT_ineq h0.le
  linarith

/-- Every strictly relaxed cutter operator $T_\lambda = (1 - \lambda)\mathrm{Id} + \lambda T$
with $\lambda \in (0, 2)$ on a real inner product space is strictly quasi-nonexpansive. -/
theorem IsCutter.isStrictlyQuasiNonexpansive_krasnoselskiiAvg {T : H → H} (hT : IsCutter T)
    {lam : ℝ} (h0 : 0 < lam) (h2 : lam < 2) :
    IsStrictlyQuasiNonexpansive (_root_.krasnoselskiiAvg lam T) :=
  IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive
    (hT.isStronglyQuasiNonexpansive_krasnoselskiiAvg h0 h2) (div_pos (sub_pos.mpr h2) h0)

/-- Every Krasnoselskii average $T_\lambda$ ($\lambda \in [0, 1]$) of a cutter operator $T$ is a
cutter. -/
theorem IsCutter.krasnoselskiiAvg {T : H → H} (hT : IsCutter T) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) :
    IsCutter (_root_.krasnoselskiiAvg lam T) := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · rw [krasnoselskiiAvg_zero]
    exact isCutter_id
  · have hsqne := hT.isStronglyQuasiNonexpansive_krasnoselskiiAvg hpos (by linarith)
    have hge : 1 ≤ (2 - lam) / lam := by
      rw [le_div_iff₀ hpos]
      linarith
    exact isCutter_iff_isStronglyQuasiNonexpansive_one.mpr (hsqne.mono hge)

end CutterRelaxation

section AveragingStrictQuasiNonexpansive

/-- Exact midpoint inner-product identity for the Krasnoselskii average $T_\alpha$:
$\langle z - \frac{1}{2}(T_\alpha(x) + x), T_\alpha(x) - x \rangle =
\alpha \langle z - \frac{1}{2}(T(x) + x), T(x) - x \rangle +
\frac{1}{2} \alpha (1 - \alpha) \|T(x) - x\|^2$. -/
theorem inner_krasnoselskiiAvg_sub_midpoint_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H → H) (α : ℝ) (x z : H) :
    ⟪z - (1 / 2 : ℝ) • (krasnoselskiiAvg α T x + x), krasnoselskiiAvg α T x - x⟫_ℝ =
      α * ⟪z - (1 / 2 : ℝ) • (T x + x), T x - x⟫_ℝ +
        (1 / 2 : ℝ) * α * (1 - α) * ‖T x - x‖ ^ 2 := by
  rw [inner_sub_midpoint_eq (krasnoselskiiAvg α T) x z,
    inner_sub_midpoint_eq T x z, krasnoselskiiAvg_sub_self, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- If $T$ is strictly quasi-nonexpansive on a normed real vector space and $\alpha \in (0, 1]$,
then its Krasnoselskii average $T_\alpha$ is strictly quasi-nonexpansive. -/
theorem IsStrictlyQuasiNonexpansive.krasnoselskiiAvg {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {T : H → H} (hT : IsStrictlyQuasiNonexpansive T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    IsStrictlyQuasiNonexpansive (_root_.krasnoselskiiAvg α T) := by
  rw [isStrictlyQuasiNonexpansive_iff] at hT ⊢
  intro x hx z hz
  rw [fixedPoints_krasnoselskiiAvg hα0.ne'] at hx hz
  have hlt : ‖T x - z‖ < ‖x - z‖ := hT x hx z hz
  have hsub : _root_.krasnoselskiiAvg α T x - z = (1 - α) • (x - z) + α • (T x - z) := by
    rw [krasnoselskiiAvg_apply]
    module
  have htri : ‖_root_.krasnoselskiiAvg α T x - z‖ ≤
      (1 - α) * ‖x - z‖ + α * ‖T x - z‖ := by
    rw [hsub]
    calc ‖(1 - α) • (x - z) + α • (T x - z)‖
        ≤ ‖(1 - α) • (x - z)‖ + ‖α • (T x - z)‖ := norm_add_le _ _
      _ = (1 - α) * ‖x - z‖ + α * ‖T x - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
            Real.norm_of_nonneg hα0.le]
  nlinarith

/-- If $T$ is strictly quasi-nonexpansive on a normed real vector space and $\alpha \in (0, 1]$,
then `genRelax (fun _ ↦ 1) α T` is strictly quasi-nonexpansive. -/
theorem IsStrictlyQuasiNonexpansive.genRelax_const_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {T : H → H} (hT : IsStrictlyQuasiNonexpansive T) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    IsStrictlyQuasiNonexpansive (genRelax (fun _ ↦ 1) α T) := by
  rw [genRelax_const_one_eq_krasnoselskiiAvg]
  exact hT.krasnoselskiiAvg hα0 hα1

end AveragingStrictQuasiNonexpansive

/-! ### Operators Demiclosed at Zero -/

section DemiclosedAtZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Definitional equality for `IsDemiclosedAtZero`. -/
theorem isDemiclosedAtZero_def (T : H → H) :
    IsDemiclosedAtZero T =
      MonotoneOperator.IsWeaklyDemiclosedAtZero (fun x ↦ x - T x) :=
  rfl

/-- $T - \mathrm{Id}$ is demiclosed at $0$ if and only if $T$ is weakly demiclosed at zero. -/
theorem isDemiclosedAtZero_sub_id_iff {T : H → H} :
    IsDemiclosedAtZero (fun x ↦ T x - x) ↔ IsWeaklyDemiclosedAtZero T := by
  simp only [isWeaklyDemiclosedAtZero_iff, Function.mem_fixedPoints_iff, sub_sub_cancel]
  refine forall₂_congr fun x y ↦ forall_congr' fun _ ↦ ?_
  have htend : Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    constructor <;> intro h <;> simpa only [neg_sub, neg_zero] using h.neg
  have hy : y - (T y - y) = y ↔ T y = y := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, sub_zero]⟩
    rw [sub_sub_eq_add_sub, add_sub_assoc] at h
    exact (sub_eq_zero.mp (add_left_cancel (h.trans (add_zero y).symm))).symm
  rw [htend, hy]

/-- $\mathrm{Id} - T$ is demiclosed at $0$ if and only if $T$ is weakly demiclosed at zero. -/
theorem isDemiclosedAtZero_id_sub_iff {T : H → H} :
    IsDemiclosedAtZero (fun x ↦ x - T x) ↔ IsWeaklyDemiclosedAtZero T := by
  simp only [isWeaklyDemiclosedAtZero_iff, sub_sub_cancel]

/-- For every nonexpansive ($1$-Lipschitz) operator $T : H \to H$ on a real inner product space,
$T - \mathrm{Id}$ is demiclosed at $0$. -/
theorem lipschitzWith_one_isDemiclosedAtZero_sub_id {T : H → H} (hT : LipschitzWith 1 T) :
    IsDemiclosedAtZero (fun x ↦ T x - x) :=
  isDemiclosedAtZero_sub_id_iff.mpr hT.isWeaklyDemiclosedAtZero

end DemiclosedAtZero

end Papers.arxiv_2104_14832

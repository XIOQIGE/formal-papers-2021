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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic

/-!
# Core Definitions and Assumptions for Mildly Overparameterized Neural Networks

Canonical definitions and assumptions from Sections 2, 3, and 6 of *Achieving Small Test Error in
Mildly Overparameterized Neural Networks* (`arXiv:2104.11895v1`), formalized on
`EuclideanSpace ℝ (Fin d)` and `TauCeti.Probability.uniformSphereMeasure`.

## Main declarations

- `Papers.arxiv_2104_11895.maskProd`, `Papers.arxiv_2104_11895.relu`: Hadamard mask product
  $x \odot \phi$ and $\text{ReLU}(z) = \max(z, 0)$.
- `Papers.arxiv_2104_11895.IsPeriodicMaskSeries`, `Papers.arxiv_2104_11895.fnnMasks`,
  `Papers.arxiv_2104_11895.cnnMasks`: periodic binary mask series for FNNs and CNNs.
- `Papers.arxiv_2104_11895.NetParams`, `Papers.arxiv_2104_11895.reluNet`,
  `Papers.arxiv_2104_11895.empiricalLoss`, `Papers.arxiv_2104_11895.balancedEmpiricalLoss`,
  `Papers.arxiv_2104_11895.trainingError`, `Papers.arxiv_2104_11895.testError`,
  `Papers.arxiv_2104_11895.teacherClass`: network, regularized empirical loss, errors, and
  $\mathcal{H}_{\bm{\phi}}$.
- `Papers.arxiv_2104_11895.LossAssumptions`, `Papers.arxiv_2104_11895.DatasetAssumptions`,
  `Papers.arxiv_2104_11895.DataDistributionAssumptions`,
  `Papers.arxiv_2104_11895.TelgarskyAssumptions`: paper assumptions (with tacit `0 ≤ ℓ z` and
  `0 < deriv ℓ 0` made explicit on `LossAssumptions`) and intended-domain non-vacuity witnesses.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators
open MeasureTheory Metric Set Filter Topology TauCeti.Probability

namespace Papers.arxiv_2104_11895

/-- Real sign taking `-1`, `0`, or `1` as used in Section 2 and Appendices C–H. -/
@[expose, nolint defsWithUnderscore] def sgn (r : ℝ) : ℝ :=
  if r > 0 then 1 else if r < 0 then -1 else 0

lemma sgn_def (r : ℝ) : sgn r = if r > 0 then 1 else if r < 0 then -1 else 0 := by rw [sgn]

@[simp] lemma sgn_zero : sgn 0 = 0 := by simp [sgn]

@[simp] lemma sgn_pos {r : ℝ} (hr : 0 < r) : sgn r = 1 := by simp [sgn, hr]

@[simp] lemma sgn_neg {r : ℝ} (hr : r < 0) : sgn r = -1 := by
  simp [sgn, hr, not_lt.mpr hr.le]

lemma sgn_mul_abs (r : ℝ) : sgn r * |r| = r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · simp [sgn_neg h, abs_of_neg h]
  · simp
  · simp [sgn_pos h, abs_of_pos h]

lemma sgn_sq_eq_one {r : ℝ} (hr : r ≠ 0) : sgn r ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hr with h | h <;> simp [sgn, h, not_lt.mpr h.le]

/-- Rectified Linear Unit `(z)_+ = max z 0`. -/
@[expose, nolint defsWithUnderscore] def relu (z : ℝ) : ℝ := max z 0

lemma relu_def (z : ℝ) : relu z = max z 0 := by rw [relu]

@[simp] lemma relu_zero : relu 0 = 0 := by simp [relu]

@[simp] lemma relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0

lemma relu_eq_self_of_nonneg {z : ℝ} (hz : 0 ≤ z) : relu z = z := max_eq_left hz

lemma relu_eq_zero_of_nonpos {z : ℝ} (hz : z ≤ 0) : relu z = 0 := max_eq_right hz

lemma relu_le_abs (z : ℝ) : relu z ≤ |z| := max_le (le_abs_self z) (abs_nonneg z)

lemma abs_relu_sub_relu_le (x y : ℝ) : |relu x - relu y| ≤ |x - y| := by
  rw [relu, relu]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy, le_abs]
    right; linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx, le_abs]
    left; linarith
  · rw [max_eq_left hx, max_eq_left hy]

lemma relu_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℝ) : relu (c * z) = c * relu z := by
  rw [relu, relu]
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hz)]
  · rw [max_eq_left hz, max_eq_left (mul_nonneg hc hz)]

lemma relu_mul_eq_abs_mul (a z : ℝ) : relu (a * z) = |a| * relu (sgn a * z) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [abs_of_neg h, sgn_neg h, neg_one_mul, ← relu_mul_nonneg (neg_pos.mpr h).le]
    ring_nf
  · simp
  · rw [abs_of_pos h, sgn_pos h, one_mul, relu_mul_nonneg h.le]

lemma mul_relu_mul_eq_mul_abs (a z : ℝ) :
    a * relu (a * z) = sgn a * |a| * |a| * relu (sgn a * z) := by
  rw [relu_mul_eq_abs_mul]
  nth_rw 1 [← sgn_mul_abs a]
  ring

/-- Binary classification sign convention returning `-1`, `0`, or `1` (`sgn(z)` in Section 2).
Any point with `f(x_i) = 0` disagrees with `y_i ∈ {-1, 1}` so `0 ≤ -(y_i * f(x_i))`. -/
@[expose, nolint defsWithUnderscore] def classSign (z : ℝ) : ℝ := sgn z

lemma classSign_def (z : ℝ) : classSign z = sgn z := by rw [classSign]

lemma neg_mul_nonneg_of_ne_classSign {y z : ℝ} (hy : y = 1 ∨ y = -1) (h : y ≠ classSign z) :
    0 ≤ -(y * z) := by
  rw [classSign, sgn_def] at h
  rcases hy with rfl | rfl
  · by_cases hz : 0 < z
    · simp [hz] at h
    · exact neg_nonneg.mpr (by linarith [not_lt.mp hz])
  · by_cases hz : z < 0
    · by_cases hz' : 0 < z
      · linarith
      · simp [hz, hz'] at h
    · exact neg_nonneg.mpr (by nlinarith [not_lt.mp hz])

/-- Hadamard product `x ⊙ φ` of an input vector `x : EuclideanSpace ℝ (Fin d)` and a binary
mask vector `φ : Fin d → ℝ` (with entries in `{0, 1}`). -/
@[expose, nolint defsWithUnderscore]
def maskProd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (φ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ x k * φ k)

lemma maskProd_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (φ : Fin d → ℝ) :
    maskProd x φ = WithLp.toLp 2 (fun k ↦ x k * φ k) := by rw [maskProd]

@[simp] lemma maskProd_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (φ : Fin d → ℝ) (k : Fin d) :
    maskProd x φ k = x k * φ k := by rw [maskProd_def]

@[simp] lemma maskProd_ones {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    maskProd x (fun _ ↦ 1) = x := by
  ext k; simp

lemma norm_maskProd_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (φ : Fin d → ℝ)
    (hφ : ∀ k, φ k = 0 ∨ φ k = 1) : ‖maskProd x φ‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [maskProd_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rcases hφ k with h0 | h1
  · simp [h0, sq_nonneg]
  · simp [h1]

/-- Periodic binary mask series with `d - r + 1` unique templates and filter size at most `r`.
Matches Section 2 (`FNN` when `r = d`, `CNN` when `1 ≤ r ≤ d`). -/
structure IsPeriodicMaskSeries (d r : ℕ) (φ : ℕ → Fin d → ℝ) : Prop where
  hr_pos : 1 ≤ r
  hr_le : r ≤ d
  binary : ∀ j k, φ j k = 0 ∨ φ j k = 1
  periodic : ∀ j, φ (j + (d - r + 1)) = φ j
  support_card_le : ∀ s : Fin (d - r + 1),
    (Finset.univ.filter fun k : Fin d ↦ φ s.1 k = 1).card ≤ r

lemma isPeriodicMaskSeries_period_pos {d r : ℕ} {φ : ℕ → Fin d → ℝ}
    (_h : IsPeriodicMaskSeries d r φ) : 0 < d - r + 1 := Nat.succ_pos _

lemma isPeriodicMaskSeries_mod {d r : ℕ} {φ : ℕ → Fin d → ℝ}
    (h : IsPeriodicMaskSeries d r φ) (j : ℕ) :
    φ j = φ (j % (d - r + 1)) := by
  set p := d - r + 1
  conv_lhs => rw [← Nat.div_add_mod j p]
  have hstep : ∀ q a, φ (p * q + a) = φ a := by
    intro q a
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_assoc, add_comm p a, ← add_assoc, h.periodic, ih]
  exact hstep (j / p) (j % p)

/-- Fully connected network mask series `φ_k = 1_d` (`r = d`, period `1`). -/
@[expose, nolint defsWithUnderscore] def fnnMasks (d : ℕ) : ℕ → Fin d → ℝ := fun _ _ ↦ 1

@[simp] lemma fnnMasks_apply (d j : ℕ) (k : Fin d) : fnnMasks d j k = 1 := by rw [fnnMasks]

lemma isPeriodicMaskSeries_fnnMasks {d : ℕ} (hd : 1 ≤ d) :
    IsPeriodicMaskSeries d d (fnnMasks d) where
  hr_pos := hd
  hr_le := le_rfl
  binary := fun _ _ ↦ Or.inr rfl
  periodic := fun _ ↦ rfl
  support_card_le := fun _ ↦ by
    simp [fnnMasks]

/-- Convolutional network mask series of filter size `r` (`1 ≤ r ≤ d`), period `d - r + 1`. -/
@[expose, nolint defsWithUnderscore] def cnnMasks (d r : ℕ) : ℕ → Fin d → ℝ := fun j k ↦
  let s := j % (d - r + 1)
  if s ≤ k.1 ∧ k.1 ≤ s + r - 1 then 1 else 0

lemma isPeriodicMaskSeries_cnnMasks {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    IsPeriodicMaskSeries d r (cnnMasks d r) where
  hr_pos := hr1
  hr_le := hrd
  binary := fun j k ↦ by dsimp [cnnMasks]; split_ifs <;> simp
  periodic := fun j ↦ by
    ext k
    simp [cnnMasks, Nat.add_mod_right]
  support_card_le := fun s ↦ by
    have hsub : (Finset.univ.filter fun k : Fin d ↦ cnnMasks d r s.1 k = 1).card ≤
        (Finset.Icc s.1 (s.1 + r - 1)).card := by
      refine Finset.card_le_card_of_injOn (fun k : Fin d ↦ k.1) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have h' : (if s.1 % (d - r + 1) ≤ k.1 ∧ k.1 ≤ s.1 % (d - r + 1) + r - 1
            then (1 : ℝ) else 0) = 1 := hk
        rw [Nat.mod_eq_of_lt s.2] at h'
        split_ifs at h' with h
        · exact Finset.mem_Icc.mpr h
        · norm_num at h'
      · intro k₁ _ k₂ _ hk
        exact Fin.ext hk
    refine hsub.trans ?_
    rw [Nat.card_Icc]
    omega

/-- Two-layer ReLU neural network parameters `θ = (a, w)` with `m` neurons in dimension `d`. -/
@[ext] structure NetParams (d m : ℕ) where
  /-- Outer-layer scalar weights `a = (a_1, ..., a_m) ∈ ℝ^m`. -/
  a : Fin m → ℝ
  /-- Hidden-layer weight vectors `w = (w_1, ..., w_m) ∈ (ℝ^d)^m`. -/
  w : Fin m → EuclideanSpace ℝ (Fin d)

attribute [nolint defsWithUnderscore] NetParams.a NetParams.w

@[nolint defsWithUnderscore]
instance {d m : ℕ} : Add (NetParams d m) where
  add θ₁ θ₂ := ⟨θ₁.a + θ₂.a, θ₁.w + θ₂.w⟩

@[nolint defsWithUnderscore]
instance {d m : ℕ} : Sub (NetParams d m) where
  sub θ₁ θ₂ := ⟨θ₁.a - θ₂.a, θ₁.w - θ₂.w⟩

@[nolint defsWithUnderscore]
instance {d m : ℕ} : Zero (NetParams d m) where
  zero := ⟨0, 0⟩

@[nolint defsWithUnderscore]
instance {d m : ℕ} : Neg (NetParams d m) where
  neg θ := ⟨-θ.a, -θ.w⟩

@[nolint defsWithUnderscore]
instance {d m : ℕ} : SMul ℝ (NetParams d m) where
  smul c θ := ⟨c • θ.a, c • θ.w⟩

/-- Canonical Euclidean `ℓ₂` norm squared on parameter vector `θ = (a, w)`. -/
@[expose, nolint defsWithUnderscore]
def NetParams.normSq {d m : ℕ} (θ : NetParams d m) : ℝ :=
  ∑ j : Fin m, (θ.a j ^ 2 + ‖θ.w j‖ ^ 2)

lemma NetParams.normSq_def {d m : ℕ} (θ : NetParams d m) :
    θ.normSq = ∑ j : Fin m, (θ.a j ^ 2 + ‖θ.w j‖ ^ 2) := by rw [NetParams.normSq]

lemma NetParams.normSq_nonneg {d m : ℕ} (θ : NetParams d m) : 0 ≤ θ.normSq :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Canonical Euclidean norm equivalence `NetParams d m ↔ WithLp 2 (EuclideanSpace ℝ (Fin m) ×
PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))` for topology and calculus. -/
@[expose, nolint defsWithUnderscore]
def NetParams.toProd {d m : ℕ} (θ : NetParams d m) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) :=
  WithLp.toLp 2 (WithLp.toLp 2 θ.a, WithLp.toLp 2 θ.w)

/-- Inverse of `NetParams.toProd`, unpacking an `L²`-product vector into `NetParams d m`. -/
@[expose, nolint defsWithUnderscore]
def NetParams.ofProd {d m : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))) :
    NetParams d m :=
  ⟨p.ofLp.1.ofLp, p.ofLp.2.ofLp⟩

@[simp] lemma NetParams.ofProd_toProd {d m : ℕ} (θ : NetParams d m) :
    NetParams.ofProd θ.toProd = θ := by
  rw [NetParams.ofProd, NetParams.toProd]

@[simp] lemma NetParams.toProd_ofProd {d m : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))) :
    (NetParams.ofProd p).toProd = p := by
  rw [NetParams.toProd, NetParams.ofProd]

lemma NetParams.norm_toProd_sq {d m : ℕ} (θ : NetParams d m) :
    ‖θ.toProd‖ ^ 2 = θ.normSq := by
  rw [NetParams.toProd, NetParams.normSq]
  have h1 := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (WithLp.toLp 2 θ.w)
  have h2 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 θ.a)
  have hprod : ‖WithLp.toLp 2 (WithLp.toLp 2 θ.a, WithLp.toLp 2 θ.w)‖ ^ 2 =
      ‖WithLp.toLp 2 θ.a‖ ^ 2 + ‖WithLp.toLp 2 θ.w‖ ^ 2 := by
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hprod, h2, h1]
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_add_distrib]

@[nolint defsWithUnderscore]
instance {d m : ℕ} : TopologicalSpace (NetParams d m) :=
  TopologicalSpace.induced NetParams.toProd inferInstance

lemma NetParams.isInducing_toProd {d m : ℕ} :
    Topology.IsInducing (NetParams.toProd (d := d) (m := m)) := ⟨rfl⟩

/-- Single-hidden-layer ReLU neural network output `f(x; θ) = ∑ j, a_j (⟪w_j, x ⊙ φ_j⟫)_+`. -/
@[expose, nolint defsWithUnderscore]
def reluNet {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ : NetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin m, θ.a j * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ

lemma reluNet_def {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ : NetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    reluNet φ θ x = ∑ j : Fin m, θ.a j * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ := by rw [reluNet]

private lemma continuous_fin_sum {X : Type*} [TopologicalSpace X] {m : ℕ}
    (f : Fin m → X → ℝ) (hf : ∀ j, Continuous (f j)) :
    Continuous fun x ↦ ∑ j : Fin m, f j x := by
  have h : ∀ s : Finset (Fin m), Continuous fun x ↦ ∑ j ∈ s, f j x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hf a).add ih
  exact h Finset.univ

lemma continuous_reluNet_param {d m : ℕ} (φ : ℕ → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun θ : NetParams d m ↦ reluNet φ θ x := by
  have hcomp : (fun θ : NetParams d m ↦ reluNet φ θ x) =
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) ×
          PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) ↦
        ∑ j : Fin m, p.ofLp.1 j * relu ⟪p.ofLp.2 j, maskProd x (φ j.1)⟫_ℝ) ∘
      NetParams.toProd := rfl
  rw [hcomp]
  refine Continuous.comp ?_ NetParams.isInducing_toProd.continuous
  refine continuous_fin_sum _ fun j ↦ Continuous.mul ?_ ?_
  · exact (EuclideanSpace.proj j).continuous.comp
      (continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
          (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).continuous)
  · refine Continuous.max ?_ continuous_const
    refine Continuous.inner ?_ continuous_const
    exact (continuous_apply j).comp
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))).continuous.comp
        (continuous_snd.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m))
            (PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))).continuous))

lemma continuous_reluNet_input {d m : ℕ} (φ : ℕ → Fin d → ℝ) (θ : NetParams d m) :
    Continuous (reluNet φ θ) := by
  unfold reluNet
  refine continuous_fin_sum _ fun j ↦ Continuous.mul continuous_const ?_
  refine Continuous.max ?_ continuous_const
  refine Continuous.inner continuous_const ?_
  have hk : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ fun k : Fin d ↦ x k * φ j.1 k) :=
    continuous_pi fun k ↦
      ((EuclideanSpace.proj k).continuous).mul continuous_const
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hk

/-- Regularizer `V(θ; λ) = (1/2) ∑ j, λ_j (a_j^2 + ‖w_j‖^2)` (Eq. 1 & Eq. 3). -/
@[expose, nolint defsWithUnderscore]
def regularizer {d m : ℕ} (lam : Fin m → ℝ) (θ : NetParams d m) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin m, lam j * (θ.a j ^ 2 + ‖θ.w j‖ ^ 2)

lemma regularizer_def {d m : ℕ} (lam : Fin m → ℝ) (θ : NetParams d m) :
    regularizer lam θ = (1 / 2 : ℝ) * ∑ j : Fin m, lam j * (θ.a j ^ 2 + ‖θ.w j‖ ^ 2) := by
  rw [regularizer]

/-- Regularized empirical loss `L_n(θ; λ)` on dataset `{(x_i, y_i)}`. -/
@[expose, nolint defsWithUnderscore]
def empiricalLoss {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (θ : NetParams d m) : ℝ :=
  (∑ i : Fin n, ℓ (-(y i * reluNet φ θ (x i)))) + regularizer lam θ

lemma empiricalLoss_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (θ : NetParams d m) :
    empiricalLoss ℓ φ x y lam θ =
      (∑ i : Fin n, ℓ (-(y i * reluNet φ θ (x i)))) + regularizer lam θ := by rw [empiricalLoss]

/-- Balanced parameterization `Θ = (a, (a_j u_j)_j)` with unit vectors `u`. -/
@[expose, nolint defsWithUnderscore]
def mkBalancedParams {d m : ℕ} (a : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) : NetParams d m :=
  ⟨a, fun j ↦ a j • u j⟩

@[simp] lemma mkBalancedParams_a {d m : ℕ} (a : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    (mkBalancedParams a u).a = a := by rw [mkBalancedParams]

@[simp] lemma mkBalancedParams_w {d m : ℕ} (a : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    (mkBalancedParams a u).w j = a j • u j := by rw [mkBalancedParams]

/-- Balanced regularized empirical loss `L_n(a; u, λ)` when `w_j = a_j u_j`, `‖u_j‖ = 1`
(Appendices C–F). -/
@[expose, nolint defsWithUnderscore]
def balancedEmpiricalLoss {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) : ℝ :=
  (∑ i : Fin n, ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i)))) +
    ∑ j : Fin m, lam j * a j ^ 2

lemma balancedEmpiricalLoss_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) :
    balancedEmpiricalLoss ℓ φ x y lam u a =
      (∑ i : Fin n, ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i)))) +
        ∑ j : Fin m, lam j * a j ^ 2 := by
  rw [balancedEmpiricalLoss]

lemma balancedEmpiricalLoss_eq_empiricalLoss {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1) (a : Fin m → ℝ) :
    balancedEmpiricalLoss ℓ φ x y lam u a =
      empiricalLoss ℓ φ x y lam (mkBalancedParams a u) := by
  simp only [balancedEmpiricalLoss, empiricalLoss, regularizer, mkBalancedParams_w,
    mkBalancedParams_a, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Empirical misclassification rate `R_n(θ; f) = (1/n) ∑ 1{y_i ≠ sgn(f(x_i; θ))}`. -/
@[expose, nolint defsWithUnderscore]
def trainingError {d n m : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m) : ℝ :=
  if n = 0 then 0 else
    ((Finset.univ.filter fun i : Fin n ↦ y i ≠ classSign (reluNet φ θ (x i))).card : ℝ) / (n : ℝ)

lemma trainingError_def {d n m : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m) :
    trainingError φ x y θ = if n = 0 then 0 else
      ((Finset.univ.filter fun i : Fin n ↦ y i ≠ classSign (reluNet φ θ (x i))).card : ℝ) /
        (n : ℝ) := by rw [trainingError]

lemma trainingError_nonneg {d n m : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m) :
    0 ≤ trainingError φ x y θ := by
  dsimp [trainingError]; split_ifs <;> positivity

/-- Test misclassification probability `P(Y ≠ sgn(f(X; θ)))`.
Notice `P(Y f(X; θ) < 0) ≤ testError P φ θ` holds unconditionally via
`testErrorStrict_le_testError`. -/
@[expose, nolint defsWithUnderscore]
def testError {d m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (φ : ℕ → Fin d → ℝ)
    (θ : NetParams d m) : ℝ :=
  P.real {xy : EuclideanSpace ℝ (Fin d) × ℝ | xy.2 ≠ classSign (reluNet φ θ xy.1)}

lemma testError_def {d m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (φ : ℕ → Fin d → ℝ) (θ : NetParams d m) :
    testError P φ θ =
      P.real {xy : EuclideanSpace ℝ (Fin d) × ℝ | xy.2 ≠ classSign (reluNet φ θ xy.1)} := by
  rw [testError]

lemma testErrorStrict_le_testError {d m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsFiniteMeasure P] (φ : ℕ → Fin d → ℝ) (θ : NetParams d m) :
    P.real {xy : EuclideanSpace ℝ (Fin d) × ℝ | xy.2 * reluNet φ θ xy.1 < 0} ≤
      testError P φ θ := by
  refine measureReal_mono fun xy hxy ↦ ?_
  simp only [Set.mem_ofPred_eq] at hxy ⊢
  intro heq
  rw [heq, classSign, sgn_def] at hxy
  by_cases hpos : 0 < reluNet φ θ xy.1
  · simp [hpos] at hxy; linarith
  · by_cases hneg : reluNet φ θ xy.1 < 0
    · simp [hpos, hneg] at hxy
    · simp [hpos, hneg] at hxy

/-- Hypothesis class `ℋ_φ` (Eq. 2): single-layer ReLU networks with `∑ |a_j| = 1` and
`‖w_j‖ = 1` for every neuron. -/
@[expose, nolint defsWithUnderscore]
def teacherClass {d : ℕ} (φ : ℕ → Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ (M : ℕ) (a : Fin M → ℝ) (w : Fin M → EuclideanSpace ℝ (Fin d)),
    1 ≤ M ∧ (∑ j : Fin M, |a j| = 1) ∧ (∀ j : Fin M, ‖w j‖ = 1) ∧
    (∀ x, h x = ∑ j : Fin M, a j * relu ⟪w j, maskProd x (φ j.1)⟫_ℝ)}

lemma abs_le_one_of_mem_teacherClass {d : ℕ} {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : h ∈ teacherClass φ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    |h x| ≤ 1 := by
  rcases hh with ⟨M, a, w, _, ha, hw, hrepr⟩
  rw [hrepr x]
  calc |∑ j : Fin M, a j * relu ⟪w j, maskProd x (φ j.1)⟫_ℝ|
      ≤ ∑ j : Fin M, |a j * relu ⟪w j, maskProd x (φ j.1)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, |a j| * relu ⟪w j, maskProd x (φ j.1)⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
    _ ≤ ∑ j : Fin M, |a j| * 1 := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (relu_le_abs _).trans ?_
        refine (abs_real_inner_le_norm (w j) (maskProd x (φ j.1))).trans ?_
        rw [hw j, one_mul]
        exact (norm_maskProd_le x (φ j.1) (hφ j.1)).trans hx
    _ = 1 := by simp [ha]

/-- **Assumption 1 (`assumption::loss-1`)**: univariate loss `ℓ : ℝ → ℝ` is convex,
nondecreasing, twice differentiable (`Differentiable ℝ ℓ` and `Differentiable ℝ (deriv ℓ)`), both
`ℓ` and `ℓ'` are `1`-Lipschitz, `0 ≤ ℓ z` for all `z`, `0 < deriv ℓ 0`, and
`deriv ℓ z ≤ exp (a * z)` for some `a > 0`. (The paper uses `ℓ ≥ 0` and `ℓ'(0) > 0` in
L528, L570, L1009, L1078, L1254, L1619, L1990.) -/
structure LossAssumptions (ℓ : ℝ → ℝ) (a : ℝ) : Prop where
  a_pos : 0 < a
  convex : ConvexOn ℝ Set.univ ℓ
  monotone : Monotone ℓ
  differentiable : Differentiable ℝ ℓ
  deriv_differentiable : Differentiable ℝ (deriv ℓ)
  nonneg : ∀ z, 0 ≤ ℓ z
  deriv_zero_pos : 0 < deriv ℓ 0
  lipschitz : LipschitzWith 1 ℓ
  deriv_lipschitz : LipschitzWith 1 (deriv ℓ)
  deriv_le_exp : ∀ z, deriv ℓ z ≤ Real.exp (a * z)

lemma LossAssumptions.deriv_nonneg {ℓ : ℝ → ℝ} {a : ℝ} (h : LossAssumptions ℓ a) (z : ℝ) :
    0 ≤ deriv ℓ z :=
  Monotone.deriv_nonneg h.monotone

lemma LossAssumptions.deriv_le_one {ℓ : ℝ → ℝ} {a : ℝ} (h : LossAssumptions ℓ a) (z : ℝ) :
    deriv ℓ z ≤ 1 := by
  have hd : HasDerivAt ℓ (deriv ℓ z) z := h.differentiable.differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hbound : ∀ y : ℝ, y ≠ z → slope ℓ z y ≤ 1 := fun y hy ↦ by
    rw [slope_def_field]
    have hnorm := h.lipschitz.norm_sub_le y z
    rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    rcases lt_or_gt_of_ne hy with _ | hgt
    · calc (ℓ y - ℓ z) / (y - z) ≤ |(ℓ y - ℓ z) / (y - z)| := le_abs_self _
        _ = |ℓ y - ℓ z| / |y - z| := abs_div _ _
        _ ≤ 1 := (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hy))).mpr hnorm
    · have hsub : 0 < y - z := sub_pos.mpr hgt
      calc (ℓ y - ℓ z) / (y - z) ≤ |ℓ y - ℓ z| / (y - z) :=
            div_le_div_of_nonneg_right (le_abs_self _) hsub.le
        _ = |ℓ y - ℓ z| / |y - z| := by rw [abs_of_pos hsub]
        _ ≤ 1 := (div_le_one (abs_pos.mpr (sub_ne_zero.mpr hy))).mpr hnorm
  refine le_of_tendsto hd ?_
  rw [eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall fun y hy ↦ hbound y hy

lemma LossAssumptions.deriv_monotone {ℓ : ℝ → ℝ} {a : ℝ} (h : LossAssumptions ℓ a) :
    Monotone (deriv ℓ) := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hslopes := h.convex.monotoneOn_deriv (fun u _ ↦ h.differentiable.differentiableAt)
    exact hslopes (Set.mem_univ x) (Set.mem_univ y) hlt.le

lemma LossAssumptions.deriv_zero_le_of_nonneg {ℓ : ℝ → ℝ} {a : ℝ}
    (h : LossAssumptions ℓ a) {z : ℝ} (hz : 0 ≤ z) : deriv ℓ 0 ≤ deriv ℓ z :=
  h.deriv_monotone hz

private lemma taylor_aux_hasDerivAt {ℓ : ℝ → ℝ} (hdiff : Differentiable ℝ ℓ) (z t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ℓ s - ℓ z - deriv ℓ z * (s - z) - (1 / 2 : ℝ) * (s - z) ^ 2)
      (deriv ℓ t - deriv ℓ z - (t - z)) t := by
  have h1 : HasDerivAt ℓ (deriv ℓ t) t := hdiff.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ deriv ℓ z * (s - z)) (deriv ℓ z * 1) t :=
    ((hasDerivAt_id t).sub_const z).const_mul (deriv ℓ z)
  have hpow : HasDerivAt (fun s : ℝ ↦ (s - z) ^ 2) (2 * (t - z) ^ (2 - 1) * 1) t :=
    ((hasDerivAt_id t).sub_const z).pow 2
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - z) ^ 2)
      ((1 / 2 : ℝ) * (2 * (t - z) ^ (2 - 1) * 1)) t :=
    hpow.const_mul (1 / 2 : ℝ)
  have hsub := ((h1.sub_const (ℓ z)).sub h2).sub hsq
  convert hsub using 1
  simp only [Nat.reduceSub, pow_one, mul_one]
  ring

lemma LossAssumptions.sub_le_taylor {ℓ : ℝ → ℝ} {a : ℝ} (h : LossAssumptions ℓ a) (z z' : ℝ) :
    ℓ z' - ℓ z ≤ deriv ℓ z * (z' - z) + (1 / 2 : ℝ) * (z' - z) ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ ℓ t - ℓ z - deriv ℓ z * (t - z) - (1 / 2 : ℝ) * (t - z) ^ 2
  have hFcont : Continuous F :=
    ((h.differentiable.continuous.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  rcases le_total z z' with hz | hz
  · rcases eq_or_lt_of_le hz with rfl | hlt
    · simp
    · have hF_anti : AntitoneOn F (Set.Icc z z') := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z z') hFcont.continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          exact (taylor_aux_hasDerivAt h.differentiable z t).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hnorm := h.deriv_lipschitz.norm_sub_le t z
          rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr ht.1)] at hnorm
          have hdiff := (le_abs_self (deriv ℓ t - deriv ℓ z)).trans hnorm
          linarith
      have hle : F z' ≤ F z :=
        hF_anti (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
      dsimp [F] at hle
      linarith
  · rcases eq_or_lt_of_le hz with hzz | _
    · simp [hzz]
    · have hF_mono : MonotoneOn F (Set.Icc z' z) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc z' z) hFcont.continuousOn
        · intro t ht
          rw [interior_Icc] at ht
          exact (taylor_aux_hasDerivAt h.differentiable z t).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hnorm := h.deriv_lipschitz.norm_sub_le z t
          rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr ht.2)] at hnorm
          have hneg : deriv ℓ z - deriv ℓ t ≤ z - t := (le_abs_self _).trans hnorm
          linarith
      have hle : F z' ≤ F z :=
        hF_mono (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz) hz
      dsimp [F] at hle
      linarith

/-- **Assumption 2 (`assumption::dataset-1`)**: all inputs satisfy `‖x_i‖ ≤ 1`, labels are in
`{-1, 1}`, and a teacher network `h ∈ ℋ_φ` achieves margin `γ ∈ (0, 1]` on `≥ n - E` samples. -/
structure DatasetAssumptions {d n : ℕ} (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (E gamma : ℝ) : Prop where
  E_nonneg : 0 ≤ E
  E_le : E ≤ (n : ℝ)
  gamma_pos : 0 < gamma
  gamma_le_one : gamma ≤ 1
  x_norm_le : ∀ i, ‖x i‖ ≤ 1
  y_pm_one : ∀ i, y i = 1 ∨ y i = -1
  margin_teacher : ∃ h ∈ teacherClass φ,
    (n : ℝ) - E ≤ ((Finset.univ.filter fun i : Fin n ↦ gamma ≤ y i * h (x i)).card : ℝ)

/-- **Assumption 3 (`assumption::data-distribution`)**: `P(‖X‖ ≤ 1) = 1`, labels lie in
`{-1, 1}`, and `∃ h ∈ ℋ_φ` achieving margin `γ ∈ (0, 1]` with probability `≥ 1 - ε`,
`ε ∈ [0, 1/2)`. -/
structure DataDistributionAssumptions {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (φ : ℕ → Fin d → ℝ) (eps gamma : ℝ) : Prop where
  isProb : IsProbabilityMeasure P
  eps_nonneg : 0 ≤ eps
  eps_lt_half : eps < 1 / 2
  gamma_pos : 0 < gamma
  gamma_le_one : gamma ≤ 1
  ae_x_norm_le : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1
  ae_y_pm_one : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1
  margin_teacher : ∃ h ∈ teacherClass φ,
    1 - eps ≤ P.real {xy : EuclideanSpace ℝ (Fin d) × ℝ | gamma ≤ xy.2 * h xy.1}

/-- **Assumption 4 (`assump::telgarsky`)** for FNN fast optimization via random features
(Section 5.3). Uses `TauCeti.Probability.uniformSphereMeasure`. -/
structure TelgarskyAssumptions {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (eps gamma : ℝ) : Prop where
  isProb : IsProbabilityMeasure P
  eps_nonneg : 0 ≤ eps
  gamma_pos : 0 < gamma
  gamma_le_one : gamma ≤ 1
  eight_eps_le_gamma : 8 * eps ≤ gamma
  ae_x_norm_le : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1
  ae_y_pm_one : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1
  exists_vbar : ∃ vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d),
    Measurable vbar ∧ (∀ ω, ‖vbar ω‖ ≤ 1) ∧
    1 - eps ≤ P.real {xy : EuclideanSpace ℝ (Fin d) × ℝ |
      gamma ≤ xy.2 * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (if 0 ≤ ⟪xy.1, (ω : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar ω, xy.1⟫_ℝ else 0)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))}

/-! ### Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Canonical scaled logistic loss `ℓ(z) = (1/4) log(1 + exp(4z))` satisfying all fields of
`LossAssumptions` with `a = 4`. -/
@[expose, nolint defsWithUnderscore] def scaledLogisticLoss (z : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (1 + Real.exp (4 * z))

lemma lossAssumptions_scaledLogisticLoss : LossAssumptions scaledLogisticLoss 4 := by
  have hdiff1 : ∀ z, HasDerivAt scaledLogisticLoss
      (Real.exp (4 * z) / (1 + Real.exp (4 * z))) z := fun z ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 z := by
      simpa using (hasDerivAt_id z).const_mul 4
    have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (4 * t)) (4 * Real.exp (4 * z)) z := by
      simpa [mul_comm] using (hlin.exp).const_add 1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (4 * t)))
        ((4 * Real.exp (4 * z)) / (1 + Real.exp (4 * z))) z :=
      hexp.log (by positivity)
    have hcm := hlog.const_mul (1 / 4 : ℝ)
    change HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.log (1 + Real.exp (4 * t)))
      (Real.exp (4 * z) / (1 + Real.exp (4 * z))) z
    convert hcm using 1
    ring
  have hderiv_eq : deriv scaledLogisticLoss =
      fun z ↦ Real.exp (4 * z) / (1 + Real.exp (4 * z)) := by
    ext z; exact (hdiff1 z).deriv
  have hdiff2 : ∀ z, HasDerivAt (deriv scaledLogisticLoss)
      (4 * Real.exp (4 * z) / (1 + Real.exp (4 * z)) ^ 2) z := fun z ↦ by
    rw [hderiv_eq]
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (4 * t)) (4 * Real.exp (4 * z)) z := by
      simpa [mul_comm] using ((hasDerivAt_id z).const_mul 4).exp
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (4 * t)) (4 * Real.exp (4 * z)) z :=
      hexp.const_add 1
    convert hexp.div hden (by positivity) using 1
    ring
  have hderiv_nn : ∀ z, 0 ≤ deriv scaledLogisticLoss z := fun z ↦ by
    rw [hderiv_eq]; positivity
  have hderiv_le1 : ∀ z, deriv scaledLogisticLoss z ≤ 1 := fun z ↦ by
    rw [hderiv_eq, div_le_one (by positivity)]; linarith [Real.exp_pos (4 * z)]
  have hderiv_mono : Monotone (deriv scaledLogisticLoss) := by
    apply monotone_of_deriv_nonneg
    · exact fun z ↦ (hdiff2 z).differentiableAt
    · intro z; rw [(hdiff2 z).deriv]; positivity
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine MonotoneOn.convexOn_of_deriv convex_univ ?_ ?_ fun x _ y _ hxy ↦ hderiv_mono hxy
    · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun z ↦
        (hdiff1 z).differentiableAt.continuousAt)
    · exact fun z _ ↦ (hdiff1 z).differentiableAt.differentiableWithinAt
  · apply monotone_of_deriv_nonneg (fun z ↦ (hdiff1 z).differentiableAt) hderiv_nn
  · exact fun z ↦ (hdiff1 z).differentiableAt
  · exact fun z ↦ (hdiff2 z).differentiableAt
  · intro z
    dsimp [scaledLogisticLoss]
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    linarith [Real.exp_pos (4 * z)]
  · rw [hderiv_eq]; norm_num
  · refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hdiff1 z).differentiableAt) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hderiv_nn z),
      NNReal.coe_one]
    exact hderiv_le1 z
  · refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hdiff2 z).differentiableAt) fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hdiff2 z).deriv, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), NNReal.coe_one, div_le_one (by positivity)]
    nlinarith [sq_nonneg (1 - Real.exp (4 * z))]
  · intro z; rw [hderiv_eq]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (4 * z)])

lemma datasetAssumptions_nontrivial_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ),
      DatasetAssumptions (fnnMasks 2) x y 0 (1 / 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨fun i ↦ if i = 0 then e0 else -e0, fun i ↦ if i = 0 then 1 else -1, ?_⟩
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [e0, PiLp.norm_single]
  · intro i; fin_cases i <;> simp
  · refine ⟨fun x ↦ (1 / 2 : ℝ) * x 0, ⟨2, ![1 / 2, -(1 / 2)], ![e0, -e0], by decide,
      ?_, ?_, ?_⟩, ?_⟩
    · simp [Fin.sum_univ_two]; norm_num
    · intro j; fin_cases j <;> simp [e0, PiLp.norm_single]
    · intro x
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        maskProd_apply, fnnMasks_apply, mul_one, inner_neg_left, e0,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul, relu]
      change (1 / 2 : ℝ) * x 0 = (1 / 2 : ℝ) * max (x 0) 0 + -(1 / 2 : ℝ) * max (-(x 0)) 0
      rcases le_total 0 (x 0) with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · have huniv : (Finset.univ.filter fun i : Fin 2 ↦
          (1 / 2 : ℝ) ≤ (if i = 0 then (1 : ℝ) else -1) *
            ((1 / 2 : ℝ) * (if i = 0 then e0 else -e0) 0)) = Finset.univ := by
        ext i
        fin_cases i <;> simp [e0]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      norm_num

end Papers.arxiv_2104_11895

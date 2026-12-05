module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regularized Immersed Boundary Discrete Delta Kernels

Formalization under standard Lean axioms of the tensor-product 3D discrete delta kernel and the
three 1D regularized delta kernels used in *Immersed boundary simulations of cell-cell
interactions in whole blood* (`arXiv:2108.09396`): the Roma–Peskin–Berger 3-point kernel, the
Peskin 4-point cosine kernel, and the 4-point cubic B-spline kernel, with their symmetry,
nonnegativity, compact-support, continuity, moment, and 1D/3D integer-grid partition-of-unity
identities (`convergence.tex` line 11, `rbc-behaviors.tex` line 13, `collisions.tex` line 75).
-/

public section

noncomputable section

namespace Papers.arxiv_2108_09396

/-! ### 1. 3D Tensor-Product Discrete Delta Kernel -/

/-- Three-dimensional tensor-product discrete delta kernel `δ_h(x) = h⁻³ ∏ᵢ φ(xᵢ / h)`. -/
def tensorKernel3D (φ : ℝ → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  h ^ (-3 : ℤ) * φ (x 0 / h) * φ (x 1 / h) * φ (x 2 / h)

theorem tensorKernel3D_def (φ : ℝ → ℝ) (h : ℝ) :
    tensorKernel3D φ h = fun x ↦ h ^ (-3 : ℤ) * φ (x 0 / h) * φ (x 1 / h) * φ (x 2 / h) := by rfl

@[simp, grind =]
theorem tensorKernel3D_apply (φ : ℝ → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tensorKernel3D φ h x = h ^ (-3 : ℤ) * φ (x 0 / h) * φ (x 1 / h) * φ (x 2 / h) := by rfl

/-- Nonnegativity of `tensorKernel3D` when `0 < h` and `φ` is nonnegative. -/
theorem tensorKernel3D_nonneg {φ : ℝ → ℝ} (hφ : ∀ r, 0 ≤ φ r) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ tensorKernel3D φ h x := by
  rw [tensorKernel3D_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (zpow_nonneg hh.le _) (hφ _)) (hφ _)) (hφ _)

/-- Symmetry (evenness) of `tensorKernel3D` inherited from evenness of `φ`. -/
theorem tensorKernel3D_neg {φ : ℝ → ℝ} (hφ : ∀ r, φ (-r) = φ r) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : tensorKernel3D φ h (-x) = tensorKernel3D φ h x := by
  simp only [tensorKernel3D_apply, PiLp.neg_apply, neg_div, hφ]

/-- Vanishing of `tensorKernel3D` outside `[-R * h, R * h]³` when `0 < h` and `φ` vanishes for
`|r| > R`. -/
theorem tensorKernel3D_eq_zero_of_lt {φ : ℝ → ℝ} {R h : ℝ} (hh : 0 < h)
    (hsupp : ∀ r, R < |r| → φ r = 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∃ i : Fin 3, R * h < |x i|) : tensorKernel3D φ h x = 0 := by
  obtain ⟨i, hi⟩ := hx
  have hz := hsupp (x i / h) (by rwa [abs_div, abs_of_pos hh, lt_div_iff₀ hh])
  fin_cases i <;> simp_all [tensorKernel3D_apply]

/-- Compact support of `tensorKernel3D φ h` when `0 < h` and `φ` vanishes for `|r| > R`. -/
theorem hasCompactSupport_tensorKernel3D {φ : ℝ → ℝ} {R h : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    (hsupp : ∀ r, R < |r| → φ r = 0) : HasCompactSupport (tensorKernel3D φ h) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * R * h + 1)) fun x hx ↦ ?_
  have hcoord : ∀ i : Fin 3, |x i| ≤ R * h := fun i ↦ by
    by_contra hi; exact hx (tensorKernel3D_eq_zero_of_lt hh hsupp ⟨i, lt_of_not_ge hi⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcsq : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (R * h) ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x i), mul_nonneg hR hh.le]) (hcoord i)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; nlinarith [hcsq 0, hcsq 1, hcsq 2]

private lemma hasCompactSupport_of_eq_zero_gt {φ : ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ r, R < |r| → φ r = 0) : HasCompactSupport φ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun r hr ↦ ?_
  by_contra hmem; rw [Set.mem_Icc, ← abs_le] at hmem; exact hr (hsupp r (lt_of_not_ge hmem))

/-! ### 2. Roma–Peskin–Berger 3-Point Discrete Delta Kernel -/

/-- One-dimensional Roma–Peskin–Berger 3-point discrete delta kernel. -/
def romaKernel1D (r : ℝ) : ℝ :=
  if |r| ≤ 1 / 2 then (1 + Real.sqrt (-3 * r ^ 2 + 1)) / 3
  else if |r| ≤ 3 / 2 then (5 - 3 * |r| - Real.sqrt (-3 * (1 - |r|) ^ 2 + 1)) / 6 else 0

theorem romaKernel1D_def :
    romaKernel1D = fun r ↦
      if |r| ≤ 1 / 2 then (1 + Real.sqrt (-3 * r ^ 2 + 1)) / 3
      else if |r| ≤ 3 / 2 then (5 - 3 * |r| - Real.sqrt (-3 * (1 - |r|) ^ 2 + 1)) / 6 else 0 := by
  rfl

@[simp, grind =]
theorem romaKernel1D_apply (r : ℝ) :
    romaKernel1D r =
      if |r| ≤ 1 / 2 then (1 + Real.sqrt (-3 * r ^ 2 + 1)) / 3
      else if |r| ≤ 3 / 2 then (5 - 3 * |r| - Real.sqrt (-3 * (1 - |r|) ^ 2 + 1)) / 6 else 0 := by
  rfl

/-- Evenness of the Roma 3-point kernel: `romaKernel1D (-r) = romaKernel1D r`. -/
theorem romaKernel1D_neg (r : ℝ) : romaKernel1D (-r) = romaKernel1D r := by
  simp [romaKernel1D_apply]

/-- Compact support of the Roma 3-point kernel outside `[-3/2, 3/2]`. -/
theorem romaKernel1D_eq_zero_of_gt {r : ℝ} (hr : 3 / 2 < |r|) : romaKernel1D r = 0 := by
  rw [romaKernel1D_apply]; split_ifs <;> linarith

/-- Vanishing of the Roma 3-point kernel for `3 / 2 ≤ |r|` (including `|r| = 3/2`). -/
theorem romaKernel1D_eq_zero_of_ge {r : ℝ} (hr : 3 / 2 ≤ |r|) : romaKernel1D r = 0 := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rw [romaKernel1D_apply]; split_ifs with h1 h2
    · linarith
    · rw [← heq, show -3 * (1 - (3 / 2 : ℝ)) ^ 2 + 1 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    · rfl
  · exact romaKernel1D_eq_zero_of_gt hlt

/-- Compact support of `romaKernel1D` on `ℝ`. -/
theorem hasCompactSupport_romaKernel1D : HasCompactSupport romaKernel1D :=
  hasCompactSupport_of_eq_zero_gt fun _ ↦ romaKernel1D_eq_zero_of_gt

/-- Nonnegativity of the Roma 3-point kernel everywhere on `ℝ`. -/
theorem romaKernel1D_nonneg (r : ℝ) : 0 ≤ romaKernel1D r := by
  rw [romaKernel1D_apply]; split_ifs with h1 h2
  · linarith [Real.sqrt_nonneg (-3 * r ^ 2 + 1)]
  · have hs_le : Real.sqrt (-3 * (1 - |r|) ^ 2 + 1) ≤ 5 - 3 * |r| :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (2 * |r| - 3)]⟩
    linarith
  · exact le_rfl

private lemma romaKernel1D_eq_outer_of_mem_Icc {r : ℝ} (hlo : 1 / 2 ≤ |r|) (hhi : |r| ≤ 3 / 2) :
    romaKernel1D r = (5 - 3 * |r| - Real.sqrt (-3 * (1 - |r|) ^ 2 + 1)) / 6 := by
  rw [romaKernel1D_apply]
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have h1 : |r| ≤ 1 / 2 := by linarith
    have hsh : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs1 : Real.sqrt (-3 * r ^ 2 + 1) = 1 / 2 := by
      rw [← sq_abs, ← heq, show -3 * (1 / 2 : ℝ) ^ 2 + 1 = 1 / 4 by norm_num, hsh]
    have hs2 : Real.sqrt (-3 * (1 - |r|) ^ 2 + 1) = 1 / 2 := by
      rw [← heq, show -3 * (1 - (1 / 2 : ℝ)) ^ 2 + 1 = 1 / 4 by norm_num, hsh]
    simp only [h1, ↓reduceIte]; rw [hs1, hs2, ← heq]; norm_num
  · simp only [not_le.mpr hlt, hhi, ↓reduceIte]

private lemma romaKernel1D_triple_eval {r : ℝ} (hr₁ : -1 / 2 ≤ r) (hr₂ : r ≤ 1 / 2) :
    romaKernel1D r = (1 + Real.sqrt (-3 * r ^ 2 + 1)) / 3 ∧
      romaKernel1D (r + 1) = (5 - 3 * (r + 1) - Real.sqrt (-3 * r ^ 2 + 1)) / 6 ∧
      romaKernel1D (r - 1) = (5 - 3 * (1 - r) - Real.sqrt (-3 * r ^ 2 + 1)) / 6 := by
  have hp_abs : |r + 1| = r + 1 := abs_of_nonneg (by linarith)
  have hm_abs : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith)]; ring
  have hp := romaKernel1D_eq_outer_of_mem_Icc (r := r + 1)
    (by linarith [hp_abs]) (by linarith [hp_abs])
  have hm := romaKernel1D_eq_outer_of_mem_Icc (r := r - 1)
    (by linarith [hm_abs]) (by linarith [hm_abs])
  exact ⟨by simp only [romaKernel1D_apply, abs_le.mpr ⟨by linarith, hr₂⟩, ↓reduceIte],
    by rwa [hp_abs, show -3 * (1 - (r + 1)) ^ 2 + 1 = -3 * r ^ 2 + 1 by ring] at hp,
    by rwa [hm_abs, show -3 * (1 - (1 - r)) ^ 2 + 1 = -3 * r ^ 2 + 1 by ring] at hm⟩

/-- Exact partition of unity for `romaKernel1D` on `[-1/2, 1/2]`:
`φ(r + 1) + φ(r) + φ(r - 1) = 1`. -/
theorem romaKernel1D_partition_of_unity {r : ℝ} (hr₁ : -1 / 2 ≤ r) (hr₂ : r ≤ 1 / 2) :
    romaKernel1D (r + 1) + romaKernel1D r + romaKernel1D (r - 1) = 1 := by
  obtain ⟨hmid, hp, hm⟩ := romaKernel1D_triple_eval hr₁ hr₂; rw [hp, hmid, hm]; ring

/-- Exact first-moment vanishing for `romaKernel1D` on `[-1/2, 1/2]`:
`(r + 1) * φ(r + 1) + r * φ(r) + (r - 1) * φ(r - 1) = 0`. -/
theorem romaKernel1D_first_moment {r : ℝ} (hr₁ : -1 / 2 ≤ r) (hr₂ : r ≤ 1 / 2) :
    (r + 1) * romaKernel1D (r + 1) + r * romaKernel1D r + (r - 1) * romaKernel1D (r - 1) = 0 := by
  obtain ⟨hmid, hp, hm⟩ := romaKernel1D_triple_eval hr₁ hr₂; rw [hp, hmid, hm]; ring

/-! ### 3. Peskin 4-Point Cosine Discrete Delta Kernel -/

/-- One-dimensional Peskin 4-point cosine discrete delta kernel. -/
def cosineKernel1D (r : ℝ) : ℝ :=
  if |r| ≤ 2 then (1 + Real.cos (Real.pi * r / 2)) / 4 else 0

theorem cosineKernel1D_def :
    cosineKernel1D = fun r ↦ if |r| ≤ 2 then (1 + Real.cos (Real.pi * r / 2)) / 4 else 0 := by rfl

@[simp, grind =]
theorem cosineKernel1D_apply (r : ℝ) :
    cosineKernel1D r = if |r| ≤ 2 then (1 + Real.cos (Real.pi * r / 2)) / 4 else 0 := by rfl

/-- Evenness of the Peskin 4-point cosine kernel: `cosineKernel1D (-r) = cosineKernel1D r`. -/
theorem cosineKernel1D_neg (r : ℝ) : cosineKernel1D (-r) = cosineKernel1D r := by
  simp only [cosineKernel1D_apply, abs_neg, mul_neg, neg_div, Real.cos_neg]

/-- Compact support vanishing of `cosineKernel1D` outside `[-2, 2]`. -/
theorem cosineKernel1D_eq_zero_of_gt {r : ℝ} (hr : 2 < |r|) : cosineKernel1D r = 0 := by
  simp [cosineKernel1D_apply, not_le.mpr hr]

/-- Vanishing of `cosineKernel1D` for `2 ≤ |r|` (including `r = ±2`). -/
theorem cosineKernel1D_eq_zero_of_ge {r : ℝ} (hr : 2 ≤ |r|) : cosineKernel1D r = 0 := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
    · simp [cosineKernel1D_apply]
    · rw [cosineKernel1D_neg]; simp [cosineKernel1D_apply]
  · exact cosineKernel1D_eq_zero_of_gt hlt

/-- Compact support of `cosineKernel1D` on `ℝ`. -/
theorem hasCompactSupport_cosineKernel1D : HasCompactSupport cosineKernel1D :=
  hasCompactSupport_of_eq_zero_gt fun _ ↦ cosineKernel1D_eq_zero_of_gt

/-- Nonnegativity of `cosineKernel1D` everywhere on `ℝ`. -/
theorem cosineKernel1D_nonneg (r : ℝ) : 0 ≤ cosineKernel1D r := by
  rw [cosineKernel1D_apply]; split_ifs
  · linarith [Real.neg_one_le_cos (Real.pi * r / 2)]
  · exact le_rfl

/-- Continuity of `cosineKernel1D` everywhere on `ℝ`. -/
theorem continuous_cosineKernel1D : Continuous cosineKernel1D := by
  let g : ℝ → ℝ := fun r ↦ (1 + Real.cos (Real.pi * r / 2)) / 4
  have hg : Continuous g := by fun_prop
  have h1 : ContinuousOn cosineKernel1D (Set.Iic (-2 : ℝ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ by
      have hle : r ≤ -2 := Set.mem_Iic.mp hr
      exact cosineKernel1D_eq_zero_of_ge (by rw [abs_of_nonpos (by linarith)]; linarith)
  have h2 : ContinuousOn cosineKernel1D (Set.Icc (-2 : ℝ) 2) :=
    hg.continuousOn.congr fun r hr ↦ by
      simp only [cosineKernel1D_apply, abs_le.mpr hr, ↓reduceIte, g]
  have h3 : ContinuousOn cosineKernel1D (Set.Ici (2 : ℝ)) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ by
      have hge : 2 ≤ r := Set.mem_Ici.mp hr
      exact cosineKernel1D_eq_zero_of_ge (by rw [abs_of_nonneg (by linarith)]; exact hge)
  have h123 := (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed
    h3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Set.Iic (-2 : ℝ) ∪ Set.Icc (-2 : ℝ) 2) ∪ Set.Ici (2 : ℝ) = Set.univ := by
    ext r; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt r (-2) with hlo | hlo
    · exact Or.inl (Or.inl hlo)
    · exact (le_or_gt r 2).imp (fun hhi ↦ Or.inr ⟨hlo.le, hhi⟩) le_of_lt
  rw [huniv] at h123; exact continuousOn_univ.mp h123

/-- Exact partition of unity for `cosineKernel1D` on `[0, 1]`:
`φ(r + 1) + φ(r) + φ(r - 1) + φ(r - 2) = 1`. -/
theorem cosineKernel1D_partition_of_unity {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    cosineKernel1D (r + 1) + cosineKernel1D r + cosineKernel1D (r - 1) +
      cosineKernel1D (r - 2) = 1 := by
  have h1 : |r + 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |r| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : |r - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h4 : |r - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [cosineKernel1D_apply, h1, h2, h3, h4, ↓reduceIte]
  rw [show Real.pi * (r + 1) / 2 = Real.pi * r / 2 + Real.pi / 2 by ring,
    show Real.pi * (r - 1) / 2 = Real.pi * r / 2 - Real.pi / 2 by ring,
    show Real.pi * (r - 2) / 2 = Real.pi * r / 2 - Real.pi by ring,
    Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_sub_pi]; ring

/-! ### 4. 4-Point Cubic B-Spline Discrete Delta Kernel -/

/-- One-dimensional 4-point cubic B-spline discrete delta kernel `B₃`. -/
def cubicBSpline1D (r : ℝ) : ℝ :=
  if |r| ≤ 1 then (4 - 6 * r ^ 2 + 3 * |r| ^ 3) / 6
  else if |r| ≤ 2 then (2 - |r|) ^ 3 / 6 else 0

theorem cubicBSpline1D_def :
    cubicBSpline1D = fun r ↦
      if |r| ≤ 1 then (4 - 6 * r ^ 2 + 3 * |r| ^ 3) / 6
      else if |r| ≤ 2 then (2 - |r|) ^ 3 / 6 else 0 := by rfl

@[simp, grind =]
theorem cubicBSpline1D_apply (r : ℝ) :
    cubicBSpline1D r =
      if |r| ≤ 1 then (4 - 6 * r ^ 2 + 3 * |r| ^ 3) / 6
      else if |r| ≤ 2 then (2 - |r|) ^ 3 / 6 else 0 := by rfl

/-- Evenness of `cubicBSpline1D`: `cubicBSpline1D (-r) = cubicBSpline1D r`. -/
theorem cubicBSpline1D_neg (r : ℝ) : cubicBSpline1D (-r) = cubicBSpline1D r := by
  simp [cubicBSpline1D_apply]

/-- Compact support vanishing of `cubicBSpline1D` outside `[-2, 2]`. -/
theorem cubicBSpline1D_eq_zero_of_gt {r : ℝ} (hr : 2 < |r|) : cubicBSpline1D r = 0 := by
  rw [cubicBSpline1D_apply]; split_ifs <;> linarith

/-- Vanishing of `cubicBSpline1D` for `2 ≤ |r|` (including `r = ±2`). -/
theorem cubicBSpline1D_eq_zero_of_ge {r : ℝ} (hr : 2 ≤ |r|) : cubicBSpline1D r = 0 := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · rw [cubicBSpline1D_apply]; split_ifs with h1 h2
    · linarith
    · rw [← heq]; norm_num
    · rfl
  · exact cubicBSpline1D_eq_zero_of_gt hlt

/-- Compact support of `cubicBSpline1D` on `ℝ`. -/
theorem hasCompactSupport_cubicBSpline1D : HasCompactSupport cubicBSpline1D :=
  hasCompactSupport_of_eq_zero_gt fun _ ↦ cubicBSpline1D_eq_zero_of_gt

/-- Nonnegativity of `cubicBSpline1D` everywhere on `ℝ`. -/
theorem cubicBSpline1D_nonneg (r : ℝ) : 0 ≤ cubicBSpline1D r := by
  rw [cubicBSpline1D_apply]; split_ifs with h1 h2
  · have hpoly : 4 - 6 * r ^ 2 + 3 * |r| ^ 3 =
        1 + 3 * (1 - |r|) * (1 + |r| * (1 - |r|)) := by rw [← sq_abs r]; ring
    have hrem : 0 ≤ 1 - |r| := sub_nonneg.mpr h1
    rw [hpoly]; positivity
  · have hrem : 0 ≤ 2 - |r| := sub_nonneg.mpr h2
    positivity
  · exact le_rfl

private lemma cubicBSpline1D_eq_outer_of_mem_Icc {r : ℝ} (hlo : 1 ≤ |r|) (hhi : |r| ≤ 2) :
    cubicBSpline1D r = (2 - |r|) ^ 3 / 6 := by
  rw [cubicBSpline1D_apply]
  rcases eq_or_lt_of_le hlo with heq | hlt
  · have h1 : |r| ≤ 1 := by linarith
    have hsq : r ^ 2 = 1 := by rw [← sq_abs, ← heq]; norm_num
    simp only [h1, ↓reduceIte]; rw [hsq, ← heq]; norm_num
  · simp only [not_le.mpr hlt, hhi, ↓reduceIte]

private lemma cubicBSpline1D_quad_eval {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    cubicBSpline1D (r + 1) = (1 - r) ^ 3 / 6 ∧
      cubicBSpline1D r = (4 - 6 * r ^ 2 + 3 * r ^ 3) / 6 ∧
      cubicBSpline1D (r - 1) = (4 - 6 * (r - 1) ^ 2 + 3 * (1 - r) ^ 3) / 6 ∧
      cubicBSpline1D (r - 2) = r ^ 3 / 6 := by
  have hp_abs : |r + 1| = r + 1 := abs_of_nonneg (by linarith)
  have hm1_abs : |r - 1| = 1 - r := by rw [abs_of_nonpos (by linarith)]; ring
  have hm2_abs : |r - 2| = 2 - r := by rw [abs_of_nonpos (by linarith)]; ring
  have h1 := cubicBSpline1D_eq_outer_of_mem_Icc (r := r + 1)
    (by linarith [hp_abs]) (by linarith [hp_abs])
  have h4 := cubicBSpline1D_eq_outer_of_mem_Icc (r := r - 2)
    (by linarith [hm2_abs]) (by linarith [hm2_abs])
  refine ⟨by rw [hp_abs] at h1; linarith [show (2 - (r + 1)) ^ 3 / 6 = (1 - r) ^ 3 / 6 by ring],
    ?_, ?_, by rw [hm2_abs] at h4; linarith [show (2 - (2 - r)) ^ 3 / 6 = r ^ 3 / 6 by ring]⟩
  · have hr_abs : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr₁⟩
    simp only [cubicBSpline1D_apply, hr_abs, ↓reduceIte]; rw [abs_of_nonneg hr₀]
  · have hm_le : |r - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [cubicBSpline1D_apply, hm_le, ↓reduceIte]; rw [hm1_abs]

/-- Exact partition of unity for `cubicBSpline1D` on `[0, 1]`:
`B₃(r + 1) + B₃(r) + B₃(r - 1) + B₃(r - 2) = 1`. -/
theorem cubicBSpline1D_partition_of_unity {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    cubicBSpline1D (r + 1) + cubicBSpline1D r + cubicBSpline1D (r - 1) +
      cubicBSpline1D (r - 2) = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := cubicBSpline1D_quad_eval hr₀ hr₁; rw [h1, h2, h3, h4]; ring

/-- Exact first-moment vanishing for `cubicBSpline1D` on `[0, 1]`:
`(r + 1) * B₃(r + 1) + r * B₃(r) + (r - 1) * B₃(r - 1) + (r - 2) * B₃(r - 2) = 0`. -/
theorem cubicBSpline1D_first_moment {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (r + 1) * cubicBSpline1D (r + 1) + r * cubicBSpline1D r +
      (r - 1) * cubicBSpline1D (r - 1) + (r - 2) * cubicBSpline1D (r - 2) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := cubicBSpline1D_quad_eval hr₀ hr₁; rw [h1, h2, h3, h4]; ring

/-! ### 5. 1D and 3D Integer-Grid Partition of Unity -/

/-- **1D integer-grid partition of unity.** If `φ : ℝ → ℝ` vanishes for `2 ≤ |t|` and satisfies
the 4-point stencil sum on `[0, 1]`, then summing `φ (r - m)` over any finite integer set `I`
containing `{⌊r⌋ - 1, ⌊r⌋, ⌊r⌋ + 1, ⌊r⌋ + 2}` equals `1`. -/
theorem sum_kernel1D_eq_one {φ : ℝ → ℝ} (hsupp : ∀ t : ℝ, 2 ≤ |t| → φ t = 0)
    (hpou : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → φ (s + 1) + φ s + φ (s - 1) + φ (s - 2) = 1)
    (r : ℝ) {I : Finset ℤ} (hI : ∀ m : ℤ, ⌊r⌋ - 1 ≤ m → m ≤ ⌊r⌋ + 2 → m ∈ I) :
    ∑ m ∈ I, φ (r - (m : ℝ)) = 1 := by
  let S : Finset ℤ := {⌊r⌋ - 1, ⌊r⌋, ⌊r⌋ + 1, ⌊r⌋ + 2}
  have hsub : S ⊆ I := fun m hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm; exact hI m (by omega) (by omega)
  have hzero : ∀ m ∈ I, m ∉ S → φ (r - (m : ℝ)) = 0 := fun m _ hm ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hle := Int.floor_le r; have hlt := Int.lt_floor_add_one r
    rcases (by omega : m ≤ ⌊r⌋ - 2 ∨ ⌊r⌋ + 3 ≤ m) with hlo | hhi
    · have hm' : (m : ℝ) ≤ (⌊r⌋ : ℝ) - 2 := by exact_mod_cast hlo
      exact hsupp _ (le_trans (by linarith) (le_abs_self _))
    · have hm' : (⌊r⌋ : ℝ) + 3 ≤ (m : ℝ) := by exact_mod_cast hhi
      exact hsupp _ (le_trans (by linarith) (neg_le_abs _))
  rw [← Finset.sum_subset hsub hzero]
  have hd1 : ⌊r⌋ - 1 ∉ ({⌊r⌋, ⌊r⌋ + 1, ⌊r⌋ + 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hd2 : ⌊r⌋ ∉ ({⌊r⌋ + 1, ⌊r⌋ + 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hd3 : ⌊r⌋ + 1 ∉ ({⌊r⌋ + 2} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  simp only [S, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
    Finset.sum_singleton, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat]
  rw [show r - ((⌊r⌋ : ℝ) - 1) = (r - ⌊r⌋) + 1 by ring,
    show r - ((⌊r⌋ : ℝ) + 1) = (r - ⌊r⌋) - 1 by ring,
    show r - ((⌊r⌋ : ℝ) + 2) = (r - ⌊r⌋) - 2 by ring]
  linarith [hpou (r - ⌊r⌋) (sub_nonneg.mpr (Int.floor_le r)) (by linarith [Int.lt_floor_add_one r])]

/-- 1D integer-grid partition of unity for `romaKernel1D` on any finite set containing
`{⌊r⌋ - 1, ⌊r⌋, ⌊r⌋ + 1, ⌊r⌋ + 2}`. -/
theorem sum_romaKernel1D_eq_one (r : ℝ) {I : Finset ℤ}
    (hI : ∀ m : ℤ, ⌊r⌋ - 1 ≤ m → m ≤ ⌊r⌋ + 2 → m ∈ I) :
    ∑ m ∈ I, romaKernel1D (r - (m : ℝ)) = 1 := by
  refine sum_kernel1D_eq_one (φ := romaKernel1D)
    (fun t ht ↦ romaKernel1D_eq_zero_of_ge (by linarith)) (fun s hs0 hs1 ↦ ?_) r hI
  by_cases hhalf : s ≤ 1 / 2
  · rw [romaKernel1D_eq_zero_of_ge (r := s - 2) (le_trans (by linarith) (neg_le_abs _)), add_zero]
    exact romaKernel1D_partition_of_unity (by linarith) hhalf
  · rw [romaKernel1D_eq_zero_of_ge (r := s + 1) (le_trans (by linarith) (le_abs_self _)), zero_add]
    have hp := romaKernel1D_partition_of_unity (r := s - 1) (by linarith) (by linarith)
    rwa [show s - 1 + 1 = s by ring, show s - 1 - 1 = s - 2 by ring] at hp

/-- 1D integer-grid partition of unity for `cosineKernel1D` on any finite set containing
`{⌊r⌋ - 1, ⌊r⌋, ⌊r⌋ + 1, ⌊r⌋ + 2}`. -/
theorem sum_cosineKernel1D_eq_one (r : ℝ) {I : Finset ℤ}
    (hI : ∀ m : ℤ, ⌊r⌋ - 1 ≤ m → m ≤ ⌊r⌋ + 2 → m ∈ I) :
    ∑ m ∈ I, cosineKernel1D (r - (m : ℝ)) = 1 :=
  sum_kernel1D_eq_one (φ := cosineKernel1D) (fun _ ht ↦ cosineKernel1D_eq_zero_of_ge ht)
    (fun _ h0 h1 ↦ cosineKernel1D_partition_of_unity h0 h1) r hI

/-- 1D integer-grid partition of unity for `cubicBSpline1D` on any finite set containing
`{⌊r⌋ - 1, ⌊r⌋, ⌊r⌋ + 1, ⌊r⌋ + 2}`. -/
theorem sum_cubicBSpline1D_eq_one (r : ℝ) {I : Finset ℤ}
    (hI : ∀ m : ℤ, ⌊r⌋ - 1 ≤ m → m ≤ ⌊r⌋ + 2 → m ∈ I) :
    ∑ m ∈ I, cubicBSpline1D (r - (m : ℝ)) = 1 :=
  sum_kernel1D_eq_one (φ := cubicBSpline1D) (fun _ ht ↦ cubicBSpline1D_eq_zero_of_ge ht)
    (fun _ h0 h1 ↦ cubicBSpline1D_partition_of_unity h0 h1) r hI

/-- **3D integer-grid partition of unity.** For an even 1D kernel `φ`, positive grid spacing
`h > 0`, and coordinate index boxes `Ia : Fin 3 → Finset ℤ` on which the 1D shifted sums equal
`1`, the `h³`-weighted sum of `tensorKernel3D φ h` over `Fintype.piFinset Ia` equals `1`. -/
theorem sum_tensorKernel3D_eq_one {φ : ℝ → ℝ} (heven : ∀ t, φ (-t) = φ t)
    {h : ℝ} (hh : 0 < h) (Ia : Fin 3 → Finset ℤ) (X : EuclideanSpace ℝ (Fin 3))
    (h1d : ∀ a : Fin 3, ∑ m ∈ Ia a, φ (X a / h - (m : ℝ)) = 1) :
    h ^ 3 * ∑ m ∈ Fintype.piFinset Ia,
      tensorKernel3D φ h (WithLp.toLp 2 (fun a : Fin 3 ↦ h * (m a : ℝ)) - X) = 1 := by
  have hterm : ∀ m : Fin 3 → ℤ,
      tensorKernel3D φ h (WithLp.toLp 2 (fun a : Fin 3 ↦ h * (m a : ℝ)) - X) =
        h ^ (-3 : ℤ) * ∏ a : Fin 3, φ (X a / h - (m a : ℝ)) := fun m ↦ by
    have hcoord : ∀ a : Fin 3,
        φ ((WithLp.toLp 2 (fun b : Fin 3 ↦ h * (m b : ℝ)) - X) a / h) =
          φ (X a / h - (m a : ℝ)) := fun a ↦ by
      have hsub : (WithLp.toLp 2 (fun b : Fin 3 ↦ h * (m b : ℝ)) - X) a =
          h * (m a : ℝ) - X a := rfl
      have hdiv : (h * (m a : ℝ) - X a) / h = -(X a / h - (m a : ℝ)) := by
        field_simp [hh.ne']; ring
      rw [hsub, hdiv, heven]
    rw [tensorKernel3D_apply, Fin.prod_univ_three, hcoord 0, hcoord 1, hcoord 2]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hprod : ∑ m ∈ Fintype.piFinset Ia, ∏ a : Fin 3, φ (X a / h - (m a : ℝ)) =
      ∏ a : Fin 3, ∑ k ∈ Ia a, φ (X a / h - (k : ℝ)) := by
    rw [Finset.prod_sum, Finset.sum_univ_pi]
    exact Finset.sum_congr rfl fun m _ ↦
      (Finset.prod_attach Finset.univ (fun a ↦ φ (X a / h - (m a : ℝ)))).symm
  rw [hprod, Finset.prod_eq_one fun a _ ↦ h1d a, mul_one, ← zpow_natCast, ← zpow_add₀ hh.ne']
  simp

end Papers.arxiv_2108_09396

end

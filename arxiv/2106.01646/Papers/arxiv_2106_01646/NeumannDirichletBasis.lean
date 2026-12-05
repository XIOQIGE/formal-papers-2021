module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2106_01646.SobolevDuals

import PaperLib.Analysis.Fourier.ModifiedHilbert
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Neumann Cosine and Dirichlet Sine Orthonormal Bases on `(0, T)` and Volterra Identities

Orthonormal Hilbert bases `neumannCosBasis` and `dirichletSinBasis` of `L^2(0, T)` formed by
the Neumann cosine eigenfunctions `c_k^{N}` and Dirichlet sine eigenfunctions `s_k^{D}`, together
with `constInterval` and integration-by-parts spectral identities under `volterraL2` and
`backwardVolterraL2`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_01646.neumannFreq`, `Papers.arxiv_2106_01646.dirichletFreq`,
  `Papers.arxiv_2106_01646.neumannCosFun`, `Papers.arxiv_2106_01646.dirichletSinFun`,
  `Papers.arxiv_2106_01646.neumannCosLp`, `Papers.arxiv_2106_01646.dirichletSinLp`,
  `Papers.arxiv_2106_01646.dirichletSinBasis`, `Papers.arxiv_2106_01646.neumannCosBasis`.
* `Papers.arxiv_2106_01646.constInterval`,
  `Papers.arxiv_2106_01646.backwardVolterraL2_neumannCosLp_succ`,
  `Papers.arxiv_2106_01646.backwardVolterraL2_dirichletSinLp`,
  `Papers.arxiv_2106_01646.neumannCosBasis_repr_volterraL2_succ`,
  `Papers.arxiv_2106_01646.neumannCosBasis_repr_add_volterraL2_succ`,
  `Papers.arxiv_2106_01646.dirichletSinBasis_repr_volterraL2`.

## Source correspondence

* `paper.tex`, Sections 2 and 5.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Neumann Cosine and Dirichlet Sine Eigenfunctions on `(0, T)` -/

section Eigenfunctions

/-- The `k`-th Neumann cosine angular frequency `k \pi / T` on `(0, T)`. -/
def neumannFreq (T : ℝ) (k : ℕ) : ℝ := (k : ℝ) * Real.pi / T

/-- Definitional expansion of `neumannFreq`. -/
theorem neumannFreq_def (T : ℝ) (k : ℕ) : neumannFreq T k = (k : ℝ) * Real.pi / T := by rfl

@[simp]
theorem neumannFreq_zero (T : ℝ) : neumannFreq T 0 = 0 := by simp [neumannFreq_def]

/-- Nonnegativity of `neumannFreq T k` for `T > 0`. -/
theorem neumannFreq_nonneg {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 ≤ neumannFreq T k := by
  rw [neumannFreq_def]; positivity

/-- Positivity of `neumannFreq T k` for `T > 0` and `k > 0`. -/
theorem neumannFreq_pos_of_pos {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 0 < k) :
    0 < neumannFreq T k := by
  rw [neumannFreq_def]; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; positivity

/-- Successor formula for `neumannFreq`. -/
theorem neumannFreq_succ (T : ℝ) (k : ℕ) :
    neumannFreq T (k + 1) = ((k : ℝ) + 1) * Real.pi / T := by
  rw [neumannFreq_def]; push_cast; rfl

/-- The `k`-th Dirichlet sine angular frequency `(k + 1) \pi / T` on `(0, T)`. -/
def dirichletFreq (T : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) * Real.pi / T

/-- Definitional expansion of `dirichletFreq`. -/
theorem dirichletFreq_def (T : ℝ) (k : ℕ) :
    dirichletFreq T k = ((k : ℝ) + 1) * Real.pi / T := by rfl

/-- Positivity of `dirichletFreq T k` for `T > 0`. -/
theorem dirichletFreq_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < dirichletFreq T k := by
  rw [dirichletFreq_def]; positivity

/-- Identification `neumannFreq T (k + 1) = dirichletFreq T k`. -/
theorem neumannFreq_succ_eq_dirichletFreq (T : ℝ) (k : ℕ) :
    neumannFreq T (k + 1) = dirichletFreq T k := by rw [neumannFreq_succ, dirichletFreq_def]

/-- The `L^2(0, T)`-normalized `k`-th Neumann cosine eigenfunction: `√(1 / T)` for `k = 0` and
`√(2 / T) cos (k \pi t / T)` for `k ≥ 1`. -/
def neumannCosFun (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then Real.sqrt (1 / T)
  else Real.sqrt (2 / T) * Real.cos ((k : ℝ) * Real.pi * t / T)

/-- Definitional expansion of `neumannCosFun`. -/
theorem neumannCosFun_def (T : ℝ) (k : ℕ) (t : ℝ) :
    neumannCosFun T k t = if k = 0 then Real.sqrt (1 / T)
      else Real.sqrt (2 / T) * Real.cos ((k : ℝ) * Real.pi * t / T) := by rfl

@[simp]
theorem neumannCosFun_zero (T t : ℝ) : neumannCosFun T 0 t = Real.sqrt (1 / T) := by
  simp [neumannCosFun_def]

@[simp]
theorem neumannCosFun_succ (T : ℝ) (k : ℕ) (t : ℝ) :
    neumannCosFun T (k + 1) t =
      Real.sqrt (2 / T) * Real.cos (((k : ℝ) + 1) * Real.pi * t / T) := by
  rw [neumannCosFun_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
  push_cast; rfl

/-- The `L^2(0, T)`-normalized `k`-th Dirichlet sine eigenfunction
`√(2 / T) sin ((k + 1) \pi t / T)`. -/
def dirichletSinFun (T : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / T) * Real.sin (((k : ℝ) + 1) * Real.pi * t / T)

/-- Definitional expansion of `dirichletSinFun`. -/
theorem dirichletSinFun_def (T : ℝ) (k : ℕ) (t : ℝ) :
    dirichletSinFun T k t = Real.sqrt (2 / T) * Real.sin (((k : ℝ) + 1) * Real.pi * t / T) := by
  rfl

private theorem neumannCosFun_succ_eq_freq (T : ℝ) (k : ℕ) (t : ℝ) :
    neumannCosFun T (k + 1) t = Real.sqrt (2 / T) * Real.cos (dirichletFreq T k * t) := by
  rw [neumannCosFun_succ, dirichletFreq_def]; ring_nf

private theorem dirichletSinFun_eq_freq (T : ℝ) (k : ℕ) (t : ℝ) :
    dirichletSinFun T k t = Real.sqrt (2 / T) * Real.sin (dirichletFreq T k * t) := by
  rw [dirichletSinFun_def, dirichletFreq_def]; ring_nf

/-- Continuity of `neumannCosFun T k`. -/
@[fun_prop]
theorem continuous_neumannCosFun (T : ℝ) (k : ℕ) : Continuous (neumannCosFun T k) := by
  cases k with
  | zero =>
    rw [show neumannCosFun T 0 = fun _ ↦ Real.sqrt (1 / T) from funext (neumannCosFun_zero T)]
    exact continuous_const
  | succ k =>
    rw [show neumannCosFun T (k + 1) =
      fun t ↦ Real.sqrt (2 / T) * Real.cos (dirichletFreq T k * t) from
        funext (neumannCosFun_succ_eq_freq T k)]
    fun_prop

/-- Continuity of `dirichletSinFun T k`. -/
@[fun_prop]
theorem continuous_dirichletSinFun (T : ℝ) (k : ℕ) : Continuous (dirichletSinFun T k) := by
  rw [show dirichletSinFun T k = fun t ↦ Real.sqrt (2 / T) * Real.sin (dirichletFreq T k * t)
    from funext (dirichletSinFun_eq_freq T k)]
  fun_prop

/-- Pointwise derivative `d/dt (neumannCosFun T (k + 1) t) =
-(dirichletFreq T k * dirichletSinFun T k t)`. -/
theorem hasDerivAt_neumannCosFun_succ (T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (neumannCosFun T (k + 1)) (-(dirichletFreq T k * dirichletSinFun T k t)) t := by
  rw [show neumannCosFun T (k + 1) = fun s ↦ Real.sqrt (2 / T) * Real.cos (dirichletFreq T k * s)
    from funext (neumannCosFun_succ_eq_freq T k)]
  refine (((Real.hasDerivAt_cos (dirichletFreq T k * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (dirichletFreq T k))).const_mul
    (Real.sqrt (2 / T))).congr_deriv (by rw [dirichletSinFun_eq_freq]; ring)

/-- Pointwise derivative `d/dt (dirichletSinFun T k t) =
dirichletFreq T k * neumannCosFun T (k + 1) t`. -/
theorem hasDerivAt_dirichletSinFun (T : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (dirichletSinFun T k) (dirichletFreq T k * neumannCosFun T (k + 1) t) t := by
  rw [show dirichletSinFun T k = fun s ↦ Real.sqrt (2 / T) * Real.sin (dirichletFreq T k * s)
    from funext (dirichletSinFun_eq_freq T k)]
  refine (((Real.hasDerivAt_sin (dirichletFreq T k * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (dirichletFreq T k))).const_mul
    (Real.sqrt (2 / T))).congr_deriv (by rw [neumannCosFun_succ_eq_freq]; ring)

@[simp]
theorem dirichletSinFun_zero (T : ℝ) (k : ℕ) : dirichletSinFun T k 0 = 0 := by
  simp [dirichletSinFun_def]

@[simp]
theorem dirichletSinFun_self (T : ℝ) (k : ℕ) : dirichletSinFun T k T = 0 := by
  by_cases hT : T = 0
  · subst hT; simp [dirichletSinFun_def]
  · rw [dirichletSinFun_def, mul_div_cancel_right₀ _ hT]
    simp [show Real.sin (((k : ℝ) + 1) * Real.pi) = 0 by
      simpa [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (k + 1)]

end Eigenfunctions

/-! ### 2. `L^2(0, T)` Embeddings, Orthonormality, and Dirichlet Basis -/

section OrthonormalBases

/-- Square-integrability of `neumannCosFun T k` on `(0, T)`. -/
theorem memLp_neumannCosFun {T : ℝ} (hT : 0 < T) (k : ℕ) :
    MemLp (neumannCosFun T k) 2 (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  have hpos : 0 < Real.sqrt (2 / T) := Real.sqrt_pos.mpr (div_pos zero_lt_two hT)
  refine MemLp.of_bound (continuous_neumannCosFun T k).aestronglyMeasurable
    (Real.sqrt (2 / T)) (Filter.Eventually.of_forall fun t ↦ ?_)
  cases k with
  | zero =>
    rw [neumannCosFun_zero, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right one_le_two hT.le)
  | succ k =>
    rw [neumannCosFun_succ, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_right hpos.le (Real.abs_cos_le_one _)

/-- Square-integrability of `dirichletSinFun T k` on `(0, T)`. -/
theorem memLp_dirichletSinFun {T : ℝ} (hT : 0 < T) (k : ℕ) :
    MemLp (dirichletSinFun T k) 2 (volume.restrict (Ioo 0 T)) := by
  have hpos : 0 < Real.sqrt (2 / T) := Real.sqrt_pos.mpr (div_pos zero_lt_two hT)
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  refine MemLp.of_bound (continuous_dirichletSinFun T k).aestronglyMeasurable
    (Real.sqrt (2 / T)) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [dirichletSinFun_def, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  exact mul_le_of_le_one_right hpos.le (Real.abs_sin_le_one _)

/-- The `k`-th normalized Neumann cosine mode as an element of `L^2(0, T)`. -/
def neumannCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) : L2Interval T :=
  (memLp_neumannCosFun hT k).toLp (neumannCosFun T k)

/-- The `k`-th normalized Dirichlet sine mode as an element of `L^2(0, T)`. -/
def dirichletSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) : L2Interval T :=
  (memLp_dirichletSinFun hT k).toLp (dirichletSinFun T k)

/-- Almost-everywhere representative of `neumannCosLp hT k` on `(0, T)`. -/
theorem coeFn_neumannCosLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (neumannCosLp hT k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] neumannCosFun T k :=
  (memLp_neumannCosFun hT k).coeFn_toLp

/-- Almost-everywhere representative of `dirichletSinLp hT k` on `(0, T)`. -/
theorem coeFn_dirichletSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    (dirichletSinLp hT k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] dirichletSinFun T k :=
  (memLp_dirichletSinFun hT k).coeFn_toLp

private theorem integral_cos_int_mul_pi_div {T : ℝ} (hT : 0 < T) {m : ℤ} (hm : m ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos ((m : ℝ) * Real.pi / T * t) = 0 := by
  have hc : (m : ℝ) * Real.pi / T ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero) hT.ne'
  have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) hc (a := 0) (b := T)
  rwa [mul_zero, div_mul_cancel₀ _ hT.ne', integral_cos, Real.sin_zero, sub_zero,
    Real.sin_int_mul_pi, smul_zero] at h

private theorem integral_cos_succ_mul_pi_div {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ∫ t in (0 : ℝ)..T, Real.cos (((k : ℝ) + 1) * Real.pi * t / T) = 0 := by
  convert integral_cos_int_mul_pi_div hT (m := (k : ℤ) + 1) (by omega) using 3 with t
  push_cast; ring

private theorem integral_cos_diff_add_dirichlet {T : ℝ} (hT : 0 < T) (k l : ℕ) (s : ℝ) :
    ∫ t in (0 : ℝ)..T,
      (Real.cos ((dirichletFreq T k - dirichletFreq T l) * t) +
        s * Real.cos ((dirichletFreq T k + dirichletFreq T l) * t)) / 2 =
      if k = l then T / 2 else 0 := by
  have hdiff : dirichletFreq T k - dirichletFreq T l =
      (((k : ℤ) - l : ℤ) : ℝ) * Real.pi / T := by
    rw [dirichletFreq_def, dirichletFreq_def]; push_cast; field_simp [hT.ne']; ring
  have hsum : dirichletFreq T k + dirichletFreq T l =
      (((k : ℤ) + l + 2 : ℤ) : ℝ) * Real.pi / T := by
    rw [dirichletFreq_def, dirichletFreq_def]; push_cast; field_simp [hT.ne']; ring
  rw [hdiff, hsum, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,
    integral_cos_int_mul_pi_div hT (m := (k : ℤ) + l + 2) (by omega), mul_zero, add_zero]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp only [hkl, ↓reduceIte]
    rw [integral_cos_int_mul_pi_div hT (m := (k : ℤ) - l) (by omega), zero_div]

private theorem inner_eq_integral_of_ae {T : ℝ} (hT : 0 < T) {u v : L2Interval T} {f g : ℝ → ℝ}
    (hu : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] f)
    (hv : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] g) :
    ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..T, f t * g t := by
  rw [inner_eq_intervalIntegral_L2 hT, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with t htu htv; rw [htu, htv]

/-- Exact `L^2(0, T)` orthonormality of the normalized Neumann cosine functions. -/
theorem integral_neumannCosFun_mul {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ∫ t in (0 : ℝ)..T, neumannCosFun T k t * neumannCosFun T l t = if k = l then 1 else 0 := by
  cases k with
  | zero =>
    cases l with
    | zero =>
      simp only [neumannCosFun_zero, ↓reduceIte, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      rw [← sq, Real.sq_sqrt (by positivity), mul_one_div_cancel hT.ne']
    | succ j =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, neumannCosFun_zero, neumannCosFun_succ,
        ← mul_assoc, intervalIntegral.integral_const_mul, integral_cos_succ_mul_pi_div hT j,
        mul_zero]
  | succ i =>
    cases l with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, neumannCosFun_succ, neumannCosFun_zero]
      simp_rw [mul_right_comm _ (Real.cos _), intervalIntegral.integral_const_mul,
        integral_cos_succ_mul_pi_div hT i, mul_zero]
    | succ j =>
      have hpt : ∀ t : ℝ, neumannCosFun T (i + 1) t * neumannCosFun T (j + 1) t = (2 / T) *
          ((Real.cos ((dirichletFreq T i - dirichletFreq T j) * t) +
            1 * Real.cos ((dirichletFreq T i + dirichletFreq T j) * t)) / 2) := fun t ↦ by
        rw [neumannCosFun_succ_eq_freq, neumannCosFun_succ_eq_freq, sub_mul, add_mul,
          Real.cos_sub, Real.cos_add]
        linear_combination (Real.cos (dirichletFreq T i * t) * Real.cos (dirichletFreq T j * t)) *
          Real.mul_self_sqrt (div_nonneg zero_le_two hT.le)
      simp_rw [hpt, intervalIntegral.integral_const_mul, integral_cos_diff_add_dirichlet hT i j 1]
      by_cases hij : i = j
      · subst hij; simp [hT.ne']
      · simp [hij]

/-- Exact `L^2(0, T)` orthonormality of the normalized Dirichlet sine functions. -/
theorem integral_dirichletSinFun_mul {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ∫ t in (0 : ℝ)..T, dirichletSinFun T k t * dirichletSinFun T l t =
      if k = l then 1 else 0 := by
  have hpt : ∀ t : ℝ, dirichletSinFun T k t * dirichletSinFun T l t = (2 / T) *
      ((Real.cos ((dirichletFreq T k - dirichletFreq T l) * t) +
        (-1 : ℝ) * Real.cos ((dirichletFreq T k + dirichletFreq T l) * t)) / 2) := fun t ↦ by
    rw [dirichletSinFun_eq_freq, dirichletSinFun_eq_freq, sub_mul, add_mul,
      Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (dirichletFreq T k * t) * Real.sin (dirichletFreq T l * t)) *
      Real.mul_self_sqrt (div_nonneg zero_le_two hT.le)
  simp_rw [hpt, intervalIntegral.integral_const_mul, integral_cos_diff_add_dirichlet hT k l (-1)]
  by_cases hkl : k = l
  · subst hkl; simp [hT.ne']
  · simp [hkl]

/-- Inner product of two normalized Neumann cosine modes in `L^2(0, T)`. -/
theorem inner_neumannCosLp {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ⟪neumannCosLp hT k, neumannCosLp hT l⟫_ℝ = if k = l then 1 else 0 := by
  rw [inner_eq_integral_of_ae hT (coeFn_neumannCosLp hT k) (coeFn_neumannCosLp hT l),
    integral_neumannCosFun_mul hT k l]

/-- Inner product of two normalized Dirichlet sine modes in `L^2(0, T)`. -/
theorem inner_dirichletSinLp {T : ℝ} (hT : 0 < T) (k l : ℕ) :
    ⟪dirichletSinLp hT k, dirichletSinLp hT l⟫_ℝ = if k = l then 1 else 0 := by
  rw [inner_eq_integral_of_ae hT (coeFn_dirichletSinLp hT k) (coeFn_dirichletSinLp hT l),
    integral_dirichletSinFun_mul hT k l]

/-- The normalized Neumann cosine modes form an orthonormal family in `L^2(0, T)`. -/
theorem orthonormal_neumannCosLp {T : ℝ} (hT : 0 < T) : Orthonormal ℝ (neumannCosLp hT) :=
  orthonormal_iff_ite.mpr (inner_neumannCosLp hT)

/-- The normalized Dirichlet sine modes form an orthonormal family in `L^2(0, T)`. -/
theorem orthonormal_dirichletSinLp {T : ℝ} (hT : 0 < T) : Orthonormal ℝ (dirichletSinLp hT) :=
  orthonormal_iff_ite.mpr (inner_dirichletSinLp hT)

/-- Completeness of the Dirichlet sine system in `L^2(0, T)`: any square-integrable function
orthogonal to all `dirichletSinFun T k` vanishes almost everywhere on `(0, T)`. -/
theorem ae_eq_zero_of_forall_integral_mul_dirichletSinFun_eq_zero {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, g t * dirichletSinFun T k t = 0) :
    g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  have hsin : ∀ m : ℕ, 0 < m →
      ∫ t in (0 : ℝ)..T, g t * Real.sin ((m : ℝ) * Real.pi * (t - 0) / (T - 0)) = 0 := by
    intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hk := h k
    have heq : ∫ t in (0 : ℝ)..T, g t * dirichletSinFun T k t = Real.sqrt (2 / T) *
        ∫ t in (0 : ℝ)..T, g t * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * (t - 0) / (T - 0)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with t; rw [dirichletSinFun_def]; push_cast; simp only [sub_zero]; ring
    rw [heq, mul_eq_zero] at hk
    exact hk.resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  have hgIoc : MemLp g 2 (volume.restrict (Ioc 0 T)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hzero :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hgIoc.integrable one_le_two) hsin
  rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hzero

private theorem eq_zero_of_orthogonal_integral {T : ℝ} (hT : 0 < T) {f : ℕ → ℝ → ℝ}
    {b : ℕ → L2Interval T} (hb : ∀ k, (b k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] f k)
    (hcomp : ∀ (g : ℝ → ℝ), MemLp g 2 (volume.restrict (Ioo 0 T)) →
      (∀ k, ∫ t in (0 : ℝ)..T, g t * f k t = 0) → g =ᵐ[volume.restrict (Ioo 0 T)] 0)
    (u : L2Interval T) (hu : u ∈ (Submodule.span ℝ (Set.range b))ᗮ) : u = 0 := by
  rw [Submodule.mem_orthogonal] at hu
  refine Lp.ext ((hcomp u (Lp.memLp u) fun k ↦ ?_).trans (Lp.coeFn_zero _ _ _).symm)
  have hk := hu (b k) (Submodule.subset_span ⟨k, rfl⟩)
  rwa [real_inner_comm, inner_eq_integral_of_ae hT EventuallyEq.rfl (hb k)] at hk

/-- Orthonormal Hilbert basis of `L^2(0, T)` formed by the normalized Dirichlet sine modes
`s_k^{D}(t) = √(2 / T) sin ((k + 1) \pi t / T)`. -/
def dirichletSinBasis {T : ℝ} (hT : 0 < T) : HilbertBasis ℕ ℝ (L2Interval T) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_dirichletSinLp hT) <| by
    rw [Submodule.eq_bot_iff]
    exact eq_zero_of_orthogonal_integral hT (coeFn_dirichletSinLp hT)
      fun _ hg h ↦ ae_eq_zero_of_forall_integral_mul_dirichletSinFun_eq_zero hT hg h

@[simp]
theorem dirichletSinBasis_apply {T : ℝ} (hT : 0 < T) (k : ℕ) :
    dirichletSinBasis hT k = dirichletSinLp hT k := by simp [dirichletSinBasis]

/-- Integral representation of the `k`-th normalized Dirichlet sine coefficient. -/
theorem dirichletSinBasis_repr_apply {T : ℝ} (hT : 0 < T) (u : L2Interval T) (k : ℕ) :
    (dirichletSinBasis hT).repr u k = ∫ t in (0 : ℝ)..T, u t * dirichletSinFun T k t := by
  rw [HilbertBasis.repr_apply_apply, dirichletSinBasis_apply, real_inner_comm,
    inner_eq_integral_of_ae hT EventuallyEq.rfl (coeFn_dirichletSinLp hT k)]

end OrthonormalBases

/-! ### 3. Constant Element, Volterra Identities, and Neumann Cosine Basis -/

section VolterraAndNeumannBasis

/-- Constant function `t \mapsto c` as an element of `L^2(0, T)`. -/
def constInterval {T : ℝ} (_hT : 0 < T) (c : ℝ) : L2Interval T :=
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  (memLp_const c).toLp (fun _ ↦ c)

/-- Almost-everywhere representative of `constInterval hT c` on `(0, T)`. -/
theorem coeFn_constInterval {T : ℝ} (hT : 0 < T) (c : ℝ) :
    (constInterval hT c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] fun _ ↦ c := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_restrict.2 (by simp)
  exact (memLp_const c).coeFn_toLp

/-- Every constant function in `L^2(0, T)` is orthogonal to all higher Neumann cosine modes. -/
@[simp]
theorem inner_constInterval_neumannCosLp_succ {T : ℝ} (hT : 0 < T) (c : ℝ) (k : ℕ) :
    ⟪constInterval hT c, neumannCosLp hT (k + 1)⟫_ℝ = 0 := by
  rw [inner_eq_integral_of_ae hT (coeFn_constInterval hT c) (coeFn_neumannCosLp hT (k + 1))]
  simp_rw [neumannCosFun_succ, ← mul_assoc, intervalIntegral.integral_const_mul,
    integral_cos_succ_mul_pi_div hT k, mul_zero]

/-- Inner product of `constInterval hT c` with the zero-frequency Neumann mode `c_0^{N}`. -/
theorem inner_constInterval_neumannCosLp_zero {T : ℝ} (hT : 0 < T) (c : ℝ) :
    ⟪constInterval hT c, neumannCosLp hT 0⟫_ℝ = c * Real.sqrt T := by
  rw [inner_eq_integral_of_ae hT (coeFn_constInterval hT c) (coeFn_neumannCosLp hT 0)]
  simp only [neumannCosFun_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hsqrt : T * Real.sqrt (1 / T) = Real.sqrt T := by
    calc T * Real.sqrt (1 / T)
        = Real.sqrt (T ^ 2) * Real.sqrt (1 / T) := by rw [Real.sqrt_sq hT.le]
      _ = Real.sqrt (T ^ 2 * (1 / T)) := (Real.sqrt_mul (sq_nonneg T) _).symm
      _ = Real.sqrt T := by rw [sq, mul_one_div, mul_div_cancel_right₀ _ hT.ne']
  rw [show T * (c * Real.sqrt (1 / T)) = c * (T * Real.sqrt (1 / T)) by ring, hsqrt]

/-- `L^2(0, T)` norm of the constant function `constInterval hT c`. -/
theorem norm_constInterval {T : ℝ} (hT : 0 < T) (c : ℝ) :
    ‖constInterval hT c‖ = |c| * Real.sqrt T := by
  have hsq : ‖constInterval hT c‖ ^ 2 = (|c| * Real.sqrt T) ^ 2 := by
    rw [norm_sq_l2Interval]
    have hcongr : ∫ t in Ioo 0 T, (constInterval hT c t) ^ 2 = ∫ _ in Ioo 0 T, c ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_constInterval hT c] with t ht; rw [ht]
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero,
      mul_pow, sq_abs, Real.sq_sqrt hT.le, mul_comm]
  nlinarith [norm_nonneg (constInterval hT c), mul_nonneg (abs_nonneg c) (Real.sqrt_nonneg T)]

private theorem integral_tail_congr_ae {T t : ℝ} (ht : t ∈ Ioo 0 T) {u f : ℝ → ℝ}
    (hu : u =ᵐ[volume.restrict (Ioo 0 T)] f) : ∫ s in t..T, u s = ∫ s in t..T, f s := by
  have hae : u =ᵐ[volume.restrict (Ioc 0 T)] f := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [intervalIntegral.integral_of_le ht.2.le, intervalIntegral.integral_of_le ht.2.le]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht.1.le) hae)

/-- Backward Volterra integration sends `neumannCosLp hT (k + 1)` to
`(dirichletFreq T k)⁻¹ • dirichletSinLp hT k`. -/
theorem backwardVolterraL2_neumannCosLp_succ {T : ℝ} (hT : 0 < T) (k : ℕ) :
    backwardVolterraL2 hT (neumannCosLp hT (k + 1)) =
      (dirichletFreq T k)⁻¹ • dirichletSinLp hT k := by
  apply Lp.ext
  filter_upwards [coeFn_backwardVolterraL2 hT (neumannCosLp hT (k + 1)),
    Lp.coeFn_smul (dirichletFreq T k)⁻¹ (dirichletSinLp hT k),
    coeFn_dirichletSinLp hT k, ae_restrict_mem measurableSet_Ioo] with t ht hsmul hsin htm
  rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hsin,
    integral_tail_congr_ae htm (coeFn_neumannCosLp hT (k + 1))]
  have hderiv : ∀ s ∈ uIcc t T, HasDerivAt
      (fun x : ℝ ↦ (dirichletFreq T k)⁻¹ * dirichletSinFun T k x) (neumannCosFun T (k + 1) s) s :=
    fun s _ ↦ by
      have h := (hasDerivAt_dirichletSinFun T k s).const_mul (dirichletFreq T k)⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ (dirichletFreq_pos hT k).ne', one_mul] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_neumannCosFun T (k + 1)).intervalIntegrable _ _), dirichletSinFun_self]
  ring

/-- Backward Volterra integration sends `dirichletSinLp hT k` to
`(dirichletFreq T k)⁻¹ • (((-1)^(k+1) * √2) • neumannCosLp hT 0 - neumannCosLp hT (k + 1))`. -/
theorem backwardVolterraL2_dirichletSinLp {T : ℝ} (hT : 0 < T) (k : ℕ) :
    backwardVolterraL2 hT (dirichletSinLp hT k) = (dirichletFreq T k)⁻¹ •
      (((-1 : ℝ) ^ (k + 1) * Real.sqrt 2) • neumannCosLp hT 0 - neumannCosLp hT (k + 1)) := by
  apply Lp.ext
  filter_upwards [coeFn_backwardVolterraL2 hT (dirichletSinLp hT k),
    Lp.coeFn_smul (dirichletFreq T k)⁻¹
      (((-1 : ℝ) ^ (k + 1) * Real.sqrt 2) • neumannCosLp hT 0 - neumannCosLp hT (k + 1)),
    Lp.coeFn_sub (((-1 : ℝ) ^ (k + 1) * Real.sqrt 2) • neumannCosLp hT 0)
      (neumannCosLp hT (k + 1)),
    Lp.coeFn_smul ((-1 : ℝ) ^ (k + 1) * Real.sqrt 2) (neumannCosLp hT 0),
    coeFn_neumannCosLp hT 0, coeFn_neumannCosLp hT (k + 1),
    ae_restrict_mem measurableSet_Ioo] with t ht hsmul hsub hsmul0 hcos0 hcoss htm
  rw [ht, hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hsmul0, Pi.smul_apply,
    smul_eq_mul, hcos0, hcoss, neumannCosFun_zero,
    integral_tail_congr_ae htm (coeFn_dirichletSinLp hT k)]
  have hderiv : ∀ s ∈ uIcc t T, HasDerivAt
      (fun x : ℝ ↦ -(dirichletFreq T k)⁻¹ * neumannCosFun T (k + 1) x)
      (dirichletSinFun T k s) s :=
    fun s _ ↦ ((hasDerivAt_neumannCosFun_succ T k s).const_mul
      (-(dirichletFreq T k)⁻¹)).congr_deriv (by field_simp [(dirichletFreq_pos hT k).ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_dirichletSinFun T k).intervalIntegrable _ _)]
  have hcos : Real.cos (((k : ℝ) + 1) * Real.pi) = (-1 : ℝ) ^ (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.cos_nat_mul_pi (k + 1)
  have hT_val : neumannCosFun T (k + 1) T = (-1 : ℝ) ^ (k + 1) * Real.sqrt (2 / T) := by
    rw [neumannCosFun_succ, mul_div_cancel_right₀ _ hT.ne', hcos, mul_comm]
  have hsqrt : Real.sqrt 2 * Real.sqrt (1 / T) = Real.sqrt (2 / T) := by
    rw [← Real.sqrt_mul zero_le_two, mul_one_div]
  rw [hT_val, neumannCosFun_succ, ← hsqrt]; ring

/-- Completeness of the Neumann cosine system in `L^2(0, T)`: any square-integrable function
orthogonal to all `neumannCosFun T k` vanishes almost everywhere on `(0, T)`. -/
theorem ae_eq_zero_of_forall_integral_mul_neumannCosFun_eq_zero {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T)))
    (h : ∀ k : ℕ, ∫ t in (0 : ℝ)..T, g t * neumannCosFun T k t = 0) :
    g =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
  let G : L2Interval T := hg.toLp g
  have hG_orth : ∀ k : ℕ, ⟪neumannCosLp hT k, G⟫_ℝ = 0 := fun k ↦ by
    rw [real_inner_comm, inner_eq_integral_of_ae hT hg.coeFn_toLp (coeFn_neumannCosLp hT k), h k]
  have hV_repr : (dirichletSinBasis hT).repr (volterraL2 hT G) = 0 := by
    ext k
    rw [HilbertBasis.repr_apply_apply, dirichletSinBasis_apply, lp.coeFn_zero, Pi.zero_apply]
    have h1 := inner_backwardVolterraL2 hT (dirichletSinLp hT k) G
    rw [backwardVolterraL2_dirichletSinLp, inner_smul_left, inner_sub_left, inner_smul_left,
      conj_trivial, conj_trivial, hG_orth 0, hG_orth (k + 1)] at h1
    linarith
  have hG0 : G = 0 := volterraL2_injective hT <| by
    rw [map_zero]; exact (dirichletSinBasis hT).repr.injective (by simpa using hV_repr)
  have hae : (G : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
    rw [hG0]; exact Lp.coeFn_zero _ _ _
  exact hg.coeFn_toLp.symm.trans hae

/-- Orthonormal Hilbert basis of `L^2(0, T)` formed by the normalized Neumann cosine modes
`c_0^{N}(t) = √(1 / T)` and `c_k^{N}(t) = √(2 / T) cos (k \pi t / T)` for `k ≥ 1`. -/
def neumannCosBasis {T : ℝ} (hT : 0 < T) : HilbertBasis ℕ ℝ (L2Interval T) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_neumannCosLp hT) <| by
    rw [Submodule.eq_bot_iff]
    exact eq_zero_of_orthogonal_integral hT (coeFn_neumannCosLp hT)
      fun _ hg h ↦ ae_eq_zero_of_forall_integral_mul_neumannCosFun_eq_zero hT hg h

@[simp]
theorem neumannCosBasis_apply {T : ℝ} (hT : 0 < T) (k : ℕ) :
    neumannCosBasis hT k = neumannCosLp hT k := by simp [neumannCosBasis]

/-- Integral representation of the `k`-th normalized Neumann cosine coefficient. -/
theorem neumannCosBasis_repr_apply {T : ℝ} (hT : 0 < T) (u : L2Interval T) (k : ℕ) :
    (neumannCosBasis hT).repr u k = ∫ t in (0 : ℝ)..T, u t * neumannCosFun T k t := by
  rw [HilbertBasis.repr_apply_apply, neumannCosBasis_apply, real_inner_comm,
    inner_eq_integral_of_ae hT EventuallyEq.rfl (coeFn_neumannCosLp hT k)]

/-- Higher Neumann cosine coefficients of `volterraL2 hT g` equal `-(dirichletFreq T k)⁻¹` times
the Dirichlet sine coefficients of `g`. -/
theorem neumannCosBasis_repr_volterraL2_succ {T : ℝ} (hT : 0 < T) (g : L2Interval T) (k : ℕ) :
    (neumannCosBasis hT).repr (volterraL2 hT g) (k + 1) =
      -(dirichletFreq T k)⁻¹ * (dirichletSinBasis hT).repr g k := by
  rw [HilbertBasis.repr_apply_apply, neumannCosBasis_apply, HilbertBasis.repr_apply_apply,
    dirichletSinBasis_apply]
  have h1 := inner_backwardVolterraL2 hT (neumannCosLp hT (k + 1)) g
  rw [backwardVolterraL2_neumannCosLp_succ, inner_smul_left, conj_trivial] at h1
  linarith

/-- Adding a constant `constInterval hT c` leaves higher Neumann cosine coefficients of
`volterraL2 hT g` unchanged. -/
theorem neumannCosBasis_repr_add_volterraL2_succ {T : ℝ} (hT : 0 < T) (c : ℝ) (g : L2Interval T)
    (k : ℕ) :
    (neumannCosBasis hT).repr (constInterval hT c + volterraL2 hT g) (k + 1) =
      -(dirichletFreq T k)⁻¹ * (dirichletSinBasis hT).repr g k := by
  rw [map_add, lp.coeFn_add, Pi.add_apply, HilbertBasis.repr_apply_apply, neumannCosBasis_apply,
    real_inner_comm, inner_constInterval_neumannCosLp_succ, zero_add,
    neumannCosBasis_repr_volterraL2_succ]

/-- Dirichlet sine coefficients of `volterraL2 hT g` expressed in terms of the Neumann cosine
coefficients of `g`. -/
theorem dirichletSinBasis_repr_volterraL2 {T : ℝ} (hT : 0 < T) (g : L2Interval T) (k : ℕ) :
    (dirichletSinBasis hT).repr (volterraL2 hT g) k = (dirichletFreq T k)⁻¹ *
      ((neumannCosBasis hT).repr g (k + 1) -
        (-1 : ℝ) ^ (k + 1) * Real.sqrt 2 * (neumannCosBasis hT).repr g 0) := by
  rw [HilbertBasis.repr_apply_apply, dirichletSinBasis_apply, HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_apply_apply, neumannCosBasis_apply, neumannCosBasis_apply]
  have h1 := inner_backwardVolterraL2 hT (dirichletSinLp hT k) g
  rw [backwardVolterraL2_dirichletSinLp, inner_smul_left, inner_sub_left, inner_smul_left,
    conj_trivial, conj_trivial] at h1
  linarith

end VolterraAndNeumannBasis

end Papers.arxiv_2106_01646

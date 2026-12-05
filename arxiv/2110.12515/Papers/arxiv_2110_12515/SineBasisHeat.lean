module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import PaperLib.Analysis.PorousMedium.SineBasis1D

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dirichlet Sine Basis and 1D Heat Semigroup on $L^2([0, \pi], \mathbb{R})$

This module constructs the Section 5 Hilbert-space framework for the one-dimensional delayed heat
equation of Huseynov and Mahmudov (`arXiv:2110.12515`, Section 5):
- `heatMeasure`, `heatSpace`: the canonical Lebesgue measure on $(0, \pi]$ and real Hilbert space
  $L^2([0, \pi], \mathbb{R})$.
- `dirichletSineFun`, `dirichletSineLp`, `dirichletSineBasis`: the orthonormal Dirichlet sine
  `HilbertBasis` $u_n(x) = \sqrt{2/\pi} \sin((n+1)x)$ on `heatSpace`.
- `heatEigenvalue`, `heatSemigroup1D`: the 1D Dirichlet heat contraction $C_0$-semigroup
  $\mathcal{T}(t) u = \sum_{n=0}^{\infty} \exp(-a^2 (n+1)^2 t) \langle u, u_n \rangle u_n$
  with growth bound `HasGrowthBound 0 1`.
- `mem_heatSemigroup1D_domain_iff`, `heatSemigroup1D_generator_repr`,
  `heatSemigroup1D_generator_hasSum`, `heatSemigroup1D_generator_eq_second_deriv`: spectral
  characterization of the infinitesimal generator $A_0$ and its identification with
  $a^2 \partial_x^2$ on $C^2$ functions satisfying $f(0) = f(\pi) = 0$.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace

namespace Papers.arxiv_2110_12515

/-! ## 1. Canonical Space and Dirichlet Sine `HilbertBasis` on $L^2([0, \pi], \mathbb{R})$ -/

/-- Lebesgue measure restricted to `(0, π]`, realizing $L^2([0, \pi], \mathbb{R})$. -/
abbrev heatMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi)

/-- The canonical real Hilbert space $X = L^2([0, \pi], \mathbb{R})$. -/
abbrev heatSpace : Type :=
  MeasureTheory.Lp ℝ 2 heatMeasure

private theorem heatMeasure_isFinite : IsFiniteMeasure heatMeasure :=
  isFiniteMeasure_restrict.2 (by simp)

/-- The normalized Dirichlet sine eigenfunction $u_n(x) = \sqrt{2/\pi} \sin((n + 1) x)$ on
$[0, \pi]$ (indexed from `n = 0`, matching frequency `n + 1`). -/
def dirichletSineFun (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x)

/-- Unfolding lemma for `dirichletSineFun`. -/
theorem dirichletSineFun_def (n : ℕ) (x : ℝ) :
    dirichletSineFun n x = Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
  rfl

/-- `dirichletSineFun` is the shifted `PorousMedium.sineBasis` on `[-π/2, π/2]`. -/
theorem dirichletSineFun_eq_sineBasis (n : ℕ) (x : ℝ) :
    dirichletSineFun n x = PorousMedium.sineBasis (Real.pi / 2) n (x - Real.pi / 2) := by
  rw [dirichletSineFun_def, PorousMedium.sineBasis_def, PorousMedium.sineFreq_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcoeff : Real.sqrt (2 / Real.pi) = 1 / Real.sqrt (Real.pi / 2) := by
    rw [show (2 : ℝ) / Real.pi = (Real.pi / 2)⁻¹ by field_simp [hpi], Real.sqrt_inv, one_div]
  have hfreq : (((n : ℝ) + 1) * Real.pi / (2 * (Real.pi / 2))) * (x - Real.pi / 2 + Real.pi / 2) =
      ((n + 1 : ℕ) : ℝ) * x := by
    push_cast
    field_simp [hpi]
    ring
  rw [hcoeff, hfreq]

/-- Each Dirichlet sine eigenfunction is continuous on `ℝ`. -/
theorem continuous_dirichletSineFun (n : ℕ) : Continuous (dirichletSineFun n) := by
  have h : dirichletSineFun n =
      fun x => Real.sqrt (2 / Real.pi) * Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
    ext x; exact dirichletSineFun_def n x
  rw [h]
  exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Each Dirichlet sine eigenfunction vanishes at `0`. -/
@[simp]
theorem dirichletSineFun_zero (n : ℕ) : dirichletSineFun n 0 = 0 := by
  simp [dirichletSineFun_def]

/-- Each Dirichlet sine eigenfunction vanishes at `π`. -/
@[simp]
theorem dirichletSineFun_pi (n : ℕ) : dirichletSineFun n Real.pi = 0 := by
  rw [dirichletSineFun_def, Real.sin_nat_mul_pi, mul_zero]

/-- Each Dirichlet sine eigenfunction belongs to $L^2([0, \pi], \mathbb{R})$. -/
theorem memLp_dirichletSineFun (n : ℕ) : MemLp (dirichletSineFun n) 2 heatMeasure := by
  have : IsFiniteMeasure heatMeasure := heatMeasure_isFinite
  refine MemLp.of_bound (continuous_dirichletSineFun n).aestronglyMeasurable
    (Real.sqrt (2 / Real.pi)) (Filter.Eventually.of_forall fun x => ?_)
  rw [dirichletSineFun_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (2 / Real.pi) * |Real.sin (((n + 1 : ℕ) : ℝ) * x)|
      ≤ Real.sqrt (2 / Real.pi) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / Real.pi) := mul_one _

/-- The `n`-th Dirichlet sine eigenfunction as an element of `heatSpace`. -/
def dirichletSineLp (n : ℕ) : heatSpace :=
  (memLp_dirichletSineFun n).toLp (dirichletSineFun n)

/-- Unfolding lemma for `dirichletSineLp`. -/
theorem dirichletSineLp_def (n : ℕ) :
    dirichletSineLp n = (memLp_dirichletSineFun n).toLp (dirichletSineFun n) := by rfl

/-- Pointwise a.e. equality between `dirichletSineLp n` and `dirichletSineFun n`. -/
theorem coeFn_dirichletSineLp (n : ℕ) :
    (dirichletSineLp n : ℝ → ℝ) =ᵐ[heatMeasure] dirichletSineFun n := by
  rw [dirichletSineLp_def]
  exact (memLp_dirichletSineFun n).coeFn_toLp

/-- Inner product of any two elements of `heatSpace` expressed as an interval integral on `[0, π]`.
-/
private theorem inner_heatSpace_eq_intervalIntegral (u v : heatSpace) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..Real.pi, u x * v x := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le Real.pi_pos.le]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product of `dirichletSineLp n` with `u : heatSpace` as an interval integral. -/
theorem inner_dirichletSineLp_eq_integral (u : heatSpace) (n : ℕ) :
    ⟪dirichletSineLp n, u⟫_ℝ = ∫ x in (0 : ℝ)..Real.pi, dirichletSineFun n x * u x := by
  rw [inner_heatSpace_eq_intervalIntegral, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_dirichletSineLp n] with x hx
  rw [hx]

/-- The Dirichlet sine family `dirichletSineLp` is orthonormal in `heatSpace`. -/
theorem orthonormal_dirichletSineLp : Orthonormal ℝ dirichletSineLp := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_dirichletSineLp_eq_integral, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hcongr : ∫ x, dirichletSineFun i x * dirichletSineLp j x ∂heatMeasure =
      ∫ x, dirichletSineFun i x * dirichletSineFun j x ∂heatMeasure := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [coeFn_dirichletSineLp j] with x hx
    rw [hx]
  rw [hcongr, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hshift :
      ∫ x in (0 : ℝ)..Real.pi, dirichletSineFun i x * dirichletSineFun j x =
        ∫ x in (0 : ℝ)..Real.pi,
          PorousMedium.sineBasis (Real.pi / 2) i (x - Real.pi / 2) *
            PorousMedium.sineBasis (Real.pi / 2) j (x - Real.pi / 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [dirichletSineFun_eq_sineBasis, dirichletSineFun_eq_sineBasis]
  rw [hshift,
    intervalIntegral.integral_comp_sub_right
      (fun y => PorousMedium.sineBasis (Real.pi / 2) i y *
        PorousMedium.sineBasis (Real.pi / 2) j y) (Real.pi / 2)]
  have h0 : (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) := by ring
  have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  rw [h0, h1]
  exact PorousMedium.integral_sineBasis_mul_sineBasis (by positivity) i j

private theorem dirichletSineLp_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range dirichletSineLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have horth : ∀ n : ℕ, ⟪dirichletSineLp n, u⟫_ℝ = 0 := fun n =>
    ((Submodule.mem_orthogonal _ _).mp hu) (dirichletSineLp n) (Submodule.subset_span ⟨n, rfl⟩)
  set L : ℝ := Real.pi / 2
  have hL : 0 < L := by positivity
  set g : ℝ → ℝ := fun y => u (y + L)
  have hmp : MeasurePreserving (fun y => y + L)
      (volume.restrict (Set.Ioc (-L) L)) heatMeasure := by
    have hpre : (fun y : ℝ => y + L) ⁻¹' Set.Ioc 0 Real.pi = Set.Ioc (-L) L := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioc, L]
      constructor <;> intro h <;> constructor <;> linarith
    have hmp0 :=
      (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) L).restrict_preimage
        (measurableSet_Ioc (a := (0 : ℝ)) (b := Real.pi))
    rwa [hpre] at hmp0
  have hg : MemLp g 2 (volume.restrict (Set.Ioc (-L) L)) :=
    (Lp.memLp u).comp_measurePreserving hmp
  have hparseval := PorousMedium.hasSum_sq_integral_mul_sineBasis hL hg
  have hcoeff0 : ∀ n : ℕ, (∫ y in (-L)..L, g y * PorousMedium.sineBasis L n y) ^ 2 = 0 := by
    intro n
    have hint : ∫ y in (-L)..L, g y * PorousMedium.sineBasis L n y =
        ∫ x in (0 : ℝ)..Real.pi, dirichletSineFun n x * u x := by
      have hsub := intervalIntegral.integral_comp_add_right
        (fun x => u x * PorousMedium.sineBasis L n (x - L)) L (a := -L) (b := L)
      have hlo : -L + L = 0 := by ring
      have hhi : L + L = Real.pi := by simp only [L]; ring
      rw [hlo, hhi] at hsub
      have heq1 : (fun y => u (y + L) * PorousMedium.sineBasis L n (y + L - L)) =
          fun y => g y * PorousMedium.sineBasis L n y := by
        ext y; simp [g]
      rw [heq1] at hsub
      rw [hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [← dirichletSineFun_eq_sineBasis, mul_comm]
    rw [hint, ← inner_dirichletSineLp_eq_integral u n, horth n, zero_pow two_ne_zero]
  simp_rw [hcoeff0] at hparseval
  have hgsq0 : ∫ y in (-L)..L, g y ^ 2 = 0 := hparseval.unique hasSum_zero
  have husq0 : ∫ x in (0 : ℝ)..Real.pi, u x ^ 2 = 0 := by
    have hsub := intervalIntegral.integral_comp_add_right (fun x => u x ^ 2) L (a := -L) (b := L)
    have hlo : -L + L = 0 := by ring
    have hhi : L + L = Real.pi := by simp only [L]; ring
    rw [hlo, hhi] at hsub
    exact hsub.symm.trans hgsq0
  have hnorm_sq : ‖u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_heatSpace_eq_intervalIntegral]
    simpa [sq] using husq0
  have hnorm : ‖u‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact norm_eq_zero.mp hnorm

/-- The Dirichlet sine `HilbertBasis` on $L^2([0, \pi], \mathbb{R})$. -/
def dirichletSineBasis : HilbertBasis ℕ ℝ heatSpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_dirichletSineLp dirichletSineLp_orthogonal_eq_bot

/-- Pointwise evaluation of `dirichletSineBasis`. -/
@[simp]
theorem dirichletSineBasis_apply (n : ℕ) : dirichletSineBasis n = dirichletSineLp n := by
  rw [dirichletSineBasis]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_dirichletSineLp
    dirichletSineLp_orthogonal_eq_bot) n

/-- Inner product `⟪dirichletSineBasis n, u⟫_ℝ` as an interval integral on `[0, π]`. -/
theorem inner_dirichletSineBasis_eq_integral (u : heatSpace) (n : ℕ) :
    ⟪dirichletSineBasis n, u⟫_ℝ = ∫ x in (0 : ℝ)..Real.pi, dirichletSineFun n x * u x := by
  rw [dirichletSineBasis_apply]
  exact inner_dirichletSineLp_eq_integral u n

/-- Inner product `⟪u, dirichletSineBasis n⟫_ℝ` as an interval integral on `[0, π]`. -/
theorem inner_eq_integral_dirichletSineBasis (u : heatSpace) (n : ℕ) :
    ⟪u, dirichletSineBasis n⟫_ℝ = ∫ x in (0 : ℝ)..Real.pi, u x * dirichletSineFun n x := by
  rw [real_inner_comm, inner_dirichletSineBasis_eq_integral]
  refine intervalIntegral.integral_congr fun x _ => mul_comm _ _

/-- Coefficient of `u` in `dirichletSineBasis` equals the inner product with `dirichletSineBasis n`.
-/
theorem dirichletSineBasis_repr_eq_inner (u : heatSpace) (n : ℕ) :
    dirichletSineBasis.repr u n = ⟪u, dirichletSineBasis n⟫_ℝ := by
  rw [dirichletSineBasis.repr_apply_apply, real_inner_comm]

/-! ## 2. Diagonal Multipliers on $\ell^2(\mathbb{N}, \mathbb{R})$ and the 1D Heat Semigroup -/

/-- Dominated convergence to `0` for `tsum` of nonnegative terms on `ℕ`. -/
private theorem tendsto_tsum_zero_of_dominated {ι : Type*} {l : Filter ι}
    {g : ι → ℕ → ℝ} {bound : ℕ → ℝ} (hbound : Summable bound)
    (hnonneg : ∀ t n, 0 ≤ g t n)
    (hle : ∀ᶠ t in l, ∀ n, g t n ≤ bound n)
    (htend : ∀ n, Tendsto (fun t => g t n) l (𝓝 0)) :
    Tendsto (fun t => ∑' n : ℕ, g t n) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum_tend := hbound.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_nhds] at hsum_tend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsum_tend (ε / 2) (half_pos hε))
  have htail : ∑' n : ℕ, bound (n + N) < ε / 2 := by
    have hsplit := hbound.sum_add_tsum_nat_add N
    have hdist : dist (∑ k ∈ Finset.range N, bound k) (∑' k : ℕ, bound k) < ε / 2 := hN N le_rfl
    rw [Real.dist_eq, ← hsplit, sub_add_cancel_left, abs_neg] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hfin_aux : ∀ M : ℕ, Tendsto (fun t => ∑ k ∈ Finset.range M, g t k) l (𝓝 0) := by
    intro M
    induction M with
    | zero => simp [tendsto_const_nhds]
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      simpa using ih.add (htend M)
  have hfin : Tendsto (fun t => ∑ k ∈ Finset.range N, g t k) l (𝓝 0) := hfin_aux N
  have hfin_lt : ∀ᶠ t in l, ∑ k ∈ Finset.range N, g t k < ε / 2 :=
    (Metric.tendsto_nhds.mp hfin (ε / 2) (half_pos hε)).mono fun t ht => by
      rw [Real.dist_eq, sub_zero] at ht
      exact lt_of_le_of_lt (le_abs_self _) ht
  filter_upwards [hle, hfin_lt] with t ht_le ht_fin
  have hsumm_t : Summable (g t) :=
    Summable.of_nonneg_of_le (hnonneg t) ht_le hbound
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, g t n := tsum_nonneg (hnonneg t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htsum_nonneg, ← hsumm_t.sum_add_tsum_nat_add N]
  have htail_le : ∑' n : ℕ, g t (n + N) ≤ ∑' n : ℕ, bound (n + N) := by
    refine Summable.tsum_le_tsum (fun n => ht_le (n + N)) ?_ ?_
    · exact hsumm_t.comp_injective (add_left_injective N)
    · exact hbound.comp_injective (add_left_injective N)
  linarith

/-- Norm squared of an element of `lp (fun _ : ℕ => ℝ) 2` equals the `tsum` of squares. -/
private theorem lp_two_norm_sq (c : lp (fun _ : ℕ => ℝ) 2) :
    ‖c‖ ^ 2 = ∑' n : ℕ, (c n) ^ 2 := by
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) c
  rw [h2] at h
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

/-- Membership in `ℓ²(ℕ, ℝ)` is equivalent to summability of squares. -/
private theorem memℓp_two_iff (f : ℕ → ℝ) :
    Memℓp f 2 ↔ Summable (fun n : ℕ => (f n) ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Pointwise multiplication by a bounded sequence preserves `Memℓp · 2`. -/
private theorem diagMultLp_mem (m : ℕ → ℝ) {C : ℝ} (hm : ∀ n, |m n| ≤ C)
    (c : lp (fun _ : ℕ => ℝ) 2) :
    Memℓp (fun n : ℕ => m n * c n) 2 := by
  rw [memℓp_two_iff]
  have hc : Summable (fun n : ℕ => (c n) ^ 2) := (memℓp_two_iff c).mp (lp.memℓp c)
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hc.mul_left (C ^ 2))
  rw [mul_pow]
  have hsq : (m n) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (m n)]
    exact sq_le_sq' (by linarith [abs_nonneg (m n), hm n]) (hm n)
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Bounded diagonal multiplication operator on `lp (fun _ : ℕ => ℝ) 2`. -/
private def diagMultLp (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, |m n| ≤ C) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c => ⟨fun n => m n * c n, diagMultLp_mem m hm c⟩
      map_add' := fun c d => by
        ext n
        change m n * (c n + d n) = m n * c n + m n * d n
        ring
      map_smul' := fun r c => by
        ext n
        change m n * (r * c n) = r * (m n * c n)
        ring }
    C
    (fun c => by
      change ‖(⟨fun n => m n * c n, diagMultLp_mem m hm c⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ≤ C * ‖c‖
      have hsq :
          ‖(⟨fun n => m n * c n, diagMultLp_mem m hm c⟩ : lp (fun _ : ℕ => ℝ) 2)‖ ^ 2 ≤
            (C * ‖c‖) ^ 2 := by
        rw [lp_two_norm_sq, mul_pow, lp_two_norm_sq, ← tsum_mul_left]
        have hc : Summable (fun n : ℕ => (c n) ^ 2) := (memℓp_two_iff c).mp (lp.memℓp c)
        have hmc : Summable (fun n : ℕ => (m n * c n) ^ 2) :=
          (memℓp_two_iff _).mp (diagMultLp_mem m hm c)
        refine Summable.tsum_le_tsum (fun n => ?_) hmc (hc.mul_left (C ^ 2))
        change (m n * c n) ^ 2 ≤ C ^ 2 * (c n) ^ 2
        rw [mul_pow]
        have hle : (m n) ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs (m n)]
          exact sq_le_sq' (by linarith [abs_nonneg (m n)]) (hm n)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg c)))

private theorem diagMultLp_apply (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, |m n| ≤ C)
    (c : lp (fun _ : ℕ => ℝ) 2) (n : ℕ) :
    diagMultLp m hC hm c n = m n * c n := by rfl

/-- The `n`-th eigenvalue $\lambda_n = -a^2 (n + 1)^2$ of the 1D Dirichlet Laplacian
$a^2 \partial_x^2$ on $[0, \pi]$. -/
def heatEigenvalue (a : ℝ) (n : ℕ) : ℝ :=
  -(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)

/-- Unfolding lemma for `heatEigenvalue`. -/
theorem heatEigenvalue_def (a : ℝ) (n : ℕ) :
    heatEigenvalue a n = -(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- Every eigenvalue `heatEigenvalue a n` is nonpositive. -/
theorem heatEigenvalue_nonpos (a : ℝ) (n : ℕ) : heatEigenvalue a n ≤ 0 := by
  rw [heatEigenvalue_def]
  have h : 0 ≤ a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  linarith

private theorem abs_exp_heatEigenvalue_le_one (a : ℝ) (t : ℝ≥0) (n : ℕ) :
    |Real.exp (heatEigenvalue a n * (t : ℝ))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (heatEigenvalue_nonpos a n) t.2)

/-- The time-`t` 1D Dirichlet heat operator on `heatSpace`. -/
def heatSemigroup1DOp (a : ℝ) (t : ℝ≥0) : heatSpace →L[ℝ] heatSpace :=
  dirichletSineBasis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((diagMultLp (fun n => Real.exp (heatEigenvalue a n * (t : ℝ))) zero_le_one
      (abs_exp_heatEigenvalue_le_one a t)).comp
      dirichletSineBasis.repr.toLinearIsometry.toContinuousLinearMap)

/-- Spectral representation of `heatSemigroup1DOp a t` in `dirichletSineBasis`. -/
theorem heatSemigroup1DOp_repr_apply (a : ℝ) (t : ℝ≥0) (u : heatSpace) (n : ℕ) :
    dirichletSineBasis.repr (heatSemigroup1DOp a t u) n =
      Real.exp (heatEigenvalue a n * (t : ℝ)) * dirichletSineBasis.repr u n := by
  rw [heatSemigroup1DOp]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  exact diagMultLp_apply _ _ _ _ _

/-- Contraction bound for `heatSemigroup1DOp a t`. -/
theorem norm_heatSemigroup1DOp_le_one (a : ℝ) (t : ℝ≥0) :
    ‖heatSemigroup1DOp a t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have hsq : ‖heatSemigroup1DOp a t u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← dirichletSineBasis.repr.norm_map (heatSemigroup1DOp a t u),
      ← dirichletSineBasis.repr.norm_map u, lp_two_norm_sq, lp_two_norm_sq]
    have hu : Summable (fun n : ℕ => (dirichletSineBasis.repr u n) ^ 2) :=
      (memℓp_two_iff _).mp (dirichletSineBasis.repr u).2
    have hTu : Summable (fun n : ℕ => (dirichletSineBasis.repr (heatSemigroup1DOp a t u) n) ^ 2) :=
      (memℓp_two_iff _).mp (dirichletSineBasis.repr (heatSemigroup1DOp a t u)).2
    refine Summable.tsum_le_tsum (fun n => ?_) hTu hu
    rw [heatSemigroup1DOp_repr_apply, mul_pow]
    have hexp_le : Real.exp (heatEigenvalue a n * (t : ℝ)) ^ 2 ≤ 1 := by
      have h1 := abs_exp_heatEigenvalue_le_one a t n
      rw [abs_of_pos (Real.exp_pos _)] at h1
      nlinarith [Real.exp_pos (heatEigenvalue a n * (t : ℝ))]
    calc Real.exp (heatEigenvalue a n * (t : ℝ)) ^ 2 * dirichletSineBasis.repr u n ^ 2
        ≤ 1 * dirichletSineBasis.repr u n ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      _ = dirichletSineBasis.repr u n ^ 2 := one_mul _
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-- The 1D Dirichlet heat $C_0$-semigroup $\mathcal{T}(t)$ on $L^2([0, \pi], \mathbb{R})$. -/
def heatSemigroup1D (a : ℝ) : TauCeti.Semigroups.StronglyContinuousSemigroup heatSpace where
  toFun := heatSemigroup1DOp a
  map_zero' := by
    refine ContinuousLinearMap.ext fun u => ?_
    apply dirichletSineBasis.repr.injective
    ext n
    rw [heatSemigroup1DOp_repr_apply]
    simp
  map_add' s t := by
    refine ContinuousLinearMap.ext fun u => ?_
    apply dirichletSineBasis.repr.injective
    ext n
    simp only [ContinuousLinearMap.comp_apply, heatSemigroup1DOp_repr_apply, NNReal.coe_add,
      mul_add, Real.exp_add, mul_assoc]
  continuousAt_zero' u := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : heatSemigroup1DOp a 0 u = u := by
      apply dirichletSineBasis.repr.injective
      ext n
      rw [heatSemigroup1DOp_repr_apply]
      simp
    rw [h0]
    have hsq : Tendsto (fun t : ℝ≥0 => ‖heatSemigroup1DOp a t u - u‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have heq : (fun t : ℝ≥0 => ‖heatSemigroup1DOp a t u - u‖ ^ 2) =
          fun t : ℝ≥0 => ∑' n : ℕ,
            ((Real.exp (heatEigenvalue a n * (t : ℝ)) - 1) * dirichletSineBasis.repr u n) ^ 2 := by
        ext t
        rw [← dirichletSineBasis.repr.norm_map (heatSemigroup1DOp a t u - u), lp_two_norm_sq]
        refine tsum_congr fun n => ?_
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, heatSemigroup1DOp_repr_apply, sub_mul, one_mul]
      rw [heq]
      have hu : Summable (fun n : ℕ => (dirichletSineBasis.repr u n) ^ 2) :=
        (memℓp_two_iff _).mp (dirichletSineBasis.repr u).2
      refine tendsto_tsum_zero_of_dominated hu (fun _ _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun t n => ?_) (fun n => ?_)
      · rw [mul_pow]
        have hpos : 0 < Real.exp (heatEigenvalue a n * (t : ℝ)) := Real.exp_pos _
        have hle1 : Real.exp (heatEigenvalue a n * (t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (heatEigenvalue_nonpos a n) t.2)
        have hsq1 : (Real.exp (heatEigenvalue a n * (t : ℝ)) - 1) ^ 2 ≤ 1 := by nlinarith
        calc (Real.exp (heatEigenvalue a n * (t : ℝ)) - 1) ^ 2 * dirichletSineBasis.repr u n ^ 2
            ≤ 1 * dirichletSineBasis.repr u n ^ 2 :=
              mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
          _ = dirichletSineBasis.repr u n ^ 2 := one_mul _
      · have hcont : Continuous fun t : ℝ≥0 =>
            ((Real.exp (heatEigenvalue a n * (t : ℝ)) - 1) * dirichletSineBasis.repr u n) ^ 2 :=
          ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).sub
            continuous_const |>.mul continuous_const).pow 2
        simpa using hcont.tendsto 0
    have hsqrt : Tendsto (fun t : ℝ≥0 => Real.sqrt (‖heatSemigroup1DOp a t u - u‖ ^ 2))
        (𝓝 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- The 1D Dirichlet heat semigroup is a contraction semigroup (`HasGrowthBound 0 1`). -/
theorem heatSemigroup1D_hasGrowthBound (a : ℝ) :
    (heatSemigroup1D a).HasGrowthBound 0 1 := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
    fun t _ => ?_
  rw [(heatSemigroup1D a).realOperator_def, zero_mul, Real.exp_zero, mul_one]
  exact norm_heatSemigroup1DOp_le_one a t.toNNReal

/-- Spectral coefficient formula for `(heatSemigroup1D a).realOperator t u` when `t ≥ 0`. -/
theorem heatSemigroup1D_repr_apply (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : heatSpace) (n : ℕ) :
    dirichletSineBasis.repr ((heatSemigroup1D a).realOperator t u) n =
      Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) * dirichletSineBasis.repr u n := by
  rw [(heatSemigroup1D a).realOperator_def]
  change dirichletSineBasis.repr (heatSemigroup1DOp a t.toNNReal u) n = _
  rw [heatSemigroup1DOp_repr_apply, Real.coe_toNNReal t ht, heatEigenvalue_def, neg_mul]

/-- Spectral series representation of `(heatSemigroup1D a).realOperator t u` for `t ≥ 0`. -/
theorem heatSemigroup1D_apply_hasSum (a : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : heatSpace) :
    HasSum
      (fun n : ℕ =>
        (Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t)) * ⟪u, dirichletSineBasis n⟫_ℝ) •
          dirichletSineBasis n)
      ((heatSemigroup1D a).realOperator t u) := by
  have h := dirichletSineBasis.hasSum_repr ((heatSemigroup1D a).realOperator t u)
  refine h.congr_fun fun n => ?_
  rw [heatSemigroup1D_repr_apply a ht u n, dirichletSineBasis_repr_eq_inner u n]

/-! ## 3. Infinitesimal Generator Spectral and Classical $C^2$ Characterization -/

/-- Derivative of `t ↦ exp (c * t)` at `t = 0` via the right-hand difference quotient. -/
private theorem tendsto_exp_mul_sub_one_div (c : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (c * t) - 1) / t) (𝓝[>] 0) (𝓝 c) := by
  have hderiv : HasDerivAt (fun t : ℝ => Real.exp (c * t)) c 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    simpa using h1.exp
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hsub : Tendsto (fun t : ℝ => t⁻¹ • (Real.exp (c * (0 + t)) - Real.exp (c * 0)))
      (𝓝[>] 0) (𝓝 c) :=
    hslope.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => ne_of_gt hx)
  refine hsub.congr fun t => ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Elementary bound `|((exp (-λ * t) - 1) / t) - (-λ)| ≤ λ` for `λ ≥ 0` and `t > 0`. -/
private theorem abs_exp_diff_quot_sub_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    |(Real.exp (-lam * t) - 1) / t - (-lam)| ≤ lam := by
  have hx : 0 ≤ lam * t := mul_nonneg hlam ht.le
  have h1 : 1 - Real.exp (-lam * t) ≤ lam * t := by
    have h := Real.add_one_le_exp (-lam * t)
    linarith
  have h2 : 0 ≤ 1 - Real.exp (-lam * t) := by
    have h : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hq1 : (1 - Real.exp (-lam * t)) / t ≤ lam := by
    rw [div_le_iff₀ ht]
    exact h1
  have hq2 : 0 ≤ (1 - Real.exp (-lam * t)) / t := div_nonneg h2 ht.le
  have heq : (Real.exp (-lam * t) - 1) / t - (-lam) = lam - (1 - Real.exp (-lam * t)) / t := by
    ring
  rw [heq, abs_of_nonneg (by linarith)]
  linarith

/-- Spectral characterization of the generator domain of `heatSemigroup1D a`:
`u ∈ D(A₀)` iff `∑_n (a^2 (n+1)^2 ⟨u, u_n⟩)^2 < ∞`. -/
theorem mem_heatSemigroup1D_domain_iff (a : ℝ) (u : heatSpace) :
    u ∈ (heatSemigroup1D a).domain ↔
      Summable (fun n : ℕ =>
        (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * dirichletSineBasis.repr u n) ^ 2) := by
  rw [(heatSemigroup1D a).mem_domain_iff_tendsto]
  constructor
  · rintro ⟨w, hw⟩
    have hcoeff : ∀ n : ℕ,
        dirichletSineBasis.repr w n = heatEigenvalue a n * dirichletSineBasis.repr u n := by
      intro n
      have hcont : Continuous (fun v : heatSpace => dirichletSineBasis.repr v n) :=
        (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp dirichletSineBasis.repr.continuous
      have h1 : Tendsto
          (fun t : ℝ => dirichletSineBasis.repr
            ((1 / t) • ((heatSemigroup1D a).realOperator t u - u)) n)
          (𝓝[>] 0) (𝓝 (dirichletSineBasis.repr w n)) :=
        (hcont.tendsto w).comp hw
      have h2 : Tendsto
          (fun t : ℝ =>
            ((Real.exp (heatEigenvalue a n * t) - 1) / t) * dirichletSineBasis.repr u n)
          (𝓝[>] 0) (𝓝 (heatEigenvalue a n * dirichletSineBasis.repr u n)) :=
        (tendsto_exp_mul_sub_one_div (heatEigenvalue a n)).mul_const _
      have hev : (fun t : ℝ => dirichletSineBasis.repr
            ((1 / t) • ((heatSemigroup1D a).realOperator t u - u)) n) =ᶠ[𝓝[>] 0]
          fun t : ℝ =>
            ((Real.exp (heatEigenvalue a n * t) - 1) / t) * dirichletSineBasis.repr u n := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [map_smul, map_sub, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
          heatSemigroup1D_repr_apply a ht0 u n, heatEigenvalue_def, neg_mul]
        simp only [smul_eq_mul]
        ring
      exact tendsto_nhds_unique (h1.congr' hev) h2
    have hw_sum : Summable (fun n : ℕ => (dirichletSineBasis.repr w n) ^ 2) :=
      (memℓp_two_iff _).mp (dirichletSineBasis.repr w).2
    refine hw_sum.congr fun n => ?_
    rw [hcoeff n, heatEigenvalue_def]
    ring
  · intro hsum
    have hmem : Memℓp (fun n : ℕ => heatEigenvalue a n * dirichletSineBasis.repr u n) 2 := by
      rw [memℓp_two_iff]
      refine hsum.congr fun n => ?_
      rw [heatEigenvalue_def]
      ring
    set w : heatSpace := dirichletSineBasis.repr.symm ⟨_, hmem⟩
    refine ⟨w, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto
        (fun t : ℝ => ‖(1 / t) • ((heatSemigroup1D a).realOperator t u - u) - w‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hev :
          (fun t : ℝ => ‖(1 / t) • ((heatSemigroup1D a).realOperator t u - u) - w‖ ^ 2)
            =ᶠ[𝓝[>] 0]
          fun t : ℝ => ∑' n : ℕ,
            (((Real.exp (heatEigenvalue a n * t) - 1) / t - heatEigenvalue a n) *
              dirichletSineBasis.repr u n) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [← dirichletSineBasis.repr.norm_map _, lp_two_norm_sq]
        refine tsum_congr fun n => ?_
        rw [map_sub, map_smul, map_sub, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sub,
          Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
          heatSemigroup1D_repr_apply a ht0 u n, heatEigenvalue_def, neg_mul]
        have hw_n : dirichletSineBasis.repr w n =
            -(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * dirichletSineBasis.repr u n := by
          simp [w, heatEigenvalue_def]
        rw [hw_n]
        simp only [smul_eq_mul]
        ring_nf
      refine (tendsto_tsum_zero_of_dominated hsum (fun _ _ => sq_nonneg _) ?_ ?_).congr' hev.symm
      · filter_upwards [self_mem_nhdsWithin] with t ht n
        have hlam : 0 ≤ a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
        have habs := abs_exp_diff_quot_sub_le hlam ht
        rw [mul_pow, show (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 * dirichletSineBasis.repr u n) ^ 2 =
            (a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 * dirichletSineBasis.repr u n ^ 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [heatEigenvalue_def, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((Real.exp (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * t)
          - 1) / t - -(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))]) habs
      · intro n
        have h1 : Tendsto
            (fun t : ℝ => ((Real.exp (heatEigenvalue a n * t) - 1) / t - heatEigenvalue a n) *
              dirichletSineBasis.repr u n)
            (𝓝[>] 0) (𝓝 0) := by
          simpa using ((tendsto_exp_mul_sub_one_div (heatEigenvalue a n)).sub_const
            (heatEigenvalue a n)).mul_const (dirichletSineBasis.repr u n)
        simpa using h1.pow 2
    have hsqrt : Tendsto
        (fun t : ℝ => Real.sqrt (‖(1 / t) • ((heatSemigroup1D a).realOperator t u - u) - w‖ ^ 2))
        (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Spectral coefficient formula for the infinitesimal generator of `heatSemigroup1D a`. -/
theorem heatSemigroup1D_generator_repr (a : ℝ) (u : (heatSemigroup1D a).domain) (n : ℕ) :
    dirichletSineBasis.repr
        ((heatSemigroup1D a).generator
          ⟨(u : heatSpace), by rw [(heatSemigroup1D a).generator_domain]; exact u.property⟩) n =
      -(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * dirichletSineBasis.repr (u : heatSpace) n := by
  have hw := (heatSemigroup1D a).generator_tendsto u
  have hcont : Continuous (fun v : heatSpace => dirichletSineBasis.repr v n) :=
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp dirichletSineBasis.repr.continuous
  have h1 : Tendsto
      (fun t : ℝ => dirichletSineBasis.repr
        ((1 / t) • ((heatSemigroup1D a).realOperator t (u : heatSpace) - (u : heatSpace))) n)
      (𝓝[>] 0)
      (𝓝 (dirichletSineBasis.repr
        ((heatSemigroup1D a).generator
          ⟨(u : heatSpace), by rw [(heatSemigroup1D a).generator_domain]; exact u.property⟩) n)) :=
    (hcont.tendsto _).comp hw
  have h2 : Tendsto
      (fun t : ℝ =>
        ((Real.exp (heatEigenvalue a n * t) - 1) / t) * dirichletSineBasis.repr (u : heatSpace) n)
      (𝓝[>] 0) (𝓝 (heatEigenvalue a n * dirichletSineBasis.repr (u : heatSpace) n)) :=
    (tendsto_exp_mul_sub_one_div (heatEigenvalue a n)).mul_const _
  have hev :
      (fun t : ℝ => dirichletSineBasis.repr
        ((1 / t) • ((heatSemigroup1D a).realOperator t (u : heatSpace) - (u : heatSpace))) n)
        =ᶠ[𝓝[>] 0]
      fun t : ℝ =>
        ((Real.exp (heatEigenvalue a n * t) - 1) / t) *
          dirichletSineBasis.repr (u : heatSpace) n := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [map_smul, map_sub, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      heatSemigroup1D_repr_apply a ht0 (u : heatSpace) n, heatEigenvalue_def, neg_mul]
    simp only [smul_eq_mul]
    ring
  rw [← heatEigenvalue_def]
  exact tendsto_nhds_unique (h1.congr' hev) h2

/-- Spectral series representation of the infinitesimal generator of `heatSemigroup1D a`. -/
theorem heatSemigroup1D_generator_hasSum (a : ℝ) (u : (heatSemigroup1D a).domain) :
    HasSum
      (fun n : ℕ =>
        (-(a ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * ⟪(u : heatSpace), dirichletSineBasis n⟫_ℝ) •
          dirichletSineBasis n)
      ((heatSemigroup1D a).generator
        ⟨(u : heatSpace), by rw [(heatSemigroup1D a).generator_domain]; exact u.property⟩) := by
  have h := dirichletSineBasis.hasSum_repr
    ((heatSemigroup1D a).generator
      ⟨(u : heatSpace), by rw [(heatSemigroup1D a).generator_domain]; exact u.property⟩)
  refine h.congr_fun fun n => ?_
  rw [heatSemigroup1D_generator_repr a u n, dirichletSineBasis_repr_eq_inner (u : heatSpace) n]

/-- First derivative of `dirichletSineFun n`. -/
private theorem hasDerivAt_dirichletSineFun (n : ℕ) (x : ℝ) :
    HasDerivAt (dirichletSineFun n)
      (Real.sqrt (2 / Real.pi) * ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((n + 1 : ℕ) : ℝ) * y) ((n + 1 : ℕ) : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul ((n + 1 : ℕ) : ℝ)
  have h2 := ((Real.hasDerivAt_sin (((n + 1 : ℕ) : ℝ) * x)).comp x h1).const_mul
    (Real.sqrt (2 / Real.pi))
  have heq : (fun y => Real.sqrt (2 / Real.pi) * (Real.sin ∘ fun y => ((n + 1 : ℕ) : ℝ) * y) y) =
      dirichletSineFun n := by
    ext y; exact (dirichletSineFun_def n y).symm
  rw [heq] at h2
  exact h2.congr_deriv (by ring)

/-- Second derivative of `dirichletSineFun n`. -/
private theorem hasDerivAt_dirichletSineFun_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y => Real.sqrt (2 / Real.pi) * ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * y))
      (-(((n + 1 : ℕ) : ℝ) ^ 2) * dirichletSineFun n x) x := by
  have h1 : HasDerivAt (fun y : ℝ => ((n + 1 : ℕ) : ℝ) * y) ((n + 1 : ℕ) : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul ((n + 1 : ℕ) : ℝ)
  have h2 := ((Real.hasDerivAt_cos (((n + 1 : ℕ) : ℝ) * x)).comp x h1).const_mul
    (Real.sqrt (2 / Real.pi) * ((n + 1 : ℕ) : ℝ))
  exact h2.congr_deriv (by rw [dirichletSineFun_def]; ring)

/-- Twofold integration by parts relating Fourier sine coefficients of `f''` and `f` under
homogeneous Dirichlet boundary conditions `f(0) = f(π) = 0`. -/
private theorem repr_second_deriv_eq {f f' f'' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt f' (f'' x) x)
    (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (hf : MemLp f 2 heatMeasure) (hf'' : MemLp f'' 2 heatMeasure) (n : ℕ) :
    dirichletSineBasis.repr (hf''.toLp f'') n =
      -(((n + 1 : ℕ) : ℝ) ^ 2) * dirichletSineBasis.repr (hf.toLp f) n := by
  have : IsFiniteMeasure heatMeasure := heatMeasure_isFinite
  have hf'_cont : ContinuousOn f' (Set.uIcc 0 Real.pi) :=
    fun x hx => (hf'_deriv x hx).continuousAt.continuousWithinAt
  have hf'_int : IntervalIntegrable f' volume 0 Real.pi := hf'_cont.intervalIntegrable
  have hf''_int : IntervalIntegrable f'' volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).2 (hf''.integrable one_le_two)
  set φ' : ℝ → ℝ :=
    fun x => Real.sqrt (2 / Real.pi) * ((n + 1 : ℕ) : ℝ) * Real.cos (((n + 1 : ℕ) : ℝ) * x)
  have hφ'_cont : Continuous φ' :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hφ''_cont : Continuous (fun x => -(((n + 1 : ℕ) : ℝ) ^ 2) * dirichletSineFun n x) :=
    continuous_const.mul (continuous_dirichletSineFun n)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_dirichletSineFun n x) hf'_deriv
    (hφ'_cont.intervalIntegrable 0 Real.pi) hf''_int
  rw [dirichletSineFun_pi, dirichletSineFun_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_dirichletSineFun_deriv n x) hf_deriv
    (hφ''_cont.intervalIntegrable 0 Real.pi) hf'_int
  rw [hfpi, hf0, mul_zero, mul_zero, sub_self, zero_sub] at hibp2
  have hlhs : dirichletSineBasis.repr (hf''.toLp f'') n =
      ∫ x in (0 : ℝ)..Real.pi, dirichletSineFun n x * f'' x := by
    rw [dirichletSineBasis.repr_apply_apply, inner_dirichletSineBasis_eq_integral,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf''.coeFn_toLp] with x hx
    rw [hx]
  have hrhs : dirichletSineBasis.repr (hf.toLp f) n =
      ∫ x in (0 : ℝ)..Real.pi, dirichletSineFun n x * f x := by
    rw [dirichletSineBasis.repr_apply_apply, inner_dirichletSineBasis_eq_integral,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [hlhs, hrhs, hibp1, hibp2, neg_neg]
  have hmul : (fun x => -(((n + 1 : ℕ) : ℝ) ^ 2) * dirichletSineFun n x * f x) =
      fun x => -(((n + 1 : ℕ) : ℝ) ^ 2) * (dirichletSineFun n x * f x) := by
    ext x; ring
  rw [hmul, intervalIntegral.integral_const_mul]

/-- Any $C^2$ function on $[0, \pi]$ with $f(0) = f(\pi) = 0$ and $f'' \in L^2([0, \pi])$ belongs
to the infinitesimal generator domain of `heatSemigroup1D a`. -/
theorem mem_heatSemigroup1D_domain_of_hasDerivAt (a : ℝ) {f f' f'' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt f' (f'' x) x)
    (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (hf : MemLp f 2 heatMeasure) (hf'' : MemLp f'' 2 heatMeasure) :
    hf.toLp f ∈ (heatSemigroup1D a).domain := by
  rw [mem_heatSemigroup1D_domain_iff]
  have hsum : Summable (fun n : ℕ => (dirichletSineBasis.repr (hf''.toLp f'') n) ^ 2) :=
    (memℓp_two_iff _).mp (dirichletSineBasis.repr (hf''.toLp f'')).2
  refine (hsum.mul_left ((a ^ 2) ^ 2)).congr fun n => ?_
  rw [repr_second_deriv_eq hf_deriv hf'_deriv hf0 hfpi hf hf'' n]
  ring

/-- Classical Dirichlet boundary characterization of the generator of `heatSemigroup1D a`: on
$C^2([0, \pi])$ functions with $f(0) = f(\pi) = 0$ and $f'' \in L^2([0, \pi])$, the generator
acts as $A_0 f = a^2 f''$. -/
theorem heatSemigroup1D_generator_eq_second_deriv (a : ℝ) {f f' f'' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt f (f' x) x)
    (hf'_deriv : ∀ x ∈ Set.uIcc 0 Real.pi, HasDerivAt f' (f'' x) x)
    (hf0 : f 0 = 0) (hfpi : f Real.pi = 0)
    (hf : MemLp f 2 heatMeasure) (hf'' : MemLp f'' 2 heatMeasure) :
    (heatSemigroup1D a).generator
        ⟨hf.toLp f, by
          rw [(heatSemigroup1D a).generator_domain]
          exact mem_heatSemigroup1D_domain_of_hasDerivAt a hf_deriv hf'_deriv hf0 hfpi hf hf''⟩ =
      a ^ 2 • hf''.toLp f'' := by
  have hmem := mem_heatSemigroup1D_domain_of_hasDerivAt a hf_deriv hf'_deriv hf0 hfpi hf hf''
  apply dirichletSineBasis.repr.injective
  ext n
  have hgen := heatSemigroup1D_generator_repr a ⟨hf.toLp f, hmem⟩ n
  rw [hgen, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    repr_second_deriv_eq hf_deriv hf'_deriv hf0 hfpi hf hf'' n]
  ring

end Papers.arxiv_2110_12515

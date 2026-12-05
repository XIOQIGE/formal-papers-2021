module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Jacob, Hans Zwart, "Observability
   for port-Hamiltonian systems", arXiv:2104.12364, https://arxiv.org/abs/2104.12364. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Observability.Basic
public import Papers.arxiv_2104_12364.Defs
public import Papers.arxiv_2104_12364.Section4

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.LinearAlgebra.LinearPMap.DomainPow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.DomainPow

/-!
# Finite-Time Exact Observability of Port-Hamiltonian Systems (`Re G₀ = 0`)

Formalizes the finite-time exact observability theorem (Theorem 3.1) and the repaired
skew-adjoint `G₀` corollary (Proposition 3.1) from Section 4 of Jacob–Zwart
("Observability for port-Hamiltonian systems"):

* `PortHamiltonianSemigroup.thm_main`: every port-Hamiltonian semigroup with invertible combined
  boundary matrix `W_BC` and `Re G₀ = 0` is exactly observable in finite time, via a
  rectangular characteristic-multiplier energy-flux argument on `D(A²)` lifted to `D(A)` by
  resolvent regularization.
* `PortHamiltonianSemigroup.prop_thmJaKa_repaired`: corollary when `G₀ᴴ = -G₀` and `IsUnit W_BC`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2104_12364

open SemigroupObservability SemigroupTheory TauCeti TauCeti.Semigroups

/-! ### 1. Smooth `C¹` ramp function and characteristic cutoff -/

private def chi (s : ℝ) : ℝ :=
  3 * (max 0 (min 1 s)) ^ 2 - 2 * (max 0 (min 1 s)) ^ 3

private def chi' (s : ℝ) : ℝ :=
  6 * max 0 (min 1 s) * (1 - max 0 (min 1 s))

private lemma continuous_chi : Continuous chi := by
  change Continuous fun s ↦ 3 * (max 0 (min 1 s)) ^ 2 - 2 * (max 0 (min 1 s)) ^ 3; fun_prop

private lemma continuous_chi' : Continuous chi' := by
  change Continuous fun s ↦ 6 * max 0 (min 1 s) * (1 - max 0 (min 1 s)); fun_prop

private lemma chi_of_nonpos {s : ℝ} (hs : s ≤ 0) : chi s = 0 := by
  have h2 : max 0 (min 1 s) = 0 := by rw [min_eq_right (hs.trans zero_le_one)]; exact max_eq_left hs
  simp [chi, h2]

private lemma chi_of_one_le {s : ℝ} (hs : 1 ≤ s) : chi s = 1 := by
  have h2 : max 0 (min 1 s) = 1 := by rw [min_eq_left hs]; exact max_eq_right zero_le_one
  simp [chi, h2]; norm_num

private lemma max_zero_min_one_bounds (s : ℝ) :
    0 ≤ max 0 (min 1 s) ∧ max 0 (min 1 s) ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma chi_nonneg (s : ℝ) : 0 ≤ chi s := by
  have ⟨hr0, hr1⟩ := max_zero_min_one_bounds s
  change 0 ≤ 3 * (max 0 (min 1 s)) ^ 2 - 2 * (max 0 (min 1 s)) ^ 3
  nlinarith [sq_nonneg (max 0 (min 1 s))]

private lemma chi_le_one (s : ℝ) : chi s ≤ 1 := by
  have ⟨hr0, hr1⟩ := max_zero_min_one_bounds s
  change 3 * (max 0 (min 1 s)) ^ 2 - 2 * (max 0 (min 1 s)) ^ 3 ≤ 1
  nlinarith [sq_nonneg (1 - max 0 (min 1 s))]

private lemma chi'_nonneg (s : ℝ) : 0 ≤ chi' s := by
  have ⟨hr0, hr1⟩ := max_zero_min_one_bounds s
  change 0 ≤ 6 * max 0 (min 1 s) * (1 - max 0 (min 1 s)); nlinarith

private lemma chi_eq_poly_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    chi s = 3 * s ^ 2 - 2 * s ^ 3 := by
  have hM : max 0 (min 1 s) = s := by rw [min_eq_right h1]; exact max_eq_right h0
  simp [chi, hM]

private lemma chi'_eq_poly_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    chi' s = 6 * s * (1 - s) := by
  have hM : max 0 (min 1 s) = s := by rw [min_eq_right h1]; exact max_eq_right h0
  simp [chi', hM]

private lemma hasDerivAt_chi_poly (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * s * (1 - s)) s :=
  (((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv
    (by ring)

private lemma hasDerivAt_chi (s : ℝ) : HasDerivAt chi (chi' s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have h_ev : chi =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iic_mem_nhds hs0) fun _ ht ↦ chi_of_nonpos ht
    have hd : chi' s = 0 := by
      dsimp only [chi']; simp [min_eq_right (hs0.le.trans zero_le_one), max_eq_left hs0.le]
    rw [hd]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h_ev
  · have hd0 : chi' 0 = 0 := by rw [chi'_eq_poly_of_mem le_rfl zero_le_one]; ring
    have hL : HasDerivWithinAt chi (chi' 0) (Iic 0) 0 := by
      rw [hd0]; exact (hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)).congr
        (fun _ ht ↦ chi_of_nonpos ht) (chi_of_nonpos le_rfl)
    have hR : HasDerivWithinAt chi (chi' 0) (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (chi' 0) (Ici 0) 0 := by
        rw [hd0]; exact ((hasDerivAt_chi_poly 0).congr_deriv (by ring)).hasDerivWithinAt
      exact hp.congr_of_eventuallyEq_of_mem (Filter.eventually_of_mem
        (inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds zero_lt_one))
        fun _ ht ↦ chi_eq_poly_of_mem ht.1 ht.2) (le_rfl : (0 : ℝ) ∈ Ici 0)
    have hU := hL.union hR; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have h_ev : chi =ᶠ[𝓝 s] fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1)
          fun _ ht ↦ chi_eq_poly_of_mem ht.1.le ht.2.le
      rw [chi'_eq_poly_of_mem hs0.le hs1.le]
      exact (hasDerivAt_chi_poly s).congr_of_eventuallyEq h_ev
    · have hd1 : chi' 1 = 0 := by rw [chi'_eq_poly_of_mem zero_le_one le_rfl]; ring
      have hL : HasDerivWithinAt chi (chi' 1) (Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (chi' 1) (Iic 1) 1 := by
          rw [hd1]; exact ((hasDerivAt_chi_poly 1).congr_deriv (by ring)).hasDerivWithinAt
        exact hp.congr_of_eventuallyEq_of_mem (Filter.eventually_of_mem
          (inter_mem_nhdsWithin (Iic 1) (Ici_mem_nhds zero_lt_one))
          fun _ ht ↦ chi_eq_poly_of_mem ht.2 ht.1) (le_rfl : (1 : ℝ) ∈ Iic 1)
      have hR : HasDerivWithinAt chi (chi' 1) (Ici 1) 1 := by
        rw [hd1]; exact (hasDerivWithinAt_const 1 (Ici 1) (1 : ℝ)).congr
          (fun _ ht ↦ chi_of_one_le ht) (chi_of_one_le le_rfl)
      have hU := hL.union hR; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU
    · have h_ev : chi =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Ici_mem_nhds hs1) fun _ ht ↦ chi_of_one_le ht
      have hd : chi' s = 0 := by dsimp only [chi']; simp [min_eq_left hs1.le]
      rw [hd]; exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq h_ev

private def phiCutoff (α t₀ ξ t : ℝ) : ℝ := chi (t - α * ξ) * chi (t₀ - α * ξ - t)

private def dphi_dxi (α t₀ ξ t : ℝ) : ℝ :=
  (-α) * chi' (t - α * ξ) * chi (t₀ - α * ξ - t) +
    chi (t - α * ξ) * ((-α) * chi' (t₀ - α * ξ - t))

private def dphi_dt (α t₀ ξ t : ℝ) : ℝ :=
  chi' (t - α * ξ) * chi (t₀ - α * ξ - t) + chi (t - α * ξ) * (-chi' (t₀ - α * ξ - t))

private lemma continuous_phiCutoff (α t₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ phiCutoff α t₀ p.1 p.2) :=
  (continuous_chi.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).mul
    (continuous_chi.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).sub
      continuous_snd))

private lemma continuous_dphi_dxi (α t₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ dphi_dxi α t₀ p.1 p.2) := by
  have ha : Continuous (fun p : ℝ × ℝ ↦ p.2 - α * p.1) := by fun_prop
  have hb : Continuous (fun p : ℝ × ℝ ↦ t₀ - α * p.1 - p.2) := by fun_prop
  exact ((continuous_const.mul (continuous_chi'.comp ha)).mul (continuous_chi.comp hb)).add
    ((continuous_chi.comp ha).mul (continuous_const.mul (continuous_chi'.comp hb)))

private lemma continuous_dphi_dt (α t₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ dphi_dt α t₀ p.1 p.2) := by
  have ha : Continuous (fun p : ℝ × ℝ ↦ p.2 - α * p.1) := by fun_prop
  have hb : Continuous (fun p : ℝ × ℝ ↦ t₀ - α * p.1 - p.2) := by fun_prop
  exact ((continuous_chi'.comp ha).mul (continuous_chi.comp hb)).add
    ((continuous_chi.comp ha).mul (continuous_chi'.comp hb).neg)

private lemma phiCutoff_nonneg (α t₀ ξ t : ℝ) : 0 ≤ phiCutoff α t₀ ξ t :=
  mul_nonneg (chi_nonneg _) (chi_nonneg _)

private lemma phiCutoff_le_one (α t₀ ξ t : ℝ) : phiCutoff α t₀ ξ t ≤ 1 :=
  (mul_le_mul (chi_le_one _) (chi_le_one _) (chi_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma phiCutoff_zero_time {α t₀ ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    phiCutoff α t₀ ξ 0 = 0 := by
  rw [phiCutoff, chi_of_nonpos (by nlinarith : 0 - α * ξ ≤ 0), zero_mul]

private lemma phiCutoff_end_time {α t₀ ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 ≤ ξ) :
    phiCutoff α t₀ ξ t₀ = 0 := by
  rw [phiCutoff, chi_of_nonpos (by nlinarith : t₀ - α * ξ - t₀ ≤ 0), mul_zero]

private lemma phiCutoff_plateau {α ξ t : ℝ} (hα : 0 ≤ α) (hξ : ξ ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (α + 1) (α + 2)) : phiCutoff α (2 * α + 3) ξ t = 1 := by
  rw [phiCutoff, chi_of_one_le (by nlinarith [ht.1, hξ.2]),
    chi_of_one_le (by nlinarith [ht.2, hξ.2]), mul_one]

private lemma hasDerivAt_phiCutoff_xi (α t₀ ξ t : ℝ) :
    HasDerivAt (fun η ↦ phiCutoff α t₀ η t) (dphi_dxi α t₀ ξ t) ξ := by
  have h1 : HasDerivAt (fun η : ℝ ↦ t - α * η) (-α) ξ := by
    simpa using (((hasDerivAt_id' ξ).const_mul α).const_sub t)
  have h2 : HasDerivAt (fun η : ℝ ↦ t₀ - α * η - t) (-α) ξ := by
    simpa using ((((hasDerivAt_id' ξ).const_mul α).const_sub t₀).sub_const t)
  have hc1 := (hasDerivAt_chi (t - α * ξ)).comp ξ h1
  have hc2 := (hasDerivAt_chi (t₀ - α * ξ - t)).comp ξ h2
  dsimp only [Function.comp_def] at hc1 hc2
  exact (hc1.fun_mul hc2).congr_deriv (by dsimp only [dphi_dxi]; ring)

private lemma hasDerivAt_phiCutoff_t (α t₀ ξ t : ℝ) :
    HasDerivAt (fun s ↦ phiCutoff α t₀ ξ s) (dphi_dt α t₀ ξ t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - α * ξ) 1 t := (hasDerivAt_id' t).sub_const (α * ξ)
  have h2 : HasDerivAt (fun s : ℝ ↦ t₀ - α * ξ - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (t₀ - α * ξ)
  have hc1 := (hasDerivAt_chi (t - α * ξ)).comp t h1
  have hc2 := (hasDerivAt_chi (t₀ - α * ξ - t)).comp t h2
  dsimp only [Function.comp_def] at hc1 hc2
  exact (hc1.fun_mul hc2).congr_deriv (by dsimp only [dphi_dt]; ring)

private lemma dphi_characteristic_nonpos {α t₀ ξ t β : ℝ} (hβ : |β| ≤ α) :
    dphi_dxi α t₀ ξ t - β * dphi_dt α t₀ ξ t ≤ 0 := by
  have hβ_bounds := abs_le.mp hβ
  rw [show dphi_dxi α t₀ ξ t - β * dphi_dt α t₀ ξ t =
      (-α - β) * (chi' (t - α * ξ) * chi (t₀ - α * ξ - t)) +
        (-α + β) * (chi (t - α * ξ) * chi' (t₀ - α * ξ - t)) by
      dsimp only [dphi_dxi, dphi_dt]; ring]
  have hp1 := mul_nonneg (chi'_nonneg (t - α * ξ)) (chi_nonneg (t₀ - α * ξ - t))
  have hp2 := mul_nonneg (chi_nonneg (t - α * ξ)) (chi'_nonneg (t₀ - α * ξ - t))
  nlinarith [hβ_bounds.1, hβ_bounds.2]

private def psiWeight (α C_Q t₀ η t : ℝ) : ℝ :=
  Real.exp (-2 * C_Q * η) * phiCutoff α t₀ η t

private def dpsiWeight_dxi (α C_Q t₀ η t : ℝ) : ℝ :=
  (-2 * C_Q) * psiWeight α C_Q t₀ η t + Real.exp (-2 * C_Q * η) * dphi_dxi α t₀ η t

private def dpsiWeight_dt (α C_Q t₀ η t : ℝ) : ℝ :=
  Real.exp (-2 * C_Q * η) * dphi_dt α t₀ η t

private lemma continuous_psiWeight (α C_Q t₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ psiWeight α C_Q t₀ p.1 p.2) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (continuous_phiCutoff α t₀)

private lemma continuous_dpsiWeight_dxi (α C_Q t₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ dpsiWeight_dxi α C_Q t₀ p.1 p.2) :=
  (continuous_const.mul (continuous_psiWeight α C_Q t₀)).add
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (continuous_dphi_dxi α t₀))

private lemma continuous_dpsiWeight_dt (α C_Q t₀ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ dpsiWeight_dt α C_Q t₀ p.1 p.2) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (continuous_dphi_dt α t₀)

private lemma hasDerivAt_psiWeight_xi (α C_Q t₀ η t : ℝ) :
    HasDerivAt (fun s ↦ psiWeight α C_Q t₀ s t) (dpsiWeight_dxi α C_Q t₀ η t) η := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * C_Q * s))
      ((-2 * C_Q) * Real.exp (-2 * C_Q * η)) η := by
    simpa [mul_comm] using ((hasDerivAt_id η).const_mul (-2 * C_Q)).exp
  refine (he.mul (hasDerivAt_phiCutoff_xi α t₀ η t)).congr_deriv ?_
  dsimp only [dpsiWeight_dxi, psiWeight]; ring

private lemma hasDerivAt_psiWeight_t (α C_Q t₀ η t : ℝ) :
    HasDerivAt (fun r ↦ psiWeight α C_Q t₀ η r) (dpsiWeight_dt α C_Q t₀ η t) t :=
  ((hasDerivAt_phiCutoff_t α t₀ η t).const_mul (Real.exp (-2 * C_Q * η))).congr_deriv rfl

/-! ### 2. Matrix diagonalization and calculus helpers -/

private lemma intervalIntegral_hasDerivWithinAt_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ℝ → F} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g ζ) (Icc 0 1) ζ :=
  have : Fact (ζ ∈ Icc (0 : ℝ) 1) := ⟨hζ⟩
  intervalIntegral.integral_hasDerivWithinAt_right
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1).2
      (hg.integrableOn_Icc.mono_set (Icc_subset_Icc_right hζ.2)))
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ζ) (hg ζ hζ)

private lemma intervalIntegrable_rect_right {g : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 t₀)) (ht₀ : 0 ≤ t₀) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ g (η, t)) volume 0 t₀ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀).2 <|
    (hg.comp ((continuousOn_const (s := Icc 0 t₀)).prodMk continuousOn_id)
      fun _ ht ↦ ⟨hη, ht⟩).integrableOn_compact isCompact_Icc

private lemma intervalIntegrable_rect_left {g : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 t₀)) {ζ t : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) t₀) :
    IntervalIntegrable (fun η ↦ g (η, t)) volume 0 ζ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1).2 <|
    (hg.comp ((continuousOn_id (s := Icc 0 ζ)).prodMk continuousOn_const)
      fun _ hη ↦ ⟨⟨hη.1, hη.2.trans hζ.2⟩, ht⟩).integrableOn_compact isCompact_Icc

private lemma integrableOn_uncurry_rect {g : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc 0 1 ×ˢ Icc 0 t₀))
    {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hc : c ∈ Icc (0 : ℝ) t₀) (hd : d ∈ Icc (0 : ℝ) t₀) (hcd : c ≤ d) :
    IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc c d) := by
  refine ((hg.mono (prod_mono (Icc_subset_Icc ha.1 hb.2)
    (Icc_subset_Icc hc.1 hd.2))).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
  rw [uIoc_of_le hab, uIoc_of_le hcd]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private lemma intervalIntegrable_integral_rect_left {g : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc c d)) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, g x y) volume a b := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg
  have hleft := hg.integral_prod_left; rw [uIoc_of_le hab] at hleft
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
  have heq : (fun x ↦ ∫ y in c..d, g x y) = fun x ↦ ∫ y in uIoc c d, Function.uncurry g (x, y) := by
    ext x; rw [intervalIntegral.integral_of_le hcd, uIoc_of_le hcd]; rfl
  simpa only [heq] using hleft

private lemma intervalIntegrable_integral_rect_right {g : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc c d)) :
    IntervalIntegrable (fun y ↦ ∫ x in a..b, g x y) volume c d := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg
  have hright := hg.integral_prod_right; rw [uIoc_of_le hcd] at hright
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd, IntegrableOn]
  have heq : (fun y ↦ ∫ x in a..b, g x y) = fun y ↦ ∫ x in uIoc a b, Function.uncurry g (x, y) := by
    ext y; rw [intervalIntegral.integral_of_le hab, uIoc_of_le hab]; rfl
  simpa only [heq] using hright

private def clmRLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ]
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun := Matrix.toEuclideanCLM (𝕜 := ℂ)
  map_add' A B := map_add _ A B
  map_smul' r A := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul ℂ r A,
      ← IsScalarTower.algebraMap_smul ℂ r (Matrix.toEuclideanCLM (𝕜 := ℂ) A),
      Complex.coe_algebraMap]
    exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ) A
  cont := Matrix.continuous_toEuclideanCLM

private def conjTransposeRLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' r A := by ext i j; simp [Matrix.conjTranspose_apply]
  cont := by fun_prop

private def restrictScalarsRLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    ({ toFun := fun L ↦ L.restrictScalars ℝ
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (E →L[ℂ] E) →ₗ[ℝ] (E →L[ℝ] E))
    1 fun L ↦ by
      change ‖L.restrictScalars ℝ‖ ≤ 1 * ‖L‖
      rw [one_mul, ContinuousLinearMap.norm_restrictScalars]

private lemma clm_mul_eq_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B

private lemma clm_one_eq_id {n : ℕ} :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))

private lemma hasDerivWithinAt_clm_of_matrix {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {ζ : ℝ} (hf : HasDerivWithinAt f f' s ζ) :
    HasDerivWithinAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (f t))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) f') s ζ :=
  (clmRLM n).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt ζ hf (mapsTo_univ _ _)

private lemma hasDerivWithinAt_clm_apply_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : ℝ → (E →L[ℂ] E)} {L' : E →L[ℂ] E} {u : ℝ → E} {u' : E} {s : Set ℝ} {x : ℝ}
    (hL : HasDerivWithinAt L L' s x) (hu : HasDerivWithinAt u u' s x) :
    HasDerivWithinAt (fun t ↦ L t (u t)) (L' (u x) + L x u') s x := by
  have hL' : HasDerivWithinAt (fun t ↦ (L t).restrictScalars ℝ) (L'.restrictScalars ℝ) s x :=
    (restrictScalarsRLM (E := E)).hasFDerivAt.comp_hasDerivWithinAt x hL
  exact hL'.clm_apply hu

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f x, f'⟫_ℂ).re) x := by
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (HasDerivAt.inner ℂ hf hf)
  dsimp only [Function.comp_def, Complex.reCLM_apply] at h1
  have h_eq : (fun s ↦ (⟪f s, f s⟫_ℂ).re) = (fun s ↦ ‖f s‖ ^ 2) := by
    ext s; simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [h_eq] at h1
  refine h1.congr_deriv ?_
  rw [Complex.add_re, ← inner_conj_symm (f x) f', Complex.conj_re]; ring

namespace PortHamiltonianSystem

variable {n : ℕ} (sys : PortHamiltonianSystem n)

private lemma isUnit_det_P₁ : IsUnit sys.P₁.det := (Matrix.isUnit_iff_isUnit_det _).mp sys.hP₁_unit

private lemma isUnit_det_Hsmooth {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : IsUnit (sys.Hsmooth ζ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (sys.Hsmooth_isUnit ζ hζ)

private lemma isUnit_det_Smat {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : IsUnit (sys.Smat ζ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (sys.hSmat_unit ζ hζ)

private lemma Δ_eq_diagonal {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.Δ ζ = Matrix.diagonal (fun k ↦ sys.Δ ζ k k) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, sys.hΔ_diag ζ hζ i j hij]

private lemma Δ_inv_eq_diagonal {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    (sys.Δ ζ)⁻¹ = Matrix.diagonal (fun k ↦ (sys.Δ ζ k k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  conv_lhs => arg 1; rw [sys.Δ_eq_diagonal hζ]
  rw [Matrix.diagonal_mul_diagonal,
    show (fun k ↦ sys.Δ ζ k k * (sys.Δ ζ k k)⁻¹) = fun _ ↦ (1 : ℂ) from
      funext fun k ↦ mul_inv_cancel₀ (sys.Δ_real_and_nonzero ζ hζ k).2,
    Matrix.diagonal_one]

private lemma Δ_inv_mul_Δ {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : (sys.Δ ζ)⁻¹ * sys.Δ ζ = 1 := by
  rw [sys.Δ_inv_eq_diagonal hζ]; conv_lhs => arg 2; rw [sys.Δ_eq_diagonal hζ]
  rw [Matrix.diagonal_mul_diagonal,
    show (fun k ↦ (sys.Δ ζ k k)⁻¹ * sys.Δ ζ k k) = fun _ ↦ (1 : ℂ) from
      funext fun k ↦ inv_mul_cancel₀ (sys.Δ_real_and_nonzero ζ hζ k).2,
    Matrix.diagonal_one]

private lemma Δ_conjTranspose {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : (sys.Δ ζ)ᴴ = sys.Δ ζ := by
  ext i j; by_cases hij : i = j
  · subst hij
    simpa [Matrix.conjTranspose_apply] using
      Complex.conj_eq_iff_im.mpr (sys.Δ_real_and_nonzero ζ hζ i).1
  · simp [Matrix.conjTranspose_apply, sys.hΔ_diag ζ hζ j i (Ne.symm hij),
      sys.hΔ_diag ζ hζ i j hij]

private lemma Hsmooth_mul_P₁ {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.Hsmooth ζ * sys.P₁ = (sys.Smat ζ)ᴴ * sys.Δ ζ * ((sys.Smat ζ)⁻¹)ᴴ := by
  have h1 := congrArg Matrix.conjTranspose (sys.P₁_mul_Hsmooth ζ)
  rw [Matrix.conjTranspose_mul, (sys.Hsmooth_isHermitian ζ hζ).eq, sys.hP₁_herm.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sys.Δ_conjTranspose hζ] at h1
  simpa [Matrix.mul_assoc] using h1

private lemma clm_Hsmooth_inv_comp_Hsmooth {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) = 1 := by
  rw [← clm_mul_eq_comp, Matrix.nonsing_inv_mul _ (sys.isUnit_det_Hsmooth hζ), clm_one_eq_id]

private lemma clm_P₁_inv_comp_P₁ :
    Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ = 1 := by
  rw [← clm_mul_eq_comp, Matrix.nonsing_inv_mul _ sys.isUnit_det_P₁, clm_one_eq_id]

private def SinvH (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ := ((sys.Smat ζ)⁻¹)ᴴ

private def SinvH' (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ := derivWithin sys.SinvH (Icc 0 1) ζ

private lemma SinvH_contDiffOn : ContDiffOn ℝ 1 sys.SinvH (Icc (0 : ℝ) 1) :=
  (conjTransposeRLM n).contDiff.comp_contDiffOn sys.hSmatInv_c1

private lemma SinvH_continuousOn : ContinuousOn sys.SinvH (Icc (0 : ℝ) 1) :=
  sys.SinvH_contDiffOn.continuousOn

private lemma SinvH'_continuousOn : ContinuousOn sys.SinvH' (Icc (0 : ℝ) 1) :=
  sys.SinvH_contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

private lemma hasDerivWithinAt_SinvH {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt sys.SinvH (sys.SinvH' ζ) (Icc 0 1) ζ :=
  ((sys.SinvH_contDiffOn.differentiableOn one_ne_zero) ζ hζ).hasDerivWithinAt

private lemma SmatH_mul_SinvH {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    (sys.Smat ζ)ᴴ * sys.SinvH ζ = 1 := by
  rw [SinvH, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ (sys.isUnit_det_Smat hζ),
    Matrix.conjTranspose_one]

private lemma SinvH_mul_SmatH {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.SinvH ζ * (sys.Smat ζ)ᴴ = 1 := by
  rw [SinvH, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ (sys.isUnit_det_Smat hζ),
    Matrix.conjTranspose_one]

private def realInvDiag (t : ℝ) (k : Fin n) : ℝ := ((sys.Δ t k k).re)⁻¹

private lemma realInvDiag_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin n) :
    (sys.realInvDiag t k : ℂ) = (sys.Δ t k k)⁻¹ := by
  have hre : ((sys.Δ t k k).re : ℂ) = sys.Δ t k k :=
    Complex.ext rfl (sys.Δ_real_and_nonzero t ht k).1.symm
  rw [realInvDiag, Complex.ofReal_inv, hre]

private lemma realInvDiag_continuousOn (k : Fin n) :
    ContinuousOn (fun t ↦ sys.realInvDiag t k) (Icc (0 : ℝ) 1) :=
  ContinuousOn.inv₀
    (Complex.reCLM.continuous.comp_continuousOn
      ((continuous_apply k).comp_continuousOn
        ((continuous_apply k).comp_continuousOn sys.hΔ_c1.continuousOn)))
    fun t ht h0 ↦ (sys.Δ_real_and_nonzero t ht k).2
      (Complex.ext h0 (sys.Δ_real_and_nonzero t ht k).1)

private lemma Δ_inv_continuousOn : ContinuousOn (fun ζ ↦ (sys.Δ ζ)⁻¹) (Icc (0 : ℝ) 1) := by
  have hdiag : ContinuousOn
      (fun ζ ↦ Matrix.diagonal fun k ↦ (sys.realInvDiag ζ k : ℂ)) (Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [Function.comp_def] using
        Complex.ofRealCLM.continuous.comp_continuousOn (sys.realInvDiag_continuousOn i)
    · simpa [hij] using continuousOn_const
  refine hdiag.congr fun ζ hζ ↦ ?_
  rw [sys.Δ_inv_eq_diagonal hζ]; ext i j
  by_cases hij : i = j <;> simp [hij, sys.realInvDiag_eq hζ]

private lemma abs_realInvDiag_le_opNorm {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (k : Fin n) :
    |sys.realInvDiag ζ k| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ζ)⁻¹‖ := by
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  have hact : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ζ)⁻¹ e = (sys.realInvDiag ζ k : ℂ) • e := by
    ext i; rw [Matrix.toEuclideanCLM_apply_apply, sys.Δ_inv_eq_diagonal hζ]
    by_cases hik : i = k <;> simp [e, hik, PiLp.smul_apply, sys.realInvDiag_eq hζ]
  have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ζ)⁻¹) e
  rwa [hact, norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_one] at hle

private lemma Δ_inv_apply_coord {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1)
    (w : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ζ)⁻¹ w k = (sys.realInvDiag ζ k : ℂ) * w k := by
  rw [Matrix.toEuclideanCLM_apply_apply, sys.Δ_inv_eq_diagonal hζ]
  simp [Matrix.diagonal_apply, sys.realInvDiag_eq hζ k]

private def Qmat (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  -((sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ * sys.G₀ * (sys.Smat ζ)ᴴ) +
    sys.SinvH' ζ * (sys.Smat ζ)ᴴ

private lemma Qmat_continuousOn : ContinuousOn sys.Qmat (Icc (0 : ℝ) 1) := by
  have hSH : ContinuousOn (fun ζ ↦ (sys.Smat ζ)ᴴ) (Icc (0 : ℝ) 1) :=
    (conjTransposeRLM n).continuous.comp_continuousOn sys.hSmat_c1.continuousOn
  exact ((((sys.Δ_inv_continuousOn.mul sys.SinvH_continuousOn).mul sys.Hsmooth_continuousOn).mul
    continuousOn_const).mul hSH).neg.add (sys.SinvH'_continuousOn.mul hSH)

private lemma SinvH_mul_P₁_inv_eq {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.SinvH ζ * sys.P₁⁻¹ = (sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ := by
  have h1 : ((sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ) * sys.P₁ = sys.SinvH ζ := by
    calc ((sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ) * sys.P₁
        = (sys.Δ ζ)⁻¹ * sys.SinvH ζ * (sys.Hsmooth ζ * sys.P₁) := by simp only [Matrix.mul_assoc]
      _ = (sys.Δ ζ)⁻¹ * (sys.SinvH ζ * (sys.Smat ζ)ᴴ) * sys.Δ ζ * ((sys.Smat ζ)⁻¹)ᴴ := by
            rw [sys.Hsmooth_mul_P₁ hζ]; simp only [Matrix.mul_assoc]
      _ = (sys.Δ ζ)⁻¹ * sys.Δ ζ * sys.SinvH ζ := by
            rw [sys.SinvH_mul_SmatH hζ, Matrix.mul_one, ← SinvH, Matrix.mul_assoc]
      _ = sys.SinvH ζ := by rw [sys.Δ_inv_mul_Δ hζ, Matrix.one_mul]
  calc sys.SinvH ζ * sys.P₁⁻¹
      = (((sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ) * sys.P₁) * sys.P₁⁻¹ := by rw [h1]
    _ = (sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ sys.isUnit_det_P₁, Matrix.mul_one]

end PortHamiltonianSystem

/-! ### 3. Pointwise PDE along `D(A²)` orbits and energy-flux estimate -/

namespace PortHamiltonianSemigroup

variable {n : ℕ} {sys : PortHamiltonianSystem n}

private lemma phRep_orbit_hasDerivWithinAt_space (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (t : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun η ↦ sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin x₀ t)) η)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ξ)⁻¹
          (sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin
            ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t)) ξ) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀
            (sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin x₀ t)) ξ)))
      (Icc 0 1) ξ := by
  let A := sem.S.complexGenerator sem.hS_lin
  let v₀ : A.domain := ⟨A x₀, hx₀⟩
  let ox := orbitInDomain sem.S sem.hS_lin x₀
  let ov := orbitInDomain sem.S sem.hS_lin v₀
  let x_op := sem.toPhOpDom (ox t)
  let x_dom := sem.toPhDom (ox t)
  let u := sys.phRep x_dom
  let u' := sys.phRepDeriv x_dom
  let v := sys.phRep (sem.toPhDom (ov t))
  let w : ℝ → EuclideanSpace ℂ (Fin n) := fun η ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth η)⁻¹ (v η) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u η))
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹).continuous.comp_continuousOn <|
      (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Hsmooth_inv_continuousOn).prodMk
          (sys.phRep_continuousOn (sem.toPhDom (ov t))))).sub
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀).continuous.comp_continuousOn
          (sys.phRep_continuousOn x_dom))
  have hu'_ae : u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w := by
    have hAx : sys.phOperator x_op = (ov t : EnergyVec sys) := by
      rw [sem.phOperator_toPhOpDom]
      change A (ox t) = (ov t : EnergyVec sys)
      rw [complexGenerator_orbitInDomain, coe_orbitInDomain]
    have hae_v : ∀ᵐ η ∂volume.restrict (Ioo (0 : ℝ) 1),
        (ov t : EnergyVec sys).toLp η = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth η)⁻¹ (v η) := by
      filter_upwards [sys.phRep_ae_eq (sem.toPhDom (ov t)),
        ae_restrict_mem measurableSet_Ioo] with η hη hIoo
      dsimp only [v]; rw [hη, sem.coe_toPhDom, ← ContinuousLinearMap.comp_apply,
        sys.clm_Hsmooth_inv_comp_Hsmooth (Ioo_subset_Icc_self hIoo), one_apply_eq_self]
    have hx_eq : (⟨(x_op : EnergyVec sys), sys.phOperator_domain ▸ x_op.2⟩ : sys.phDomain) =
        x_dom := Subtype.ext ((sem.coe_toPhOpDom _).trans (sem.coe_toPhDom _).symm)
    filter_upwards [sys.phOperator_apply_toLp x_op, hae_v] with η hOp hV
    rw [hAx, hx_eq, hV] at hOp
    have hP2 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹) (eq_sub_of_add_eq hOp.symm)
    rwa [← ContinuousLinearMap.comp_apply, sys.clm_P₁_inv_comp_P₁, one_apply_eq_self] at hP2
  have hu_int : ∀ η ∈ Icc (0 : ℝ) 1, u η = u 0 + ∫ s in (0 : ℝ)..η, w s := fun η hη ↦ by
    have hsub := (sys.phRep_isW1pInterval x_dom).integral_eq_sub one_le_two
      (left_mem_Icc.mpr zero_le_one) hη
    have hsubIoc : volume.restrict (uIoc 0 η) ≤ volume.restrict (Ioo (0 : ℝ) 1) := by
      rw [uIoc_of_le hη.1]
      exact (Measure.restrict_mono_set (μ := volume) (Ioc_subset_Ioc_right hη.2)).trans_eq
        (Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm)
    rw [← intervalIntegral.integral_congr_ae_restrict (hu'_ae.filter_mono (ae_mono hsubIoc))]
    change u η = u 0 + ∫ s in (0 : ℝ)..η, u' s; rw [hsub]; abel
  exact ((hasDerivWithinAt_const ξ (Icc 0 1) (u 0)).add
    (intervalIntegral_hasDerivWithinAt_Icc hw_cont hξ)).congr
    (fun η hη ↦ hu_int η hη) (hu_int ξ hξ) |>.congr_deriv (zero_add (w ξ))

private def zOrbit (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (t η : ℝ) : EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH η)
    (sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin x₀ t)) η)

private def qOrbit (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (t η : ℝ) : EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat η) (sem.zOrbit x₀ t η)

private lemma zOrbit_continuousOn (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (t₀ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sem.zOrbit x₀ p.2 p.1) (Icc 0 1 ×ˢ Icc 0 t₀) :=
  isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (((Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.SinvH_continuousOn).comp
      (continuousOn_fst (s := Icc 0 1 ×ˢ Icc 0 t₀)) fun _ hp ↦ hp.1).prodMk
      ((sem.phRep_orbit_continuousOn x₀).comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ hp ↦ ⟨trivial, hp.1⟩))

private lemma qOrbit_continuousOn (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (t₀ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sem.qOrbit x₀ p.2 p.1) (Icc 0 1 ×ˢ Icc 0 t₀) :=
  isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (((Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Qmat_continuousOn).comp
      (continuousOn_fst (s := Icc 0 1 ×ˢ Icc 0 t₀)) fun _ hp ↦ hp.1).prodMk
      (sem.zOrbit_continuousOn x₀ t₀))

private lemma zOrbit_hasDerivWithinAt_space (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (t : ℝ) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun η ↦ sem.zOrbit x₀ t η)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ξ)⁻¹
        (sem.zOrbit ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t ξ) + sem.qOrbit x₀ t ξ)
      (Icc 0 1) ξ := by
  let uξ := sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin x₀ t)) ξ
  let vξ := sys.phRep (sem.toPhDom (orbitInDomain sem.S sem.hS_lin
    ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t)) ξ
  let zξ := sem.zOrbit x₀ t ξ
  refine (hasDerivWithinAt_clm_apply_real (hasDerivWithinAt_clm_of_matrix
    (sys.hasDerivWithinAt_SinvH hξ))
    (sem.phRep_orbit_hasDerivWithinAt_space x₀ hx₀ t hξ)).congr_deriv ?_
  have hu_eq : uξ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Smat ξ)ᴴ zξ := by
    dsimp only [zξ, zOrbit, uξ]; rw [← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp,
      sys.SmatH_mul_SinvH hξ, clm_one_eq_id, one_apply_eq_self]
  have h_cancel : (sys.Δ ξ)⁻¹ * sys.SinvH ξ * sys.Hsmooth ξ * (sys.Hsmooth ξ)⁻¹ =
      (sys.Δ ξ)⁻¹ * sys.SinvH ξ := by
    rw [Matrix.mul_assoc ((sys.Δ ξ)⁻¹ * sys.SinvH ξ),
      Matrix.mul_nonsing_inv _ (sys.isUnit_det_Hsmooth hξ), Matrix.mul_one]
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH' ξ) uξ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH' ξ * (sys.Smat ξ)ᴴ) zξ := by
    conv_lhs => rw [hu_eq]; rw [← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp]
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH ξ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ξ)⁻¹ vξ -
            Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ uξ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ξ)⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH ξ) vξ) -
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((sys.Δ ξ)⁻¹ * sys.SinvH ξ * sys.Hsmooth ξ * sys.G₀ * (sys.Smat ξ)ᴴ) zξ := by
    rw [map_sub, map_sub]; congr 1
    · rw [← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp, sys.SinvH_mul_P₁_inv_eq hξ,
        ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp, h_cancel, clm_mul_eq_comp,
        ContinuousLinearMap.comp_apply]
    · conv_lhs => rw [hu_eq]
      rw [← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp, sys.SinvH_mul_P₁_inv_eq hξ,
        ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp,
        ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp]
  have hQ : sem.qOrbit x₀ t ξ =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((sys.Δ ξ)⁻¹ * sys.SinvH ξ * sys.Hsmooth ξ * sys.G₀ * (sys.Smat ξ)ᴴ) zξ) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH' ξ * (sys.Smat ξ)ᴴ) zξ := by
    dsimp only [qOrbit]; rw [PortHamiltonianSystem.Qmat, map_add, map_neg, add_apply, neg_apply]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH' ξ) uξ +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH ξ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ξ)⁻¹ vξ -
            Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ uξ)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ ξ)⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH ξ) vξ) + sem.qOrbit x₀ t ξ
  rw [h1, h2, hQ]; abel

private lemma zOrbit_hasDerivWithinAt_time (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    {t ξ : ℝ} (ht : 0 ≤ t) (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r ↦ sem.zOrbit x₀ r ξ)
      (sem.zOrbit ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t ξ) (Ici 0) t :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH ξ)).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivWithinAt t (sem.phRep_orbit_hasDerivWithinAt x₀ hx₀ ht hξ)

private def fluxTerm (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (k : Fin n) (η t : ℝ) : ℝ :=
  psiWeight α C_Q t₀ η t * ‖sem.zOrbit x₀ t η k‖ ^ 2

private def dfluxTerm_dxi (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (k : Fin n) (η t : ℝ) : ℝ :=
  dpsiWeight_dxi α C_Q t₀ η t * ‖sem.zOrbit x₀ t η k‖ ^ 2 +
    psiWeight α C_Q t₀ η t * (2 * (⟪sem.zOrbit x₀ t η k, (sys.realInvDiag η k : ℂ) *
      sem.zOrbit ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t η k +
      sem.qOrbit x₀ t η k⟫_ℂ).re)

private def dfluxTerm_dt (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (k : Fin n) (η t : ℝ) : ℝ :=
  dpsiWeight_dt α C_Q t₀ η t * ‖sem.zOrbit x₀ t η k‖ ^ 2 +
    psiWeight α C_Q t₀ η t * (2 * (⟪sem.zOrbit x₀ t η k,
      sem.zOrbit ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t η k⟫_ℂ).re)

private lemma fluxTerm_continuousOn (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) (k : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sem.fluxTerm α C_Q t₀ x₀ k p.1 p.2)
      (Icc 0 1 ×ˢ Icc 0 t₀) :=
  (continuous_psiWeight α C_Q t₀).continuousOn.mul
    ((((EuclideanSpace.proj k).continuous.comp_continuousOn
      (sem.zOrbit_continuousOn x₀ t₀)).norm).pow 2)

private lemma dfluxTerm_dxi_continuousOn (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (k : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k p.1 p.2)
      (Icc 0 1 ×ˢ Icc 0 t₀) := by
  have hzk := (EuclideanSpace.proj k).continuous.comp_continuousOn (sem.zOrbit_continuousOn x₀ t₀)
  have hwk := (EuclideanSpace.proj k).continuous.comp_continuousOn
    (sem.zOrbit_continuousOn ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t₀)
  have hqk := (EuclideanSpace.proj k).continuous.comp_continuousOn (sem.qOrbit_continuousOn x₀ t₀)
  have hβ : ContinuousOn (fun p : ℝ × ℝ ↦ (sys.realInvDiag p.1 k : ℂ)) (Icc 0 1 ×ˢ Icc 0 t₀) :=
    (Complex.ofRealCLM.continuous.comp_continuousOn (sys.realInvDiag_continuousOn k)).comp
      (continuousOn_fst (s := Icc 0 1 ×ˢ Icc 0 t₀)) fun _ hp ↦ hp.1
  exact ((continuous_dpsiWeight_dxi α C_Q t₀).continuousOn.mul ((hzk.norm).pow 2)).add
    ((continuous_psiWeight α C_Q t₀).continuousOn.mul (continuousOn_const.mul
      (Complex.reCLM.continuous.comp_continuousOn (hzk.inner ((hβ.mul hwk).add hqk)))))

private lemma dfluxTerm_dt_continuousOn (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (k : Fin n) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k p.1 p.2)
      (Icc 0 1 ×ˢ Icc 0 t₀) := by
  have hzk := (EuclideanSpace.proj k).continuous.comp_continuousOn (sem.zOrbit_continuousOn x₀ t₀)
  have hwk := (EuclideanSpace.proj k).continuous.comp_continuousOn
    (sem.zOrbit_continuousOn ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩ t₀)
  exact ((continuous_dpsiWeight_dt α C_Q t₀).continuousOn.mul ((hzk.norm).pow 2)).add
    ((continuous_psiWeight α C_Q t₀).continuousOn.mul (continuousOn_const.mul
      (Complex.reCLM.continuous.comp_continuousOn (hzk.inner hwk))))

private lemma hasDerivAt_fluxTerm_xi (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (k : Fin n) (t : ℝ) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ sem.fluxTerm α C_Q t₀ x₀ k s t)
      (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t) η := by
  let v₀ : (sem.S.complexGenerator sem.hS_lin).domain :=
    ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩
  have hzk_d : HasDerivAt (fun s ↦ sem.zOrbit x₀ t s k)
      ((sys.realInvDiag η k : ℂ) * sem.zOrbit v₀ t η k + sem.qOrbit x₀ t η k) η := by
    have hp := ((EuclideanSpace.proj k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt η
      ((sem.zOrbit_hasDerivWithinAt_space x₀ hx₀ t (Ioo_subset_Icc_self hη)).hasDerivAt
        (Icc_mem_nhds hη.1 hη.2))
    dsimp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      EuclideanSpace.proj] at hp
    refine hp.congr_deriv ?_; rw [map_add, PiLp.proj_apply, PiLp.proj_apply]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ η)⁻¹ (sem.zOrbit v₀ t η) k + _ = _
    rw [sys.Δ_inv_apply_coord (Ioo_subset_Icc_self hη)]
  exact (hasDerivAt_psiWeight_xi α C_Q t₀ η t).mul (hasDerivAt_norm_sq_complex hzk_d)

private lemma hasDerivAt_fluxTerm_t (sem : PortHamiltonianSemigroup sys) (α C_Q t₀ : ℝ)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    (k : Fin n) {η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) t₀) :
    HasDerivAt (fun r ↦ sem.fluxTerm α C_Q t₀ x₀ k η r)
      (sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t) t := by
  let v₀ : (sem.S.complexGenerator sem.hS_lin).domain :=
    ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩
  have hzk_d : HasDerivAt (fun r ↦ sem.zOrbit x₀ r η k) (sem.zOrbit v₀ t η k) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      EuclideanSpace.proj, PiLp.proj_apply] using
      ((EuclideanSpace.proj k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        ((sem.zOrbit_hasDerivWithinAt_time x₀ hx₀ ht.1.le hη).hasDerivAt (Ici_mem_nhds ht.1))
  exact (hasDerivAt_psiWeight_t α C_Q t₀ η t).mul (hasDerivAt_norm_sq_complex hzk_d)

private lemma fluxTerm_integral_diff (sem : PortHamiltonianSemigroup sys) {α C_Q t₀ : ℝ}
    (hα : 0 ≤ α) (ht₀ : 0 ≤ t₀) (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (k : Fin n) :
    (∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k ζ t) -
        (∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k 0 t) =
      ∫ η in (0 : ℝ)..ζ, ∫ t in (0 : ℝ)..t₀,
        (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
          sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t) := by
  have hFc := sem.fluxTerm_continuousOn α C_Q t₀ x₀ k
  have hxi := sem.dfluxTerm_dxi_continuousOn α C_Q t₀ x₀ hx₀ k
  have ht := sem.dfluxTerm_dt_continuousOn α C_Q t₀ x₀ hx₀ k
  have hftc_xi : ∀ t ∈ Icc (0 : ℝ) t₀,
      sem.fluxTerm α C_Q t₀ x₀ k ζ t - sem.fluxTerm α C_Q t₀ x₀ k 0 t =
        ∫ η in (0 : ℝ)..ζ, sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t := fun t ht_mem ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hζ.1
      (hFc.comp ((continuousOn_id (s := Icc 0 ζ)).prodMk continuousOn_const)
        fun _ hη ↦ ⟨⟨hη.1, hη.2.trans hζ.2⟩, ht_mem⟩)
      (fun η hη ↦ sem.hasDerivAt_fluxTerm_xi α C_Q t₀ x₀ hx₀ k t ⟨hη.1, hη.2.trans_le hζ.2⟩)
      (intervalIntegrable_rect_left hxi hζ ht_mem)).symm
  have hftc_t : ∀ η ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..t₀, sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t = 0 :=
    fun η hη ↦ by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀
          (hFc.comp ((continuousOn_const (s := Icc 0 t₀)).prodMk continuousOn_id)
            fun _ ht' ↦ ⟨hη, ht'⟩)
          (fun t ht' ↦ sem.hasDerivAt_fluxTerm_t α C_Q t₀ x₀ hx₀ k hη ht')
          (intervalIntegrable_rect_right ht ht₀ hη)]
      simp [fluxTerm, psiWeight, phiCutoff_zero_time hα hη.1, phiCutoff_end_time hα hη.1]
  have h_inner_eq :
      EqOn (fun η ↦ ∫ t in (0 : ℝ)..t₀, sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t)
        (fun η ↦ ∫ t in (0 : ℝ)..t₀, (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
          sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t))
        (uIcc 0 ζ) := fun η hη ↦ by
    have hη1 : η ∈ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hζ.1] at hη; exact ⟨hη.1, hη.2.trans hζ.2⟩
    dsimp only; rw [intervalIntegral.integral_sub (intervalIntegrable_rect_right hxi ht₀ hη1)
      ((intervalIntegrable_rect_right ht ht₀ hη1).const_mul _), hftc_t η hη1, sub_zero]
  have hprod := integrableOn_uncurry_rect hxi (left_mem_Icc.mpr zero_le_one) hζ hζ.1
    (left_mem_Icc.mpr ht₀) (right_mem_Icc.mpr ht₀) ht₀
  calc (∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k ζ t) -
          (∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k 0 t)
      = ∫ t in (0 : ℝ)..t₀,
          (sem.fluxTerm α C_Q t₀ x₀ k ζ t - sem.fluxTerm α C_Q t₀ x₀ k 0 t) :=
        (intervalIntegral.integral_sub (intervalIntegrable_rect_right hFc ht₀ hζ)
          (intervalIntegrable_rect_right hFc ht₀ (left_mem_Icc.mpr zero_le_one))).symm
    _ = ∫ t in (0 : ℝ)..t₀, ∫ η in (0 : ℝ)..ζ, sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t :=
        intervalIntegral.integral_congr fun t ht' ↦ hftc_xi t (uIcc_of_le ht₀ ▸ ht')
    _ = ∫ η in (0 : ℝ)..ζ, ∫ t in (0 : ℝ)..t₀, sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t :=
        (intervalIntegral_intervalIntegral_swap hprod).symm
    _ = ∫ η in (0 : ℝ)..ζ, ∫ t in (0 : ℝ)..t₀,
          (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
            sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t) :=
        intervalIntegral.integral_congr h_inner_eq

private lemma sum_dflux_characteristic_nonpos (sem : PortHamiltonianSemigroup sys) {α C_Q t₀ : ℝ}
    (hΔ_bd : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ k : Fin n, |sys.realInvDiag ζ k| ≤ α)
    (hQ_bd : ∀ ζ ∈ Icc (0 : ℝ) 1, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat ζ)‖ ≤ C_Q)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain)
    {η t : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) :
    ∑ k : Fin n, (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
      sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t) ≤ 0 := by
  let v₀ : (sem.S.complexGenerator sem.hS_lin).domain :=
    ⟨sem.S.complexGenerator sem.hS_lin x₀, hx₀⟩
  let z := sem.zOrbit x₀ t η; let w := sem.zOrbit v₀ t η; let q := sem.qOrbit x₀ t η
  have h_canc : ∀ k : Fin n, (⟪z k, (sys.realInvDiag η k : ℂ) * w k + q k⟫_ℂ).re =
      sys.realInvDiag η k * (⟪z k, w k⟫_ℂ).re + (⟪z k, q k⟫_ℂ).re := fun k ↦ by
    rw [inner_add_right, Complex.add_re, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul]
  have hterm : ∀ k : Fin n,
      sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
        sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t =
      (-2 * C_Q * psiWeight α C_Q t₀ η t) * ‖z k‖ ^ 2 + Real.exp (-2 * C_Q * η) *
        ((dphi_dxi α t₀ η t - sys.realInvDiag η k * dphi_dt α t₀ η t) * ‖z k‖ ^ 2) +
        2 * psiWeight α C_Q t₀ η t * (⟪z k, q k⟫_ℂ).re := fun k ↦ by
    dsimp only [dfluxTerm_dxi, dfluxTerm_dt, dpsiWeight_dxi, dpsiWeight_dt]; rw [h_canc k]; ring
  rw [show ∑ k : Fin n, (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
        sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t) =
      (-2 * C_Q * psiWeight α C_Q t₀ η t) * ‖z‖ ^ 2 + Real.exp (-2 * C_Q * η) *
        ∑ k : Fin n, (dphi_dxi α t₀ η t - sys.realInvDiag η k * dphi_dt α t₀ η t) * ‖z k‖ ^ 2 +
        2 * psiWeight α C_Q t₀ η t * (⟪z, q⟫_ℂ).re by
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
    congr 1; rw [PiLp.inner_apply, Complex.re_sum]]
  have h_char2 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-2 * C_Q * η))
    (Finset.sum_nonpos (s := Finset.univ) fun k _ ↦
      mul_nonpos_of_nonpos_of_nonneg
        (dphi_characteristic_nonpos (t₀ := t₀) (ξ := η) (t := t) (hΔ_bd η hη k))
        (sq_nonneg ‖z k‖))
  have hqn : ‖q‖ ≤ C_Q * ‖z‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hQ_bd η hη) (norm_nonneg z))
  have h_Q : (⟪z, q⟫_ℂ).re ≤ C_Q * ‖z‖ ^ 2 := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm z q).trans (by nlinarith [norm_nonneg z]))
  have hψ_nn : 0 ≤ psiWeight α C_Q t₀ η t :=
    mul_nonneg (Real.exp_nonneg (-2 * C_Q * η)) (phiCutoff_nonneg α t₀ η t)
  linarith [h_char2, mul_le_mul_of_nonneg_left h_Q hψ_nn]

private lemma d2_energy_flux_le (sem : PortHamiltonianSemigroup sys)
    {α C_Q t₀ : ℝ} (hα : 1 ≤ α) (hCQ : 0 ≤ C_Q) (ht₀ : t₀ = 2 * α + 3)
    (hΔ_bd : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ k : Fin n, |sys.realInvDiag ζ k| ≤ α)
    (hQ_bd : ∀ ζ ∈ Icc (0 : ℝ) 1, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat ζ)‖ ≤ C_Q)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain)
    (hx₀ : sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain) :
    ∀ ζ ∈ Icc (0 : ℝ) 1,
      Real.exp (-2 * C_Q) * ∫ t in (α + 1)..(α + 2), ‖sem.zOrbit x₀ t ζ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..t₀, ‖sem.zOrbit x₀ t 0‖ ^ 2 := by
  have hα0 : 0 ≤ α := by linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hz_sq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖sem.zOrbit x₀ p.2 p.1‖ ^ 2)
      (Icc 0 1 ×ˢ Icc 0 t₀) := ((sem.zOrbit_continuousOn x₀ t₀).norm).pow 2
  have hψ_sq_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ psiWeight α C_Q t₀ p.1 p.2 * ‖sem.zOrbit x₀ p.2 p.1‖ ^ 2)
      (Icc 0 1 ×ˢ Icc 0 t₀) := (continuous_psiWeight α C_Q t₀).continuousOn.mul hz_sq_cont
  intro ζ hζ
  have hsum_int : ∀ η ∈ uIcc (0 : ℝ) ζ, ∀ k ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun t ↦ sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
        sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t) volume 0 t₀ :=
    fun η hη k _ ↦ by
      have hη1 : η ∈ Icc (0 : ℝ) 1 := by rw [uIcc_of_le hζ.1] at hη; exact ⟨hη.1, hη.2.trans hζ.2⟩
      exact (intervalIntegrable_rect_right
          (sem.dfluxTerm_dxi_continuousOn α C_Q t₀ x₀ hx₀ k) ht₀_pos.le hη1).sub
        ((intervalIntegrable_rect_right
          (sem.dfluxTerm_dt_continuousOn α C_Q t₀ x₀ hx₀ k) ht₀_pos.le hη1).const_mul _)
  have houter_int : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun η ↦ ∫ t in (0 : ℝ)..t₀, (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
        sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t)) volume 0 ζ :=
    fun k _ ↦ intervalIntegrable_integral_rect_left hζ.1 ht₀_pos.le
      (integrableOn_uncurry_rect
        ((sem.dfluxTerm_dxi_continuousOn α C_Q t₀ x₀ hx₀ k).sub
          (((sys.realInvDiag_continuousOn k).comp
            (continuousOn_fst (s := Icc 0 1 ×ˢ Icc 0 t₀)) fun _ hp ↦ hp.1).mul
            (sem.dfluxTerm_dt_continuousOn α C_Q t₀ x₀ hx₀ k)))
        (left_mem_Icc.mpr zero_le_one) hζ hζ.1
        (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos.le)
  have hsum_le : ∑ k : Fin n,
      ((∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k ζ t) -
        (∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k 0 t)) ≤ 0 := by
    simp_rw [sem.fluxTerm_integral_diff hα0 ht₀_pos.le x₀ hx₀ hζ]
    rw [← intervalIntegral.integral_finsetSum houter_int]
    have h_eq : EqOn
        (fun η ↦ ∑ k : Fin n, ∫ t in (0 : ℝ)..t₀, (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
          sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t))
        (fun η ↦ ∫ t in (0 : ℝ)..t₀, ∑ k : Fin n, (sem.dfluxTerm_dxi α C_Q t₀ x₀ hx₀ k η t -
          sys.realInvDiag η k * sem.dfluxTerm_dt α C_Q t₀ x₀ hx₀ k η t))
        (uIcc 0 ζ) := fun η hη ↦ (intervalIntegral.integral_finsetSum (hsum_int η hη)).symm
    rw [intervalIntegral.integral_congr h_eq, ← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hζ.1 fun η hη ↦ neg_nonneg.mpr ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg ht₀_pos.le fun t _ ↦
      neg_nonneg.mpr (sem.sum_dflux_characteristic_nonpos hΔ_bd hQ_bd x₀ hx₀
        ⟨hη.1, hη.2.trans hζ.2⟩)
  have hF_norm_sq : ∀ η ∈ Icc (0 : ℝ) 1,
      ∑ k : Fin n, ∫ t in (0 : ℝ)..t₀, sem.fluxTerm α C_Q t₀ x₀ k η t =
        ∫ t in (0 : ℝ)..t₀, psiWeight α C_Q t₀ η t * ‖sem.zOrbit x₀ t η‖ ^ 2 := fun η hη ↦ by
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦
      intervalIntegrable_rect_right (sem.fluxTerm_continuousOn α C_Q t₀ x₀ k) ht₀_pos.le hη]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp_rw [fluxTerm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_sub_distrib, hF_norm_sq ζ hζ, hF_norm_sq 0 (left_mem_Icc.mpr zero_le_one)]
    at hsum_le
  have h_le_z0 : ∫ t in (0 : ℝ)..t₀, psiWeight α C_Q t₀ ζ t * ‖sem.zOrbit x₀ t ζ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..t₀, ‖sem.zOrbit x₀ t 0‖ ^ 2 := by
    have hi_lhs : IntervalIntegrable
        (fun t ↦ psiWeight α C_Q t₀ 0 t * ‖sem.zOrbit x₀ t 0‖ ^ 2) volume 0 t₀ :=
      intervalIntegrable_rect_right hψ_sq_cont ht₀_pos.le (left_mem_Icc.mpr zero_le_one)
    have hi_rhs : IntervalIntegrable (fun t ↦ ‖sem.zOrbit x₀ t 0‖ ^ 2) volume 0 t₀ :=
      intervalIntegrable_rect_right hz_sq_cont ht₀_pos.le (left_mem_Icc.mpr zero_le_one)
    exact (sub_nonpos.mp hsum_le).trans (intervalIntegral.integral_mono_on ht₀_pos.le hi_lhs hi_rhs
      fun t _ ↦ mul_le_of_le_one_left (sq_nonneg _) (by
        dsimp only [psiWeight]; rw [mul_zero, Real.exp_zero, one_mul]
        exact phiCutoff_le_one α t₀ 0 t))
  have ha1 : 0 ≤ α + 1 := by linarith
  have ha12 : α + 1 ≤ α + 2 := by linarith
  have ha2t : α + 2 ≤ t₀ := by rw [ht₀]; linarith
  have hi_zeta : IntervalIntegrable
      (fun t ↦ psiWeight α C_Q t₀ ζ t * ‖sem.zOrbit x₀ t ζ‖ ^ 2) volume 0 t₀ :=
    intervalIntegrable_rect_right hψ_sq_cont ht₀_pos.le hζ
  have hsub_icc : uIcc (α + 1) (α + 2) ⊆ uIcc 0 t₀ := by
    rw [uIcc_of_le ha12, uIcc_of_le ht₀_pos.le]; exact Icc_subset_Icc ha1 ha2t
  have h_core_int : IntervalIntegrable (fun t ↦ Real.exp (-2 * C_Q) * ‖sem.zOrbit x₀ t ζ‖ ^ 2)
      volume (α + 1) (α + 2) :=
    ((intervalIntegrable_rect_right hz_sq_cont ht₀_pos.le hζ).mono_set hsub_icc).const_mul _
  have h_mid : ∫ t in (α + 1)..(α + 2), Real.exp (-2 * C_Q) * ‖sem.zOrbit x₀ t ζ‖ ^ 2 ≤
      ∫ t in (α + 1)..(α + 2), psiWeight α C_Q t₀ ζ t * ‖sem.zOrbit x₀ t ζ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on ha12 h_core_int (hi_zeta.mono_set hsub_icc)
      fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hφ1 : phiCutoff α t₀ ζ t = 1 := by rw [ht₀]; exact phiCutoff_plateau hα0 hζ ht
    dsimp only [psiWeight]; rw [hφ1, mul_one]; exact Real.exp_le_exp.mpr (by nlinarith [hζ.2, hCQ])
  have h_split : ∫ t in (α + 1)..(α + 2), psiWeight α C_Q t₀ ζ t * ‖sem.zOrbit x₀ t ζ‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..t₀, psiWeight α C_Q t₀ ζ t * ‖sem.zOrbit x₀ t ζ‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ha12, intervalIntegral.integral_of_le ht₀_pos.le]
    refine setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le).1 hi_zeta)
      (Eventually.of_forall fun t ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (phiCutoff_nonneg α t₀ ζ t)) (sq_nonneg _))
      (Eventually.of_forall fun t ht ↦ ⟨ha1.trans_lt ht.1, ht.2.trans ha2t⟩)
  rw [intervalIntegral.integral_const_mul] at h_mid
  exact h_mid.trans (h_split.trans h_le_z0)

private lemma boundary_phRep_zero_norm_le (sem : PortHamiltonianSemigroup sys)
    (hWBC : IsUnit sys.W_BC) (x : (sem.S.complexGenerator sem.hS_lin).domain) :
    ‖sys.phRep (sem.toPhDom x) 0‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.W_BC⁻¹‖ * ‖sem.output x‖ := by
  let x_dom := sem.toPhDom x
  let u1 := (sys.phRep x_dom 1).ofLp; let u0 := (sys.phRep x_dom 0).ofLp
  have hdet : IsUnit sys.W_BC.det := (Matrix.isUnit_iff_isUnit_det _).mp hWBC
  have hx_dom : (⟨x.1, sys.phOperator_domain ▸
      ((congrArg LinearPMap.domain sem.hgen) ▸ x.2)⟩ : sys.phDomain) = x_dom :=
    Subtype.ext (sem.coe_toPhDom x).symm
  have hW : sys.W_BC *ᵥ Sum.elim u1 u0 = Sum.elim (0 : Fin n → ℂ) (sem.output x).ofLp := by
    rw [sys.W_BC_mulVec, sys.phRep_boundary_zero x_dom, sem.output_apply x, hx_dom,
      WithLp.ofLp_toLp]
  have hu : Sum.elim u1 u0 = sys.W_BC⁻¹ *ᵥ Sum.elim (0 : Fin n → ℂ) (sem.output x).ofLp := by
    rw [← hW, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  let v_in : EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (0 : Fin n → ℂ) (sem.output x).ofLp)
  let v_out : EuclideanSpace ℂ (Fin n ⊕ Fin n) := Matrix.toEuclideanCLM (𝕜 := ℂ) sys.W_BC⁻¹ v_in
  have hv_in_norm : ‖v_in‖ = ‖sem.output x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [v_in]
  have hu0_le : ‖sys.phRep x_dom 0‖ ≤ ‖v_out‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hv_out_eq : v_out.ofLp = Sum.elim u1 u0 := by
      dsimp only [v_out]; rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      simpa [v_in] using hu.symm
    rw [show ∑ i : Fin n, ‖v_out (Sum.inr i)‖ ^ 2 = ∑ i : Fin n, ‖sys.phRep x_dom 0 i‖ ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) (congrFun hv_out_eq (Sum.inr i))]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ‖sys.phRep x_dom 0‖ ≤ ‖v_out‖ := hu0_le
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.W_BC⁻¹‖ * ‖v_in‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.W_BC⁻¹‖ * ‖sem.output x‖ := by rw [hv_in_norm]

private lemma hasDerivWithinAt_coe_orbitInDomain (sem : PortHamiltonianSemigroup sys)
    (x₀ : (sem.S.complexGenerator sem.hS_lin).domain) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r : ℝ ↦ (orbitInDomain sem.S sem.hS_lin x₀ r : EnergyVec sys))
      (sem.S.complexGenerator sem.hS_lin (orbitInDomain sem.S sem.hS_lin x₀ s)) (Ici 0) s := by
  simpa only [coe_orbitInDomain, sem.S.complexGenerator_apply sem.hS_lin] using
    sem.S.realOperator_hasDerivWithinAt_Ici ⟨(x₀ : EnergyVec sys),
      (sem.S.mem_complexDomain_iff sem.hS_lin _).mp
        (sem.S.complexGenerator_domain sem.hS_lin ▸ x₀.2)⟩ hs

private lemma exists_D2_observability_bound (sem : PortHamiltonianSemigroup sys)
    (hWBC : IsUnit sys.W_BC) (hre : sys.reG₀ = 0) :
    ∃ t₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x₀ : (sem.S.complexGenerator sem.hS_lin).domain,
        sem.S.complexGenerator sem.hS_lin x₀ ∈ (sem.S.complexGenerator sem.hS_lin).domain →
          δ * ‖(x₀ : EnergyVec sys)‖ ^ 2 ≤
            ∫ t in (0 : ℝ)..t₀, ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ^ 2 := by
  obtain ⟨c_Δ0, hc_Δ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Δ_inv_continuousOn)
  obtain ⟨c_Q0, hc_Q0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Qmat_continuousOn)
  have hTinv_cont : ContinuousOn
      (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) ((sys.Hsmooth ζ)⁻¹ * (sys.Smat ζ)ᴴ))
      (Icc (0 : ℝ) 1) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (sys.Hsmooth_inv_continuousOn.mul
        ((conjTransposeRLM n).continuous.comp_continuousOn sys.hSmat_c1.continuousOn))
  obtain ⟨C_Tinv0, hC_Tinv0⟩ := isCompact_Icc.exists_bound_of_continuousOn hTinv_cont
  obtain ⟨_, c₂, _, _, hbd_ev⟩ := EnergyVec.exists_norm_equiv sys
  let α : ℝ := max c_Δ0 0 + 1
  let C_Q : ℝ := max c_Q0 0
  let C_Tinv : ℝ := max C_Tinv0 0
  let t₀ : ℝ := 2 * α + 3
  let K₀ : ℝ := (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH 0)‖ *
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.W_BC⁻¹‖) ^ 2
  let K_x : ℝ := c₂ ^ 2 * C_Tinv ^ 2
  let K₁ : ℝ := K_x * Real.exp (2 * C_Q) * K₀
  let C_P : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P_mat‖
  let δ : ℝ := (K₁ + C_P + 1)⁻¹
  have hα : 1 ≤ α := by linarith [le_max_right c_Δ0 0]
  have hCQ : 0 ≤ C_Q := le_max_right _ _
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith
  have hδ_pos : 0 < δ := inv_pos.mpr (by dsimp only [K₁, K_x, K₀, C_P]; positivity)
  have hΔ_bd : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ k : Fin n, |sys.realInvDiag ζ k| ≤ α := fun ζ hζ k ↦
    (sys.abs_realInvDiag_le_opNorm hζ k).trans
      ((hc_Δ0 ζ hζ).trans (by linarith [le_max_left c_Δ0 0]))
  have hQ_bd : ∀ ζ ∈ Icc (0 : ℝ) 1, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat ζ)‖ ≤ C_Q :=
    fun ζ hζ ↦ (hc_Q0 ζ hζ).trans (le_max_left _ _)
  refine ⟨t₀, ht₀_pos, δ, hδ_pos, fun x₀ hx₀ ↦ ?_⟩
  let A := sem.S.complexGenerator sem.hS_lin
  let ox := orbitInDomain sem.S sem.hS_lin x₀
  have hflux := sem.d2_energy_flux_le hα hCQ rfl hΔ_bd hQ_bd x₀ hx₀
  have hz_sq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖sem.zOrbit x₀ p.2 p.1‖ ^ 2)
      (Icc 0 1 ×ˢ Icc 0 t₀) := ((sem.zOrbit_continuousOn x₀ t₀).norm).pow 2
  have ha1 : 0 ≤ α + 1 := by linarith
  have ha12 : α + 1 ≤ α + 2 := by linarith
  have ha2t : α + 2 ≤ t₀ := by dsimp only [t₀]; linarith
  have hz_prod_int : IntegrableOn (Function.uncurry fun ζ t ↦ ‖sem.zOrbit x₀ t ζ‖ ^ 2)
      (uIoc 0 1 ×ˢ uIoc (α + 1) (α + 2)) :=
    integrableOn_uncurry_rect hz_sq_cont (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one ⟨ha1, ha12.trans ha2t⟩ ⟨ha1.trans ha12, ha2t⟩ ha12
  have h_int_zeta :
      Real.exp (-2 * C_Q) * ∫ t in (α + 1)..(α + 2), ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..t₀, ‖sem.zOrbit x₀ t 0‖ ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_integral_rect_left zero_le_one ha12 hz_prod_int).const_mul _)
      intervalIntegrable_const fun ζ hζ ↦ hflux ζ hζ
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral_intervalIntegral_swap hz_prod_int] at h1
  have h_z0_le : ∫ t in (0 : ℝ)..t₀, ‖sem.zOrbit x₀ t 0‖ ^ 2 ≤
      K₀ * ∫ t in (0 : ℝ)..t₀, ‖sem.output (ox t)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht₀_pos.le
      (intervalIntegrable_rect_right hz_sq_cont ht₀_pos.le (left_mem_Icc.mpr zero_le_one))
      ((sem.output_graphBounded.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 t₀).const_mul
        K₀) fun t _ ↦ ?_
    have h3 : ‖sem.zOrbit x₀ t 0‖ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH 0)‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) sys.W_BC⁻¹‖) * ‖sem.output (ox t)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_left (sem.boundary_phRep_zero_norm_le hWBC (ox t))
          (norm_nonneg _)).trans_eq (by ring))
    simpa [K₀, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h_ox_le : ∀ t ∈ Icc (0 : ℝ) t₀,
      ‖(ox t : EnergyVec sys)‖ ^ 2 ≤ K_x * ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 :=
    fun t ht ↦ by
      have hae : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
          ‖(ox t : EnergyVec sys).toLp ζ‖ ^ 2 ≤ C_Tinv ^ 2 * ‖sem.zOrbit x₀ t ζ‖ ^ 2 := by
        filter_upwards [sys.phRep_ae_eq (sem.toPhDom (ox t)),
          ae_restrict_mem measurableSet_Ioo] with ζ hζ_eq hIoo
        have hζ := Ioo_subset_Icc_self hIoo
        have hmat : ((sys.Hsmooth ζ)⁻¹ * (sys.Smat ζ)ᴴ) * (sys.SinvH ζ * sys.Hsmooth ζ) = 1 := by
          rw [Matrix.mul_assoc ((sys.Hsmooth ζ)⁻¹), ← Matrix.mul_assoc (sys.Smat ζ)ᴴ,
            sys.SmatH_mul_SinvH hζ, Matrix.one_mul,
            Matrix.nonsing_inv_mul _ (sys.isUnit_det_Hsmooth hζ)]
        have hid : Matrix.toEuclideanCLM (𝕜 := ℂ) ((sys.Hsmooth ζ)⁻¹ * (sys.Smat ζ)ᴴ)
            (sem.zOrbit x₀ t ζ) = (ox t : EnergyVec sys).toLp ζ := by
          dsimp only [zOrbit, ox]
          rw [hζ_eq, sem.coe_toPhDom, ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp,
            ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp,
            Matrix.mul_assoc ((sys.Hsmooth ζ)⁻¹ * (sys.Smat ζ)ᴴ), hmat, clm_one_eq_id,
            one_apply_eq_self]
        have hn : ‖(ox t : EnergyVec sys).toLp ζ‖ ≤ C_Tinv * ‖sem.zOrbit x₀ t ζ‖ :=
          hid ▸ (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hC_Tinv0 ζ hζ).trans (le_max_left _ _)) (norm_nonneg _))
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
      have h2 : ‖(ox t : EnergyVec sys).toLp‖ ^ 2 ≤
          C_Tinv ^ 2 * ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (ox t : EnergyVec sys).toLp]
        have hz_t_int : IntegrableOn (fun ζ ↦ C_Tinv ^ 2 * ‖sem.zOrbit x₀ t ζ‖ ^ 2)
            (Ioo 0 1) volume :=
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
            (intervalIntegrable_rect_left hz_sq_cont (right_mem_Icc.mpr zero_le_one) ht)).mono_set
            Ioo_subset_Ioc_self).const_mul _
        refine (integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
          hz_t_int hae).trans_eq ?_
        rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]
      calc ‖(ox t : EnergyVec sys)‖ ^ 2
          ≤ c₂ ^ 2 * ‖(ox t : EnergyVec sys).toLp‖ ^ 2 := by
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hbd_ev (ox t)).2 2
        _ ≤ c₂ ^ 2 * (C_Tinv ^ 2 * ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2) := by gcongr
        _ = K_x * ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 := by dsimp only [K_x]; ring
  have hox_cont : Continuous (fun t ↦ ‖(ox t : EnergyVec sys)‖ ^ 2) := by
    dsimp only [ox]; simp_rw [coe_orbitInDomain]
    exact (continuous_pow 2).comp (sem.S.continuous_realOperator_apply (x₀ : EnergyVec sys)).norm
  have h_slice : ∫ t in (α + 1)..(α + 2), ‖(ox t : EnergyVec sys)‖ ^ 2 ≤
      K₁ * ∫ t in (0 : ℝ)..t₀, ‖sem.output (ox t)‖ ^ 2 := by
    have h_m1 : ∫ t in (α + 1)..(α + 2), ‖(ox t : EnergyVec sys)‖ ^ 2 ≤
        K_x * ∫ t in (α + 1)..(α + 2), ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ha12 (hox_cont.intervalIntegrable _ _)
        ((intervalIntegrable_integral_rect_right zero_le_one ha12 hz_prod_int).const_mul K_x)
        fun t ht ↦ h_ox_le t ⟨ha1.trans ht.1, ht.2.trans ha2t⟩
    have h_m2 : ∫ t in (α + 1)..(α + 2), ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 ≤
        Real.exp (2 * C_Q) * ∫ t in (0 : ℝ)..t₀, ‖sem.zOrbit x₀ t 0‖ ^ 2 := by
      rw [show (-2 * C_Q : ℝ) = -(2 * C_Q) by ring, Real.exp_neg] at h_int_zeta
      exact (inv_mul_le_iff₀ (Real.exp_pos (2 * C_Q))).mp h_int_zeta
    calc ∫ t in (α + 1)..(α + 2), ‖(ox t : EnergyVec sys)‖ ^ 2
        ≤ K_x * ∫ t in (α + 1)..(α + 2), ∫ ζ in (0 : ℝ)..1, ‖sem.zOrbit x₀ t ζ‖ ^ 2 := h_m1
      _ ≤ K_x * (Real.exp (2 * C_Q) * (K₀ * ∫ t in (0 : ℝ)..t₀, ‖sem.output (ox t)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (h_m2.trans (mul_le_mul_of_nonneg_left h_z0_le (Real.exp_nonneg _)))
            (by dsimp only [K_x]; positivity)
      _ = K₁ * ∫ t in (0 : ℝ)..t₀, ‖sem.output (ox t)‖ ^ 2 := by dsimp only [K₁]; ring
  let e : ℝ → ℝ := fun s ↦ ‖(ox s : EnergyVec sys)‖ ^ 2
  let e' : ℝ → ℝ := fun s ↦
    (⟪A (ox s), (ox s : EnergyVec sys)⟫_ℂ + ⟪(ox s : EnergyVec sys), A (ox s)⟫_ℂ).re
  have he'_cont : Continuous e' := by
    have hx : Continuous (fun s ↦ (ox s : EnergyVec sys)) := by
      dsimp only [ox]; simp_rw [coe_orbitInDomain]
      exact sem.S.continuous_realOperator_apply (x₀ : EnergyVec sys)
    have hAx : Continuous (fun s ↦ A (ox s)) := by
      dsimp only [A, ox]; simp_rw [complexGenerator_orbitInDomain]
      exact sem.S.continuous_realOperator_apply (A x₀)
    exact Complex.continuous_re.comp
      ((Continuous.inner (𝕜 := ℂ) hAx hx).add (Continuous.inner (𝕜 := ℂ) hx hAx))
  have he_deriv : ∀ {s : ℝ}, 0 ≤ s → HasDerivWithinAt e (e' s) (Ici 0) s := fun {s} hs ↦ by
    have h_orb := sem.hasDerivWithinAt_coe_orbitInDomain x₀ hs
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
      (HasDerivWithinAt.inner ℂ h_orb h_orb)
    dsimp only [Function.comp_def, Complex.reCLM_apply] at h1
    have h_eq : (fun r ↦ (⟪(ox r : EnergyVec sys), (ox r : EnergyVec sys)⟫_ℂ).re) = e := by
      ext r; simp [e, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    exact (h_eq ▸ h1).congr_deriv (by
      dsimp only [e', A, ox]; rw [Complex.add_re, Complex.add_re, add_comm])
  have he'_lb : ∀ s : ℝ, -(C_P * ‖sem.output (ox s)‖ ^ 2) ≤ e' s := fun s ↦ by
    have hlya := sys.prop_lya hWBC (sem.toPhOpDom (ox s))
    have hG0 := sys.integral_re_inner_G₀_eq_zero hre (sem.toPhDom (ox s))
    have h_dom : (⟨(sem.toPhOpDom (ox s) : EnergyVec sys),
        sys.phOperator_domain ▸ (sem.toPhOpDom (ox s)).2⟩ : sys.phDomain) =
        sem.toPhDom (ox s) := Subtype.ext ((sem.coe_toPhOpDom _).trans (sem.coe_toPhDom _).symm)
    have h_op_dom : (⟨(ox s : EnergyVec sys),
        (congrArg LinearPMap.domain sem.hgen) ▸ (ox s).2⟩ : sys.phOperator.domain) =
        sem.toPhOpDom (ox s) := Subtype.ext (sem.coe_toPhOpDom _).symm
    rw [h_dom, hG0, add_zero, sem.phOperator_toPhOpDom, sem.coe_toPhOpDom] at hlya
    rwa [sem.output_eq_phOutput, h_op_dom]
  have he_rev : ∀ t ∈ Icc (α + 1) (α + 2),
      ‖(x₀ : EnergyVec sys)‖ ^ 2 ≤
        ‖(ox t : EnergyVec sys)‖ ^ 2 + C_P * ∫ s in (0 : ℝ)..t₀, ‖sem.output (ox s)‖ ^ 2 :=
    fun t ht ↦ by
      have ht0 : 0 ≤ t := ha1.trans ht.1
      have hftc : ∫ s in (0 : ℝ)..t, e' s = e t - e 0 :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hox_cont.continuousOn
          (fun s hs ↦ (he_deriv hs.1.le).mono (Ioi_subset_Ici hs.1.le))
          (he'_cont.intervalIntegrable _ _)
      have hmono : ∫ s in (0 : ℝ)..t, -(C_P * ‖sem.output (ox s)‖ ^ 2) ≤
          ∫ s in (0 : ℝ)..t, e' s :=
        intervalIntegral.integral_mono_on ht0
          ((sem.output_graphBounded.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0
            t).const_mul C_P).neg (he'_cont.intervalIntegrable 0 t) fun s _ ↦ he'_lb s
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hftc] at hmono
      have h_sub_int : ∫ s in (0 : ℝ)..t, ‖sem.output (ox s)‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..t₀, ‖sem.output (ox s)‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht₀_pos.le]
        exact setIntegral_mono_set
          (sem.output_graphBounded.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 t₀).1
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans (ht.2.trans ha2t)⟩)
      have he0 : e 0 = ‖(x₀ : EnergyVec sys)‖ ^ 2 := by simp [e, ox]
      have hCP_nn : 0 ≤ C_P := norm_nonneg _
      nlinarith
  have h_int_t : ‖(x₀ : EnergyVec sys)‖ ^ 2 ≤
      (K₁ + C_P) * ∫ t in (0 : ℝ)..t₀, ‖sem.output (ox t)‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on ha12 (intervalIntegrable_const (μ := volume))
      ((hox_cont.intervalIntegrable _ _).add intervalIntegrable_const) he_rev
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
        (hox_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, show (α + 2) - (α + 1) = 1 by ring, one_smul, smul_eq_mul,
      one_mul] at hmono
    linarith
  have h_out_nn : 0 ≤ ∫ t in (0 : ℝ)..t₀, ‖sem.output (ox t)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht₀_pos.le fun _ _ ↦ sq_nonneg _
  have hδ_le : δ * (K₁ + C_P) ≤ 1 := by
    dsimp only [δ]; rw [inv_mul_le_iff₀ (by dsimp only [K₁, K_x, K₀, C_P]; positivity)]; linarith
  exact (mul_le_mul_of_nonneg_left h_int_t hδ_pos.le).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hδ_le h_out_nn])

/-! ### 4. Main finite-time observability theorems (Theorem 3.1, Proposition 3.1) -/

/-- Every port-Hamiltonian semigroup with invertible combined boundary matrix `W_BC` and
`Re G₀ = 0` is exactly observable in finite time (Theorem 3.1, `JaZw20.tex:345-357`). -/
theorem thm_main (sem : PortHamiltonianSemigroup sys)
    (hWBC : IsUnit sys.W_BC) (hre : sys.reG₀ = 0) :
    IsExactObservableFiniteTime sem.S sem.hS_lin sem.output := by
  obtain ⟨t₀, ht₀_pos, δ, hδ_pos, hD2⟩ := sem.exists_D2_observability_bound hWBC hre
  rw [isExactObservableFiniteTime_iff]
  refine ⟨t₀, ht₀_pos, δ, hδ_pos, fun x₀ ↦ ?_⟩
  let A := sem.S.complexGenerator sem.hS_lin
  obtain ⟨w, M, hb⟩ := sem.S.existsGrowthBound
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * max w 0)
  let nk : ℕ → ℕ := fun k ↦ k + K₀
  have hk_w : ∀ k : ℕ, K₀ ≤ k → w < (k : ℝ) := fun k hk ↦ by
    have : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [le_max_left w 0, le_max_right w 0]
  have hk_res : ∀ k : ℕ, K₀ ≤ k → (k : ℂ) ∈ A.resolventSet := fun k hk ↦
    sem.S.mem_resolventSet_complexGenerator sem.hS_lin hb (by simpa using hk_w k hk)
  have hk_bd : ∀ k : ℕ, K₀ ≤ k → ‖A.resolvent (k : ℂ)‖ ≤ M / ((k : ℝ) - w) := fun k hk ↦ by
    have h1 := sem.S.norm_resolvent_complexGenerator_le sem.hS_lin hb
      (by simpa using hk_w k hk : w < ((k : ℂ)).re)
    rwa [Complex.natCast_re] at h1
  have h_res : ∀ k : ℕ, (nk k : ℂ) ∈ A.resolventSet := fun k ↦ hk_res _ (Nat.le_add_left K₀ k)
  let y_k : ℕ → A.domain := fun k ↦
    ⟨(nk k : ℂ) • A.resolvent (nk k : ℂ) (x₀ : EnergyVec sys),
      Submodule.smul_mem _ _ (LinearPMap.resolvent_mem_domain (h_res k) (x₀ : EnergyVec sys))⟩
  have hy_D2 : ∀ k : ℕ, A (y_k k) ∈ A.domain := fun k ↦ by
    have hy_p2 : (y_k k : EnergyVec sys) ∈ A.domainPow 2 :=
      Submodule.smul_mem _ _ (TauCeti.resolvent_mem_domainPow_succ (h_res k)
        (by rw [LinearPMap.domainPow_one]; exact x₀.2))
    have hmem : A ⟨(y_k k : EnergyVec sys), A.domainPow_succ_le_domain 1 hy_p2⟩ ∈
        A.domainPow 1 := LinearPMap.apply_mem_domainPow hy_p2
    rwa [LinearPMap.domainPow_one] at hmem
  have hAy_eq : ∀ k : ℕ, A (y_k k) = (nk k : ℂ) • A.resolvent (nk k : ℂ) (A x₀) := fun k ↦ by
    have h1 : A (y_k k) = (nk k : ℂ) • A ⟨A.resolvent (nk k : ℂ) (x₀ : EnergyVec sys),
        LinearPMap.resolvent_mem_domain (h_res k) _⟩ :=
      A.map_smul (nk k : ℂ) ⟨_, LinearPMap.resolvent_mem_domain (h_res k) _⟩
    rw [h1, ← LinearPMap.resolvent_apply_comm (h_res k) x₀]
  have h_ev_res : ∀ᶠ k : ℕ in atTop, (k : ℂ) ∈ A.resolventSet :=
    eventually_atTop.mpr ⟨K₀, hk_res⟩
  have hR_zero : Tendsto (fun k : ℕ ↦ ‖A.resolvent (k : ℂ)‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ (k : ℝ) - w) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -w))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨K₀, hk_bd⟩) (tendsto_const_nhds.div_atTop hsub)
  have hy_lim : Tendsto (fun k : ℕ ↦ (y_k k : EnergyVec sys)) atTop (𝓝 (x₀ : EnergyVec sys)) :=
    (LinearPMap.tendsto_smul_resolvent_apply_of_mem (A := A) (z := fun k : ℕ ↦ (k : ℂ))
      h_ev_res hR_zero x₀).comp (tendsto_add_atTop_nat K₀)
  have hAy_lim : Tendsto (fun k : ℕ ↦ A (y_k k)) atTop (𝓝 (A x₀)) := by
    have h_ev_bd : ∀ᶠ k : ℕ in atTop, ‖(k : ℂ) • A.resolvent (k : ℂ)‖ ≤ 2 * M :=
      eventually_atTop.mpr ⟨K₀, fun k hk ↦ by
        have hk' : 2 * max w 0 < (k : ℝ) := hK₀.trans_le (by exact_mod_cast hk)
        have hk_pos : 0 < (k : ℝ) := by linarith [le_max_right w 0]
        rw [norm_smul, Complex.norm_natCast]
        calc (k : ℝ) * ‖A.resolvent (k : ℂ)‖
            ≤ (k : ℝ) * (M / ((k : ℝ) - w)) := mul_le_mul_of_nonneg_left (hk_bd k hk) hk_pos.le
          _ = M * ((k : ℝ) / ((k : ℝ) - w)) := by ring
          _ ≤ M * 2 := mul_le_mul_of_nonneg_left
              ((div_le_iff₀ (sub_pos.mpr (hk_w k hk))).mpr (by linarith [le_max_left w 0]))
              (zero_le_one.trans hb.one_le)
          _ = 2 * M := by ring⟩
    have hdense : Dense (A.domain : Set (EnergyVec sys)) := by
      have hd := sem.S.dense_complexDomain sem.hS_lin
      rwa [← sem.S.complexGenerator_domain sem.hS_lin] at hd
    exact ((LinearPMap.tendsto_smul_resolvent_apply h_ev_res hR_zero h_ev_bd hdense (A x₀)).comp
      (tendsto_add_atTop_nat K₀)).congr fun k ↦ (hAy_eq k).symm
  obtain ⟨K_C, hK_C, hbd_C⟩ := (isGraphBounded_iff _ _).mp sem.output_graphBounded
  let C_S : ℝ := M * Real.exp (max w 0 * t₀)
  have hC_S : 0 ≤ C_S := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  let ε_k : ℕ → ℝ := fun k ↦ K_C * C_S * (‖(y_k k : EnergyVec sys) - (x₀ : EnergyVec sys)‖ +
    ‖A (y_k k) - A x₀‖)
  have hε_lim : Tendsto ε_k atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hy_lim
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hAy_lim
    simpa [ε_k] using ((h1.add h2).const_mul (K_C * C_S))
  have hε_nn : ∀ k : ℕ, 0 ≤ ε_k k := fun k ↦ by dsimp only [ε_k]; positivity
  have hdiff_bd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) t₀,
      ‖sem.output (orbitInDomain sem.S sem.hS_lin (y_k k) t) -
        sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ≤ ε_k k := fun k t ht ↦ by
    let d := orbitInDomain sem.S sem.hS_lin (y_k k - x₀) t
    have hd : d = orbitInDomain sem.S sem.hS_lin (y_k k) t -
        orbitInDomain sem.S sem.hS_lin x₀ t := by
      dsimp only [d]; rw [sub_eq_add_neg, orbitInDomain_add_vec, ← neg_one_smul ℂ x₀,
        orbitInDomain_smul_vec, neg_one_smul, sub_eq_add_neg]
    rw [← sem.output.map_sub, ← hd]
    have hS_op : ‖sem.S.realOperator t‖ ≤ C_S := hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2
    have h_x : ‖(d : EnergyVec sys)‖ ≤
        C_S * ‖(y_k k : EnergyVec sys) - (x₀ : EnergyVec sys)‖ := by
      rw [coe_orbitInDomain, Submodule.coe_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hS_op (norm_nonneg _))
    have h_Ax : ‖A d‖ ≤ C_S * ‖A (y_k k) - A x₀‖ := by
      rw [complexGenerator_orbitInDomain, LinearPMap.map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hS_op (norm_nonneg _))
    exact (hbd_C d).trans ((mul_le_mul_of_nonneg_left (add_le_add h_x h_Ax) hK_C).trans_eq
      (by dsimp only [ε_k]; ring))
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (sem.output_graphBounded.continuous_comp_orbitInDomain x₀).continuousOn
  let B : ℝ := max B₀ 0
  have h_obs_k : ∀ k : ℕ, δ * ‖(y_k k : EnergyVec sys)‖ ^ 2 ≤
      (∫ t in (0 : ℝ)..t₀, ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ^ 2) +
        t₀ * (ε_k k * (2 * B + ε_k k)) := fun k ↦ by
    have hi_x0 := sem.output_graphBounded.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 t₀
    have h_pt : ∀ t ∈ Icc (0 : ℝ) t₀,
        ‖sem.output (orbitInDomain sem.S sem.hS_lin (y_k k) t)‖ ^ 2 ≤
          ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ^ 2 +
            ε_k k * (2 * B + ε_k k) := fun t ht ↦ by
      have ha_le : ‖sem.output (orbitInDomain sem.S sem.hS_lin (y_k k) t)‖ ≤
          ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ + ε_k k := by
        rw [← sub_add_cancel (sem.output (orbitInDomain sem.S sem.hS_lin (y_k k) t))
          (sem.output (orbitInDomain sem.S sem.hS_lin x₀ t))]
        exact (norm_add_le _ _).trans
          ((add_le_add (hdiff_bd k t ht) le_rfl).trans_eq (add_comm _ _))
      have hb_le : ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ≤ B :=
        (hB₀ t ht).trans (le_max_left _ _)
      nlinarith [norm_nonneg (sem.output (orbitInDomain sem.S sem.hS_lin (y_k k) t)),
        norm_nonneg (sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)), hε_nn k]
    have hmono := intervalIntegral.integral_mono_on ht₀_pos.le
      (sem.output_graphBounded.intervalIntegrable_norm_sq_comp_orbitInDomain (y_k k) 0 t₀)
      (hi_x0.add intervalIntegrable_const) h_pt
    rw [intervalIntegral.integral_add hi_x0 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact (hD2 (y_k k) (hy_D2 k)).trans hmono
  have hLHS_lim : Tendsto (fun k : ℕ ↦ δ * ‖(y_k k : EnergyVec sys)‖ ^ 2)
      atTop (𝓝 (δ * ‖(x₀ : EnergyVec sys)‖ ^ 2)) := ((hy_lim.norm).pow 2).const_mul δ
  have hRHS_lim : Tendsto (fun k : ℕ ↦
      (∫ t in (0 : ℝ)..t₀, ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ^ 2) +
        t₀ * (ε_k k * (2 * B + ε_k k)))
      atTop (𝓝 (∫ t in (0 : ℝ)..t₀, ‖sem.output (orbitInDomain sem.S sem.hS_lin x₀ t)‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add
      ((hε_lim.mul ((tendsto_const_nhds (x := 2 * B)).add hε_lim)).const_mul t₀)
  exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim h_obs_k

/-- Repaired Proposition 3.1 (`JaZw20.tex:331-336`): under invertibility of `W_BC` and
skew-adjointness `G₀ᴴ = -G₀`, the port-Hamiltonian semigroup is exactly observable in finite
time. -/
theorem prop_thmJaKa_repaired (sem : PortHamiltonianSemigroup sys)
    (hWBC : IsUnit sys.W_BC) (hskew : sys.G₀ᴴ = -sys.G₀) :
    IsExactObservableFiniteTime sem.S sem.hS_lin sem.output := by
  have hre : sys.reG₀ = 0 := by rw [sys.reG₀_def, hskew, add_neg_cancel, smul_zero]
  exact sem.thm_main hWBC hre

end PortHamiltonianSemigroup

end Papers.arxiv_2104_12364

end

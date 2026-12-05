module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2110_15913.SturmLiouvilleAdjoint

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sturm–Liouville Oscillation Theory, Semiboundedness, and Principal Solutions

This module formalizes the oscillation theory, semiboundedness equivalence, and principal and
nonprincipal solutions for singular three-coefficient Sturm–Liouville operators `(τ, T_min, T_max)`
on an arbitrary open interval `(a, b) ⊆ ℝ` (`a, b : EReal`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».IsRealSLHomSol`,
  `Papers.«arxiv-2110.15913».IsNonoscillatoryAtLeft`,
  `Papers.«arxiv-2110.15913».IsOscillatoryAtLeft`,
  `Papers.«arxiv-2110.15913».IsNonoscillatoryAtRight`,
  `Papers.«arxiv-2110.15913».IsOscillatoryAtRight`,
  `Papers.«arxiv-2110.15913».hasLowerBound_slMinOp_iff_re_inner_sub_nonneg`,
  `Papers.«arxiv-2110.15913».hasLowerBound_slMinOp_iff_slPreminOp`: nontrivial real-valued
  homogeneous Carathéodory solutions, endpoint oscillation and nonoscillation predicates,
  independence of the interior cut point, and inner-product / preminimal characterizations of
  lower bounds of `T_min`.
* `Papers.«arxiv-2110.15913».hasLowerBound_of_isFormalAdjoint_extension_slMinOp`: preservation of
  semiboundedness under arbitrary symmetric extensions of `T_min`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 641–698):
  - Endpoint nonoscillation and lower bounds (`\label{d2.10}`, `(652)`):
    `IsRealSLHomSol`, `IsNonoscillatoryAtLeft`, `IsOscillatoryAtLeft`, `IsNonoscillatoryAtRight`,
    `IsOscillatoryAtRight`, `isNonoscillatoryAtLeft_iff_of_mem`,
    `isNonoscillatoryAtRight_iff_of_mem`, `hasLowerBound_slMinOp_iff_re_inner_sub_nonneg`,
    `hasLowerBound_slMinOp_iff_slPreminOp`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Nontrivial Real Solutions, Zero Isolation, Nonoscillation, and Lower Bounds -/

/-- Predicate asserting that `(u₀, u₁)` is a nontrivial real-valued Carathéodory solution of the
homogeneous Sturm–Liouville equation `(τ - lam) u = 0` on `openInterval a b`. -/
@[expose] def IsRealSLHomSol (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ)
    (u₀ u₁ : ℝ → ℝ) : Prop :=
  IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
    (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)) ∧
    ∃ x ∈ openInterval a b, u₀ x ≠ 0

/-- Definitional unfolding of `IsRealSLHomSol`. -/
theorem isRealSLHomSol_def (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) :
    IsRealSLHomSol a b p q r lam u₀ u₁ =
      (IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
        (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)) ∧
        ∃ x ∈ openInterval a b, u₀ x ≠ 0) := rfl

@[simp, grind =]
theorem isRealSLHomSol_iff (a b : EReal) (p q r : ℝ → ℝ) (lam : ℝ) (u₀ u₁ : ℝ → ℝ) :
    IsRealSLHomSol a b p q r lam u₀ u₁ ↔
      IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
        (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)) ∧
        ∃ x ∈ openInterval a b, u₀ x ≠ 0 := Iff.rfl

private lemma continuousOn_of_complex {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn (fun t ↦ (f t : ℂ)) s) : ContinuousOn f s :=
  Complex.continuous_re.comp_continuousOn hf

/-- Continuity on `openInterval a b` of a real homogeneous Sturm–Liouville solution and its
quasi-derivative. -/
theorem IsRealSLHomSol.continuousOn {a b : EReal} {p q r : ℝ → ℝ} {lam : ℝ}
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    ContinuousOn u₀ (openInterval a b) ∧ ContinuousOn u₁ (openInterval a b) :=
  ⟨continuousOn_of_complex hu.1.1.1, continuousOn_of_complex hu.1.1.2.1⟩

/-- Nonzero real scalar multiplication preserves `IsRealSLHomSol`. -/
theorem IsRealSLHomSol.const_mul {a b : EReal} {p q r : ℝ → ℝ} {lam k : ℝ} (hk : k ≠ 0)
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    IsRealSLHomSol a b p q r lam (fun t ↦ k * u₀ t) (fun t ↦ k * u₁ t) := by
  refine ⟨?_, ?_⟩
  · have hsm := hu.1.smul (k : ℂ)
    have heq_fn : (fun t ↦ (r t : ℂ) * ((lam : ℂ) * ((k * u₀ t : ℝ) : ℂ))) =
        fun t ↦ (r t : ℂ) * ((k : ℂ) * ((lam : ℂ) * (u₀ t : ℂ))) :=
      funext fun t ↦ by push_cast; ring
    exact ⟨by simpa only [Complex.ofReal_mul] using hsm.1, heq_fn ▸ hsm.2.1,
      fun c d hc hd hcd ↦ by
        obtain ⟨hac, heq⟩ := hsm.2.2 c d hc hd hcd
        refine ⟨by simpa only [Complex.ofReal_mul] using hac, ?_⟩
        simpa only [Complex.ofReal_mul, mul_left_comm (k : ℂ) (lam : ℂ)] using heq⟩
  · obtain ⟨x, hx, hux⟩ := hu.2
    exact ⟨x, hx, mul_ne_zero hk hux⟩

private lemma real_sub_eq_inv_p_integral {a b : EReal} {p : ℝ → ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : IsQuasiDiffPair a b p (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ)))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) :
    u₀ d - u₀ c = ∫ t in c..d, (p t)⁻¹ * u₁ t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal]
  refine (hu.2.2 c d hc hd hcd).2.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  simp [Complex.ofReal_mul]

private lemma real_quasiDeriv_sub_eq_integral {a b : EReal} {p q r : ℝ → ℝ} {lam : ℝ}
    {u₀ u₁ : ℝ → ℝ}
    (hu : IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
      (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) :
    u₁ d - u₁ c = ∫ t in c..d, (q t - lam * r t) * u₀ t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, ← intervalIntegral.integral_ofReal]
  refine (hu.2.2 c d hc hd hcd).2.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  push_cast; ring

private lemma real_wronskian_eq_const {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {u₀ u₁ v₀ v₁ : ℝ → ℝ}
    (hu : IsSLQuasiSol a b p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
      (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)))
    (hv : IsSLQuasiSol a b p q r (fun t ↦ (v₀ t : ℂ)) (fun t ↦ (v₁ t : ℂ))
      (fun t ↦ (lam : ℂ) * (v₀ t : ℂ)))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    u₀ d * v₁ d - u₁ d * v₀ d = u₀ c * v₁ c - u₁ c * v₀ c := by
  apply Complex.ofReal_injective
  simpa only [slWronskian_apply, Complex.ofReal_sub, Complex.ofReal_mul] using
    slWronskian_eq_const_of_hom h hu hv hc hd

private lemma isRealSLHomSol_slHomSol_re {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (lam : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b)
    {α₀ α₁ : ℝ} (hα : α₀ ≠ 0 ∨ α₁ ≠ 0) :
    IsRealSLHomSol a b p q r lam
      (fun x ↦ (slHomSol h (lam : ℂ) x₀ α₀ α₁ x).re)
      (fun x ↦ (slHomQuasiDeriv h (lam : ℂ) x₀ α₀ α₁ x).re) ∧
      (slHomSol h (lam : ℂ) x₀ α₀ α₁ x₀).re = α₀ ∧
      (slHomQuasiDeriv h (lam : ℂ) x₀ α₀ α₁ x₀).re = α₁ := by
  let U₀ := slHomSol h (lam : ℂ) x₀ α₀ α₁
  let U₁ := slHomQuasiDeriv h (lam : ℂ) x₀ α₀ α₁
  have hsol := isSLQuasiSol_slHomSol h (lam : ℂ) hx₀ α₀ α₁
  have hre0 : ∀ x ∈ openInterval a b, ((U₀ x).re : ℂ) = U₀ x := fun x hx ↦
    Complex.ext rfl (by
      simpa using (im_slHomSol_eq_zero h (Complex.ofReal_im lam) hx₀
        (Complex.ofReal_im α₀) (Complex.ofReal_im α₁) hx).1.symm)
  have hinit0 : (U₀ x₀).re = α₀ := by simp [U₀, slHomSol_initial h (lam : ℂ) hx₀]
  have hinit1 : (U₁ x₀).re = α₁ := by simp [U₁, slHomQuasiDeriv_initial h (lam : ℂ) hx₀]
  have hsol_re : IsSLQuasiSol a b p q r (fun t ↦ ((U₀ t).re : ℂ)) (fun t ↦ ((U₁ t).re : ℂ))
      (fun t ↦ (lam : ℂ) * ((U₀ t).re : ℂ)) := by
    have hhalf := (hsol.add h hsol.conj).smul (2⁻¹ : ℂ)
    have heq0 : (fun t ↦ (2⁻¹ : ℂ) * (U₀ t + conj (U₀ t))) = fun t ↦ ((U₀ t).re : ℂ) :=
      funext fun t ↦ by rw [Complex.add_conj]; push_cast; ring
    have heq1 : (fun t ↦ (2⁻¹ : ℂ) * (U₁ t + conj (U₁ t))) = fun t ↦ ((U₁ t).re : ℂ) :=
      funext fun t ↦ by rw [Complex.add_conj]; push_cast; ring
    rw [heq0, heq1] at hhalf
    exact hhalf.congr_rhs h (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Complex.add_conj, Complex.re_ofReal_mul]
      push_cast
      change (2⁻¹ : ℂ) * (2 * ((lam : ℂ) * ((U₀ t).re : ℂ))) = (lam : ℂ) * ((U₀ t).re : ℂ)
      ring)
  refine ⟨⟨hsol_re, ?_⟩, hinit0, hinit1⟩
  by_contra hzero
  push Not at hzero
  have hae : U₀ =ᵐ[slMeasure a b r] fun _ ↦ (0 : ℂ) := by
    rw [ae_slMeasure_eq h]
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with x hx
    rw [← hre0 x hx, hzero x hx, Complex.ofReal_zero]
  obtain ⟨_, h1_eq⟩ := hsol.1.eqOn_of_ae_eq h (IsQuasiDiffPair.zero a b p) hae
  have hα₀0 : α₀ = 0 := hinit0 ▸ hzero x₀ hx₀
  have hα₁0 : α₁ = 0 := by
    rw [← hinit1]
    exact (congrArg Complex.re (h1_eq hx₀)).trans Complex.zero_re
  exact hα.elim (fun hne ↦ hne hα₀0) (fun hne ↦ hne hα₁0)

private lemma quasiDeriv_ne_zero_of_eq_zero {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {lam : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : IsRealSLHomSol a b p q r lam u₀ u₁) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b)
    (hu₀ : u₀ x₀ = 0) : u₁ x₀ ≠ 0 := by
  intro hu₁
  have h0_hom : IsSLQuasiSol a b p q r (fun _ ↦ (0 : ℂ)) (fun _ ↦ (0 : ℂ))
      (fun _ ↦ (lam : ℂ) * (0 : ℂ)) := by
    simpa only [mul_zero] using IsSLQuasiSol.zero a b p q r
  have heq1 := eqOn_slHomSol_of_isSLQuasiSol h (lam : ℂ) hx₀ hu.1 (α₀ := 0) (α₁ := 0)
    (by simp [hu₀]) (by simp [hu₁])
  have heq2 := eqOn_slHomSol_of_isSLQuasiSol h (lam : ℂ) hx₀ h0_hom (α₀ := 0) (α₁ := 0) rfl rfl
  obtain ⟨x, hx, hux⟩ := hu.2
  have hx0 : (u₀ x : ℂ) = 0 := (heq1.1 hx).trans (heq2.1 hx).symm
  exact hux (Complex.ofReal_eq_zero.mp hx0)

private lemma neg_mem_openInterval {a b : EReal} {x : ℝ} (hx : x ∈ openInterval (-b) (-a)) :
    -x ∈ openInterval a b := by
  rw [mem_openInterval_iff, EReal.coe_neg]
  exact ⟨EReal.lt_neg_comm.mp hx.2, EReal.neg_lt_comm.mp hx.1⟩

private lemma neg_mem_openInterval_symm {a b : EReal} {x : ℝ} (hx : x ∈ openInterval a b) :
    -x ∈ openInterval (-b) (-a) := by
  rw [mem_openInterval_iff, EReal.coe_neg]
  exact ⟨EReal.neg_lt_neg_iff.mpr hx.2, EReal.neg_lt_neg_iff.mpr hx.1⟩

/-- Endpoint reflection `x ↦ -x` carries a real homogeneous solution `(u₀, u₁)` on `(a, b)` to
`(x ↦ u₀ (-x), x ↦ -u₁ (-x))` on `(-b, -a)`. -/
theorem IsRealSLHomSol.reflect {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    IsRealSLHomSol (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) lam
      (fun x ↦ u₀ (-x)) (fun x ↦ -u₁ (-x)) := by
  have href := h.reflect
  have hpre : ContinuousOn (fun t : ℝ ↦ -t) (openInterval (-b) (-a)) := continuous_neg.continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ -t) (openInterval (-b) (-a)) (openInterval a b) :=
    fun _ hx ↦ neg_mem_openInterval hx
  have hc0 : ContinuousOn (fun t ↦ (u₀ (-t) : ℂ)) (openInterval (-b) (-a)) :=
    hu.1.1.1.comp hpre hmaps
  have hc1 : ContinuousOn (fun t ↦ ((-u₁ (-t) : ℝ) : ℂ)) (openInterval (-b) (-a)) :=
    (continuous_neg.comp_continuousOn (hu.1.1.2.1.comp hpre hmaps)).congr fun _ _ ↦ by simp
  have hstep1 : ∀ c d, c ∈ openInterval (-b) (-a) → d ∈ openInterval (-b) (-a) → c ≤ d →
      ((u₀ (-d) : ℂ) - (u₀ (-c) : ℂ)) =
        ∫ t in c..d, ((p (-t))⁻¹ : ℂ) * ((-u₁ (-t) : ℝ) : ℂ) := by
    intro c d hc hd hcd
    have heq := (hu.1.1.2.2 (-d) (-c) (neg_mem_openInterval hd) (neg_mem_openInterval hc)
      (neg_le_neg hcd)).2
    have hcomp := intervalIntegral.integral_comp_neg (a := c) (b := d)
      (fun s ↦ ((p s)⁻¹ : ℂ) * (u₁ s : ℂ))
    calc (u₀ (-d) : ℂ) - (u₀ (-c) : ℂ)
        = -((u₀ (-c) : ℂ) - (u₀ (-d) : ℂ)) := by ring
      _ = -∫ s in (-d)..(-c), ((p s)⁻¹ : ℂ) * (u₁ s : ℂ) := by rw [heq]
      _ = -∫ t in c..d, ((p (-t))⁻¹ : ℂ) * (u₁ (-t) : ℂ) := by rw [hcomp]
      _ = ∫ t in c..d, ((p (-t))⁻¹ : ℂ) * ((-u₁ (-t) : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          push_cast; ring
  have hstep2 : ∀ c d, c ∈ openInterval (-b) (-a) → d ∈ openInterval (-b) (-a) → c ≤ d →
      (((-u₁ (-d) : ℝ) : ℂ) - ((-u₁ (-c) : ℝ) : ℂ)) =
        ∫ t in c..d, ((q (-t) : ℂ) * (u₀ (-t) : ℂ) -
          (r (-t) : ℂ) * ((lam : ℂ) * (u₀ (-t) : ℂ))) := by
    intro c d hc hd hcd
    have heq := (hu.1.2.2 (-d) (-c) (neg_mem_openInterval hd) (neg_mem_openInterval hc)
      (neg_le_neg hcd)).2
    have hcomp := intervalIntegral.integral_comp_neg (a := c) (b := d)
      (fun s ↦ (q s : ℂ) * (u₀ s : ℂ) - (r s : ℂ) * ((lam : ℂ) * (u₀ s : ℂ)))
    calc ((-u₁ (-d) : ℝ) : ℂ) - ((-u₁ (-c) : ℝ) : ℂ)
        = (u₁ (-c) : ℂ) - (u₁ (-d) : ℂ) := by push_cast; ring
      _ = ∫ s in (-d)..(-c),
            ((q s : ℂ) * (u₀ s : ℂ) - (r s : ℂ) * ((lam : ℂ) * (u₀ s : ℂ))) := heq
      _ = ∫ t in c..d, ((q (-t) : ℂ) * (u₀ (-t) : ℂ) -
            (r (-t) : ℂ) * ((lam : ℂ) * (u₀ (-t) : ℂ))) := hcomp.symm
  have hloc : LocallyIntegrableOn
      (fun t ↦ (r (-t) : ℂ) * ((lam : ℂ) * (u₀ (-t) : ℂ)))
      (openInterval (-b) (-a)) volume := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval (-b) (-a)) x hx
    have hc : x - ε / 2 ∈ openInterval (-b) (-a) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hd : x + ε / 2 ∈ openInterval (-b) (-a) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hri := href.integrableOn_r_Icc hc hd
    have hsub := Icc_subset_openInterval hc hd
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc0.mono hsub)
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine (hri.norm.mul_const (‖(lam : ℂ)‖ * max M 0)).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hri.aestronglyMeasurable).mul
        (((hc0.mono hsub).aestronglyMeasurable measurableSet_Icc).const_mul (lam : ℂ))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))
      (norm_nonneg _)
  refine ⟨⟨⟨hc0, hc1, fun c d hc hd hcd ↦ ?_⟩, hloc, fun c d hc hd hcd ↦ ?_⟩, ?_⟩
  · have h1i := integrableOn_inv_p_mul_cont href hc1 hc hd
    have hac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ (u₀ (-t) : ℂ)) hcd h1i).mpr fun t ht ↦ by
        rw [← hstep1 c t hc (Icc_subset_openInterval hc hd ht) ht.1]; abel).1
    exact ⟨hac, hstep1 c d hc hd hcd⟩
  · have hsub := Icc_subset_openInterval hc hd
    have h2i : IntegrableOn (fun t ↦ (q (-t) : ℂ) * (u₀ (-t) : ℂ) -
        (r (-t) : ℂ) * ((lam : ℂ) * (u₀ (-t) : ℂ))) (Set.Icc c d) volume :=
      (integrableOn_q_mul_cont href hc0 hc hd).sub
        (hloc.integrableOn_compact_subset hsub isCompact_Icc)
    have hac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ ((-u₁ (-t) : ℝ) : ℂ)) hcd h2i).mpr fun t ht ↦ by
        rw [← hstep2 c t hc (hsub ht) ht.1]; abel).1
    exact ⟨hac, hstep2 c d hc hd hcd⟩
  · obtain ⟨x, hx, hux⟩ := hu.2
    exact ⟨-x, neg_mem_openInterval_symm hx, by simpa only [neg_neg] using hux⟩

private lemma integral_inv_p_pos {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂) :
    0 < ∫ t in x₁..x₂, (p t)⁻¹ := by
  rw [intervalIntegral.integral_of_le hlt.le]
  have hsub : Set.Ioc x₁ x₂ ⊆ openInterval a b :=
    Ioc_subset_Icc_self.trans (Icc_subset_openInterval hx₁ hx₂)
  have hp_pos : ∀ᵐ t ∂volume.restrict (Set.Ioc x₁ x₂), 0 < (p t)⁻¹ :=
    (ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos).mono fun _ ht ↦ inv_pos.mpr ht
  have hfi : IntegrableOn (fun t ↦ (p t)⁻¹) (Set.Ioc x₁ x₂) volume :=
    (h.integrableOn_inv_p_Icc hx₁ hx₂).mono_set Ioc_subset_Icc_self
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hp_pos.mono fun _ ht ↦ ht.le) hfi]
  have hnull : volume {t ∈ Set.Ioc x₁ x₂ | (p t)⁻¹ = 0} = 0 := by
    have h1 : (volume.restrict (Set.Ioc x₁ x₂)) {t | ¬ 0 < (p t)⁻¹} = 0 := ae_iff.mp hp_pos
    rw [Measure.restrict_apply' measurableSet_Ioc] at h1
    refine measure_mono_null (fun t ht ↦ ?_) h1
    exact ⟨not_lt_of_ge (le_of_eq ht.2), ht.1⟩
  have hcov : Set.Ioc x₁ x₂ ⊆
      (Function.support (fun t ↦ (p t)⁻¹) ∩ Set.Ioc x₁ x₂) ∪
        {t ∈ Set.Ioc x₁ x₂ | (p t)⁻¹ = 0} := fun t ht ↦ by
    by_cases h0 : (p t)⁻¹ = 0
    · exact Or.inr ⟨ht, h0⟩
    · exact Or.inl ⟨h0, ht⟩
  have hpos : 0 < volume (Set.Ioc x₁ x₂) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hle := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
  rw [hnull, add_zero] at hle
  exact hpos.trans_le hle

private lemma exists_ball_zero_isolated {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {lam : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : IsRealSLHomSol a b p q r lam u₀ u₁) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b)
    (hu₀ : u₀ x₀ = 0) :
    ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, u₀ x = 0 → x = x₀ := by
  have hne : u₁ x₀ ≠ 0 := quasiDeriv_ne_zero_of_eq_zero h hu hx₀ hu₀
  let c₀ : ℝ := u₁ x₀ ^ 2 / 2
  have hc₀ : 0 < c₀ := half_pos (sq_pos_of_ne_zero hne)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x₀ hx₀
  have hcont : ContinuousAt u₁ x₀ :=
    hu.continuousOn.2.continuousAt ((isOpen_openInterval a b).mem_nhds hx₀)
  have hmul : ContinuousAt (fun t ↦ u₁ x₀ * u₁ t) x₀ := continuousAt_const.mul hcont
  have hnhds : {t : ℝ | c₀ < u₁ x₀ * u₁ t} ∈ 𝓝 x₀ :=
    (isOpen_Ioi.mem_nhds (show c₀ < u₁ x₀ * u₁ x₀ by dsimp [c₀]; nlinarith [sq_pos_of_ne_zero hne]))
      |> hmul.preimage_mem_nhds
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx hux ↦ ?_⟩
  by_contra hxx₀
  have hint_pos : ∀ s₁ s₂, s₁ ∈ Metric.ball x₀ (min ε₁ ε₂) → s₂ ∈ Metric.ball x₀ (min ε₁ ε₂) →
      s₁ < s₂ → 0 < u₁ x₀ * (u₀ s₂ - u₀ s₁) := by
    intro s₁ s₂ hs₁ hs₂ hlt
    have hs₁_ab := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hs₁)
    have hs₂_ab := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hs₂)
    rw [real_sub_eq_inv_p_integral hu.1.1 hs₁_ab hs₂_ab hlt.le,
      ← intervalIntegral.integral_const_mul]
    have hsub_ball : Set.Icc s₁ s₂ ⊆ Metric.ball x₀ ε₂ := fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hs₁ hs₂ ⊢
      have h1 := lt_of_lt_of_le hs₁ (min_le_right _ _)
      have h2 := lt_of_lt_of_le hs₂ (min_le_right _ _)
      rw [abs_lt] at h1 h2 ⊢
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpi := h.integrableOn_inv_p_Icc hs₁_ab hs₂_ab
    have hfi : IntervalIntegrable (fun t ↦ u₁ x₀ * ((p t)⁻¹ * u₁ t)) volume s₁ s₂ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
      have h1 := integrableOn_inv_p_mul_cont h hu.1.1.2.1 hs₁_ab hs₂_ab
      have heq_re : (fun t ↦ (p t)⁻¹ * u₁ t) =
          fun t ↦ Complex.reCLM (((p t)⁻¹ : ℂ) * (u₁ t : ℂ)) :=
        funext fun t ↦ by simp [Complex.reCLM_apply]
      have h2 : IntegrableOn (fun t ↦ (p t)⁻¹ * u₁ t) (Set.Icc s₁ s₂) volume :=
        heq_re ▸ Complex.reCLM.integrable_comp h1
      exact h2.const_mul (u₁ x₀)
    have hgi : IntervalIntegrable (fun t ↦ c₀ * (p t)⁻¹) volume s₁ s₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hpi).const_mul c₀
    have hmono : ∫ t in s₁..s₂, c₀ * (p t)⁻¹ ≤ ∫ t in s₁..s₂, u₁ x₀ * ((p t)⁻¹ * u₁ t) := by
      refine intervalIntegral.integral_mono_ae_restrict hlt.le hgi hfi ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_openInterval hs₁_ab hs₂_ab) h.ae_p_pos,
        ae_restrict_mem measurableSet_Icc] with t hpt ht
      have hle : c₀ ≤ u₁ x₀ * u₁ t := le_of_lt (hball₂ (hsub_ball ht))
      calc c₀ * (p t)⁻¹ = (p t)⁻¹ * c₀ := mul_comm _ _
        _ ≤ (p t)⁻¹ * (u₁ x₀ * u₁ t) := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hpt).le
        _ = u₁ x₀ * ((p t)⁻¹ * u₁ t) := by ring
    have hpos := mul_pos hc₀ (integral_inv_p_pos h hs₁_ab hs₂_ab hlt)
    rw [← intervalIntegral.integral_const_mul] at hpos
    exact hpos.trans_le hmono
  rcases lt_or_gt_of_ne hxx₀ with hlt | hgt
  · have := hint_pos x x₀ hx (Metric.mem_ball_self (lt_min hε₁ hε₂)) hlt
    simp [hu₀, hux] at this
  · have := hint_pos x₀ x (Metric.mem_ball_self (lt_min hε₁ hε₂)) hx hgt
    simp [hu₀, hux] at this

/-- Every nontrivial real homogeneous Sturm–Liouville solution has at most finitely many zeros on
any compact subinterval `[c₁, c₂] ⊆ openInterval a b`. -/
theorem IsRealSLHomSol.finite_zeros_Icc {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {lam : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hu : IsRealSLHomSol a b p q r lam u₀ u₁) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ openInterval a b) (hc₂ : c₂ ∈ openInterval a b) :
    {x ∈ Set.Icc c₁ c₂ | u₀ x = 0}.Finite := by
  by_cases hle : c₁ ≤ c₂
  · let Z := {x ∈ Set.Icc c₁ c₂ | u₀ x = 0}
    have hsub := Icc_subset_openInterval hc₁ hc₂
    have hZ_closed : IsClosed Z := by
      have heq : Z = Set.Icc c₁ c₂ ∩ u₀ ⁻¹' {0} := by ext x; simp [Z]
      rw [heq]
      exact (hu.continuousOn.1.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    have hZ_comp : IsCompact Z := IsCompact.of_isClosed_subset isCompact_Icc hZ_closed
      (fun _ hx ↦ hx.1)
    have hiso : ∀ x : Z, ∃ δ > 0, ∀ y ∈ Metric.ball (x : ℝ) δ, u₀ y = 0 → y = (x : ℝ) :=
      fun ⟨x, hxI, hx0⟩ ↦ exists_ball_zero_isolated h hu (hsub hxI) hx0
    choose δ hδ_pos hδ_iso using hiso
    obtain ⟨s, hcov⟩ := hZ_comp.elim_finite_subcover
      (fun x : Z ↦ Metric.ball (x : ℝ) (δ x)) (fun _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos ⟨y, hy⟩)⟩)
    refine (s.image (Subtype.val : Z → ℝ)).finite_toSet.subset fun y hy ↦ ?_
    obtain ⟨x, hxs, hyb⟩ := mem_iUnion₂.mp (hcov hy)
    have hyx : y = (x : ℝ) := hδ_iso x y hyb hy.2
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxs, hyx.symm⟩)
  · have hempty : {x ∈ Set.Icc c₁ c₂ | u₀ x = 0} = ∅ := by
      ext x; simp [Set.Icc_eq_empty hle]
    rw [hempty]; exact Set.finite_empty

/-- Predicate asserting that `τ - lam` is nonoscillatory at the left endpoint `a` relative to an
interior reference point `c`: every nontrivial real solution of `(τ - lam) u = 0` on
`openInterval a b` has finitely many zeros in `openInterval a c`. -/
@[expose] def IsNonoscillatoryAtLeft (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) : Prop :=
  ∀ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ →
    {x ∈ openInterval a c | u₀ x = 0}.Finite

/-- Definitional unfolding of `IsNonoscillatoryAtLeft`. -/
theorem isNonoscillatoryAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsNonoscillatoryAtLeft a b p q r c lam =
      (∀ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ →
        {x ∈ openInterval a c | u₀ x = 0}.Finite) := rfl

@[simp, grind =]
theorem isNonoscillatoryAtLeft_iff (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsNonoscillatoryAtLeft a b p q r c lam ↔
      ∀ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ →
        {x ∈ openInterval a c | u₀ x = 0}.Finite := Iff.rfl

/-- Predicate asserting that `τ - lam` is oscillatory at the left endpoint `a` relative to `c`. -/
@[expose] def IsOscillatoryAtLeft (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) : Prop :=
  ¬ IsNonoscillatoryAtLeft a b p q r c lam

/-- Definitional unfolding of `IsOscillatoryAtLeft`. -/
theorem isOscillatoryAtLeft_def (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsOscillatoryAtLeft a b p q r c lam = ¬ IsNonoscillatoryAtLeft a b p q r c lam := rfl

@[simp, grind =]
theorem isOscillatoryAtLeft_iff (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsOscillatoryAtLeft a b p q r c lam ↔ ¬ IsNonoscillatoryAtLeft a b p q r c lam := Iff.rfl

/-- Existential characterization of left-endpoint oscillation: there exists a nontrivial real
solution with infinitely many zeros in `openInterval a c`. -/
theorem isOscillatoryAtLeft_iff_exists (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsOscillatoryAtLeft a b p q r c lam ↔
      ∃ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ ∧
        {x ∈ openInterval a c | u₀ x = 0}.Infinite := by
  simp only [IsOscillatoryAtLeft, IsNonoscillatoryAtLeft, not_forall, exists_prop, Set.Infinite]

/-- Predicate asserting that `τ - lam` is nonoscillatory at the right endpoint `b` relative to an
interior reference point `c`: every nontrivial real solution of `(τ - lam) u = 0` on
`openInterval a b` has finitely many zeros in `openInterval c b`. -/
@[expose] def IsNonoscillatoryAtRight (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) : Prop :=
  ∀ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ →
    {x ∈ openInterval c b | u₀ x = 0}.Finite

/-- Definitional unfolding of `IsNonoscillatoryAtRight`. -/
theorem isNonoscillatoryAtRight_def (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsNonoscillatoryAtRight a b p q r c lam =
      (∀ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ →
        {x ∈ openInterval c b | u₀ x = 0}.Finite) := rfl

@[simp, grind =]
theorem isNonoscillatoryAtRight_iff (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsNonoscillatoryAtRight a b p q r c lam ↔
      ∀ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ →
        {x ∈ openInterval c b | u₀ x = 0}.Finite := Iff.rfl

/-- Predicate asserting that `τ - lam` is oscillatory at the right endpoint `b` relative to `c`. -/
@[expose] def IsOscillatoryAtRight (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) : Prop :=
  ¬ IsNonoscillatoryAtRight a b p q r c lam

/-- Definitional unfolding of `IsOscillatoryAtRight`. -/
theorem isOscillatoryAtRight_def (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsOscillatoryAtRight a b p q r c lam = ¬ IsNonoscillatoryAtRight a b p q r c lam := rfl

@[simp, grind =]
theorem isOscillatoryAtRight_iff (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsOscillatoryAtRight a b p q r c lam ↔ ¬ IsNonoscillatoryAtRight a b p q r c lam := Iff.rfl

/-- Existential characterization of right-endpoint oscillation: there exists a nontrivial real
solution with infinitely many zeros in `openInterval c b`. -/
theorem isOscillatoryAtRight_iff_exists (a b : EReal) (p q r : ℝ → ℝ) (c lam : ℝ) :
    IsOscillatoryAtRight a b p q r c lam ↔
      ∃ u₀ u₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam u₀ u₁ ∧
        {x ∈ openInterval c b | u₀ x = 0}.Infinite := by
  simp only [IsOscillatoryAtRight, IsNonoscillatoryAtRight, not_forall, exists_prop, Set.Infinite]

/-- Reflection equivalence between right-endpoint nonoscillation on `(a, b)` and left-endpoint
nonoscillation of the reflected problem on `(-b, -a)`. -/
theorem isNonoscillatoryAtRight_iff_reflect {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (c lam : ℝ) :
    IsNonoscillatoryAtRight a b p q r c lam ↔
      IsNonoscillatoryAtLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x))
        (-c) lam := by
  constructor
  · intro hR v₀ v₁ hv
    have hu : IsRealSLHomSol a b p q r lam (fun x ↦ v₀ (-x)) (fun x ↦ -v₁ (-x)) := by
      simpa only [neg_neg] using hv.reflect h.reflect
    have hfin := hR _ _ hu
    refine (hfin.image Neg.neg).subset fun x ⟨hx1, hx0⟩ ↦ ?_
    refine ⟨-x, ⟨?_, by simpa only [neg_neg] using hx0⟩, neg_neg x⟩
    rw [mem_openInterval_iff, EReal.coe_neg]
    exact ⟨EReal.lt_neg_comm.mp (by simpa only [EReal.coe_neg] using hx1.2),
      EReal.neg_lt_comm.mp hx1.1⟩
  · intro hL u₀ u₁ hu
    have hv := hu.reflect h
    have hfin := hL _ _ hv
    refine (hfin.image Neg.neg).subset fun x ⟨hx1, hx0⟩ ↦ ?_
    refine ⟨-x, ⟨?_, by simpa only [neg_neg] using hx0⟩, neg_neg x⟩
    rw [mem_openInterval_iff, EReal.coe_neg, EReal.coe_neg]
    exact ⟨EReal.neg_lt_neg_iff.mpr hx1.2, EReal.neg_lt_neg_iff.mpr hx1.1⟩

/-- Independence of left-endpoint nonoscillation from the choice of interior point
`c ∈ openInterval a b`. -/
theorem isNonoscillatoryAtLeft_iff_of_mem {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ openInterval a b) (hc₂ : c₂ ∈ openInterval a b) (lam : ℝ) :
    IsNonoscillatoryAtLeft a b p q r c₁ lam ↔ IsNonoscillatoryAtLeft a b p q r c₂ lam := by
  suffices hmono : ∀ {d₁ d₂ : ℝ}, d₁ ∈ openInterval a b → d₂ ∈ openInterval a b →
      IsNonoscillatoryAtLeft a b p q r d₁ lam → IsNonoscillatoryAtLeft a b p q r d₂ lam from
    ⟨hmono hc₁ hc₂, hmono hc₂ hc₁⟩
  intro d₁ d₂ hd₁ hd₂ hd u₀ u₁ hu
  rcases le_total d₂ d₁ with hle | hge
  · refine (hd u₀ u₁ hu).subset fun x ⟨hx1, hx0⟩ ↦ ?_
    exact ⟨⟨hx1.1, hx1.2.trans_le (EReal.coe_le_coe_iff.mpr hle)⟩, hx0⟩
  · refine ((hd u₀ u₁ hu).union (hu.finite_zeros_Icc h hd₁ hd₂)).subset fun x ⟨hx1, hx0⟩ ↦ ?_
    rcases lt_or_ge x d₁ with hlt | hge'
    · exact Or.inl ⟨⟨hx1.1, EReal.coe_lt_coe_iff.mpr hlt⟩, hx0⟩
    · exact Or.inr ⟨⟨hge', (EReal.coe_lt_coe_iff.mp hx1.2).le⟩, hx0⟩

/-- Independence of right-endpoint nonoscillation from the choice of interior point
`c ∈ openInterval a b`. -/
theorem isNonoscillatoryAtRight_iff_of_mem {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ openInterval a b) (hc₂ : c₂ ∈ openInterval a b) (lam : ℝ) :
    IsNonoscillatoryAtRight a b p q r c₁ lam ↔ IsNonoscillatoryAtRight a b p q r c₂ lam := by
  rw [isNonoscillatoryAtRight_iff_reflect h c₁, isNonoscillatoryAtRight_iff_reflect h c₂]
  exact isNonoscillatoryAtLeft_iff_of_mem h.reflect
    (neg_mem_openInterval_symm hc₁) (neg_mem_openInterval_symm hc₂) lam

/-- Independence of left-endpoint oscillation from the choice of interior point
`c ∈ openInterval a b`. -/
theorem isOscillatoryAtLeft_iff_of_mem {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ openInterval a b) (hc₂ : c₂ ∈ openInterval a b) (lam : ℝ) :
    IsOscillatoryAtLeft a b p q r c₁ lam ↔ IsOscillatoryAtLeft a b p q r c₂ lam :=
  not_congr (isNonoscillatoryAtLeft_iff_of_mem h hc₁ hc₂ lam)

/-- Independence of right-endpoint oscillation from the choice of interior point
`c ∈ openInterval a b`. -/
theorem isOscillatoryAtRight_iff_of_mem {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ openInterval a b) (hc₂ : c₂ ∈ openInterval a b) (lam : ℝ) :
    IsOscillatoryAtRight a b p q r c₁ lam ↔ IsOscillatoryAtRight a b p q r c₂ lam :=
  not_congr (isNonoscillatoryAtRight_iff_of_mem h hc₁ hc₂ lam)

/-- Symmetry of `slMinOp h` guarantees that the shifted inner product
`⟪u, (T_min - lam₀ I) u⟫_{L²}` is real-valued for every `u ∈ dom(T_min)`. -/
theorem im_inner_slMinOp_sub_eq_zero {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (lam₀ : ℝ) (u : (slMinOp h).domain) :
    (⟪(u : SLHilbert a b r), slMinOp h u - (lam₀ : ℂ) • (u : SLHilbert a b r)⟫_ℂ).im = 0 := by
  have hsym := slMinOp_isFormalAdjoint h u u
  have hconj : conj ⟪(u : SLHilbert a b r), slMinOp h u⟫_ℂ =
      ⟪(u : SLHilbert a b r), slMinOp h u⟫_ℂ := by
    rw [inner_conj_symm]; exact hsym
  have him1 : (⟪(u : SLHilbert a b r), slMinOp h u⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  have him2 : (⟪(u : SLHilbert a b r), (lam₀ : ℂ) • (u : SLHilbert a b r)⟫_ℂ).im = 0 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [inner_sub_right, Complex.sub_im, him1, him2, sub_self]

/-- Shifted quadratic-form characterization of lower bounds for the minimal Sturm–Liouville
operator `T_min`: `(slMinOp h).HasLowerBound lam₀` holds if and only if
`0 ≤ Re ⟪u, (T_min - lam₀ I) u⟫_{L²}` for all `u ∈ dom(T_min)`. -/
theorem hasLowerBound_slMinOp_iff_re_inner_sub_nonneg {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (lam₀ : ℝ) :
    (slMinOp h).HasLowerBound lam₀ ↔
      ∀ u : (slMinOp h).domain,
        0 ≤ (⟪(u : SLHilbert a b r), slMinOp h u - (lam₀ : ℂ) • (u : SLHilbert a b r)⟫_ℂ).re := by
  rw [LinearPMap.hasLowerBound_def]
  refine forall_congr' fun u ↦ ?_
  rw [inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  exact ⟨fun hle ↦ sub_nonneg.mpr hle, fun hle ↦ sub_nonneg.mp hle⟩

/-- Equivalence between lower bounds of the minimal operator `T_min = closure(dotT_min)` and lower
bounds of the preminimal operator `dotT_min`. -/
theorem hasLowerBound_slMinOp_iff_slPreminOp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (lam₀ : ℝ) :
    (slMinOp h).HasLowerBound lam₀ ↔ (slPreminOp h).HasLowerBound lam₀ :=
  LinearPMap.hasLowerBound_closure_iff (slPreminOp h) lam₀

/-! ### 2. Deficiency Bounds, Symmetric Extensions of `T_min`, and Finite-Codimension Lower Bound -/

section DeficiencyAndSpectralLowerBound

private lemma finiteDimensional_and_finrank_deficiencySubspace_slMinOp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    FiniteDimensional ℂ ((slMinOp h).deficiencySubspace z) ∧
      Module.finrank ℂ ((slMinOp h).deficiencySubspace z) ≤ 2 := by
  let Kz := (slMinOp h).deficiencySubspace z
  have hmax_mem : ∀ u : Kz, (u : SLHilbert a b r) ∈ (slMaxOp h).domain := fun u ↦ by
    rw [← adjoint_slMinOp h]; exact u.2.1
  have hmax_act : ∀ u : Kz, slMaxOp h ⟨(u : SLHilbert a b r), hmax_mem u⟩ =
      z • (u : SLHilbert a b r) := fun u ↦ by
    obtain ⟨hu, hTu⟩ := u.2
    exact ((le_of_eq (adjoint_slMinOp h)).2 rfl).symm.trans hTu
  let Φ : Kz →ₗ[ℂ] slSolSpace h z :=
    { toFun := fun u ↦ ⟨fun x ↦ slMaxRep0 h ⟨(u : SLHilbert a b r), hmax_mem u⟩ x,
        ⟨slMaxRep0 h ⟨(u : SLHilbert a b r), hmax_mem u⟩,
          slMaxRep1 h ⟨(u : SLHilbert a b r), hmax_mem u⟩, by
            let u_max : (slMaxOp h).domain := ⟨(u : SLHilbert a b r), hmax_mem u⟩
            refine (isSLQuasiSol_slMaxRep h u_max).congr_rhs h ?_
            filter_upwards [Lp.coeFn_smul z (u : SLHilbert a b r), slMaxRep0_ae_eq h u_max]
              with t htz ht0
            rw [hmax_act u, htz, Pi.smul_apply, smul_eq_mul, ht0],
          fun _ ↦ rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun x ↦
        (slMaxRep_add h ⟨(u : SLHilbert a b r), hmax_mem u⟩
          ⟨(v : SLHilbert a b r), hmax_mem v⟩).1 x.2
      map_smul' := fun c₀ u ↦ Subtype.ext <| funext fun x ↦
        (slMaxRep_smul h c₀ ⟨(u : SLHilbert a b r), hmax_mem u⟩).1 x.2 }
  have hinj : Function.Injective Φ := fun u v huv ↦ by
    let u_max : (slMaxOp h).domain := ⟨(u : SLHilbert a b r), hmax_mem u⟩
    let v_max : (slMaxOp h).domain := ⟨(v : SLHilbert a b r), hmax_mem v⟩
    have heq : EqOn (slMaxRep0 h u_max) (slMaxRep0 h v_max) (openInterval a b) := fun x hx ↦
      congrArg (fun w : slSolSpace h z ↦ (w : openInterval a b → ℂ) ⟨x, hx⟩) huv
    have hae : (u : SLHilbert a b r) =ᵐ[slMeasure a b r] (v : SLHilbert a b r) := by
      have hmid : slMaxRep0 h u_max =ᵐ[slMeasure a b r] slMaxRep0 h v_max := by
        rw [ae_slMeasure_eq h]
        filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with x hx
        exact heq hx
      exact (slMaxRep0_ae_eq h u_max).symm.trans (hmid.trans (slMaxRep0_ae_eq h v_max))
    exact Subtype.ext (Lp.ext hae)
  have hfd : FiniteDimensional ℂ Kz := FiniteDimensional.of_injective Φ hinj
  exact ⟨hfd, (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (finrank_slSolSpace h z)⟩

private lemma conjLp_add {a b : EReal} {r : ℝ → ℝ} (f g : SLHilbert a b r) :
    conjLp (f + g) = conjLp f + conjLp g := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLp (f + g), coeFn_conjLp f, coeFn_conjLp g, Lp.coeFn_add f g,
    Lp.coeFn_add (conjLp f) (conjLp g)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, map_add, h5, Pi.add_apply, h2, h3]

private lemma conjLp_smul {a b : EReal} {r : ℝ → ℝ} (c₀ : ℂ) (f : SLHilbert a b r) :
    conjLp (c₀ • f) = conj c₀ • conjLp f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_conjLp (c₀ • f), coeFn_conjLp f, Lp.coeFn_smul c₀ f,
    Lp.coeFn_smul (conj c₀) (conjLp f)] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, map_mul, h4, Pi.smul_apply, smul_eq_mul, h2]

private lemma coe_slMaxConj_eq_conjLp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    (slMaxConj h f : SLHilbert a b r) = conjLp (f : SLHilbert a b r) := by
  rw [Lp.ext_iff]
  have hmid : slMaxRep0 h (slMaxConj h f) =ᵐ[slMeasure a b r]
      fun t ↦ conj (slMaxRep0 h f t) := by
    rw [ae_slMeasure_eq h]
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with t ht
    exact (slMaxRep_conj h f).1 ht
  refine (slMaxRep0_ae_eq h (slMaxConj h f)).symm.trans (hmid.trans ?_)
  filter_upwards [slMaxRep0_ae_eq h f, coeFn_conjLp (f : SLHilbert a b r)] with t ht1 ht2
  rw [ht1, ht2]

private lemma mem_deficiencySubspace_conjLp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {z : ℂ} {u : SLHilbert a b r}
    (hu : u ∈ (slMinOp h).deficiencySubspace z) :
    conjLp u ∈ (slMinOp h).deficiencySubspace (conj z) := by
  obtain ⟨hu_adj, hTu⟩ := hu
  have hu_max : u ∈ (slMaxOp h).domain := by rw [← adjoint_slMinOp h]; exact hu_adj
  let u_max : (slMaxOp h).domain := ⟨u, hu_max⟩
  have hTu_max : slMaxOp h u_max = z • u :=
    ((le_of_eq (adjoint_slMinOp h)).2 rfl).symm.trans hTu
  have hcoe := coe_slMaxConj_eq_conjLp h u_max
  have hconj_max : conjLp u ∈ (slMaxOp h).domain := hcoe ▸ (slMaxConj h u_max).2
  have hconj_adj : conjLp u ∈ ((slMinOp h)†).domain := by
    rw [adjoint_slMinOp h]; exact hconj_max
  refine ⟨hconj_adj, ?_⟩
  have heq : (slMinOp h)† ⟨conjLp u, hconj_adj⟩ = slMaxOp h (slMaxConj h u_max) :=
    (le_of_eq (adjoint_slMinOp h)).2 hcoe.symm
  rw [heq, (slMaxRep_conj h u_max).2.2, hTu_max, conjLp_smul]

private lemma finrank_deficiencyPlus_eq_deficiencyMinus_slMinOp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) :
    Module.finrank ℂ (slMinOp h).deficiencyPlus =
      Module.finrank ℂ (slMinOp h).deficiencyMinus := by
  let Kplus := (slMinOp h).deficiencyPlus
  let Kminus := (slMinOp h).deficiencyMinus
  have : FiniteDimensional ℂ Kplus :=
    (finiteDimensional_and_finrank_deficiencySubspace_slMinOp h Complex.I).1
  have : FiniteDimensional ℂ Kminus :=
    (finiteDimensional_and_finrank_deficiencySubspace_slMinOp h (-Complex.I)).1
  have : Module.Finite ℝ Kplus := Module.Finite.trans ℂ Kplus
  have : Module.Finite ℝ Kminus := Module.Finite.trans ℂ Kminus
  let eR : Kplus ≃ₗ[ℝ] Kminus :=
    { toFun := fun u ↦ ⟨conjLp (u : SLHilbert a b r), by
        simpa only [Kminus, LinearPMap.deficiencyMinus_def, Complex.conj_I] using
          mem_deficiencySubspace_conjLp h u.2⟩
      invFun := fun v ↦ ⟨conjLp (v : SLHilbert a b r), by
        simpa only [Kplus, LinearPMap.deficiencyPlus_def, map_neg, Complex.conj_I, neg_neg] using
          mem_deficiencySubspace_conjLp h v.2⟩
      map_add' := fun u v ↦ Subtype.ext (conjLp_add _ _)
      map_smul' := fun c₀ u ↦ Subtype.ext <| by
        change conjLp ((c₀ : ℂ) • (u : SLHilbert a b r)) = (c₀ : ℂ) • conjLp (u : SLHilbert a b r)
        rw [conjLp_smul, Complex.conj_ofReal]
      left_inv := fun u ↦ Subtype.ext (conjLp_conjLp _)
      right_inv := fun v ↦ Subtype.ext (conjLp_conjLp _) }
  have hR : Module.finrank ℝ Kplus = Module.finrank ℝ Kminus := eR.finrank_eq
  have hm1 := Module.finrank_mul_finrank ℝ ℂ Kplus
  have hm2 := Module.finrank_mul_finrank ℝ ℂ Kminus
  have hRC : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI]; rfl
  rw [hRC] at hm1 hm2
  dsimp only [Kplus, Kminus] at hR hm1 hm2
  omega

private lemma adjoint_anti_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T S : H →ₗ.[ℂ] H} (hdT : Dense (T.domain : Set H)) (hTS : T ≤ S) :
    S† ≤ T† := by
  have hdS : Dense (S.domain : Set H) := hdT.mono hTS.1
  have hpair : ∀ (y : S†.domain) (x : T.domain), ⟪S† y, (x : H)⟫_ℂ = ⟪(y : H), T x⟫_ℂ :=
    fun y x ↦ by
      rw [hTS.2 (x := x) (y := ⟨(x : H), hTS.1 x.2⟩) rfl]
      exact LinearPMap.adjoint_isFormalAdjoint hdS y ⟨(x : H), hTS.1 x.2⟩
  refine ⟨fun y hy ↦ LinearPMap.mem_adjoint_domain_of_exists _ ⟨S† ⟨y, hy⟩, hpair ⟨y, hy⟩⟩,
    fun y z hyz ↦ ?_⟩
  have hz_eq : z = ⟨(y : H), hyz ▸ z.2⟩ := Subtype.ext hyz.symm
  rw [hz_eq]
  exact (LinearPMap.adjoint_apply_eq hdT ⟨(y : H), _⟩ (hpair y)).symm

private lemma norm_eq_of_re_im_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : H} (h : ⟪Complex.I • x - Complex.I • y, x + y⟫_ℂ =
      ⟪x + y, Complex.I • x - Complex.I • y⟫_ℂ) :
    ‖x‖ = ‖y‖ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I] at h
  have hdiff : (-2 * Complex.I) * (⟪x, x⟫_ℂ - ⟪y, y⟫_ℂ) = 0 := by linear_combination h
  have hxy : ⟪x, x⟫_ℂ = ⟪y, y⟫_ℂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by simp [Complex.I_ne_zero]))
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    simpa only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] using congrArg RCLike.re hxy
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma extend_linearIsometryEquiv_of_finrank_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (hfin : Module.finrank ℂ E = Module.finrank ℂ F)
    (M₁ : Submodule ℂ E) (M₂ : Submodule ℂ F) (V₀ : M₁ ≃ₗᵢ[ℂ] M₂) :
    ∃ U : E ≃ₗᵢ[ℂ] F, ∀ x : M₁, U (x : E) = (V₀ x : F) := by
  have : CompleteSpace M₁ := FiniteDimensional.completeSpace ℂ M₁
  have : M₁.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M₁
  have hfin_orth : Module.finrank ℂ (M₁ᗮ : Submodule ℂ E) =
      Module.finrank ℂ (M₂ᗮ : Submodule ℂ F) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal M₁
    have h2 := Submodule.finrank_add_finrank_orthogonal M₂
    have h0 := V₀.toLinearEquiv.finrank_eq
    omega
  let V₁ : (M₁ᗮ : Submodule ℂ E) ≃ₗᵢ[ℂ] (M₂ᗮ : Submodule ℂ F) :=
    (stdOrthonormalBasis ℂ (M₁ᗮ : Submodule ℂ E)).equiv
      (stdOrthonormalBasis ℂ (M₂ᗮ : Submodule ℂ F)) (finCongr hfin_orth)
  let proj₁ : E →ₗ[ℂ] M₁ :=
    { toFun := fun x ↦ ⟨M₁.starProjection x, M₁.starProjection_apply_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c₀ x ↦ Subtype.ext (map_smul _ c₀ x) }
  let proj₂ : E →ₗ[ℂ] (M₁ᗮ : Submodule ℂ E) :=
    { toFun := fun x ↦ ⟨x - M₁.starProjection x, M₁.sub_starProjection_mem_orthogonal x⟩
      map_add' := fun x y ↦ Subtype.ext (by dsimp only [Submodule.coe_add]; rw [map_add]; abel)
      map_smul' := fun c₀ x ↦ Subtype.ext (by
        dsimp only [SetLike.val_smul, RingHom.id_apply]; rw [map_smul, smul_sub]) }
  let uLin : E →ₗ[ℂ] F :=
    M₂.subtype.comp (V₀.toLinearIsometry.toLinearMap.comp proj₁) +
      (M₂ᗮ : Submodule ℂ F).subtype.comp (V₁.toLinearIsometry.toLinearMap.comp proj₂)
  have huLin_norm : ∀ x : E, ‖uLin x‖ = ‖x‖ := fun x ↦ by
    let a₁ : F := V₀ (proj₁ x)
    let b₁ : F := V₁ (proj₂ x)
    have horth1 : ⟪a₁, b₁⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal M₂ b₁).mp (V₁ (proj₂ x)).2 a₁ (V₀ (proj₁ x)).2
    have horth2 : ⟪(proj₁ x : E), (proj₂ x : E)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal M₁ (proj₂ x : E)).mp (proj₂ x).2 (proj₁ x) (proj₁ x).2
    have hpyth1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a₁ b₁ horth1
    have hx_sum : x = (proj₁ x : E) + (proj₂ x : E) := by dsimp [proj₁, proj₂]; abel
    have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (proj₁ x : E) (proj₂ x : E) horth2
    rw [← hx_sum] at hpyth2
    have ha₁ : ‖a₁‖ = ‖(proj₁ x : E)‖ := by
      simpa only [a₁, Submodule.norm_coe] using V₀.norm_map (proj₁ x)
    have hb₁ : ‖b₁‖ = ‖(proj₂ x : E)‖ := by
      simpa only [b₁, Submodule.norm_coe] using V₁.norm_map (proj₂ x)
    have hu_eq : uLin x = a₁ + b₁ := rfl
    rw [hu_eq, ← mul_self_inj (norm_nonneg _) (norm_nonneg _), hpyth1, ha₁, hb₁, hpyth2]
  have huLin_apply : ∀ x : M₁, uLin (x : E) = (V₀ x : F) := fun x ↦ by
    have hp : M₁.starProjection (x : E) = (x : E) := Submodule.starProjection_eq_self_iff.mpr x.2
    have hp1 : proj₁ (x : E) = x := Subtype.ext hp
    have hp2 : proj₂ (x : E) = 0 := Subtype.ext (by dsimp [proj₂]; rw [hp, sub_self])
    change (V₀ (proj₁ (x : E)) : F) + (V₁ (proj₂ (x : E)) : F) = (V₀ x : F)
    rw [hp1, hp2, map_zero, Submodule.coe_zero, add_zero]
  let uIso : E →ₗᵢ[ℂ] F := { toLinearMap := uLin, norm_map' := huLin_norm }
  have hsurj : Function.Surjective uIso :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp uIso.injective
  exact ⟨LinearIsometryEquiv.ofSurjective uIso hsurj, huLin_apply⟩

private lemma exists_unitary_extending_symmetric_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T S : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (hcl : T.IsClosed)
    [FiniteDimensional ℂ T.deficiencyPlus] [FiniteDimensional ℂ T.deficiencyMinus]
    (hfin_eq : Module.finrank ℂ T.deficiencyPlus = Module.finrank ℂ T.deficiencyMinus)
    (hTS : T ≤ S) (hSsym : S.IsFormalAdjoint S) :
    ∃ U : T.deficiencyPlus ≃ₗᵢ[ℂ] T.deficiencyMinus,
      S.domain ≤ T.domain ⊔
        LinearMap.range (T.deficiencyPlus.subtype +
          T.deficiencyMinus.subtype.comp U.toLinearIsometry.toLinearMap) := by
  have hSTadj : S ≤ T† := (hSsym.le_adjoint (hd.mono hTS.1)).trans (adjoint_anti_of_le hd hTS)
  let decomp (u : T†.domain) : T.domain × T.deficiencyPlus × T.deficiencyMinus :=
    Classical.choose (T.existsUnique_decomp_adjoint_domain hd hsym hcl u).exists
  have hdecomp (u : T†.domain) :
      (u : H) = ((decomp u).1 : H) + ((decomp u).2.1 : H) + ((decomp u).2.2 : H) :=
    Classical.choose_spec (T.existsUnique_decomp_adjoint_domain hd hsym hcl u).exists
  have hdecomp_uniq (u : T†.domain) (q₀ : T.domain × T.deficiencyPlus × T.deficiencyMinus)
      (hq : (u : H) = (q₀.1 : H) + (q₀.2.1 : H) + (q₀.2.2 : H)) : q₀ = decomp u :=
    (T.existsUnique_decomp_adjoint_domain hd hsym hcl u).unique hq (hdecomp u)
  let πplus : T†.domain →ₗ[ℂ] T.deficiencyPlus :=
    { toFun := fun u ↦ (decomp u).2.1
      map_add' := fun u v ↦ congrArg (fun x ↦ x.2.1) (hdecomp_uniq (u + v)
        ((decomp u).1 + (decomp v).1, (decomp u).2.1 + (decomp v).2.1,
          (decomp u).2.2 + (decomp v).2.2)
        (by dsimp only [Submodule.coe_add]; rw [hdecomp u, hdecomp v]; abel)).symm
      map_smul' := fun c₀ u ↦ congrArg (fun x ↦ x.2.1) (hdecomp_uniq (c₀ • u)
        (c₀ • (decomp u).1, c₀ • (decomp u).2.1, c₀ • (decomp u).2.2)
        (by dsimp only [SetLike.val_smul]; rw [hdecomp u, smul_add, smul_add])).symm }
  let πminus : T†.domain →ₗ[ℂ] T.deficiencyMinus :=
    { toFun := fun u ↦ (decomp u).2.2
      map_add' := fun u v ↦ congrArg (fun x ↦ x.2.2) (hdecomp_uniq (u + v)
        ((decomp u).1 + (decomp v).1, (decomp u).2.1 + (decomp v).2.1,
          (decomp u).2.2 + (decomp v).2.2)
        (by dsimp only [Submodule.coe_add]; rw [hdecomp u, hdecomp v]; abel)).symm
      map_smul' := fun c₀ u ↦ congrArg (fun x ↦ x.2.2) (hdecomp_uniq (c₀ • u)
        (c₀ • (decomp u).1, c₀ • (decomp u).2.1, c₀ • (decomp u).2.2)
        (by dsimp only [SetLike.val_smul]; rw [hdecomp u, smul_add, smul_add])).symm }
  let N : Submodule ℂ T†.domain := S.domain.comap T†.domain.subtype
  have hnormN : ∀ u : N, ‖πplus u.1‖ = ‖πminus u.1‖ := fun u ↦ by
    let w : H := (πplus u.1 : H) + (πminus u.1 : H)
    have hw_eq : w = (u.1 : H) - ((decomp u.1).1 : H) := by
      dsimp [w, πplus, πminus]; rw [hdecomp u.1]; abel
    have hwS : w ∈ S.domain := hw_eq ▸ S.domain.sub_mem u.2 (hTS.1 (decomp u.1).1.2)
    let w_adj : T†.domain := ⟨w, hSTadj.1 hwS⟩
    have hw_zero : (w_adj : H) = ((0 : T.domain) : H) + (πplus u.1 : H) + (πminus u.1 : H) := by
      change w = 0 + (πplus u.1 : H) + (πminus u.1 : H); rw [zero_add]
    have hTw : T† w_adj = Complex.I • (πplus u.1 : H) - Complex.I • (πminus u.1 : H) := by
      have h0 := T.adjoint_apply_of_decomp hd hsym w_adj 0 (πplus u.1) (πminus u.1) hw_zero
      rwa [LinearPMap.map_zero, zero_add] at h0
    have hsym_w := hSsym ⟨w, hwS⟩ ⟨w, hwS⟩
    rw [hSTadj.2 (x := ⟨w, hwS⟩) (y := w_adj) rfl, hTw] at hsym_w
    exact norm_eq_of_re_im_cancel hsym_w
  let Mplus : Submodule ℂ T.deficiencyPlus := N.map πplus
  let Mminus : Submodule ℂ T.deficiencyMinus := N.map πminus
  have hv_uniq : ∀ u₁ u₂ : N, πplus u₁.1 = πplus u₂.1 → πminus u₁.1 = πminus u₂.1 :=
    fun u₁ u₂ heq ↦ by
      have hn := hnormN (u₁ - u₂)
      have hsub0 : πplus (u₁ - u₂).1 = 0 := by
        change πplus (u₁.1 - u₂.1) = 0; rw [LinearMap.map_sub, heq, sub_self]
      rw [hsub0, norm_zero] at hn
      have hsub1 : πminus (u₁ - u₂).1 = 0 := norm_eq_zero.mp hn.symm
      change πminus (u₁.1 - u₂.1) = 0 at hsub1
      rw [LinearMap.map_sub] at hsub1
      exact sub_eq_zero.mp hsub1
  let V₀_lin : Mplus →ₗ[ℂ] Mminus :=
    { toFun := fun x ↦
        ⟨πminus (Classical.choose (Submodule.mem_map.mp x.2)),
          Submodule.mem_map.mpr ⟨_, (Classical.choose_spec (Submodule.mem_map.mp x.2)).1, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        have hux := Classical.choose_spec (Submodule.mem_map.mp x.2)
        have huy := Classical.choose_spec (Submodule.mem_map.mp y.2)
        have huxy := Classical.choose_spec (Submodule.mem_map.mp (x + y).2)
        exact congrArg Subtype.val (by
          have h1 := hv_uniq ⟨_, huxy.1⟩ (⟨_, hux.1⟩ + ⟨_, huy.1⟩) (by
            change πplus _ = πplus (_ + _)
            rw [LinearMap.map_add, huxy.2, hux.2, huy.2]; rfl)
          change πminus _ = πminus (_ + _) at h1
          rw [LinearMap.map_add] at h1
          exact Subtype.ext h1 :
          (⟨πminus _, Submodule.mem_map.mpr ⟨_, huxy.1, rfl⟩⟩ : Mminus) =
            ⟨πminus _, Submodule.mem_map.mpr ⟨_, hux.1, rfl⟩⟩ +
              ⟨πminus _, Submodule.mem_map.mpr ⟨_, huy.1, rfl⟩⟩)
      map_smul' := fun c₀ x ↦ Subtype.ext <| by
        have hux := Classical.choose_spec (Submodule.mem_map.mp x.2)
        have hucx := Classical.choose_spec (Submodule.mem_map.mp (c₀ • x).2)
        have h1 := hv_uniq ⟨_, hucx.1⟩ (c₀ • ⟨_, hux.1⟩) (by
          change πplus _ = πplus (c₀ • _)
          rw [LinearMap.map_smul, hucx.2, hux.2]; rfl)
        change πminus _ = πminus (c₀ • _) at h1
        rw [LinearMap.map_smul] at h1
        simpa only [RingHom.id_apply, SetLike.val_smul] using h1 }
  have hV₀_apply : ∀ u : N, V₀_lin ⟨πplus u.1, Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ =
      ⟨πminus u.1, Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ := fun u ↦ Subtype.ext <| by
    have hux := Classical.choose_spec (Submodule.mem_map.mp
      (Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩ : πplus u.1 ∈ Mplus))
    exact hv_uniq ⟨_, hux.1⟩ u hux.2
  let V₀ : Mplus ≃ₗᵢ[ℂ] Mminus := LinearIsometryEquiv.ofSurjective
    { toLinearMap := V₀_lin
      norm_map' := fun x ↦ by
        have hux := Classical.choose_spec (Submodule.mem_map.mp x.2)
        have hx_eq : x = ⟨πplus _, Submodule.mem_map.mpr ⟨_, hux.1, rfl⟩⟩ := Subtype.ext hux.2.symm
        rw [hx_eq, hV₀_apply ⟨_, hux.1⟩]; exact (hnormN ⟨_, hux.1⟩).symm }
    fun y ↦ by
      obtain ⟨u, huN, huy⟩ := Submodule.mem_map.mp y.2
      exact ⟨⟨πplus u, Submodule.mem_map.mpr ⟨u, huN, rfl⟩⟩,
        (hV₀_apply ⟨u, huN⟩).trans (Subtype.ext huy)⟩
  obtain ⟨U, hU⟩ := extend_linearIsometryEquiv_of_finrank_eq hfin_eq Mplus Mminus V₀
  refine ⟨U, fun y hy ↦ ?_⟩
  let u_adj : T†.domain := ⟨y, hSTadj.1 hy⟩
  have hmem : πplus u_adj ∈ Mplus := Submodule.mem_map.mpr ⟨u_adj, hy, rfl⟩
  have hU_apply : U (πplus u_adj) = πminus u_adj := by
    rw [hU ⟨πplus u_adj, hmem⟩]
    exact congrArg Subtype.val (hV₀_apply ⟨u_adj, hy⟩)
  let graphMap : T.deficiencyPlus →ₗ[ℂ] H :=
    T.deficiencyPlus.subtype + T.deficiencyMinus.subtype.comp U.toLinearIsometry.toLinearMap
  have hy_eq : y = ((decomp u_adj).1 : H) + graphMap (πplus u_adj) := by
    dsimp [graphMap]; rw [hU_apply]; simpa [πplus, πminus, add_assoc] using hdecomp u_adj
  rw [hy_eq]
  exact Submodule.add_mem_sup (decomp u_adj).1.2 (LinearMap.mem_range_self graphMap _)

private lemma exists_unitary_extending_symmetric_slMinOp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {S : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r}
    (hTS : slMinOp h ≤ S) (hSsym : S.IsFormalAdjoint S) :
    ∃ U : (slMinOp h).deficiencyPlus ≃ₗᵢ[ℂ] (slMinOp h).deficiencyMinus,
      S.domain ≤ (slMinOp h).domain ⊔
        LinearMap.range ((slMinOp h).deficiencyPlus.subtype +
          (slMinOp h).deficiencyMinus.subtype.comp U.toLinearIsometry.toLinearMap) := by
  have : FiniteDimensional ℂ (slMinOp h).deficiencyPlus :=
    (finiteDimensional_and_finrank_deficiencySubspace_slMinOp h Complex.I).1
  have : FiniteDimensional ℂ (slMinOp h).deficiencyMinus :=
    (finiteDimensional_and_finrank_deficiencySubspace_slMinOp h (-Complex.I)).1
  exact exists_unitary_extending_symmetric_abstract (dense_slMinOp_domain h)
    (slMinOp_isFormalAdjoint h) (isClosable_slPreminOp h).closure_isClosed
    (finrank_deficiencyPlus_eq_deficiencyMinus_slMinOp h) hTS hSsym

private lemma isSelfAdjoint_domRestrict_deficiency_unitary {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r)
    (U : (slMinOp h).deficiencyPlus ≃ₗᵢ[ℂ] (slMinOp h).deficiencyMinus) :
    let graphMap : (slMinOp h).deficiencyPlus →ₗ[ℂ] SLHilbert a b r :=
      (slMinOp h).deficiencyPlus.subtype +
        (slMinOp h).deficiencyMinus.subtype.comp U.toLinearIsometry.toLinearMap
    let G := LinearMap.range graphMap
    let B := (slMaxOp h).domRestrict ((slMinOp h).domain ⊔ G)
    FiniteDimensional ℂ G ∧ B ≤ slMaxOp h ∧ IsSelfAdjoint B ∧
      B.domain = (slMinOp h).domain ⊔ G := by
  let H := SLHilbert a b r
  let T := slMinOp h
  have hd : Dense (T.domain : Set H) := dense_slMinOp_domain h
  have hsym : T.IsFormalAdjoint T := slMinOp_isFormalAdjoint h
  have hcl : T.IsClosed := (isClosable_slPreminOp h).closure_isClosed
  let Kplus := T.deficiencyPlus
  let Kminus := T.deficiencyMinus
  have : FiniteDimensional ℂ Kplus :=
    (finiteDimensional_and_finrank_deficiencySubspace_slMinOp h Complex.I).1
  let graphMap : Kplus →ₗ[ℂ] H := Kplus.subtype + Kminus.subtype.comp U.toLinearIsometry.toLinearMap
  let G : Submodule ℂ H := LinearMap.range graphMap
  have hG_fd : FiniteDimensional ℂ G := LinearMap.finiteDimensional_range graphMap
  have hG_le : G ≤ T†.domain := by
    rintro _ ⟨u, rfl⟩
    exact T†.domain.add_mem (T.deficiencyPlus_le_adjoint_domain u.2)
      (T.deficiencyMinus_le_adjoint_domain (U u).2)
  let DB : Submodule ℂ H := T.domain ⊔ G
  have hDB_le : DB ≤ (slMaxOp h).domain := by
    rw [← adjoint_slMinOp h]; exact sup_le (hsym.le_adjoint hd).1 hG_le
  let B : H →ₗ.[ℂ] H := (slMaxOp h).domRestrict DB
  have hB_dom : B.domain = T.domain ⊔ G := inf_eq_left.mpr hDB_le
  have hB_le_max : B ≤ slMaxOp h := LinearPMap.domRestrict_le
  have hB_le_Tadj : B ≤ T† := by rw [adjoint_slMinOp h]; exact hB_le_max
  have hTB : T ≤ B := ⟨le_sup_left.trans (le_of_eq hB_dom.symm), fun x y hxy ↦ by
    have h1 : T x = slMaxOp h ⟨(x : H), (slMinOp_le_slMaxOp h).1 x.2⟩ :=
      (slMinOp_le_slMaxOp h).2 rfl
    have h2 : B y = slMaxOp h ⟨(y : H), hB_le_max.1 y.2⟩ := hB_le_max.2 rfl
    exact h1.trans ((congrArg (slMaxOp h) (Subtype.ext hxy)).trans h2.symm)⟩
  have hdB : Dense (B.domain : Set H) := hd.mono hTB.1
  have hB_decomp : ∀ x : B.domain, ∃ (x₀ : T.domain) (u : Kplus),
      (x : H) = (x₀ : H) + (u : H) + (U u : H) ∧
      B x = T x₀ + Complex.I • (u : H) - Complex.I • (U u : H) := fun x ↦ by
    have hx_mem : (x : H) ∈ T.domain ⊔ G := by rw [← hB_dom]; exact x.2
    obtain ⟨x₀, hx₀, g, ⟨u, rfl⟩, hxg⟩ := Submodule.mem_sup.mp hx_mem
    have hx_eq : (x : H) = (x₀ : H) + (u : H) + (U u : H) := by
      simpa only [graphMap, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, add_assoc]
        using hxg.symm
    refine ⟨⟨x₀, hx₀⟩, u, hx_eq, ?_⟩
    rw [hB_le_Tadj.2 (x := x) (y := ⟨(x : H), hB_le_Tadj.1 x.2⟩) rfl]
    exact T.adjoint_apply_of_decomp hd hsym ⟨(x : H), hB_le_Tadj.1 x.2⟩ ⟨x₀, hx₀⟩ u (U u) hx_eq
  have hB_sym : B.IsFormalAdjoint B := fun x y ↦ by
    obtain ⟨x₀, u, hx_eq, hBx⟩ := hB_decomp x
    obtain ⟨y₀, v, hy_eq, hBy⟩ := hB_decomp y
    let gu : T†.domain := ⟨(u : H) + (U u : H), T†.domain.add_mem
      (T.deficiencyPlus_le_adjoint_domain u.2) (T.deficiencyMinus_le_adjoint_domain (U u).2)⟩
    let gv : T†.domain := ⟨(v : H) + (U v : H), T†.domain.add_mem
      (T.deficiencyPlus_le_adjoint_domain v.2) (T.deficiencyMinus_le_adjoint_domain (U v).2)⟩
    have hgu0 : (gu : H) = ((0 : T.domain) : H) + (u : H) + (U u : H) := by simp [gu]
    have hgv0 : (gv : H) = ((0 : T.domain) : H) + (v : H) + (U v : H) := by simp [gv]
    have hTgu : T† gu = Complex.I • (u : H) - Complex.I • (U u : H) := by
      have h0 := T.adjoint_apply_of_decomp hd hsym gu 0 u (U u) hgu0
      rwa [LinearPMap.map_zero, zero_add] at h0
    have hTgv : T† gv = Complex.I • (v : H) - Complex.I • (U v : H) := by
      have h0 := T.adjoint_apply_of_decomp hd hsym gv 0 v (U v) hgv0
      rwa [LinearPMap.map_zero, zero_add] at h0
    have hguv : ⟪T† gu, (gv : H)⟫_ℂ = ⟪(gu : H), T† gv⟫_ℂ := by
      rw [hTgu, hTgv]; dsimp only [gu, gv]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_I,
        show ⟪(U u : H), (U v : H)⟫_ℂ = ⟪(u : H), (v : H)⟫_ℂ from U.inner_map_map u v]
      ring
    have hx_eq' : (x : H) = (x₀ : H) + (gu : H) := by simpa only [gu, add_assoc] using hx_eq
    have hy_eq' : (y : H) = (y₀ : H) + (gv : H) := by simpa only [gv, add_assoc] using hy_eq
    have hBx' : B x = T x₀ + T† gu := by rw [hBx, hTgu]; abel
    have hBy' : B y = T y₀ + T† gv := by rw [hBy, hTgv]; abel
    rw [hx_eq', hy_eq', hBx', hBy']
    simp only [inner_add_left, inner_add_right, hsym x₀ y₀,
      (LinearPMap.adjoint_isFormalAdjoint hd).symm x₀ gv,
      LinearPMap.adjoint_isFormalAdjoint hd gu y₀, hguv]
  have hB_sa : IsSelfAdjoint B := by
    have hle1 : B ≤ B† := hB_sym.le_adjoint hdB
    have hle2 : B† ≤ T† := adjoint_anti_of_le hd hTB
    refine LinearPMap.isSelfAdjoint_def.mpr ((LinearPMap.eq_of_le_of_domain_eq hle1 ?_).symm)
    refine le_antisymm hle1.1 fun w hw ↦ ?_
    let w_B : B†.domain := ⟨w, hw⟩
    let w_T : T†.domain := ⟨w, hle2.1 hw⟩
    obtain ⟨⟨w₀, wplus, wminus⟩, hw_dec, _⟩ := T.existsUnique_decomp_adjoint_domain hd hsym hcl w_T
    let w' : B†.domain := w_B - ⟨(w₀ : H), hle1.1 (hTB.1 w₀.2)⟩
    let w'_T : T†.domain := ⟨(w' : H), hle2.1 w'.2⟩
    have hw'_eq : (w' : H) = (wplus : H) + (wminus : H) := by
      have hw_dec' : w = (w₀ : H) + (wplus : H) + (wminus : H) := hw_dec
      change w - (w₀ : H) = _; rw [hw_dec']; abel
    have hw'0 : (w'_T : H) = ((0 : T.domain) : H) + (wplus : H) + (wminus : H) := by
      change (w' : H) = 0 + (wplus : H) + (wminus : H); rw [zero_add, hw'_eq]
    have hTw' : B† w' = Complex.I • (wplus : H) - Complex.I • (wminus : H) := by
      rw [hle2.2 (x := w') (y := w'_T) rfl]
      have h0 := T.adjoint_apply_of_decomp hd hsym w'_T 0 wplus wminus hw'0
      rwa [LinearPMap.map_zero, zero_add] at h0
    have horth_u : ∀ u : Kplus, ⟪(u : H), (wplus : H)⟫_ℂ = ⟪(U u : H), (wminus : H)⟫_ℂ :=
      fun u ↦ by
        let z : B.domain := ⟨graphMap u,
          hB_dom ▸ Submodule.mem_sup_right (LinearMap.mem_range_self _ u)⟩
        let z_T : T†.domain := ⟨(z : H), hB_le_Tadj.1 z.2⟩
        have hz0 : (z_T : H) = ((0 : T.domain) : H) + (u : H) + (U u : H) := by
          change (u : H) + (U u : H) = 0 + (u : H) + (U u : H); rw [zero_add]
        have hBz : B z = Complex.I • (u : H) - Complex.I • (U u : H) := by
          rw [hB_le_Tadj.2 (x := z) (y := z_T) rfl]
          have h0 := T.adjoint_apply_of_decomp hd hsym z_T 0 u (U u) hz0
          rwa [LinearPMap.map_zero, zero_add] at h0
        have hadj_z := (LinearPMap.adjoint_isFormalAdjoint hdB).symm z w'
        rw [hBz, hTw', show (z : H) = (u : H) + (U u : H) from rfl, hw'_eq] at hadj_z
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, Complex.conj_I] at hadj_z
        have hdiff : (-2 * Complex.I) *
            (⟪(u : H), (wplus : H)⟫_ℂ - ⟪(U u : H), (wminus : H)⟫_ℂ) = 0 := by
          linear_combination hadj_z
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by simp [Complex.I_ne_zero]))
    let v : Kplus := U.symm wminus
    have hUv : U v = wminus := U.apply_symm_apply wminus
    have hdiff0 : ∀ u : Kplus, ⟪u, wplus - v⟫_ℂ = 0 := fun u ↦ by
      change ⟪(u : H), (wplus : H) - (v : H)⟫_ℂ = 0
      rw [inner_sub_right, horth_u u, ← hUv,
        show ⟪(U u : H), (U v : H)⟫_ℂ = ⟪(u : H), (v : H)⟫_ℂ from U.inner_map_map u v, sub_self]
    have hwminus_eq : wminus = U wplus := by
      rw [sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff0 (wplus - v))), hUv]
    have hw'_G : (w' : H) ∈ G := ⟨wplus, by dsimp [graphMap]; rw [← hwminus_eq, hw'_eq]⟩
    have hw_sum : w = (w₀ : H) + (w' : H) := by change w = (w₀ : H) + (w - (w₀ : H)); abel
    rw [hw_sum, hB_dom]
    exact Submodule.add_mem_sup w₀.2 hw'_G
  exact ⟨hG_fd, hB_le_max, hB_sa, hB_dom⟩

private lemma exists_isSelfAdjoint_extension_of_isFormalAdjoint_slMinOp {a b : EReal}
    {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {S : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r}
    (hTS : slMinOp h ≤ S) (hSsym : S.IsFormalAdjoint S) :
    ∃ (B : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r) (G : Submodule ℂ (SLHilbert a b r)),
      FiniteDimensional ℂ G ∧ S ≤ B ∧ B ≤ slMaxOp h ∧ IsSelfAdjoint B ∧
      B.domain = (slMinOp h).domain ⊔ G := by
  obtain ⟨U, hS_dom⟩ := exists_unitary_extending_symmetric_slMinOp h hTS hSsym
  obtain ⟨hG_fd, hB_le_max, hB_sa, hB_dom⟩ := isSelfAdjoint_domRestrict_deficiency_unitary h U
  let graphMap := (slMinOp h).deficiencyPlus.subtype +
    (slMinOp h).deficiencyMinus.subtype.comp U.toLinearIsometry.toLinearMap
  let G := LinearMap.range graphMap
  let B := (slMaxOp h).domRestrict ((slMinOp h).domain ⊔ G)
  have hd : Dense ((slMinOp h).domain : Set (SLHilbert a b r)) := dense_slMinOp_domain h
  have hSTadj : S ≤ (slMinOp h)† :=
    (hSsym.le_adjoint (hd.mono hTS.1)).trans (adjoint_anti_of_le hd hTS)
  have hSB : S ≤ B := ⟨hS_dom.trans (le_of_eq hB_dom.symm), fun x y hxy ↦ by
    have h1 : S x = (slMinOp h)† ⟨(x : SLHilbert a b r), hSTadj.1 x.2⟩ := hSTadj.2 rfl
    have h2 : B y = slMaxOp h ⟨(y : SLHilbert a b r), hB_le_max.1 y.2⟩ := hB_le_max.2 rfl
    have h3 : (slMinOp h)† ⟨(x : SLHilbert a b r), hSTadj.1 x.2⟩ =
        slMaxOp h ⟨(y : SLHilbert a b r), hB_le_max.1 y.2⟩ :=
      (le_of_eq (adjoint_slMinOp h)).2 hxy
    exact h1.trans (h3.trans h2.symm)⟩
  exact ⟨B, G, hG_fd, hSB, hB_le_max, hB_sa, hB_dom⟩

private lemma exists_proj_Ico_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) {M : ℝ}
    (hproj : P.proj (Set.Iio M) measurableSet_Iio ≠ 0) :
    ∃ (a₀ : ℝ) (v : H), a₀ < M ∧
      P.proj (Set.Ico a₀ M) measurableSet_Ico v = v ∧ v ≠ 0 := by
  have hex : ∃ ξ : H, P.proj (Set.Iio M) measurableSet_Iio ξ ≠ 0 := by
    by_contra hall; push Not at hall; exact hproj (ContinuousLinearMap.ext hall)
  obtain ⟨ξ, hξ⟩ := hex
  have hdiag_ne : P.diag ξ (Set.Iio M) ≠ 0 := fun h0 ↦ by
    have hsq := P.enorm_sq_proj_apply (Set.Iio M) measurableSet_Iio ξ
    rw [h0] at hsq
    exact hξ (eNorm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq))
  have hcov : Set.Iio M = ⋃ k : ℕ, Set.Ico (M - ((k + 1 : ℕ) : ℝ)) M := by
    ext t; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
    refine ⟨fun ht ↦ ?_, fun ⟨_, _, ht⟩ ↦ ht⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (M - t)
    have hlt_k : M - t < ((k + 1 : ℕ) : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    exact ⟨k, by linarith, ht⟩
  have hex_k : ∃ k : ℕ, P.diag ξ (Set.Ico (M - ((k + 1 : ℕ) : ℝ)) M) ≠ 0 := by
    by_contra hall_k; push Not at hall_k
    exact hdiag_ne (hcov ▸ measure_iUnion_null hall_k)
  obtain ⟨k, hk⟩ := hex_k
  let a₀ : ℝ := M - ((k + 1 : ℕ) : ℝ)
  have ha₀ : a₀ < M := by
    dsimp [a₀]; linarith [show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k]
  let v : H := P.proj (Set.Ico a₀ M) measurableSet_Ico ξ
  have hv_idem : P.proj (Set.Ico a₀ M) measurableSet_Ico v = v := by
    have hinter := P.proj_inter (Set.Ico a₀ M) (Set.Ico a₀ M) measurableSet_Ico measurableSet_Ico
    have hmul := congrArg (fun T : H →L[ℂ] H ↦ T ξ) hinter
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, Set.inter_self] at hmul
    exact hmul
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hsq := P.enorm_sq_proj_apply (Set.Ico a₀ M) measurableSet_Ico ξ
    change ‖v‖ₑ ^ 2 = P.diag ξ (Set.Ico a₀ M) at hsq
    rw [hv0, eNorm_zero, zero_pow two_ne_zero] at hsq
    exact hk hsq.symm
  exact ⟨a₀, v, ha₀, hv_idem, hv_ne⟩

private lemma mem_domain_and_re_inner_le_of_proj_Ico_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {a₀ b₀ : ℝ} {v : H}
    (hv : (B.realSpectralPVM hB).proj (Set.Ico a₀ b₀) measurableSet_Ico v = v) :
    v ∈ B.domain ∧ ∀ hv_dom : v ∈ B.domain, RCLike.re ⟪v, B ⟨v, hv_dom⟩⟫_ℂ ≤ b₀ * ‖v‖ ^ 2 := by
  let P := B.realSpectralPVM hB
  have := P.diag_finite v
  let ind := TauCeti.BoundedBorelFunction.indicator (Set.Ico a₀ b₀) measurableSet_Ico 1
  have hv_ind : v = P.integral ind v := by rw [P.integral_indicator measurableSet_Ico, hv]
  have hdiag : P.diag v = (P.diag v).withDensity (fun t ↦ ENNReal.ofReal (‖ind t‖ ^ 2)) := by
    conv_lhs => rw [hv_ind]
    exact P.diag_integral_apply ind v
  have hnull : P.diag v (Set.Ico a₀ b₀)ᶜ = 0 := by
    conv_lhs => rw [hdiag]
    rw [withDensity_apply _ measurableSet_Ico.compl,
      setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ico.compl (fun t ht ↦ by
        have ht' : t ∉ Set.Ico a₀ b₀ := ht
        simp [ind, TauCeti.BoundedBorelFunction.indicator_apply, ht']),
      lintegral_zero]
  have hae : ∀ᵐ t ∂P.diag v, t ∈ Set.Ico a₀ b₀ := ae_iff.mpr hnull
  let K : ℝ := max |a₀| |b₀|
  have habs : ∀ t ∈ Set.Ico a₀ b₀, |t| ≤ K := fun t ⟨ht1, ht2⟩ ↦
    abs_le.mpr ⟨by linarith [neg_abs_le a₀, le_max_left |a₀| |b₀|],
      by linarith [le_abs_self b₀, le_max_right |a₀| |b₀|]⟩
  have hv_dom : v ∈ B.domain := by
    rw [B.mem_domain_iff_integrable_sq_realSpectralPVM hB]
    refine (integrable_const (K ^ 2)).mono'
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable ?_
    filter_upwards [hae] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg t), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) (habs t ht) 2
  refine ⟨hv_dom, fun hv' ↦ ?_⟩
  have hint_id : Integrable (fun t : ℝ ↦ t) (P.diag v) := by
    refine (integrable_const K).mono' continuous_id.aestronglyMeasurable ?_
    filter_upwards [hae] with t ht
    simpa only [Real.norm_eq_abs] using habs t ht
  have hint_c : Integrable (fun t : ℝ ↦ (t : ℂ)) (P.diag v) :=
    Complex.ofRealCLM.integrable_comp hint_id
  have hre_eq : RCLike.re ⟪v, B ⟨v, hv'⟩⟫_ℂ = ∫ t : ℝ, t ∂P.diag v := by
    rw [B.inner_self_apply_eq_integral_realSpectralPVM hB ⟨v, hv'⟩, RCLike.re_to_complex]
    exact (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [hre_eq]
  calc ∫ t : ℝ, t ∂P.diag v
      ≤ ∫ _ : ℝ, b₀ ∂P.diag v :=
        integral_mono_ae hint_id (integrable_const b₀) (hae.mono fun t ht ↦ ht.2.le)
    _ = (P.diag v).real Set.univ * b₀ := by rw [integral_const, smul_eq_mul]
    _ = b₀ * ‖v‖ ^ 2 := by rw [P.diag_real_univ v, mul_comm]

private lemma hasLowerBound_of_proj_Iio_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) {M : ℝ}
    (h0 : (B.realSpectralPVM hB).proj (Set.Iio M) measurableSet_Iio = 0) :
    B.HasLowerBound M := by
  intro x
  let P := B.realSpectralPVM hB
  have := P.diag_finite (x : H)
  have hdiag0 : P.diag (x : H) (Set.Iio M) = 0 := by
    have hsq := P.enorm_sq_proj_apply (Set.Iio M) measurableSet_Iio (x : H)
    rw [h0, zero_apply, eNorm_zero, zero_pow two_ne_zero] at hsq
    exact hsq.symm
  have hae : ∀ᵐ t ∂P.diag (x : H), M ≤ t := by
    have hset : {t : ℝ | ¬ M ≤ t} = Set.Iio M := by ext t; simp
    rw [ae_iff, hset]
    exact hdiag0
  have hsq_int : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (x : H)) :=
    (B.mem_domain_iff_integrable_sq_realSpectralPVM hB (x : H)).mp x.2
  have hid_int : Integrable (fun t : ℝ ↦ t) (P.diag (x : H)) := by
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono' continuous_id.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs t, abs_nonneg t]
  have hid_c : Integrable (fun t : ℝ ↦ (t : ℂ)) (P.diag (x : H)) :=
    Complex.ofRealCLM.integrable_comp hid_int
  have hre_eq : RCLike.re ⟪(x : H), B x⟫_ℂ = ∫ t : ℝ, t ∂P.diag (x : H) := by
    rw [B.inner_self_apply_eq_integral_realSpectralPVM hB x, RCLike.re_to_complex]
    exact (Complex.reCLM.integral_comp_comm hid_c).symm
  rw [hre_eq]
  calc M * ‖(x : H)‖ ^ 2
      = (P.diag (x : H)).real Set.univ * M := by rw [P.diag_real_univ, mul_comm]
    _ = ∫ _ : ℝ, M ∂P.diag (x : H) := by rw [integral_const, smul_eq_mul]
    _ ≤ ∫ t : ℝ, t ∂P.diag (x : H) := integral_mono_ae (integrable_const M) hid_int hae

private lemma exists_hasLowerBound_of_finiteDimensional_sup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {D₀ G : Submodule ℂ H} [FiniteDimensional ℂ G] (hD₀ : D₀ ≤ B.domain)
    (hdom : B.domain ≤ D₀ ⊔ G) {γ : ℝ}
    (hbound : ∀ u : D₀, γ * ‖(u : H)‖ ^ 2 ≤ RCLike.re ⟪(u : H), B ⟨(u : H), hD₀ u.2⟩⟫_ℂ) :
    ∃ γ' : ℝ, B.HasLowerBound γ' := by
  by_contra hno
  let P := B.realSpectralPVM hB
  have hnot : ∀ M' : ℝ, P.proj (Set.Iio M') measurableSet_Iio ≠ 0 :=
    fun M' h0 ↦ hno ⟨M', hasLowerBound_of_proj_Iio_eq_zero hB h0⟩
  let step : ℕ → ℝ × ℝ × H := fun k ↦
    Nat.rec
      (let c := Classical.choose (exists_proj_Ico_ne_zero P (hnot (γ - 1)))
       let v := Classical.choose (Classical.choose_spec (exists_proj_Ico_ne_zero P (hnot (γ - 1))))
       (c, γ - 1, v))
      (fun _ prev ↦
       let c := Classical.choose (exists_proj_Ico_ne_zero P (hnot prev.1))
       let v := Classical.choose (Classical.choose_spec (exists_proj_Ico_ne_zero P (hnot prev.1)))
       (c, prev.1, v)) k
  let a : ℕ → ℝ := fun k ↦ (step k).1
  let b : ℕ → ℝ := fun k ↦ (step k).2.1
  let v : ℕ → H := fun k ↦ (step k).2.2
  have hstep_spec : ∀ k : ℕ, a k < b k ∧
      P.proj (Set.Ico (a k) (b k)) measurableSet_Ico (v k) = v k ∧ v k ≠ 0 := by
    intro k; cases k with
    | zero =>
      exact Classical.choose_spec (Classical.choose_spec (exists_proj_Ico_ne_zero P (hnot (γ - 1))))
    | succ k =>
      exact Classical.choose_spec
        (Classical.choose_spec (exists_proj_Ico_ne_zero P (hnot (step k).1)))
  have hb_zero : b 0 = γ - 1 := rfl
  have hb_succ : ∀ k : ℕ, b (k + 1) = a k := fun _ ↦ rfl
  have ha_anti : StrictAnti a := strictAnti_nat_of_succ_lt fun k ↦ by
    rw [← hb_succ k]; exact (hstep_spec (k + 1)).1
  have hb_le_top : ∀ k : ℕ, b k ≤ γ - 1 := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [hb_succ]
      exact (ha_anti.antitone (Nat.zero_le k)).trans ((hstep_spec 0).1.le.trans (le_of_eq hb_zero))
  have hb_le_a : ∀ {i j : ℕ}, i < j → b j ≤ a i := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      rw [hb_succ]
      exact ha_anti.antitone (Nat.le_of_lt_succ hij)
  have hv_orth : ∀ {i j : ℕ}, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := by
    suffices hlt : ∀ {i j : ℕ}, i < j → ⟪v i, v j⟫_ℂ = 0 from fun {i j} hne ↦ by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hlt hij
      · rw [← inner_conj_symm, hlt hji, map_zero]
    intro i j hij
    have hdisj : Set.Ico (a i) (b i) ∩ Set.Ico (a j) (b j) = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hti, _⟩, ⟨_, htj⟩⟩; linarith [hb_le_a hij]
    have hmul : P.proj (Set.Ico (a i) (b i)) measurableSet_Ico
        (P.proj (Set.Ico (a j) (b j)) measurableSet_Ico (v j)) = 0 := by
      have hinter := P.proj_inter (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))
        measurableSet_Ico measurableSet_Ico
      have happ := congrArg (fun T : H →L[ℂ] H ↦ T (v j)) hinter
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hdisj,
        P.proj_empty, zero_apply] at happ
      exact happ
    have hadj : (P.proj (Set.Ico (a i) (b i)) measurableSet_Ico).adjoint =
        P.proj (Set.Ico (a i) (b i)) measurableSet_Ico :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (P.isSelfAdjoint_proj _ measurableSet_Ico)
    calc ⟪v i, v j⟫_ℂ
        = ⟪P.proj (Set.Ico (a i) (b i)) measurableSet_Ico (v i),
            P.proj (Set.Ico (a j) (b j)) measurableSet_Ico (v j)⟫_ℂ := by
              rw [(hstep_spec i).2.1, (hstep_spec j).2.1]
      _ = ⟪v i, P.proj (Set.Ico (a i) (b i)) measurableSet_Ico
            (P.proj (Set.Ico (a j) (b j)) measurableSet_Ico (v j))⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
      _ = 0 := by rw [hmul, inner_zero_right]
  let m : ℕ := Module.finrank ℂ G
  have hv_proj_big : ∀ i : Fin (m + 1),
      P.proj (Set.Ico (a m) (γ - 1)) measurableSet_Ico (v i) = v i := fun i ↦ by
    have hinter_eq : Set.Ico (a m) (γ - 1) ∩ Set.Ico (a i) (b i) = Set.Ico (a i) (b i) := by
      refine Set.inter_eq_right.mpr fun t ⟨ht1, ht2⟩ ↦
        ⟨(ha_anti.antitone (Nat.le_of_lt_succ i.2)).trans ht1, ht2.trans_le (hb_le_top i)⟩
    have hinter := P.proj_inter (Set.Ico (a m) (γ - 1)) (Set.Ico (a i) (b i))
      measurableSet_Ico measurableSet_Ico
    have happ := congrArg (fun T : H →L[ℂ] H ↦ T (v i)) hinter
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, (hstep_spec i).2.1,
      hinter_eq] at happ
    exact happ
  have hv_dom : ∀ i : Fin (m + 1), v i ∈ B.domain :=
    fun i ↦ (mem_domain_and_re_inner_le_of_proj_Ico_eq_self hB (hv_proj_big i)).1
  let S_sup : Submodule ℂ H := D₀ ⊔ G
  let D₀_sub : Submodule ℂ S_sup := D₀.comap S_sup.subtype
  let Q := S_sup ⧸ D₀_sub
  let incG : G →ₗ[ℂ] S_sup :=
    { toFun := fun g ↦ ⟨(g : H), Submodule.mem_sup_right g.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ψ : G →ₗ[ℂ] Q := (Submodule.mkQ D₀_sub).comp incG
  have hψ_surj : Function.Surjective ψ := fun q₀ ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective D₀_sub q₀
    obtain ⟨d, hd₀, g, hg, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨g, hg⟩, ?_⟩
    exact (Submodule.Quotient.eq D₀_sub).mpr (by
      change g - (d + g) ∈ D₀
      have heq : g - (d + g) = -d := by abel
      rw [heq]; exact D₀.neg_mem hd₀)
  have : Module.Finite ℂ Q := Module.Finite.of_surjective ψ hψ_surj
  have hfin_Q : Module.finrank ℂ Q ≤ m := by
    have hrange : ψ.range = ⊤ := LinearMap.range_eq_top.mpr hψ_surj
    calc Module.finrank ℂ Q = Module.finrank ℂ (⊤ : Submodule ℂ Q) :=
          Submodule.topEquiv.finrank_eq.symm
      _ = Module.finrank ℂ ψ.range := by rw [hrange]
      _ ≤ m := LinearMap.finrank_range_le ψ
  let sumMap : (Fin (m + 1) → ℂ) →ₗ[ℂ] S_sup :=
    { toFun := fun c ↦ ⟨∑ i : Fin (m + 1), c i • v i,
        S_sup.sum_mem fun i _ ↦ hdom (B.domain.smul_mem (c i) (hv_dom i))⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
      map_smul' := fun r₀ c ↦ Subtype.ext <| by
        dsimp only [SetLike.val_smul, RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul] }
  let φ : (Fin (m + 1) → ℂ) →ₗ[ℂ] Q := (Submodule.mkQ D₀_sub).comp sumMap
  have hnot_inj : ¬ Function.Injective φ := fun hinj ↦ by
    have hle := (LinearMap.finrank_le_finrank_of_injective hinj).trans hfin_Q
    rw [Module.finrank_fin_fun ℂ] at hle
    omega
  obtain ⟨c₁, c₂, hφ_eq, hc_ne⟩ := Function.not_injective_iff.mp hnot_inj
  let c : Fin (m + 1) → ℂ := c₁ - c₂
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hc_ne
  have hφc : φ c = 0 := by simp [c, map_sub, hφ_eq]
  let w : H := ∑ i : Fin (m + 1), c i • v i
  have hw_D₀ : w ∈ D₀ := (Submodule.Quotient.mk_eq_zero D₀_sub).mp hφc
  have hw_proj : P.proj (Set.Ico (a m) (γ - 1)) measurableSet_Ico w = w := by
    dsimp [w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hv_proj_big i]
  have hw_ne : w ≠ 0 := by
    have hex_j : ∃ j : Fin (m + 1), c j ≠ 0 := by
      by_contra hall; push Not at hall; exact hc0 (funext hall)
    obtain ⟨j, hcj⟩ := hex_j
    intro hw0
    have hinner : ⟪v j, w⟫_ℂ = 0 := by rw [hw0, inner_zero_right]
    dsimp [w] at hinner
    rw [inner_sum] at hinner
    have hsum_eq : (∑ i : Fin (m + 1), ⟪v j, c i • v i⟫_ℂ) = c j * ⟪v j, v j⟫_ℂ := by
      rw [Finset.sum_eq_single j]
      · exact inner_smul_right _ _ _
      · intro i _ hij
        rw [inner_smul_right, hv_orth (Fin.val_ne_of_ne hij.symm), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum_eq] at hinner
    have hvj_inner : ⟪v j, v j⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (hstep_spec j).2.2
    exact mul_ne_zero hcj hvj_inner hinner
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have h1 := hbound ⟨w, hw_D₀⟩
  have h2 := (mem_domain_and_re_inner_le_of_proj_Ico_eq_self hB hw_proj).2 (hD₀ hw_D₀)
  nlinarith

/-- If the minimal Sturm–Liouville operator `T_min` is bounded from below, then every symmetric
extension `S` of `T_min` (`slMinOp h ≤ S`, `S.IsFormalAdjoint S`) is also bounded from below. -/
theorem hasLowerBound_of_isFormalAdjoint_extension_slMinOp {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {lam₀ : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀)
    {S : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r}
    (hTS : slMinOp h ≤ S) (hSsym : S.IsFormalAdjoint S) :
    ∃ γ : ℝ, S.HasLowerBound γ := by
  obtain ⟨B, G, hG_fd, hSB, _, hB_sa, hB_dom⟩ :=
    exists_isSelfAdjoint_extension_of_isFormalAdjoint_slMinOp h hTS hSsym
  have hTB : slMinOp h ≤ B := hTS.trans hSB
  obtain ⟨γ, hB_lb⟩ := exists_hasLowerBound_of_finiteDimensional_sup hB_sa hTB.1 hB_dom.le
    (γ := lam₀) fun u ↦ by
      have heq : B ⟨(u : SLHilbert a b r), hTB.1 u.2⟩ = slMinOp h u := (hTB.2 rfl).symm
      rw [heq]; exact hmin u
  exact ⟨γ, hB_lb.of_le hSB⟩

end DeficiencyAndSpectralLowerBound

end Papers.arxiv_2110_15913

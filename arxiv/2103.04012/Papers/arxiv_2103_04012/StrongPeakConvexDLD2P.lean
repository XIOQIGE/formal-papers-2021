module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Ju Lee, Hyung-Joon Tag, "Diameter two
   properties in some vector-valued function spaces", arXiv:2103.04012,
   https://arxiv.org/abs/2103.04012. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04012.DaugavetAndDeltaPoints
public import PaperLib.Analysis.BanachAlgebra.UniformAlgebra
public import Mathlib.Topology.DerivedSet

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Strong Peak Points and the Convex Diametral Local Diameter-Two Property

We formalize the Kim--Lee Urysohn-type peaking lemma for strong peak points of uniform algebras,
record an explicit counterexample showing that the lemma fails without norm-closedness of the
subalgebra, and prove that a vector-valued function space $A(K, X)$ over any complex Banach
space $X$ containing $A \otimes X$ satisfies the convex-$\mathrm{DLD2P}$ whenever the set of
strong peak points meets the derived set of the Shilov boundary $\partial_S A$ (strictly
generalizing the uniformly convex case). We deduce the corresponding criterion for scalar uniform
algebras and illustrate the separation between convex-$\mathrm{DLD2P}$ and $\mathrm{DLD2P}$ on
$C(\{1 / (n + 1) : n \in \mathbb{N}\} \cup \{0\})$.

## Main declarations

* `Papers.arxiv_2103_04012.urysohn_strongPeak`,
  `Papers.arxiv_2103_04012.urysohn_strongPeak_compact`: Kim--Lee Urysohn-type peaking lemmas
  for closed subalgebras of $C_b(\Omega, \mathbb{C})$ and $C(K, \mathbb{C})$.
* `Papers.arxiv_2103_04012.urysohn_strongPeak_counterexample_nonclosed`: explicit counterexample
  on the polynomial algebra of the closed unit disk showing that norm-closedness cannot be
  omitted.
* `Papers.arxiv_2103_04012.mem_strongPeakPointsCompact_restrictBoundary`,
  `Papers.arxiv_2103_04012.shilovBoundary_restrictSubalgebra_shilov_eq_univ`: preservation of
  strong peak points under boundary restriction and identification of the Shilov boundary of
  $A|_{\partial_S A}$.
* `Papers.arxiv_2103_04012.hasConvexDLD2P_of_strongPeak_inter_derived_shilov`,
  `Papers.arxiv_2103_04012.uniformAlgebra_hasConvexDLD2P_of_strongPeak_inter_derived_shilov`:
  sufficient conditions for $\mathrm{convex\text{-}DLD2P}$ in vector-valued function spaces and
  scalar uniform algebras.
* `Papers.arxiv_2103_04012.convergentSeqCompact`,
  `Papers.arxiv_2103_04012.convergentSeqSpace_hasConvexDLD2P_and_not_hasDLD2P`: example of a
  uniform algebra $C(K)$ satisfying convex-$\mathrm{DLD2P}$ while failing $\mathrm{DLD2P}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04012

open Filter Metric Set Topology
open PaperLib
open scoped BoundedContinuousFunction

/-! ### Kim--Lee Urysohn-Type Lemma and Non-Closed Counterexample -/

section UrysohnStrongPeak

/-- Kim--Lee Urysohn-type peaking lemma for a closed unital $\mathbb{C}$-subalgebra of
$\Omega \to^{\mathrm{b}} \mathbb{C}$. -/
theorem urysohn_strongPeak {Ω : Type*} [TopologicalSpace Ω]
    {A : Subalgebra ℂ (Ω →ᵇ ℂ)} (hA : IsClosed (A : Set (Ω →ᵇ ℂ)))
    {U : Set Ω} (hU : IsOpen U) {t₀ : Ω} (ht₀U : t₀ ∈ U)
    (ht₀ : FunctionAlgebra.StrongPeakPoint A t₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ φ ∈ A, ‖φ‖ = 1 ∧ φ t₀ = 1 ∧ (∀ t ∈ Uᶜ, ‖φ t‖ < ε) ∧
      (∃ r < ε, ∀ t ∈ Uᶜ, ‖φ t‖ ≤ r) ∧
      ∀ t : Ω, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 :=
  FunctionAlgebra.urysohn_strongPeak hA hU ht₀U ht₀ hε0 hε1

/-- Compact version of the Kim--Lee Urysohn-type peaking lemma for a closed unital
$\mathbb{C}$-subalgebra of $C(K, \mathbb{C})$. -/
theorem urysohn_strongPeak_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {A : Subalgebra ℂ C(K, ℂ)} (hA : IsClosed (A : Set C(K, ℂ)))
    {U : Set K} (hU : IsOpen U) {t₀ : K} (ht₀U : t₀ ∈ U)
    (ht₀ : FunctionAlgebra.StrongPeakPointCompact A t₀) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ φ ∈ A, ‖φ‖ = 1 ∧ φ t₀ = 1 ∧ (∀ t ∈ Uᶜ, ‖φ t‖ < ε) ∧
      (∃ r < ε, ∀ t ∈ Uᶜ, ‖φ t‖ ≤ r) ∧
      ∀ t : K, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 :=
  FunctionAlgebra.urysohn_strongPeak_compact hA hU ht₀U ht₀ hε0 hε1

private lemma norm_one_add_neg_mul_exp_le_one {θ t : ℝ} (ht0 : 0 ≤ t)
    (htle : t ≤ 2 * Real.cos θ) :
    ‖(1 : ℂ) + -(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  set z : ℂ := (1 : ℂ) + -(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_re : z.re = 1 - t * Real.cos θ := by
    simp only [z, hexp, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im = -(t * Real.sin θ) := by
    simp only [z, hexp, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsq : ‖z‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcalc : (1 - t * Real.cos θ) * (1 - t * Real.cos θ) +
        (-(t * Real.sin θ)) * (-(t * Real.sin θ)) =
        1 - t * (2 * Real.cos θ - t) := by
      calc (1 - t * Real.cos θ) * (1 - t * Real.cos θ) +
            (-(t * Real.sin θ)) * (-(t * Real.sin θ))
          = 1 - 2 * t * Real.cos θ + t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 - 2 * t * Real.cos θ + t ^ 2 * 1 := by rw [hcs]
        _ = 1 - t * (2 * Real.cos θ - t) := by ring
    rw [hcalc]
    have hprod : 0 ≤ t * (2 * Real.cos θ - t) := mul_nonneg ht0 (sub_nonneg.mpr htle)
    linarith
  nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]

private lemma aeval_coordClosedUnitDisk_apply (p : Polynomial ℂ)
    (z : Metric.closedBall (0 : ℂ) 1) :
    Polynomial.aeval FunctionAlgebra.coordClosedUnitDisk p z = p.eval (z : ℂ) := by
  let ev : (Metric.closedBall (0 : ℂ) 1 →ᵇ ℂ) →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f z
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hevz : ev FunctionAlgebra.coordClosedUnitDisk = (z : ℂ) :=
    FunctionAlgebra.coordClosedUnitDisk_apply z
  change ev (Polynomial.aeval FunctionAlgebra.coordClosedUnitDisk p) = p.eval (z : ℂ)
  rw [← Polynomial.aeval_algHom_apply, hevz, Polynomial.coe_aeval_eq_eval]

private lemma re_neg_one_pow_mul_exp_le_zero {k : ℕ} (hk : 1 ≤ k) {a : ℂ} (r : Polynomial ℂ)
    (hr0 : r.eval 0 = a)
    (hle : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(1 : ℂ) + (z - 1) ^ k * r.eval (z - 1)‖ ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ((-1 : ℂ) ^ k * a * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re ≤ 0 := by
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  let c : ℂ := (-1 : ℂ) ^ k * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)
  let F : ℝ → ℝ := fun t ↦
    2 * (c * r.eval (-(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re +
      t ^ k * ‖r.eval (-(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
  have hF_cont : Continuous F := by
    have hcr : Continuous fun t : ℝ ↦
        r.eval (-(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      have heq : (fun t : ℝ ↦ r.eval (-(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          fun t : ℝ ↦ ∑ i ∈ r.support,
            r.coeff i * (-(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ i :=
        funext fun t ↦ r.eval_eq_sum
      rw [heq]
      fun_prop
    fun_prop
  have hF0 : F 0 = 2 * ((-1 : ℂ) ^ k * a * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re := by
    have hk0 : k ≠ 0 := by omega
    simp only [F, zero_pow hk0, zero_mul, add_zero, Complex.ofReal_zero, neg_zero, hr0]
    have hc_eq : c * a = (-1 : ℂ) ^ k * a * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) := by
      dsimp only [c]; ring
    rw [hc_eq]
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hF_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hF_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,
      Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.cos θ)] with t ht0 htIoc
    let w : ℂ := -(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_norm : ‖(1 : ℂ) + w‖ ≤ 1 := norm_one_add_neg_mul_exp_le_one ht0.le htIoc.2
    have hpoly := hle (1 + w) hw_norm
    rw [add_sub_cancel_left] at hpoly
    set u : ℂ := w ^ k * r.eval w
    have hsq : ‖(1 : ℂ) + u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((1 : ℂ) + u)]
    have hexpand : ‖(1 : ℂ) + u‖ ^ 2 = 1 + 2 * u.re + ‖u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      ring
    have hu_le : 2 * u.re + ‖u‖ ^ 2 ≤ 0 := by linarith
    have hwk : w ^ k = (t ^ k : ℝ) • c := by
      have hw_eq : w = (t : ℂ) * ((-1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        dsimp only [w]; ring
      rw [hw_eq, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have hce : (↑k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.real_smul, Complex.ofReal_pow, hce]
    have hu_eq : u = (t ^ k : ℝ) • (c * r.eval w) := by
      dsimp only [u]
      rw [hwk, smul_mul_assoc]
    have hu_norm_sq : ‖u‖ ^ 2 = t ^ k * (t ^ k * ‖r.eval w‖ ^ 2) := by
      have hw_norm_eq : ‖w‖ = t := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      dsimp only [u]
      rw [norm_mul, norm_pow, hw_norm_eq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      ring
    have hFt : t ^ k * F t = 2 * u.re + ‖u‖ ^ 2 := by
      have hre : u.re = t ^ k * (c * r.eval w).re := by
        rw [hu_eq, Complex.real_smul, Complex.re_ofReal_mul]
      dsimp only [F]
      rw [hre, hu_norm_sq]
      ring
    have htk_pos : 0 < t ^ k := pow_pos ht0 k
    by_contra hgt
    have hpos : 0 < t ^ k * F t := mul_pos htk_pos (not_le.mp hgt)
    linarith
  have hF0_le : F 0 ≤ 0 := le_of_tendsto hF_tend hF_le
  rw [hF0] at hF0_le
  linarith

/-- Explicit counterexample showing that norm-closedness of the subalgebra cannot be omitted from
the Kim--Lee Urysohn-type peaking lemma: `1` is a strong peak point of
`FunctionAlgebra.diskPolynomialSubalgebra`, yet no polynomial `φ` satisfies the conclusion for
`U = closedBall 0 1 ∩ ball 1 (1 / 2)` and `ε = 1 / 2`. -/
theorem urysohn_strongPeak_counterexample_nonclosed :
    let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨(1 : ℂ), mem_closedBall_zero_iff.mpr (by norm_num)⟩
    let U : Set (Metric.closedBall (0 : ℂ) 1) := Subtype.val ⁻¹' Metric.ball (1 : ℂ) (1 / 2)
    FunctionAlgebra.StrongPeakPoint FunctionAlgebra.diskPolynomialSubalgebra z₀ ∧
      ¬ ∃ φ ∈ FunctionAlgebra.diskPolynomialSubalgebra,
          ‖φ‖ = 1 ∧ φ z₀ = 1 ∧ (∀ z ∈ Uᶜ, ‖φ z‖ < 1 / 2) ∧
          ∀ z, ‖φ z‖ + (1 / 2 : ℝ) * ‖1 - φ z‖ ≤ 1 := by
  intro z₀ U
  refine ⟨FunctionAlgebra.strongPeakPoint_one_diskPolynomialSubalgebra, ?_⟩
  rintro ⟨φ, hφ_mem, hφ_norm, hφ_z₀, hφ_out, hφ_ineq⟩
  obtain ⟨p, rfl⟩ := (FunctionAlgebra.mem_diskPolynomialSubalgebra_iff φ).mp hφ_mem
  have hp_val : ∀ z : Metric.closedBall (0 : ℂ) 1,
      Polynomial.aeval FunctionAlgebra.coordClosedUnitDisk p z = p.eval (z : ℂ) :=
    aeval_coordClosedUnitDisk_apply p
  have hp1 : p.eval 1 = 1 := by
    have h := hp_val z₀
    rw [hφ_z₀] at h
    simpa [z₀] using h.symm
  have hp_ne1 : p ≠ 1 := by
    intro hpeq
    let zm1 : Metric.closedBall (0 : ℂ) 1 :=
      ⟨(-1 : ℂ), mem_closedBall_zero_iff.mpr (by norm_num)⟩
    have hzm1_out : zm1 ∈ Uᶜ := by
      simp only [U, Set.mem_compl_iff, Set.mem_preimage, Metric.mem_ball, Complex.dist_eq, zm1]
      norm_num
    have hlt := hφ_out zm1 hzm1_out
    have hev : Polynomial.aeval FunctionAlgebra.coordClosedUnitDisk p zm1 = 1 := by
      rw [hp_val, hpeq, Polynomial.eval_one]
    rw [hev, norm_one] at hlt
    linarith
  let q : Polynomial ℂ := p.comp (Polynomial.X + 1) - 1
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    have hcomp : p.comp (Polynomial.X + 1) = 1 := sub_eq_zero.mp hq0
    have hcomp2 := congrArg (fun f : Polynomial ℂ ↦ f.comp (Polynomial.X - 1)) hcomp
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      sub_add_cancel, Polynomial.comp_X] at hcomp2
    exact hp_ne1 hcomp2
  have hq0 : q.eval 0 = 0 := by
    simp [q, Polynomial.eval_comp, hp1]
  let k : ℕ := q.rootMultiplicity 0
  obtain ⟨r, hqr, hnr_dvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq_ne0 0
  have hr0_ne : r.eval 0 ≠ 0 := fun hr0 ↦
    hnr_dvd (Polynomial.dvd_iff_isRoot.mpr hr0)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    have hqr' : q = (Polynomial.X - Polynomial.C 0) ^ k * r := hqr
    have hq_eq : q = r := by simpa [hkeq] using hqr'
    rw [← hq_eq] at hr0_ne
    exact hr0_ne hq0
  have hq_simp : q = Polynomial.X ^ k * r := by
    simpa [sub_zero] using hqr
  have hq_eval : ∀ z : ℂ, p.eval z = 1 + (z - 1) ^ k * r.eval (z - 1) := fun z ↦ by
    have h1 := congrArg (fun f : Polynomial ℂ ↦ f.eval (z - 1)) hq_simp
    have h2 : q.eval (z - 1) = p.eval z - 1 := by
      simp [q, Polynomial.eval_comp]
    rw [h2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h1
    linear_combination h1
  have hle_ball : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(1 : ℂ) + (z - 1) ^ k * r.eval (z - 1)‖ ≤ 1 := fun z hz ↦ by
    let z' : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.mpr hz⟩
    rw [← hq_eval z, ← hp_val z']
    exact (BoundedContinuousFunction.norm_coe_le_norm _ z').trans_eq hφ_norm
  set a : ℂ := r.eval 0
  have hre_neg : ∀ {θ : ℝ}, θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      ((-1 : ℂ) ^ k * a * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re ≤ 0 :=
    fun hθ ↦ re_neg_one_pow_mul_exp_le_zero hk_pos r rfl hle_ball hθ
  have hk_eq1 : k = 1 := by
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    have hk_real_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    let w : ℂ := (-1 : ℂ) ^ k * a
    have hw_ne0 : w ≠ 0 := mul_ne_zero (pow_ne_zero k (by norm_num)) hr0_ne
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
    let θ : ℝ := if w.arg = Real.pi then -(2 * Real.pi / (3 * (k : ℝ))) else -w.arg / (k : ℝ)
    have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      by_cases hpi : w.arg = Real.pi
      · simp only [θ, hpi, ↓reduceIte, Set.mem_Ioo]
        have h3k : (6 : ℝ) ≤ 3 * (k : ℝ) := by linarith
        have hlt : 2 * Real.pi / (3 * (k : ℝ)) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_pos]
        have hdiv_pos : 0 < 2 * Real.pi / (3 * (k : ℝ)) := by positivity
        exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      · simp only [θ, hpi, ↓reduceIte, Set.mem_Ioo]
        have harg_lt : w.arg < Real.pi := lt_of_le_of_ne w.arg_le_pi hpi
        have hneg_pi : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
        have hk_pos_real : (0 : ℝ) < k := by positivity
        constructor
        · rw [lt_div_iff₀ hk_pos_real]
          nlinarith [Real.pi_pos]
        · rw [div_lt_iff₀ hk_pos_real]
          nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos (w.arg + (k : ℝ) * θ) := by
      by_cases hpi : w.arg = Real.pi
      · have hk_nz : (k : ℝ) ≠ 0 := by positivity
        have heq : w.arg + (k : ℝ) * θ = Real.pi / 3 := by
          simp only [θ, hpi, ↓reduceIte]
          field_simp [hk_nz]
          ring
        rw [heq, Real.cos_pi_div_three]
        norm_num
      · have hk_nz : (k : ℝ) ≠ 0 := by positivity
        have heq : w.arg + (k : ℝ) * θ = 0 := by
          simp only [θ, hpi, ↓reduceIte]
          field_simp [hk_nz]
          ring
        rw [heq, Real.cos_zero]
        norm_num
    have hval_eq : (w * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re =
        ‖w‖ * Real.cos (w.arg + (k : ℝ) * θ) := by
      have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      calc (w * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re
          = ((‖w‖ : ℂ) * (Complex.exp ((w.arg : ℂ) * Complex.I) *
              Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I))).re := by
            conv_lhs => rw [hw_polar, mul_assoc]
        _ = ((‖w‖ : ℂ) * Complex.exp (((w.arg + (k : ℝ) * θ : ℝ) : ℂ) * Complex.I)).re := by
            rw [← Complex.exp_add]
            have harg : (w.arg : ℂ) * Complex.I + (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I =
                (((w.arg + (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
              push_cast
              ring
            rw [harg]
        _ = ‖w‖ * Real.cos (w.arg + (k : ℝ) * θ) := by
            rw [Complex.exp_mul_I]
            simp only [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
              Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
              Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
    have hcontra := hre_neg hθ_mem
    change (w * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)).re ≤ 0 at hcontra
    rw [hval_eq] at hcontra
    have hpos : 0 < ‖w‖ * Real.cos (w.arg + (k : ℝ) * θ) := mul_pos hw_norm_pos hcos_pos
    linarith
  have hre_ge : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      0 ≤ a.re * Real.cos θ - a.im * Real.sin θ := fun θ hθ ↦ by
    have h := hre_neg hθ
    rw [hk_eq1, Nat.cast_one, one_mul] at h
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hcalc : ((-1 : ℂ) ^ 1 * a * Complex.exp ((θ : ℂ) * Complex.I)).re =
        -(a.re * Real.cos θ - a.im * Real.sin θ) := by
      rw [hexp]
      simp only [pow_one, neg_mul, one_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    linarith
  have ha_im_le : a.im ≤ 0 := by
    have hcont : Continuous fun θ : ℝ ↦ a.re * Real.cos θ - a.im * Real.sin θ := by fun_prop
    have htend : Tendsto (fun θ : ℝ ↦ a.re * Real.cos θ - a.im * Real.sin θ)
        (𝓝[<] (Real.pi / 2)) (𝓝 (-a.im)) := by
      simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
        (hcont.tendsto (Real.pi / 2)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (Real.pi / 2)))
    have hev : ∀ᶠ θ in 𝓝[<] (Real.pi / 2), 0 ≤ a.re * Real.cos θ - a.im * Real.sin θ := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)]
        with θ hθ
      exact hre_ge θ hθ
    linarith [ge_of_tendsto htend hev]
  have ha_im_ge : 0 ≤ a.im := by
    have hcont : Continuous fun θ : ℝ ↦ a.re * Real.cos θ - a.im * Real.sin θ := by fun_prop
    have htend : Tendsto (fun θ : ℝ ↦ a.re * Real.cos θ - a.im * Real.sin θ)
        (𝓝[>] (-(Real.pi / 2))) (𝓝 a.im) := by
      simpa [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] using
        (hcont.tendsto (-(Real.pi / 2))).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (-(Real.pi / 2))))
    have hev : ∀ᶠ θ in 𝓝[>] (-(Real.pi / 2)), 0 ≤ a.re * Real.cos θ - a.im * Real.sin θ := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)]
        with θ hθ
      exact hre_ge θ hθ
    exact ge_of_tendsto htend hev
  have ha_im : a.im = 0 := le_antisymm ha_im_le ha_im_ge
  have ha_re_nonneg : 0 ≤ a.re := by
    have h0 := hre_ge 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa using h0
  have ha_re_pos : 0 < a.re := by
    refine lt_of_le_of_ne ha_re_nonneg fun h0 ↦ hr0_ne ?_
    exact Complex.ext h0.symm ha_im
  have ha_eq_real : a = (a.re : ℂ) := Complex.ext rfl ha_im
  let s : Polynomial ℂ := r.divX
  have hr_eq : ∀ w : ℂ, r.eval w = (a.re : ℂ) + w * s.eval w := fun w ↦ by
    have hdiv := Polynomial.X_mul_divX_add r
    have hev := congrArg (fun f : Polynomial ℂ ↦ f.eval w) hdiv
    have hcoeff0 : r.coeff 0 = a := Polynomial.coeff_zero_eq_eval_zero r
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hcoeff0,
      ha_eq_real] at hev
    rw [← hev, add_comm]
  let C : ℝ := ∑ i ∈ s.support, ‖s.coeff i‖ * (2 : ℝ) ^ i
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hs_bound : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖s.eval w‖ ≤ C := fun w hw ↦ by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw i) (norm_nonneg _)
  let B : ℝ := a.re / 2 + 3 * C / 2 + 1
  have hB_pos : 0 < B := by positivity
  let θ : ℝ := min (Real.pi / 2) (a.re / (8 * B))
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos ha_re_pos (by positivity))
  have hθ_le_pi2 : θ ≤ Real.pi / 2 := min_le_left _ _
  have hθ_le_B : θ ≤ a.re / (8 * B) := min_le_right _ _
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let z' : Metric.closedBall (0 : ℂ) 1 := ⟨z, mem_closedBall_zero_iff.mpr hz_norm.le⟩
  have hineq := hφ_ineq z'
  rw [hp_val z'] at hineq
  let w : ℂ := z - 1
  have hz_exp : z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [z]
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hw_re : w.re = Real.cos θ - 1 := by
    simp [w, hz_exp, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hw_im : w.im = Real.sin θ := by
    simp [w, hz_exp, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hw_le2 : ‖w‖ ≤ 2 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
      _ = 2 := by rw [hz_norm, norm_one]; norm_num
  have hw_sq_le : ‖w‖ ^ 2 ≤ θ ^ 2 := by
    have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have hsq : ‖w‖ ^ 2 = 2 * (1 - Real.cos θ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      calc (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * Real.cos θ + 1 := by ring
        _ = 1 - 2 * Real.cos θ + 1 := by rw [hcs]
        _ = 2 * (1 - Real.cos θ) := by ring
    linarith
  have hw_ge_sin : θ / 2 ≤ ‖w‖ := by
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hsin_lb : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ_pos.le hθ_le_pi2
    have hhalf_le : θ / 2 ≤ (2 / Real.pi) * θ := by
      have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith
      nlinarith
    have him_le : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (hθ_le_pi2.trans (by linarith [Real.pi_pos]))
    rw [hw_im, abs_of_nonneg hsin_nonneg] at him_le
    exact hhalf_le.trans (hsin_lb.trans him_le)
  have hp_eval_z : p.eval z = 1 + (a.re : ℂ) * w + w ^ 2 * s.eval w := by
    rw [hq_eval z, hk_eq1, pow_one]
    change 1 + w * r.eval w = _
    rw [hr_eq w]
    ring
  have hp_re_lb : 1 - (a.re / 2 + C) * θ ^ 2 ≤ (p.eval z).re := by
    have h1 : (p.eval z).re =
        1 + a.re * (Real.cos θ - 1) + (w ^ 2 * s.eval w).re := by
      rw [hp_eval_z]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hw_re]
    have hcos_lb : -(θ ^ 2 / 2) ≤ Real.cos θ - 1 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    have hrem_lb : -(C * θ ^ 2) ≤ (w ^ 2 * s.eval w).re := by
      have hnorm : ‖w ^ 2 * s.eval w‖ ≤ C * θ ^ 2 := by
        rw [norm_mul, norm_pow, mul_comm C]
        exact mul_le_mul hw_sq_le (hs_bound w hw_le2) (norm_nonneg _) (sq_nonneg θ)
      have hre_abs : -‖w ^ 2 * s.eval w‖ ≤ (w ^ 2 * s.eval w).re :=
        (abs_le.mp (Complex.abs_re_le_norm _)).1
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hcos_lb ha_re_nonneg]
  have hp_norm_lb : 1 - (a.re / 2 + C) * θ ^ 2 ≤ ‖p.eval z‖ :=
    hp_re_lb.trans (Complex.re_le_norm _)
  have h1p_norm_lb : (a.re / 2) * θ - C * θ ^ 2 ≤ ‖1 - p.eval z‖ := by
    have hsub : 1 - p.eval z = -((a.re : ℂ) * w + w ^ 2 * s.eval w) := by
      rw [hp_eval_z]; ring
    rw [hsub, norm_neg]
    have htri := norm_sub_norm_le ((a.re : ℂ) * w) (-(w ^ 2 * s.eval w))
    rw [sub_neg_eq_add, norm_neg] at htri
    have haw_lb : (a.re / 2) * θ ≤ ‖(a.re : ℂ) * w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_re_nonneg]
      nlinarith
    have hrem_ub : ‖w ^ 2 * s.eval w‖ ≤ C * θ ^ 2 := by
      rw [norm_mul, norm_pow, mul_comm C]
      exact mul_le_mul hw_sq_le (hs_bound w hw_le2) (norm_nonneg _) (sq_nonneg θ)
    linarith
  have hB_quad : B * θ ^ 2 ≤ (a.re / 8) * θ := by
    have hBθ : B * θ ≤ a.re / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hθ_le_B hB_pos.le
      have hB_nz : B ≠ 0 := hB_pos.ne'
      calc B * θ ≤ B * (a.re / (8 * B)) := h1
        _ = a.re / 8 := by field_simp [hB_nz]
    nlinarith [hθ_pos]
  have hsum_gt : 1 < ‖p.eval z‖ + (1 / 2 : ℝ) * ‖1 - p.eval z‖ := by
    have hstep : 1 + (a.re / 4) * θ - B * θ ^ 2 ≤
        ‖p.eval z‖ + (1 / 2 : ℝ) * ‖1 - p.eval z‖ := by
      dsimp only [B]
      nlinarith [sq_nonneg θ]
    have hstrict : 1 < 1 + (a.re / 4) * θ - B * θ ^ 2 := by
      nlinarith [mul_pos ha_re_pos hθ_pos]
    linarith
  linarith

end UrysohnStrongPeak

/-! ### Strong Peak Points under Boundary Restriction -/

section DerivedAndRestriction

/-- Restricting a subalgebra $A \subseteq C(K, \mathbb{C})$ to a compact subset $L \subseteq K$
preserves strong peak points lying in $L$. -/
theorem mem_strongPeakPointsCompact_restrictBoundary {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {A : Subalgebra ℂ C(K, ℂ)} {L : Set K} [CompactSpace L]
    {t₀ : K} (ht₀L : t₀ ∈ L) (ht₀ : t₀ ∈ FunctionAlgebra.strongPeakPointsCompact A) :
    ⟨t₀, ht₀L⟩ ∈
      FunctionAlgebra.strongPeakPointsCompact (FunctionAlgebra.restrictSubalgebra A L) := by
  rw [FunctionAlgebra.mem_strongPeakPointsCompact_iff, FunctionAlgebra.strongPeakPointCompact_iff]
    at ht₀ ⊢
  obtain ⟨f, hfA, hf0, hft₀, hpeak⟩ := ht₀
  let ι : C(L, K) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(L, ℂ) := f.comp ι
  have hg_mem : g ∈ FunctionAlgebra.restrictSubalgebra A L :=
    (FunctionAlgebra.mem_restrictSubalgebra_iff A L g).mpr ⟨f, hfA, rfl⟩
  have hgnorm : ‖g‖ = ‖f‖ := by
    refine le_antisymm ((ContinuousMap.norm_le g (norm_nonneg f)).mpr fun x ↦
      f.norm_coe_le_norm x.1) ?_
    calc ‖f‖ = ‖f t₀‖ := hft₀.symm
      _ = ‖g ⟨t₀, ht₀L⟩‖ := rfl
      _ ≤ ‖g‖ := g.norm_coe_le_norm ⟨t₀, ht₀L⟩
  have hg0 : g ≠ 0 := by
    intro h0
    have hfn : ‖f‖ = 0 := by rw [← hgnorm, h0, norm_zero]
    exact hf0 (norm_eq_zero.mp hfn)
  refine ⟨g, hg_mem, hg0, by change ‖f t₀‖ = ‖g‖; rw [hft₀, hgnorm], fun V hV ht₀V ↦ ?_⟩
  obtain ⟨U, hU_open, hUV⟩ := isOpen_induced_iff.mp hV
  have ht₀U : t₀ ∈ U := by
    change ⟨t₀, ht₀L⟩ ∈ Subtype.val ⁻¹' U
    rw [hUV]
    exact ht₀V
  obtain ⟨r, hrlt, hr⟩ := hpeak U hU_open ht₀U
  refine ⟨r, by rw [hgnorm]; exact hrlt, fun t htV ↦ ?_⟩
  have htU : t.1 ∈ Uᶜ := fun htU ↦ htV (by
    change t ∈ Subtype.val ⁻¹' U at htU
    rw [hUV] at htU
    exact htU)
  exact hr t.1 htU

/-- For any uniform algebra $A \subseteq C(K, \mathbb{C})$ on a nonempty compact Hausdorff space
$K$, the Shilov boundary of the restricted uniform algebra $A|_{\partial_S A}$ is the entire
space $\partial_S A$. -/
theorem shilovBoundary_restrictSubalgebra_shilov_eq_univ {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] {A : Subalgebra ℂ C(K, ℂ)}
    (hA : FunctionAlgebra.IsUniformAlgebra A) :
    @FunctionAlgebra.shilovBoundary (FunctionAlgebra.shilovBoundary A) _
      (isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact)
      (FunctionAlgebra.restrictSubalgebra A (FunctionAlgebra.shilovBoundary A)) = Set.univ := by
  let Γ := FunctionAlgebra.shilovBoundary A
  let : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  have hA_res : FunctionAlgebra.IsUniformAlgebra (FunctionAlgebra.restrictSubalgebra A Γ) :=
    FunctionAlgebra.isUniformAlgebra_restrictSubalgebra hA
      (FunctionAlgebra.isBoundary_shilovBoundary hA)
  rw [FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hA_res, Set.eq_univ_iff_forall]
  intro x
  rw [_root_.mem_closure_iff]
  intro W hW hxW
  obtain ⟨U, hU_open, hUW⟩ := isOpen_induced_iff.mp hW
  have hxU : x.1 ∈ U := by
    change x ∈ Subtype.val ⁻¹' U
    rw [hUW]
    exact hxW
  have hx_cl : x.1 ∈ closure (FunctionAlgebra.choquetBoundary A) :=
    (FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hA) ▸ x.2
  obtain ⟨y, hyU, hy_choq⟩ := _root_.mem_closure_iff.mp hx_cl U hU_open hxU
  have hyΓ : y ∈ Γ := by
    rw [show Γ = closure (FunctionAlgebra.choquetBoundary A) from
      FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hA]
    exact subset_closure hy_choq
  have hy_sb : FunctionAlgebra.StrongBoundaryPoint A y :=
    (FunctionAlgebra.mem_choquetBoundary_iff_strongBoundaryPoint hA).mp hy_choq
  have hy_res_sb :
      FunctionAlgebra.StrongBoundaryPoint (FunctionAlgebra.restrictSubalgebra A Γ) ⟨y, hyΓ⟩ := by
    rw [FunctionAlgebra.strongBoundaryPoint_iff] at hy_sb ⊢
    intro V hV hyV
    obtain ⟨U', hU'_open, hU'V⟩ := isOpen_induced_iff.mp hV
    have hyU' : y ∈ U' := by
      change (⟨y, hyΓ⟩ : Γ) ∈ Subtype.val ⁻¹' U'
      rw [hU'V]
      exact hyV
    obtain ⟨f, hfA, hfy, hfnorm, r, hrlt, hr⟩ := hy_sb U' hU'_open hyU'
    let g : C(Γ, ℂ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
    have hgnorm : ‖g‖ = 1 := by
      refine le_antisymm ((ContinuousMap.norm_le g zero_le_one).mpr fun t ↦
        (f.norm_coe_le_norm t.1).trans_eq hfnorm) ?_
      calc (1 : ℝ) = ‖f y‖ := by rw [hfy, norm_one]
        _ = ‖g ⟨y, hyΓ⟩‖ := rfl
        _ ≤ ‖g‖ := g.norm_coe_le_norm ⟨y, hyΓ⟩
    exact ⟨g, (FunctionAlgebra.mem_restrictSubalgebra_iff A Γ g).mpr ⟨f, hfA, rfl⟩, hfy, hgnorm, r,
      hrlt, fun t htV ↦ hr t.1 fun htU' ↦ htV (by
        change t ∈ Subtype.val ⁻¹' U' at htU'
        rw [hU'V] at htU'
        exact htU')⟩
  have hy_res_choq : ⟨y, hyΓ⟩ ∈
      FunctionAlgebra.choquetBoundary (FunctionAlgebra.restrictSubalgebra A Γ) :=
    (FunctionAlgebra.mem_choquetBoundary_iff_strongBoundaryPoint hA_res).mpr hy_res_sb
  have hyW : (⟨y, hyΓ⟩ : Γ) ∈ W := by
    rw [← hUW]
    exact hyU
  exact ⟨⟨y, hyΓ⟩, hyW, hy_res_choq⟩

end DerivedAndRestriction

/-! ### Convex-$\mathrm{DLD2P}$ under $\rho(A) \cap \Gamma' \neq \emptyset$ -/

section ConvexDLD2P

private def restrictScalarsLIE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    RestrictScalars ℝ ℂ E ≃ₗᵢ[ℝ] RestrictScalars ℝ ℂ F :=
  { ((RestrictScalars.addEquiv ℝ ℂ E).trans e.toLinearEquiv.toAddEquiv).trans
      (RestrictScalars.addEquiv ℝ ℂ F).symm with
    map_smul' := fun r x ↦ by
      apply (RestrictScalars.addEquiv ℝ ℂ F).injective
      change e ((r : ℂ) • RestrictScalars.addEquiv ℝ ℂ E x) =
        (r : ℂ) • e (RestrictScalars.addEquiv ℝ ℂ E x)
      exact e.map_smul (r : ℂ) _
    norm_map' := fun x ↦ e.norm_map _ }

private lemma norm_deltaPair_eq_one {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    {f : S} (hf1 : ‖f‖ = 1) {t₀ : K}
    {φ : C(K, ℂ)} (hφt₀ : φ t₀ = 1) {ε : ℝ} (hε1 : ε < 1)
    (hφineq : ∀ t ∈ FunctionAlgebra.shilovBoundary A, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1)
    {u : X} (hu : ‖u‖ = 1) (g : S)
    (hg_eq : ∀ t : K,
      g.1 t = ((1 - ε : ℝ) : ℂ) • ((1 - φ t) • f.1 t) + φ t • u) :
    ‖g‖ = 1 ∧ ‖g.1 t₀‖ = 1 := by
  have : Nonempty K := ⟨t₀⟩
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  have hg_t₀ : ‖g.1 t₀‖ = 1 := by
    rw [hg_eq t₀, hφt₀, sub_self, zero_smul, smul_zero, zero_add, one_smul, hu]
  have hg_norm : ‖g‖ = 1 := by
    refine le_antisymm ?_ ?_
    · change ‖g.1‖ ≤ 1
      rw [← norm_restrict_eq_of_isBoundary hS (FunctionAlgebra.isClosed_shilovBoundary A)
        (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra) g.2]
      refine (CompatibleContinuousMap.norm_le_iff zero_le_one).mpr fun t ↦ ?_
      rw [CompatibleContinuousMap.restrict_apply, hg_eq t.1]
      have htri := norm_add_le (((1 - ε : ℝ) : ℂ) • ((1 - φ t.1) • f.1 t.1)) (φ t.1 • u)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hε1.le),
        norm_smul, norm_smul, hu, mul_one] at htri
      have hft_le : ‖f.1 t.1‖ ≤ 1 := (f.1.norm_apply_le_norm t.1).trans_eq hf1
      have h1 : (1 - ε) * (‖1 - φ t.1‖ * ‖f.1 t.1‖) ≤ (1 - ε) * ‖1 - φ t.1‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hft_le)
          (sub_nonneg.mpr hε1.le)
      linarith [hφineq t.1 t.2]
    · calc (1 : ℝ) = ‖g.1 t₀‖ := hg_t₀.symm
        _ ≤ ‖g.1‖ := g.1.norm_apply_le_norm t₀
  exact ⟨hg_norm, hg_t₀⟩

/-- **Main sufficient condition for $\mathrm{convex\text{-}DLD2P}$**: if $A(K, X)$ is an
$X$-valued function space over a uniform algebra $A \subseteq C(K, \mathbb{C})$ with complex
normed target $X$ such that $A \otimes X \subseteq A(K, X)$ and
$\rho(A) \cap (\partial_S A)' \neq \emptyset$, then $A(K, X)$ has the
$\mathrm{convex\text{-}DLD2P}$ (strictly generalizing the uniformly convex case). -/
theorem hasConvexDLD2P_of_strongPeak_inter_derived_shilov {K X : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : Submodule ℂ (CompatibleContinuousMap K (normTopology X) (isCompatibleDualPair_norm X))}
    {A : Subalgebra ℂ C(K, ℂ)} (hS : IsVectorFunctionSpace S A)
    (hTen : ContainsTensorProduct S A)
    (hinter : (FunctionAlgebra.strongPeakPointsCompact A ∩
      derivedSet (FunctionAlgebra.shilovBoundary A)).Nonempty) :
    NormedSpace.HasConvexDLD2P (RestrictScalars ℝ ℂ S) := by
  classical
  obtain ⟨t₀, ht₀_peak, ht₀_der⟩ := hinter
  have ht₀Γ : t₀ ∈ FunctionAlgebra.shilovBoundary A :=
    (isClosed_iff_derivedSet_subset _).mp (FunctionAlgebra.isClosed_shilovBoundary A) ht₀_der
  have ht₀_lim : ¬ IsOpen ({⟨t₀, ht₀Γ⟩} : Set (FunctionAlgebra.shilovBoundary A)) :=
    (not_isOpen_singleton_subtype_iff_accPt ⟨t₀, ht₀Γ⟩).mpr (mem_derivedSet.mp ht₀_der)
  have : Nonempty K := ⟨t₀⟩
  let Γ := FunctionAlgebra.shilovBoundary A
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.mp (FunctionAlgebra.isClosed_shilovBoundary A).isCompact
  have hA_res : FunctionAlgebra.IsUniformAlgebra (FunctionAlgebra.restrictSubalgebra A Γ) :=
    FunctionAlgebra.isUniformAlgebra_restrictSubalgebra hS.isUniformAlgebra
      (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra)
  have ht₀_res_peak :
      FunctionAlgebra.StrongPeakPointCompact (FunctionAlgebra.restrictSubalgebra A Γ)
        ⟨t₀, ht₀Γ⟩ :=
    (FunctionAlgebra.mem_strongPeakPointsCompact_iff _ _).mp
      (mem_strongPeakPointsCompact_restrictBoundary ht₀Γ ht₀_peak)
  let eA := FunctionAlgebra.restrictBoundaryLinearIsometryEquiv A
    (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra)
  have hv₀_ex : ∃ v₀ : X, ‖v₀‖ = 1 := by
    have h1_base : (1 : C(K, ℂ)) ∈ baseAlgebraSet S := by
      rw [← hS.baseAlgebra]
      exact A.one_mem
    obtain ⟨g₀, _, yStar, hyStar⟩ := (mem_baseAlgebraSet_iff S 1).mp h1_base
    have hne : g₀ t₀ ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun φ : C(K, ℂ) ↦ φ t₀) hyStar
      rw [CompatibleContinuousMap.postcompDual_apply, h0, map_zero, ContinuousMap.one_apply]
        at hval
      exact zero_ne_one hval
    have hpos : 0 < ‖g₀ t₀‖ := norm_pos_iff.mpr hne
    refine ⟨(‖g₀ t₀‖⁻¹ : ℝ) • g₀ t₀, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  let Δ : Set (RestrictScalars ℝ ℂ S) := { x | NormedSpace.IsDeltaPoint x }
  let C : Set (RestrictScalars ℝ ℂ S) := closure (convexHull ℝ Δ)
  have hsphere : Metric.sphere (0 : RestrictScalars ℝ ℂ S) 1 ⊆ C := by
    intro f hf_sphere
    let fS : S := RestrictScalars.addEquiv ℝ ℂ S f
    have hf1 : ‖fS‖ = 1 := mem_sphere_zero_iff_norm.mp hf_sphere
    rw [Metric.mem_closure_iff]
    intro η hη
    let ε : ℝ := min (η / 5) (1 / 2)
    have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
    have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h4ε : 4 * ε < η := by
      have hle : ε ≤ η / 5 := min_le_left _ _
      linarith
    let V : Set Γ := { t : Γ | ‖fS.1 t.1 - fS.1 t₀‖ < ε }
    have hV_open : IsOpen V := by
      have hcont : Continuous fun t : Γ ↦ ‖fS.1 t.1 - fS.1 t₀‖ :=
        continuous_norm.comp ((fS.1.continuous.comp continuous_subtype_val).sub continuous_const)
      exact isOpen_lt hcont continuous_const
    have ht₀V : ⟨t₀, ht₀Γ⟩ ∈ V := by simp [V, hε0]
    obtain ⟨ψ, hψ_mem, hψ_norm, hψ_t₀, hψ_out, _, hψ_ineq⟩ :=
      urysohn_strongPeak_compact hA_res.isClosed hV_open ht₀V ht₀_res_peak hε0 hε1
    let φA : A := eA.symm ⟨ψ, hψ_mem⟩
    let φ : C(K, ℂ) := φA.1
    have hφA : φ ∈ A := φA.2
    have hφ_res : ∀ t : Γ, φ t.1 = ψ t := fun t ↦
      FunctionAlgebra.restrictBoundaryLinearIsometryEquiv_symm_apply A
        (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra) ⟨ψ, hψ_mem⟩ t
    have hφt₀ : φ t₀ = 1 := (hφ_res ⟨t₀, ht₀Γ⟩).trans hψ_t₀
    have hφ_norm_Γ : ∀ t : Γ, ‖φ t.1‖ ≤ 1 := fun t ↦ by
      rw [hφ_res t]
      exact (ψ.norm_coe_le_norm t).trans_eq hψ_norm
    have hφ_ineq_Γ : ∀ t ∈ Γ, ‖φ t‖ + (1 - ε) * ‖1 - φ t‖ ≤ 1 := fun t ht ↦ by
      simpa [hφ_res ⟨t, ht⟩] using hψ_ineq ⟨t, ht⟩
    let x₀ : X := if fS.1 t₀ ≠ 0 then (‖fS.1 t₀‖⁻¹ : ℂ) • fS.1 t₀ else v₀
    have hx₀_norm : ‖x₀‖ = 1 := by
      by_cases h0 : fS.1 t₀ = 0
      · simp [x₀, h0, hv₀]
      · have hpos : 0 < ‖fS.1 t₀‖ := norm_pos_iff.mpr h0
        simp only [x₀, ne_eq, h0, not_false_eq_true, ↓reduceIte, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    let baseTerm : S :=
      ⟨((1 - ε : ℝ) : ℂ) • CompatibleContinuousMap.pointwiseSMul (1 - φ) fS.1,
        S.smul_mem _ (hS.smul_mem (A.sub_mem A.one_mem hφA) fS.2)⟩
    let tensorTerm : S :=
      ⟨CompatibleContinuousMap.tensorMap (isCompatibleDualPair_norm X) φ x₀,
        hTen.tensorMap_mem hφA x₀⟩
    let f₁S : S := baseTerm + tensorTerm
    let f₂S : S := baseTerm - tensorTerm
    have hf₁_eq : ∀ t : K,
        f₁S.1 t = ((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t) + φ t • x₀ := fun t ↦ by
      simp [f₁S, baseTerm, tensorTerm]
    have hf₂_eq : ∀ t : K,
        f₂S.1 t = ((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t) + φ t • (-x₀) := fun t ↦ by
      simp [f₂S, baseTerm, tensorTerm, sub_eq_add_neg]
    have ⟨hf₁_norm, hf₁_t₀⟩ :=
      norm_deltaPair_eq_one hS hf1 hφt₀ hε1 hφ_ineq_Γ hx₀_norm f₁S hf₁_eq
    have ⟨hf₂_norm, hf₂_t₀⟩ :=
      norm_deltaPair_eq_one hS hf1 hφt₀ hε1 hφ_ineq_Γ
        (by simpa [norm_neg] using hx₀_norm) f₂S hf₂_eq
    have hf₁_delta : ((RestrictScalars.addEquiv ℝ ℂ S).symm f₁S) ∈ Δ :=
      (isDaugavetPoint_of_norm_attained_limit hS hTen hf₁_norm ht₀Γ ht₀_lim
        (hf₁_t₀.trans hf₁_norm.symm)).isDeltaPoint
    have hf₂_delta : ((RestrictScalars.addEquiv ℝ ℂ S).symm f₂S) ∈ Δ :=
      (isDaugavetPoint_of_norm_attained_limit hS hTen hf₂_norm ht₀Γ ht₀_lim
        (hf₂_t₀.trans hf₂_norm.symm)).isDeltaPoint
    let lam : ℝ := (1 + ‖fS.1 t₀‖) / 2
    have hft₀_le1 : ‖fS.1 t₀‖ ≤ 1 := (fS.1.norm_apply_le_norm t₀).trans_eq hf1
    have hlam0 : 0 ≤ lam := by positivity
    have h1lam0 : 0 ≤ 1 - lam := by dsimp only [lam]; linarith
    let g : RestrictScalars ℝ ℂ S :=
      lam • (RestrictScalars.addEquiv ℝ ℂ S).symm f₁S +
        (1 - lam) • (RestrictScalars.addEquiv ℝ ℂ S).symm f₂S
    have hg_mem : g ∈ convexHull ℝ Δ :=
      convex_convexHull ℝ Δ (subset_convexHull ℝ Δ hf₁_delta)
        (subset_convexHull ℝ Δ hf₂_delta) hlam0 h1lam0 (by ring)
    let gS : S := RestrictScalars.addEquiv ℝ ℂ S g
    have hgS_eq : gS = ((lam : ℂ) • f₁S + ((1 - lam : ℝ) : ℂ) • f₂S) := by
      change RestrictScalars.addEquiv ℝ ℂ S
        (lam • (RestrictScalars.addEquiv ℝ ℂ S).symm f₁S +
          (1 - lam) • (RestrictScalars.addEquiv ℝ ℂ S).symm f₂S) = _
      rw [map_add, RestrictScalars.addEquiv_map_smul, RestrictScalars.addEquiv_map_smul,
        AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      rfl
    have hgS_pt : ∀ t : K,
        gS.1 t = ((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t) + φ t • fS.1 t₀ := fun t ↦ by
      rw [hgS_eq, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
        CompatibleContinuousMap.add_apply, CompatibleContinuousMap.smul_apply,
        CompatibleContinuousMap.smul_apply, hf₁_eq t, hf₂_eq t]
      have hlam_sum : (lam : ℂ) + ((1 - lam : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_add]; norm_num
      have hlam_diff : ((lam : ℂ) - ((1 - lam : ℝ) : ℂ)) • x₀ = fS.1 t₀ := by
        have hcoef : (lam : ℂ) - ((1 - lam : ℝ) : ℂ) = (‖fS.1 t₀‖ : ℂ) := by
          dsimp only [lam]; push_cast; ring
        rw [hcoef]
        by_cases h0 : fS.1 t₀ = 0
        · simp [h0]
        · have hne : (‖fS.1 t₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
          simp only [x₀, ne_eq, h0, not_false_eq_true, ↓reduceIte, smul_smul]
          rw [mul_inv_cancel₀ hne, one_smul]
      calc (lam : ℂ) • (((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t) + φ t • x₀) +
            ((1 - lam : ℝ) : ℂ) • (((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t) + φ t • (-x₀))
          = ((lam : ℂ) + ((1 - lam : ℝ) : ℂ)) •
              (((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t)) +
              φ t • (((lam : ℂ) - ((1 - lam : ℝ) : ℂ)) • x₀) := by module
        _ = ((1 - ε : ℝ) : ℂ) • ((1 - φ t) • fS.1 t) + φ t • fS.1 t₀ := by
            rw [hlam_sum, one_smul, hlam_diff]
    have hdiff_bound : ‖gS - fS‖ ≤ 4 * ε := by
      change ‖(gS - fS).1‖ ≤ 4 * ε
      rw [← norm_restrict_eq_of_isBoundary hS (FunctionAlgebra.isClosed_shilovBoundary A)
        (FunctionAlgebra.isBoundary_shilovBoundary hS.isUniformAlgebra) (gS - fS).2]
      refine (CompatibleContinuousMap.norm_le_iff (by positivity)).mpr fun t ↦ ?_
      rw [CompatibleContinuousMap.restrict_apply, Submodule.coe_sub,
        CompatibleContinuousMap.sub_apply, hgS_pt t.1]
      have hdecomp : ((1 - ε : ℝ) : ℂ) • ((1 - φ t.1) • fS.1 t.1) + φ t.1 • fS.1 t₀ - fS.1 t.1 =
          ((1 - ε : ℝ) : ℂ) • (φ t.1 • (fS.1 t₀ - fS.1 t.1)) +
            (ε : ℂ) • (φ t.1 • fS.1 t₀ - fS.1 t.1) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        module
      rw [hdecomp]
      have htri1 := norm_add_le
        (((1 - ε : ℝ) : ℂ) • (φ t.1 • (fS.1 t₀ - fS.1 t.1)))
        ((ε : ℂ) • (φ t.1 • fS.1 t₀ - fS.1 t.1))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hε1.le), norm_smul,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le] at htri1
      have htail : ‖φ t.1 • fS.1 t₀ - fS.1 t.1‖ ≤ 2 := by
        have htri2 := norm_sub_le (φ t.1 • fS.1 t₀) (fS.1 t.1)
        rw [norm_smul] at htri2
        have h1 : ‖φ t.1‖ * ‖fS.1 t₀‖ ≤ 1 := by
          simpa [one_mul] using mul_le_mul (hφ_norm_Γ t) hft₀_le1 (norm_nonneg _) zero_le_one
        have h2 : ‖fS.1 t.1‖ ≤ 1 := (fS.1.norm_apply_le_norm t.1).trans_eq hf1
        linarith
      have hhead : (1 - ε) * (‖φ t.1‖ * ‖fS.1 t₀ - fS.1 t.1‖) ≤ 2 * ε := by
        by_cases htV : t ∈ V
        · have hdiff_lt : ‖fS.1 t₀ - fS.1 t.1‖ < ε := by
            rw [norm_sub_rev]
            exact htV
          have hmul1 : ‖φ t.1‖ * ‖fS.1 t₀ - fS.1 t.1‖ ≤ ε := by
            calc ‖φ t.1‖ * ‖fS.1 t₀ - fS.1 t.1‖ ≤ 1 * ε :=
                  mul_le_mul (hφ_norm_Γ t) hdiff_lt.le (norm_nonneg _) zero_le_one
              _ = ε := one_mul ε
          nlinarith
        · have hφ_lt : ‖φ t.1‖ < ε := by
            rw [hφ_res t]
            exact hψ_out t htV
          have hdiff_le2 : ‖fS.1 t₀ - fS.1 t.1‖ ≤ 2 := by
            have htri3 := norm_sub_le (fS.1 t₀) (fS.1 t.1)
            have h2 : ‖fS.1 t.1‖ ≤ 1 := (fS.1.norm_apply_le_norm t.1).trans_eq hf1
            linarith
          have hmul2 : ‖φ t.1‖ * ‖fS.1 t₀ - fS.1 t.1‖ ≤ 2 * ε := by
            calc ‖φ t.1‖ * ‖fS.1 t₀ - fS.1 t.1‖ ≤ ε * 2 :=
                  mul_le_mul hφ_lt.le hdiff_le2 (norm_nonneg _) hε0.le
              _ = 2 * ε := mul_comm ε 2
          nlinarith
      nlinarith
    refine ⟨g, hg_mem, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hdiff_bound.trans_lt h4ε
  rw [NormedSpace.hasConvexDLD2P_iff]
  intro x hx
  have hx_le1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ Δ).closure
  let u₀ : RestrictScalars ℝ ℂ S :=
    (RestrictScalars.addEquiv ℝ ℂ S).symm
      ⟨CompatibleContinuousMap.const K (isCompatibleDualPair_norm X) v₀,
        hTen.const_mem v₀⟩
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖CompatibleContinuousMap.const K (isCompatibleDualPair_norm X) v₀‖ = 1
    refine le_antisymm
      ((CompatibleContinuousMap.norm_le_iff zero_le_one).mpr fun t ↦ by simp [hv₀]) ?_
    calc (1 : ℝ) = ‖(CompatibleContinuousMap.const K (isCompatibleDualPair_norm X) v₀) t₀‖ := by
          simp [hv₀]
      _ ≤ ‖CompatibleContinuousMap.const K (isCompatibleDualPair_norm X) v₀‖ :=
          (CompatibleContinuousMap.const K (isCompatibleDualPair_norm X) v₀).norm_apply_le_norm t₀
  have hu₀_mem : u₀ ∈ C := hsphere (mem_sphere_zero_iff_norm.mpr hu₀_norm)
  have hnu₀_mem : -u₀ ∈ C := hsphere (mem_sphere_zero_iff_norm.mpr (by simpa using hu₀_norm))
  have h0_mem : (0 : RestrictScalars ℝ ℂ S) ∈ C := by
    have hcomb := hC_conv hu₀_mem hnu₀_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_neg, add_neg_cancel] using hcomb
  by_cases hx0 : x = 0
  · subst hx0; exact h0_mem
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : RestrictScalars ℝ ℂ S := (‖x‖⁻¹ : ℝ) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hu_mem : u ∈ C := hsphere (mem_sphere_zero_iff_norm.mpr hu_norm)
    have hcomb := hC_conv h0_mem hu_mem (sub_nonneg.mpr hx_le1) hx_pos.le (by ring)
    have hx_eq : (1 - ‖x‖) • (0 : RestrictScalars ℝ ℂ S) + ‖x‖ • u = x := by
      rw [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    rwa [hx_eq] at hcomb

/-- **Corollary**: any uniform algebra $A \subseteq C(K, \mathbb{C})$ on a compact Hausdorff
space $K$ satisfying $\rho(A) \cap (\partial_S A)' \neq \emptyset$ has the
$\mathrm{convex\text{-}DLD2P}$. -/
theorem uniformAlgebra_hasConvexDLD2P_of_strongPeak_inter_derived_shilov {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] {A : Subalgebra ℂ C(K, ℂ)}
    (hA : FunctionAlgebra.IsUniformAlgebra A)
    (hinter : (FunctionAlgebra.strongPeakPointsCompact A ∩
      derivedSet (FunctionAlgebra.shilovBoundary A)).Nonempty) :
    NormedSpace.HasConvexDLD2P (RestrictScalars ℝ ℂ A) := by
  let e : RestrictScalars ℝ ℂ A ≃ₗᵢ[ℝ]
      RestrictScalars ℝ ℂ (scalarVectorFunctionSpace A) :=
    restrictScalarsLIE (scalarVectorFunctionSpaceEquiv A)
  rw [PaperLib.LinearIsometryEquiv.hasConvexDLD2P_iff e]
  exact hasConvexDLD2P_of_strongPeak_inter_derived_shilov
    (isVectorFunctionSpace_scalarVectorFunctionSpace hA)
    (containsTensorProduct_scalarVectorFunctionSpace A) hinter

end ConvexDLD2P

/-! ### Separating Example $C(\{1 / (n + 1) : n \in \mathbb{N}\} \cup \{0\})$ -/

section ConvergentSequenceExample

/-- The compact subset $\{1 / (n + 1) : n \in \mathbb{N}\} \cup \{0\} \subseteq \mathbb{R}$. -/
def convergentSeqCompact : Set ℝ :=
  Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∪ {0}

/-- Definitional formula for `convergentSeqCompact`. -/
theorem convergentSeqCompact_def :
    convergentSeqCompact = Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∪ {0} := by
  rfl

/-- Membership characterization for `convergentSeqCompact`. -/
@[simp, grind =]
theorem mem_convergentSeqCompact_iff (x : ℝ) :
    x ∈ convergentSeqCompact ↔ (∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) = x) ∨ x = 0 :=
  Iff.rfl

/-- The set `convergentSeqCompact` is closed and bounded in $\mathbb{R}$, hence compact. -/
theorem isCompact_convergentSeqCompact : IsCompact convergentSeqCompact := by
  have hsub : convergentSeqCompact ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases (mem_convergentSeqCompact_iff x).mp hx with ⟨n, rfl⟩ | rfl
    · refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    · exact ⟨le_rfl, zero_le_one⟩
  have hclosed : IsClosed convergentSeqCompact := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    rw [Set.mem_compl_iff] at hx
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · refine ⟨Set.Iio 0, fun y hy hmem ↦ ?_, isOpen_Iio, hx0⟩
      linarith [(hsub hmem).1, Set.mem_Iio.mp hy]
    · exact False.elim (hx ((mem_convergentSeqCompact_iff 0).mpr (Or.inr rfl)))
    · by_cases hx1 : 1 < x
      · refine ⟨Set.Ioi 1, fun y hy hmem ↦ ?_, isOpen_Ioi, hx1⟩
        linarith [(hsub hmem).2, Set.mem_Ioi.mp hy]
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx0
        let finSet : Set ℝ :=
          (Finset.image (fun n : Fin N ↦ (1 : ℝ) / ((n : ℝ) + 1)) Finset.univ : Finset ℝ)
        let U : Set ℝ := Set.Ioi ((1 : ℝ) / ((N : ℝ) + 1)) \ finSet
        have hU_open : IsOpen U := isOpen_Ioi.sdiff (Finset.finite_toSet _).isClosed
        have hxU : x ∈ U := by
          refine ⟨by simpa [Set.mem_Ioi] using hN, fun hxfin ↦ hx ?_⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hxfin) with ⟨n, _, rfl⟩
          exact (mem_convergentSeqCompact_iff _).mpr (Or.inl ⟨n, rfl⟩)
        refine ⟨U, fun y hy hmem ↦ ?_, hU_open, hxU⟩
        rcases (mem_convergentSeqCompact_iff y).mp hmem with ⟨n, rfl⟩ | rfl
        · by_cases hn : n < N
          · exact hy.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩))
          · have hnN : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              have hleN : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_of_not_gt hn)
              linarith
            have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hnN
            linarith [Set.mem_Ioi.mp hy.1]
        · linarith [Set.mem_Ioi.mp hy.1, (by positivity : (0 : ℝ) < (1 : ℝ) / ((N : ℝ) + 1))]
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

scoped instance instCompactSpaceConvergentSeqCompact : CompactSpace convergentSeqCompact :=
  isCompact_iff_compactSpace.mp isCompact_convergentSeqCompact

private lemma isUniformAlgebra_top_convergentSeqCompact :
    FunctionAlgebra.IsUniformAlgebra (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)) := by
  rw [FunctionAlgebra.isUniformAlgebra_iff]
  refine ⟨isClosed_univ, fun x y hxy ↦ ?_⟩
  let coord : C(convergentSeqCompact, ℂ) :=
    ⟨fun t ↦ ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
  refine ⟨coord, ⟨coord, trivial, rfl⟩, ?_⟩
  simp [coord, Subtype.coe_ne_coe.mpr hxy]

/-- Every point of `convergentSeqCompact` is a strong peak point of
$C(\mathrm{convergentSeqCompact}, \mathbb{C})$. -/
theorem strongPeakPointsCompact_top_convergentSeqCompact :
    FunctionAlgebra.strongPeakPointsCompact (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)) =
      Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro t₀
  rw [FunctionAlgebra.mem_strongPeakPointsCompact_iff, FunctionAlgebra.strongPeakPointCompact_iff]
  have hdist_le1 : ∀ s t : convergentSeqCompact, dist s t ≤ 1 := fun s t ↦ by
    have hs : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rcases (mem_convergentSeqCompact_iff s).mp s.2 with ⟨n, hn⟩ | h0
      · rw [← hn]
        exact ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
          (by positivity)⟩
      · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rcases (mem_convergentSeqCompact_iff t).mp t.2 with ⟨n, hn⟩ | h0
      · rw [← hn]
        exact ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
          (by positivity)⟩
      · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  let f : C(convergentSeqCompact, ℂ) :=
    { toFun := fun t ↦ ((1 - dist t t₀ / 2 : ℝ) : ℂ)
      continuous_toFun := by fun_prop }
  have hfnorm_pt : ∀ t : convergentSeqCompact, ‖f t‖ = 1 - dist t t₀ / 2 := fun t ↦ by
    have hd : dist t t₀ ≤ 1 := hdist_le1 t t₀
    change ‖((1 - dist t t₀ / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hft₀ : f t₀ = 1 := by
    change ((1 - dist t₀ t₀ / 2 : ℝ) : ℂ) = 1
    simp
  have hfnorm : ‖f‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le f zero_le_one).mpr fun t ↦ ?_) ?_
    · rw [hfnorm_pt t]
      linarith [dist_nonneg (x := t) (y := t₀)]
    · calc (1 : ℝ) = ‖f t₀‖ := by rw [hft₀, norm_one]
        _ ≤ ‖f‖ := f.norm_coe_le_norm t₀
  have hf0 : f ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h t₀
    rw [hft₀, ContinuousMap.zero_apply] at h1
    exact one_ne_zero h1
  refine ⟨f, trivial, hf0, by rw [hft₀, norm_one, hfnorm], fun U hU ht₀U ↦ ?_⟩
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀U
  let δ₁ : ℝ := min δ 1
  have hδ₁pos : 0 < δ₁ := lt_min hδpos zero_lt_one
  refine ⟨1 - δ₁ / 2, by rw [hfnorm]; linarith, fun t htU ↦ ?_⟩
  have hdist : δ₁ ≤ dist t t₀ :=
    (min_le_left δ 1).trans (le_of_not_gt fun hlt ↦ htU (hball hlt))
  rw [hfnorm_pt t]
  linarith

/-- The Shilov boundary of $C(\mathrm{convergentSeqCompact}, \mathbb{C})$ is the entire space. -/
theorem shilovBoundary_top_convergentSeqCompact :
    FunctionAlgebra.shilovBoundary (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)) = Set.univ := by
  have hA := isUniformAlgebra_top_convergentSeqCompact
  rw [FunctionAlgebra.shilovBoundary_eq_closure_choquetBoundary hA, Set.eq_univ_iff_forall]
  intro t₀
  refine subset_closure ?_
  rw [FunctionAlgebra.mem_choquetBoundary_iff_strongBoundaryPoint hA]
  refine FunctionAlgebra.StrongPeakPointCompact.strongBoundaryPoint ?_
  rw [← FunctionAlgebra.mem_strongPeakPointsCompact_iff,
    strongPeakPointsCompact_top_convergentSeqCompact]
  exact Set.mem_univ t₀

/-- The limit point `0` lies in the derived set of `Set.univ` in `convergentSeqCompact`. -/
theorem zero_mem_derivedSet_univ_convergentSeqCompact :
    (⟨0, (mem_convergentSeqCompact_iff 0).mpr (Or.inr rfl)⟩ : convergentSeqCompact) ∈
      derivedSet (Set.univ : Set convergentSeqCompact) := by
  let z₀ : convergentSeqCompact := ⟨0, (mem_convergentSeqCompact_iff 0).mpr (Or.inr rfl)⟩
  rw [mem_derivedSet, ← not_isOpen_singleton_subtype_iff_accPt ⟨z₀, Set.mem_univ z₀⟩]
  intro hopen
  let ι : convergentSeqCompact → ↥(Set.univ : Set convergentSeqCompact) :=
    fun t ↦ ⟨t, Set.mem_univ t⟩
  have hι_cont : Continuous ι := continuous_id.subtype_mk (fun _ ↦ Set.mem_univ _)
  have hpre :
      (ι ⁻¹' ({⟨z₀, Set.mem_univ z₀⟩} : Set ↥(Set.univ : Set convergentSeqCompact))) =
        ({z₀} : Set convergentSeqCompact) := by
    ext t
    simp [ι]
  have hopen_sub : IsOpen ({z₀} : Set convergentSeqCompact) := by
    rw [← hpre]
    exact hopen.preimage hι_cont
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_sub z₀ rfl
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  let zₙ : convergentSeqCompact :=
    ⟨(1 : ℝ) / ((n : ℝ) + 1), (mem_convergentSeqCompact_iff _).mpr (Or.inl ⟨n, rfl⟩)⟩
  have hzₙ_ball : zₙ ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1))]
    exact hn
  have heq := Set.mem_singleton_iff.mp (hball hzₙ_ball)
  have h0 : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Subtype.val heq
  exact (by positivity : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1)).ne' h0

/-- The Banach space $C(\mathrm{convergentSeqCompact}, \mathbb{C})$ satisfies
$\mathrm{convex\text{-}DLD2P}$ while failing $\mathrm{DLD2P}$. -/
theorem convergentSeqSpace_hasConvexDLD2P_and_not_hasDLD2P :
    NormedSpace.HasConvexDLD2P (RestrictScalars ℝ ℂ C(convergentSeqCompact, ℂ)) ∧
      ¬ NormedSpace.HasDLD2P (RestrictScalars ℝ ℂ C(convergentSeqCompact, ℂ)) := by
  let topEquiv : (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)) ≃ₗᵢ[ℂ]
      C(convergentSeqCompact, ℂ) :=
    { toFun := Subtype.val
      invFun := fun f ↦ ⟨f, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let e : RestrictScalars ℝ ℂ (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)) ≃ₗᵢ[ℝ]
      RestrictScalars ℝ ℂ C(convergentSeqCompact, ℂ) :=
    restrictScalarsLIE topEquiv
  have hA := isUniformAlgebra_top_convergentSeqCompact
  refine ⟨?_, ?_⟩
  · rw [← PaperLib.LinearIsometryEquiv.hasConvexDLD2P_iff e]
    let z₀ : convergentSeqCompact := ⟨0, (mem_convergentSeqCompact_iff 0).mpr (Or.inr rfl)⟩
    refine uniformAlgebra_hasConvexDLD2P_of_strongPeak_inter_derived_shilov hA ⟨z₀, ?_, ?_⟩
    · rw [strongPeakPointsCompact_top_convergentSeqCompact]
      exact Set.mem_univ _
    · rw [shilovBoundary_top_convergentSeqCompact]
      exact zero_mem_derivedSet_univ_convergentSeqCompact
  · have h_tfae :
        NormedSpace.HasDLD2P
          (RestrictScalars ℝ ℂ (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ))) ↔
          ∀ t : FunctionAlgebra.shilovBoundary
              (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)),
            ¬ IsOpen ({t} : Set _) :=
      (uniformAlgebra_hasDaugavetProperty_tfae hA).out 3 4
    rw [← PaperLib.LinearIsometryEquiv.hasDLD2P_iff e, h_tfae]
    push Not
    let z₁ : convergentSeqCompact :=
      ⟨1, (mem_convergentSeqCompact_iff 1).mpr (Or.inl ⟨0, by norm_num⟩)⟩
    have hz₁_shilov : z₁ ∈
        FunctionAlgebra.shilovBoundary (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)) := by
      rw [shilovBoundary_top_convergentSeqCompact]
      exact Set.mem_univ z₁
    refine ⟨⟨z₁, hz₁_shilov⟩, ?_⟩
    let W : Set convergentSeqCompact := Metric.ball z₁ (1 / 2)
    have hW_open : IsOpen W := Metric.isOpen_ball
    have hW_eq : W = {z₁} := by
      ext t
      simp only [W, Metric.mem_ball, Set.mem_singleton_iff, Subtype.dist_eq, Real.dist_eq]
      constructor
      · intro hlt
        apply Subtype.ext
        rcases (mem_convergentSeqCompact_iff t).mp t.2 with ⟨n, hn⟩ | h0
        · rw [← hn] at hlt ⊢
          cases n with
          | zero => norm_num
          | succ m =>
            have hle : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
              have h2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
                push_cast
                linarith
              exact one_div_le_one_div_of_le (by norm_num) h2
            exfalso
            rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hlt
            linarith
        · rw [h0] at hlt
          norm_num at hlt
      · rintro rfl
        norm_num [z₁]
    have hpre : (Subtype.val ⁻¹' W :
        Set (FunctionAlgebra.shilovBoundary (⊤ : Subalgebra ℂ C(convergentSeqCompact, ℂ)))) =
        {⟨z₁, hz₁_shilov⟩} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hW_eq, Subtype.ext_iff]
    rw [← hpre]
    exact hW_open.preimage continuous_subtype_val

end ConvergentSequenceExample

end Papers.arxiv_2103_04012

end

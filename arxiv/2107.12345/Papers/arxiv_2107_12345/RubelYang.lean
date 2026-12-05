module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of Meromorphic
   functions concerning k-th derivatives and difference operators", arXiv:2107.12345,
   https://arxiv.org/abs/2107.12345. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12345.RationalTranscendental

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem

/-!
# Rubel–Yang Two-Value CM Uniqueness Theorem for Entire Functions

Formalization of Rubel and Yang's classical uniqueness theorem (`\label{t1.5}` in
`arXiv:2107.12345v1`, Rubel–Yang 1977): if a non-constant entire function `f : ℂ → ℂ` shares two
distinct finite values `a, b : ℂ` CM with its derivative `deriv f`, then `f = deriv f` identically
on `ℂ`.

## Main declarations

* `Papers.«arxiv-2107.12345».eq_deriv_of_entire_of_sharesCM_two`
* `Papers.«arxiv-2107.12345».eventuallyEq_deriv_of_entire_of_sharesCM_two`

## Source correspondence

* `main.tex` (`arXiv:2107.12345v1`):
  - `\label{t1.5}` (`main.tex:90-92`): `eq_deriv_of_entire_of_sharesCM_two`,
    `eventuallyEq_deriv_of_entire_of_sharesCM_two`

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2107_12345

open Asymptotics Filter MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution
open scoped ENNReal Finset

/-! ### Section 1: Small-Error Algebra and Polynomial Case -/

private lemma characteristic_id_eq_log {r : ℝ} (hr1 : 1 ≤ r) :
    characteristic (id : ℂ → ℂ) ⊤ r = Real.log r := by
  have hdiv : (divisor (id : ℂ → ℂ) univ)⁻ = 0 := negPart_eq_zero.mpr fun z ↦ by
    rw [divisor_apply Meromorphic.id.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr analyticAt_id.meromorphicOrderAt_nonneg
  have hprox : proximity (id : ℂ → ℂ) ⊤ r = Real.log r := by
    rw [proximity_top]
    refine circleAverage_const_on_circle fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm, abs_of_nonneg (zero_le_one.trans hr1)] at hz
    simp only [id_eq, hz,
      posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hr1)]; exact hr1)]
  simp [characteristic, hprox, logCounting_top, hdiv]

private lemma logCounting_top_eq_zero_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (r : ℝ) : logCounting g ⊤ r = 0 := by
  have hgm : Meromorphic g := fun z ↦ (hg.analyticAt z).meromorphicAt
  have hdiv : (divisor g univ)⁻ = 0 := negPart_eq_zero.mpr fun z ↦ by
    rw [divisor_apply hgm.meromorphicOn (mem_univ z)]
    exact WithTop.untop₀_nonneg.mpr (hg.analyticAt z).meromorphicOrderAt_nonneg
  simp [logCounting_top, hdiv]

private lemma characteristic_eq_proximity_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (r : ℝ) : characteristic g ⊤ r = proximity g ⊤ r := by
  simp [characteristic, logCounting_top_eq_zero_of_differentiable hg r]

private lemma exists_abs_natDegree_mul_log_sub_logCounting_le {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) (w : ℂ) :
    ∃ C ≥ (0 : ℝ), ∃ R₀ ≥ (1 : ℝ), ∀ ⦃r : ℝ⦄, R₀ ≤ r →
      |(Q.natDegree : ℝ) * Real.log r - logCounting Q.eval (w : WithTop ℂ) r| ≤ C := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ
  let P₁ : ℂ[X] := Q - Polynomial.C w
  have hP₁_deg : P₁.natDegree = Q.natDegree := Polynomial.natDegree_sub_C
  have hP₁_ge1 : 1 ≤ P₁.natDegree := hP₁_deg.symm ▸ hQ
  have hP₁0 : P₁ ≠ 0 := fun h0 ↦ by simp [h0] at hP₁_ge1
  let d := P₁.natDegree
  let b_lead : ℝ := ‖P₁.leadingCoeff‖
  have hb_pos : 0 < b_lead := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP₁0)
  let S_rem : ℝ := ∑ i ∈ Finset.range d, ‖P₁.coeff i‖
  let R₀ : ℝ := max 1 ((2 * S_rem + 2) / b_lead + 1)
  have hR₀1 : 1 ≤ R₀ := le_max_left 1 _
  have hP₁_ge_one : ∀ z : ℂ, R₀ ≤ ‖z‖ → 1 ≤ ‖P₁.eval z‖ := fun z hz ↦ by
    have hz1 : 1 ≤ ‖z‖ := hR₀1.trans hz
    have hzB : (2 * S_rem + 2) / b_lead + 1 ≤ ‖z‖ := (le_max_right 1 _).trans hz
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by omega : d ≠ 0)).ne'
    have hrem : ‖∑ i ∈ Finset.range d, P₁.coeff i * z ^ i‖ ≤ S_rem * ‖z‖ ^ m := by
      calc ‖∑ i ∈ Finset.range d, P₁.coeff i * z ^ i‖
          ≤ ∑ i ∈ Finset.range d, ‖P₁.coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range d, ‖P₁.coeff i‖ * ‖z‖ ^ m := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [norm_mul, norm_pow]
            have hid : i ≤ m := by have := Finset.mem_range.mp hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hid) (norm_nonneg _)
        _ = S_rem * ‖z‖ ^ m := (Finset.sum_mul _ _ _).symm
    have hb_z : S_rem + 1 ≤ b_lead * ‖z‖ := by
      have := (div_le_iff₀ hb_pos).mp (by linarith : (2 * S_rem + 2) / b_lead ≤ ‖z‖)
      have hS_nn : 0 ≤ S_rem := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hsum : P₁.eval z =
        ∑ i ∈ Finset.range d, P₁.coeff i * z ^ i + P₁.leadingCoeff * z ^ d := by
      simpa [d, Polynomial.coeff_natDegree] using
        (P₁.eval_eq_sum_range z).trans (Finset.sum_range_succ _ P₁.natDegree)
    rw [hsum]
    have htri := norm_sub_norm_le (P₁.leadingCoeff * z ^ d)
      (-(∑ i ∈ Finset.range d, P₁.coeff i * z ^ i))
    simp only [sub_neg_eq_add, norm_neg, norm_mul, norm_pow] at htri
    rw [add_comm] at htri
    have hd_pow : b_lead * ‖z‖ ^ d = (b_lead * ‖z‖) * ‖z‖ ^ m := by rw [hm, pow_succ']; ring
    have hm1 : 1 ≤ ‖z‖ ^ m := one_le_pow₀ hz1
    have hstep : S_rem * ‖z‖ ^ m + 1 ≤ (b_lead * ‖z‖) * ‖z‖ ^ m := by nlinarith
    change b_lead * ‖z‖ ^ d - ‖∑ i ∈ Finset.range d, P₁.coeff i * z ^ i‖ ≤ _ at htri
    linarith
  obtain ⟨C_val, hC_val0, hval⟩ :=
    exists_abs_characteristic_polynomial_comp_sub_le hQ0 Meromorphic.id
  have hQ_m : Meromorphic Q.eval := fun z ↦ (Q.differentiable.analyticAt z).meromorphicAt
  let Qw : ℂ → ℂ := fun u ↦ Q.eval u - w
  have hQw_m : Meromorphic Qw := fun z ↦
    ((Q.differentiable.sub (differentiable_const w)).analyticAt z).meromorphicAt
  let C_fmt :=
    max |Real.log ‖Qw 0‖| |Real.log ‖meromorphicTrailingCoeffAt Qw 0‖| + log⁺ ‖w‖ + Real.log 2
  have hC_fmt0 : 0 ≤ C_fmt :=
    add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) posLog_nonneg)
      (Real.log_nonneg one_le_two)
  refine ⟨C_val + C_fmt, add_nonneg hC_val0 hC_fmt0, R₀, hR₀1, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := hR₀1.trans hr
  have hprox0 : proximity Q.eval (w : WithTop ℂ) r = 0 := by
    rw [proximity_coe]
    have h0_cir : ∀ z ∈ sphere (0 : ℂ) |r|, log⁺ ‖Q.eval z - w‖⁻¹ = 0 := fun z hz ↦ by
      have hzr : ‖z‖ = r := by
        simpa [abs_of_pos (zero_lt_one.trans_le hr1)] using hz
      have hge1 : 1 ≤ ‖Q.eval z - w‖ := by
        simpa [P₁, Polynomial.eval_sub, Polynomial.eval_C] using hP₁_ge_one z (hr.trans_eq hzr.symm)
      have hinv_le1 : ‖Q.eval z - w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      exact (posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]; exact hinv_le1)
    simpa using circleAverage_const_on_circle h0_cir
  have hv := abs_le.mp (hval r)
  simp only [id_eq, characteristic_id_eq_log hr1] at hv
  have hcomp_eq : (fun z ↦ Q.eval z) = Q.eval := rfl
  rw [hcomp_eq] at hv
  have hshift := abs_le.mp (abs_characteristic_sub_characteristic_shift_le hQ_m (a₀ := w) (r := r))
  change -(log⁺ ‖w‖ + Real.log 2) ≤ characteristic Q.eval ⊤ r - characteristic Qw ⊤ r ∧
    characteristic Q.eval ⊤ r - characteristic Qw ⊤ r ≤ log⁺ ‖w‖ + Real.log 2 at hshift
  have hinv := abs_le.mp (characteristic_sub_characteristic_inv_le hQw_m (R := r))
  have hchar_inv : characteristic Qw⁻¹ ⊤ r =
      proximity Q.eval (w : WithTop ℂ) r + logCounting Q.eval (w : WithTop ℂ) r := by
    simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
      proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
    rfl
  rw [hprox0, zero_add] at hchar_inv
  exact abs_le.mpr ⟨by dsimp [C_fmt]; linarith, by dsimp [C_fmt]; linarith⟩

private lemma false_of_polynomial_sharesCM {P : ℂ[X]}
    (hdf_nc : IsNonConstantMeromorphic (deriv P.eval))
    {a : ℂ} (ha : SharesCM (a : WithTop ℂ) P.eval (deriv P.eval)) : False := by
  have hder_eq : deriv P.eval = P.derivative.eval := funext fun z ↦ P.deriv
  rw [hder_eq] at hdf_nc ha
  have hd'_ge1 : 1 ≤ P.derivative.natDegree := by
    by_contra hlt; push Not at hlt
    have hd0 : P.derivative.natDegree = 0 := Nat.lt_one_iff.mp hlt
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hd0
    exact hdf_nc.not_eventuallyEq_const ⟨P.derivative.coeff 0,
      Eventually.of_forall fun z ↦ by rw [hconst]; simp⟩
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hd'_ge1
  have hd_pos : 0 < P.natDegree := by
    by_contra hle; push Not at hle
    have hd0 := Nat.eq_zero_of_le_zero hle
    have := Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [this, Polynomial.derivative_C, Polynomial.natDegree_zero] at hd'_ge1
    omega
  have hd_rel : P.derivative.natDegree + 1 = P.natDegree := by
    rw [Polynomial.natDegree_derivative, Nat.sub_add_cancel hd_pos]
  have hd_ge1 : 1 ≤ P.natDegree := hd_pos
  obtain ⟨C₁, _, R₁, hR₁1, hbd₁⟩ := exists_abs_natDegree_mul_log_sub_logCounting_le hd_ge1 a
  obtain ⟨C₂, _, R₂, _, hbd₂⟩ := exists_abs_natDegree_mul_log_sub_logCounting_le hd'_ge1 a
  have hN_eq : ∀ r : ℝ,
      logCounting P.eval (a : WithTop ℂ) r = logCounting P.derivative.eval (a : WithTop ℂ) r := by
    intro r
    have hdiv_eq : valueDivisor P.eval (a : WithTop ℂ) =
        valueDivisor P.derivative.eval (a : WithTop ℂ) := by
      ext z
      rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity,
        (sharesCM_iff.mp ha).2.2 z]
    rw [← logCounting_valueDivisor, ← logCounting_valueDivisor, hdiv_eq]
  let R_max := max R₁ R₂
  let r := Real.exp (max R_max (C₁ + C₂ + 1))
  have hlog_r : Real.log r = max R_max (C₁ + C₂ + 1) := Real.log_exp _
  have hr_max : R_max ≤ r := by
    have h1 : R_max ≤ max R_max (C₁ + C₂ + 1) := le_max_left _ _
    have h2 := Real.add_one_le_exp (max R_max (C₁ + C₂ + 1))
    dsimp [r]; linarith
  have hr₁ : R₁ ≤ r := (le_max_left R₁ R₂).trans hr_max
  have hr₂ : R₂ ≤ r := (le_max_right R₁ R₂).trans hr_max
  have h1 := abs_le.mp (hbd₁ hr₁)
  have h2 := abs_le.mp (hbd₂ hr₂)
  rw [hN_eq r] at h1
  have hd_cast : (P.natDegree : ℝ) = (P.derivative.natDegree : ℝ) + 1 := by
    exact_mod_cast hd_rel.symm
  rw [hd_cast] at h1
  have hge : C₁ + C₂ + 1 ≤ Real.log r := by rw [hlog_r]; exact le_max_right _ _
  linarith

/-! ### Section 2: Entire Unit Quotient under CM Value Sharing -/

private lemma characteristic_fun_neg (g : ℂ → ℂ) (r : ℝ) :
    characteristic (fun z ↦ -g z) ⊤ r = characteristic g ⊤ r := by
  have hsmul : (fun z ↦ -g z) = (-1 : ℂ) • g := by ext z; simp
  simp only [characteristic, Pi.add_apply, proximity_top, norm_neg]
  rw [hsmul, logCounting_const_smul_top (by norm_num : (-1 : ℂ) ≠ 0)]

private lemma isSmallError_congr {f : ℂ → ℂ} {R₁ R₂ : ℝ → ℝ}
    (h : IsSmallError f R₁) (heq : R₁ = R₂) : IsSmallError f R₂ :=
  heq ▸ h

private lemma isSmallError_abs {f : ℂ → ℂ} {S : ℝ → ℝ} (hS : IsSmallError f S) :
    IsSmallError f (fun r ↦ |S r|) := by
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def f S).mp hS
  exact (isSmallError_def f _).mpr ⟨E, hE, fun ε hε ↦ (hbd ε hε).mono fun r hr hrE ↦ by
    rw [abs_abs]; exact hr hrE⟩

private lemma isSmallError_of_eventually_le {f : ℂ → ℂ} {R S : ℝ → ℝ}
    (hS : IsSmallError f S) (hle : ∀ᶠ r in atTop, |R r| ≤ S r) :
    IsSmallError f R := by
  obtain ⟨E, hE, hbd⟩ := (isSmallError_def f S).mp hS
  refine (isSmallError_def f R).mpr ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [hle, hbd ε hε] with r hr_le hr_bd hrE
  exact hr_le.trans (by linarith [le_abs_self (S r), hr_bd hrE])

private lemma isSmallError_transfer {f g : ℂ → ℂ}
    {K : ℝ} (hK : 0 < K) {S₀ R : ℝ → ℝ} (hS₀ : IsSmallError f S₀)
    (hle : ∀ᶠ r in atTop, characteristic g ⊤ r ≤ K * characteristic f ⊤ r + S₀ r)
    (hR : IsSmallError g R) :
    IsSmallError f R := by
  obtain ⟨E₁, hE₁, hbd₁⟩ := (isSmallError_def f S₀).mp hS₀
  obtain ⟨E₂, hE₂, hbd₂⟩ := (isSmallError_def g R).mp hR
  refine (isSmallError_def f R).mpr ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  have hε' : 0 < ε / (K + 1) := div_pos hε (by linarith)
  filter_upwards [hle, hbd₁ 1 zero_lt_one, hbd₂ (ε / (K + 1)) hε',
    eventually_ge_atTop (1 : ℝ)] with r hr_le hr₁ hr₂ hr1 hrE
  have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
  have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
  have hS₀_le : S₀ r ≤ 1 * characteristic f ⊤ r :=
    (le_abs_self (S₀ r)).trans (hr₁ hrE₁)
  have hTg_le : characteristic g ⊤ r ≤ (K + 1) * characteristic f ⊤ r := by linarith
  have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  calc |R r| ≤ ε / (K + 1) * characteristic g ⊤ r := hr₂ hrE₂
    _ ≤ ε / (K + 1) * ((K + 1) * characteristic f ⊤ r) :=
        mul_le_mul_of_nonneg_left hTg_le hε'.le
    _ = ε * characteristic f ⊤ r := by field_simp [(by linarith : K + 1 ≠ 0)]

private lemma meromorphicOrderAt_eq_valueMultiplicity_of_differentiable {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg_nc : IsNonConstantMeromorphic g) (z : ℂ) :
    meromorphicOrderAt g z = ((valueMultiplicity g 0 z : ℕ) : WithTop ℤ) := by
  have hgm : Meromorphic g := hg_nc.meromorphic
  have hnn : 0 ≤ meromorphicOrderAt g z := (hg.analyticAt z).meromorphicOrderAt_nonneg
  lift meromorphicOrderAt g z to ℤ using hg_nc.meromorphicOrderAt_ne_top z with d hd
  have hd_nn : 0 ≤ d := by exact_mod_cast hnn
  have hcast := natCast_valueMultiplicity g 0 z
  rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
    divisor_apply hgm.meromorphicOn (mem_univ z), ← hd, WithTop.untop₀_coe,
    max_eq_left hd_nn] at hcast
  rw [← hcast]
  rfl

private lemma meromorphicOrderAt_sub_const_eq_valueMultiplicity {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg_nc : IsNonConstantMeromorphic g) (c : ℂ) (z : ℂ) :
    meromorphicOrderAt (fun u ↦ g u - c) z =
      ((valueMultiplicity g (c : WithTop ℂ) z : ℕ) : WithTop ℤ) := by
  have h1 := meromorphicOrderAt_eq_valueMultiplicity_of_differentiable
    (hg.fun_sub (differentiable_const c)) (hg_nc.sub_const c) z
  have hvm : valueMultiplicity (fun u ↦ g u - c) 0 z = valueMultiplicity g (c : WithTop ℂ) z := by
    rw [valueMultiplicity_zero, valueMultiplicity_coe]
  rwa [hvm] at h1

/-- Given an entire `f` with `SharesCM c f (deriv f)`, constructs an entire zero-free quotient `Q`
such that `deriv f z - c = Q z * (f z - c)` for all `z : ℂ`, `T(r, Q) ≤ m(r, c; f) + S(r, f)`, and
`T(r, logDeriv Q) = S(r, f)`. -/
private lemma exists_entire_unit_quotient_of_sharesCM {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_nc : IsNonConstantMeromorphic f)
    (hdf_nc : IsNonConstantMeromorphic (deriv f)) {c : ℂ}
    (hc : SharesCM (c : WithTop ℂ) f (deriv f)) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z : ℂ, Q z ≠ 0) ∧
      (∀ z : ℂ, deriv f z - c = Q z * (f z - c)) ∧
      (∃ S₁ : ℝ → ℝ, IsSmallError f S₁ ∧
        ∀ᶠ r in atTop, characteristic Q ⊤ r ≤ proximity f (c : WithTop ℂ) r + S₁ r) ∧
      IsSmallError f (characteristic (logDeriv Q) ⊤) := by
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  let rawQ : ℂ → ℂ := fun z ↦ (deriv f z - c) / (f z - c)
  have hraw_m : Meromorphic rawQ :=
    (hdf_nc.sub_const c).meromorphic.fun_div (hf_nc.sub_const c).meromorphic
  have hord0 : ∀ z : ℂ, meromorphicOrderAt rawQ z = (0 : ℤ) := fun z ↦ by
    have h1 := meromorphicOrderAt_sub_const_eq_valueMultiplicity hf hf_nc c z
    have h2 := meromorphicOrderAt_sub_const_eq_valueMultiplicity hdf hdf_nc c z
    change meromorphicOrderAt ((fun u ↦ deriv f u - c) / fun u ↦ f u - c) z = (0 : ℤ)
    rw [meromorphicOrderAt_div ((hdf_nc.sub_const c).meromorphic z)
      ((hf_nc.sub_const c).meromorphic z), h2, h1, (sharesCM_iff.mp hc).2.2 z]
    set m : ℤ := (valueMultiplicity (deriv f) (c : WithTop ℂ) z : ℤ)
    exact (WithTop.LinearOrderedAddCommGroup.coe_sub m m).symm.trans (by simp)
  set Q := toMeromorphicNFOn rawQ univ
  have hQ_nf : MeromorphicNFOn Q univ := meromorphicNFOn_toMeromorphicNFOn rawQ univ
  have hQ_cod : rawQ =ᶠ[codiscrete ℂ] Q := toMeromorphicNFOn_eqOn_codiscrete hraw_m.meromorphicOn
  have hQ_ord0 : ∀ z : ℂ, meromorphicOrderAt Q z = (0 : ℤ) := fun z ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hraw_m.meromorphicOn (mem_univ z), hord0 z]
  have hQ_an : ∀ z : ℂ, AnalyticAt ℂ Q z := fun z ↦
    ((hQ_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt).mp (by rw [hQ_ord0 z]; rfl)
  have hQ_diff : Differentiable ℂ Q := fun z ↦ (hQ_an z).differentiableAt
  have hQ_nz : ∀ z : ℂ, Q z ≠ 0 := fun z hz0 ↦ by
    have hpos : 0 < meromorphicOrderAt Q z :=
      (tendsto_zero_iff_meromorphicOrderAt_pos (hQ_an z).meromorphicAt).mp
        (by simpa [hz0] using (hQ_an z).continuousAt.continuousWithinAt.tendsto)
    rw [hQ_ord0 z] at hpos
    exact lt_irrefl 0 hpos
  have hQ_eq : ∀ z : ℂ, deriv f z - c = Q z * (f z - c) := by
    have hcod_eq : (fun z ↦ deriv f z - c) =ᶠ[codiscrete ℂ] fun z ↦ Q z * (f z - c) := by
      filter_upwards [hQ_cod,
        (hf_nc.sub_const c).meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          fun z _ ↦ (hf_nc.sub_const c).meromorphicOrderAt_ne_top z] with z hQz hfz
      rw [← hQz]
      dsimp [rawQ]
      exact (div_mul_cancel₀ _ hfz).symm
    exact eq_of_continuous_of_eventuallyEq_codiscrete
      (hdf.continuous.sub continuous_const)
      (hQ_diff.continuous.mul (hf.continuous.sub continuous_const)) hcod_eq
  have hld_small : IsSmallError f (fun r ↦ proximity (logDeriv (fun z ↦ f z - c)) ⊤ r) :=
    hf_nc.isSmallError_of_sub_const c (hf_nc.sub_const c).isSmallError_proximity_logDeriv
  let S₁ : ℝ → ℝ := fun r ↦
    proximity (logDeriv (fun z ↦ f z - c)) ⊤ r + (log⁺ ‖c‖ + 2 * Real.log 2)
  have hS₁_small : IsSmallError f S₁ :=
    hld_small.add (hf_nc.isSmallError_const (log⁺ ‖c‖ + 2 * Real.log 2))
  have hTQ_le : ∀ᶠ r in atTop, characteristic Q ⊤ r ≤ proximity f (c : WithTop ℂ) r + S₁ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    rw [characteristic_eq_proximity_of_differentiable hQ_diff r,
      proximity_congr_codiscrete hQ_cod.symm hr0]
    let g : Fin 2 → ℂ → ℂ :=
      ![logDeriv (fun z ↦ f z - c), (fun _ ↦ -c) * (fun z ↦ (f z - c)⁻¹)]
    have hg_m : ∀ i ∈ (Finset.univ : Finset (Fin 2)), Meromorphic (g i) := fun i _ ↦ by
      fin_cases i
      · exact (hf_nc.sub_const c).meromorphic.logDeriv
      · exact (Meromorphic.const (-c)).fun_mul (hf_nc.sub_const c).meromorphic.inv
    have hraw_add : (logDeriv fun z ↦ f z - c) + (fun _ ↦ -c) * (fun z ↦ (f z - c)⁻¹) = rawQ := by
      ext z
      simp only [rawQ, Pi.add_apply, Pi.mul_apply, logDeriv_apply, deriv_sub_const]
      ring
    have hp1 := proximity_sum_top_le (Finset.univ : Finset (Fin 2)) g hg_m r
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Pi.add_apply, g] at hp1
    rw [hraw_add] at hp1
    have hp2 := proximity_mul_top_le (Meromorphic.const (-c))
      (hf_nc.sub_const c).meromorphic.inv r
    change proximity ((fun _ ↦ -c) * fun z ↦ (f z - c)⁻¹) ⊤ r ≤
      proximity (fun _ ↦ -c) ⊤ r + proximity (fun z ↦ (f z - c)⁻¹) ⊤ r at hp2
    have hp_const : proximity (fun _ : ℂ ↦ -c) ⊤ r = log⁺ ‖c‖ := by
      rw [proximity_top]; simp [norm_neg, circleAverage_const]
    have hp_inv : proximity (fun z ↦ (f z - c)⁻¹) ⊤ r = proximity f (c : WithTop ℂ) r := by
      change proximity (fun z ↦ f z - c)⁻¹ ⊤ r = _
      rw [proximity_inv, proximity_coe_eq_proximity_sub_const_zero]
      rfl
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    dsimp [S₁]
    linarith
  have hW_small : IsSmallError f (characteristic (logDeriv Q) ⊤) := by
    have hW_diff : Differentiable ℂ (logDeriv Q) := fun z ↦
      ((hQ_an z).deriv.fun_div (hQ_an z) (hQ_nz z)).differentiableAt
    by_cases hQ_const : ∃ w : ℂ, Q =ᶠ[codiscrete ℂ] fun _ ↦ w
    · obtain ⟨w, hw⟩ := hQ_const
      have hQ_all : ∀ z : ℂ, Q z = w :=
        eq_of_continuous_of_eventuallyEq_codiscrete hQ_diff.continuous continuous_const hw
      have hW0 : logDeriv Q = 0 := by
        ext z; rw [Pi.zero_apply, logDeriv_apply, show Q = fun _ ↦ w from funext hQ_all,
          deriv_const, zero_div]
      rw [hW0, characteristic_zero]
      exact hf_nc.isSmallError_const 0
    · have hQ_nc : IsNonConstantMeromorphic Q :=
        isNonConstantMeromorphic_iff.mpr ⟨fun z ↦ (hQ_an z).meromorphicAt, hQ_const⟩
      have hTQ_le_Tf : ∀ᶠ r in atTop,
          characteristic Q ⊤ r ≤ 1 * characteristic f ⊤ r +
            (S₁ r + (max |Real.log ‖f 0 - c‖|
              |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - c) 0‖| +
              log⁺ ‖c‖ + Real.log 2)) := by
        filter_upwards [hTQ_le, eventually_ge_atTop (1 : ℝ)] with r hrQ hr1
        have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
          hf_nc.meromorphic (a₀ := c) (r := r))).1
        have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
          (hf_nc.sub_const c).meromorphic (R := r))).1
        have hfun : (fun i ↦ f i - c)⁻¹ = fun w ↦ (f w - c)⁻¹ := rfl
        rw [hfun] at hinv
        have hprox_le :
            proximity f (c : WithTop ℂ) r ≤ characteristic (fun w ↦ (f w - c)⁻¹) ⊤ r := by
          have hN : 0 ≤ logCounting (fun w ↦ (f w - c)⁻¹) ⊤ r := logCounting_nonneg hr1
          have hp_eq : proximity (fun w ↦ (f w - c)⁻¹) ⊤ r = proximity f (c : WithTop ℂ) r := by
            change proximity (fun w ↦ f w - c)⁻¹ ⊤ r = _
            rw [proximity_inv, proximity_coe_eq_proximity_sub_const_zero]
            rfl
          simp only [characteristic, Pi.add_apply]
          linarith
        linarith
      have hS₁'_small : IsSmallError f (fun r ↦ S₁ r + (max |Real.log ‖f 0 - c‖|
          |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - c) 0‖| +
          log⁺ ‖c‖ + Real.log 2)) :=
        hS₁_small.add (hf_nc.isSmallError_const _)
      have hproxW_Q : IsSmallError Q (fun r ↦ proximity (logDeriv Q) ⊤ r) :=
        hQ_nc.isSmallError_proximity_logDeriv
      have hproxW_f : IsSmallError f (fun r ↦ proximity (logDeriv Q) ⊤ r) :=
        isSmallError_transfer zero_lt_one hS₁'_small hTQ_le_Tf hproxW_Q
      refine isSmallError_of_eventually_le hproxW_f ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
      rw [characteristic_eq_proximity_of_differentiable hW_diff r,
        abs_of_nonneg (proximity_nonneg r)]
  exact ⟨Q, hQ_diff, hQ_nz, hQ_eq, ⟨S₁, hS₁_small, hTQ_le⟩, hW_small⟩

private lemma entire_apply_ne_zero_of_sharesCM_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_nc : IsNonConstantMeromorphic f) (hdf_nc : IsNonConstantMeromorphic (deriv f))
    (h0 : SharesCM (0 : WithTop ℂ) f (deriv f)) :
    (∀ z : ℂ, f z ≠ 0) ∧ (∀ z : ℂ, deriv f z ≠ 0) := by
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  have hvm_eq : ∀ z : ℂ, valueMultiplicity f 0 z = valueMultiplicity (deriv f) 0 z := fun z ↦
    (sharesCM_iff.mp h0).2.2 z
  have hfz : ∀ z : ℂ, f z ≠ 0 := fun z hfz0 ↦ by
    have hpos : 0 < meromorphicOrderAt f z :=
      (tendsto_zero_iff_meromorphicOrderAt_pos (hf.analyticAt z).meromorphicAt).mp
        (by simpa [hfz0] using (hf.analyticAt z).continuousAt.continuousWithinAt.tendsto)
    lift meromorphicOrderAt f z to ℤ using hf_nc.meromorphicOrderAt_ne_top z with m hm
    have hm_pos : 0 < m := by exact_mod_cast hpos
    have hdf_ord : meromorphicOrderAt (deriv f) z = ((m - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr (by omega)) hm.symm
    have h1 := meromorphicOrderAt_eq_valueMultiplicity_of_differentiable hf hf_nc z
    have h2 := meromorphicOrderAt_eq_valueMultiplicity_of_differentiable hdf hdf_nc z
    have heq_ord : meromorphicOrderAt f z = meromorphicOrderAt (deriv f) z := by
      rw [h1, h2, hvm_eq z]
    rw [← hm, hdf_ord, WithTop.coe_inj] at heq_ord
    omega
  refine ⟨hfz, fun z hdfz0 ↦ ?_⟩
  have hpos_df : 0 < valueMultiplicity (deriv f) 0 z := by
    have hord_pos : 0 < meromorphicOrderAt (deriv f) z :=
      (tendsto_zero_iff_meromorphicOrderAt_pos (hdf.analyticAt z).meromorphicAt).mp
        (by simpa [hdfz0] using (hdf.analyticAt z).continuousAt.continuousWithinAt.tendsto)
    rw [meromorphicOrderAt_eq_valueMultiplicity_of_differentiable hdf hdf_nc z] at hord_pos
    have : (0 : ℤ) < (valueMultiplicity (deriv f) 0 z : ℤ) := by exact_mod_cast hord_pos
    omega
  have hpos_f : 0 < valueMultiplicity f 0 z := by
    rwa [hvm_eq z]
  have hord_f : 0 < meromorphicOrderAt f z := by
    rw [meromorphicOrderAt_eq_valueMultiplicity_of_differentiable hf hf_nc z]
    exact_mod_cast (Nat.cast_pos (α := ℤ)).mpr hpos_f
  have hlim0 := (tendsto_zero_iff_meromorphicOrderAt_pos (hf.analyticAt z).meromorphicAt).mpr hord_f
  exact hfz z
    (tendsto_nhds_unique ((hf.analyticAt z).continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto
      hlim0)

/-! ### Section 3: Transcendental Case of Rubel–Yang -/

private lemma false_of_transcendental_sharesCM_zero_and_nonzero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_tr : IsTranscendental f)
    (hdf_nc : IsNonConstantMeromorphic (deriv f))
    (hne : ¬ (f =ᶠ[codiscrete ℂ] deriv f)) {a : ℂ} (ha0 : a ≠ 0)
    (h0 : SharesCM (0 : WithTop ℂ) f (deriv f))
    (ha : SharesCM (a : WithTop ℂ) f (deriv f)) : False := by
  classical
  have hf_nc : IsNonConstantMeromorphic f := (sharesCM_iff.mp h0).1
  have hfz_nz := (entire_apply_ne_zero_of_sharesCM_zero hf hf_nc hdf_nc h0).1
  obtain ⟨Q₀, hQ₀_diff, _, hQ₀_eq, _, _⟩ :=
    exists_entire_unit_quotient_of_sharesCM hf hf_nc hdf_nc h0
  obtain ⟨Qa, hQa_diff, _, hQa_eq, ⟨S_Qa, hS_Qa, hTQa_le⟩, _⟩ :=
    exists_entire_unit_quotient_of_sharesCM hf hf_nc hdf_nc ha
  have hQ₀_logDeriv : Q₀ = logDeriv f := by
    ext z
    have h1 := hQ₀_eq z
    simp only [sub_zero] at h1
    rw [logDeriv_apply, eq_div_iff (hfz_nz z)]
    exact h1.symm
  have hTQ₀_small : IsSmallError f (characteristic Q₀ ⊤) := by
    refine isSmallError_of_eventually_le hf_nc.isSmallError_proximity_logDeriv ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
    rw [characteristic_eq_proximity_of_differentiable hQ₀_diff r, hQ₀_logDeriv,
      abs_of_nonneg (proximity_nonneg r)]
  have hN0_zero : ∀ r : ℝ, truncatedLogCounting f 0 r = 0 := fun r ↦ by
    have hdiv0 : valueDivisor f 0 = 0 := by
      ext z
      have hord0 : meromorphicOrderAt f z = (0 : ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff (hf.analyticAt z).meromorphicAt]
        exact ⟨f, hf.analyticAt z, hfz_nz z, Eventually.of_forall fun _ ↦ by simp⟩
      rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
        divisor_apply hf_nc.meromorphic.meromorphicOn (mem_univ z), hord0]
      rfl
    rw [← logCounting_truncate_valueDivisor, hdiv0]
    simp
  have hNtop_zero_ge1 : ∀ ⦃r : ℝ⦄, 1 ≤ r → truncatedLogCounting f ⊤ r = 0 := fun r hr1 ↦ by
    have hle : truncatedLogCounting f ⊤ r ≤ logCounting f ⊤ r := by
      rw [← logCounting_truncate_valueDivisor, ← logCounting_valueDivisor]
      exact Function.locallyFinsuppWithin.logCounting_le
        (fun z ↦ min_le_left (valueDivisor f ⊤ z) 1) hr1
    have hnn : 0 ≤ truncatedLogCounting f ⊤ r := by
      rw [← logCounting_truncate_valueDivisor]
      exact Function.locallyFinsuppWithin.logCounting_nonneg
        (fun z ↦ le_min (valueDivisor_nonneg f ⊤ z) zero_le_one) hr1
    linarith [logCounting_top_eq_zero_of_differentiable hf r]
  let S_set : Finset ℂ := {0, a}
  have hcard : (#S_set : ℝ) = 2 := by
    rw [Finset.card_pair ha0.symm]; norm_num
  obtain ⟨R_smt, hR_smt_small, hsmt⟩ := hf_nc.secondMainTheorem_ramification S_set
  have hma_small : IsSmallError f (fun r ↦ proximity f (a : WithTop ℂ) r) := by
    let C_fa :=
      max |Real.log ‖f 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - a) 0‖| +
        log⁺ ‖a‖ + Real.log 2
    refine isSmallError_of_eventually_le (hR_smt_small.add (hf_nc.isSmallError_const C_fa)) ?_
    filter_upwards [hsmt, eventually_ge_atTop (1 : ℝ)] with r hr_smt hr1
    have hsum_tr : ∑ x ∈ S_set, truncatedLogCounting f (x : WithTop ℂ) r =
        truncatedLogCounting f (a : WithTop ℂ) r := by
      rw [Finset.sum_pair ha0.symm]
      have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
      rw [h0_coe, hN0_zero r, zero_add]
    have hram_nn := sum_sub_truncatedLogCounting_le_logCounting_deriv_zero
      hf_nc.meromorphic S_set hr1
    rw [hcard, hNtop_zero_ge1 hr1, zero_add, hsum_tr] at hr_smt
    have htr_le_N : truncatedLogCounting f (a : WithTop ℂ) r ≤ logCounting f (a : WithTop ℂ) r := by
      rw [← logCounting_truncate_valueDivisor, ← logCounting_valueDivisor]
      exact Function.locallyFinsuppWithin.logCounting_le
        (fun z ↦ min_le_left (valueDivisor f (a : WithTop ℂ) z) 1) hr1
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      hf_nc.meromorphic (a₀ := a) (r := r))).1
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
      (hf_nc.sub_const a).meromorphic (R := r))).1
    have hfun : (fun i ↦ f i - a)⁻¹ = fun w ↦ (f w - a)⁻¹ := rfl
    rw [hfun] at hinv
    have hchar_inv : characteristic (fun w ↦ (f w - a)⁻¹) ⊤ r =
        proximity f (a : WithTop ℂ) r + logCounting f (a : WithTop ℂ) r := by
      change characteristic (fun w ↦ f w - a)⁻¹ ⊤ r = _
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
        proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    rw [abs_of_nonneg (proximity_nonneg r)]
    dsimp [C_fa]
    linarith
  have hTQa_small : IsSmallError f (characteristic Qa ⊤) := by
    refine isSmallError_of_eventually_le (hma_small.add hS_Qa) ?_
    filter_upwards [hTQa_le, eventually_ge_atTop (1 : ℝ)] with r hr_le hr1
    rwa [abs_of_nonneg (characteristic_nonneg hr1)]
  have hrel : ∀ z : ℂ, (Q₀ z - Qa z) * (f z - a) = a * (1 - Q₀ z) := fun z ↦ by
    have h1 := hQ₀_eq z
    have h2 := hQa_eq z
    simp only [sub_zero] at h1
    linear_combination -h1 + h2
  have hQdiff_nz : ¬ ((fun z ↦ Q₀ z - Qa z) =ᶠ[codiscrete ℂ] 0) := fun h0_eq ↦ by
    have hQ_all : ∀ z : ℂ, Q₀ z - Qa z = 0 :=
      eq_of_continuous_of_eventuallyEq_codiscrete
        (hQ₀_diff.continuous.sub hQa_diff.continuous) continuous_const h0_eq
    have hQ₀_one : ∀ z : ℂ, Q₀ z = 1 := fun z ↦ by
      have hr := hrel z
      rw [hQ_all z, zero_mul] at hr
      have h1 : 1 - Q₀ z = 0 := (mul_eq_zero.mp hr.symm).resolve_left ha0
      linear_combination -h1
    exact hne (Eventually.of_forall fun z ↦ by
      have h1 := hQ₀_eq z
      rw [hQ₀_one z] at h1
      linear_combination -h1)
  have hQ₀_m : Meromorphic Q₀ := fun z ↦ (hQ₀_diff.analyticAt z).meromorphicAt
  have hQa_m : Meromorphic Qa := fun z ↦ (hQa_diff.analyticAt z).meromorphicAt
  have hQdiff_m : Meromorphic (fun z ↦ Q₀ z - Qa z) := hQ₀_m.fun_sub hQa_m
  have hQdiff_ntop : ∀ z : ℂ, meromorphicOrderAt (fun w ↦ Q₀ w - Qa w) z ≠ ⊤ := fun z htop ↦
    hQdiff_nz ((hQdiff_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  have hfa_cod : (fun z ↦ f z - a) =ᶠ[codiscrete ℂ]
      (fun z ↦ a * (1 - Q₀ z)) * (fun z ↦ Q₀ z - Qa z)⁻¹ := by
    filter_upwards [hQdiff_m.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      fun z _ ↦ hQdiff_ntop z] with z hnz
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← hrel z, mul_comm, inv_mul_cancel_left₀ hnz]
  have hTf_small : IsSmallError f (characteristic f ⊤) := by
    let numF : ℂ → ℂ := fun z ↦ a * (1 - Q₀ z)
    have hnum_m : Meromorphic numF :=
      (Meromorphic.const a).fun_mul ((Meromorphic.const 1).fun_sub hQ₀_m)
    let C_const := 2 * log⁺ ‖a‖ + 4 * Real.log 2 +
      max |Real.log ‖Q₀ 0 - Qa 0‖|
        |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ Q₀ z - Qa z) 0‖|
    refine isSmallError_of_eventually_le
      (((hTQ₀_small.const_mul 2).add hTQa_small).add (hf_nc.isSmallError_const C_const)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have h1_sub_le : characteristic (fun z ↦ 1 - Q₀ z) ⊤ r ≤
        characteristic Q₀ ⊤ r + Real.log 2 := by
      have h_eq : (fun z ↦ 1 - Q₀ z) = (fun _ ↦ (1 : ℂ)) + fun z ↦ -Q₀ z := by
        ext z; simp [sub_eq_add_neg]
      rw [h_eq]
      have hadd := characteristic_add_top_le (Meromorphic.const 1) hQ₀_m.fun_neg hr1
      have hc1 : characteristic (fun _ : ℂ ↦ (1 : ℂ)) ⊤ r = 0 := by simp
      have hneg := characteristic_fun_neg Q₀ r
      linarith
    have hsubQ_le : characteristic (fun z ↦ Q₀ z - Qa z) ⊤ r ≤
        characteristic Q₀ ⊤ r + characteristic Qa ⊤ r + Real.log 2 := by
      have h_eq : (fun z ↦ Q₀ z - Qa z) = Q₀ + fun z ↦ -Qa z := by
        ext z; simp [sub_eq_add_neg]
      rw [h_eq]
      have hadd := characteristic_add_top_le hQ₀_m hQa_m.fun_neg hr1
      have hneg := characteristic_fun_neg Qa r
      linarith
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      hf_nc.meromorphic (a₀ := a) (r := r))).2
    have hcongr := characteristic_congr_codiscrete (a := ⊤) hfa_cod hr0
    have hmul := characteristic_mul_top_le_add hnum_m hQdiff_m.inv hr1
    have hmul_c := characteristic_mul_top_le_add (Meromorphic.const a)
      ((Meromorphic.const 1).fun_sub hQ₀_m) hr1
    have hTc : characteristic (fun _ : ℂ ↦ a) ⊤ r = log⁺ ‖a‖ := by simp
    have hinv_sub := (abs_le.mp (characteristic_sub_characteristic_inv_le hQdiff_m (R := r))).1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have ha_pl : 0 ≤ log⁺ ‖a‖ := posLog_nonneg
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    dsimp [C_const, numF] at hcongr hmul ⊢
    change characteristic (fun z ↦ a * (1 - Q₀ z)) ⊤ r ≤
      characteristic (fun _ ↦ a) ⊤ r + characteristic (fun z ↦ 1 - Q₀ z) ⊤ r at hmul_c
    linarith
  exact hf_tr.not_isSmallError_characteristic hTf_small

private lemma isTranscendental_deriv_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf_tr : IsTranscendental f) : IsTranscendental (deriv f) := by
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  rcases exists_eq_polynomial_eval_or_isTranscendental hdf with ⟨q, hq⟩ | htr
  · exfalso
    let Q : ℂ[X] :=
      ∑ i ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)
    have hQ_der : Q.derivative = q := by
      conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
      push_cast
      rw [div_mul_cancel₀ _ hi1]
    have hsub_der : ∀ z : ℂ, deriv (fun w ↦ f w - Q.eval w) z = 0 := fun z ↦ by
      rw [deriv_fun_sub (hf z) (Q.differentiable z), hq, Q.deriv, hQ_der, sub_self]
    have hconst := is_const_of_deriv_eq_zero (hf.fun_sub Q.differentiable) hsub_der
    have hf_poly : f = (Q + Polynomial.C (f 0 - Q.eval 0)).eval := by
      ext z
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      linear_combination hconst z 0
    rw [hf_poly] at hf_tr
    exact not_isTranscendental_polynomial_eval _ hf_tr
  · exact htr

private lemma false_of_transcendental_sharesCM_two_nonzero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_tr : IsTranscendental f)
    (hdf_nc : IsNonConstantMeromorphic (deriv f))
    (hne : ¬ (f =ᶠ[codiscrete ℂ] deriv f))
    {a b : ℂ} (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : SharesCM (a : WithTop ℂ) f (deriv f))
    (hb : SharesCM (b : WithTop ℂ) f (deriv f)) : False := by
  classical
  have hf_nc : IsNonConstantMeromorphic f := (sharesCM_iff.mp ha).1
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  have hdf_tr : IsTranscendental (deriv f) := isTranscendental_deriv_of_entire hf hf_tr
  obtain ⟨Qa, hQa_diff, hQa_nz, hQa_eq, ⟨S_Qa, hS_Qa, hTQa_le⟩, hWa_small⟩ :=
    exists_entire_unit_quotient_of_sharesCM hf hf_nc hdf_nc ha
  obtain ⟨Qb, hQb_diff, hQb_nz, hQb_eq, ⟨S_Qb, hS_Qb, hTQb_le⟩, hWb_small⟩ :=
    exists_entire_unit_quotient_of_sharesCM hf hf_nc hdf_nc hb
  -- Step 1: `N(r, a; f) ≤ m(r, b; f) + S(r, f)` and `N(r, b; f) ≤ m(r, a; f) + S(r, f)`
  have hpoint_info : ∀ {u v : ℂ}, u ≠ v → u ≠ 0 →
      SharesCM (u : WithTop ℂ) f (deriv f) →
      ∀ (Qv : ℂ → ℂ), (∀ z, deriv f z - v = Qv z * (f z - v)) →
      ∀ z : ℂ, 0 < valueMultiplicity f (u : WithTop ℂ) z →
        f z = u ∧ deriv f z = u ∧ valueMultiplicity f (u : WithTop ℂ) z = 1 ∧ Qv z = 1 := by
    intro u v huv hu0 hu Qv hQv_eq z hpos
    have h1 := meromorphicOrderAt_sub_const_eq_valueMultiplicity hf hf_nc u z
    have hord_pos : 0 < meromorphicOrderAt (fun w ↦ f w - u) z := by
      rw [h1]
      exact_mod_cast (Nat.cast_pos (α := ℤ)).mpr hpos
    have hfu_an : AnalyticAt ℂ (fun w ↦ f w - u) z :=
      (hf.fun_sub (differentiable_const u)).analyticAt z
    have hlim0 := (tendsto_zero_iff_meromorphicOrderAt_pos hfu_an.meromorphicAt).mpr hord_pos
    have hfu0 : f z - u = 0 := tendsto_nhds_unique
      (hfu_an.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto hlim0
    have hfu : f z = u := sub_eq_zero.mp hfu0
    have hpos_df : 0 < valueMultiplicity (deriv f) (u : WithTop ℂ) z := by
      rwa [← (sharesCM_iff.mp hu).2.2 z]
    have h2 := meromorphicOrderAt_sub_const_eq_valueMultiplicity hdf hdf_nc u z
    have hord_df_pos : 0 < meromorphicOrderAt (fun w ↦ deriv f w - u) z := by
      rw [h2]
      exact_mod_cast (Nat.cast_pos (α := ℤ)).mpr hpos_df
    have hdfu_an : AnalyticAt ℂ (fun w ↦ deriv f w - u) z :=
      (hdf.fun_sub (differentiable_const u)).analyticAt z
    have hlim_df0 :=
      (tendsto_zero_iff_meromorphicOrderAt_pos hdfu_an.meromorphicAt).mpr hord_df_pos
    have hdfu : deriv f z = u := sub_eq_zero.mp (tendsto_nhds_unique
      (hdfu_an.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto hlim_df0)
    have hord1 : meromorphicOrderAt (fun w ↦ f w - u) z = (1 : ℤ) := by
      have hd_ord0 : meromorphicOrderAt (deriv (fun w ↦ f w - u)) z = (0 : ℤ) := by
        have hder_sub : deriv (fun w ↦ f w - u) = deriv f := funext fun w ↦ deriv_sub_const u
        rw [hder_sub, meromorphicOrderAt_eq_int_iff (hdf.analyticAt z).meromorphicAt]
        exact ⟨deriv f, hdf.analyticAt z, by rw [hdfu]; exact hu0,
          Eventually.of_forall fun _ ↦ by simp⟩
      lift meromorphicOrderAt (fun w ↦ f w - u) z to ℤ
        using (hf_nc.sub_const u).meromorphicOrderAt_ne_top z with m hm
      have hm_pos : 0 < m := by exact_mod_cast hord_pos
      have hd_eq := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
        (Int.cast_ne_zero.mpr (by omega)) hm.symm
      rw [hd_ord0, WithTop.coe_inj] at hd_eq
      rw [WithTop.coe_inj]
      omega
    have hvm1 : valueMultiplicity f (u : WithTop ℂ) z = 1 := by
      rw [hord1] at h1
      exact_mod_cast h1.symm
    have hQv1 : Qv z = 1 := by
      have hrel := hQv_eq z
      rw [hfu, hdfu] at hrel
      exact mul_right_cancel₀ (sub_ne_zero.mpr huv) (by linear_combination -hrel)
    exact ⟨hfu, hdfu, hvm1, hQv1⟩
  have hQ_ne_one : ∀ (c : ℂ) (Qc : ℂ → ℂ), Differentiable ℂ Qc →
      (∀ z, deriv f z - c = Qc z * (f z - c)) → ¬ (Qc =ᶠ[codiscrete ℂ] fun _ ↦ 1) := by
    intro c Qc hQc_diff hQc_eq hc1
    have hall : ∀ z : ℂ, Qc z = 1 :=
      eq_of_continuous_of_eventuallyEq_codiscrete hQc_diff.continuous continuous_const hc1
    exact hne (Eventually.of_forall fun z ↦ by
      have h := hQc_eq z
      rw [hall z, one_mul] at h
      linear_combination -h)
  have hN_le_m : ∀ {u v : ℂ}, u ≠ v → u ≠ 0 →
      SharesCM (u : WithTop ℂ) f (deriv f) →
      ∀ (Qv : ℂ → ℂ), Differentiable ℂ Qv →
        (∀ z, deriv f z - v = Qv z * (f z - v)) →
        (∃ S_Qv, IsSmallError f S_Qv ∧
          ∀ᶠ r in atTop, characteristic Qv ⊤ r ≤ proximity f (v : WithTop ℂ) r + S_Qv r) →
        ∃ S_uv, IsSmallError f S_uv ∧
          ∀ᶠ r in atTop, logCounting f (u : WithTop ℂ) r ≤
            proximity f (v : WithTop ℂ) r + S_uv r := by
    intro u v huv hu0 hu Qv hQv_diff hQv_eq ⟨S_Qv, hS_Qv, hTQv⟩
    have hQv_ne1 := hQ_ne_one v Qv hQv_diff hQv_eq
    have hQv1_m : Meromorphic (fun w ↦ Qv w - 1) :=
      fun z ↦ ((hQv_diff.fun_sub (differentiable_const 1)).analyticAt z).meromorphicAt
    have hQv1_ntop : ∀ z, meromorphicOrderAt (fun w ↦ Qv w - 1) z ≠ ⊤ := fun z htop ↦
      hQv_ne1 (((hQv1_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩).mono
        fun w hw ↦ sub_eq_zero.mp hw)
    have hdiv_le : valueDivisor f (u : WithTop ℂ) ≤ valueDivisor Qv 1 := fun z ↦ by
      rw [← natCast_valueMultiplicity]
      by_cases hp : 0 < valueMultiplicity f (u : WithTop ℂ) z
      · obtain ⟨_, _, hvm1, hQv1⟩ := hpoint_info huv hu0 hu Qv hQv_eq z hp
        rw [hvm1, Nat.cast_one]
        have h1_coe : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
        rw [h1_coe, valueDivisor_coe, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
          divisor_apply hQv1_m.meromorphicOn (mem_univ z)]
        have hord_pos : 0 < meromorphicOrderAt (fun w ↦ Qv w - 1) z := by
          have hQv1_an : AnalyticAt ℂ (fun w ↦ Qv w - 1) z :=
            (hQv_diff.analyticAt z).fun_sub analyticAt_const
          exact (tendsto_zero_iff_meromorphicOrderAt_pos (hQv1_m z)).mp
            (by simpa [hQv1] using hQv1_an.continuousAt.continuousWithinAt.tendsto)
        lift meromorphicOrderAt (fun w ↦ Qv w - 1) z to ℤ using hQv1_ntop z with d hd
        have hd_pos : 0 < d := by exact_mod_cast hord_pos
        simp only [WithTop.untop₀_coe]; omega
      · have h0 : valueMultiplicity f (u : WithTop ℂ) z = 0 := by omega
        rw [h0, Nat.cast_zero]
        exact valueDivisor_nonneg Qv 1 z
    let C_Qv := max |Real.log ‖Qv 0 - 1‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ Qv w - 1) 0‖| + log⁺ ‖(1 : ℂ)‖ + Real.log 2
    refine ⟨fun r ↦ S_Qv r + C_Qv, hS_Qv.add (hf_nc.isSmallError_const C_Qv), ?_⟩
    filter_upwards [hTQv, eventually_ge_atTop (1 : ℝ)] with r hr_TQv hr1
    have hle_N := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
    simp only [logCounting_valueDivisor] at hle_N
    have hQv_m : Meromorphic Qv := fun z ↦ (hQv_diff.analyticAt z).meromorphicAt
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      hQv_m (a₀ := (1 : ℂ)) (r := r))).1
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hQv1_m (R := r))).1
    have hfun : (fun i ↦ Qv i - 1)⁻¹ = fun w ↦ (Qv w - 1)⁻¹ := rfl
    rw [hfun] at hinv
    have hN1_le : logCounting Qv 1 r ≤ characteristic (fun w ↦ (Qv w - 1)⁻¹) ⊤ r := by
      have hp : 0 ≤ proximity (fun w ↦ (Qv w - 1)⁻¹) ⊤ r := proximity_nonneg r
      have h1_coe : (1 : WithTop ℂ) = ((1 : ℂ) : WithTop ℂ) := rfl
      rw [h1_coe, logCounting_coe_eq_logCounting_sub_const_zero]
      change logCounting (fun w ↦ Qv w - 1) 0 r ≤ _
      rw [← logCounting_inv]
      change logCounting (fun w ↦ (Qv w - 1)⁻¹) ⊤ r ≤ _
      simp only [characteristic, Pi.add_apply]; linarith
    dsimp [C_Qv]
    linarith
  obtain ⟨S_ab, hS_ab, hNa_le_mb⟩ :=
    hN_le_m hab ha0 ha Qb hQb_diff hQb_eq ⟨S_Qb, hS_Qb, hTQb_le⟩
  obtain ⟨S_ba, hS_ba, hNb_le_ma⟩ :=
    hN_le_m hab.symm hb0 hb Qa hQa_diff hQa_eq ⟨S_Qa, hS_Qa, hTQa_le⟩
  -- Step 2: `logCounting (deriv f) 0 = S(r, f)` and `N(a; f) + N(b; f) = T(f) + S(f)`
  have hfmt_f : ∀ (c : ℂ), ∃ K ≥ (0 : ℝ), ∀ ⦃r : ℝ⦄, 1 ≤ r →
      |proximity f (c : WithTop ℂ) r + logCounting f (c : WithTop ℂ) r -
        characteristic f ⊤ r| ≤ K := by
    intro c
    let K := max |Real.log ‖f 0 - c‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - c) 0‖| + log⁺ ‖c‖ + Real.log 2
    refine ⟨K, add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) posLog_nonneg)
      (Real.log_nonneg one_le_two), fun r _ ↦ ?_⟩
    have hshift := abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      hf_nc.meromorphic (a₀ := c) (r := r))
    have hinv := abs_le.mp (characteristic_sub_characteristic_inv_le
      (hf_nc.sub_const c).meromorphic (R := r))
    have hfun : (fun i ↦ f i - c)⁻¹ = fun w ↦ (f w - c)⁻¹ := rfl
    rw [hfun] at hinv
    have hchar_inv : characteristic (fun w ↦ (f w - c)⁻¹) ⊤ r =
        proximity f (c : WithTop ℂ) r + logCounting f (c : WithTop ℂ) r := by
      change characteristic (fun w ↦ f w - c)⁻¹ ⊤ r = _
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
        proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    exact abs_le.mpr ⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩
  obtain ⟨Ka_f, _, hfmt_fa⟩ := hfmt_f a
  obtain ⟨Kb_f, _, hfmt_fb⟩ := hfmt_f b
  obtain ⟨R_smt_f, hR_smt_f, hsmt_f⟩ :=
    secondMainTheorem_proximity_isSmallError hf_tr ({a, b} : Finset ℂ)
  have hNdf0_small : IsSmallError f (logCounting (deriv f) 0) := by
    refine isSmallError_of_eventually_le
      ((((isSmallError_abs hS_ab).add (isSmallError_abs hS_ba)).add
        ((isSmallError_abs hR_smt_f).const_mul 2)).add
        (hf_nc.isSmallError_const (Ka_f + Kb_f))) ?_
    filter_upwards [hNa_le_mb, hNb_le_ma, hsmt_f, eventually_ge_atTop (1 : ℝ)]
      with r hr_ab hr_ba hr_smt hr1
    rw [Finset.sum_pair hab, ← characteristic_eq_proximity_of_differentiable hf r,
      logCounting_top_eq_zero_of_differentiable hf r,
      logCounting_top_eq_zero_of_differentiable hdf r] at hr_smt
    have hfa := abs_le.mp (hfmt_fa hr1)
    have hfb := abs_le.mp (hfmt_fb hr1)
    have hnn : 0 ≤ logCounting (deriv f) 0 r := logCounting_nonneg hr1
    rw [abs_of_nonneg hnn]
    linarith [le_abs_self (S_ab r), le_abs_self (S_ba r), le_abs_self (R_smt_f r),
      abs_nonneg (R_smt_f r)]
  have hsum_N_ab : IsSmallError f
      (fun r ↦ logCounting f (a : WithTop ℂ) r + logCounting f (b : WithTop ℂ) r -
        characteristic f ⊤ r) := by
    refine isSmallError_of_eventually_le
      ((((isSmallError_abs hS_ab).add (isSmallError_abs hS_ba)).add
        (isSmallError_abs hR_smt_f)).add
        (hf_nc.isSmallError_const (Ka_f + Kb_f))) ?_
    filter_upwards [hNa_le_mb, hNb_le_ma, hsmt_f, eventually_ge_atTop (1 : ℝ)]
      with r hr_ab hr_ba hr_smt hr1
    rw [Finset.sum_pair hab, ← characteristic_eq_proximity_of_differentiable hf r,
      logCounting_top_eq_zero_of_differentiable hf r,
      logCounting_top_eq_zero_of_differentiable hdf r] at hr_smt
    have hfa := abs_le.mp (hfmt_fa hr1)
    have hfb := abs_le.mp (hfmt_fb hr1)
    have hnn : 0 ≤ logCounting (deriv f) 0 r := logCounting_nonneg hr1
    have h1 := le_abs_self (S_ab r)
    have h2 := le_abs_self (S_ba r)
    have h3 := le_abs_self (R_smt_f r)
    have h4 := abs_nonneg (S_ab r)
    have h5 := abs_nonneg (S_ba r)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 3: `T(f') ≤ 2 T(f) + S(f)`, SMT on `f'` for `{0, a, b}`, so `2 T(f') = T(f) + S(f)`
  have hTdf_le : ∀ᶠ r in atTop,
      characteristic (deriv f) ⊤ r ≤
        2 * characteristic f ⊤ r + proximity (logDeriv f) ⊤ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hld : (fun z ↦ deriv f z / f z) = logDeriv f := funext fun z ↦ (logDeriv_apply f z).symm
    rw [← hld]
    exact _root_.PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add_proximity
      hf_nc.meromorphic hr1
  have hsmall_df_to_f : ∀ {R : ℝ → ℝ}, IsSmallError (deriv f) R → IsSmallError f R :=
    fun hR ↦ isSmallError_transfer zero_lt_two hf_nc.isSmallError_proximity_logDeriv
      hTdf_le hR
  let S3 : Finset ℂ := insert 0 ({a, b} : Finset ℂ)
  have h0_notMem : (0 : ℂ) ∉ ({a, b} : Finset ℂ) := by
    simp [ha0.symm, hb0.symm]
  obtain ⟨R_smt_df, hR_smt_df_raw, hsmt_df⟩ :=
    secondMainTheorem_proximity_isSmallError hdf_tr S3
  have hR_smt_df : IsSmallError f R_smt_df := hsmall_df_to_f hR_smt_df_raw
  have hfmt_df : ∀ (c : ℂ), ∃ K ≥ (0 : ℝ), ∀ ⦃r : ℝ⦄, 1 ≤ r →
      |proximity (deriv f) (c : WithTop ℂ) r + logCounting (deriv f) (c : WithTop ℂ) r -
        characteristic (deriv f) ⊤ r| ≤ K := by
    intro c
    let K := max |Real.log ‖deriv f 0 - c‖|
      |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ deriv f w - c) 0‖| + log⁺ ‖c‖ + Real.log 2
    refine ⟨K, add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) posLog_nonneg)
      (Real.log_nonneg one_le_two), fun r _ ↦ ?_⟩
    have hshift := abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      hdf_nc.meromorphic (a₀ := c) (r := r))
    have hinv := abs_le.mp (characteristic_sub_characteristic_inv_le
      (hdf_nc.sub_const c).meromorphic (R := r))
    have hfun : (fun i ↦ deriv f i - c)⁻¹ = fun w ↦ (deriv f w - c)⁻¹ := rfl
    rw [hfun] at hinv
    have hchar_inv : characteristic (fun w ↦ (deriv f w - c)⁻¹) ⊤ r =
        proximity (deriv f) (c : WithTop ℂ) r + logCounting (deriv f) (c : WithTop ℂ) r := by
      change characteristic (fun w ↦ deriv f w - c)⁻¹ ⊤ r = _
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
        proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    exact abs_le.mpr ⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩
  obtain ⟨K0_df, hK0_df_nn, hfmt_df0⟩ := hfmt_df 0
  obtain ⟨Ka_df, _, hfmt_dfa⟩ := hfmt_df a
  obtain ⟨Kb_df, _, hfmt_dfb⟩ := hfmt_df b
  have hN_eq_df : ∀ (c : ℂ), SharesCM (c : WithTop ℂ) f (deriv f) → ∀ r : ℝ,
      logCounting f (c : WithTop ℂ) r = logCounting (deriv f) (c : WithTop ℂ) r := by
    intro c hc r
    have hdiv_eq : valueDivisor f (c : WithTop ℂ) = valueDivisor (deriv f) (c : WithTop ℂ) := by
      ext z
      rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity, (sharesCM_iff.mp hc).2.2 z]
    rw [← logCounting_valueDivisor, ← logCounting_valueDivisor, hdiv_eq]
  have h2Tdf_eq_Tf : IsSmallError f
      (fun r ↦ 2 * characteristic (deriv f) ⊤ r - characteristic f ⊤ r) := by
    have hddf : Differentiable ℂ (deriv (deriv f)) :=
      fun z ↦ (hdf.analyticAt z).deriv.differentiableAt
    let S_comb := fun r ↦ |R_smt_df r| + logCounting (deriv f) 0 r +
      |logCounting f (a : WithTop ℂ) r + logCounting f (b : WithTop ℂ) r - characteristic f ⊤ r| +
      (K0_df + Ka_df + Kb_df)
    have hS_comb_small : IsSmallError f S_comb :=
      ((((isSmallError_abs hR_smt_df).add hNdf0_small).add
        (isSmallError_abs hsum_N_ab)).add (hf_nc.isSmallError_const _))
    refine isSmallError_of_eventually_le hS_comb_small ?_
    filter_upwards [hsmt_df, eventually_ge_atTop (1 : ℝ)] with r hr_smt hr1
    have hsum_S3 : ∑ x ∈ S3, proximity (deriv f) (x : WithTop ℂ) r =
        proximity (deriv f) ((0 : ℂ) : WithTop ℂ) r +
          proximity (deriv f) (a : WithTop ℂ) r +
          proximity (deriv f) (b : WithTop ℂ) r := by
      rw [Finset.sum_insert h0_notMem, Finset.sum_pair hab, add_assoc]
    rw [hsum_S3, ← characteristic_eq_proximity_of_differentiable hdf r,
      logCounting_top_eq_zero_of_differentiable hdf r,
      logCounting_top_eq_zero_of_differentiable hddf r] at hr_smt
    have hddf0_nn : 0 ≤ logCounting (deriv (deriv f)) 0 r := logCounting_nonneg hr1
    have hdf0_nn : 0 ≤ logCounting (deriv f) 0 r := logCounting_nonneg hr1
    have hdf0 := abs_le.mp (hfmt_df0 hr1)
    have hdfa := abs_le.mp (hfmt_dfa hr1)
    have hdfb := abs_le.mp (hfmt_dfb hr1)
    have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
    rw [h0_coe] at hdf0 hr_smt
    rw [← hN_eq_df a ha r] at hdfa
    rw [← hN_eq_df b hb r] at hdfb
    have hma_nn : 0 ≤ proximity (deriv f) (a : WithTop ℂ) r := proximity_nonneg r
    have hmb_nn : 0 ≤ proximity (deriv f) (b : WithTop ℂ) r := proximity_nonneg r
    have hR_le := le_abs_self (R_smt_df r)
    have hR_nn := abs_nonneg (R_smt_df r)
    have hsum_ab := abs_le.mp (le_rfl :
      |logCounting f (a : WithTop ℂ) r + logCounting f (b : WithTop ℂ) r - characteristic f ⊤ r| ≤
        |logCounting f (a : WithTop ℂ) r + logCounting f (b : WithTop ℂ) r - characteristic f ⊤ r|)
    dsimp [S_comb]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hNa_half_Tf : IsSmallError f
      (fun r ↦ logCounting f (a : WithTop ℂ) r - 1 / 2 * characteristic f ⊤ r) := by
    have hddf : Differentiable ℂ (deriv (deriv f)) :=
      fun z ↦ (hdf.analyticAt z).deriv.differentiableAt
    have hma_df_small : IsSmallError f (fun r ↦ proximity (deriv f) (a : WithTop ℂ) r) := by
      refine isSmallError_of_eventually_le
        (((isSmallError_abs hR_smt_df).add hNdf0_small).add (hf_nc.isSmallError_const K0_df)) ?_
      filter_upwards [hsmt_df, eventually_ge_atTop (1 : ℝ)] with r hr_smt hr1
      have hsum_S3 : ∑ x ∈ S3, proximity (deriv f) (x : WithTop ℂ) r =
          proximity (deriv f) ((0 : ℂ) : WithTop ℂ) r +
            proximity (deriv f) (a : WithTop ℂ) r +
            proximity (deriv f) (b : WithTop ℂ) r := by
        rw [Finset.sum_insert h0_notMem, Finset.sum_pair hab, add_assoc]
      rw [hsum_S3, ← characteristic_eq_proximity_of_differentiable hdf r,
        logCounting_top_eq_zero_of_differentiable hdf r,
        logCounting_top_eq_zero_of_differentiable hddf r] at hr_smt
      have hdf0 := abs_le.mp (hfmt_df0 hr1)
      have h0_coe : ((0 : ℂ) : WithTop ℂ) = 0 := rfl
      rw [h0_coe] at hdf0
      rw [h0_coe] at hr_smt
      have hddf0_nn : 0 ≤ logCounting (deriv (deriv f)) 0 r := logCounting_nonneg hr1
      have hmb_nn : 0 ≤ proximity (deriv f) (b : WithTop ℂ) r := proximity_nonneg r
      have hR_le := le_abs_self (R_smt_df r)
      rw [abs_of_nonneg (proximity_nonneg r)]
      linarith
    have hNa_Tdf : IsSmallError f
        (fun r ↦ logCounting f (a : WithTop ℂ) r - characteristic (deriv f) ⊤ r) := by
      refine isSmallError_of_eventually_le
        (hma_df_small.add (hf_nc.isSmallError_const Ka_df)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hdfa := abs_le.mp (hfmt_dfa hr1)
      rw [← hN_eq_df a ha r] at hdfa
      have hma_nn : 0 ≤ proximity (deriv f) (a : WithTop ℂ) r := proximity_nonneg r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact isSmallError_congr (hNa_Tdf.add (h2Tdf_eq_Tf.const_mul (1 / 2))) (by ext r; ring)
  -- Step 4: `η := logDeriv (deriv f)` satisfies `IsSmallError f (characteristic η ⊤)`
  set η : ℂ → ℂ := logDeriv (deriv f)
  have hη_m : Meromorphic η := hdf_nc.meromorphic.logDeriv
  have hTη_small : IsSmallError f (characteristic η ⊤) := by
    have hm_η : IsSmallError f (fun r ↦ proximity η ⊤ r) :=
      hsmall_df_to_f hdf_nc.isSmallError_proximity_logDeriv
    have hdiv_η : valueDivisor η ⊤ ≤ valueDivisor (deriv f) 0 := fun z ↦ by
      rw [valueDivisor_top, valueDivisor_zero,
        Function.locallyFinsuppWithin.negPart_apply,
        Function.locallyFinsuppWithin.posPart_apply, negPart_def, posPart_def,
        divisor_apply hη_m.meromorphicOn (mem_univ z),
        divisor_apply hdf_nc.meromorphic.meromorphicOn (mem_univ z)]
      have hddf : Differentiable ℂ (deriv (deriv f)) :=
        fun w ↦ (hdf.analyticAt w).deriv.differentiableAt
      by_cases hddf0 : meromorphicOrderAt (deriv (deriv f)) z = ⊤
      · have hη_top : meromorphicOrderAt η z = ⊤ := by
          change meromorphicOrderAt (deriv (deriv f) / deriv f) z = ⊤
          rw [meromorphicOrderAt_div (hddf.analyticAt z).meromorphicAt (hdf_nc.meromorphic z),
            hddf0]
          cases meromorphicOrderAt (deriv f) z <;> rfl
        rw [hη_top]; simp
      · have hord_df := meromorphicOrderAt_eq_valueMultiplicity_of_differentiable hdf hdf_nc z
        set m_df := valueMultiplicity (deriv f) 0 z
        rcases Nat.eq_zero_or_pos m_df with hm0 | hm_pos
        · have hdf_ord0 : meromorphicOrderAt (deriv f) z = (0 : ℤ) := by
            rw [hord_df, hm0]; rfl
          have hη_nn : 0 ≤ meromorphicOrderAt η z := by
            change 0 ≤ meromorphicOrderAt (deriv (deriv f) / deriv f) z
            rw [meromorphicOrderAt_div (hddf.analyticAt z).meromorphicAt (hdf_nc.meromorphic z),
              hdf_ord0, WithTop.coe_zero, sub_zero]
            exact (hddf.analyticAt z).meromorphicOrderAt_nonneg
          simp [WithTop.untop₀_nonneg.mpr hη_nn]
        · set m_int : ℤ := (m_df : ℤ)
          have hdf_ord_int : meromorphicOrderAt (deriv f) z = (m_int : WithTop ℤ) := by
            rw [hord_df]; rfl
          have hddf_ord : meromorphicOrderAt (deriv (deriv f)) z =
              ((m_int - 1 : ℤ) : WithTop ℤ) :=
            meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ)
              (Int.cast_ne_zero.mpr (by dsimp [m_int]; omega)) hdf_ord_int
          have hη_ord : meromorphicOrderAt η z = ((-1 : ℤ) : WithTop ℤ) := by
            change meromorphicOrderAt (deriv (deriv f) / deriv f) z = _
            rw [meromorphicOrderAt_div (hddf.analyticAt z).meromorphicAt (hdf_nc.meromorphic z),
              hddf_ord, hdf_ord_int]
            exact (WithTop.LinearOrderedAddCommGroup.coe_sub (m_int - 1) m_int).symm.trans
              (by congr 1; omega)
          rw [hη_ord, hdf_ord_int]
          simp only [WithTop.untop₀_coe]
          dsimp [m_int]
          omega
    refine isSmallError_of_eventually_le (hm_η.add hNdf0_small) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hN_le := Function.locallyFinsuppWithin.logCounting_le hdiv_η hr1
    simp only [logCounting_valueDivisor] at hN_le
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    simp only [characteristic, Pi.add_apply]
    linarith
  -- Step 5: `(a - b) * W_b =ᶠ a * (η - 1)` and `(b - a) * W_a =ᶠ b * (η - 1)`
  set Wa := logDeriv Qa
  set Wb := logDeriv Qb
  have hW_rel : ∀ {u v : ℂ}, u ≠ v → u ≠ 0 →
      SharesCM (u : WithTop ℂ) f (deriv f) →
      IsSmallError f (fun r ↦ logCounting f (u : WithTop ℂ) r - 1 / 2 * characteristic f ⊤ r) →
      ∀ (Qv : ℂ → ℂ), Differentiable ℂ Qv → (∀ z, Qv z ≠ 0) →
        (∀ z, deriv f z - v = Qv z * (f z - v)) →
        IsSmallError f (characteristic (logDeriv Qv) ⊤) →
        (fun z ↦ (u - v) * logDeriv Qv z - u * (η z - 1)) =ᶠ[codiscrete ℂ] 0 := by
    intro u v huv hu0 hu hNu_half Qv hQv_diff hQv_nz hQv_eq hW_sm
    let Φ : ℂ → ℂ := fun z ↦ (u - v) * logDeriv Qv z - u * (η z - 1)
    have hWv_an : ∀ z, AnalyticAt ℂ (logDeriv Qv) z := fun z ↦
      ((hQv_diff.analyticAt z).deriv.fun_div (hQv_diff.analyticAt z) (hQv_nz z))
    have hWv_m : Meromorphic (logDeriv Qv) := fun z ↦ (hWv_an z).meromorphicAt
    have hΦ_m : Meromorphic Φ :=
      ((Meromorphic.const (u - v)).fun_mul hWv_m).fun_sub
        ((Meromorphic.const u).fun_mul (hη_m.fun_sub (Meromorphic.const 1)))
    by_contra hΦ_nz
    have hΦ_ntop : ∀ z, meromorphicOrderAt Φ z ≠ ⊤ := fun z htop ↦
      hΦ_nz ((hΦ_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
    have hdiv_Φ : valueDivisor f (u : WithTop ℂ) ≤ valueDivisor Φ 0 := fun z ↦ by
      rw [← natCast_valueMultiplicity]
      by_cases hp : 0 < valueMultiplicity f (u : WithTop ℂ) z
      · obtain ⟨hfu, hdfu, hvm1, hQv1⟩ := hpoint_info huv hu0 hu Qv hQv_eq z hp
        rw [hvm1, Nat.cast_one]
        have hdf_nz : deriv f z ≠ 0 := by rw [hdfu]; exact hu0
        have hη_an_z : AnalyticAt ℂ η z :=
          ((hdf.analyticAt z).deriv.fun_div (hdf.analyticAt z) hdf_nz)
        have hΦ_an_z : AnalyticAt ℂ Φ z :=
          (analyticAt_const.fun_mul (hWv_an z)).fun_sub
            (analyticAt_const.fun_mul (hη_an_z.fun_sub analyticAt_const))
        have hder_eq : deriv (deriv f) z = deriv Qv z * (f z - v) + Qv z * deriv f z := by
          have hd_lhs : HasDerivAt (fun w ↦ deriv f w - v) (deriv (deriv f) z) z :=
            (hdf.analyticAt z).differentiableAt.hasDerivAt.sub_const v
          have hd_rhs : HasDerivAt (fun w ↦ Qv w * (f w - v))
              (deriv Qv z * (f z - v) + Qv z * deriv f z) z :=
            (hQv_diff.analyticAt z).differentiableAt.hasDerivAt.fun_mul
              ((hf.analyticAt z).differentiableAt.hasDerivAt.sub_const v)
          have hfun_eq : (fun w ↦ deriv f w - v) = fun w ↦ Qv w * (f w - v) := funext hQv_eq
          rw [hfun_eq] at hd_lhs
          exact hd_lhs.unique hd_rhs
        have hΦz0 : Φ z = 0 := by
          dsimp [Φ, η]
          rw [logDeriv_apply, logDeriv_apply, hQv1, div_one, hdfu, div_eq_mul_inv]
          rw [hfu, hdfu, hQv1] at hder_eq
          field_simp [hu0]
          linear_combination -hder_eq
        have hord_pos : 0 < meromorphicOrderAt Φ z :=
          (tendsto_zero_iff_meromorphicOrderAt_pos hΦ_an_z.meromorphicAt).mp
            (by simpa [hΦz0] using hΦ_an_z.continuousAt.continuousWithinAt.tendsto)
        rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply, posPart_def,
          divisor_apply hΦ_m.meromorphicOn (mem_univ z)]
        lift meromorphicOrderAt Φ z to ℤ using hΦ_ntop z with d hd
        have hd_pos : 0 < d := by exact_mod_cast hord_pos
        simp only [WithTop.untop₀_coe]; omega
      · have h0 : valueMultiplicity f (u : WithTop ℂ) z = 0 := by omega
        rw [h0, Nat.cast_zero]
        exact valueDivisor_nonneg Φ 0 z
    have hTΦ_small : IsSmallError f (characteristic Φ ⊤) := by
      let C_Φ := log⁺ ‖u - v‖ + log⁺ ‖u‖ + log⁺ (1 : ℝ) + 2 * Real.log 2
      refine isSmallError_of_eventually_le
        ((hW_sm.add hTη_small).add (hf_nc.isSmallError_const C_Φ)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      set η₁ : ℂ → ℂ := η + fun _ ↦ (-1 : ℂ)
      set term₁ : ℂ → ℂ := (fun _ ↦ u - v) * logDeriv Qv
      set term₂ : ℂ → ℂ := (fun _ ↦ u) * η₁
      have hη₁_m : Meromorphic η₁ := hη_m.add (Meromorphic.const (-1))
      have ht₁_m : Meromorphic term₁ := (Meromorphic.const (u - v)).mul hWv_m
      have ht₂_m : Meromorphic term₂ := (Meromorphic.const u).mul hη₁_m
      have hΦ_eq : Φ = term₁ + fun z ↦ -term₂ z := by
        ext z; dsimp [Φ, term₁, term₂, η₁]; ring
      have hadd1 := characteristic_add_top_le ht₁_m ht₂_m.fun_neg hr1
      have hneg := characteristic_fun_neg term₂ r
      have hmul1 := characteristic_mul_top_le_add (Meromorphic.const (u - v)) hWv_m hr1
      have hmul2 := characteristic_mul_top_le_add (Meromorphic.const u) hη₁_m hr1
      have hadd2 := characteristic_add_top_le hη_m (Meromorphic.const (-1)) hr1
      have hc_uv : characteristic (fun _ : ℂ ↦ u - v) ⊤ r = log⁺ ‖u - v‖ := by simp
      have hc_u : characteristic (fun _ : ℂ ↦ u) ⊤ r = log⁺ ‖u‖ := by simp
      have hc_m1 : characteristic (fun _ : ℂ ↦ (-1 : ℂ)) ⊤ r = log⁺ (1 : ℝ) := by simp
      rw [abs_of_nonneg (characteristic_nonneg hr1), hΦ_eq]
      dsimp only [C_Φ]
      linarith
    have hNu_small : IsSmallError f (fun r ↦ logCounting f (u : WithTop ℂ) r) := by
      let C_inv := max |Real.log ‖Φ 0‖| |Real.log ‖meromorphicTrailingCoeffAt Φ 0‖|
      refine isSmallError_of_eventually_le (hTΦ_small.add (hf_nc.isSmallError_const C_inv)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hN_le := Function.locallyFinsuppWithin.logCounting_le hdiv_Φ hr1
      simp only [logCounting_valueDivisor] at hN_le
      have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hΦ_m (R := r))).1
      have hN0_le : logCounting Φ 0 r ≤ characteristic Φ⁻¹ ⊤ r := by
        have hp : 0 ≤ proximity Φ⁻¹ ⊤ r := proximity_nonneg r
        rw [← logCounting_inv]
        simp only [characteristic, Pi.add_apply]; linarith
      rw [abs_of_nonneg (logCounting_nonneg hr1)]
      dsimp [C_inv]
      linarith
    have hTf_small : IsSmallError f (characteristic f ⊤) :=
      isSmallError_congr ((hNu_small.sub hNu_half).const_mul 2) (by ext r; ring)
    exact hf_tr.not_isSmallError_characteristic hTf_small
  have hNb_half_Tf : IsSmallError f
      (fun r ↦ logCounting f (b : WithTop ℂ) r - 1 / 2 * characteristic f ⊤ r) :=
    isSmallError_congr (hsum_N_ab.sub hNa_half_Tf) (by ext r; ring)
  have hWb_η := hW_rel hab ha0 ha hNa_half_Tf Qb hQb_diff hQb_nz hQb_eq hWb_small
  have hWa_η := hW_rel hab.symm hb0 hb hNb_half_Tf Qa hQa_diff hQa_nz hQa_eq hWa_small
  -- Step 6: `η ≢ 1` and Horner cubic elimination of `w := (deriv f)⁻¹`
  have hη_ne_one : ¬ (η =ᶠ[codiscrete ℂ] fun _ ↦ 1) := fun hη1 ↦ by
    have hWb0_cod : Wb =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hWb_η, hη1] with z hrel h1
      simp only [Pi.zero_apply] at hrel ⊢
      rw [h1, sub_self, mul_zero, sub_zero] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hab)
    have hWb_diff : Differentiable ℂ Wb := fun z ↦
      ((hQb_diff.analyticAt z).deriv.fun_div (hQb_diff.analyticAt z) (hQb_nz z)).differentiableAt
    have hWb0 : ∀ z : ℂ, Wb z = 0 :=
      eq_of_continuous_of_eventuallyEq_codiscrete hWb_diff.continuous continuous_const hWb0_cod
    have hdQb0 : ∀ z : ℂ, deriv Qb z = 0 := fun z ↦ by
      have h := hWb0 z
      dsimp [Wb] at h
      rw [logDeriv_apply, div_eq_zero_iff] at h
      exact h.resolve_right (hQb_nz z)
    have hQb_const := is_const_of_deriv_eq_zero hQb_diff hdQb0
    have hex_a : ∃ z₀ : ℂ, 0 < valueMultiplicity f (a : WithTop ℂ) z₀ := by
      by_contra hall
      push Not at hall
      have hdiv0 : valueDivisor f (a : WithTop ℂ) = 0 := by
        ext z; rw [← natCast_valueMultiplicity, Nat.eq_zero_of_le_zero (hall z)]; rfl
      have hNa0 : ∀ r : ℝ, logCounting f (a : WithTop ℂ) r = 0 := fun r ↦ by
        rw [← logCounting_valueDivisor, hdiv0]; simp
      have hTf_sm : IsSmallError f (characteristic f ⊤) :=
        isSmallError_congr (hNa_half_Tf.const_mul (-2)) (by ext r; rw [hNa0 r]; ring)
      exact hf_tr.not_isSmallError_characteristic hTf_sm
    obtain ⟨z₀, hz₀⟩ := hex_a
    obtain ⟨_, _, _, hQb_z₀⟩ := hpoint_info hab ha0 ha Qb hQb_eq z₀ hz₀
    exact hQ_ne_one b Qb hQb_diff hQb_eq
      (Eventually.of_forall fun z ↦ (hQb_const z z₀).trans hQb_z₀)
  -- Helper: small-error closure under `+`, `-`, `*`, `⁻¹`, `const`
  have hWa_m : Meromorphic Wa :=
    fun z ↦ ((hQa_diff.analyticAt z).deriv.fun_div (hQa_diff.analyticAt z) (hQa_nz z)).meromorphicAt
  have hWb_m : Meromorphic Wb :=
    fun z ↦ ((hQb_diff.analyticAt z).deriv.fun_div (hQb_diff.analyticAt z) (hQb_nz z)).meromorphicAt
  have hsm_const : ∀ c : ℂ, IsSmallError f (characteristic (fun _ : ℂ ↦ c) ⊤) := fun c ↦ by
    rw [characteristic_const]
    exact hf_nc.isSmallError_const (log⁺ ‖c‖)
  have hsm_add : ∀ {g₁ g₂ : ℂ → ℂ}, Meromorphic g₁ → Meromorphic g₂ →
      IsSmallError f (characteristic g₁ ⊤) → IsSmallError f (characteristic g₂ ⊤) →
      IsSmallError f (characteristic (fun z ↦ g₁ z + g₂ z) ⊤) :=
    fun {g₁ g₂} hg₁ hg₂ h₁ h₂ ↦ by
      refine isSmallError_of_eventually_le
        ((h₁.add h₂).add (hf_nc.isSmallError_const (Real.log 2))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (characteristic_nonneg hr1)]
      exact characteristic_add_top_le hg₁ hg₂ hr1
  have hsm_neg : ∀ {g₁ : ℂ → ℂ},
      IsSmallError f (characteristic g₁ ⊤) →
      IsSmallError f (characteristic (fun z ↦ -g₁ z) ⊤) := fun {g₁} h₁ ↦ by
    have heq : characteristic (fun z ↦ -g₁ z) ⊤ = characteristic g₁ ⊤ :=
      funext fun r ↦ characteristic_fun_neg g₁ r
    rwa [heq]
  have hsm_sub : ∀ {g₁ g₂ : ℂ → ℂ}, Meromorphic g₁ → Meromorphic g₂ →
      IsSmallError f (characteristic g₁ ⊤) → IsSmallError f (characteristic g₂ ⊤) →
      IsSmallError f (characteristic (fun z ↦ g₁ z - g₂ z) ⊤) :=
    fun {g₁ g₂} hg₁ hg₂ h₁ h₂ ↦ by
      have heq : (fun z ↦ g₁ z - g₂ z) = fun z ↦ g₁ z + -g₂ z := by ext z; ring
      rw [heq]
      exact hsm_add hg₁ hg₂.fun_neg h₁ (hsm_neg h₂)
  have hsm_mul : ∀ {g₁ g₂ : ℂ → ℂ}, Meromorphic g₁ → Meromorphic g₂ →
      IsSmallError f (characteristic g₁ ⊤) → IsSmallError f (characteristic g₂ ⊤) →
      IsSmallError f (characteristic (fun z ↦ g₁ z * g₂ z) ⊤) :=
    fun {g₁ g₂} hg₁ hg₂ h₁ h₂ ↦ by
      refine isSmallError_of_eventually_le (h₁.add h₂) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      rw [abs_of_nonneg (characteristic_nonneg hr1)]
      exact characteristic_mul_top_le_add hg₁ hg₂ hr1
  have hsm_inv : ∀ {g₁ : ℂ → ℂ}, Meromorphic g₁ →
      IsSmallError f (characteristic g₁ ⊤) →
      IsSmallError f (characteristic (fun z ↦ (g₁ z)⁻¹) ⊤) := fun {g₁} hg₁ h₁ ↦ by
    let C_i := max |Real.log ‖g₁ 0‖| |Real.log ‖meromorphicTrailingCoeffAt g₁ 0‖|
    refine isSmallError_of_eventually_le (h₁.add (hf_nc.isSmallError_const C_i)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le hg₁ (R := r))).1
    have hfun : g₁⁻¹ = fun z ↦ (g₁ z)⁻¹ := rfl
    rw [← hfun, abs_of_nonneg (characteristic_nonneg hr1)]
    dsimp [C_i]; linarith
  set A₀ : ℂ → ℂ := fun z ↦ η z - Wa z
  set B₀ : ℂ → ℂ := fun z ↦ η z - Wb z
  set K_fn : ℂ → ℂ := fun z ↦ b * Wb z
  set D₀ : ℂ → ℂ := fun z ↦ (a - b) * (K_fn z * K_fn z)
  have hA₀_m : Meromorphic A₀ := hη_m.fun_sub hWa_m
  have hB₀_m : Meromorphic B₀ := hη_m.fun_sub hWb_m
  have hK_m : Meromorphic K_fn := (Meromorphic.const b).fun_mul hWb_m
  have hD₀_m : Meromorphic D₀ := (Meromorphic.const (a - b)).fun_mul (hK_m.fun_mul hK_m)
  have hA₀_sm : IsSmallError f (characteristic A₀ ⊤) := hsm_sub hη_m hWa_m hTη_small hWa_small
  have hB₀_sm : IsSmallError f (characteristic B₀ ⊤) := hsm_sub hη_m hWb_m hTη_small hWb_small
  have hK_sm : IsSmallError f (characteristic K_fn ⊤) :=
    hsm_mul (Meromorphic.const b) hWb_m (hsm_const b) hWb_small
  have hD₀_sm : IsSmallError f (characteristic D₀ ⊤) :=
    hsm_mul (Meromorphic.const (a - b)) (hK_m.fun_mul hK_m) (hsm_const (a - b))
      (hsm_mul hK_m hK_m hK_sm hK_sm)
  have hD₀_nz : ¬ (D₀ =ᶠ[codiscrete ℂ] 0) := fun hD0 ↦ by
    refine hη_ne_one ?_
    filter_upwards [hD0, hWb_η] with z hzD hzW
    simp only [D₀, K_fn, Pi.zero_apply] at hzD hzW
    have hKb0 : b * Wb z = 0 := by
      rcases mul_eq_zero.mp hzD with h1 | h2
      · exact absurd h1 (sub_ne_zero.mpr hab)
      · exact mul_self_eq_zero.mp h2
    have hWbz0 : logDeriv Qb z = 0 := (mul_eq_zero.mp hKb0).resolve_left hb0
    rw [hWbz0, mul_zero, zero_sub, neg_eq_zero] at hzW
    have hη1 : η z - 1 = 0 := (mul_eq_zero.mp hzW).resolve_left ha0
    exact sub_eq_zero.mp hη1
  have hD₀_ntop : ∀ z, meromorphicOrderAt D₀ z ≠ ⊤ := fun z htop ↦
    hD₀_nz ((hD₀_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)
  set N₀ : ℂ → ℂ := fun z ↦ B₀ z - A₀ z
  set N₁ : ℂ → ℂ := fun z ↦
    (a - b) * (A₀ z * B₀ z) - a * B₀ z + b * A₀ z + 2 * K_fn z
  set N₂ : ℂ → ℂ := fun z ↦
    (a - b) * ((A₀ z - B₀ z) * K_fn z) - (a + b) * K_fn z
  have hN₀_m : Meromorphic N₀ := hB₀_m.fun_sub hA₀_m
  have hN₁_m1 : Meromorphic (fun z ↦ (a - b) * (A₀ z * B₀ z) - a * B₀ z) :=
    ((Meromorphic.const (a - b)).fun_mul (hA₀_m.fun_mul hB₀_m)).fun_sub
      ((Meromorphic.const a).fun_mul hB₀_m)
  have hN₁_m2 : Meromorphic (fun z ↦ (a - b) * (A₀ z * B₀ z) - a * B₀ z + b * A₀ z) :=
    hN₁_m1.fun_add ((Meromorphic.const b).fun_mul hA₀_m)
  have hN₁_m : Meromorphic N₁ := hN₁_m2.fun_add ((Meromorphic.const 2).fun_mul hK_m)
  have hN₂_m : Meromorphic N₂ :=
    ((Meromorphic.const (a - b)).fun_mul ((hA₀_m.fun_sub hB₀_m).fun_mul hK_m)).fun_sub
      ((Meromorphic.const (a + b)).fun_mul hK_m)
  have hN₀_sm : IsSmallError f (characteristic N₀ ⊤) := hsm_sub hB₀_m hA₀_m hB₀_sm hA₀_sm
  have hN₁_sm : IsSmallError f (characteristic N₁ ⊤) :=
    hsm_add hN₁_m2 ((Meromorphic.const 2).fun_mul hK_m)
      (hsm_add hN₁_m1 ((Meromorphic.const b).fun_mul hA₀_m)
        (hsm_sub ((Meromorphic.const (a - b)).fun_mul (hA₀_m.fun_mul hB₀_m))
          ((Meromorphic.const a).fun_mul hB₀_m)
          (hsm_mul (Meromorphic.const (a - b)) (hA₀_m.fun_mul hB₀_m)
            (hsm_const (a - b)) (hsm_mul hA₀_m hB₀_m hA₀_sm hB₀_sm))
          (hsm_mul (Meromorphic.const a) hB₀_m (hsm_const a) hB₀_sm))
        (hsm_mul (Meromorphic.const b) hA₀_m (hsm_const b) hA₀_sm))
      (hsm_mul (Meromorphic.const 2) hK_m (hsm_const 2) hK_sm)
  have hN₂_sm : IsSmallError f (characteristic N₂ ⊤) :=
    hsm_sub ((Meromorphic.const (a - b)).fun_mul ((hA₀_m.fun_sub hB₀_m).fun_mul hK_m))
      ((Meromorphic.const (a + b)).fun_mul hK_m)
      (hsm_mul (Meromorphic.const (a - b)) ((hA₀_m.fun_sub hB₀_m).fun_mul hK_m)
        (hsm_const (a - b))
        (hsm_mul (hA₀_m.fun_sub hB₀_m) hK_m (hsm_sub hA₀_m hB₀_m hA₀_sm hB₀_sm) hK_sm))
      (hsm_mul (Meromorphic.const (a + b)) hK_m (hsm_const (a + b)) hK_sm)
  set c₀ : ℂ → ℂ := fun z ↦ N₀ z * (D₀ z)⁻¹
  set c₁ : ℂ → ℂ := fun z ↦ N₁ z * (D₀ z)⁻¹
  set c₂ : ℂ → ℂ := fun z ↦ N₂ z * (D₀ z)⁻¹
  have hc₀_m : Meromorphic c₀ := hN₀_m.fun_mul hD₀_m.fun_inv
  have hc₁_m : Meromorphic c₁ := hN₁_m.fun_mul hD₀_m.fun_inv
  have hc₂_m : Meromorphic c₂ := hN₂_m.fun_mul hD₀_m.fun_inv
  have hD₀_inv_sm : IsSmallError f (characteristic (fun z ↦ (D₀ z)⁻¹) ⊤) :=
    hsm_inv hD₀_m hD₀_sm
  have hc₀_sm : IsSmallError f (characteristic c₀ ⊤) :=
    hsm_mul hN₀_m hD₀_m.fun_inv hN₀_sm hD₀_inv_sm
  have hc₁_sm : IsSmallError f (characteristic c₁ ⊤) :=
    hsm_mul hN₁_m hD₀_m.fun_inv hN₁_sm hD₀_inv_sm
  have hc₂_sm : IsSmallError f (characteristic c₂ ⊤) :=
    hsm_mul hN₂_m hD₀_m.fun_inv hN₂_sm hD₀_inv_sm
  set w : ℂ → ℂ := fun z ↦ (deriv f z)⁻¹
  have hw_m : Meromorphic w := hdf_nc.meromorphic.fun_inv
  have hw_cube_eq : (fun z ↦ w z ^ 3) =ᶠ[codiscrete ℂ]
      fun z ↦ c₀ z + w z * (c₁ z + c₂ z * w z) := by
    filter_upwards [hdf_nc.meromorphic.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
        fun z _ ↦ hdf_nc.meromorphicOrderAt_ne_top z,
      hD₀_m.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hD₀_ntop z,
      hWb_η, hWa_η] with z hdfz hD₀z hWbz hWaz
    simp only [Pi.zero_apply] at hWbz hWaz
    have haWa_bWb : a * Wa z = -K_fn z := by
      dsimp [K_fn]
      have hsum : (a - b) * (a * Wa z + b * Wb z) = 0 := by
        linear_combination b * hWbz - a * hWaz
      have h0 := (mul_eq_zero.mp hsum).resolve_left (sub_ne_zero.mpr hab)
      linear_combination h0
    have hQa_expr : Qa z = A₀ z - K_fn z * w z := by
      have hd_lhs : HasDerivAt (fun u ↦ deriv f u - a) (deriv (deriv f) z) z :=
        (hdf.analyticAt z).differentiableAt.hasDerivAt.sub_const a
      have hd_rhs : HasDerivAt (fun u ↦ Qa u * (f u - a))
          (deriv Qa z * (f z - a) + Qa z * deriv f z) z :=
        (hQa_diff.analyticAt z).differentiableAt.hasDerivAt.fun_mul
          ((hf.analyticAt z).differentiableAt.hasDerivAt.sub_const a)
      have hfun_eq : (fun u ↦ deriv f u - a) = fun u ↦ Qa u * (f u - a) := funext hQa_eq
      rw [hfun_eq] at hd_lhs
      have hder := hd_lhs.unique hd_rhs
      have hWa_mul : deriv Qa z * (f z - a) = Wa z * (deriv f z - a) := by
        dsimp [Wa]
        rw [logDeriv_apply, div_mul_eq_mul_div, eq_div_iff (hQa_nz z)]
        linear_combination deriv Qa z * (hQa_eq z).symm
      rw [hWa_mul] at hder
      dsimp [A₀, η, w]
      rw [logDeriv_apply]
      field_simp [hdfz]
      linear_combination -hder + haWa_bWb
    have hQb_expr : Qb z = B₀ z + K_fn z * w z := by
      have hd_lhs : HasDerivAt (fun u ↦ deriv f u - b) (deriv (deriv f) z) z :=
        (hdf.analyticAt z).differentiableAt.hasDerivAt.sub_const b
      have hd_rhs : HasDerivAt (fun u ↦ Qb u * (f u - b))
          (deriv Qb z * (f z - b) + Qb z * deriv f z) z :=
        (hQb_diff.analyticAt z).differentiableAt.hasDerivAt.fun_mul
          ((hf.analyticAt z).differentiableAt.hasDerivAt.sub_const b)
      have hfun_eq : (fun u ↦ deriv f u - b) = fun u ↦ Qb u * (f u - b) := funext hQb_eq
      rw [hfun_eq] at hd_lhs
      have hder := hd_lhs.unique hd_rhs
      have hWb_mul : deriv Qb z * (f z - b) = Wb z * (deriv f z - b) := by
        dsimp [Wb]
        rw [logDeriv_apply, div_mul_eq_mul_div, eq_div_iff (hQb_nz z)]
        linear_combination deriv Qb z * (hQb_eq z).symm
      rw [hWb_mul] at hder
      dsimp [B₀, η, K_fn, w]
      rw [logDeriv_apply]
      field_simp [hdfz]
      linear_combination -hder
    have helim_f : Qa z * (1 - b * w z) - Qb z * (1 - a * w z) =
        (a - b) * w z * Qa z * Qb z := by
      have h1 := hQa_eq z
      have h2 := hQb_eq z
      have hfa : f z - a = (deriv f z - a) / Qa z := by
        rw [eq_div_iff (hQa_nz z), mul_comm]; exact h1.symm
      have hfb : f z - b = (deriv f z - b) / Qb z := by
        rw [eq_div_iff (hQb_nz z), mul_comm]; exact h2.symm
      have hdiff : (f z - b) - (f z - a) = a - b := by ring
      rw [hfa, hfb] at hdiff
      have hwf : deriv f z * w z = 1 := mul_inv_cancel₀ hdfz
      have hQa_ne := hQa_nz z
      have hQb_ne := hQb_nz z
      field_simp [hQa_ne, hQb_ne] at hdiff
      linear_combination w z * hdiff - (Qa z - Qb z) * hwf
    rw [hQa_expr, hQb_expr] at helim_f
    have hcubic : D₀ z * w z ^ 3 = N₀ z + w z * (N₁ z + N₂ z * w z) := by
      dsimp [D₀, N₀, N₁, N₂]
      linear_combination helim_f
    dsimp [c₀, c₁, c₂]
    rw [eq_comm]
    calc N₀ z * (D₀ z)⁻¹ + w z * (N₁ z * (D₀ z)⁻¹ + N₂ z * (D₀ z)⁻¹ * w z)
        = (N₀ z + w z * (N₁ z + N₂ z * w z)) * (D₀ z)⁻¹ := by ring
      _ = (D₀ z * w z ^ 3) * (D₀ z)⁻¹ := by rw [hcubic]
      _ = w z ^ 3 := by field_simp [hD₀z]
  have hw_small : IsSmallError f (characteristic w ⊤) := by
    have hX3 : (Polynomial.X ^ 3 : ℂ[X]) ≠ 0 := pow_ne_zero 3 Polynomial.X_ne_zero
    obtain ⟨C_v3, _, hv3⟩ := exists_abs_characteristic_polynomial_comp_sub_le hX3 hw_m
    have hdeg3 : ((Polynomial.X ^ 3 : ℂ[X]).natDegree : ℝ) = 3 := by simp
    refine isSmallError_of_eventually_le
      (((hc₀_sm.add hc₁_sm).add hc₂_sm).add (hf_nc.isSmallError_const (C_v3 + 2 * Real.log 2))) ?_
    filter_upwards [characteristic_add_top_eventuallyLE hc₀_m
        (hw_m.fun_mul (hc₁_m.fun_add (hc₂_m.fun_mul hw_m))),
      characteristic_add_top_eventuallyLE hc₁_m (hc₂_m.fun_mul hw_m),
      eventually_ge_atTop (1 : ℝ)] with r hr_add0 hr_add1 hr1
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hv := (abs_le.mp (hv3 r)).1
    rw [hdeg3] at hv
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hv
    have hcongr := characteristic_congr_codiscrete (a := ⊤) hw_cube_eq hr0
    have hmul1 := characteristic_mul_top_le_add hw_m
      (hc₁_m.fun_add (hc₂_m.fun_mul hw_m)) hr1
    have hmul2 := characteristic_mul_top_le_add hc₂_m hw_m hr1
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    simp only [Pi.add_apply] at hr_add0 hr_add1
    change characteristic (fun i ↦ w i * (c₁ i + c₂ i * w i)) ⊤ r ≤ _ at hmul1
    change characteristic (fun i ↦ c₂ i * w i) ⊤ r ≤ _ at hmul2
    change characteristic (c₀ + w * (c₁ + c₂ * w)) ⊤ r ≤ _ at hr_add0
    change characteristic (fun i ↦ c₁ i + c₂ i * w i) ⊤ r ≤ _ at hr_add1
    change characteristic (fun z ↦ w z ^ 3) ⊤ r =
      characteristic (c₀ + w * (c₁ + c₂ * w)) ⊤ r at hcongr
    linarith
  have hTdf_small : IsSmallError f (characteristic (deriv f) ⊤) := by
    let C_inv := max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
    refine isSmallError_of_eventually_le (hw_small.add (hf_nc.isSmallError_const C_inv)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hinv :=
      (abs_le.mp (characteristic_sub_characteristic_inv_le hdf_nc.meromorphic (R := r))).2
    have hfun : (deriv f)⁻¹ = w := rfl
    rw [hfun] at hinv
    rw [abs_of_nonneg (characteristic_nonneg hr1)]
    dsimp [C_inv]; linarith
  have hTf_small : IsSmallError f (characteristic f ⊤) :=
    isSmallError_congr ((hTdf_small.const_mul 2).sub h2Tdf_eq_Tf) (by ext r; ring)
  exact hf_tr.not_isSmallError_characteristic hTf_small

/-! ### Section 4: Public Rubel–Yang Uniqueness Theorems (`\label{t1.5}`) -/

/-- **Rubel–Yang two-value CM uniqueness theorem (`\label{t1.5}`, Rubel–Yang 1977, codiscrete
form)**: if a non-constant entire function `f : ℂ → ℂ` shares two distinct finite values `a, b : ℂ`
CM with `deriv f`, then `f =ᶠ[codiscrete ℂ] deriv f`. -/
theorem eventuallyEq_deriv_of_entire_of_sharesCM_two {f : ℂ → ℂ} (hf : IsNonConstantEntire f)
    {a b : ℂ} (hab : a ≠ b)
    (ha : SharesCM (a : WithTop ℂ) f (deriv f))
    (hb : SharesCM (b : WithTop ℂ) f (deriv f)) :
    f =ᶠ[codiscrete ℂ] deriv f := by
  by_contra hne
  have hdf_nc : IsNonConstantMeromorphic (deriv f) := (sharesCM_iff.mp ha).2.1
  rcases exists_eq_polynomial_eval_or_isTranscendental hf.differentiable with ⟨P, hP⟩ | hf_tr
  · subst hP
    exact false_of_polynomial_sharesCM hdf_nc ha
  · by_cases ha0 : a = 0
    · subst ha0
      exact false_of_transcendental_sharesCM_zero_and_nonzero
        hf.differentiable hf_tr hdf_nc hne hab.symm ha hb
    · by_cases hb0 : b = 0
      · subst hb0
        exact false_of_transcendental_sharesCM_zero_and_nonzero
          hf.differentiable hf_tr hdf_nc hne hab hb ha
      · exact false_of_transcendental_sharesCM_two_nonzero
          hf.differentiable hf_tr hdf_nc hne hab ha0 hb0 ha hb

/-- **Rubel–Yang two-value CM uniqueness theorem (`\label{t1.5}`, Rubel–Yang 1977)**: if a
non-constant entire function `f : ℂ → ℂ` shares two distinct finite values `a, b : ℂ` CM with
`deriv f`, then `f z = deriv f z` for every `z : ℂ`. -/
theorem eq_deriv_of_entire_of_sharesCM_two {f : ℂ → ℂ} (hf : IsNonConstantEntire f)
    {a b : ℂ} (hab : a ≠ b)
    (ha : SharesCM (a : WithTop ℂ) f (deriv f))
    (hb : SharesCM (b : WithTop ℂ) f (deriv f)) :
    ∀ z : ℂ, f z = deriv f z := by
  have hdf : Differentiable ℂ (deriv f) :=
    fun z ↦ (hf.differentiable.analyticAt z).deriv.differentiableAt
  exact eq_of_continuous_of_eventuallyEq_codiscrete
    hf.differentiable.continuous hdf.continuous
    (eventuallyEq_deriv_of_entire_of_sharesCM_two hf hab ha hb)

end Papers.arxiv_2107_12345

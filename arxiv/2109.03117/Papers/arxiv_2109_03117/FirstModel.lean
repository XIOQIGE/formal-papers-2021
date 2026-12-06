module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "An online bin-packing
   problem with an underlying ternary structure", arXiv:2109.03117 (2021-09-07),
   https://arxiv.org/abs/2109.03117. Original paper copyright (c) 2021 Helmut Prodinger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2109_03117.BinPackingWalks
public import Papers.arxiv_2109_03117.CubicKernel

import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# First Model: Kernel-Method Solution and Explicit Coefficients

Formalizes Section 2 (lines 186–350) of Helmut Prodinger, *"An online bin-packing problem with an
underlying ternary structure"* (`arXiv:2109.03117`): solving the rescaled cubic kernel equation via
`x`-adic evaluation at `U₁`, factoring numerator and denominator over `ℚ⟦x⟧` and `ℚ(√3)⟦s⟧`,
partial fractions over `ℚ(√3)⸨s⸩` and `[U^m]` extraction via Girard–Waring identities, explicit
`[x^N U^j]` and walk-probability formulas via Hermite–Lagrange inversion, `f_β`, and Section 2
statement discrepancies.

## Main declarations

* **x-adic evaluation**: `xAdicBoundedSubring`, `mem_xAdicBoundedSubring`,
  `C_mem_xAdicBoundedSubring`, `X_mem_xAdicBoundedSubring`, `firstRescaled_mem_xAdicBoundedSubring`,
  `evalXAdic`, `evalXAdic_def`, `coeff_evalXAdic`, `evalXAdic_C`, `evalXAdic_X`.
* **Kernel solution**: `two_mul_one_sub_three_cubicParam_mul_firstZeroSeriesX`,
  `firstZeroSeriesX_eq`, `firstStateSeries_zero_eq_expand`, `firstKernel_numerator_eq`,
  `firstRescaled_mul_quad_eq`, `firstRescaled_eq_mul_inv`, `firstRescaled_map_expand_eq`,
  `rescale_firstBivariate_eq_mul_inv`, `rescale_firstBivariate_map_expand_eq`.
* **Partial fractions & `[U^m]`**: `two_mul_cubicDiscSqrt_mul_invOfUnit_sigma_tau`,
  `partialFraction_laurentSeries`, `partialFraction_laurentSeries_mid`,
  `partialFraction_laurentSeries_sym`, `half_add_pow_cubicSigma_cubicTau`,
  `asym_geomSum_cubicSigma_cubicTau`, `coeff_asym_laurentSeries`, `coeff_invOfUnit_sigma_tau`,
  `coeff_inv_one_sub_sigma_mul_tau`, `coeff_invOfUnit_quad_rat`, `coeff_firstRescaled_eq_sum`,
  `X_pow_mul_firstStateSeries_eq`.
* **Explicit coefficients & `f_β`**: `intBinom`, `intBinom_def`, `intBinom_of_neg`,
  `intBinom_of_nonneg`, `intBinom_natCast`, `intBinom_zero_right`, `coeff_cubicParam_eq_sub_int`,
  `cubicParam_eq_mk_sum`, `cubicBadRoot_eq_mk_sum`, `coeff_coeff_firstRescaled_eq_sum`,
  `firstWalkProb_boxes_three_mul_sub_eq_sum`, `firstWalkProb_boxes_eq_sum`,
  `firstWalkProb_beta_three_mul_add_one`, `firstBeta_eq_mk`.
* **Section 2 errata**: `firstTheorem_printed_z_pow_N_counterexample`,
  `firstTheorem_printed_formula_counterexample`, `firstTheorem_printed_altSign_counterexample`,
  `firstBivariate_second_sum_bound_m_zero_counterexample`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2109.03117v1`), Section 2 (lines 186–350).
Formalization notes: line 220 omits `x^k`; line 224 omits `2/3` and `x^k`; line 284 writes
`0 ≤ k ≤ m/2` instead of `0 ≤ k ≤ (m-1)/2` (`3 ≠ 0` constant term at `m = 0`); lines 331–335
write `[z^N u^j]` instead of `[z^{3N-j} u^j]`, omit `(3/2)^j`, print `-3` instead of `+3`, and
omit `(-1)^k`.
-/

@[expose] public section

namespace Papers.arxiv_2109_03117

open scoped Papers.arxiv_2109_03117

open scoped PowerSeries LaurentSeries
open PowerSeries Finset.HasAntidiagonal

/-! ### x-Adic Bivariate Evaluation -/

section XAdicEval

private lemma cutoff_le_of_mem {A : Type*} [CommRing A] {F : PowerSeries A⟦X⟧}
    (hF : ∀ N : ℕ, ∃ J : ℕ, ∀ j ≥ J, coeff N (coeff j F) = 0) (N : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ n ≤ N, coeff n (coeff j F) = 0 := by
  classical
  refine ⟨(Finset.range (N + 1)).sup fun n ↦ Classical.choose (hF n), fun j hj n hn ↦ ?_⟩
  have hsup : Classical.choose (hF n) ≤ (Finset.range (N + 1)).sup
      fun k ↦ Classical.choose (hF k) :=
    Finset.le_sup (f := fun k ↦ Classical.choose (hF k)) (Finset.mem_range.mpr (by omega))
  exact Classical.choose_spec (hF n) j (hsup.trans hj)

private lemma coeff_mul_eq_zero_of_forall_le {A : Type*} [CommRing A] {f g : PowerSeries A} {N : ℕ}
    (hf : ∀ n ≤ N, coeff n f = 0) : coeff N (f * g) = 0 := by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum := mem_antidiagonal.mp hp; rw [hf p.1 (by omega), zero_mul]

private lemma coeff_mul_eq_zero_of_forall_le_right {A : Type*} [CommRing A] {f g : PowerSeries A}
    {N : ℕ} (hg : ∀ n ≤ N, coeff n g = 0) : coeff N (f * g) = 0 := by
  rw [mul_comm]; exact coeff_mul_eq_zero_of_forall_le hg

/-- Subring of `(PowerSeries A)⟦X⟧` whose inner `x`-coefficients eventually vanish in `X`-degree. -/
def xAdicBoundedSubring (A : Type*) [CommRing A] : Subring (PowerSeries (PowerSeries A)) where
  carrier := {F | ∀ N : ℕ, ∃ J : ℕ, ∀ j ≥ J, coeff N (coeff j F) = 0}
  zero_mem' _ := ⟨0, fun _ _ ↦ by simp⟩
  one_mem' _ := ⟨1, fun j hj ↦ by rw [coeff_one, ite_eq_right (by omega), map_zero]⟩
  neg_mem' hF N := by obtain ⟨J, hJ⟩ := hF N; exact ⟨J, fun j hj ↦ by simp [hJ j hj]⟩
  add_mem' hF hG N := by
    obtain ⟨JF, hJF⟩ := hF N; obtain ⟨JG, hJG⟩ := hG N
    exact ⟨max JF JG, fun j hj ↦ by rw [map_add, map_add,
      hJF j ((le_max_left _ _).trans hj), hJG j ((le_max_right _ _).trans hj), add_zero]⟩
  mul_mem' hF hG N := by
    obtain ⟨JF, hJF⟩ := cutoff_le_of_mem hF N; obtain ⟨JG, hJG⟩ := cutoff_le_of_mem hG N
    refine ⟨JF + JG, fun j hj ↦ ?_⟩; rw [coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; have hsum := mem_antidiagonal.mp hp
    by_cases hp1 : JF ≤ p.1
    · exact coeff_mul_eq_zero_of_forall_le (hJF p.1 hp1)
    · exact coeff_mul_eq_zero_of_forall_le_right (hJG p.2 (by omega))

@[simp] theorem mem_xAdicBoundedSubring {A : Type*} [CommRing A] {F : PowerSeries (PowerSeries A)} :
    F ∈ xAdicBoundedSubring A ↔ ∀ N : ℕ, ∃ J : ℕ, ∀ j ≥ J, coeff N (coeff j F) = 0 := Iff.rfl

/-- Every constant outer series `C f` belongs to `xAdicBoundedSubring A`. -/
theorem C_mem_xAdicBoundedSubring {A : Type*} [CommRing A] (f : PowerSeries A) :
    C f ∈ xAdicBoundedSubring A := fun _ ↦
  ⟨1, fun j hj ↦ by rw [coeff_C, ite_eq_right (by omega), map_zero]⟩

/-- The outer indeterminate `X` belongs to `xAdicBoundedSubring A`. -/
theorem X_mem_xAdicBoundedSubring (A : Type*) [CommRing A] :
    (X : PowerSeries (PowerSeries A)) ∈ xAdicBoundedSubring A := fun _ ↦
  ⟨2, fun j hj ↦ by rw [coeff_X, ite_eq_right (by omega), map_zero]⟩

/-- The rescaled bivariate generating series `firstRescaled` lies in `xAdicBoundedSubring ℚ`. -/
theorem firstRescaled_mem_xAdicBoundedSubring : firstRescaled ∈ xAdicBoundedSubring ℚ := fun N ↦
  ⟨2 * N + 1, fun _ hj ↦ firstRescaled_coeff_eq_zero_of_two_mul_lt (by omega)⟩

private lemma exists_eval_cutoff {A : Type*} [CommRing A] (F : xAdicBoundedSubring A) (N : ℕ) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ n ≤ N, ∀ (r : PowerSeries A),
      coeff n (coeff j (F : PowerSeries A⟦X⟧) * r ^ j) = 0 := by
  obtain ⟨J, hJ⟩ := cutoff_le_of_mem (mem_xAdicBoundedSubring.mp F.2) N
  exact ⟨J, fun j hj n hn r ↦ coeff_mul_eq_zero_of_forall_le fun m hm ↦ hJ j hj m (hm.trans hn)⟩

private lemma coeff_eval_finsum_eq_sum {A : Type*} [CommRing A] (r : PowerSeries A)
    (F : xAdicBoundedSubring A) (N M : ℕ)
    (hM : ∀ j ≥ M, ∀ n ≤ N, coeff n (coeff j (F : PowerSeries A⟦X⟧) * r ^ j) = 0) :
    (∑ᶠ j : ℕ, coeff N (coeff j (F : PowerSeries A⟦X⟧) * r ^ j)) =
      ∑ j ∈ Finset.range M, coeff N (coeff j (F : PowerSeries A⟦X⟧) * r ^ j) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hlt; exact hj (hM j (not_lt.mp hlt) N le_rfl)

private lemma sum_range_add_antidiagonal_eq_product {A : Type*} [CommRing A]
    (JF JG : ℕ) (g : ℕ → ℕ → A) (hg : ∀ a b, JF ≤ a ∨ JG ≤ b → g a b = 0) :
    ∑ j ∈ Finset.range (JF + JG), ∑ p ∈ antidiagonal j, g p.1 p.2 =
      ∑ a ∈ Finset.range JF, ∑ b ∈ Finset.range JG, g a b := by
  have hinner : ∀ j ∈ Finset.range (JF + JG), ∑ p ∈ antidiagonal j, g p.1 p.2 =
      ∑ p ∈ (antidiagonal j).filter (fun p ↦ p.1 < JF ∧ p.2 < JG), g p.1 p.2 := fun j _ ↦
    (Finset.sum_filter_of_ne fun p _ hp ↦ by by_contra hlt; exact hp (hg p.1 p.2 (by omega))).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_sigma' (Finset.range (JF + JG))
      (fun j ↦ (antidiagonal j).filter (fun p ↦ p.1 < JF ∧ p.2 < JG)) (fun _ p ↦ g p.1 p.2),
    ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ x.2) (fun p ↦ ⟨p.1 + p.2, p⟩) (fun x hx ↦ ?_) (fun p hp ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.2.2.1, Finset.mem_range.mpr hx.2.2.2⟩
  · simp only [Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
      Finset.mem_filter.mpr ⟨mem_antidiagonal.mpr rfl, hp⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_filter, mem_antidiagonal] at hx
    exact Sigma.ext hx.2.1 (by simp)

/-- `x`-adic evaluation homomorphism `xAdicBoundedSubring A →+* PowerSeries A` substituting an
arbitrary `r : PowerSeries A` for the outer indeterminate `X`. -/
noncomputable def evalXAdic {A : Type*} [CommRing A] (r : PowerSeries A) :
    xAdicBoundedSubring A →+* PowerSeries A where
  toFun F := mk fun N ↦ ∑ᶠ j : ℕ, coeff N (coeff j (F : PowerSeries A⟦X⟧) * r ^ j)
  map_one' := by
    ext N; rw [coeff_mk]
    have h1 : ∀ j ≥ 1, ∀ n ≤ N, coeff n (coeff j ((1 : xAdicBoundedSubring A) :
        PowerSeries A⟦X⟧) * r ^ j) = 0 := fun j hj _ _ ↦ by
      rw [Subring.coe_one, coeff_one, ite_eq_right (by omega), zero_mul, map_zero]
    rw [coeff_eval_finsum_eq_sum r 1 N 1 h1, Finset.sum_range_one, Subring.coe_one, coeff_one,
      ite_eq_left rfl, pow_zero, mul_one, coeff_one]
  map_zero' := by ext N; simp
  map_add' F G := by
    ext N; obtain ⟨JF, hJF⟩ := exists_eval_cutoff F N; obtain ⟨JG, hJG⟩ := exists_eval_cutoff G N
    have hFG : ∀ j ≥ max JF JG, ∀ n ≤ N, coeff n (coeff j ((F + G : xAdicBoundedSubring A) :
        PowerSeries A⟦X⟧) * r ^ j) = 0 := fun j hj n hn ↦ by
      rw [Subring.coe_add, map_add, add_mul, map_add, hJF j ((le_max_left _ _).trans hj) n hn r,
        hJG j ((le_max_right _ _).trans hj) n hn r, add_zero]
    rw [coeff_mk, coeff_eval_finsum_eq_sum r (F + G) N (max JF JG) hFG, map_add, coeff_mk,
      coeff_mk, coeff_eval_finsum_eq_sum r F N (max JF JG) (fun j hj n hn ↦
        hJF j ((le_max_left _ _).trans hj) n hn r), coeff_eval_finsum_eq_sum r G N (max JF JG)
        (fun j hj n hn ↦ hJG j ((le_max_right _ _).trans hj) n hn r), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Subring.coe_add, map_add, add_mul, map_add]
  map_mul' F G := by
    ext N; obtain ⟨JF, hJF⟩ := exists_eval_cutoff F N; obtain ⟨JG, hJG⟩ := exists_eval_cutoff G N
    have hmul_j : ∀ j, coeff j ((F * G : xAdicBoundedSubring A) : PowerSeries A⟦X⟧) =
        ∑ p ∈ antidiagonal j, coeff p.1 (F : PowerSeries A⟦X⟧) * coeff p.2 (G : PowerSeries A⟦X⟧) :=
      fun j ↦ by rw [Subring.coe_mul, coeff_mul]
    have hFG : ∀ j ≥ JF + JG, ∀ n ≤ N,
        coeff n (coeff j ((F * G : xAdicBoundedSubring A) : PowerSeries A⟦X⟧) * r ^ j) = 0 := by
      intro j hj n hn; rw [hmul_j j, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_; have hsum := mem_antidiagonal.mp hp
      rw [← hsum, pow_add, show coeff p.1 (F : PowerSeries A⟦X⟧) * coeff p.2 (G : PowerSeries A⟦X⟧)
          * (r ^ p.1 * r ^ p.2) = (coeff p.1 (F : PowerSeries A⟦X⟧) * r ^ p.1) *
          (coeff p.2 (G : PowerSeries A⟦X⟧) * r ^ p.2) by ring]
      by_cases hp1 : JF ≤ p.1
      · exact coeff_mul_eq_zero_of_forall_le fun m hm ↦ hJF p.1 hp1 m (hm.trans hn) r
      · exact coeff_mul_eq_zero_of_forall_le_right fun m hm ↦ hJG p.2 (by omega) m (hm.trans hn) r
    rw [coeff_mk, coeff_eval_finsum_eq_sum r (F * G) N (JF + JG) hFG, coeff_mul]
    have hq : ∀ q ∈ antidiagonal N, coeff q.1 (mk fun n ↦ ∑ᶠ j : ℕ, coeff n (coeff j
          (F : PowerSeries A⟦X⟧) * r ^ j)) * coeff q.2 (mk fun n ↦ ∑ᶠ j : ℕ, coeff n
          (coeff j (G : PowerSeries A⟦X⟧) * r ^ j)) =
        (∑ a ∈ Finset.range JF, coeff q.1 (coeff a (F : PowerSeries A⟦X⟧) * r ^ a)) *
          (∑ b ∈ Finset.range JG, coeff q.2 (coeff b (G : PowerSeries A⟦X⟧) * r ^ b)) := by
      intro q hqm; have hsumq := mem_antidiagonal.mp hqm
      rw [coeff_mk, coeff_mk, coeff_eval_finsum_eq_sum r F q.1 JF (fun j hj m hm ↦
        hJF j hj m (by omega) r), coeff_eval_finsum_eq_sum r G q.2 JG
          (fun j hj m hm ↦ hJG j hj m (by omega) r)]
    have hprod : (∑ q ∈ antidiagonal N, coeff q.1 (mk fun n ↦ ∑ᶠ j : ℕ, coeff n (coeff j
          (F : PowerSeries A⟦X⟧) * r ^ j)) * coeff q.2 (mk fun n ↦ ∑ᶠ j : ℕ, coeff n
          (coeff j (G : PowerSeries A⟦X⟧) * r ^ j))) =
        ∑ a ∈ Finset.range JF, ∑ b ∈ Finset.range JG, coeff N ((coeff a (F : PowerSeries A⟦X⟧) *
          r ^ a) * (coeff b (G : PowerSeries A⟦X⟧) * r ^ b)) := by
      rw [Finset.sum_congr rfl hq]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ (coeff_mul N _ _).symm
    rw [hprod, ← sum_range_add_antidiagonal_eq_product JF JG (fun a b ↦ coeff N ((coeff a
        (F : PowerSeries A⟦X⟧) * r ^ a) * (coeff b (G : PowerSeries A⟦X⟧) * r ^ b))) fun a b hab ↦
      hab.elim (fun ha ↦ coeff_mul_eq_zero_of_forall_le fun m hm ↦ hJF a ha m hm r)
        (fun hb ↦ coeff_mul_eq_zero_of_forall_le_right fun m hm ↦ hJG b hb m hm r)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hmul_j j, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [← mem_antidiagonal.mp hp, pow_add]; ring_nf

/-- Definitional formula for `evalXAdic`. -/
theorem evalXAdic_def {A : Type*} [CommRing A] (r : PowerSeries A) :
    ⇑(evalXAdic r) = fun F : xAdicBoundedSubring A ↦
      mk fun N ↦ ∑ᶠ j : ℕ, coeff N (coeff j (F : PowerSeries A⟦X⟧) * r ^ j) := rfl

/-- The `N`-th inner coefficient of `evalXAdic r F`. -/
@[simp] theorem coeff_evalXAdic {A : Type*} [CommRing A] (r : PowerSeries A)
    (F : xAdicBoundedSubring A) (N : ℕ) :
    coeff N (evalXAdic r F) = ∑ᶠ j : ℕ, coeff N (coeff j (F : PowerSeries A⟦X⟧) * r ^ j) := by
  rw [evalXAdic_def, coeff_mk]

/-- `evalXAdic r` sends constant outer series `C f` to `f`. -/
@[simp] theorem evalXAdic_C {A : Type*} [CommRing A] (r f : PowerSeries A) :
    evalXAdic r ⟨C f, C_mem_xAdicBoundedSubring f⟩ = f := by
  ext N; rw [coeff_evalXAdic, coeff_eval_finsum_eq_sum r ⟨C f, C_mem_xAdicBoundedSubring f⟩ N 1
    (fun j hj _ _ ↦ by rw [coeff_C, ite_eq_right (by omega), zero_mul, map_zero]),
    Finset.sum_range_one, coeff_C, ite_eq_left rfl, pow_zero, mul_one]

/-- `evalXAdic r` sends the outer indeterminate `X` to `r`. -/
@[simp] theorem evalXAdic_X {A : Type*} [CommRing A] (r : PowerSeries A) :
    evalXAdic r ⟨X, X_mem_xAdicBoundedSubring A⟩ = r := by
  ext N; rw [coeff_evalXAdic, coeff_eval_finsum_eq_sum r ⟨X, X_mem_xAdicBoundedSubring A⟩ N 2
    (fun j hj _ _ ↦ by rw [coeff_X, ite_eq_right (by omega), zero_mul, map_zero]),
    Finset.sum_range_succ, Finset.sum_range_one, coeff_X, ite_eq_right zero_ne_one, zero_mul,
    map_zero, zero_add, coeff_X, ite_eq_left rfl, one_mul, pow_one]

end XAdicEval

/-! ### Solving the Kernel Equation for `f₀` and `F(u)` -/

section KernelSolution

private lemma X_mul_cubicBadRoot_sq : X * cubicBadRoot ^ 2 = 3 * cubicParam := by
  rw [cubicBadRoot_def, smul_eq_C_mul]
  have hdef := cubicParam_defining_eq; rw [smul_eq_C_mul] at hdef; rw [← hdef]
  calc _ = C ((27 / 4 : ℚ) * (2 / 3) ^ 2) * cubicParam *
          ((1 - cubicParam) * (1 - cubicParam)⁻¹) ^ 2 := by rw [mul_pow, ← map_pow, map_mul]; ring
    _ = 3 * cubicParam := by rw [PowerSeries.mul_inv_cancel _ (by simp), one_pow, mul_one,
        show (27 / 4 : ℚ) * (2 / 3 : ℚ) ^ 2 = 3 by norm_num, map_ofNat]

private lemma three_mul_cubicBadRoot : (3 : ℚ⟦X⟧) * cubicBadRoot = 2 * (1 - cubicParam)⁻¹ := by
  rw [cubicBadRoot_def, smul_eq_C_mul, ← mul_assoc, ← map_ofNat C 3, ← map_mul,
    show (3 : ℚ) * (2 / 3 : ℚ) = 2 by norm_num, map_ofNat]

/-- Clearing the kernel equation at `U₁ = cubicBadRoot` yields
`2 * (1 - 3 * cubicParam) * firstZeroSeriesX = 2 * (1 - cubicParam)⁻¹`. -/
theorem two_mul_one_sub_three_cubicParam_mul_firstZeroSeriesX :
    2 * (1 - 3 * cubicParam) * firstZeroSeriesX = 2 * (1 - cubicParam)⁻¹ := by
  let xEl : xAdicBoundedSubring ℚ := ⟨C X, C_mem_xAdicBoundedSubring _⟩
  let XEl : xAdicBoundedSubring ℚ := ⟨X, X_mem_xAdicBoundedSubring ℚ⟩
  let f0El : xAdicBoundedSubring ℚ := ⟨C firstZeroSeriesX, C_mem_xAdicBoundedSubring _⟩
  let FEl : xAdicBoundedSubring ℚ := ⟨firstRescaled, firstRescaled_mem_xAdicBoundedSubring⟩
  have hev := congrArg (evalXAdic cubicBadRoot) (Subtype.ext firstRescaled_kernel_eq :
    (xEl * XEl ^ 3 - 3 * XEl + 2) * FEl = -3 * XEl - 2 * xEl * XEl ^ 2 * f0El + 2 * f0El)
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, evalXAdic_C, evalXAdic_X,
    xEl, XEl, f0El, FEl] at hev
  have hfac := firstKernel_factorization_rat (RingHom.id ℚ⟦X⟧) cubicBadRoot
  simp only [RingHom.id_apply, sub_self, mul_zero, zero_mul] at hfac; rw [hfac, zero_mul] at hev
  have hev' : 3 * cubicBadRoot = 2 * firstZeroSeriesX -
      2 * (X * cubicBadRoot ^ 2) * firstZeroSeriesX := by linear_combination hev
  rw [three_mul_cubicBadRoot, X_mul_cubicBadRoot_sq] at hev'; linear_combination -hev'

/-- Explicit closed form for `f₀` in `x = z^3`: `firstZeroSeriesX = (1 - t)⁻¹ * (1 - 3t)⁻¹`. -/
theorem firstZeroSeriesX_eq : firstZeroSeriesX = (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ := by
  have h2 : (2 : ℚ⟦X⟧) * ((1 - 3 * cubicParam) * firstZeroSeriesX) =
      (2 : ℚ⟦X⟧) * (1 - cubicParam)⁻¹ := by
    simpa [mul_assoc] using two_mul_one_sub_three_cubicParam_mul_firstZeroSeriesX
  have hmul : (1 - 3 * cubicParam) * firstZeroSeriesX = (1 - cubicParam)⁻¹ := by
    have hinv := congrArg (C (1 / 2 : ℚ) * ·) h2
    simp only [← mul_assoc, ← map_ofNat C 2, ← map_mul] at hinv; norm_num at hinv; exact hinv
  calc _ = ((1 - 3 * cubicParam)⁻¹ * (1 - 3 * cubicParam)) * firstZeroSeriesX := by
        rw [PowerSeries.inv_mul_cancel _ (by simp), one_mul]
    _ = (1 - 3 * cubicParam)⁻¹ * ((1 - 3 * cubicParam) * firstZeroSeriesX) := by ring
    _ = _ := by rw [hmul, mul_comm]

/-- Explicit closed form for `f₀(z)` expanded in `x = z^3`. -/
theorem firstStateSeries_zero_eq_expand :
    firstStateSeries 0 =
      expand 3 (Nat.succ_ne_zero 2) ((1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) := by
  rw [← expand_firstZeroSeriesX, firstZeroSeriesX_eq]

/-- Numerator factorization canceling the root `U₁ = cubicBadRoot` in `firstRescaled_kernel_eq`. -/
theorem firstKernel_numerator_eq :
    -3 * X - 2 * C X * X ^ 2 * C firstZeroSeriesX + 2 * C firstZeroSeriesX =
      (X - C cubicBadRoot) * (C ((1 - 3 * cubicParam)⁻¹) *
        (-3 + C ((27 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X)) := by
  have hc0 : 2 * firstZeroSeriesX = 3 * cubicBadRoot * (1 - 3 * cubicParam)⁻¹ := by
    rw [firstZeroSeriesX_eq, three_mul_cubicBadRoot]; ring
  have hc1 : -3 = (1 - 3 * cubicParam)⁻¹ *
      (-3 - cubicBadRoot * ((27 / 2 : ℚ) • (cubicParam * (cubicParam - 1)))) := by
    have hmul : cubicBadRoot * ((27 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) =
        -9 * cubicParam := by
      rw [cubicBadRoot_def, smul_eq_C_mul, smul_eq_C_mul]
      calc _ = C ((2 / 3 : ℚ) * (27 / 2 : ℚ)) * (-(cubicParam * ((1 - cubicParam) *
              (1 - cubicParam)⁻¹))) := by rw [map_mul]; ring
        _ = _ := by rw [PowerSeries.mul_inv_cancel _ (by simp), mul_one,
            show (2 / 3 : ℚ) * (27 / 2 : ℚ) = 9 by norm_num, map_ofNat]; ring
    rw [hmul]; conv_lhs => rw [show (-3 : ℚ⟦X⟧) = (1 - 3 * cubicParam)⁻¹ * (1 - 3 * cubicParam) *
      (-3) by rw [PowerSeries.inv_mul_cancel _ (by simp), one_mul]]
    ring
  have hc2 : -2 * X * firstZeroSeriesX =
      (1 - 3 * cubicParam)⁻¹ * ((27 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) := by
    have hdef := cubicParam_defining_eq; rw [smul_eq_C_mul] at hdef
    rw [firstZeroSeriesX_eq, ← hdef, smul_eq_C_mul]
    calc _ = (1 - 3 * cubicParam)⁻¹ * (-2 * C (27 / 4 : ℚ) * cubicParam * (1 - cubicParam) *
            ((1 - cubicParam) * (1 - cubicParam)⁻¹)) := by ring
      _ = _ := by rw [PowerSeries.mul_inv_cancel _ (by simp), mul_one,
          show (-2 : ℚ⟦X⟧) * C (27 / 4 : ℚ) = -C (27 / 2 : ℚ) by
            rw [← map_ofNat C 2, neg_mul, ← map_mul]; norm_num]; ring
  have hC0 := congrArg C hc0; have hC1 := congrArg C hc1; have hC2 := congrArg C hc2
  simp only [map_mul, map_sub, map_neg, map_ofNat] at hC0 hC1 hC2
  linear_combination X ^ 2 * hC2 + X * hC1 + hC0

/-- Rational quadratic equation for `firstRescaled` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem firstRescaled_mul_quad_eq :
    (1 - C ((3 / 2 : ℚ) • cubicParam) * X +
        C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) * firstRescaled =
      C ((1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) *
        (1 - C ((9 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X) := by
  have hkern := firstRescaled_kernel_eq
  rw [firstKernel_factorization_rat C X, firstKernel_numerator_eq] at hkern
  have hXne : (X - C cubicBadRoot : PowerSeries ℚ⟦X⟧) ≠ 0 := fun h ↦ by
    have h1 := congrArg (coeff 1) h; simp at h1
  have hcancel1 := mul_left_cancel₀ hXne (by linear_combination hkern :
    (X - C cubicBadRoot) * ((-3 : PowerSeries ℚ⟦X⟧) * C (1 - cubicParam) * (1 - C ((3 / 2 : ℚ) •
        cubicParam) * X + C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) *
      firstRescaled) = (X - C cubicBadRoot) * (C ((1 - 3 * cubicParam)⁻¹) *
        (-3 + C ((27 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X)))
  have h3ne : (-3 : PowerSeries ℚ⟦X⟧) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f ↦ coeff 0 (coeff 0 f)) h; simp [map_ofNat] at h0
  have hfac3 : C ((1 - 3 * cubicParam)⁻¹) *
        (-3 + C ((27 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X) =
      (-3 : PowerSeries ℚ⟦X⟧) * (C ((1 - 3 * cubicParam)⁻¹) *
        (1 - C ((9 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X)) := by
    simp only [smul_eq_C_mul, map_mul]
    rw [show C (C (27 / 2 : ℚ)) = (-3 : PowerSeries ℚ⟦X⟧) * (-C (C (9 / 2 : ℚ))) by
      rw [← map_ofNat C 3, ← map_ofNat C 3, neg_mul_neg, ← map_mul, ← map_mul]; norm_num]; ring
  have hcancel2 := mul_left_cancel₀ h3ne (by rw [← hfac3]; linear_combination hcancel1 :
    (-3 : PowerSeries ℚ⟦X⟧) * (C (1 - cubicParam) * (1 - C ((3 / 2 : ℚ) • cubicParam) * X +
        C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) * firstRescaled) =
      (-3 : PowerSeries ℚ⟦X⟧) * (C ((1 - 3 * cubicParam)⁻¹) *
        (1 - C ((9 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X)))
  have hmul := congrArg (C ((1 - cubicParam)⁻¹) * ·) hcancel2
  calc _ = C ((1 - cubicParam)⁻¹) * (C (1 - cubicParam) * ((1 - C ((3 / 2 : ℚ) • cubicParam) * X +
            C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) * firstRescaled)) := by
        rw [← mul_assoc, ← mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp),
          map_one, one_mul]
    _ = _ := by rw [← mul_assoc _ _ firstRescaled, hmul, ← mul_assoc, ← map_mul]

private lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {Q : PowerSeries R} (hQ : constantCoeff Q = 1) :
    map f (invOfUnit Q 1) = invOfUnit (map f Q) 1 := by
  have hQ' : constantCoeff (map f Q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hQ,
      map_one]
  have hmul : map f (invOfUnit Q 1) * map f Q = 1 := by
    rw [← map_mul, invOfUnit_mul Q 1 (by simpa using hQ), map_one]
  calc _ = map f (invOfUnit Q 1) * (map f Q * invOfUnit (map f Q) 1) := by
        rw [mul_invOfUnit _ 1 (by simpa using hQ'), mul_one]
    _ = _ := by rw [← mul_assoc, hmul, one_mul]

/-- Rational factored formula for `firstRescaled` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem firstRescaled_eq_mul_inv :
    firstRescaled = C ((1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) *
        (1 - C ((9 / 2 : ℚ) • (cubicParam * (cubicParam - 1))) * X) *
        invOfUnit (1 - C ((3 / 2 : ℚ) • cubicParam) * X +
          C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) 1 := by
  let Q : PowerSeries ℚ⟦X⟧ :=
    1 - C ((3 / 2 : ℚ) • cubicParam) * X + C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2
  have hmul := congrArg (· * invOfUnit Q 1) firstRescaled_mul_quad_eq
  calc _ = (Q * invOfUnit Q 1) * firstRescaled := by
        rw [mul_invOfUnit Q 1 (by simp [Q]), one_mul]
    _ = (Q * firstRescaled) * invOfUnit Q 1 := by ring
    _ = _ := hmul

private lemma map_inv_one_sub_smul {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {t : K⟦X⟧} (ht : constantCoeff t = 0) (c : K) :
    ((1 - c • t)⁻¹).map f = (1 - f c • t.map f)⁻¹ := by
  have h0 : constantCoeff (1 - f c • t.map f) = 1 := by
    rw [map_sub, map_one, smul_eq_C_mul, map_mul, ← coeff_zero_eq_constantCoeff_apply (t.map f),
      coeff_map, coeff_zero_eq_constantCoeff_apply, ht, map_zero, mul_zero, sub_zero]
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by rw [h0]; exact one_ne_zero)).mpr ?_
  rw [← show (1 - c • t).map f = 1 - f c • t.map f by simp [smul_eq_C_mul],
    ← map_mul, PowerSeries.inv_mul_cancel _ (by simp [ht]), map_one]

private lemma expand_inv_one_sub_smul {p : ℕ} (hp : p ≠ 0) {K : Type*} [Field K] {t : K⟦X⟧}
    (ht : constantCoeff t = 0) (c : K) :
    expand p hp ((1 - c • t)⁻¹) = (1 - c • expand p hp t)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · rw [show 1 - c • expand p hp t = expand p hp (1 - c • t) by
      simp only [map_sub, map_one, smul_eq_C_mul, map_mul, expand_C], constantCoeff_expand]
    simp [ht]
  · rw [show 1 - c • expand p hp t = expand p hp (1 - c • t) by
      simp only [map_sub, map_one, smul_eq_C_mul, map_mul, expand_C],
      ← map_mul, PowerSeries.inv_mul_cancel _ (by simp [ht]), map_one]

/-- Complete kernel-method formula for `firstRescaled` lifted to `ℚ(√3)⟦s⟧` (`s^2 = x`). -/
theorem firstRescaled_map_expand_eq :
    firstRescaled.map ((expand 2 (Nat.succ_ne_zero 1)).toRingHom.comp
        (map (algebraMap ℚ SqrtThreeField))) =
      C ((1 - cubicParamS)⁻¹ * (1 - 3 * cubicParamS)⁻¹) *
        (1 - C ((9 / 2 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1))) * X) *
        invOfUnit ((1 - C cubicSigma * X) * (1 - C cubicTau * X)) 1 := by
  let ι : ℚ⟦X⟧ →+* SqrtThreeField⟦X⟧ :=
    (expand 2 (Nat.succ_ne_zero 1)).toRingHom.comp (map (algebraMap ℚ SqrtThreeField))
  have hι_smul (q : ℚ) (f : ℚ⟦X⟧) : ι (q • f) = (algebraMap ℚ SqrtThreeField q) • ι f := by
    simp [ι, smul_eq_C_mul, expand_C]
  have h0S : constantCoeff (cubicParam.map (algebraMap ℚ SqrtThreeField)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_cubicParam, map_zero]
  have hι1 : ι ((1 - cubicParam)⁻¹) = (1 - cubicParamS)⁻¹ := by
    dsimp only [ι]; rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      show (1 - cubicParam : ℚ⟦X⟧) = 1 - (1 : ℚ) • cubicParam by simp,
      map_inv_one_sub_smul _ constantCoeff_cubicParam 1,
      expand_inv_one_sub_smul (Nat.succ_ne_zero 1) h0S]; simp [cubicParamS_def]
  have hι3 : ι ((1 - 3 * cubicParam)⁻¹) = (1 - 3 * cubicParamS)⁻¹ := by
    dsimp only [ι]; rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      show (3 : ℚ⟦X⟧) * cubicParam = (3 : ℚ) • cubicParam by rw [smul_eq_C_mul, map_ofNat],
      map_inv_one_sub_smul _ constantCoeff_cubicParam 3,
      expand_inv_one_sub_smul (Nat.succ_ne_zero 1) h0S]
    simp [cubicParamS_def, smul_eq_C_mul, map_ofNat]
  have hres := congrArg (map ι) firstRescaled_eq_mul_inv
  rw [map_mul, map_mul, map_invOfUnit_one ι (by simp)] at hres
  simp only [map_sub, map_add, map_one, map_mul, map_pow, map_C, map_X, hι_smul,
    show ι cubicParam = cubicParamS from rfl, hι1, hι3,
    show algebraMap ℚ SqrtThreeField (9 / 2 : ℚ) = (9 / 2 : SqrtThreeField) by norm_num,
    show algebraMap ℚ SqrtThreeField (3 / 2 : ℚ) = (3 / 2 : SqrtThreeField) by norm_num,
    show algebraMap ℚ SqrtThreeField (9 / 4 : ℚ) = (9 / 4 : SqrtThreeField) by norm_num] at hres
  rw [← map_mul C, ← one_sub_sigma_mul_one_sub_tau C X] at hres; exact hres

/-- Rational `(u, z)` form of `F(z U, z)` via `rescale_firstBivariate_eq_map_expand`. -/
theorem rescale_firstBivariate_eq_mul_inv :
    let e3 : ℚ⟦X⟧ →+* ℚ⟦X⟧ := (expand 3 (Nat.succ_ne_zero 2)).toRingHom
    let tZ : ℚ⟦X⟧ := e3 cubicParam
    rescale X firstBivariate =
      C ((1 - tZ)⁻¹ * (1 - 3 * tZ)⁻¹) * (1 - C ((9 / 2 : ℚ) • (tZ * (tZ - 1))) * X) *
        invOfUnit (1 - C ((3 / 2 : ℚ) • tZ) * X + C ((9 / 4 : ℚ) • (tZ * (tZ - 1))) * X ^ 2) 1 := by
  intro e3 tZ
  have he_inv1 : e3 ((1 - cubicParam)⁻¹) = (1 - tZ)⁻¹ := by
    simpa [e3, tZ] using
      expand_inv_one_sub_smul (Nat.succ_ne_zero 2) constantCoeff_cubicParam (1 : ℚ)
  have he_inv3 : e3 ((1 - 3 * cubicParam)⁻¹) = (1 - 3 * tZ)⁻¹ := by
    simpa [e3, tZ, smul_eq_C_mul, map_ofNat] using
      expand_inv_one_sub_smul (Nat.succ_ne_zero 2) constantCoeff_cubicParam (3 : ℚ)
  have he_smul (q : ℚ) (f : ℚ⟦X⟧) : e3 (q • f) = q • e3 f := by simp [e3, smul_eq_C_mul, expand_C]
  rw [rescale_firstBivariate_eq_map_expand]
  have hres := congrArg (map e3) firstRescaled_eq_mul_inv
  rw [map_mul, map_mul, map_invOfUnit_one e3 (by simp)] at hres
  simp only [map_sub, map_add, map_one, map_mul, map_pow, map_C, map_X, he_smul, he_inv1,
    he_inv3] at hres
  rw [← map_mul C] at hres; exact hres

/-- Factored `(u, w)` form (`z = w^2`, `s = w^3`, `z^3 = w^6`) of `F(z U, z)` over `ℚ(√3)⟦w⟧`. -/
theorem rescale_firstBivariate_map_expand_eq :
    let e2 : ℚ⟦X⟧ →+* SqrtThreeField⟦X⟧ :=
      (expand 2 (Nat.succ_ne_zero 1)).toRingHom.comp (map (algebraMap ℚ SqrtThreeField))
    let e3S : SqrtThreeField⟦X⟧ →+* SqrtThreeField⟦X⟧ := (expand 3 (Nat.succ_ne_zero 2)).toRingHom
    (rescale X firstBivariate).map e2 =
      C ((1 - e3S cubicParamS)⁻¹ * (1 - 3 * e3S cubicParamS)⁻¹) *
        (1 - C ((9 / 2 : SqrtThreeField) • (e3S cubicParamS * (e3S cubicParamS - 1))) * X) *
        invOfUnit ((1 - C (e3S cubicSigma) * X) * (1 - C (e3S cubicTau) * X)) 1 := by
  intro e2 e3S
  have hcomm : e2.comp (expand 3 (Nat.succ_ne_zero 2)).toRingHom = e3S.comp e2 := by
    ext f n; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e2, e3S,
      coeff_expand, coeff_map]
    by_cases h2 : 2 ∣ n <;> by_cases h3 : 3 ∣ n
    · simp [h2, h3, show 2 ∣ n / 3 by omega, show 3 ∣ n / 2 by omega,
        Nat.div_div_eq_div_mul, mul_comm 2 3]
    · simp [h2, h3, show ¬ 3 ∣ n / 2 from fun hd ↦ h3 (by omega)]
    · simp [h2, h3, show ¬ 2 ∣ n / 3 from fun hd ↦ h2 (by omega)]
    · simp [h2, h3]
  have hcomp := congrArg (· firstRescaled) (map_comp (expand 3 (Nat.succ_ne_zero 2)).toRingHom e2)
  have hcomp2 := congrArg (· firstRescaled) (map_comp e2 e3S)
  simp only [RingHom.comp_apply] at hcomp hcomp2
  rw [rescale_firstBivariate_eq_map_expand, ← hcomp, hcomm, hcomp2, firstRescaled_map_expand_eq,
    map_mul, map_mul, map_invOfUnit_one e3S (by simp)]
  simp only [map_sub, map_one, map_mul, map_C, map_X,
    show ∀ (q : SqrtThreeField) (f : SqrtThreeField⟦X⟧), e3S (q • f) = q • e3S f from
      fun q f ↦ by simp [e3S, smul_eq_C_mul, expand_C]]
  have he_inv1 : e3S ((1 - cubicParamS)⁻¹) = (1 - e3S cubicParamS)⁻¹ := by
    simpa [e3S] using
      expand_inv_one_sub_smul (Nat.succ_ne_zero 2) constantCoeff_cubicParamS (1 : SqrtThreeField)
  have he_inv3 : e3S ((1 - 3 * cubicParamS)⁻¹) = (1 - 3 * e3S cubicParamS)⁻¹ := by
    simpa [e3S, smul_eq_C_mul, map_ofNat] using
      expand_inv_one_sub_smul (Nat.succ_ne_zero 2) constantCoeff_cubicParamS (3 : SqrtThreeField)
  rw [he_inv1, he_inv3, ← map_mul C]

end KernelSolution

/-! ### Partial Fractions, Girard–Waring, and `[U^m]` Extraction -/

section PartialFractionsAndUm

private lemma invOfUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (a : R) :
    invOfUnit (1 - C a * X) 1 = mk fun n ↦ a ^ n := by
  calc _ = (mk (fun n ↦ a ^ n) * (1 - C a * X)) * invOfUnit (1 - C a * X) 1 := by
        rw [TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a, one_mul]
    _ = _ := by rw [mul_assoc, mul_invOfUnit _ 1 (by simp), mul_one]

private lemma invOfUnit_prod_one_sub_C_mul_X {R : Type*} [CommRing R] (a b : R) :
    invOfUnit ((1 - C a * X) * (1 - C b * X)) 1 =
      invOfUnit (1 - C a * X) 1 * invOfUnit (1 - C b * X) 1 := by
  have h1 : (1 - C a * X) * (1 - C b * X) *
      (invOfUnit (1 - C a * X) 1 * invOfUnit (1 - C b * X) 1) = 1 := by
    calc _ = ((1 - C a * X) * invOfUnit (1 - C a * X) 1) *
          ((1 - C b * X) * invOfUnit (1 - C b * X) 1) := by ring
      _ = 1 := by rw [mul_invOfUnit _ 1 (by simp), mul_invOfUnit _ 1 (by simp), mul_one]
  calc _ = invOfUnit ((1 - C a * X) * (1 - C b * X)) 1 * ((1 - C a * X) * (1 - C b * X) *
          (invOfUnit (1 - C a * X) 1 * invOfUnit (1 - C b * X) 1)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, invOfUnit_mul _ 1 (by simp), one_mul]

/-- Cleared-denominator partial-fraction decomposition over `ℚ(√3)⟦s⟧`. -/
theorem two_mul_cubicDiscSqrt_mul_invOfUnit_sigma_tau :
    C (2 * cubicDiscSqrt) * invOfUnit ((1 - C cubicSigma * X) * (1 - C cubicTau * X)) 1 =
      C (cubicDiscSqrt - cubicParamS) * invOfUnit (1 - C cubicSigma * X) 1 +
        C (cubicDiscSqrt + cubicParamS) * invOfUnit (1 - C cubicTau * X) 1 := by
  have hbal : cubicDiscSqrt * (cubicTau + cubicSigma) +
      cubicParamS * (cubicSigma - cubicTau) = 0 := by
    have hadd := cubicSigma_add_cubicTau; have hsub := cubicTau_sub_cubicSigma
    rw [smul_eq_C_mul] at hadd hsub
    rw [add_comm cubicTau cubicSigma, hadd,
      show cubicSigma - cubicTau = -(cubicTau - cubicSigma) by ring, hsub]; ring
  have hpoly : C (2 * cubicDiscSqrt) = C (cubicDiscSqrt - cubicParamS) * (1 - C cubicTau * X) +
      C (cubicDiscSqrt + cubicParamS) * (1 - C cubicSigma * X) := by
    have hC := congrArg C hbal; simp only [map_add, map_mul, map_sub, map_zero] at hC
    calc _ = C (cubicDiscSqrt - cubicParamS) + C (cubicDiscSqrt + cubicParamS) -
            (C cubicDiscSqrt * (C cubicTau + C cubicSigma) + C cubicParamS * (C cubicSigma -
              C cubicTau)) * X := by rw [hC, zero_mul, sub_zero, ← map_add]; congr 1; ring
      _ = _ := by simp only [map_sub, map_add]; ring
  rw [invOfUnit_prod_one_sub_C_mul_X]
  have hmul := congrArg (· * (invOfUnit (1 - C cubicSigma * X) 1 *
      invOfUnit (1 - C cubicTau * X) 1)) hpoly
  calc _ = C (cubicDiscSqrt - cubicParamS) * invOfUnit (1 - C cubicSigma * X) 1 *
          ((1 - C cubicTau * X) * invOfUnit (1 - C cubicTau * X) 1) +
        C (cubicDiscSqrt + cubicParamS) * invOfUnit (1 - C cubicTau * X) 1 *
          ((1 - C cubicSigma * X) * invOfUnit (1 - C cubicSigma * X) 1) := by rw [hmul]; ring
    _ = _ := by rw [mul_invOfUnit _ 1 (by simp), mul_invOfUnit _ 1 (by simp), mul_one, mul_one]

private lemma map_ofPowerSeries_invOfUnit {R : Type*} [Field R] {Q : PowerSeries R⟦X⟧}
    (hQ : constantCoeff Q = 1) :
    map (HahnSeries.ofPowerSeries ℤ R) (invOfUnit Q 1) =
      (map (HahnSeries.ofPowerSeries ℤ R) Q)⁻¹ := by
  have hQ' : constantCoeff (map (HahnSeries.ofPowerSeries ℤ R) Q) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hQ,
      map_one]
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hQ'])).mpr ?_
  rw [← map_mul, invOfUnit_mul Q 1 (by simpa using hQ), map_one]

private lemma ofPowerSeries_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (n : LaurentSeries SqrtThreeField) ≠ 0 := by
  rw [← map_natCast (HahnSeries.ofPowerSeries ℤ SqrtThreeField) n]
  exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr fun h ↦ by
    have hc := congrArg constantCoeff h; rw [map_natCast, map_zero] at hc
    exact Nat.cast_ne_zero.mpr hn hc

/-- Partial-fraction decomposition of `((1 - σ U)(1 - τ U))⁻¹` in `ℚ(√3)⸨s⸩⟦U⟧`. -/
theorem partialFraction_laurentSeries :
    ((1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X) *
        (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X))⁻¹ =
      C ((1 / 2 : LaurentSeries SqrtThreeField) *
          (1 - (cubicParamS : LaurentSeries SqrtThreeField) / cubicDiscSqrt)) *
          (1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X)⁻¹ +
        C ((1 / 2 : LaurentSeries SqrtThreeField) *
            (1 + (cubicParamS : LaurentSeries SqrtThreeField) / cubicDiscSqrt)) *
          (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X)⁻¹ := by
  let ιL := HahnSeries.ofPowerSeries ℤ SqrtThreeField
  have hW : ιL cubicDiscSqrt ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr cubicDiscSqrt_ne_zero
  have h2 : (2 : LaurentSeries SqrtThreeField) ≠ 0 := ofPowerSeries_natCast_ne_zero two_ne_zero
  have hmap := congrArg (map ιL) two_mul_cubicDiscSqrt_mul_invOfUnit_sigma_tau
  simp only [map_mul, map_add] at hmap
  rw [map_ofPowerSeries_invOfUnit (by simp), map_ofPowerSeries_invOfUnit (by simp),
    map_ofPowerSeries_invOfUnit (by simp)] at hmap
  simp only [map_C, map_X, map_mul, map_sub, map_one, map_ofNat] at hmap
  rw [← map_ofNat C 2, ← map_mul C] at hmap
  have hdiv := congrArg (C (2 * ιL cubicDiscSqrt)⁻¹ * ·) hmap
  simp only [← mul_assoc] at hdiv
  rw [← map_mul C, inv_mul_cancel₀ (mul_ne_zero h2 hW), map_one, one_mul, mul_add, ← mul_assoc,
    ← mul_assoc, ← map_sub C, ← map_add C, ← map_mul C, ← map_mul C] at hdiv
  have h1 : (2 * ιL cubicDiscSqrt)⁻¹ * (ιL cubicDiscSqrt - ιL cubicParamS) =
      (1 / 2 : LaurentSeries SqrtThreeField) * (1 - ιL cubicParamS / ιL cubicDiscSqrt) := by
    field_simp
  have h2' : (2 * ιL cubicDiscSqrt)⁻¹ * (ιL cubicDiscSqrt + ιL cubicParamS) =
      (1 / 2 : LaurentSeries SqrtThreeField) * (1 + ιL cubicParamS / ιL cubicDiscSqrt) := by
    field_simp
  rw [h1, h2'] at hdiv; exact hdiv

/-- Antisymmetric `(t / 2W)` form of the partial-fraction decomposition in `ℚ(√3)⸨s⸩⟦U⟧`. -/
theorem partialFraction_laurentSeries_mid :
    ((1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X) *
        (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X))⁻¹ =
      C (1 / 2 : LaurentSeries SqrtThreeField) *
          ((1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X)⁻¹ +
            (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X)⁻¹) +
        C ((cubicParamS : LaurentSeries SqrtThreeField) / (2 * cubicDiscSqrt)) *
          ((1 - C (cubicTau : LaurentSeries SqrtThreeField) * X)⁻¹ -
            (1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X)⁻¹) := by
  let ιL := HahnSeries.ofPowerSeries ℤ SqrtThreeField
  have hdiv : (1 / 2 : LaurentSeries SqrtThreeField) * (ιL cubicParamS / ιL cubicDiscSqrt) =
      ιL cubicParamS / (2 * ιL cubicDiscSqrt) := by ring
  rw [partialFraction_laurentSeries]
  change C ((1 / 2 : LaurentSeries SqrtThreeField) * (1 - ιL cubicParamS / ιL cubicDiscSqrt)) * _ +
      C ((1 / 2 : LaurentSeries SqrtThreeField) * (1 + ιL cubicParamS / ιL cubicDiscSqrt)) * _ =
    C (1 / 2 : LaurentSeries SqrtThreeField) * _ + C (ιL cubicParamS / (2 * ιL cubicDiscSqrt)) * _
  rw [show (1 / 2 : LaurentSeries SqrtThreeField) * (1 - ιL cubicParamS / ιL cubicDiscSqrt) =
      1 / 2 - ιL cubicParamS / (2 * ιL cubicDiscSqrt) by rw [← hdiv]; ring,
    show (1 / 2 : LaurentSeries SqrtThreeField) * (1 + ιL cubicParamS / ιL cubicDiscSqrt) =
      1 / 2 + ιL cubicParamS / (2 * ιL cubicDiscSqrt) by rw [← hdiv]; ring, map_sub, map_add]; ring

/-- Symmetric `(3t / 4(τ - σ))` form of the partial-fraction decomposition in `ℚ(√3)⸨s⸩⟦U⟧`. -/
theorem partialFraction_laurentSeries_sym :
    ((1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X) *
        (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X))⁻¹ =
      C (1 / 2 : LaurentSeries SqrtThreeField) *
          ((1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X)⁻¹ +
            (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X)⁻¹) +
        C ((3 * (cubicParamS : LaurentSeries SqrtThreeField)) /
            (4 * ((cubicTau : LaurentSeries SqrtThreeField) - cubicSigma))) *
          ((1 - C (cubicTau : LaurentSeries SqrtThreeField) * X)⁻¹ -
            (1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X)⁻¹) := by
  let ιL := HahnSeries.ofPowerSeries ℤ SqrtThreeField
  have h2 : (2 : LaurentSeries SqrtThreeField) ≠ 0 := ofPowerSeries_natCast_ne_zero two_ne_zero
  have h3 : (3 : LaurentSeries SqrtThreeField) ≠ 0 := ofPowerSeries_natCast_ne_zero (by decide)
  have hsub : ιL cubicTau - ιL cubicSigma =
      (3 / 2 : LaurentSeries SqrtThreeField) * ιL cubicDiscSqrt := by
    have h0 := congrArg ιL cubicTau_sub_cubicSigma; rw [smul_eq_C_mul] at h0
    simpa [ιL, map_sub, map_mul, map_div₀, map_ofNat] using h0
  have h36 : (3 * ιL cubicParamS) / (4 * (ιL cubicTau - ιL cubicSigma)) =
      ιL cubicParamS / (2 * ιL cubicDiscSqrt) := by
    rw [hsub, show (4 : LaurentSeries SqrtThreeField) *
        ((3 / 2 : LaurentSeries SqrtThreeField) * ιL cubicDiscSqrt) =
      3 * (2 * ιL cubicDiscSqrt) by
        rw [← mul_assoc, show (4 : LaurentSeries SqrtThreeField) = 2 * 2 by norm_num,
          mul_assoc 2 2 (3 / 2), mul_div_cancel₀ _ h2]; ring, mul_div_mul_left _ _ h3]
  rw [partialFraction_laurentSeries_mid]; congr 2; exact congrArg C h36.symm

private lemma prod_add_pow_of_le {m k : ℕ} (hk : 2 * k ≤ m) :
    (cubicSigma * cubicTau) ^ k * (cubicSigma + cubicTau) ^ (m - 2 * k) =
      (3 / 2 : SqrtThreeField) ^ m • ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) := by
  rw [cubicSigma_mul_cubicTau, cubicSigma_add_cubicTau]
  simp only [smul_eq_C_mul, mul_pow, ← map_pow C]
  rw [show (3 / 2 : SqrtThreeField) ^ m = (9 / 4 : SqrtThreeField) ^ k *
        (3 / 2 : SqrtThreeField) ^ (m - 2 * k) by
      rw [show (9 / 4 : SqrtThreeField) = (3 / 2 : SqrtThreeField) ^ 2 by norm_num,
        ← pow_mul, ← pow_add, Nat.add_sub_cancel' hk], map_mul,
    show cubicParamS ^ (m - k) = cubicParamS ^ k * cubicParamS ^ (m - 2 * k) by
      rw [← pow_add, show k + (m - 2 * k) = m - k by omega]]; ring

private lemma prod_geomSum_pow_of_le {m k : ℕ} (hk : 2 * k ≤ m - 1) (hm : 1 ≤ m) :
    cubicParamS * ((cubicSigma * cubicTau) ^ k * (cubicSigma + cubicTau) ^ (m - 1 - 2 * k)) =
      (3 / 2 : SqrtThreeField) ^ (m - 1) • ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) := by
  rw [cubicSigma_mul_cubicTau, cubicSigma_add_cubicTau]
  simp only [smul_eq_C_mul, mul_pow, ← map_pow C]
  rw [show (3 / 2 : SqrtThreeField) ^ (m - 1) = (9 / 4 : SqrtThreeField) ^ k *
        (3 / 2 : SqrtThreeField) ^ (m - 1 - 2 * k) by
      rw [show (9 / 4 : SqrtThreeField) = (3 / 2 : SqrtThreeField) ^ 2 by norm_num,
        ← pow_mul, ← pow_add, Nat.add_sub_cancel' hk], map_mul,
    show cubicParamS ^ (m - k) = cubicParamS * (cubicParamS ^ k * cubicParamS ^ (m - 1 - 2 * k)) by
      rw [← pow_add, ← pow_succ', show k + (m - 1 - 2 * k) + 1 = m - k by omega]]; ring

/-- Girard–Waring expansion of `[U^m] (1 / 2) * (1 / (1 - σ U) + 1 / (1 - τ U))` for `1 ≤ m`. -/
theorem half_add_pow_cubicSigma_cubicTau {m : ℕ} (hm : 1 ≤ m) :
    coeff m ((1 / 2 : SqrtThreeField) •
        (invOfUnit (1 - C cubicSigma * X) 1 + invOfUnit (1 - C cubicTau * X) 1)) =
      (1 / 2 : SqrtThreeField) • (3 / 2 : SqrtThreeField) ^ m •
        ∑ k ∈ Finset.range (m / 2 + 1),
          ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - k) k : SqrtThreeField) *
            ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField))) •
              ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) := by
  rw [invOfUnit_one_sub_C_mul_X, invOfUnit_one_sub_C_mul_X, coeff_smul, map_add, coeff_mk,
    coeff_mk, girardWaring_add_pow cubicSigma cubicTau hm, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [mul_assoc (_ * _ * _), prod_add_pow_of_le (by omega),
    show (algebraMap ℚ SqrtThreeField⟦X⟧) ((m : ℚ) / ((m - k : ℕ) : ℚ)) =
      C ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField)) by
      simp [PowerSeries.algebraMap_apply],
    show (-1 : SqrtThreeField⟦X⟧) = C (-1 : SqrtThreeField) by simp, ← map_pow C, ← map_natCast C]
  simp only [smul_eq_C_mul, ← map_mul C]; ring

/-- Girard–Waring expansion of the antisymmetric term `(3 / 4) * t * ∑_{i < m} τ^i σ^{m-1-i}`. -/
theorem asym_geomSum_cubicSigma_cubicTau {m : ℕ} (hm : 1 ≤ m) :
    (3 / 4 : SqrtThreeField) • cubicParamS *
        ∑ i ∈ Finset.range m, cubicTau ^ i * cubicSigma ^ (m - 1 - i) =
      (1 / 2 : SqrtThreeField) • (3 / 2 : SqrtThreeField) ^ m •
        ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) •
            ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) := by
  rw [girardWaring_geomSum₂ cubicTau cubicSigma hm, mul_comm cubicTau cubicSigma,
    add_comm cubicTau cubicSigma, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  have hprod : cubicParamS * ((-1 : SqrtThreeField⟦X⟧) ^ k *
        (Nat.choose (m - 1 - k) k : SqrtThreeField⟦X⟧) *
        (cubicSigma * cubicTau) ^ k * (cubicSigma + cubicTau) ^ (m - 1 - 2 * k)) =
      ((-1 : SqrtThreeField⟦X⟧) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField⟦X⟧)) *
        (cubicParamS * ((cubicSigma * cubicTau) ^ k *
          (cubicSigma + cubicTau) ^ (m - 1 - 2 * k))) := by ring
  rw [smul_eq_C_mul, mul_assoc (C (3 / 4 : SqrtThreeField)), hprod,
    prod_geomSum_pow_of_le (by omega) hm]
  have hcoeff : (3 / 4 : SqrtThreeField) * (3 / 2 : SqrtThreeField) ^ (m - 1) =
      (1 / 2 : SqrtThreeField) * (3 / 2 : SqrtThreeField) ^ m := by
    cases m with | zero => omega | succ r => simp only [Nat.succ_sub_one, pow_succ]; ring
  rw [show (-1 : SqrtThreeField⟦X⟧) = C (-1 : SqrtThreeField) by simp, ← map_pow C,
    ← map_natCast C]; simp only [smul_eq_C_mul, ← map_mul C]
  have hC : C ((3 / 4 : SqrtThreeField) * ((-1 : SqrtThreeField) ^ k *
        (Nat.choose (m - 1 - k) k : SqrtThreeField)) * (3 / 2 : SqrtThreeField) ^ (m - 1)) =
      C ((1 / 2 : SqrtThreeField) * ((3 / 2 : SqrtThreeField) ^ m * ((-1 : SqrtThreeField) ^ k *
        (Nat.choose (m - 1 - k) k : SqrtThreeField)))) := congrArg C (by
    calc _ = ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) *
            ((3 / 4 : SqrtThreeField) * (3 / 2 : SqrtThreeField) ^ (m - 1)) := by ring
      _ = ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) *
            ((1 / 2 : SqrtThreeField) * (3 / 2 : SqrtThreeField) ^ m) := by rw [hcoeff]
      _ = _ := by ring)
  calc _ = C ((3 / 4 : SqrtThreeField) * ((-1 : SqrtThreeField) ^ k *
          (Nat.choose (m - 1 - k) k : SqrtThreeField)) * (3 / 2 : SqrtThreeField) ^ (m - 1)) *
          ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) := by simp only [map_mul C]; ring
    _ = _ := by rw [hC]; simp only [map_mul C]; ring

/-- Laurent-series `[U^m]` coefficient of the antisymmetric partial-fraction term for `1 ≤ m`. -/
theorem coeff_asym_laurentSeries {m : ℕ} (hm : 1 ≤ m) :
    coeff m (C ((3 * (cubicParamS : LaurentSeries SqrtThreeField)) /
          (4 * ((cubicTau : LaurentSeries SqrtThreeField) - cubicSigma))) *
        ((1 - C (cubicTau : LaurentSeries SqrtThreeField) * X)⁻¹ -
          (1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X)⁻¹)) =
      HahnSeries.ofPowerSeries ℤ SqrtThreeField ((1 / 2 : SqrtThreeField) •
        (3 / 2 : SqrtThreeField) ^ m • ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) •
            ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k))) := by
  let ιL := HahnSeries.ofPowerSeries ℤ SqrtThreeField
  have hts : ιL cubicTau - ιL cubicSigma ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr
      cubicTau_sub_cubicSigma_ne_zero
  have hinv_coeff (a : SqrtThreeField⟦X⟧) : coeff m ((1 - C (ιL a) * X)⁻¹) = ιL a ^ m := by
    rw [show (1 - C (ιL a) * X)⁻¹ = map ιL (invOfUnit (1 - C a * X) 1) by
        rw [map_ofPowerSeries_invOfUnit (by simp), map_sub, map_one, map_mul, map_C, map_X],
      invOfUnit_one_sub_C_mul_X, coeff_map, coeff_mk, map_pow]
  have h0 : ((3 / 4 : LaurentSeries SqrtThreeField) * ιL cubicParamS) *
        ∑ i ∈ Finset.range m, ιL cubicTau ^ i * ιL cubicSigma ^ (m - 1 - i) =
      ιL ((1 / 2 : SqrtThreeField) • (3 / 2 : SqrtThreeField) ^ m •
        ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
          ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) •
            ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k))) := by
    rw [← asym_geomSum_cubicSigma_cubicTau hm, smul_eq_C_mul, map_mul, map_mul, map_sum,
      show ιL (C (3 / 4 : SqrtThreeField)) = (3 / 4 : LaurentSeries SqrtThreeField) by
        rw [show ιL (C (3 / 4 : SqrtThreeField)) = HahnSeries.C (3 / 4 : SqrtThreeField) from
          HahnSeries.ofPowerSeries_C _]; simp only [map_div₀, map_ofNat]]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_mul, map_pow]
  rw [← h0, coeff_C_mul, map_sub, hinv_coeff cubicTau, hinv_coeff cubicSigma,
    show ιL cubicTau ^ m - ιL cubicSigma ^ m = (ιL cubicTau - ιL cubicSigma) *
      ∑ i ∈ Finset.range m, ιL cubicTau ^ i * ιL cubicSigma ^ (m - 1 - i) by
        rw [mul_comm, geom_sum₂_mul], ← mul_assoc]
  congr 1
  calc _ = ((3 / 4 : LaurentSeries SqrtThreeField) * ιL cubicParamS) *
          ((ιL cubicTau - ιL cubicSigma) / (ιL cubicTau - ιL cubicSigma)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [div_self hts, mul_one]

private lemma choose_absorption_rat {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * k < m) :
    (1 / 2 : SqrtThreeField) * ((Nat.choose (m - k) k : SqrtThreeField) *
        ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField)) +
      (Nat.choose (m - 1 - k) k : SqrtThreeField)) = (Nat.choose (m - k) k : SqrtThreeField) := by
  let a := m - 1 - k
  have h1 : (a + 1) * Nat.choose a k * (k.factorial * (a - k).factorial) =
      ((a + 1 - k) * Nat.choose (a + 1) k) * (k.factorial * (a - k).factorial) := by
    calc _ = (a + 1) * (Nat.choose a k * k.factorial * (a - k).factorial) := by ring
      _ = (a + 1) * a.factorial := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = (a + 1).factorial := (Nat.factorial_succ a).symm
      _ = Nat.choose (a + 1) k * k.factorial * (a + 1 - k).factorial :=
          (Nat.choose_mul_factorial_mul_factorial (by omega)).symm
      _ = Nat.choose (a + 1) k * k.factorial * ((a + 1 - k) * (a - k).factorial) := by
          rw [show a + 1 - k = (a - k) + 1 by omega, Nat.factorial_succ]
      _ = _ := by ring
  have hnat := Nat.mul_right_cancel
    (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (a - k))) h1
  have hQ : ((m - k : ℕ) : SqrtThreeField) * (Nat.choose (m - 1 - k) k : SqrtThreeField) =
      ((m : SqrtThreeField) - 2 * (k : SqrtThreeField)) *
        (Nat.choose (m - k) k : SqrtThreeField) := by
    have hN : ((m - k : ℕ) : SqrtThreeField) * (Nat.choose (m - 1 - k) k : SqrtThreeField) =
        ((m - 2 * k : ℕ) : SqrtThreeField) * (Nat.choose (m - k) k : SqrtThreeField) := by
      rw [show m - k = a + 1 by omega, show m - 2 * k = a + 1 - k by omega]; exact_mod_cast hnat
    have h2k : 2 * k ≤ m := by omega
    rw [hN]; push_cast [h2k]; ring
  have hmk_ne : ((m - k : ℕ) : SqrtThreeField) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (Nat.choose (m - 1 - k) k : SqrtThreeField) = (Nat.choose (m - k) k : SqrtThreeField)
      * (((m : SqrtThreeField) - 2 * (k : SqrtThreeField)) / ((m - k : ℕ) : SqrtThreeField)) := by
    rw [← mul_div_assoc, eq_div_iff hmk_ne]; linear_combination hQ
  have h2m : ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField)) +
      ((m : SqrtThreeField) - 2 * (k : SqrtThreeField)) / ((m - k : ℕ) : SqrtThreeField) = 2 := by
    have hk_le : k ≤ m := by omega
    rw [← add_div, div_eq_iff hmk_ne]; push_cast [hk_le]; ring
  rw [hdiv, ← mul_add, h2m]; ring

/-- Closed-form `[U^m]` coefficient of `((1 - σ U)(1 - τ U))⁻¹` in `ℚ(√3)⟦s⟧` for all `m`. -/
theorem coeff_invOfUnit_sigma_tau (m : ℕ) :
    coeff m (invOfUnit ((1 - C cubicSigma * X) * (1 - C cubicTau * X)) 1) =
      (3 / 2 : SqrtThreeField) ^ m • ∑ k ∈ Finset.range (m / 2 + 1),
        ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - k) k : SqrtThreeField)) •
          ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) := by
  cases m with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    let m := n + 1; have hm : 1 ≤ m := Nat.succ_pos n
    have hcoeff := congrArg (coeff m) two_mul_cubicDiscSqrt_mul_invOfUnit_sigma_tau
    rw [coeff_C_mul, map_add, coeff_C_mul, coeff_C_mul, invOfUnit_one_sub_C_mul_X,
      invOfUnit_one_sub_C_mul_X, coeff_mk, coeff_mk] at hcoeff
    have hpow_sub : cubicTau ^ m - cubicSigma ^ m = ((3 / 2 : SqrtThreeField) • cubicDiscSqrt) *
        ∑ i ∈ Finset.range m, cubicTau ^ i * cubicSigma ^ (m - 1 - i) := by
      rw [← cubicTau_sub_cubicSigma, mul_comm, geom_sum₂_mul]
    have hhalf : 2 * coeff m ((1 / 2 : SqrtThreeField) • (invOfUnit (1 - C cubicSigma * X) 1 +
        invOfUnit (1 - C cubicTau * X) 1)) = cubicSigma ^ m + cubicTau ^ m := by
      rw [invOfUnit_one_sub_C_mul_X, invOfUnit_one_sub_C_mul_X, coeff_smul, map_add, coeff_mk,
        coeff_mk, smul_eq_C_mul, ← mul_assoc, ← map_ofNat C 2, ← map_mul,
        show (2 : SqrtThreeField) * (1 / 2) = 1 by norm_num, map_one, one_mul]
    have hmul2 : 2 * ((3 / 4 : SqrtThreeField) • cubicParamS * ∑ i ∈ Finset.range m,
        cubicTau ^ i * cubicSigma ^ (m - 1 - i)) = cubicParamS * ((3 / 2 : SqrtThreeField) •
          ∑ i ∈ Finset.range m, cubicTau ^ i * cubicSigma ^ (m - 1 - i)) := by
      simp only [smul_eq_C_mul]; rw [← mul_assoc 2, ← mul_assoc 2, ← map_ofNat C 2, ← map_mul,
        show (2 : SqrtThreeField) * (3 / 4) = 3 / 2 by norm_num]; ring
    have hlin : cubicDiscSqrt * (2 * coeff m (invOfUnit ((1 - C cubicSigma * X) *
          (1 - C cubicTau * X)) 1)) = cubicDiscSqrt * (2 * (coeff m ((1 / 2 : SqrtThreeField) •
            (invOfUnit (1 - C cubicSigma * X) 1 + invOfUnit (1 - C cubicTau * X) 1)) +
          (3 / 4 : SqrtThreeField) • cubicParamS *
            ∑ i ∈ Finset.range m, cubicTau ^ i * cubicSigma ^ (m - 1 - i))) := by
      rw [mul_add, hhalf, hmul2]
      calc _ = 2 * cubicDiscSqrt * coeff m (invOfUnit ((1 - C cubicSigma * X) *
              (1 - C cubicTau * X)) 1) := by ring
        _ = cubicDiscSqrt * (cubicSigma ^ m + cubicTau ^ m) +
              cubicParamS * (cubicTau ^ m - cubicSigma ^ m) := by linear_combination hcoeff
        _ = _ := by rw [hpow_sub, smul_eq_C_mul, smul_eq_C_mul]; ring
    have h2ne : (2 : SqrtThreeField⟦X⟧) ≠ 0 := fun h ↦ by
      have hc := congrArg constantCoeff h; rw [map_ofNat, map_zero] at hc; norm_num at hc
    rw [mul_left_cancel₀ h2ne (mul_left_cancel₀ cubicDiscSqrt_ne_zero hlin),
      half_add_pow_cubicSigma_cubicTau hm, asym_geomSum_cubicSigma_cubicTau hm, ← smul_add,
      ← smul_add, smul_comm (1 / 2 : SqrtThreeField) ((3 / 2 : SqrtThreeField) ^ m)]
    congr 1; rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    have hsplit : ∑ k ∈ Finset.range (m / 2 + 1), ((1 / 2 : SqrtThreeField) •
            ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - k) k : SqrtThreeField) *
            ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField))) •
              ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k))) +
        ∑ k ∈ Finset.range ((m - 1) / 2 + 1), ((1 / 2 : SqrtThreeField) •
            ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) •
              ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k))) =
        ∑ k ∈ Finset.range (m / 2 + 1), ((1 / 2 : SqrtThreeField) •
            ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - k) k : SqrtThreeField) *
            ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField))) •
              ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) +
          if k ∈ Finset.range ((m - 1) / 2 + 1) then (1 / 2 : SqrtThreeField) •
            ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - 1 - k) k : SqrtThreeField)) •
              ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k)) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr
        (Finset.range_mono (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le m 1)) 1))]
    rw [hsplit]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    split_ifs with hlt
    · rw [Finset.mem_range] at hlt; rw [smul_smul, smul_smul, ← add_smul]; congr 1
      calc _ = (-1 : SqrtThreeField) ^ k * ((1 / 2 : SqrtThreeField) *
              ((Nat.choose (m - k) k : SqrtThreeField) *
                ((m : SqrtThreeField) / ((m - k : ℕ) : SqrtThreeField)) +
              (Nat.choose (m - 1 - k) k : SqrtThreeField))) := by ring
        _ = _ := by dsimp only [m] at hlt ⊢; rw [choose_absorption_rat hm (by omega)]
    · rw [Finset.mem_range] at hlt; have hk_eq : m = 2 * k := by omega
      have hnk : n + 1 - k = k := by omega
      rw [smul_smul, add_zero]; congr 1
      rw [hnk, Nat.choose_self, Nat.cast_one, mul_one,
        show (m : SqrtThreeField) / ((k : ℕ) : SqrtThreeField) = 2 by
          rw [hk_eq]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]]; ring

/-- Laurent-series `[U^m]` coefficient of `((1 - σ U)(1 - τ U))⁻¹` in `ℚ(√3)⸨s⸩`. -/
theorem coeff_inv_one_sub_sigma_mul_tau (m : ℕ) :
    coeff m (((1 - C (cubicSigma : LaurentSeries SqrtThreeField) * X) *
          (1 - C (cubicTau : LaurentSeries SqrtThreeField) * X))⁻¹) =
      HahnSeries.ofPowerSeries ℤ SqrtThreeField
        ((3 / 2 : SqrtThreeField) ^ m • ∑ k ∈ Finset.range (m / 2 + 1),
          ((-1 : SqrtThreeField) ^ k * (Nat.choose (m - k) k : SqrtThreeField)) •
            ((cubicParamS - 1) ^ k * cubicParamS ^ (m - k))) := by
  let ιL := HahnSeries.ofPowerSeries ℤ SqrtThreeField
  have hmap := congrArg ιL (coeff_invOfUnit_sigma_tau m)
  rw [← coeff_map, map_ofPowerSeries_invOfUnit (by simp)] at hmap; simpa [ιL] using hmap

/-- Rational `[U^m]` coefficient of the quadratic inverse in `(PowerSeries ℚ)⟦X⟧`. -/
theorem coeff_invOfUnit_quad_rat (m : ℕ) :
    coeff m (invOfUnit (1 - C ((3 / 2 : ℚ) • cubicParam) * X +
          C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) 1) =
      (3 / 2 : ℚ) ^ m • ∑ k ∈ Finset.range (m / 2 + 1),
        ((-1 : ℚ) ^ k * (Nat.choose (m - k) k : ℚ)) •
          ((cubicParam - 1) ^ k * cubicParam ^ (m - k)) := by
  let ι : ℚ⟦X⟧ →+* SqrtThreeField⟦X⟧ :=
    (expand 2 (Nat.succ_ne_zero 1)).toRingHom.comp (map (algebraMap ℚ SqrtThreeField))
  have hι_inj : Function.Injective ι := (expand_injective 2 (Nat.succ_ne_zero 1)).comp
    (map_injective _ (algebraMap ℚ SqrtThreeField).injective)
  have hι_smul (q : ℚ) (f : ℚ⟦X⟧) : ι (q • f) = (algebraMap ℚ SqrtThreeField q) • ι f := by
    simp [ι, smul_eq_C_mul, expand_C]
  have hfac := one_sub_sigma_mul_one_sub_tau
    (C : SqrtThreeField⟦X⟧ →+* PowerSeries SqrtThreeField⟦X⟧) X
  refine hι_inj ?_
  have hlhs : ι (coeff m (invOfUnit (1 - C ((3 / 2 : ℚ) • cubicParam) * X +
        C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) 1)) =
      coeff m (invOfUnit ((1 - C cubicSigma * X) * (1 - C cubicTau * X)) 1) := by
    rw [← coeff_map, map_invOfUnit_one ι (by simp)]
    simp only [map_sub, map_add, map_one, map_mul, map_pow, map_C, map_X, hι_smul,
      show ι cubicParam = cubicParamS from rfl,
      show algebraMap ℚ SqrtThreeField (3 / 2 : ℚ) = (3 / 2 : SqrtThreeField) by norm_num,
      show algebraMap ℚ SqrtThreeField (9 / 4 : ℚ) = (9 / 4 : SqrtThreeField) by norm_num, ← hfac]
  rw [hlhs, coeff_invOfUnit_sigma_tau]
  simp only [map_sum, map_mul, map_pow, map_sub, map_one, hι_smul,
    show ι cubicParam = cubicParamS from rfl, map_neg, map_natCast,
    show algebraMap ℚ SqrtThreeField (3 / 2 : ℚ) = (3 / 2 : SqrtThreeField) by norm_num]

/-- Explicit `[U^m]` coefficient formula for `firstRescaled` (valid for all `m : ℕ`). -/
theorem coeff_firstRescaled_eq_sum (m : ℕ) :
    coeff m firstRescaled =
      (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ *
          ((3 / 2 : ℚ) ^ m • ∑ k ∈ Finset.range (m / 2 + 1),
            ((-1 : ℚ) ^ k * (Nat.choose (m - k) k : ℚ)) •
              ((cubicParam - 1) ^ k * cubicParam ^ (m - k))) -
        3 * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ *
          ((3 / 2 : ℚ) ^ m • ∑ k ∈ Finset.range ((m + 1) / 2),
            ((-1 : ℚ) ^ k * (Nat.choose (m - 1 - k) k : ℚ)) •
              ((cubicParam - 1) ^ (k + 1) * cubicParam ^ (m - k))) := by
  let f0 := (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹
  let b := (9 / 2 : ℚ) • (cubicParam * (cubicParam - 1))
  let Rinv := invOfUnit (1 - C ((3 / 2 : ℚ) • cubicParam) * X +
    C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * X ^ 2) 1
  have hF : firstRescaled = C f0 * (Rinv - C b * (X * Rinv)) := by
    rw [firstRescaled_eq_mul_inv]; ring
  rw [hF, coeff_C_mul, map_sub, coeff_C_mul]
  cases m with
  | zero => simp [Rinv, coeff_invOfUnit_quad_rat, f0]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_invOfUnit_quad_rat (n + 1), coeff_invOfUnit_quad_rat n, mul_sub]
    congr 1; rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
    simp only [f0, b, smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [show n + 1 - 1 - k = n - k by omega]
    have hpow : (cubicParam - 1) ^ (k + 1) * cubicParam ^ (n + 1 - k) =
        cubicParam * (cubicParam - 1) * ((cubicParam - 1) ^ k * cubicParam ^ (n - k)) := by
      rw [pow_succ, show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    have h32 : (3 : ℚ⟦X⟧) * C ((3 / 2 : ℚ) ^ (n + 1)) =
        C (9 / 2 : ℚ) * C ((3 / 2 : ℚ) ^ n) := by
      rw [← map_ofNat C 3, ← map_mul, ← map_mul, pow_succ]; congr 1; ring
    rw [hpow, show (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ * (C (9 / 2 : ℚ) *
          (cubicParam * (cubicParam - 1)) * (C ((3 / 2 : ℚ) ^ n) * (C ((-1 : ℚ) ^ k *
            (Nat.choose (n - k) k : ℚ)) * ((cubicParam - 1) ^ k * cubicParam ^ (n - k))))) =
        (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ * (C (9 / 2 : ℚ) * C ((3 / 2 : ℚ) ^ n) *
          (cubicParam * (cubicParam - 1) * (C ((-1 : ℚ) ^ k * (Nat.choose (n - k) k : ℚ)) *
            ((cubicParam - 1) ^ k * cubicParam ^ (n - k))))) by ring, ← h32]; ring

/-- Univariate generating series `z^m f_m(z)` expressed via `coeff_firstRescaled_eq_sum`. -/
theorem X_pow_mul_firstStateSeries_eq (m : ℕ) :
    X ^ m * firstStateSeries m = expand 3 (Nat.succ_ne_zero 2)
      ((1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ *
          ((3 / 2 : ℚ) ^ m • ∑ k ∈ Finset.range (m / 2 + 1),
            ((-1 : ℚ) ^ k * (Nat.choose (m - k) k : ℚ)) •
              ((cubicParam - 1) ^ k * cubicParam ^ (m - k))) -
        3 * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ *
          ((3 / 2 : ℚ) ^ m • ∑ k ∈ Finset.range ((m + 1) / 2),
            ((-1 : ℚ) ^ k * (Nat.choose (m - 1 - k) k : ℚ)) •
              ((cubicParam - 1) ^ (k + 1) * cubicParam ^ (m - k)))) := by
  rw [← expand_coeff_firstRescaled m, coeff_firstRescaled_eq_sum m]

end PartialFractionsAndUm

/-! ### Explicit Coefficients via Hermite–Lagrange Inversion and `f_β` -/

section ExplicitCoefficients

/-- Generalized binomial coefficient `(m choose r)` in `ℚ` for `m r : ℤ` (vanishing for `r < 0`). -/
noncomputable def intBinom (m r : ℤ) : ℚ := if 0 ≤ r then Ring.choose (m : ℚ) r.toNat else 0

/-- Definitional formula for `intBinom`. -/
theorem intBinom_def (m r : ℤ) :
    intBinom m r = if 0 ≤ r then Ring.choose (m : ℚ) r.toNat else 0 := rfl

@[simp] theorem intBinom_of_neg {m r : ℤ} (hr : r < 0) : intBinom m r = 0 := by
  rw [intBinom_def, ite_eq_right (not_le.mpr hr)]

@[simp] theorem intBinom_of_nonneg {m r : ℤ} (hr : 0 ≤ r) :
    intBinom m r = Ring.choose (m : ℚ) r.toNat := by rw [intBinom_def, ite_eq_left hr]

/-- Evaluation of `intBinom` on natural-number arguments. -/
theorem intBinom_natCast (m k : ℕ) : intBinom (m : ℤ) (k : ℤ) = (Nat.choose m k : ℚ) := by
  rw [intBinom_of_nonneg (Int.natCast_nonneg k), Int.toNat_natCast, Int.cast_natCast,
    Ring.choose_natCast]

/-- Evaluation of `intBinom` at `r = 0`. -/
theorem intBinom_zero_right (m : ℤ) : intBinom m 0 = 1 := by
  rw [intBinom_of_nonneg le_rfl, Int.toNat_zero, Ring.choose_zero_right]

/-- Difference-of-binomials formula for `[x^k] cubicParam` valid for all `1 ≤ k` via `intBinom`. -/
theorem coeff_cubicParam_eq_sub_int {k : ℕ} (hk : 1 ≤ k) :
    coeff k cubicParam = (4 / 27 : ℚ) ^ k * (intBinom (3 * (k : ℤ) - 1) ((k : ℤ) - 1) -
      3 * intBinom (3 * (k : ℤ) - 2) ((k : ℤ) - 2)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · rw [coeff_cubicParam_eq_sub hk2, show 3 * (k : ℤ) - 1 = ((3 * k - 1 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      show 3 * (k : ℤ) - 2 = ((3 * k - 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega, intBinom_natCast, intBinom_natCast]

/-- Explicit power series expansion of `cubicParam` (`t(x)`). -/
theorem cubicParam_eq_mk_sum :
    cubicParam = mk fun k ↦ if k = 0 then 0 else (1 / (k : ℚ)) *
      (Nat.choose (3 * k - 2) (k - 1) : ℚ) * ((2 : ℚ) ^ (2 * k) / (3 : ℚ) ^ (3 * k)) := by
  ext k; cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_mk, ite_eq_right (Nat.succ_ne_zero n), coeff_cubicParam_of_pos (Nat.succ_pos n)]

/-- Explicit power series expansion of `cubicBadRoot` (`U₁ = (2 / 3) * (1 - t)⁻¹`). -/
theorem cubicBadRoot_eq_mk_sum :
    cubicBadRoot = mk fun k ↦ (1 / (2 * (k : ℚ) + 1)) * (Nat.choose (3 * k) k : ℚ) *
      ((2 : ℚ) ^ (2 * k + 1) / (3 : ℚ) ^ (3 * k + 1)) := by
  ext k; rw [coeff_mk, cubicBadRoot_def, coeff_two_thirds_inv_one_sub_cubicParam]

private lemma coeff_hermite_sub_one_pow_mul (a b N : ℕ) :
    coeff N ((cubicParam - 1) ^ a * cubicParam ^ b * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) =
      (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) + (a : ℤ) - (b : ℤ)) *
        intBinom ((a : ℤ) - 2 * N - 2) ((N : ℤ) - b) := by
  let ψ : ℚ⟦X⟧ := (X - 1) ^ a * X ^ b
  have hsub : (cubicParam - 1) ^ a * cubicParam ^ b = ψ.subst cubicParam := by
    rw [← coe_substAlgHom hasSubst_cubicParam]
    simp only [ψ, map_mul, map_pow, map_sub, map_one, coe_substAlgHom, subst_X hasSubst_cubicParam]
  have hpow : (X - 1 : ℚ⟦X⟧) ^ a = (-1 : ℚ) ^ a • oneSubPow (a : ℤ) := by
    rw [oneSubPow_natCast, show (X - 1 : ℚ⟦X⟧) = (-1 : ℚ) • (1 - X) by
      rw [smul_eq_C_mul, map_neg, map_one]; ring, smul_pow]
  have hprod : ψ * (invOneSubPow ℚ (2 * N + 2) : ℚ⟦X⟧) =
      (-1 : ℚ) ^ a • (X ^ b * oneSubPow ((a : ℤ) - 2 * N - 2)) := by
    dsimp only [ψ]; rw [hpow, ← oneSubPow_neg_natCast (2 * N + 2)]; simp only [smul_eq_C_mul]
    rw [show C ((-1 : ℚ) ^ a) * oneSubPow ↑a * X ^ b * oneSubPow (-↑(2 * N + 2)) =
        C ((-1 : ℚ) ^ a) * (X ^ b * (oneSubPow (a : ℤ) * oneSubPow (-((2 * N + 2 : ℕ) : ℤ)))) by
        ring, ← oneSubPow_add, show (a : ℤ) + -((2 * N + 2 : ℕ) : ℤ) = (a : ℤ) - 2 * N - 2 by omega]
  rw [hsub, cubicHermite_coeff ψ N, hprod, map_smul, smul_eq_mul, coeff_X_pow_mul']
  split_ifs with hle
  · have hnn : (0 : ℤ) ≤ (N : ℤ) - b := by omega
    rw [coeff_oneSubPow, intBinom_of_nonneg hnn, show ((N : ℤ) - b).toNat = N - b by omega]
    have hzpow : (-1 : ℚ) ^ a * (-1 : ℚ) ^ (N - b) =
        (-1 : ℚ) ^ ((N : ℤ) + (a : ℤ) - (b : ℤ)) := by
      rw [← zpow_natCast (-1 : ℚ) a, ← zpow_natCast (-1 : ℚ) (N - b),
        ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]; congr 1; omega
    calc _ = (4 / 27 : ℚ) ^ N * ((-1 : ℚ) ^ a * (-1 : ℚ) ^ (N - b)) *
            Ring.choose (((a : ℤ) - 2 * N - 2 : ℤ) : ℚ) (N - b) := by ring
      _ = _ := by rw [hzpow]
  · rw [intBinom_of_neg (by omega), mul_zero, mul_zero, mul_zero]

private lemma neg_one_zpow_add_two_mul (z : ℤ) (k : ℕ) :
    (-1 : ℚ) ^ (z + 2 * (k : ℤ)) = (-1 : ℚ) ^ z := by
  rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_mul]; norm_num

/-- Explicit `[x^N U^j]` coefficient formula for `firstRescaled` (valid for all `N j : ℕ`). -/
theorem coeff_coeff_firstRescaled_eq_sum (N j : ℕ) :
    coeff N (coeff j firstRescaled) =
      (3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) *
        ((∑ k ∈ Finset.range (j / 2 + 1), (-1 : ℚ) ^ k * (Nat.choose (j - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 2) ((N : ℤ) - j + k)) +
          3 * ∑ k ∈ Finset.range ((j + 1) / 2), (-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 1) ((N : ℤ) - j + k)) := by
  rw [coeff_firstRescaled_eq_sum j, map_sub]
  have h1 : coeff N ((1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ * ((3 / 2 : ℚ) ^ j •
        ∑ k ∈ Finset.range (j / 2 + 1), ((-1 : ℚ) ^ k * (Nat.choose (j - k) k : ℚ)) •
          ((cubicParam - 1) ^ k * cubicParam ^ (j - k)))) =
      (3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) *
        ∑ k ∈ Finset.range (j / 2 + 1), (-1 : ℚ) ^ k * (Nat.choose (j - k) k : ℚ) *
          intBinom ((k : ℤ) - 2 * N - 2) ((N : ℤ) - j + k) := by
    rw [mul_smul_comm, Finset.mul_sum, map_smul, smul_eq_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [mul_smul_comm, map_smul, smul_eq_mul,
      show (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ * ((cubicParam - 1) ^ k *
          cubicParam ^ (j - k)) = (cubicParam - 1) ^ k * cubicParam ^ (j - k) *
        (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ by ring,
      coeff_hermite_sub_one_pow_mul k (j - k) N,
      show (N : ℤ) - ((j - k : ℕ) : ℤ) = (N : ℤ) - j + k by omega,
      show (N : ℤ) + (k : ℤ) - ((j - k : ℕ) : ℤ) = (N : ℤ) - j + 2 * k by omega,
      neg_one_zpow_add_two_mul]; ring
  have h2 : coeff N (3 * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ * ((3 / 2 : ℚ) ^ j •
        ∑ k ∈ Finset.range ((j + 1) / 2), ((-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ)) •
          ((cubicParam - 1) ^ (k + 1) * cubicParam ^ (j - k)))) =
      -(3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) *
        (3 * ∑ k ∈ Finset.range ((j + 1) / 2), (-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ) *
          intBinom ((k : ℤ) - 2 * N - 1) ((N : ℤ) - j + k)) := by
    have hrew : 3 * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ * ((3 / 2 : ℚ) ^ j •
          ∑ k ∈ Finset.range ((j + 1) / 2), ((-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ)) •
            ((cubicParam - 1) ^ (k + 1) * cubicParam ^ (j - k))) =
        ((3 / 2 : ℚ) ^ j * 3) • ∑ k ∈ Finset.range ((j + 1) / 2),
          ((-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ)) •
            ((cubicParam - 1) ^ (k + 1) * cubicParam ^ (j - k) * (1 - cubicParam)⁻¹ *
              (1 - 3 * cubicParam)⁻¹) := by
      simp only [smul_eq_C_mul, Finset.mul_sum, map_mul, map_ofNat]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, map_smul, smul_eq_mul, map_sum, Finset.mul_sum,
      show -(3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) *
          (3 * ∑ k ∈ Finset.range ((j + 1) / 2), (-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 1) ((N : ℤ) - j + k)) =
        ∑ k ∈ Finset.range ((j + 1) / 2), -(3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N *
          (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) * (3 * ((-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 1) ((N : ℤ) - j + k))) by
        rw [Finset.mul_sum, Finset.mul_sum]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [map_smul, smul_eq_mul, coeff_hermite_sub_one_pow_mul (k + 1) (j - k) N,
      show ((k + 1 : ℕ) : ℤ) - 2 * N - 2 = (k : ℤ) - 2 * N - 1 by omega,
      show (N : ℤ) - ((j - k : ℕ) : ℤ) = (N : ℤ) - j + k by omega,
      show (N : ℤ) + ((k + 1 : ℕ) : ℤ) - ((j - k : ℕ) : ℤ) = ((N : ℤ) - j + 2 * k) + 1 by omega,
      zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_one, neg_one_zpow_add_two_mul]; ring
  rw [h1, h2]; ring

/-- Explicit walk probability `firstWalkProb (1 / 3) (2 / 3) (3 * N - j) (.boxes j)` for
`j ≤ 3 * N`. -/
theorem firstWalkProb_boxes_three_mul_sub_eq_sum {N j : ℕ} (hj : j ≤ 3 * N) :
    firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) (3 * N - j) (.boxes j) =
      (3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) *
        ((∑ k ∈ Finset.range (j / 2 + 1), (-1 : ℚ) ^ k * (Nat.choose (j - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 2) ((N : ℤ) - j + k)) +
          3 * ∑ k ∈ Finset.range ((j + 1) / 2), (-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 1) ((N : ℤ) - j + k)) := by
  rw [← coeff_firstStateSeries]; trans coeff N (coeff j firstRescaled)
  · rw [coeff_coeff_firstRescaled, ite_eq_left hj]
  · exact coeff_coeff_firstRescaled_eq_sum N j

/-- Explicit `n`-step walk probability `firstWalkProb (1 / 3) (2 / 3) n (.boxes j)` when
`3 ∣ n + j` with `N = (n + j) / 3`. -/
theorem firstWalkProb_boxes_eq_sum {n j N : ℕ} (hdvd : 3 ∣ n + j) (hN : N = (n + j) / 3) :
    firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n (.boxes j) =
      (3 / 2 : ℚ) ^ j * (4 / 27 : ℚ) ^ N * (-1 : ℚ) ^ ((N : ℤ) - (j : ℤ)) *
        ((∑ k ∈ Finset.range (j / 2 + 1), (-1 : ℚ) ^ k * (Nat.choose (j - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 2) ((N : ℤ) - j + k)) +
          3 * ∑ k ∈ Finset.range ((j + 1) / 2), (-1 : ℚ) ^ k * (Nat.choose (j - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * N - 1) ((N : ℤ) - j + k)) := by
  obtain ⟨m, hm⟩ := hdvd; have hj : j ≤ 3 * N := by omega
  rw [show n = 3 * N - j by omega]; exact firstWalkProb_boxes_three_mul_sub_eq_sum hj

/-- Exact probability of reaching state `beta` in `3 * n + 1` steps in the balanced first model. -/
theorem firstWalkProb_beta_three_mul_add_one (n : ℕ) :
    firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) (3 * n + 1) .beta =
      ((2 : ℚ) ^ (2 * n + 1) / (3 : ℚ) ^ (3 * n + 1)) * (Nat.choose (3 * n + 1) n : ℚ) := by
  have h1 : (1 : ℚ⟦X⟧).subst cubicParam = 1 := by
    rw [← coe_substAlgHom hasSubst_cubicParam, map_one]
  have h0 : coeff n firstZeroSeriesX = (4 / 27 : ℚ) ^ n * (Nat.choose (3 * n + 1) n : ℚ) := by
    rw [firstZeroSeriesX_eq, show (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ =
        (1 : ℚ⟦X⟧).subst cubicParam * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ by
        rw [h1, one_mul], cubicHermite_coeff 1 n, one_mul,
      invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ (2 * n + 2) (by omega), coeff_mk,
      show 2 * n + 2 - 1 = 2 * n + 1 by omega, Nat.choose_symm_add,
      show 2 * n + 1 + n = 3 * n + 1 by omega]
  rw [← coeff_firstBeta, firstBeta_eq, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    ← expand_firstZeroSeriesX, coeff_expand_mul, h0, div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num,
    show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_mul, pow_succ (2 : ℚ), pow_succ (3 : ℚ)]
  ring

/-- Explicit generating series for `f_β(z)` in `ℚ⟦z⟧`. -/
theorem firstBeta_eq_mk :
    firstBeta = mk fun m ↦ if m % 3 = 1 then
      ((2 : ℚ) ^ (2 * (m / 3) + 1) / (3 : ℚ) ^ (3 * (m / 3) + 1)) *
        (Nat.choose (3 * (m / 3) + 1) (m / 3) : ℚ) else 0 := by
  ext m; rw [coeff_mk, coeff_firstBeta]; split_ifs with hmod
  · conv_lhs => rw [show m = 3 * (m / 3) + 1 by omega]
    exact firstWalkProb_beta_three_mul_add_one (m / 3)
  · exact firstWalkProb_beta_eq_zero_of_mod_ne_one (1 / 3) (2 / 3) hmod

end ExplicitCoefficients

/-! ### Section 2 Errata Counterexamples -/

section Section2Errata

/-- Counterexample showing that reading `[z^N u^j]` literally (`z^N` rather than `z^{3N-j}`) in
the printed Section 2 theorem gives `16 / 27 ≠ 0` at `N = 1, j = 0`. -/
theorem firstTheorem_printed_z_pow_N_counterexample :
    firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 1 (.boxes 0) = 0 ∧
      (4 / 27 : ℚ) ^ 1 * (-1 : ℚ) ^ ((1 : ℤ) - 0) * ((∑ k ∈ Finset.range (0 / 2 + 1),
          (Nat.choose (0 - k) k : ℚ) * intBinom ((k : ℤ) - 2 * 1 - 2) ((1 : ℤ) - 0 + k)) -
        3 * ∑ k ∈ Finset.range 0, (Nat.choose (0 - 1 - k) k : ℚ) *
          intBinom ((k : ℤ) - 2 * 1 - 1) ((1 : ℤ) - 0 + k)) = 16 / 27 ∧
      firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 1 (.boxes 0) ≠
        (4 / 27 : ℚ) ^ 1 * (-1 : ℚ) ^ ((1 : ℤ) - 0) * ((∑ k ∈ Finset.range (0 / 2 + 1),
            (Nat.choose (0 - k) k : ℚ) * intBinom ((k : ℤ) - 2 * 1 - 2) ((1 : ℤ) - 0 + k)) -
          3 * ∑ k ∈ Finset.range 0, (Nat.choose (0 - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * 1 - 1) ((1 : ℤ) - 0 + k)) := by
  refine ⟨firstWalkProb_boxes_eq_zero_of_not_dvd (1 / 3) (2 / 3) (by decide), ?_, ?_⟩
  · simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, pow_one, zpow_one]; norm_num [Ring.choose_one_right]
  · rw [firstWalkProb_boxes_eq_zero_of_not_dvd (1 / 3) (2 / 3) (by decide)]
    norm_num [Finset.sum_range_one, Ring.choose_one_right]

/-- Counterexample at `N = 1, j = 1` (`n = 2`) refuting the printed Section 2 formula (which
omits `(3/2)^j`, omits `(-1)^k`, and prints `-3` instead of `+3`), yielding `-8/27 ≠ 8/9`. -/
theorem firstTheorem_printed_formula_counterexample :
    firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 2 (.boxes 1) = 8 / 9 ∧
      (4 / 27 : ℚ) ^ 1 * (-1 : ℚ) ^ ((1 : ℤ) - 1) * ((∑ k ∈ Finset.range (1 / 2 + 1),
          (Nat.choose (1 - k) k : ℚ) * intBinom ((k : ℤ) - 2 * 1 - 2) ((1 : ℤ) - 1 + k)) -
        3 * ∑ k ∈ Finset.range ((1 + 1) / 2), (Nat.choose (1 - 1 - k) k : ℚ) *
          intBinom ((k : ℤ) - 2 * 1 - 1) ((1 : ℤ) - 1 + k)) = -8 / 27 ∧
      firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 2 (.boxes 1) ≠
        (4 / 27 : ℚ) ^ 1 * (-1 : ℚ) ^ ((1 : ℤ) - 1) * ((∑ k ∈ Finset.range (1 / 2 + 1),
            (Nat.choose (1 - k) k : ℚ) * intBinom ((k : ℤ) - 2 * 1 - 2) ((1 : ℤ) - 1 + k)) -
          3 * ∑ k ∈ Finset.range ((1 + 1) / 2), (Nat.choose (1 - 1 - k) k : ℚ) *
            intBinom ((k : ℤ) - 2 * 1 - 1) ((1 : ℤ) - 1 + k)) := by
  have hL : firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 2 (.boxes 1) = 8 / 9 := by
    have h := firstWalkProb_boxes_three_mul_sub_eq_sum (N := 1) (j := 1) (by omega)
    norm_num [Finset.sum_range_one] at h; exact h
  refine ⟨hL, by norm_num [Finset.sum_range_one], ?_⟩; rw [hL]; norm_num [Finset.sum_range_one]

/-- Counterexample at `N = 2, j = 2` (`n = 4`) refuting the variant with `(3/2)^2` and `+3`
restored but without `(-1)^k`, yielding `-4/81 ≠ 4/9`. -/
theorem firstTheorem_printed_altSign_counterexample :
    firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 4 (.boxes 2) = 4 / 9 ∧
      (3 / 2 : ℚ) ^ 2 * (4 / 27 : ℚ) ^ 2 * (-1 : ℚ) ^ ((2 : ℤ) - 2) *
          ((∑ k ∈ Finset.range (2 / 2 + 1), (Nat.choose (2 - k) k : ℚ) *
              intBinom ((k : ℤ) - 2 * 2 - 2) ((2 : ℤ) - 2 + k)) +
            3 * ∑ k ∈ Finset.range ((2 + 1) / 2), (Nat.choose (2 - 1 - k) k : ℚ) *
              intBinom ((k : ℤ) - 2 * 2 - 1) ((2 : ℤ) - 2 + k)) = -4 / 81 ∧
      firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 4 (.boxes 2) ≠
        (3 / 2 : ℚ) ^ 2 * (4 / 27 : ℚ) ^ 2 * (-1 : ℚ) ^ ((2 : ℤ) - 2) *
          ((∑ k ∈ Finset.range (2 / 2 + 1), (Nat.choose (2 - k) k : ℚ) *
              intBinom ((k : ℤ) - 2 * 2 - 2) ((2 : ℤ) - 2 + k)) +
            3 * ∑ k ∈ Finset.range ((2 + 1) / 2), (Nat.choose (2 - 1 - k) k : ℚ) *
              intBinom ((k : ℤ) - 2 * 2 - 1) ((2 : ℤ) - 2 + k)) := by
  have hL : firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) 4 (.boxes 2) = 4 / 9 := by
    have h := firstWalkProb_boxes_three_mul_sub_eq_sum (N := 2) (j := 2) (by omega)
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, Ring.choose_one_right] at h; exact h
  refine ⟨hL, by norm_num [Finset.sum_range_succ, Finset.sum_range_one, Ring.choose_one_right], ?_⟩
  rw [hL]; norm_num [Finset.sum_range_succ, Finset.sum_range_one, Ring.choose_one_right]

/-- Counterexample at `m = 0` showing that using `0 ≤ k ≤ m / 2` in the second sum of the `[U^m]`
expansion includes `k = 0` and produces a discrepancy with constant term `3 ≠ 0`. -/
theorem firstBivariate_second_sum_bound_m_zero_counterexample :
    let secondTerm0 : ℚ⟦X⟧ := -3 * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ *
      ((3 / 2 : ℚ) ^ 0 • ∑ k ∈ Finset.range (0 / 2 + 1),
        ((-1 : ℚ) ^ k * intBinom ((0 : ℤ) - 1 - k) k) •
          ((cubicParam - 1) ^ (k + 1) * cubicParam ^ (0 - k)))
    let line284Coeff0 : ℚ⟦X⟧ := (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹ *
        ((3 / 2 : ℚ) ^ 0 • ∑ k ∈ Finset.range (0 / 2 + 1),
          ((-1 : ℚ) ^ k * (Nat.choose (0 - k) k : ℚ)) •
            ((cubicParam - 1) ^ k * cubicParam ^ (0 - k))) + secondTerm0
    constantCoeff (line284Coeff0 - coeff 0 firstRescaled) = 3 ∧
      constantCoeff (line284Coeff0 - coeff 0 firstRescaled) ≠ 0 ∧
      line284Coeff0 ≠ coeff 0 firstRescaled := by
  intro secondTerm0 line284Coeff0
  have hdiff : line284Coeff0 - coeff 0 firstRescaled = secondTerm0 := by
    dsimp only [line284Coeff0]; rw [coeff_firstRescaled_eq_sum 0]; simp
  have hconst : constantCoeff secondTerm0 = 3 := by
    dsimp only [secondTerm0]
    simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      Nat.cast_zero, sub_zero, intBinom_zero_right, mul_one, tsub_zero, pow_one, map_mul,
      map_neg, map_ofNat, constantCoeff_inv, map_sub, map_one, constantCoeff_cubicParam,
      mul_zero, inv_one]; norm_num
  refine ⟨by rw [hdiff, hconst], by rw [hdiff, hconst]; norm_num, fun h ↦ ?_⟩
  have hc := congrArg constantCoeff (sub_eq_zero.mpr h)
  rw [hdiff, hconst, map_zero] at hc; norm_num at hc

end Section2Errata

end Papers.arxiv_2109_03117

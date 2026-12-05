module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02747.UnitCircleBeta

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Natural-Number Multisection and Right Half-Strip Contour Integral for Hara--Hino

Analytic building blocks for the Hara--Hino generalized binomial theorem (`\label{thm:binom}`,
`\eqref{eq:binom}`) in Stefan Gerhold and Thomas Simon, *A converse to the neo-classical
inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`, §3):

1. Finite roots-of-unity multisection proof (`haraHino_generalized_binomial_nat_complex`,
   `haraHino_generalized_binomial_nat`) when $\alpha = n \in \mathbb{N}_{>0}$.
2. Slit-plane branch-cut jump identities, rectangular residue evaluation, and removable-singularity
   limit helpers for simple poles of $(1 - \mathrm{e}^{-\alpha w})^{-1}$.
3. Right half-strip contour identity (`haraHino_contour_right`) for $\alpha \notin \mathbb{N}$ and
   $0 < \lambda < 1$.

## Main declarations

* `haraHino_generalized_binomial_nat_complex`, `haraHino_generalized_binomial_nat`: natural-number
  case $\alpha = n \in \mathbb{N}_{>0}$ of the Hara--Hino identity.
* `integral_boundary_rect_inv_sub`, `exists_tendsto_inv_one_sub_cexp_sub_inv`,
  `diff_branch_quotient_left`: contour residue, removable-singularity, and branch-cut jump helpers.
* `haraHino_contour_right`: right half-strip contour evaluation for $0 < \lambda < 1$.

## Source correspondence

* `mittag-leffler06.tex`, Section 3 (`\label{se:prelim}`):
  - Natural-number case and right-half-strip contour step for Theorem 3.1 (`\label{thm:binom}`,
    `\eqref{eq:binom}`, Theorem 3.2 of Hara--Hino).
-/

public section

open Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Finite Roots-of-Unity Multisection Case ($\alpha \in \mathbb{N}_{>0}$) -/

private lemma injOn_exp_two_pi_div_nat {n : ℕ} (hn : 0 < n) :
    Set.InjOn (fun m : ℤ ↦ Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)))
      (Finset.Ioc ⌊-(n : ℝ) / 2⌋ ⌊(n : ℝ) / 2⌋) := by
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.mem_coe, Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hm₁ hm₂
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him := congrArg Complex.im hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (2 * (m₁ : ℂ) * Real.pi * Complex.I / (n : ℂ)).im =
      2 * (m₁ : ℝ) * Real.pi / (n : ℝ) := by
    rw [show 2 * (m₁ : ℂ) * Real.pi * Complex.I / (n : ℂ) =
      ((2 * (m₁ : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have h2 : (2 * (m₂ : ℂ) * Real.pi * Complex.I / (n : ℂ)).im =
      2 * (m₂ : ℝ) * Real.pi / (n : ℝ) := by
    rw [show 2 * (m₂ : ℂ) * Real.pi * Complex.I / (n : ℂ) =
      ((2 * (m₂ : ℝ) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have hk_im : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (k : ℝ) := by
    rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have him' : 2 * (m₁ : ℝ) * Real.pi / (n : ℝ) =
      2 * (m₂ : ℝ) * Real.pi / (n : ℝ) + 2 * Real.pi * (k : ℝ) := by
    simpa [h1, h2, hk_im] using him
  have hdiff : |(m₁ : ℝ) - (m₂ : ℝ)| < (n : ℝ) := by
    rw [abs_lt]; constructor <;> linarith
  have hk0 : k = 0 := by
    have hmul : (k : ℝ) * (n : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by
      field_simp [hn_pos.ne'] at him'
      linarith [Real.pi_ne_zero]
    have habs : |(k : ℝ)| * (n : ℝ) = |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rw [← abs_of_pos hn_pos, ← abs_mul, hmul]
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith : |(k : ℝ)| < 1)
    rw [abs_lt] at hki; omega
  subst hk0
  have hk' : 2 * (m₁ : ℂ) * Real.pi * Complex.I / (n : ℂ) =
      2 * (m₂ : ℂ) * Real.pi * Complex.I / (n : ℂ) := by simpa using hk
  have hnum : 2 * (m₁ : ℂ) * Real.pi * Complex.I = 2 * (m₂ : ℂ) * Real.pi * Complex.I :=
    (div_left_inj₀ hnc).mp hk'
  have hfac : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact Int.cast_injective (mul_left_cancel₀ hfac (by linear_combination hnum))

private lemma sum_rootsOfUnity_pow_nat {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (∑ ω ∈ rootsOfUnitySet (n : ℝ), ω ^ r) = if n ∣ r then (n : ℂ) else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_pow : ∀ m : ℤ,
      Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (n : ℂ)) = ζ ^ ((m % (n : ℤ)).toNat) := by
    intro m
    have hmod_nn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn.ne')
    have hmod_eq : (((m % (n : ℤ)).toNat : ℕ) : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hm_int : m = (m / (n : ℤ)) * (n : ℤ) + (((m % (n : ℤ)).toNat : ℕ) : ℤ) := by
      rw [hmod_eq, mul_comm]; exact (Int.mul_ediv_add_emod m (n : ℤ)).symm
    have hm_cast : (m : ℂ) = ((m / (n : ℤ) : ℤ) : ℂ) * (n : ℂ) +
        (((m % (n : ℤ)).toNat : ℕ) : ℂ) := by exact_mod_cast hm_int
    have hexp_split : 2 * (m : ℂ) * Real.pi * Complex.I / (n : ℂ) =
        ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (((m % (n : ℤ)).toNat : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by
      rw [hm_cast]; field_simp [hnc]
    rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      ← Complex.exp_nat_mul]
  let I : Finset ℤ := Finset.Ioc ⌊-(n : ℝ) / 2⌋ ⌊(n : ℝ) / 2⌋
  have hcard_I : I.card = n := by
    rw [Int.card_Ioc]
    have hf1 : ⌊(n : ℝ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · have h1r : (2 : ℝ) * (((n / 2 : ℕ) : ℤ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n 2
        linarith
      · have h2r : (n : ℝ) < (2 : ℝ) * (((n / 2 : ℕ) : ℤ) : ℝ) + 2 := by
          exact_mod_cast Nat.lt_mul_div_succ n (by decide)
        linarith
    have hf2 : ⌊-(n : ℝ) / 2⌋ = -(((n + 1) / 2 : ℕ) : ℤ) := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · have h1r : (n : ℝ) ≤ (2 : ℝ) * ((((n + 1) / 2 : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
        simp only [Int.cast_neg]; linarith
      · have h2r : (2 : ℝ) * ((((n + 1) / 2 : ℕ) : ℤ) : ℝ) < (n : ℝ) + 2 := by
          exact_mod_cast (by omega : 2 * ((n + 1) / 2) < n + 2)
        simp only [Int.cast_neg]; linarith
    rw [hf1, hf2]
    omega
  have hinj_mod : Set.InjOn (fun m : ℤ ↦ (m % (n : ℤ)).toNat) (I : Set ℤ) := by
    intro m₁ hm₁ m₂ hm₂ hmod
    dsimp only at hmod
    rw [Finset.mem_coe, Finset.mem_Ioc, Int.floor_lt, Int.le_floor] at hm₁ hm₂
    have h1 : m₁ % (n : ℤ) = m₂ % (n : ℤ) := by
      have ha := Int.toNat_of_nonneg (Int.emod_nonneg m₁ (Int.natCast_ne_zero.mpr hn.ne'))
      have hb := Int.toNat_of_nonneg (Int.emod_nonneg m₂ (Int.natCast_ne_zero.mpr hn.ne'))
      omega
    have hdvd : (n : ℤ) ∣ (m₁ - m₂) := Int.dvd_iff_emod_eq_zero.mpr
      (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
    obtain ⟨q, hq⟩ := hdvd
    have hdiff : |(m₁ : ℝ) - (m₂ : ℝ)| < (n : ℝ) := by
      rw [abs_lt]; constructor <;> linarith
    have hq_cast : (m₁ : ℝ) - (m₂ : ℝ) = (n : ℝ) * (q : ℝ) := by
      have : ((m₁ - m₂ : ℤ) : ℝ) = (((n : ℤ) * q : ℤ) : ℝ) := congrArg Int.cast hq
      simpa using this
    have hq_abs : |(q : ℝ)| < 1 := by
      rw [hq_cast, abs_mul, abs_of_pos hn_pos] at hdiff
      nlinarith
    have hqi : |q| < 1 := by exact_mod_cast hq_abs
    have hq0 : q = 0 := by
      rcases le_or_gt 0 q with h0 | h0
      · rw [abs_of_nonneg h0] at hqi; omega
      · rw [abs_of_neg h0] at hqi; omega
    subst hq0
    simp only [mul_zero, sub_eq_zero] at hq
    exact hq
  have himg_mod : I.image (fun m : ℤ ↦ (m % (n : ℤ)).toNat) = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range]
      have hlt := Int.emod_lt_of_pos m (by exact_mod_cast hn : (0 : ℤ) < (n : ℤ))
      have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn.ne')
      omega
    · rw [Finset.card_image_of_injOn hinj_mod, hcard_I, Finset.card_range]
  have hsum_eq : (∑ ω ∈ rootsOfUnitySet (n : ℝ), ω ^ r) = ∑ s ∈ Finset.range n, (ζ ^ r) ^ s := by
    rw [rootsOfUnitySet_def]
    change (∑ ω ∈ I.image (fun m : ℤ ↦ Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (n : ℂ))),
      ω ^ r) = _
    rw [Finset.sum_image (injOn_exp_two_pi_div_nat hn)]
    have hrew : (∑ m ∈ I, (Complex.exp (2 * (m : ℂ) * Real.pi * Complex.I / (n : ℂ))) ^ r) =
        ∑ m ∈ I, (ζ ^ r) ^ ((m % (n : ℤ)).toNat) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hζ_pow m, ← pow_mul, mul_comm, pow_mul]
    rw [hrew, ← Finset.sum_image hinj_mod, himg_mod]
  rw [hsum_eq]
  have hζn : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hnc, Complex.exp_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have h1 : ζ ^ (n * q) = 1 := by rw [pow_mul, hζn, one_pow]
    simp [h1]
  · have hne : ζ ^ r ≠ 1 := by
      intro heq
      rw [← Complex.exp_nat_mul] at heq
      obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp (heq.trans Complex.exp_zero.symm)
      have him := congrArg Complex.im hq
      have h1 : ((r : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ))).im =
          2 * Real.pi * (r : ℝ) / (n : ℝ) := by
        rw [show (r : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
          ((2 * Real.pi * (r : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      have hk_im : ((q : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (q : ℝ) := by
        rw [show (q : ℂ) * (2 * Real.pi * Complex.I) =
          ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      have him' : 2 * Real.pi * (r : ℝ) / (n : ℝ) = 2 * Real.pi * (q : ℝ) := by
        simpa [h1, hk_im] using him
      have hmul : (r : ℝ) = (n : ℝ) * (q : ℝ) := by
        field_simp [hn_pos.ne'] at him'
        linarith [Real.pi_ne_zero]
      have hq0 : 0 ≤ q := by
        have hnonneg : (0 : ℝ) ≤ (n : ℝ) * (q : ℝ) := hmul ▸ Nat.cast_nonneg r
        have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := nonneg_of_mul_nonneg_right hnonneg hn_pos
        exact_mod_cast hqnonneg
      lift q to ℕ using hq0
      have hr : r = n * q := by exact_mod_cast hmul
      exact hdvd ⟨q, hr⟩
    have hgeom := geom_sum_mul (ζ ^ r) n
    rw [← pow_mul, mul_comm r n, pow_mul, hζn, one_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- Complex-valued natural-number case $\alpha = n \in \mathbb{N}_{>0}$ of the Hara--Hino
generalized binomial identity. -/
theorem haraHino_generalized_binomial_nat_complex {n : ℕ} (hn : 0 < n) (lam : ℝ) (k : ℕ) :
    ((((n : ℝ) * ∑ j ∈ Finset.range (k + 1),
        gammaChoose ((n : ℝ) * (k : ℝ)) ((n : ℝ) * (j : ℝ)) *
          lam ^ ((n : ℝ) * (j : ℝ))) : ℝ) : ℂ) =
      (∑ ω ∈ rootsOfUnitySet (n : ℝ),
          ((1 : ℂ) + (lam : ℂ) * ω) ^ (((n : ℝ) * (k : ℝ) : ℝ) : ℂ)) -
        ((((n : ℝ) * lam ^ (n : ℝ) * Real.sin ((n : ℝ) * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel (n : ℝ) t lam k) : ℝ) : ℂ) := by
  have hsin : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi n
  rw [hsin, mul_zero, zero_div, zero_mul, Complex.ofReal_zero, sub_zero]
  symm
  have hexp_nat : ∀ ω : ℂ, ((1 : ℂ) + (lam : ℂ) * ω) ^ (((n : ℝ) * (k : ℝ) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (n * k + 1),
        ((Nat.choose (n * k) r : ℂ) * (lam : ℂ) ^ r) * ω ^ r := by
    intro ω
    rw [show (((n : ℝ) * (k : ℝ) : ℝ) : ℂ) = ((n * k : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, one_pow, mul_one]
    ring
  simp_rw [hexp_nat]
  rw [Finset.sum_comm]
  have hterm : ∀ r ∈ Finset.range (n * k + 1),
      (∑ ω ∈ rootsOfUnitySet (n : ℝ), ((Nat.choose (n * k) r : ℂ) * (lam : ℂ) ^ r) * ω ^ r) =
        if n ∣ r then (n : ℂ) * (Nat.choose (n * k) r : ℂ) * (lam : ℂ) ^ r else 0 := by
    intro r _
    rw [← Finset.mul_sum, sum_rootsOfUnity_pow_nat hn r]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  have hcollapse : (∑ r ∈ Finset.range (n * k + 1),
        if n ∣ r then (n : ℂ) * (Nat.choose (n * k) r : ℂ) * (lam : ℂ) ^ r else 0) =
      ∑ j ∈ Finset.range (k + 1),
        (n : ℂ) * (Nat.choose (n * k) (n * j) : ℂ) * (lam : ℂ) ^ (n * j) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ n * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, dvd_mul_right n j⟩
      have : n * j ≤ n * k := Nat.mul_le_mul_left n (Nat.lt_succ_iff.mp hj)
      omega
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hn heq
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨j, rfl⟩ := hr.2
      refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      have hlt : n * j < n * (k + 1) := by linarith
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro _ _; rfl
  rw [hcollapse]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfb : gammaChoose ((n : ℝ) * (k : ℝ)) ((n : ℝ) * (j : ℝ)) =
      (Nat.choose (n * k) (n * j) : ℝ) := by
    simpa [Nat.cast_mul] using gammaChoose_natCast (n * k) (n * j)
  rw [hfb, show (n : ℝ) * (j : ℝ) = ((n * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  push_cast; rfl

/-- Natural-number case $\alpha = n \in \mathbb{N}_{>0}$ of the Hara--Hino generalized binomial
identity. -/
theorem haraHino_generalized_binomial_nat {n : ℕ} (hn : 0 < n) (lam : ℝ) (k : ℕ) :
    (n : ℝ) * ∑ j ∈ Finset.range (k + 1),
        gammaChoose ((n : ℝ) * (k : ℝ)) ((n : ℝ) * (j : ℝ)) * lam ^ ((n : ℝ) * (j : ℝ)) =
      (∑ ω ∈ rootsOfUnitySet (n : ℝ),
          ((1 : ℂ) + (lam : ℂ) * ω) ^ (((n : ℝ) * (k : ℝ) : ℝ) : ℂ)).re -
        (n : ℝ) * lam ^ (n : ℝ) * Real.sin ((n : ℝ) * Real.pi) / Real.pi *
          ∫ t in (0 : ℝ)..1, haraHinoKernel (n : ℝ) t lam k := by
  simpa only [Complex.ofReal_re, Complex.sub_re] using
    congrArg Complex.re (haraHino_generalized_binomial_nat_complex hn lam k)

/-! ### Contour Residue and Removable-Singularity Helpers -/

/-- Nonvanishing of $\sin(\alpha\pi)$ when $\alpha > 0$ is not a natural number. -/
lemma sin_mul_pi_ne_zero_of_not_nat {α : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n) :
    Real.sin (α * Real.pi) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0
    push_cast at hm
    exact hnotint m (mul_right_cancel₀ Real.pi_ne_zero hm.symm)
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith [Real.pi_pos]

/-- Continuity of complex interval integrals as endpoints approach $[a, b]$ from the interior. -/
lemma tendsto_intervalIntegral_of_tendsto_endpoints {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) {ι : Type*} {l : Filter ι} {p q : ι → ℝ}
    (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b))
    (hp_mem : ∀ᶠ i in l, p i ∈ Icc a b) (hq_mem : ∀ᶠ i in l, q i ∈ Icc a b) :
    Tendsto (fun i ↦ ∫ x in (p i)..(q i), f x) l (𝓝 (∫ x in a..b, f x)) := by
  have hint : IntervalIntegrable f volume (min a a) (max a b) := by
    simpa [min_self, max_eq_right hab] using hf
  have hprim_a : ContinuousWithinAt (fun y : ℝ ↦ ∫ x in a..y, f x) (Icc a b) a :=
    intervalIntegral.continuousWithinAt_primitive (measure_singleton a) hint
  have hprim_b : ContinuousWithinAt (fun y : ℝ ↦ ∫ x in a..y, f x) (Icc a b) b :=
    intervalIntegral.continuousWithinAt_primitive (measure_singleton b) hint
  have hp_lim : Tendsto (fun i ↦ ∫ x in a..(p i), f x) l (𝓝 0) := by
    simpa only [Function.comp_def, intervalIntegral.integral_same] using
      hprim_a.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hp_mem⟩)
  have hq_lim : Tendsto (fun i ↦ ∫ x in a..(q i), f x) l (𝓝 (∫ x in a..b, f x)) :=
    hprim_b.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hq, hq_mem⟩)
  refine (by simpa only [sub_zero] using hq_lim.sub hp_lim :
    Tendsto (fun i ↦ (∫ x in a..(q i), f x) - (∫ x in a..(p i), f x)) l
      (𝓝 (∫ x in a..b, f x))).congr' ?_
  filter_upwards [hp_mem, hq_mem] with i hpi hqi
  have hsub1 : uIcc a (p i) ⊆ uIcc a b := by
    rw [uIcc_of_le hpi.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hpi.2
  have hsub2 : uIcc (p i) (q i) ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    rcases le_total (p i) (q i) with hpq | hpq
    · rw [uIcc_of_le hpq]; exact Icc_subset_Icc hpi.1 hqi.2
    · rw [uIcc_of_ge hpq]; exact Icc_subset_Icc hqi.1 hpi.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set hsub1) (hf.mono_set hsub2)
  rw [← hadj, add_sub_cancel_left]

/-- For $-\pi < \theta < \pi$, $1 + \mathrm{e}^{u + i\theta}$ lies in `Complex.slitPlane`. -/
lemma one_add_cexp_mem_slitPlane {u θ : ℝ} (hθ_lo : -Real.pi < θ) (hθ_hi : θ < Real.pi) :
    (1 : ℂ) + Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  by_cases hθ0 : θ = 0
  · subst hθ0
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.ofReal_zero, Complex.cos_zero, Complex.sin_zero, zero_mul, add_zero,
      mul_one, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith [Real.exp_pos u]
  · rw [Complex.mem_slitPlane_iff]
    right
    have him : ((1 : ℂ) + (Real.exp u : ℂ) *
        (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).im =
          Real.exp u * Real.sin θ := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.exp_ofReal_re]
    rw [him]
    refine mul_ne_zero (Real.exp_pos u).ne' ?_
    rcases lt_or_gt_of_ne hθ0 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ_lo).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos hθ_hi).ne'

/-- For $\mathrm{Re}\,\zeta < 0$, $1 + \mathrm{e}^\zeta$ has strictly positive real part and hence
lies in `Complex.slitPlane`. -/
lemma one_add_cexp_mem_slitPlane_of_re_neg {ζ : ℂ} (hre : ζ.re < 0) :
    (1 : ℂ) + Complex.exp ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hcos : -1 ≤ Real.cos ζ.im := Real.neg_one_le_cos ζ.im
  have hexp_pos : 0 < Real.exp ζ.re := Real.exp_pos ζ.re
  have hexp_lt : Real.exp ζ.re < 1 := Real.exp_lt_one_iff.mpr hre
  simp only [Complex.add_re, Complex.one_re, Complex.exp_re]
  nlinarith

/-- Norm bound $\|z^a\| \le M^a$ for complex powers with real exponent $a \ge 0$ when $\|z\| \le M$.
-/
lemma norm_cpow_ofReal_le_rpow {z : ℂ} {a : ℝ} (ha : 0 ≤ a) {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖z ^ (a : ℂ)‖ ≤ M ^ a := by
  by_cases h0 : z = 0
  · subst h0
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr ha_pos.ne'), norm_zero]
      exact Real.rpow_nonneg ((norm_nonneg (0 : ℂ)).trans hz) a
  · rw [Complex.cpow_def_of_ne_zero h0, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
    exact Real.rpow_le_rpow (norm_nonneg z) hz ha

private lemma arg_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < Complex.arg w := by
  by_contra hle
  have hnonpos : Complex.arg w ≤ 0 := not_lt.mp hle
  have hsin_nonpos : Real.sin (Complex.arg w) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le hnonpos (Complex.neg_pi_lt_arg w).le
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hsin_eq : Real.sin (Complex.arg w) = w.im / ‖w‖ := Complex.sin_arg w
  have hpos : 0 < Real.sin (Complex.arg w) := hsin_eq ▸ div_pos hw (norm_pos_iff.mpr hw0)
  linarith

/-- Principal logarithm jump $\log w - \log(-w) = \pi i$ for $\mathrm{Im}\,w > 0$. -/
lemma log_sub_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log w - Complex.log (-w) = (Real.pi : ℂ) * Complex.I := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hneg_im : (-w).im < 0 := by simp [hw]
  have hexp : Complex.exp (Complex.log w - Complex.log (-w)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_sub, Complex.exp_log hw0, Complex.exp_log (neg_ne_zero.mpr hw0),
      Complex.exp_pi_mul_I, div_neg_self hw0]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  have harg1 : 0 < Complex.arg w ∧ Complex.arg w ≤ Real.pi :=
    ⟨arg_pos_of_im_pos hw, Complex.arg_le_pi w⟩
  have harg2 : -Real.pi < Complex.arg (-w) ∧ Complex.arg (-w) < 0 :=
    ⟨Complex.neg_pi_lt_arg (-w), Complex.arg_neg_iff.mpr hneg_im⟩
  have him_lhs : (Complex.log w - Complex.log (-w)).im = Complex.arg w - Complex.arg (-w) := by
    simp [Complex.log_im]
  have hk_im : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = 2 * Real.pi * (k : ℝ) := by
    rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
      ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have him' : Complex.arg w - Complex.arg (-w) = Real.pi + 2 * Real.pi * (k : ℝ) := by
    simpa [him_lhs, hk_im] using him
  have hk0 : k = 0 := by
    have hgt : -1 < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hlt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hki : -1 < k ∧ k < 1 := ⟨by exact_mod_cast hgt, by exact_mod_cast hlt⟩
    omega
  subst hk0
  simpa using hk

/-- Rectangular boundary contour integral of $(\zeta - \zeta_0)^{-1}$ around an interior point
$\zeta_0 = a_0 + i b_0 \in (x_1, x_2) \times (y_1, y_2)$ equals $2\pi i$. -/
lemma integral_boundary_rect_inv_sub {x₁ x₂ y₁ y₂ a₀ b₀ : ℝ}
    (hx₁ : x₁ < a₀) (hx₂ : a₀ < x₂) (hy₁ : y₁ < b₀) (hy₂ : b₀ < y₂) :
    let ζ₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * Complex.I
    (∫ u in x₁..x₂, ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀)⁻¹) -
      (∫ u in x₁..x₂, ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀)⁻¹) +
      Complex.I * (∫ θ in y₁..y₂, ((x₂ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)⁻¹) -
      Complex.I * (∫ θ in y₁..y₂, ((x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)⁻¹) =
    2 * (Real.pi : ℂ) * Complex.I := by
  intro ζ₀
  have hbot : (∫ u in x₁..x₂, ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀)⁻¹) =
      Complex.log ((x₂ : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀) -
        Complex.log ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Complex.log ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀))
      (f' := fun u : ℝ ↦ ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀)⁻¹) (fun u _ ↦ ?_) ?_
    · have hslit : (u : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by dsimp [ζ₀]; simp; linarith))
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const
          ((y₁ : ℂ) * Complex.I - ζ₀)
      simpa only [Function.comp_def, id_eq, one_div, mul_one] using
        (HasDerivAt.clog (f := id)
          (hasDerivAt_id ((u : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀)) hslit).comp u hd
    · refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun u h0 ↦ ?_) _ _
      have him := congrArg Complex.im h0
      dsimp [ζ₀] at him; simp at him; linarith
  have htop : (∫ u in x₁..x₂, ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀)⁻¹) =
      Complex.log ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀) -
        Complex.log ((x₁ : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Complex.log ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀))
      (f' := fun u : ℝ ↦ ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀)⁻¹) (fun u _ ↦ ?_) ?_
    · have hslit : (u : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by dsimp [ζ₀]; simp; linarith))
      have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const
          ((y₂ : ℂ) * Complex.I - ζ₀)
      simpa only [Function.comp_def, id_eq, one_div, mul_one] using
        (HasDerivAt.clog (f := id)
          (hasDerivAt_id ((u : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀)) hslit).comp u hd
    · refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun u h0 ↦ ?_) _ _
      have him := congrArg Complex.im h0
      dsimp [ζ₀] at him; simp at him; linarith
  have hright : Complex.I * (∫ θ in y₁..y₂, ((x₂ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)⁻¹) =
      Complex.log ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀) -
        Complex.log ((x₂ : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ Complex.log ((x₂ : ℂ) + (θ : ℂ) * Complex.I - ζ₀))
      (f' := fun θ : ℝ ↦ Complex.I * ((x₂ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)⁻¹)
      (fun θ _ ↦ ?_) ?_
    · have hslit : (x₂ : ℂ) + (θ : ℂ) * Complex.I - ζ₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by dsimp [ζ₀]; simp; linarith))
      have hd : HasDerivAt (fun t : ℝ ↦ (x₂ : ℂ) + (t : ℂ) * Complex.I - ζ₀) Complex.I θ := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add
          (x₂ : ℂ)).sub_const ζ₀
      simpa only [Function.comp_def, id_eq, one_div, mul_comm] using
        (HasDerivAt.clog (f := id)
          (hasDerivAt_id ((x₂ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)) hslit).comp θ hd
    · refine Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ h0 ↦ ?_)) _ _
      have hre := congrArg Complex.re h0
      dsimp [ζ₀] at hre; simp at hre; linarith
  have hleft : Complex.I * (∫ θ in y₁..y₂, ((x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)⁻¹) =
      Complex.log (-((x₁ : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀)) -
        Complex.log (-((x₁ : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ Complex.log (-((x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)))
      (f' := fun θ : ℝ ↦ Complex.I * ((x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀)⁻¹)
      (fun θ _ ↦ ?_) ?_
    · have hslit : -((x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by dsimp [ζ₀]; simp; linarith))
      have hd : HasDerivAt (fun t : ℝ ↦ -((x₁ : ℂ) + (t : ℂ) * Complex.I - ζ₀))
          (-Complex.I) θ := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ (x₁ : ℂ) + (t : ℂ) * Complex.I - ζ₀) Complex.I θ := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add
            (x₁ : ℂ)).sub_const ζ₀
        exact hd0.neg
      have hc := (HasDerivAt.clog (f := id)
        (hasDerivAt_id (-((x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀))) hslit).comp θ hd
      refine hc.congr_deriv ?_
      have hne : (x₁ : ℂ) + (θ : ℂ) * Complex.I - ζ₀ ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0; dsimp [ζ₀] at hre; simp at hre; linarith
      simp only [id_eq]
      field_simp [hne]
    · refine Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ h0 ↦ ?_)) _ _
      have hre := congrArg Complex.re h0
      dsimp [ζ₀] at hre; simp at hre; linarith
  rw [hbot, htop, hright, hleft]
  set wTL : ℂ := (x₁ : ℂ) + (y₂ : ℂ) * Complex.I - ζ₀
  set wBL : ℂ := (x₁ : ℂ) + (y₁ : ℂ) * Complex.I - ζ₀
  have hTL : Complex.log wTL - Complex.log (-wTL) = (Real.pi : ℂ) * Complex.I :=
    log_sub_log_neg_of_im_pos (by dsimp [wTL, ζ₀]; simp; linarith)
  have hBL : Complex.log (-wBL) - Complex.log wBL = (Real.pi : ℂ) * Complex.I := by
    simpa only [neg_neg] using
      log_sub_log_neg_of_im_pos (w := -wBL) (by dsimp [wBL, ζ₀]; simp; linarith)
  linear_combination hTL + hBL

/-- Existence of a finite punctured limit as $w \to 0$ after subtracting the simple pole
$(\alpha w)^{-1}$ from $(1 - \mathrm{e}^{-\alpha w})^{-1}$ for $\alpha > 0$. -/
lemma exists_tendsto_inv_one_sub_cexp_sub_inv {α : ℝ} (hα : 0 < α) :
    ∃ L : ℂ, Tendsto (fun w : ℂ ↦ (1 - Complex.exp (-(α : ℂ) * w))⁻¹ - ((α : ℂ) * w)⁻¹)
      (𝓝[≠] 0) (𝓝 L) := by
  let ψ : ℂ → ℂ := fun w ↦ ∫ t in (0 : ℝ)..1, Complex.exp (-(t : ℂ) * (α : ℂ) * w)
  have hψ_diff : Differentiable ℂ ψ := by
    intro w₀
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℂ) (μ := volume) (a := 0) (b := 1) (x₀ := w₀)
      (F := fun w (t : ℝ) ↦ Complex.exp (-(t : ℂ) * (α : ℂ) * w))
      (F' := fun w (t : ℝ) ↦ -(t : ℂ) * (α : ℂ) * Complex.exp (-(t : ℂ) * (α : ℂ) * w))
      (s := Metric.ball w₀ 1) (Metric.ball_mem_nhds w₀ zero_lt_one)
      (bound := fun _ ↦ α * Real.exp (α * (‖w₀‖ + 1)))
      (by
        filter_upwards [Metric.ball_mem_nhds w₀ zero_lt_one] with w _
        exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-(t : ℂ) * (α : ℂ) * w)).aestronglyMeasurable)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (by
        refine ae_of_all _ fun t ht w hw ↦ ?_
        rw [uIoc_of_le zero_le_one] at ht
        have hw_dist : ‖w - w₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
          calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
            _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖w₀‖ := by linarith
            _ = ‖w₀‖ + 1 := add_comm _ _
        have hre : (-(t : ℂ) * (α : ℂ) * w).re ≤ α * (‖w₀‖ + 1) := by
          calc (-(t : ℂ) * (α : ℂ) * w).re
              ≤ ‖-(t : ℂ) * (α : ℂ) * w‖ := Complex.re_le_norm _
            _ = |t| * α * ‖w‖ := by
              simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
            _ ≤ 1 * α * (‖w₀‖ + 1) := by
              rw [abs_of_nonneg ht.1.le]
              exact mul_le_mul (mul_le_mul_of_nonneg_right ht.2 hα.le) hw_le
                (norm_nonneg w) (by positivity)
            _ = α * (‖w₀‖ + 1) := by rw [one_mul]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1.le, abs_of_pos hα,
          Complex.norm_exp]
        exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_right ht.2 hα.le)
          (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity))
      intervalIntegrable_const
      (by
        refine ae_of_all _ fun t _ w _ ↦ ?_
        have hd : HasDerivAt (fun u : ℂ ↦ -(t : ℂ) * (α : ℂ) * u) (-(t : ℂ) * (α : ℂ)) w := by
          simpa using (hasDerivAt_id w).const_mul (-(t : ℂ) * (α : ℂ))
        exact (hd.cexp).congr_deriv (by ring))
    exact hderiv.2.differentiableAt
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  have hψ_prod : ∀ w : ℂ, w ≠ 0 → ((α : ℂ) * w) * ψ w = 1 - Complex.exp (-(α : ℂ) * w) := by
    intro w hw
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have haw : (α : ℂ) * w ≠ 0 := mul_ne_zero hαc hw
    have hftc : ψ w =
        -(Complex.exp (-(1 : ℂ) * (α : ℂ) * w) / ((α : ℂ) * w)) -
          -(Complex.exp (-(0 : ℂ) * (α : ℂ) * w) / ((α : ℂ) * w)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -(Complex.exp (-(s : ℂ) * (α : ℂ) * w) / ((α : ℂ) * w)))
        (f' := fun s : ℝ ↦ Complex.exp (-(s : ℂ) * (α : ℂ) * w))
        (fun t _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hd : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * (α : ℂ) * w) (-((α : ℂ) * w)) t :=
        ((((Complex.ofRealCLM.hasDerivAt (x := t)).neg).mul_const (α : ℂ)).mul_const w).congr_deriv
          (by simp)
      refine (hd.cexp.div_const ((α : ℂ) * w)).neg.congr_deriv ?_
      field_simp [hαc, hw]
    rw [hftc]
    simp only [neg_mul, one_mul, zero_mul, neg_zero, Complex.exp_zero]
    field_simp [hαc, hw]
    ring
  have hslope := (hψ_diff 0).hasDerivAt.tendsto_slope_zero
  rw [hψ0] at hslope
  have hcont_ψ : ContinuousAt ψ 0 := (hψ_diff 0).continuousAt
  refine ⟨-(deriv ψ 0) * ((α : ℂ) * ψ 0)⁻¹, ?_⟩
  have hinv : ContinuousAt (fun w : ℂ ↦ ((α : ℂ) * ψ w)⁻¹) 0 :=
    (continuousAt_const.mul hcont_ψ).inv₀ (by simp [hψ0, hα.ne'])
  have hlim := hslope.neg.mul (hinv.tendsto.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  have hne_ψ : ∀ᶠ w : ℂ in 𝓝 0, ψ w ≠ 0 :=
    hcont_ψ.eventually_ne (by simp [hψ0])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne_ψ] with w hw0 hwψ
  have haw : (α : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') hw0
  rw [← hψ_prod w hw0, smul_eq_mul, inv_eq_one_div, one_div_mul_eq_div, zero_add]
  field_simp [haw, hwψ]
  ring

/-- Complex exponential identity $2 i \sin(\alpha\pi) = \mathrm{e}^{i\alpha\pi} -
\mathrm{e}^{-i\alpha\pi}$. -/
lemma two_mul_sin_mul_I (α : ℝ) :
    2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I =
      Complex.exp ((α : ℂ) * Real.pi * Complex.I) -
        Complex.exp (-(α : ℂ) * Real.pi * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin,
    show -((α : ℂ) * Real.pi) * Complex.I = -(α : ℂ) * Real.pi * Complex.I by ring]
  linear_combination (Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
    Complex.exp ((α : ℂ) * Real.pi * Complex.I)) * Complex.I_sq

private lemma diff_branch_quotient_right (α r₀ : ℝ) :
    Complex.exp ((α : ℂ) * Real.pi * Complex.I) /
        (1 - (r₀ : ℂ) * Complex.exp ((α : ℂ) * Real.pi * Complex.I)) -
      Complex.exp (-(α : ℂ) * Real.pi * Complex.I) /
        (1 - (r₀ : ℂ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I)) =
      (2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I) /
        ((‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (r₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  set z₀ : ℂ := Complex.exp (-(α : ℂ) * Real.pi * Complex.I)
  have hstar : star z₀ = Complex.exp ((α : ℂ) * Real.pi * Complex.I) := by
    dsimp [z₀]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hz_mul : z₀ * star z₀ = 1 := by
    rw [hstar]; dsimp [z₀]; rw [← Complex.exp_add]; simp
  have hnorm_eq : ((‖z₀ - (r₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (1 - (r₀ : ℂ) * star z₀) * (1 - (r₀ : ℂ) * z₀) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, Complex.conj_ofReal]
    change (z₀ - (r₀ : ℂ)) * (star z₀ - (r₀ : ℂ)) = _
    calc (z₀ - (r₀ : ℂ)) * (star z₀ - (r₀ : ℂ))
        = z₀ * star z₀ - (r₀ : ℂ) * (z₀ + star z₀) + (r₀ : ℂ) ^ 2 := by ring
      _ = 1 - (r₀ : ℂ) * (z₀ + star z₀) + (r₀ : ℂ) ^ 2 * (z₀ * star z₀) := by rw [hz_mul]; ring
      _ = (1 - (r₀ : ℂ) * star z₀) * (1 - (r₀ : ℂ) * z₀) := by ring
  have hnum_eq : star z₀ * (1 - (r₀ : ℂ) * z₀) - (1 - (r₀ : ℂ) * star z₀) * z₀ =
      2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I := by
    rw [two_mul_sin_mul_I, ← hstar]; ring
  rw [← hstar, hnorm_eq]
  by_cases hden : (1 - (r₀ : ℂ) * star z₀) * (1 - (r₀ : ℂ) * z₀) = 0
  · rw [hden, div_zero]
    have hconj_den : star (1 - (r₀ : ℂ) * z₀) = 1 - (r₀ : ℂ) * star z₀ := by
      simp [Complex.conj_ofReal]
    have hboth : 1 - (r₀ : ℂ) * star z₀ = 0 ∧ 1 - (r₀ : ℂ) * z₀ = 0 := by
      rcases mul_eq_zero.mp hden with h1 | h2
      · refine ⟨h1, ?_⟩; rw [← hconj_den] at h1; exact star_eq_zero.mp h1
      · refine ⟨?_, h2⟩; rw [← hconj_den, h2, star_zero]
    rw [hboth.1, hboth.2, div_zero, div_zero, sub_zero]
  · have h1 : 1 - (r₀ : ℂ) * star z₀ ≠ 0 := left_ne_zero_of_mul hden
    have h2 : 1 - (r₀ : ℂ) * z₀ ≠ 0 := right_ne_zero_of_mul hden
    rw [div_sub_div _ _ h1 h2, hnum_eq]

/-- Algebraic branch-cut jump identity across $\mathrm{Im}\,\zeta = \pm\pi$ on the left half-strip.
-/
lemma diff_branch_quotient_left (α t lam : ℝ) :
    (1 - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * Complex.exp ((α : ℂ) * Real.pi * Complex.I))⁻¹ -
      (1 - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) * Complex.exp (-(α : ℂ) * Real.pi * Complex.I))⁻¹ =
      (2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I * ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ)) /
        ((‖(1 : ℂ) - ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) *
          Complex.exp (-(α : ℂ) * Real.pi * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  set z₀ : ℂ := Complex.exp (-(α : ℂ) * Real.pi * Complex.I)
  set r₀ : ℝ := lam ^ α * t ^ (-α)
  have hstar : star z₀ = Complex.exp ((α : ℂ) * Real.pi * Complex.I) := by
    dsimp [z₀]; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have hr₀c : (r₀ : ℂ) = ((lam ^ α : ℝ) : ℂ) * (t ^ (-α) : ℝ) := by simp [r₀]
  have hnorm_eq : ((‖(1 : ℂ) - (r₀ : ℂ) * z₀‖ ^ 2 : ℝ) : ℂ) =
      (1 - (r₀ : ℂ) * star z₀) * (1 - (r₀ : ℂ) * z₀) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, map_mul,
      Complex.conj_ofReal]
    change (1 - (r₀ : ℂ) * z₀) * (1 - (r₀ : ℂ) * star z₀) = _
    ring
  have hnum_eq : 1 * (1 - (r₀ : ℂ) * z₀) - (1 - (r₀ : ℂ) * star z₀) * 1 =
      2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I * (r₀ : ℂ) := by
    rw [two_mul_sin_mul_I, ← hstar]; ring
  rw [← hstar, ← hr₀c, hnorm_eq, ← one_div, ← one_div]
  by_cases hden : (1 - (r₀ : ℂ) * star z₀) * (1 - (r₀ : ℂ) * z₀) = 0
  · rw [hden, div_zero]
    have hconj_den : star (1 - (r₀ : ℂ) * z₀) = 1 - (r₀ : ℂ) * star z₀ := by
      simp [Complex.conj_ofReal]
    have hboth : 1 - (r₀ : ℂ) * star z₀ = 0 ∧ 1 - (r₀ : ℂ) * z₀ = 0 := by
      rcases mul_eq_zero.mp hden with h1 | h2
      · refine ⟨h1, ?_⟩; rw [← hconj_den] at h1; exact star_eq_zero.mp h1
      · refine ⟨?_, h2⟩; rw [← hconj_den, h2, star_zero]
    rw [hboth.1, hboth.2, div_zero, sub_zero]
  · have h1 : 1 - (r₀ : ℂ) * star z₀ ≠ 0 := left_ne_zero_of_mul hden
    have h2 : 1 - (r₀ : ℂ) * z₀ ≠ 0 := right_ne_zero_of_mul hden
    rw [div_sub_div _ _ h1 h2, hnum_eq, hr₀c]
    ring

/-! ### Half-Strip Contour Integrals for $0 < \lambda < 1$ -/

/-- Right half-strip contour evaluation for $0 < \alpha$, $\alpha \notin \mathbb{N}$, and
$0 < \lambda < 1$. -/
theorem haraHino_contour_right {α lam : ℝ} (hα : 0 < α) (hnotint : ∀ n : ℕ, α ≠ n)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (k : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (-Real.pi)..Real.pi,
          ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ ((α * (k : ℝ) : ℝ) : ℂ) *
            ((lam ^ (α * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-((α * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) /
            (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((θ : ℂ) * Complex.I))) =
      ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1,
          ((t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
            (lam ^ (α * (k : ℝ)) /
              ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
                (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
  set a : ℝ := α * (k : ℝ)
  set b : ℝ := α * ((k + 1 : ℕ) : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hlamα_lt : lam ^ α < 1 := Real.rpow_lt_one hlam0.le hlam1 hα
  have hlamα_pos : 0 < lam ^ α := Real.rpow_pos_of_pos hlam0 α
  have hden_ge : ∀ ζ : ℂ, 0 ≤ ζ.re →
      1 - lam ^ α ≤ ‖1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ)‖ := by
    intro ζ hre
    have hnorm_w : ‖((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ)‖ ≤ lam ^ α := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamα_pos, Complex.norm_exp]
      have hre_le : (-(α : ℂ) * ζ).re ≤ 0 := by simp; nlinarith
      exact mul_le_of_le_one_right hlamα_pos.le (Real.exp_le_one_iff.mpr hre_le)
    calc 1 - lam ^ α
        ≤ ‖(1 : ℂ)‖ - ‖((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ)‖ := by
          rw [norm_one]; linarith
      _ ≤ ‖1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ)‖ := norm_sub_norm_le _ _
  have hden_id : ∀ u θ : ℝ,
      1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
          Complex.exp (-(α : ℂ) * (θ : ℂ) * Complex.I) := by
    intro u θ
    rw [Real.mul_rpow hlam0.le (Real.exp_pos (-u)).le, ← Real.exp_mul,
      Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  have hden_bot : ∀ u : ℝ,
      1 - ((lam ^ α : ℝ) : ℂ) *
          Complex.exp (-(α : ℂ) * ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) =
        1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
          Complex.exp ((α : ℂ) * Real.pi * Complex.I) := by
    intro u; rw [hden_id]; congr 3; push_cast; ring
  have hden_top : ∀ u : ℝ,
      1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((u : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
          Complex.exp (-(α : ℂ) * Real.pi * Complex.I) := fun u ↦ hden_id u Real.pi
  let g₂ : ℂ → ℂ := fun ζ ↦
    ((1 : ℂ) + Complex.exp ζ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
      Complex.exp (-(b : ℂ) * ζ) /
      (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ))
  have hg₂_diff : ∀ ζ : ℂ, 0 ≤ ζ.re → -Real.pi < ζ.im → ζ.im < Real.pi →
      DifferentiableAt ℂ g₂ ζ := by
    intro ζ hre hlo hhi
    have hζ : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
    have hslit : (1 : ℂ) + Complex.exp ζ ∈ Complex.slitPlane := by
      rw [hζ]; exact one_add_cexp_mem_slitPlane hlo hhi
    have hden_ne : 1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ζ) ≠ 0 := by
      intro h0
      have := hden_ge ζ hre
      rw [h0, norm_zero] at this
      linarith
    have hnum : DifferentiableAt ℂ (fun w : ℂ ↦
        ((1 : ℂ) + Complex.exp w) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
          Complex.exp (-(b : ℂ) * w)) ζ :=
      ((((differentiableAt_const 1).add differentiableAt_id.cexp).cpow_const hslit).mul_const
        _).mul (differentiableAt_id.const_mul (-(b : ℂ))).cexp
    have hden : DifferentiableAt ℂ
        (fun w : ℂ ↦ 1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * w)) ζ :=
      (differentiableAt_const 1).sub
        ((differentiableAt_id.const_mul (-(α : ℂ))).cexp.const_mul _)
    exact hnum.div hden hden_ne
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrect : ∀ {R δ : ℝ}, 1 < R → 0 < δ → δ < Real.pi / 2 →
      (∫ u in (0 : ℝ)..(Real.log R), g₂ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) -
      (∫ u in (0 : ℝ)..(Real.log R), g₂ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) +
      Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
        g₂ ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) -
      Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
        g₂ ((0 : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
    intro R δ hR hδ0 hδpi
    have hlog_pos : 0 < Real.log R := Real.log_pos hR
    refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn g₂
      ⟨0, -Real.pi + δ⟩ ⟨Real.log R, Real.pi - δ⟩ fun ζ hζ ↦ ?_
    rw [Complex.mem_reProdIm, uIcc_of_le (by dsimp; exact hlog_pos.le),
      uIcc_of_le (by dsimp; linarith [Real.pi_pos])] at hζ
    refine (hg₂_diff ζ hζ.1.1 ?_ ?_).differentiableWithinAt <;>
      linarith [hζ.2.1, hζ.2.2, Real.pi_pos]
  have hdelta_lim : ∀ {R : ℝ}, 1 < R →
      (∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I) /
              ((‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
                (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ))) +
        Complex.I * (∫ θ in (-Real.pi)..Real.pi,
          g₂ ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, g₂ ((θ : ℂ) * Complex.I)) = 0 := by
    intro R hR
    have hlog_pos : 0 < Real.log R := Real.log_pos hR
    have hbound_fn : ∀ {u δ : ℝ}, 0 ≤ u → u ≤ Real.log R → 0 < δ → δ < Real.pi / 2 →
        ‖g₂ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)‖ ≤
          (1 + R) ^ a * lam ^ b / (1 - lam ^ α) ∧
        ‖g₂ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)‖ ≤
          (1 + R) ^ a * lam ^ b / (1 - lam ^ α) := by
      intro u δ hu0 huR _ _
      have heu_le : Real.exp u ≤ R :=
        (Real.exp_le_exp.mpr huR).trans_eq (Real.exp_log (by linarith))
      have h1 : ∀ φ : ℝ,
          ‖g₂ ((u : ℂ) + (φ : ℂ) * Complex.I)‖ ≤ (1 + R) ^ a * lam ^ b / (1 - lam ^ α) := by
        intro φ
        dsimp only [g₂]
        rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hlam0 b), Complex.norm_exp]
        have hnorm_base : ‖(1 : ℂ) + Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖ ≤ 1 + R := by
          calc ‖(1 : ℂ) + Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ = 1 + Real.exp u := by simp [Complex.norm_exp]
            _ ≤ 1 + R := by linarith
        have hre_exp : (-(b : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I)).re ≤ 0 := by
          simpa using mul_nonneg (by positivity : 0 ≤ b) hu0
        have hden := hden_ge ((u : ℂ) + (φ : ℂ) * Complex.I) (by simp [hu0])
        refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hlamα_lt) hden
        calc ‖((1 : ℂ) + Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) ^ (a : ℂ)‖ *
              lam ^ b * Real.exp (-(b : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I)).re
            ≤ (1 + R) ^ a * lam ^ b * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (norm_cpow_ofReal_le_rpow ha0 hnorm_base)
                (by positivity)) (Real.exp_le_one_iff.mpr hre_exp) (Real.exp_pos _).le
                (by positivity)
          _ = (1 + R) ^ a * lam ^ b := mul_one _
      exact ⟨h1 _, h1 _⟩
    have hbot : Tendsto (fun δ : ℝ ↦
        ∫ u in (0 : ℝ)..(Real.log R), g₂ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            (Complex.exp ((α : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp ((α : ℂ) * Real.pi * Complex.I))))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 + R) ^ a * lam ^ b / (1 - lam ^ α)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        rw [uIoc_of_le hlog_pos.le]
        have hcont : ContinuousOn
            (fun u : ℝ ↦ g₂ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I))
            (Ioc 0 (Real.log R)) := fun u hu ↦
          (hg₂_diff _ (by simp [hu.1.le]) (by simp; linarith [hδ.1])
            (by simp; linarith [hδ.2, Real.pi_pos])).continuousAt.comp
            (Complex.continuous_ofReal.add continuous_const).continuousAt |>.continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hlog_pos.le] at hu
        exact (hbound_fn hu.1.le hu.2 hδ.1 hδ.2).2
      · filter_upwards with u hu
        rw [uIoc_of_le hlog_pos.le] at hu
        have heu1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu.1
        have hpow_lim : Tendsto (fun δ : ℝ ↦
            ((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) ^ (a : ℂ))
            (𝓝[>] 0) (𝓝 (((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) *
              Complex.exp (-(a : ℂ) * Real.pi * Complex.I))) := by
          have hslit : ((Real.exp u - 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
            Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr heu1)
          have hlim_neg : Tendsto (fun δ : ℝ ↦
              -((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)))
              (𝓝[>] 0) (𝓝 ((Real.exp u - 1 : ℝ) : ℂ)) := by
            have hc : ContinuousAt (fun δ : ℝ ↦
                -((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I))) 0 := by
              fun_prop
            have heval :
                -((1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I)) =
                ((Real.exp u - 1 : ℝ) : ℂ) := by
              rw [show (u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I =
                (u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
              simp; ring
            rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
          have hc_pow := ((continuousAt_cpow_const (b := (a : ℂ)) hslit).tendsto.comp
            hlim_neg).mul_const (Complex.exp (-(a : ℂ) * Real.pi * Complex.I))
          refine hc_pow.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
            δ hδ
          set w : ℂ := (1 : ℂ) + Complex.exp ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)
          have hw_im : (-w).im > 0 := by
            dsimp only [w]
            rw [Complex.neg_im, Complex.add_im, Complex.one_im, zero_add, Complex.exp_add,
              ← Complex.ofReal_exp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
              show -Real.pi + δ = δ - Real.pi by ring, Real.sin_sub_pi, mul_neg, neg_neg]
            exact mul_pos (Real.exp_pos u)
              (Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [hδ.2, Real.pi_pos]))
          have hlog_w : Complex.log w = Complex.log (-w) - (Real.pi : ℂ) * Complex.I := by
            have hl := log_sub_log_neg_of_im_pos hw_im; rw [neg_neg] at hl; linear_combination -hl
          have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
          dsimp only [Function.comp_def]
          rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0),
            hlog_w, ← Complex.exp_add]
          congr 1; ring
        have hrest_lim : Tendsto (fun δ : ℝ ↦
            ((lam ^ b : ℝ) : ℂ) *
              Complex.exp (-(b : ℂ) * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) /
              (1 - ((lam ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I))))
            (𝓝[>] 0) (𝓝 (((lam ^ b : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
              Complex.exp ((b : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp ((α : ℂ) * Real.pi * Complex.I)))) := by
          have hden0 : 1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
              Complex.exp ((α : ℂ) * Real.pi * Complex.I) ≠ 0 := by
            have hge := hden_ge ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) (by simp [hu.1.le])
            rw [hden_bot u] at hge; intro h0; rw [h0, norm_zero] at hge; linarith
          have hc : ContinuousAt (fun δ : ℝ ↦
              ((lam ^ b : ℝ) : ℂ) *
                Complex.exp (-(b : ℂ) * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) /
                (1 - ((lam ^ α : ℝ) : ℂ) *
                  Complex.exp (-(α : ℂ) * ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)))) 0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [add_zero, hden_bot u]; exact hden0)
          have heval :
              ((lam ^ b : ℝ) : ℂ) *
                Complex.exp (-(b : ℂ) * ((u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I)) /
                (1 - ((lam ^ α : ℝ) : ℂ) *
                  Complex.exp (-(α : ℂ) * ((u : ℂ) + ((-Real.pi + (0 : ℝ) : ℝ) : ℂ) * Complex.I))) =
              ((lam ^ b : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
                Complex.exp ((b : ℂ) * Real.pi * Complex.I) /
                (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                  Complex.exp ((α : ℂ) * Real.pi * Complex.I)) := by
            rw [add_zero, hden_bot u,
              show -(b : ℂ) * ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
                -(b : ℂ) * (u : ℂ) + (b : ℂ) * Real.pi * Complex.I by push_cast; ring,
              Complex.exp_add, ← mul_assoc]
          rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have hphase : Complex.exp (-(a : ℂ) * Real.pi * Complex.I) *
            Complex.exp ((b : ℂ) * Real.pi * Complex.I) =
            Complex.exp ((α : ℂ) * Real.pi * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; dsimp [a, b]; push_cast; ring
        have hlim_eq : (((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) *
              Complex.exp (-(a : ℂ) * Real.pi * Complex.I)) *
            (((lam ^ b : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
              Complex.exp ((b : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp ((α : ℂ) * Real.pi * Complex.I))) =
            ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
              Complex.exp (-(b : ℂ) * (u : ℂ)) *
              (Complex.exp ((α : ℂ) * Real.pi * Complex.I) /
                (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                  Complex.exp ((α : ℂ) * Real.pi * Complex.I))) := by rw [← hphase]; ring
        exact (hlim_eq ▸ hpow_lim.mul hrest_lim).congr fun δ ↦ by dsimp [g₂]; ring
    have htop : Tendsto (fun δ : ℝ ↦
        ∫ u in (0 : ℝ)..(Real.log R), g₂ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            (Complex.exp (-(α : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I))))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 + R) ^ a * lam ^ b / (1 - lam ^ α)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        rw [uIoc_of_le hlog_pos.le]
        have hcont : ContinuousOn
            (fun u : ℝ ↦ g₂ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I))
            (Ioc 0 (Real.log R)) := fun u hu ↦
          (hg₂_diff _ (by simp [hu.1.le]) (by simp; linarith [hδ.2, Real.pi_pos])
            (by simp; linarith [hδ.1])).continuousAt.comp
            (Complex.continuous_ofReal.add continuous_const).continuousAt |>.continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        refine ae_of_all _ fun u hu ↦ ?_
        rw [uIoc_of_le hlog_pos.le] at hu
        exact (hbound_fn hu.1.le hu.2 hδ.1 hδ.2).1
      · filter_upwards with u hu
        rw [uIoc_of_le hlog_pos.le] at hu
        have heu1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu.1
        have hpow_lim : Tendsto (fun δ : ℝ ↦
            ((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) ^ (a : ℂ))
            (𝓝[>] 0) (𝓝 (((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) *
              Complex.exp ((a : ℂ) * Real.pi * Complex.I))) := by
          have hslit : ((Real.exp u - 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
            Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr heu1)
          have hlim_neg : Tendsto (fun δ : ℝ ↦
              -((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)))
              (𝓝[>] 0) (𝓝 ((Real.exp u - 1 : ℝ) : ℂ)) := by
            have hc : ContinuousAt (fun δ : ℝ ↦
                -((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I))) 0 := by
              fun_prop
            have heval :
                -((1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I)) =
                ((Real.exp u - 1 : ℝ) : ℂ) := by
              rw [show (u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I =
                (u : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
                Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
              simp; ring
            rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
          have hc_pow := ((continuousAt_cpow_const (b := (a : ℂ)) hslit).tendsto.comp
            hlim_neg).mul_const (Complex.exp ((a : ℂ) * Real.pi * Complex.I))
          refine hc_pow.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
            δ hδ
          set w : ℂ := (1 : ℂ) + Complex.exp ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)
          have hw_im : w.im > 0 := by
            dsimp only [w]
            rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_add, ← Complex.ofReal_exp,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
            exact mul_pos (Real.exp_pos u)
              (Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [hδ.2, Real.pi_pos]))
          have hlog_w : Complex.log w = Complex.log (-w) + (Real.pi : ℂ) * Complex.I := by
            linear_combination log_sub_log_neg_of_im_pos hw_im
          have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
          dsimp only [Function.comp_def]
          rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0),
            hlog_w, ← Complex.exp_add]
          congr 1; ring
        have hrest_lim : Tendsto (fun δ : ℝ ↦
            ((lam ^ b : ℝ) : ℂ) *
              Complex.exp (-(b : ℂ) * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) /
              (1 - ((lam ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I))))
            (𝓝[>] 0) (𝓝 (((lam ^ b : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
              Complex.exp (-(b : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I)))) := by
          have hden0 : 1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
              Complex.exp (-(α : ℂ) * Real.pi * Complex.I) ≠ 0 := by
            have hge := hden_ge ((u : ℂ) + (Real.pi : ℂ) * Complex.I) (by simp [hu.1.le])
            rw [hden_top u] at hge; intro h0; rw [h0, norm_zero] at hge; linarith
          have hc : ContinuousAt (fun δ : ℝ ↦
              ((lam ^ b : ℝ) : ℂ) *
                Complex.exp (-(b : ℂ) * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) /
                (1 - ((lam ^ α : ℝ) : ℂ) *
                  Complex.exp (-(α : ℂ) * ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)))) 0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [sub_zero, hden_top u]; exact hden0)
          have heval :
              ((lam ^ b : ℝ) : ℂ) *
                Complex.exp (-(b : ℂ) * ((u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I)) /
                (1 - ((lam ^ α : ℝ) : ℂ) *
                  Complex.exp (-(α : ℂ) * ((u : ℂ) + ((Real.pi - (0 : ℝ) : ℝ) : ℂ) * Complex.I))) =
              ((lam ^ b : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
                Complex.exp (-(b : ℂ) * Real.pi * Complex.I) /
                (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                  Complex.exp (-(α : ℂ) * Real.pi * Complex.I)) := by
            rw [sub_zero, hden_top u,
              show -(b : ℂ) * ((u : ℂ) + (Real.pi : ℂ) * Complex.I) =
                -(b : ℂ) * (u : ℂ) + -(b : ℂ) * Real.pi * Complex.I by ring,
              Complex.exp_add, ← mul_assoc]
          rw [← heval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have hphase : Complex.exp ((a : ℂ) * Real.pi * Complex.I) *
            Complex.exp (-(b : ℂ) * Real.pi * Complex.I) =
            Complex.exp (-(α : ℂ) * Real.pi * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; dsimp [a, b]; push_cast; ring
        have hlim_eq : (((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) *
              Complex.exp ((a : ℂ) * Real.pi * Complex.I)) *
            (((lam ^ b : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (u : ℂ)) *
              Complex.exp (-(b : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I))) =
            ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
              Complex.exp (-(b : ℂ) * (u : ℂ)) *
              (Complex.exp (-(α : ℂ) * Real.pi * Complex.I) /
                (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                  Complex.exp (-(α : ℂ) * Real.pi * Complex.I))) := by rw [← hphase]; ring
        exact (hlim_eq ▸ hpow_lim.mul hrest_lim).congr fun δ ↦ by dsimp [g₂]; ring
    have hvert : ∀ c : ℝ, 0 ≤ c → Tendsto (fun δ : ℝ ↦
        ∫ θ in (-Real.pi + δ)..(Real.pi - δ), g₂ ((c : ℂ) + (θ : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 (∫ θ in (-Real.pi)..Real.pi, g₂ ((c : ℂ) + (θ : ℂ) * Complex.I))) := by
      intro c hc0
      let g_c : ℝ → ℂ := fun θ ↦ g₂ ((c : ℂ) + (θ : ℂ) * Complex.I)
      have hcont_on : ContinuousOn g_c (Ioo (-Real.pi) Real.pi) := fun θ hθ ↦
        (hg₂_diff _ (by simp [hc0]) (by simp [hθ.1]) (by simp [hθ.2])).continuousAt.comp
          (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt |>.continuousWithinAt
      have hint_c : IntervalIntegrable g_c volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpi_le]
        refine (integrableOn_const
          (C := (1 + Real.exp c) ^ a * lam ^ b / (1 - lam ^ α))
          (hs := measure_Ioo_lt_top.ne)).mono'
          (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ _
        dsimp only [g_c, g₂]
        rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hlam0 b), Complex.norm_exp]
        have hnorm_base :
            ‖(1 : ℂ) + Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 1 + Real.exp c := by
          calc ‖(1 : ℂ) + Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)‖ := norm_add_le _ _
            _ = 1 + Real.exp c := by simp [Complex.norm_exp]
        have hre_exp : (-(b : ℂ) * ((c : ℂ) + (θ : ℂ) * Complex.I)).re ≤ 0 := by
          simpa using mul_nonneg (by positivity : 0 ≤ b) hc0
        have hden := hden_ge ((c : ℂ) + (θ : ℂ) * Complex.I) (by simp [hc0])
        refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hlamα_lt) hden
        calc ‖((1 : ℂ) + Complex.exp ((c : ℂ) + (θ : ℂ) * Complex.I)) ^ (a : ℂ)‖ *
              lam ^ b * Real.exp (-(b : ℂ) * ((c : ℂ) + (θ : ℂ) * Complex.I)).re
            ≤ (1 + Real.exp c) ^ a * lam ^ b * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (norm_cpow_ofReal_le_rpow ha0 hnorm_base)
                (by positivity)) (Real.exp_le_one_iff.mpr hre_exp) (Real.exp_pos _).le
                (by positivity)
          _ = (1 + Real.exp c) ^ a * lam ^ b := mul_one _
      have hid0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hlo_t : Tendsto (fun δ : ℝ ↦ -Real.pi + δ) (𝓝[>] 0) (𝓝 (-Real.pi)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := -Real.pi)).add hid0
      have hhi_t : Tendsto (fun δ : ℝ ↦ Real.pi - δ) (𝓝[>] 0) (𝓝 Real.pi) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := Real.pi)).sub hid0
      refine tendsto_intervalIntegral_of_tendsto_endpoints hpi_le hint_c hlo_t hhi_t ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        exact ⟨by linarith [hδ.1], by linarith [hδ.2, Real.pi_pos]⟩
      · filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
          δ hδ
        exact ⟨by linarith [hδ.2, Real.pi_pos], by linarith [hδ.1]⟩
    have hcomb := ((hbot.sub htop).add ((hvert (Real.log R) hlog_pos.le).const_smul Complex.I)).sub
      ((hvert 0 le_rfl).const_smul Complex.I)
    have hev0 : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (∫ u in (0 : ℝ)..(Real.log R), g₂ ((u : ℂ) + ((-Real.pi + δ : ℝ) : ℂ) * Complex.I)) -
        (∫ u in (0 : ℝ)..(Real.log R), g₂ ((u : ℂ) + ((Real.pi - δ : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
          g₂ ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) -
        Complex.I • (∫ θ in (-Real.pi + δ)..(Real.pi - δ),
          g₂ ((0 : ℂ) + (θ : ℂ) * Complex.I)) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with
        δ hδ
      exact hrect hR hδ.1 hδ.2
    have hlim_zero := tendsto_nhds_unique (hcomb.congr' hev0) tendsto_const_nhds
    have hpref_cont : ContinuousOn (fun u : ℝ ↦
        ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
          Complex.exp (-(b : ℂ) * (u : ℂ))) (uIcc 0 (Real.log R)) := by
      rw [uIcc_of_le hlog_pos.le]
      have hpow_c : ContinuousOn (fun u : ℝ ↦ ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ))
          (Icc 0 (Real.log R)) := by
        refine (Complex.continuous_ofReal.continuousOn.comp
          (ContinuousOn.rpow_const (by fun_prop : ContinuousOn (fun u : ℝ ↦ Real.exp u - 1) _)
            fun _ _ ↦ Or.inr ha0) (mapsTo_univ _ _)).congr fun u hu ↦ ?_
        exact (Complex.ofReal_cpow (sub_nonneg.mpr (Real.one_le_exp hu.1)) a).symm
      exact (hpow_c.mul continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
    have hc_rpow : ContinuousOn (fun u : ℝ ↦ (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ))
        (uIcc 0 (Real.log R)) :=
      Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (by fun_prop) fun u _ ↦
          Or.inl (mul_pos hlam0 (Real.exp_pos (-u))).ne') (mapsTo_univ _ _)
    have hsub_int :
        (∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            (Complex.exp ((α : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp ((α : ℂ) * Real.pi * Complex.I)))) -
        (∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            (Complex.exp (-(α : ℂ) * Real.pi * Complex.I) /
              (1 - (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ) *
                Complex.exp (-(α : ℂ) * Real.pi * Complex.I)))) =
        ∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I) /
              ((‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
                (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
      have hint1 := (hpref_cont.mul ((continuousOn_const (c := Complex.exp ((α : ℂ) * Real.pi *
          Complex.I))).div ((continuousOn_const (c := (1 : ℂ))).sub (hc_rpow.mul (continuousOn_const
          (c := Complex.exp ((α : ℂ) * Real.pi * Complex.I))))) fun u hu ↦ by
        rw [uIcc_of_le hlog_pos.le] at hu
        have hge := hden_ge ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) (by simp [hu.1])
        rw [hden_bot u] at hge; intro h0; dsimp at h0
        rw [h0, norm_zero] at hge; linarith)).intervalIntegrable (μ := volume)
      have hint2 := (hpref_cont.mul ((continuousOn_const (c := Complex.exp (-(α : ℂ) * Real.pi *
          Complex.I))).div ((continuousOn_const (c := (1 : ℂ))).sub (hc_rpow.mul (continuousOn_const
          (c := Complex.exp (-(α : ℂ) * Real.pi * Complex.I))))) fun u hu ↦ by
        rw [uIcc_of_le hlog_pos.le] at hu
        have hge := hden_ge ((u : ℂ) + (Real.pi : ℂ) * Complex.I) (by simp [hu.1])
        rw [hden_top u] at hge; intro h0; dsimp at h0
        rw [h0, norm_zero] at hge; linarith)).intervalIntegrable (μ := volume)
      refine (intervalIntegral.integral_sub hint1 hint2).symm.trans
        (intervalIntegral.integral_congr fun u _ ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
      rw [← mul_sub, diff_branch_quotient_right]
    rw [hsub_int] at hlim_zero
    simpa [smul_eq_mul, zero_add] using hlim_zero
  let H : ℝ → ℝ := fun t ↦
    t ^ (α - 1) * (1 - t) ^ (α * (k : ℝ)) *
      (lam ^ (α * (k : ℝ)) /
        ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) - (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2)
  have hden_pos : ∀ t : ℝ, 0 < ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
      (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2 := by
    intro t
    have hsin := sin_mul_pi_ne_zero_of_not_nat hα hnotint
    have him_ne : (Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
        (((lam * t) ^ α : ℝ) : ℂ)).im ≠ 0 := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero,
        show -(α : ℂ) * Real.pi * Complex.I = ((-(α * Real.pi) : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      exact neg_ne_zero.mpr hsin
    have hne0 : Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
        (((lam * t) ^ α : ℝ) : ℂ) ≠ 0 := fun hz ↦ him_ne (by rw [hz, Complex.zero_im])
    exact sq_pos_of_pos (norm_pos_iff.mpr hne0)
  have hH_cont_on : ∀ {s : Set ℝ}, (∀ t ∈ s, 0 < t ∧ t ≤ 1) → ContinuousOn H s := by
    intro s hs
    dsimp only [H]
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) s :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hs t ht).1.ne'
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (α * (k : ℝ))) s :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ _ ↦ Or.inr (by positivity)
    have hden_c : ContinuousOn (fun t : ℝ ↦
        ‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
          (((lam * t) ^ α : ℝ) : ℂ)‖ ^ 2) s := by
      refine ContinuousOn.pow (ContinuousOn.norm (continuousOn_const.sub ?_)) 2
      exact Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ Or.inl (mul_pos hlam0 (hs t ht).1).ne') (mapsTo_univ _ _)
    exact (hc1.mul hc2).mul (continuousOn_const.div hden_c fun t _ ↦ (hden_pos t).ne')
  have hH_int : IntervalIntegrable (fun t : ℝ ↦ (H t : ℂ)) volume 0 1 := by
    have hbase := intervalIntegrable_haraHinoKernel hα hnotint hlam0 hlam1.le k
    have hH_le : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ H t ∧ H t ≤ haraHinoKernel α t lam k := by
      intro t ht
      have hd := hden_pos t
      have hp1 : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht.1 _
      have hp2 : 0 < (1 - t) ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
      refine ⟨by dsimp [H]; positivity, ?_⟩
      rw [haraHinoKernel_def]; dsimp only [H]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbase ⊢
    refine hbase.mono' ((Complex.continuous_ofReal.continuousOn.comp
      (hH_cont_on (s := Ioo 0 1) fun t ht ↦ ⟨ht.1, ht.2.le⟩)
      (mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg (hH_le t ht).1]
    exact (hH_le t ht).2
  have hsub_R : ∀ {R : ℝ}, 1 < R →
      (∫ u in (0 : ℝ)..(Real.log R),
          ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) * ((lam ^ b : ℝ) : ℂ) *
            Complex.exp (-(b : ℂ) * (u : ℂ)) *
            ((2 * (Real.sin (α * Real.pi) : ℂ) * Complex.I) /
              ((‖Complex.exp (-(α : ℂ) * Real.pi * Complex.I) -
                (((lam * Real.exp (-u)) ^ α : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ))) =
        2 * (Real.pi : ℂ) * Complex.I *
          ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          ∫ t in R⁻¹..1, (H t : ℂ) := by
    intro R hR
    have hlog_pos : 0 < Real.log R := Real.log_pos hR
    have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr (by linarith)
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun u : ℝ ↦ Real.exp (-u)) (f' := fun u : ℝ ↦ -Real.exp (-u))
      (a := 0) (b := Real.log R) (g := H)
      (fun u _ ↦ ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring))
      (Continuous.continuousOn (by fun_prop))
      ((hH_cont_on (s := Icc R⁻¹ 1) fun t ht ↦ ⟨lt_of_lt_of_le hRinv_pos ht.1, ht.2⟩).mono (by
        rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le hlog_pos.le] at hu
        refine ⟨?_, Real.exp_le_one_iff.mpr (by linarith [hu.1])⟩
        rw [← Real.exp_log (by linarith : 0 < R), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith [hu.2])))
    rw [neg_zero, Real.exp_zero, Real.exp_neg, Real.exp_log (by linarith),
      intervalIntegral.integral_symm R⁻¹ 1] at hcomp
    have hcomp_c : (∫ t in R⁻¹..1, (H t : ℂ)) =
        ∫ u in (0 : ℝ)..(Real.log R), ((Real.exp (-u) * H (Real.exp (-u)) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
      congr 1
      have hneg_eq : (∫ u in (0 : ℝ)..(Real.log R), Real.exp (-u) * H (Real.exp (-u))) =
          -(∫ u in (0 : ℝ)..(Real.log R), (H ∘ fun u ↦ Real.exp (-u)) u * -Real.exp (-u)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [Function.comp_def]; ring
      linarith
    rw [hcomp_c, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hlog_pos.le] at hu
    dsimp only [H]
    have hcpow_real : ((Real.exp u - 1 : ℝ) : ℂ) ^ (a : ℂ) = (((Real.exp u - 1) ^ a : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (sub_nonneg.mpr (Real.one_le_exp hu.1)) a).symm
    have hexp_real : Complex.exp (-(b : ℂ) * (u : ℂ)) = (Real.exp (-b * u) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hreal_id : (Real.exp u - 1) ^ a * lam ^ b * Real.exp (-b * u) =
        lam ^ α * (Real.exp (-u) * ((Real.exp (-u)) ^ (α - 1) *
          (1 - Real.exp (-u)) ^ a * lam ^ a)) := by
      have h1 : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : (Real.exp u - 1) ^ a = (Real.exp u) ^ a * (1 - Real.exp (-u)) ^ a := by
        rw [h1, Real.mul_rpow (Real.exp_pos u).le
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hu.1])))]
      have h3 : (Real.exp u) ^ a = Real.exp (a * u) := by rw [← Real.exp_mul]; congr 1; ring
      have h4 : (Real.exp (-u)) ^ (α - 1) = Real.exp (-(α - 1) * u) := by
        rw [← Real.exp_mul]; congr 1; ring
      have h5 : lam ^ b = lam ^ α * lam ^ a := by
        rw [← Real.rpow_add hlam0]; congr 1; dsimp [a, b]; push_cast; ring
      have hexp_prod : Real.exp (a * u) * Real.exp (-b * u) =
          Real.exp (-u) * Real.exp (-(α - 1) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [a, b]; push_cast; ring
      rw [h2, h3, h4, h5]
      linear_combination ((1 - Real.exp (-u)) ^ a * lam ^ α * lam ^ a) * hexp_prod
    rw [hcpow_real, hexp_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hreal_id]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  have hright_lim : Tendsto (fun R : ℝ ↦
      ∫ θ in (-Real.pi)..Real.pi, g₂ ((Real.log R : ℂ) + (θ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_R : ∀ᶠ R : ℝ in atTop,
        ‖∫ θ in (-Real.pi)..Real.pi, g₂ ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
          ((2 ^ a * lam ^ b * R ^ (-α)) / (1 - lam ^ α)) * |Real.pi - (-Real.pi)| := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      dsimp only [g₂]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hlam0 b), Complex.norm_exp]
      have hnorm_base :
          ‖(1 : ℂ) + Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 2 * R := by
        calc ‖(1 : ℂ) + Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ :=
              norm_add_le _ _
          _ = 1 + R := by simp [Complex.norm_exp, Real.exp_log (by linarith)]
          _ ≤ 2 * R := by linarith
      have hre_exp : (-(b : ℂ) * ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)).re =
          -b * Real.log R := by simp [Complex.mul_re]
      have hexp_eq : Real.exp (-b * Real.log R) = R ^ (-a) * R ^ (-α) := by
        rw [show -b * Real.log R = (-a) * Real.log R + (-α) * Real.log R by
              dsimp [a, b]; push_cast; ring,
            Real.exp_add, mul_comm (-a), mul_comm (-α),
            Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
      have hpow2R : (2 * R) ^ a = 2 ^ a * R ^ a := Real.mul_rpow zero_le_two (by linarith)
      have hRa_cancel : R ^ a * R ^ (-a) = 1 := by
        rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
      have hden := hden_ge ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)
        (by simpa using (Real.log_pos hR).le)
      rw [hre_exp, hexp_eq]
      refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hlamα_lt) hden
      calc ‖((1 : ℂ) + Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) ^ (a : ℂ)‖ *
            lam ^ b * (R ^ (-a) * R ^ (-α))
          ≤ (2 * R) ^ a * lam ^ b * (R ^ (-a) * R ^ (-α)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (norm_cpow_ofReal_le_rpow ha0 hnorm_base) (by positivity)) (by positivity)
        _ = 2 ^ a * lam ^ b * (R ^ a * R ^ (-a)) * R ^ (-α) := by rw [hpow2R]; ring
        _ = 2 ^ a * lam ^ b * R ^ (-α) := by rw [hRa_cancel, mul_one]
    have hpow0 : Tendsto (fun R : ℝ ↦
        ((2 ^ a * lam ^ b * R ^ (-α)) / (1 - lam ^ α)) * |Real.pi - (-Real.pi)|)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hα)).div_const _).mul
        tendsto_const_nhds
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_R hpow0
  have hleft_int_lim : Tendsto (fun R : ℝ ↦ ∫ t in R⁻¹..1, (H t : ℂ))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, (H t : ℂ))) := by
    refine tendsto_intervalIntegral_of_tendsto_endpoints zero_le_one hH_int
      tendsto_inv_atTop_zero tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hR.le⟩
  have hcomb_R := (((hleft_int_lim.const_mul
      (2 * (Real.pi : ℂ) * Complex.I *
        ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ))).add
      (hright_lim.const_mul Complex.I)).sub
      (tendsto_const_nhds (x := Complex.I * ∫ θ in (-Real.pi)..Real.pi, g₂ ((θ : ℂ) * Complex.I))))
  have hev_R : ∀ᶠ R : ℝ in atTop,
      2 * (Real.pi : ℂ) * Complex.I *
          ((lam ^ α * Real.sin (α * Real.pi) / Real.pi : ℝ) : ℂ) *
          (∫ t in R⁻¹..1, (H t : ℂ)) +
        Complex.I * (∫ θ in (-Real.pi)..Real.pi,
          g₂ ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) -
        Complex.I * (∫ θ in (-Real.pi)..Real.pi, g₂ ((θ : ℂ) * Complex.I)) = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [← hsub_R hR]; exact hdelta_lim hR
  have hlim_R := tendsto_nhds_unique (hcomb_R.congr' hev_R) tendsto_const_nhds
  rw [mul_zero, add_zero, sub_eq_zero] at hlim_R
  have hfac : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hfac
  have hint_eq : (∫ θ in (-Real.pi)..Real.pi,
      ((1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I)) ^ ((α * (k : ℝ) : ℝ) : ℂ) *
        ((lam ^ (α * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((α * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) /
        (1 - ((lam ^ α : ℝ) : ℂ) * Complex.exp (-(α : ℂ) * ((θ : ℂ) * Complex.I)))) =
      ∫ θ in (-Real.pi)..Real.pi, g₂ ((θ : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [g₂, a, b]
  have hlhs_eq : (2 * (Real.pi : ℂ) * Complex.I) *
      ((1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi, g₂ ((θ : ℂ) * Complex.I)) =
      Complex.I * ∫ θ in (-Real.pi)..Real.pi, g₂ ((θ : ℂ) * Complex.I) := by
    have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
  rw [hint_eq, hlhs_eq, ← hlim_R]
  dsimp only [H]; ring

end Papers.arxiv_2111_02747

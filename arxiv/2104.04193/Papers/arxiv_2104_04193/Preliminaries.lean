module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.GaloisCyclic
public import PaperLib.InformationTheory.Coding.LCD
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import PaperLib.NumberTheory.MulChar.DavenportHasse
public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Preliminaries on LCD Cyclic Codes, Character Sums, and Quadratic Gauss Sums

This module formalizes Section 2 of Huang, Yue, Wu, and Shi, *Ternary primitive LCD BCH codes*
(`arXiv:2104.04193v1`), covering reciprocal polynomials and the Yang–Massey characterization of
LCD cyclic codes, additive and multiplicative character orthogonality, Gauss sum Fourier expansion,
binomial power exponential sums, and quadratic Gauss sums over finite fields in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2104_04193.reciprocalPoly`, `Papers.arxiv_2104_04193.IsSelfReciprocal`:
  the monic-normalized reciprocal polynomial $\widehat{f}(x) = f(0)^{-1} x^{\deg f} f(x^{-1})$
  (backed by `Polynomial.galoisReciprocal (RingEquiv.refl F)`) and the self-reciprocal predicate
  $f = \widehat{f}$.
- `Papers.arxiv_2104_04193.isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocal`,
  `Papers.arxiv_2104_04193.isSelfReciprocal_iff_forall_aeval_inv_eq_zero`,
  `Papers.arxiv_2104_04193.isLCD_cyclicCodeOfGenPoly_iff_forall_aeval_inv_eq_zero`,
  `Papers.arxiv_2104_04193.lemma_2_1_tfae`,
  `Papers.arxiv_2104_04193.lemma_2_1_tfae_of_isPrimitiveRoot`:
  Yang–Massey three-way characterization of LCD cyclic codes of length $n$ coprime to $q$.
- `Papers.arxiv_2104_04193.sum_traceAddChar_mul_eq_ite`,
  `Papers.arxiv_2104_04193.sum_units_mulChar_eq_ite`,
  `Papers.arxiv_2104_04193.gaussSum_one_traceAddChar`,
  `Papers.arxiv_2104_04193.gaussSum_inv_traceAddChar`,
  `Papers.arxiv_2104_04193.traceAddChar_eq_inv_card_sub_one_mul_sum_gaussSum`:
  additive and multiplicative character orthogonality, basic Gauss sum identities, and the
  multiplicative Fourier expansion of the canonical additive character on $\mathbb{F}_q^\times$.
- `Papers.arxiv_2104_04193.sum_addChar_mul_pow_add`,
  `Papers.arxiv_2104_04193.quadraticCharC`,
  `Papers.arxiv_2104_04193.sum_addChar_mul_sq_add`:
  evaluation of $\sum_{x \in \mathbb{F}_q} \chi(a x^n + b)$ in terms of Gauss sums of a character of
  order $\gcd(n, q - 1)$ and its quadratic specialization ($n = 2$).
- `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_zmod_five`,
  `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_zmod_five_ne_neg_one_pow`,
  `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_traceAddChar`,
  `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_zmod_three`,
  `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_traceAddChar_char_three`,
  `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_traceAddChar_char_three_deg_two`,
  `Papers.arxiv_2104_04193.gaussSum_quadraticCharC_traceAddChar_char_three_mod_four_eq_two`:
  counterexample to the $(-1)^s q^{1/2}$ sign typo at $p = 5, s = 1$, the repaired general quadratic
  Gauss sum formula over $\mathbb{F}_{p^s}$, and ternary ($p = 3$) specializations.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 2, lines 147–162 (reciprocal polynomial and Lemma 2.1): `reciprocalPoly`,
    `IsSelfReciprocal`, `isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocal`,
    `isSelfReciprocal_iff_forall_aeval_inv_eq_zero`,
    `isLCD_cyclicCodeOfGenPoly_iff_forall_aeval_inv_eq_zero`, `lemma_2_1_tfae`,
    `lemma_2_1_tfae_of_isPrimitiveRoot`.
  - Section 2, lines 165–199 and Equation (1) (``): `sum_traceAddChar_mul_eq_ite`,
    `sum_units_mulChar_eq_ite`, `gaussSum_one_traceAddChar`, `gaussSum_inv_traceAddChar`,
    `traceAddChar_eq_inv_card_sub_one_mul_sum_gaussSum`.
  - Section 2, Lemma 2.2 (lines 206–212): `sum_addChar_mul_pow_add`, `quadraticCharC`,
    `sum_addChar_mul_sq_add`.
  - Section 2, Lemma 2.3 (lines 216–227): `gaussSum_quadraticCharC_zmod_five`,
    `gaussSum_quadraticCharC_zmod_five_ne_neg_one_pow`, `gaussSum_quadraticCharC_traceAddChar`,
    `gaussSum_quadraticCharC_zmod_three`, `gaussSum_quadraticCharC_traceAddChar_char_three`,
    `gaussSum_quadraticCharC_traceAddChar_char_three_deg_two`,
    `gaussSum_quadraticCharC_traceAddChar_char_three_mod_four_eq_two`.

## Formalization Notes

- In Lemma 2.3 (lines 219–225 of `arXiv:2104.04193v1`), the $p \equiv 1 \pmod 4$ case of the
  quadratic Gauss sum over $\mathbb{F}_{p^s}$ is printed as $(-1)^s q^{1/2}$ instead of
  $(-1)^{s - 1} q^{1/2}$ (Lidl and Niederreiter, *Finite Fields*, Theorem 5.15). At $p = 5$ and
  $s = 1$ ($\mathbb{F}_5 = \mathbb{Z}/5\mathbb{Z}$),
  $G(\eta, \chi) = +\sqrt{5} \neq (-1)^1 \sqrt{5}$
  (`gaussSum_quadraticCharC_zmod_five`, `gaussSum_quadraticCharC_zmod_five_ne_neg_one_pow`). The
  $p \equiv 3 \pmod 4$ branch $(-1)^{s - 1} (\sqrt{-1})^s q^{1/2}$ used in the ternary sections of
  the paper is unaffected (`gaussSum_quadraticCharC_traceAddChar`,
  `gaussSum_quadraticCharC_traceAddChar_char_three`).
-/

public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2104_04193

/-! ### Reciprocal Polynomials and Yang–Massey LCD Characterization -/

section ReciprocalAndLCD

/-- The monic-normalized **reciprocal polynomial** $\widehat{f}(x) = f(0)^{-1} f^{\mathrm{rev}}(x) =
f(0)^{-1} x^{\deg f} f(x^{-1})$ of $f \in F[X]$, instantiated from the canonical
`Polynomial.galoisReciprocal` at `RingEquiv.refl F`. -/
def reciprocalPoly {F : Type*} [Field F] (f : F[X]) : F[X] :=
  f.galoisReciprocal (RingEquiv.refl F)

/-- Definitional unfolding of `reciprocalPoly`. -/
lemma reciprocalPoly_def {F : Type*} [Field F] (f : F[X]) :
    reciprocalPoly f = Polynomial.C (f.coeff 0)⁻¹ * f.reverse := by
  simp [reciprocalPoly, Polynomial.galoisReciprocal_def]

/-- Coefficient characterization of `reciprocalPoly`. -/
@[simp, grind =]
lemma coeff_reciprocalPoly {F : Type*} [Field F] (f : F[X]) (i : ℕ) :
    (reciprocalPoly f).coeff i = (f.coeff 0)⁻¹ * f.reverse.coeff i := by
  rw [reciprocalPoly_def, coeff_C_mul]

/-- A polynomial $f \in F[X]$ is **self-reciprocal** if $f = \widehat{f}$. -/
def IsSelfReciprocal {F : Type*} [Field F] (f : F[X]) : Prop :=
  f = reciprocalPoly f

/-- Definitional unfolding of `IsSelfReciprocal`. -/
lemma isSelfReciprocal_def {F : Type*} [Field F] (f : F[X]) :
    IsSelfReciprocal f = (f = reciprocalPoly f) := by
  rfl

/-- Characterization of `IsSelfReciprocal` as $f = \widehat{f}$. -/
@[simp, grind =]
lemma isSelfReciprocal_iff {F : Type*} [Field F] {f : F[X]} :
    IsSelfReciprocal f ↔ f = reciprocalPoly f := by
  rfl

/-- Bridge to canonical `Polynomial.IsGaloisSelfReciprocal (RingEquiv.refl F)`: for a monic
polynomial $f \in F[X]$ with $f(0) \neq 0$, `IsSelfReciprocal f` coincides with
`f.IsGaloisSelfReciprocal (RingEquiv.refl F)`. -/
theorem isSelfReciprocal_iff_isGaloisSelfReciprocal_refl {F : Type*} [Field F] {f : F[X]}
    (hf_monic : f.Monic) (hf0 : f.coeff 0 ≠ 0) :
    IsSelfReciprocal f ↔ f.IsGaloisSelfReciprocal (RingEquiv.refl F) := by
  rw [isSelfReciprocal_iff, Polynomial.isGaloisSelfReciprocal_iff, reciprocalPoly]
  exact ⟨fun h ↦ ⟨hf_monic, hf0, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩

/-- Evaluation of `reciprocalPoly f` in any extension field $E / F$ at a nonzero element
$\alpha \in E$: $\widehat{f}(\alpha) = f(0)^{-1} \alpha^{\deg f} f(\alpha^{-1})$. -/
theorem aeval_reciprocalPoly {F E : Type*} [Field F] [Field E] [Algebra F E] (f : F[X])
    {α : E} (hα : α ≠ 0) :
    aeval α (reciprocalPoly f) =
      algebraMap F E (f.coeff 0)⁻¹ * α ^ f.natDegree * aeval α⁻¹ f := by
  rw [reciprocalPoly_def, map_mul, aeval_C, TauCeti.aeval_reverse_eq_pow_mul f hα, mul_assoc]

/-- Every divisor $g \mid X^n - 1$ ($n \neq 0$) over a field has `reciprocalPoly g` monic. -/
theorem monic_reciprocalPoly_of_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hdvd : g ∣ X ^ n - 1) :
    (reciprocalPoly g).Monic := by
  have hc0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hdvd
  exact Polynomial.monic_galoisReciprocal (RingEquiv.refl F) hc0

/-- Every divisor $g \mid X^n - 1$ ($n \neq 0$) over a field has `(reciprocalPoly g).natDegree =
g.natDegree`. -/
theorem natDegree_reciprocalPoly_of_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hdvd : g ∣ X ^ n - 1) :
    (reciprocalPoly g).natDegree = g.natDegree := by
  have hc0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hdvd
  exact Polynomial.natDegree_galoisReciprocal (RingEquiv.refl F) hc0

/-- If $g \mid X^n - 1$ ($n \neq 0$), then `reciprocalPoly g ∣ X ^ n - 1`. -/
theorem reciprocalPoly_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hdvd : g ∣ X ^ n - 1) :
    reciprocalPoly g ∣ X ^ n - 1 :=
  Polynomial.galoisReciprocal_dvd_X_pow_sub_one (RingEquiv.refl F) hdvd

/-- **Yang–Massey LCD criterion (self-reciprocal form)**: for a monic divisor $g \mid X^n - 1$ over
a field $F$ with $n$ invertible in $F$, `(cyclicCodeOfGenPoly n g).IsLCD` holds if and only if $g$
is self-reciprocal. -/
theorem isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocal {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (hn : IsUnit (n : F)) {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - 1) :
    (TauCeti.cyclicCodeOfGenPoly n g).IsLCD ↔ IsSelfReciprocal g := by
  classical
  set h := (X ^ n - 1) / g
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
  have hgh : g * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg0 hg_dvd
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, by rw [← hgh, mul_comm]⟩
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hXn0)
  have hhrev_dvd : h.reverse ∣ X ^ n - 1 :=
    TauCeti.reverse_dvd_X_pow_sub_one (by rw [mul_comm, hgh])
  have hg_rec_monic : (reciprocalPoly g).Monic := monic_reciprocalPoly_of_dvd_X_pow_sub_one hg_dvd
  have hc0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using
      TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hrev_prod : reciprocalPoly g * (C (-g.coeff 0) * h.reverse) = X ^ n - 1 := by
    calc reciprocalPoly g * (C (-g.coeff 0) * h.reverse)
        = C ((g.coeff 0)⁻¹ * (-g.coeff 0)) * (g.reverse * h.reverse) := by
          rw [reciprocalPoly_def, C_mul]; ring
      _ = C (-1 : F) * (g * h).reverse := by
          rw [mul_neg, inv_mul_cancel₀ hc0, reverse_mul_of_domain]
      _ = X ^ n - 1 := by
          rw [hgh, TauCeti.reverse_X_pow_sub_one, map_neg, C_1, neg_one_mul, neg_neg]
  have hdual : Submodule.euclideanDual (TauCeti.cyclicCodeOfGenPoly n g) =
      TauCeti.cyclicCodeOfGenPoly n h.reverse :=
    TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd hg_dvd
  have hlcm_dvd : EuclideanDomain.lcm g h.reverse ∣ X ^ n - 1 :=
    EuclideanDomain.lcm_dvd hg_dvd hhrev_dvd
  have hlcm0 : EuclideanDomain.lcm g h.reverse ≠ 0 :=
    fun hl ↦ hXn0 (zero_dvd_iff.mp (hl ▸ hlcm_dvd))
  have hsep : (X ^ n - 1 : F[X]).Separable := by
    rw [← C_1]
    exact separable_X_pow_sub_C (1 : F) hn.ne_zero one_ne_zero
  have hinf_lcm :
      TauCeti.cyclicCodeOfGenPoly n g ⊓ TauCeti.cyclicCodeOfGenPoly n h.reverse =
        TauCeti.cyclicCodeOfGenPoly n (EuclideanDomain.lcm g h.reverse) := by
    ext v
    rw [Submodule.mem_inf, TauCeti.mem_cyclicCodeOfGenPoly, TauCeti.mem_cyclicCodeOfGenPoly,
      TauCeti.mem_cyclicCodeOfGenPoly, EuclideanDomain.lcm_dvd_iff]
  rw [Submodule.isLCD_iff_inf_eq_bot, hdual, hinf_lcm]
  have hlcm_bot_iff :
      TauCeti.cyclicCodeOfGenPoly n (EuclideanDomain.lcm g h.reverse) = ⊥ ↔
        (EuclideanDomain.lcm g h.reverse).natDegree = n := by
    constructor
    · intro hbot
      have hdim := TauCeti.finrank_cyclicCodeOfGenPoly hlcm_dvd
      rw [hbot, finrank_bot] at hdim
      have hle : (EuclideanDomain.lcm g h.reverse).natDegree ≤ n := by
        calc (EuclideanDomain.lcm g h.reverse).natDegree
            ≤ (X ^ n - 1 : F[X]).natDegree := natDegree_le_of_dvd hlcm_dvd hXn0
          _ = n := by rw [← C_1, natDegree_X_pow_sub_C]
      omega
    · intro hdeg
      have hdim := TauCeti.finrank_cyclicCodeOfGenPoly hlcm_dvd
      rw [hdeg, Nat.sub_self] at hdim
      exact Submodule.finrank_eq_zero.mp hdim
  rw [hlcm_bot_iff, isSelfReciprocal_iff]
  have hdeg_sum : g.natDegree + h.reverse.natDegree = n := by
    rw [TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hh_dvd, ← natDegree_mul hg0 hh0, hgh,
      ← C_1, natDegree_X_pow_sub_C]
  have hgcd_lcm := EuclideanDomain.gcd_mul_lcm g h.reverse
  have hghrev0 : g * h.reverse ≠ 0 := mul_ne_zero hg0 (reverse_eq_zero.not.mpr hh0)
  have hgcd0 : EuclideanDomain.gcd g h.reverse ≠ 0 :=
    left_ne_zero_of_mul (hgcd_lcm.symm ▸ hghrev0)
  have hdeg_gcd_lcm :
      (EuclideanDomain.gcd g h.reverse).natDegree +
        (EuclideanDomain.lcm g h.reverse).natDegree = n := by
    rw [← natDegree_mul hgcd0 hlcm0, hgcd_lcm, natDegree_mul hg0
      (reverse_eq_zero.not.mpr hh0), hdeg_sum]
  constructor
  · intro hlcm_n
    have hgcd_deg0 : (EuclideanDomain.gcd g h.reverse).natDegree = 0 := by omega
    have hunit_gcd : IsUnit (EuclideanDomain.gcd g h.reverse) :=
      isUnit_iff_degree_eq_zero.mpr (le_antisymm
        (natDegree_eq_zero_iff_degree_le_zero.mp hgcd_deg0) (zero_le_degree_iff.mpr hgcd0))
    have hcop_gh : IsCoprime g h.reverse :=
      EuclideanDomain.isCoprime_of_dvd (fun ⟨hg_z, _⟩ ↦ hg0 hg_z)
        fun p hp _ hpg hph ↦ hp
          (isUnit_of_dvd_unit (EuclideanDomain.dvd_gcd hpg hph) hunit_gcd)
    have hdvd_rec : g ∣ reciprocalPoly g := by
      have hdvd_prod : g ∣ reciprocalPoly g * (C (-g.coeff 0) * h.reverse) := by
        rw [hrev_prod]; exact hg_dvd
      have hcop_const : IsCoprime g (C (-g.coeff 0)) := by
        refine ⟨0, C (-g.coeff 0)⁻¹, ?_⟩
        rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hc0), C_1]
      have hcop_unit : IsCoprime g (C (-g.coeff 0) * h.reverse) :=
        IsCoprime.mul_right hcop_const hcop_gh
      exact hcop_unit.dvd_of_dvd_mul_right hdvd_prod
    exact (eq_of_monic_of_dvd_of_natDegree_le hg_monic hg_rec_monic hdvd_rec
      (natDegree_reciprocalPoly_of_dvd_X_pow_sub_one hg_dvd).le).symm
  · intro hself
    have hcop_rec_h : IsCoprime (reciprocalPoly g) (C (-g.coeff 0) * h.reverse) :=
      Separable.isCoprime (hrev_prod ▸ hsep)
    rw [← hself] at hcop_rec_h
    have hcop_gh : IsCoprime g h.reverse := hcop_rec_h.of_mul_right_right
    have hunit_gcd : IsUnit (EuclideanDomain.gcd g h.reverse) :=
      hcop_gh.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left g h.reverse)
        (EuclideanDomain.gcd_dvd_right g h.reverse)
    have hgcd_deg0 : (EuclideanDomain.gcd g h.reverse).natDegree = 0 :=
      natDegree_eq_zero_of_isUnit hunit_gcd
    omega

/-- **Yang–Massey root-inversion criterion**: for a monic divisor $g \mid X^n - 1$ over $F$ with
`IsUnit (n : F)` and an extension field $E / F$ in which $X^n - 1$ splits, $g$ is self-reciprocal if
and only if $\alpha^{-1}$ is a root of $g$ in $E$ for every root $\alpha \in E$ of $g$. -/
theorem isSelfReciprocal_iff_forall_aeval_inv_eq_zero {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] (hn : IsUnit (n : F)) {g : F[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ X ^ n - 1)
    (hsplit : ((X ^ n - 1 : F[X]).map (algebraMap F E)).Splits) :
    IsSelfReciprocal g ↔ ∀ α : E, aeval α g = 0 → aeval α⁻¹ g = 0 := by
  have hc0 : g.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using
      TauCeti.eval_zero_ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hXn0 : ((X ^ n - 1 : F[X]).map (algebraMap F E)) ≠ 0 :=
    Polynomial.map_ne_zero (by
      simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero)
  have hg_rec_monic : (reciprocalPoly g).Monic := monic_reciprocalPoly_of_dvd_X_pow_sub_one hg_dvd
  have hg_splits : (g.map (algebraMap F E)).Splits :=
    hsplit.of_dvd hXn0 (Polynomial.map_dvd (algebraMap F E) hg_dvd)
  have hsep : (g.map (algebraMap F E)).Separable :=
    ((by rw [← C_1]; exact separable_X_pow_sub_C (1 : F) hn.ne_zero one_ne_zero :
      (X ^ n - 1 : F[X]).Separable).of_dvd hg_dvd).map
  constructor
  · intro hself α hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      have hev0 : aeval (0 : E) g = algebraMap F E (g.coeff 0) := by
        rw [aeval_def, eval₂_at_zero]
      exact hc0 ((injective_iff_map_eq_zero (algebraMap F E)).mp (algebraMap F E).injective _
        (hev0 ▸ hα))
    have hrec_eq : aeval α (reciprocalPoly g) = 0 := by rwa [← hself]
    rw [aeval_reciprocalPoly g hα0] at hrec_eq
    have hlead_ne : algebraMap F E (g.coeff 0)⁻¹ * α ^ g.natDegree ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr (inv_ne_zero hc0)) (pow_ne_zero _ hα0)
    exact (mul_eq_zero.mp hrec_eq).resolve_left hlead_ne
  · intro hinv
    have hdvd_map : g.map (algebraMap F E) ∣ (reciprocalPoly g).map (algebraMap F E) := by
      rw [hg_splits.dvd_iff_roots_le_roots (Polynomial.map_ne_zero hg_monic.ne_zero)
        (Polynomial.map_ne_zero hg_rec_monic.ne_zero),
        Multiset.le_iff_subset (nodup_roots hsep)]
      intro α hα
      rw [mem_roots (Polynomial.map_ne_zero hg_monic.ne_zero), IsRoot.def, eval_map, ← aeval_def]
        at hα
      have hα0 : α ≠ 0 := by
        rintro rfl
        have hev0 : aeval (0 : E) g = algebraMap F E (g.coeff 0) := by
          rw [aeval_def, eval₂_at_zero]
        exact hc0 ((injective_iff_map_eq_zero (algebraMap F E)).mp (algebraMap F E).injective _
          (hev0 ▸ hα))
      rw [mem_roots (Polynomial.map_ne_zero hg_rec_monic.ne_zero), IsRoot.def, eval_map,
        ← aeval_def, aeval_reciprocalPoly g hα0, hinv α hα, mul_zero]
    have hdvd : g ∣ reciprocalPoly g := (map_dvd_map' (algebraMap F E)).mp hdvd_map
    exact (eq_of_monic_of_dvd_of_natDegree_le hg_monic hg_rec_monic hdvd
      (natDegree_reciprocalPoly_of_dvd_X_pow_sub_one hg_dvd).le).symm

/-- **Yang–Massey LCD criterion (root-inversion form)**: for a monic divisor $g \mid X^n - 1$ over
$F$ with `IsUnit (n : F)` and an extension $E / F$ where $X^n - 1$ splits,
`(cyclicCodeOfGenPoly n g).IsLCD` holds if and only if $\alpha^{-1}$ is a root of $g$ in $E$ for
every root $\alpha \in E$ of $g$. -/
theorem isLCD_cyclicCodeOfGenPoly_iff_forall_aeval_inv_eq_zero {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] (hn : IsUnit (n : F)) {g : F[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ X ^ n - 1)
    (hsplit : ((X ^ n - 1 : F[X]).map (algebraMap F E)).Splits) :
    (TauCeti.cyclicCodeOfGenPoly n g).IsLCD ↔ ∀ α : E, aeval α g = 0 → aeval α⁻¹ g = 0 :=
  (isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocal hn hg_monic hg_dvd).trans
    (isSelfReciprocal_iff_forall_aeval_inv_eq_zero hn hg_monic hg_dvd hsplit)

/-- **Yang–Massey `List.TFAE` characterization of LCD cyclic codes**: for a monic divisor
$g \mid X^n - 1$ over $F$ with `IsUnit (n : F)` and an extension $E / F$ in which $X^n - 1$ splits,
the following are equivalent:
1. `TauCeti.cyclicCodeOfGenPoly n g` is an LCD code;
2. $g$ is self-reciprocal ($g = \widehat{g}$);
3. $\alpha^{-1}$ is a root of $g$ in $E$ for every root $\alpha \in E$ of $g$. -/
theorem lemma_2_1_tfae {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    (hn : IsUnit (n : F)) {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - 1)
    (hsplit : ((X ^ n - 1 : F[X]).map (algebraMap F E)).Splits) :
    List.TFAE
      [ (TauCeti.cyclicCodeOfGenPoly n g).IsLCD,
        IsSelfReciprocal g,
        ∀ α : E, aeval α g = 0 → aeval α⁻¹ g = 0 ] := by
  tfae_have 1 ↔ 2 := isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocal hn hg_monic hg_dvd
  tfae_have 2 ↔ 3 := isSelfReciprocal_iff_forall_aeval_inv_eq_zero hn hg_monic hg_dvd hsplit
  tfae_finish

/-- Primitive-root specialization of `lemma_2_1_tfae`: if $E / F$ contains a primitive $n$-th root
of unity $\zeta \in E$, then $X^n - 1$ splits over $E$ and the three Yang–Massey conditions are
equivalent. -/
theorem lemma_2_1_tfae_of_isPrimitiveRoot {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] (hn : IsUnit (n : F)) {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    {g : F[X]} (hg_monic : g.Monic) (hg_dvd : g ∣ X ^ n - 1) :
    List.TFAE
      [ (TauCeti.cyclicCodeOfGenPoly n g).IsLCD,
        IsSelfReciprocal g,
        ∀ α : E, aeval α g = 0 → aeval α⁻¹ g = 0 ] := by
  have hsplit : ((X ^ n - 1 : F[X]).map (algebraMap F E)).Splits := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    exact X_pow_sub_one_splits hζ
  exact lemma_2_1_tfae hn hg_monic hg_dvd hsplit

end ReciprocalAndLCD

/-! ### Character Orthogonality, Gauss Sums, and Multiplicative Fourier Expansion -/

section CharacterOrthogonalityAndFourier

/-- **Additive character orthogonality**: for the canonical additive character $\chi$ of a finite
field $\mathbb{F}_q$ of prime characteristic $p$, $\sum_{x \in \mathbb{F}_q} \chi(a x) = q$ if
$a = 0$ and $0$ if $a \neq 0$. -/
theorem sum_traceAddChar_mul_eq_ite (p : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] (a : Fq) :
    ∑ x : Fq, FiniteField.traceAddChar p Fq (a * x) =
      if a = 0 then (Fintype.card Fq : ℂ) else 0 :=
  FiniteField.sum_traceAddChar_mul p a

/-- **Multiplicative character orthogonality over $\mathbb{F}_q^\times$**: for $\psi \in
\widehat{\mathbb{F}_q^\times}$, $\sum_{x \in \mathbb{F}_q^\times} \psi(x) = q - 1$ if $\psi = 1$ and
$0$ otherwise. -/
theorem sum_units_mulChar_eq_ite {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [DecidableEq (MulChar Fq ℂ)] (ψ : MulChar Fq ℂ) :
    ∑ x : Fqˣ, ψ (x : Fq) = if ψ = 1 then (Fintype.card Fq - 1 : ℂ) else 0 := by
  have hsum : ∑ x : Fq, ψ x = ∑ x : Fqˣ, ψ (x : Fq) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset Fq) (fun x ↦ ψ x) (Finset.mem_univ 0),
      ψ.map_zero, zero_add]
    exact Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : Fq), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hsum]
  split_ifs with hψ
  · subst hψ
    rw [MulChar.sum_one_eq_card_units, Fintype.card_units,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · exact MulChar.sum_eq_zero_of_ne_one hψ

/-- **Gauss sum of the trivial multiplicative character**: $G(\psi_0, \chi) = -1$ for the canonical
additive character $\chi$ of $\mathbb{F}_q$. -/
theorem gaussSum_one_traceAddChar (p : ℕ) [Fact p.Prime] (Fq : Type*) [Field Fq] [Fintype Fq]
    [CharP Fq p] :
    gaussSum (1 : MulChar Fq ℂ) (FiniteField.traceAddChar p Fq) = -1 :=
  gaussSum_one_left (FiniteField.traceAddChar_ne_one p Fq)

/-- **Gauss sum of the inverse/conjugate multiplicative character**:
$G(\bar{\psi}, \chi) = \psi(-1) \overline{G(\psi, \chi)}$. -/
theorem gaussSum_inv_traceAddChar (p : ℕ) [NeZero p] {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] (ψ : MulChar Fq ℂ) :
    gaussSum ψ⁻¹ (FiniteField.traceAddChar p Fq) =
      ψ (-1) * star (gaussSum ψ (FiniteField.traceAddChar p Fq)) := by
  simpa only [RCLike.star_def] using gaussSum_inv_eq_conj ψ (FiniteField.traceAddChar p Fq)

/-- Multiplicative Fourier expansion of *any* additive character $\chi : \mathbb{F}_q \to
\mathbb{C}$ at $x \in \mathbb{F}_q^\times$:
$\chi(x) = \frac{1}{q - 1} \sum_{\psi} G(\psi^{-1}, \chi) \psi(x)$. -/
theorem addChar_eq_inv_card_sub_one_mul_sum_gaussSum {Fq : Type*} [Field Fq] [Fintype Fq]
    [Fintype (MulChar Fq ℂ)] (χ : AddChar Fq ℂ) {x : Fq} (hx : x ≠ 0) :
    χ x = (1 / (Fintype.card Fq - 1 : ℂ)) *
      ∑ ψ : MulChar Fq ℂ, gaussSum ψ⁻¹ χ * ψ x := by
  classical
  let _ : NeZero (Monoid.exponent Fqˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fqˣ) := MulChar.hasEnoughRootsOfUnity_complex _
  have hfour : ∀ ψ : MulChar Fq ℂ,
      gaussSum ψ⁻¹ χ = MulChar.fourierTransform (fun y : Fq ↦ χ y) ψ := by
    intro ψ
    rw [gaussSum, MulChar.fourierTransform_apply]
    rw [← Finset.add_sum_erase (Finset.univ : Finset Fq) (fun a ↦ ψ⁻¹ a * χ a) (Finset.mem_univ 0),
      MulChar.map_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : Fq), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun a ha ↦ by simp [smul_eq_mul])
  have hinv := MulChar.sum_smul_fourierTransform_of_isUnit (R := ℂ) (fun y : Fq ↦ χ y)
    (isUnit_iff_ne_zero.mpr hx)
  simp_rw [smul_eq_mul, mul_comm (_ : ℂ) (MulChar.fourierTransform _ _), ← hfour] at hinv
  have hgt : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hcard : (Nat.card Fqˣ : ℂ) = (Fintype.card Fq - 1 : ℂ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_sub hgt.le, Nat.cast_one]
  have hne : (Fintype.card Fq - 1 : ℂ) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hgt.le]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hinv, hcard]
  field_simp [hne]

/-- **Multiplicative Fourier expansion of the canonical additive character**: for any nonzero
$x \in \mathbb{F}_q^\times$,
$\chi(x) = \frac{1}{q - 1} \sum_{\psi \in \widehat{\mathbb{F}_q^\times}} G(\bar{\psi}, \chi)
\psi(x)$. -/
theorem traceAddChar_eq_inv_card_sub_one_mul_sum_gaussSum (p : ℕ) [NeZero p] {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq p] [Fintype (MulChar Fq ℂ)] {x : Fq} (hx : x ≠ 0) :
    FiniteField.traceAddChar p Fq x =
      (1 / (Fintype.card Fq - 1 : ℂ)) *
        ∑ ψ : MulChar Fq ℂ,
          gaussSum ψ⁻¹ (FiniteField.traceAddChar p Fq) * ψ x :=
  addChar_eq_inv_card_sub_one_mul_sum_gaussSum (FiniteField.traceAddChar p Fq) hx

end CharacterOrthogonalityAndFourier

/-! ### Binomial Power Exponential Sums and Quadratic Specialization -/

section PowerExpSums

/-- **Binomial power exponential sum formula**: let $\chi$ be a nontrivial additive character of
$\mathbb{F}_q$, $n \ge 1$, and $\lambda \in \widehat{\mathbb{F}_q^\times}$ a multiplicative
character of order $d = \gcd(n, q - 1)$. Then for any $a, b \in \mathbb{F}_q$ with $a \neq 0$,
$\sum_{x \in \mathbb{F}_q} \chi(a x^n + b) =
\chi(b) \sum_{j = 1}^{d - 1} \bar{\lambda}^j(a)\,G(\lambda^j, \chi)$. -/
theorem sum_addChar_mul_pow_add {Fq : Type*} [Field Fq] [Fintype Fq] {χ : AddChar Fq ℂ}
    (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) {lam : MulChar Fq ℂ}
    (hord : orderOf lam = Nat.gcd n (Fintype.card Fq - 1)) {a : Fq} (ha : a ≠ 0) (b : Fq) :
    ∑ x : Fq, χ (a * x ^ n + b) =
      χ b * ∑ j ∈ Finset.Ico 1 (Nat.gcd n (Fintype.card Fq - 1)),
        (lam ^ j)⁻¹ a * gaussSum (lam ^ j) χ := by
  classical
  set d := Nat.gcd n (Fintype.card Fq - 1)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hn.ne')
  have hfactor : ∑ x : Fq, χ (a * x ^ n + b) = χ b * ∑ x : Fq, χ (a * x ^ n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [add_comm, χ.map_add_eq_mul]
  rw [hfactor]
  congr 1
  have hlam_pow : ∀ j : ℕ, (lam ^ j) ^ n = 1 := by
    intro j
    have hd_dvd : orderOf lam ∣ n := hord ▸ Nat.gcd_dvd_left n (Fintype.card Fq - 1)
    rw [← pow_mul, mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp hd_dvd, one_pow]
  have hinj : Set.InjOn (fun j : ℕ ↦ lam ^ j) (Finset.Ico 1 d) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    exact pow_injOn_Iio_orderOf (hord ▸ hi.2) (hord ▸ hj.2) hij
  have himg_eq : (Finset.Ico 1 d).image (fun j ↦ lam ^ j) =
      MulChar.nontrivialTorsionFinset Fq ℂ n := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro ψ hψ
      rw [Finset.mem_image] at hψ
      rcases hψ with ⟨j, hj, rfl⟩
      rw [Finset.mem_Ico] at hj
      rw [MulChar.mem_nontrivialTorsionFinset]
      refine ⟨hlam_pow j, fun h1 ↦ ?_⟩
      have hdvd : orderOf lam ∣ j := orderOf_dvd_iff_pow_eq_one.mpr h1
      have hle : orderOf lam ≤ j := Nat.le_of_dvd hj.1 hdvd
      omega
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Ico,
        MulChar.nontrivialTorsionFinset_eq_erase,
        Finset.card_erase_of_mem (by rw [MulChar.mem_torsionFinset, one_pow]),
        MulChar.card_torsionFinset_complex]
  have hfib : ∑ x : Fq, χ (a * x ^ n) =
      ∑ y : Fq, ((Finset.univ.filter (fun x : Fq ↦ x ^ n = y)).card : ℂ) * χ (a * y) := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset Fq), x ^ n ∈ (Finset.univ : Finset Fq) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ χ (a * x ^ n))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fq ↦ x ^ n = y), χ (a * x ^ n) =
        ∑ _ ∈ Finset.univ.filter (fun x : Fq ↦ x ^ n = y), χ (a * y) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hmult : ∀ y : Fq,
      ((Finset.univ.filter (fun x : Fq ↦ x ^ n = y)).card : ℂ) * χ (a * y) =
        χ (a * y) + (∑ ψ ∈ MulChar.nontrivialTorsionFinset Fq ℂ n, ψ y) * χ (a * y) := by
    intro y
    rw [MulChar.card_filter_pow_eq_one_add_sum_nontrivialTorsionFinset hn y, add_mul, one_mul]
  simp_rw [hmult]
  rw [Finset.sum_add_distrib]
  have hsum0 : ∑ y : Fq, χ (a * y) = 0 := by
    simp_rw [mul_comm a]
    have h := AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one hχ)
    rw [ite_eq_right ha, Nat.cast_zero] at h
    exact h
  rw [hsum0, zero_add]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← himg_eq, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let u : Fqˣ := Units.mk0 a ha
  have hshift : ∑ y : Fq, (lam ^ j) y * χ (a * y) = gaussSum (lam ^ j) (χ.mulShift u) := by
    rw [gaussSum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [AddChar.mulShift_apply, Units.val_mk0]
  rw [hshift, gaussSum_mulShift_eq, Units.val_mk0]

/-- The complex-valued **quadratic character** $\eta : \mathbb{F}_q \to \mathbb{C}$ obtained by
composing `quadraticChar Fq : MulChar Fq ℤ` with `Int.castRingHom ℂ`. -/
def quadraticCharC (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] : MulChar Fq ℂ :=
  (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ)

/-- Definitional unfolding of `quadraticCharC`. -/
lemma quadraticCharC_def (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    quadraticCharC Fq = (quadraticChar Fq).ringHomComp (Int.castRingHom ℂ) := by
  rfl

/-- Pointwise evaluation of `quadraticCharC`. -/
@[simp, grind =]
lemma quadraticCharC_apply {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] (x : Fq) :
    quadraticCharC Fq x = (quadraticChar Fq x : ℂ) := by
  rfl

/-- `quadraticCharC Fq` is a quadratic character (`IsQuadratic`). -/
theorem isQuadratic_quadraticCharC (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    (quadraticCharC Fq).IsQuadratic :=
  (quadraticChar_isQuadratic Fq).comp (Int.castRingHom ℂ)

/-- Self-inversion of `quadraticCharC`: `(quadraticCharC Fq)⁻¹ = quadraticCharC Fq`. -/
@[simp, grind =]
theorem inv_quadraticCharC (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    (quadraticCharC Fq)⁻¹ = quadraticCharC Fq :=
  (isQuadratic_quadraticCharC Fq).inv

/-- Over a finite field of odd characteristic (`ringChar Fq ≠ 2`), `quadraticCharC Fq ≠ 1`. -/
theorem quadraticCharC_ne_one {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hchar : ringChar Fq ≠ 2) :
    quadraticCharC Fq ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar)

/-- Over a finite field of odd characteristic, `quadraticCharC Fq` has exact order $2$. -/
theorem orderOf_quadraticCharC {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hchar : ringChar Fq ≠ 2) :
    orderOf (quadraticCharC Fq) = 2 :=
  orderOf_eq_prime (isQuadratic_quadraticCharC Fq).sq_eq_one (quadraticCharC_ne_one hchar)

/-- **Quadratic exponential sum formula ($n = 2$)**: over a finite field $\mathbb{F}_q$ of odd
cardinality (equivalently `ringChar Fq ≠ 2`), for any nontrivial additive character $\chi$ and any
$a, b \in \mathbb{F}_q$ with $a \neq 0$,
$\sum_{x \in \mathbb{F}_q} \chi(a x^2 + b) = \chi(b)\,\eta(a)\,G(\eta, \chi)$. -/
theorem sum_addChar_mul_sq_add {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) {χ : AddChar Fq ℂ} (hχ : χ ≠ 1) {a : Fq} (ha : a ≠ 0)
    (b : Fq) :
    ∑ x : Fq, χ (a * x ^ 2 + b) =
      χ b * (quadraticCharC Fq a * gaussSum (quadraticCharC Fq) χ) := by
  have hchar : ringChar Fq ≠ 2 := fun h2 ↦
    Nat.not_even_iff_odd.mpr hodd (Nat.even_iff.mpr (FiniteField.even_card_of_char_two h2))
  have hgcd : Nat.gcd 2 (Fintype.card Fq - 1) = 2 := by
    rcases hodd with ⟨k, hk⟩
    have hsub : Fintype.card Fq - 1 = 2 * k := by omega
    rw [hsub]
    exact Nat.gcd_eq_left (dvd_mul_right 2 k)
  have hord : orderOf (quadraticCharC Fq) = Nat.gcd 2 (Fintype.card Fq - 1) := by
    rw [hgcd, orderOf_quadraticCharC hchar]
  rw [sum_addChar_mul_pow_add hχ (by decide : 0 < 2) hord ha b, hgcd]
  have hIco : Finset.Ico 1 2 = {1} := rfl
  rw [hIco, Finset.sum_singleton, pow_one, inv_quadraticCharC]

end PowerExpSums

/-! ### Quadratic Gauss Sums, Prime-Field Counterexample, and Ternary Specializations -/

section QuadraticGaussSums

private lemma traceAddChar_zmod_eq_stdAddChar (p : ℕ) [Fact p.Prime] :
    FiniteField.traceAddChar p (ZMod p) = ZMod.stdAddChar := by
  ext x
  let _ : Algebra (ZMod p) (ZMod p) := ZMod.algebra (ZMod p) p
  have halg : Algebra.id (ZMod p) = ZMod.algebra (ZMod p) p := Subsingleton.elim _ _
  rw [FiniteField.traceAddChar_apply]
  congr 1
  rw [← halg, Algebra.trace_self_apply]

/-- Prime-field quadratic Gauss sum over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p$:
$G(\eta, \chi) = i^{((p - 1)/2) \bmod 2} \sqrt{p}$. -/
theorem gaussSum_quadraticCharC_zmod_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    gaussSum (quadraticCharC (ZMod p)) (FiniteField.traceAddChar p (ZMod p)) =
      Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
  rw [traceAddChar_zmod_eq_stdAddChar p, quadraticCharC_def,
    ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp)]

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over $\mathbb{F}_5 = \mathbb{Z}/5\mathbb{Z}$ ($p = 5 \equiv 1 \pmod 4$, $s = 1$), the quadratic
Gauss sum equals $+\sqrt{5}$. -/
theorem gaussSum_quadraticCharC_zmod_five :
    gaussSum (quadraticCharC (ZMod 5)) (FiniteField.traceAddChar 5 (ZMod 5)) =
      (Real.sqrt 5 : ℂ) := by
  rw [gaussSum_quadraticCharC_zmod_prime (by decide : 5 ≠ 2)]
  norm_num

/-- Counterexample to the $(-1)^s q^{1/2}$ sign formula at $p = 5 \equiv 1 \pmod 4$ and $s = 1$:
$G(\eta, \chi) \neq (-1)^1 \sqrt{5}$. -/
theorem gaussSum_quadraticCharC_zmod_five_ne_neg_one_pow :
    gaussSum (quadraticCharC (ZMod 5)) (FiniteField.traceAddChar 5 (ZMod 5)) ≠
      (-1 : ℂ) ^ 1 * (Real.sqrt (5 ^ 1 : ℝ) : ℂ) := by
  rw [gaussSum_quadraticCharC_zmod_five, pow_one, pow_one]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
    Complex.one_im, neg_zero, zero_mul, sub_zero] at hre
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Prime-field ternary quadratic Gauss sum ($p = 3, s = 1$):
$G(\eta, \chi) = i \sqrt{3}$ over $\mathbb{Z}/3\mathbb{Z}$. -/
theorem gaussSum_quadraticCharC_zmod_three :
    gaussSum (quadraticCharC (ZMod 3)) (FiniteField.traceAddChar 3 (ZMod 3)) =
      Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [gaussSum_quadraticCharC_zmod_prime (by decide : 3 ≠ 2)]
  norm_num

private lemma normLift_quadraticCharC_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p] :
    let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
    let _ : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
    (quadraticCharC (ZMod p)).normLift Fq = quadraticCharC Fq := by
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have _ : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  have hcharZp : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hquad_lift : ((quadraticChar (ZMod p)).normLift Fq).IsQuadratic :=
    MulChar.isQuadratic_normLift_iff.mpr (quadraticChar_isQuadratic (ZMod p))
  have hne_one : (quadraticChar (ZMod p)).normLift Fq ≠ 1 :=
    MulChar.normLift_ne_one_iff.mpr (quadraticChar_ne_one hcharZp)
  have hsq_eq : ∀ y : Fq, y ≠ 0 → IsSquare y →
      (quadraticChar (ZMod p)).normLift Fq y = 1 := by
    rintro _ hy0 ⟨z, rfl⟩
    have hz : z ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    have hnz : (quadraticChar (ZMod p)).normLift Fq z ≠ 0 := by
      rw [MulChar.normLift_apply, Ne, quadraticChar_eq_zero_iff]
      exact Algebra.norm_ne_zero_iff.mpr hz
    rw [← sq, map_pow]
    rcases (hquad_lift z).resolve_left hnz with h1 | hneg1
    · rw [h1, one_pow]
    · rw [hneg1]; norm_num
  have heqZ : (quadraticChar (ZMod p)).normLift Fq = quadraticChar Fq := by
    ext u
    have hu0 : (u : Fq) ≠ 0 := u.ne_zero
    by_cases hsq : IsSquare (u : Fq)
    · rw [hsq_eq (u : Fq) hu0 hsq, (quadraticChar_one_iff_isSquare hu0).mpr hsq]
    · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      have hnu : (quadraticChar (ZMod p)).normLift Fq (u : Fq) ≠ 0 := by
        rw [MulChar.normLift_apply, Ne, quadraticChar_eq_zero_iff]
        exact Algebra.norm_ne_zero_iff.mpr hu0
      rcases (hquad_lift (u : Fq)).resolve_left hnu with h1 | hneg1
      · exfalso
        apply hne_one
        ext v
        rw [MulChar.one_apply_coe]
        by_cases hv_sq : IsSquare (v : Fq)
        · exact hsq_eq (v : Fq) v.ne_zero hv_sq
        · have hprod_sq : IsSquare ((u : Fq) * (v : Fq)) := by
            have h1' := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
            have h2' := quadraticChar_neg_one_iff_not_isSquare.mpr hv_sq
            have hmul : quadraticChar Fq ((u : Fq) * (v : Fq)) = 1 := by
              rw [map_mul, h1', h2']; norm_num
            exact (quadraticChar_one_iff_isSquare (mul_ne_zero hu0 v.ne_zero)).mp hmul
          have h1_prod := hsq_eq ((u : Fq) * (v : Fq)) (mul_ne_zero hu0 v.ne_zero) hprod_sq
          rw [map_mul, h1, one_mul] at h1_prod
          exact h1_prod
      · exact hneg1
  ext u
  simp only [quadraticCharC_def, MulChar.ringHomComp_apply, ← heqZ, MulChar.normLift_apply]

private lemma real_sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (s : ℕ) :
    Real.sqrt x ^ s = Real.sqrt (x ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx s) x]

/-- **Quadratic Gauss sum over $\mathbb{F}_{p^s}$**: for an odd prime $p$, $s \ge 1$, and any
finite field $\mathbb{F}_q$ of characteristic $p$ with $q = |\mathbb{F}_q| = p^s$,
$G(\eta, \chi) = (-1)^{s - 1} q^{1/2}$ if $p \equiv 1 \pmod 4$, and
$G(\eta, \chi) = (-1)^{s - 1} i^s q^{1/2}$ if $p \equiv 3 \pmod 4$. -/
theorem gaussSum_quadraticCharC_traceAddChar {p s : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hs : 0 < s)
    (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq p]
    (hcard : Fintype.card Fq = p ^ s) :
    gaussSum (quadraticCharC Fq) (FiniteField.traceAddChar p Fq) =
      if p % 4 = 1 then (-1 : ℂ) ^ (s - 1) * (Real.sqrt (p ^ s : ℝ) : ℂ)
      else (-1 : ℂ) ^ (s - 1) * Complex.I ^ s * (Real.sqrt (p ^ s : ℝ) : ℂ) := by
  let _ : Algebra (ZMod p) Fq := ZMod.algebra Fq p
  have _ : FiniteDimensional (ZMod p) Fq := Module.Finite.of_finite
  have _ : NeZero s := ⟨hs.ne'⟩
  have hfinrank : Module.finrank (ZMod p) Fq = s := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := Fq)
    rw [ZMod.card p, hcard] at hc
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hc.symm
  have htrace_eq : (ZMod.stdAddChar : AddChar (ZMod p) ℂ).traceLift Fq =
      FiniteField.traceAddChar p Fq := by
    ext x
    rw [AddChar.traceLift_apply, FiniteField.traceAddChar_apply]
  have hnorm_eq := normLift_quadraticCharC_eq p hp Fq
  have hcharZp : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hdh := MulChar.gaussSum_normLift_traceLift (E := Fq)
    (χ := quadraticCharC (ZMod p)) (ψ := ZMod.stdAddChar)
    (Or.inl (quadraticCharC_ne_one hcharZp))
  rw [hnorm_eq, htrace_eq, hfinrank, ← traceAddChar_zmod_eq_stdAddChar p,
    gaussSum_quadraticCharC_zmod_prime hp, mul_pow, ← pow_mul] at hdh
  have hsqrt_pow : ((Real.sqrt p : ℂ) ^ s) = (Real.sqrt (p ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, real_sqrt_pow_nat (p : ℝ) (Nat.cast_nonneg p) s]
  rw [hdh, hsqrt_pow]
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  rcases hodd with ⟨k, rfl⟩
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · have hm4 : (2 * (2 * r) + 1) % 4 = 1 := by omega
    have hdiv : (2 * (2 * r) + 1 - 1) / 2 % 2 = 0 := by omega
    rw [ite_eq_left hm4, hdiv, zero_mul, pow_zero, one_mul]
  · have hm4 : (2 * (2 * r + 1) + 1) % 4 ≠ 1 := by omega
    have hdiv : (2 * (2 * r + 1) + 1 - 1) / 2 % 2 = 1 := by omega
    rw [ite_eq_right hm4, hdiv, one_mul, mul_assoc]

/-- **Ternary quadratic Gauss sum ($p = 3$)**: over any finite field $\mathbb{F}_q$ of
characteristic $3$ with $q = |\mathbb{F}_q| = 3^s$ ($s \ge 1$),
$G(\eta, \chi) = (-1)^{s - 1} i^s \sqrt{3^s}$. -/
theorem gaussSum_quadraticCharC_traceAddChar_char_three {s : ℕ} (hs : 0 < s)
    (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 3]
    (hcard : Fintype.card Fq = 3 ^ s) :
    gaussSum (quadraticCharC Fq) (FiniteField.traceAddChar 3 Fq) =
      (-1 : ℂ) ^ (s - 1) * Complex.I ^ s * (Real.sqrt (3 ^ s : ℝ) : ℂ) := by
  simpa using gaussSum_quadraticCharC_traceAddChar (by decide : 3 ≠ 2) hs Fq hcard

/-- Ternary quadratic Gauss sum for $s \equiv 2 \pmod 4$:
$G(\eta, \chi) = 3^{s / 2}$ over $\mathbb{F}_{3^s}$. -/
theorem gaussSum_quadraticCharC_traceAddChar_char_three_mod_four_eq_two {s : ℕ}
    (hs4 : s % 4 = 2) (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 3]
    (hcard : Fintype.card Fq = 3 ^ s) :
    gaussSum (quadraticCharC Fq) (FiniteField.traceAddChar 3 Fq) = (3 : ℂ) ^ (s / 2) := by
  have hs_pos : 0 < s := by omega
  rw [gaussSum_quadraticCharC_traceAddChar_char_three hs_pos Fq hcard]
  have hk : ∃ k : ℕ, s = 4 * k + 2 := ⟨s / 4, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have hneg : (-1 : ℂ) ^ (4 * k + 2 - 1) = -1 := by
    rw [show 4 * k + 2 - 1 = 2 * (2 * k) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul, pow_one]
  have hI : Complex.I ^ (4 * k + 2) = -1 := by
    rw [pow_add, show 4 * k = 2 * (2 * k) by omega, pow_mul, Complex.I_sq,
      pow_mul, neg_one_sq, one_pow, one_mul]
  have hdiv : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  have hsqrt : (Real.sqrt (3 ^ (4 * k + 2) : ℝ) : ℂ) = (3 : ℂ) ^ (2 * k + 1) := by
    have hpow_eq : (3 : ℝ) ^ (4 * k + 2) = ((3 : ℝ) ^ (2 * k + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    have hnonneg : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * k + 1) := pow_nonneg (by norm_num) _
    rw [hpow_eq, Real.sqrt_sq hnonneg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [hneg, hI, hdiv, hsqrt]
  ring

/-- Ternary quadratic Gauss sum at $s = 2$ ($\mathbb{F}_9$): $G(\eta, \chi) = 3$. -/
theorem gaussSum_quadraticCharC_traceAddChar_char_three_deg_two
    (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq] [CharP Fq 3]
    (hcard : Fintype.card Fq = 9) :
    gaussSum (quadraticCharC Fq) (FiniteField.traceAddChar 3 Fq) = 3 := by
  have hc : Fintype.card Fq = 3 ^ 2 := by simpa using hcard
  simpa using gaussSum_quadraticCharC_traceAddChar_char_three_mod_four_eq_two (s := 2) rfl Fq hc

end QuadraticGaussSums

end Papers.arxiv_2104_04193

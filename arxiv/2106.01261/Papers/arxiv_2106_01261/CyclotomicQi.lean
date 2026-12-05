module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Integral mixed circulant graph", arXiv:2106.01261, https://arxiv.org/abs/2106.01261. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2106_01261.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Domain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Irreducible Factors of Cyclotomic Polynomials over $\mathbb{Q}(i)$

Formalization of Section 4 of Monu Kadyan and Bikash Bhattacharjya, *Integral mixed circulant
graphs* (`arXiv:2106.01261`), establishing the factorization of $\Phi_n(x)$ over $\mathbb{Q}(i)$:
cyclotomic preliminaries and degree computations over $\mathbb{Q}(i)$, the half-cyclotomic
polynomials $\Phi_n^1(x)$ and $\Phi_n^3(x)$, divisor factorizations of $x^{n/4} \mp i$, monic
lifts to $\mathbb{Z}[i][x]$ and $\mathbb{Q}(i)[x]$, odd-divisor Euler totient identities, the
$n = 2^k$ specialization (repaired signs plus counterexample), irreducibility of $\Phi_n^1,
\Phi_n^3$ over $\mathbb{Q}(i)$, and root-transfer lemmas for Section 5.

## Main declarations

- `Papers.arxiv_2106_01261.gaussianRat`, `Papers.arxiv_2106_01261.I_mem_gaussianRat`,
  `Papers.arxiv_2106_01261.finrank_gaussianRat`
- `Papers.arxiv_2106_01261.gaussianIntHom`,
  `Papers.arxiv_2106_01261.gaussianIntCast_mem_gaussianRat`,
  `Papers.arxiv_2106_01261.gaussianIntToRat`
- `Papers.arxiv_2106_01261.prod_cyclotomic_eq_X_pow_sub_one_int`,
  `Papers.arxiv_2106_01261.cyclotomic_irreducible_int`
- `Papers.arxiv_2106_01261.I_mem_adjoin_primRoot_iff`,
  `Papers.arxiv_2106_01261.finrank_adjoin_primRoot_over_gaussianRat_of_not_four_dvd`,
  `Papers.arxiv_2106_01261.cyclotomic_irreducible_gaussianRat_of_not_four_dvd`,
  `Papers.arxiv_2106_01261.finrank_adjoin_primRoot_over_gaussianRat_of_four_dvd`
- `Papers.arxiv_2106_01261.phiHalfOne`, `Papers.arxiv_2106_01261.phiHalfThree`,
  `Papers.arxiv_2106_01261.phiHalfOne_mul_phiHalfThree_eq_cyclotomic`
- `Papers.arxiv_2106_01261.X_pow_div_four_sub_I_eq_prod`,
  `Papers.arxiv_2106_01261.X_pow_div_four_add_I_eq_prod`
- `Papers.arxiv_2106_01261.exists_gaussianInt_poly_phiHalfOne`,
  `Papers.arxiv_2106_01261.exists_gaussianInt_poly_phiHalfThree`,
  `Papers.arxiv_2106_01261.phiHalfOneQ`, `Papers.arxiv_2106_01261.phiHalfThreeQ`
- `Papers.arxiv_2106_01261.sum_oddDivisors_totient_of_four_dvd`,
  `Papers.arxiv_2106_01261.sum_oddDivisors_totient_of_even`
- `Papers.arxiv_2106_01261.phiHalfOne_two_pow`, `Papers.arxiv_2106_01261.phiHalfThree_two_pow`,
  `Papers.arxiv_2106_01261.not_source_corollary_two_pow_signs`
- `Papers.arxiv_2106_01261.minpoly_gaussianRat_primRoot_eq_phiHalfOneQ`,
  `Papers.arxiv_2106_01261.minpoly_gaussianRat_primRoot_eq_phiHalfThreeQ`,
  `Papers.arxiv_2106_01261.irreducible_phiHalfOneQ`,
  `Papers.arxiv_2106_01261.irreducible_phiHalfThreeQ`,
  `Papers.arxiv_2106_01261.aeval_eq_zero_of_mem_gSetMod_one`,
  `Papers.arxiv_2106_01261.aeval_eq_zero_of_mem_gSet_not_four_dvd`

## Source correspondence

- `Mixed_circulant_20May.tex` (Section 4, lines 317–394):
  - L321 & L325: `prod_cyclotomic_eq_X_pow_sub_one_int`, `cyclotomic_irreducible_int`
  - L330–332: `I_mem_adjoin_primRoot_iff`,
    `finrank_adjoin_primRoot_over_gaussianRat_of_not_four_dvd`,
    `cyclotomic_irreducible_gaussianRat_of_not_four_dvd`,
    `finrank_adjoin_primRoot_over_gaussianRat_of_four_dvd`
  - L334: `phiHalfOne`, `phiHalfThree`, `phiHalfOne_mul_phiHalfThree_eq_cyclotomic`
  - Lemma `\ref{factor}` (L337): `X_pow_div_four_sub_I_eq_prod`, `X_pow_div_four_add_I_eq_prod`
  - Corollary `\ref{monic}` (L361): `exists_gaussianInt_poly_phiHalfOne`,
    `exists_gaussianInt_poly_phiHalfThree`, `phiHalfOneQ`, `phiHalfThreeQ`
  - Corollary `\ref{coronum}` (L368) & L375: `sum_oddDivisors_totient_of_four_dvd`,
    `sum_oddDivisors_totient_of_even`
  - L382 (repaired + counterexample): `phiHalfOne_two_pow`, `phiHalfThree_two_pow`,
    `not_source_corollary_two_pow_signs`
  - L387: `minpoly_gaussianRat_primRoot_eq_phiHalfOneQ`,
    `minpoly_gaussianRat_primRoot_eq_phiHalfThreeQ`, `irreducible_phiHalfOneQ`,
    `irreducible_phiHalfThreeQ`

## Formalization Notes

In `Mixed_circulant_20May.tex` (lines 382–384), the corollary for $n = 2^k$ ($k \ge 2$) writes
$\Phi_n^1(x) = x^{n/4} + i$ and $\Phi_n^3(x) = x^{n/4} - i$ with swapped signs; the correct
identities from Lemma `factor` are $\Phi_n^1(x) = x^{n/4} - i$ and $\Phi_n^3(x) = x^{n/4} + i$,
and `not_source_corollary_two_pow_signs` refutes the printed signs at $k = 2$ ($n = 4$).
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2106_01261

/-! ### 1. Gaussian Rationals, Gaussian Integers, and Cyclotomic Preliminaries -/

section GaussianRationals

/-- The Gaussian rational field `\mathbb{Q}(i)` realized as an intermediate field of `ℂ / ℚ`. -/
noncomputable def gaussianRat : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)

theorem gaussianRat_def :
    gaussianRat = IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) := by
  unfold gaussianRat; rfl

/-- The imaginary unit `i` lies in `\mathbb{Q}(i)`. -/
theorem I_mem_gaussianRat : Complex.I ∈ gaussianRat := by
  rw [gaussianRat_def]
  exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton Complex.I)

private lemma isPrimitiveRoot_I : IsPrimitiveRoot Complex.I 4 := by
  have h4 : primRoot 4 = Complex.I := by
    simpa using primRoot_pow_div_four (by norm_num : 0 < 4) (by norm_num : 4 ∣ 4)
  exact h4 ▸ isPrimitiveRoot_primRoot (by norm_num : (4 : ℕ) ≠ 0)

/-- The extension degree `[\mathbb{Q}(i) : \mathbb{Q}]` equals `2`. -/
theorem finrank_gaussianRat : Module.finrank ℚ gaussianRat = 2 := by
  rw [gaussianRat_def,
    IntermediateField.adjoin.finrank (isPrimitiveRoot_I.isIntegral (by norm_num)).tower_top,
    ← Polynomial.cyclotomic_eq_minpoly_rat isPrimitiveRoot_I (by norm_num),
    Polynomial.natDegree_cyclotomic]
  decide

/-- The canonical embedding `\mathbb{Z}[i] →+* ℂ` of the Gaussian integers into `ℂ`. -/
def gaussianIntHom : GaussianInt →+* ℂ :=
  GaussianInt.toComplex

theorem gaussianIntHom_def : gaussianIntHom = GaussianInt.toComplex := by
  unfold gaussianIntHom; rfl

/-- The canonical embedding `gaussianIntHom : GaussianInt →+* ℂ` is injective. -/
theorem gaussianIntHom_injective : Function.Injective gaussianIntHom := by
  rw [gaussianIntHom_def]
  exact GaussianInt.toComplex_injective

/-- Every Gaussian integer maps into the Gaussian rational field `\mathbb{Q}(i) ⊂ ℂ`. -/
theorem gaussianIntCast_mem_gaussianRat (z : GaussianInt) : gaussianIntHom z ∈ gaussianRat := by
  rw [gaussianIntHom_def, GaussianInt.toComplex_def]
  exact add_mem (intCast_mem gaussianRat z.re)
    (mul_mem (intCast_mem gaussianRat z.im) I_mem_gaussianRat)

/-- The canonical embedding `\mathbb{Z}[i] →+* \mathbb{Q}(i)` into `gaussianRat`. -/
noncomputable def gaussianIntToRat : GaussianInt →+* gaussianRat where
  toFun z := ⟨gaussianIntHom z, gaussianIntCast_mem_gaussianRat z⟩
  map_one' := Subtype.ext (map_one gaussianIntHom)
  map_mul' x y := Subtype.ext (map_mul gaussianIntHom x y)
  map_zero' := Subtype.ext (map_zero gaussianIntHom)
  map_add' x y := Subtype.ext (map_add gaussianIntHom x y)

theorem gaussianIntToRat_def (z : GaussianInt) :
    gaussianIntToRat z = ⟨gaussianIntHom z, gaussianIntCast_mem_gaussianRat z⟩ := by
  unfold gaussianIntToRat; rfl

@[simp]
theorem val_gaussianIntToRat (z : GaussianInt) :
    gaussianRat.val (gaussianIntToRat z) = gaussianIntHom z := by
  rw [gaussianIntToRat_def]; rfl

end GaussianRationals

section CyclotomicPreliminaries

private lemma coprime_two_of_odd {k : ℕ} (hk : Odd k) : Nat.Coprime 2 k :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
    have h1 := Nat.odd_iff.mp hk
    have h0 := Nat.dvd_iff_mod_eq_zero.mp h2
    omega

private lemma coprime_four_of_odd {k : ℕ} (hk : Odd k) : Nat.Coprime 4 k := by
  simpa [show (2 : ℕ) ^ 2 = 4 by decide] using (coprime_two_of_odd hk).pow_left 2

/-- Factorization `x ^ n - 1 = ∏_{d ∣ n} \Phi_d(x)` in `\mathbb{Z}[x]`. -/
theorem prod_cyclotomic_eq_X_pow_sub_one_int (n : ℕ) (hn : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = Polynomial.X ^ n - 1 :=
  Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ

/-- Irreducibility of the `n`-th cyclotomic polynomial `\Phi_n(x)` in `\mathbb{Z}[x]`. -/
theorem cyclotomic_irreducible_int (n : ℕ) (hn : 0 < n) :
    Irreducible (Polynomial.cyclotomic n ℤ) :=
  Polynomial.cyclotomic.irreducible hn

private lemma isPrimitiveRoot_mul_of_coprime {a b : ℂ} {m n : ℕ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hcop : m.Coprime n) :
    IsPrimitiveRoot (a * b) (m * n) := by
  refine ⟨by rw [mul_pow, pow_mul, ha.pow_eq_one, one_pow, one_mul, pow_mul', hb.pow_eq_one,
    one_pow], ?_⟩
  intro l hl
  have ha' : a ^ (l * n) = 1 := by
    have h1 : (a * b) ^ (l * n) = 1 := by rw [pow_mul, hl, one_pow]
    rwa [mul_pow, pow_mul' b, hb.pow_eq_one, one_pow, mul_one] at h1
  have hb' : b ^ (l * m) = 1 := by
    have h1 : (a * b) ^ (l * m) = 1 := by rw [pow_mul, hl, one_pow]
    rwa [mul_pow, pow_mul' a, ha.pow_eq_one, one_pow, one_mul] at h1
  exact hcop.mul_dvd_of_dvd_of_dvd
    (hcop.dvd_of_dvd_mul_right (ha.dvd_of_pow_eq_one (l * n) ha'))
    (hcop.symm.dvd_of_dvd_mul_right (hb.dvd_of_pow_eq_one (l * m) hb'))

private lemma finrank_adjoin_primRoot_eq_totient {n : ℕ} (hn : 0 < n) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ)) = n.totient := by
  have hprim := isPrimitiveRoot_primRoot hn.ne'
  rw [IntermediateField.adjoin.finrank (hprim.isIntegral hn).tower_top,
    ← Polynomial.cyclotomic_eq_minpoly_rat hprim hn, Polynomial.natDegree_cyclotomic]

private lemma totient_le_finrank_of_mem {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {x : ℂ} {m : ℕ} (hm : 0 < m) (hx : x ∈ K) (hprim : IsPrimitiveRoot x m) :
    m.totient ≤ Module.finrank ℚ K := by
  have hle : IntermediateField.adjoin ℚ ({x} : Set ℂ) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have hfin := IntermediateField.finrank_le_of_le_right hle
  rwa [IntermediateField.adjoin.finrank (hprim.isIntegral hm).tower_top,
    ← Polynomial.cyclotomic_eq_minpoly_rat hprim hm, Polynomial.natDegree_cyclotomic] at hfin

/-- The imaginary unit `i` belongs to `\mathbb{Q}(w_n)` if and only if `4 ∣ n`. -/
theorem I_mem_adjoin_primRoot_iff {n : ℕ} (hn : 0 < n) :
    Complex.I ∈ IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ) ↔ 4 ∣ n := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ)
  have hwK : primRoot n ∈ K :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton (primRoot n))
  refine ⟨fun hI ↦ ?_, fun h4 ↦ by rw [← primRoot_pow_div_four hn h4]; exact pow_mem hwK (n / 4)⟩
  by_contra h4
  have hprim := isPrimitiveRoot_primRoot hn.ne'
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (hprim.isIntegral hn).tower_top
  have hdimK : Module.finrank ℚ K = n.totient := finrank_adjoin_primRoot_eq_totient hn
  by_cases hodd : Odd n
  · have hcop := coprime_four_of_odd hodd
    have hle := totient_le_finrank_of_mem (by omega : 0 < 4 * n) (mul_mem hI hwK)
      (isPrimitiveRoot_mul_of_coprime isPrimitiveRoot_I hprim hcop)
    rw [hdimK, Nat.totient_mul hcop, show Nat.totient 4 = 2 by decide] at hle
    have hpos : 0 < n.totient := Nat.totient_pos.mpr hn
    omega
  · have h2n : 2 ∣ n := (Nat.not_odd_iff_even.mp hodd).two_dvd
    let k : ℕ := n / 2
    have hnk : n = 2 * k := (Nat.mul_div_cancel' h2n).symm
    have hk0 : 0 < k := by omega
    have hk_odd : Odd k := Nat.odd_iff.mpr (by omega)
    have hcop := coprime_four_of_odd hk_odd
    have hwk : primRoot k ∈ K := by
      rw [show primRoot k = primRoot n ^ 2 from (primRoot_pow_mul_div hn h2n).symm]
      exact pow_mem hwK 2
    have hle := totient_le_finrank_of_mem (by omega : 0 < 4 * k) (mul_mem hI hwk)
      (isPrimitiveRoot_mul_of_coprime isPrimitiveRoot_I (isPrimitiveRoot_primRoot hk0.ne') hcop)
    rw [hdimK, hnk, Nat.totient_two_mul_of_odd hk_odd, Nat.totient_mul hcop,
      show Nat.totient 4 = 2 by decide] at hle
    have hpos : 0 < k.totient := Nat.totient_pos.mpr hk0
    omega

private lemma finrank_restrictScalars_eq {F : IntermediateField ℚ ℂ} (E : IntermediateField F ℂ) :
    Module.finrank ℚ E = Module.finrank ℚ (E.restrictScalars ℚ) :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma two_mul_finrank_gaussianRat_adjoin_eq {n : ℕ} (hn : 0 < n) :
    2 * Module.finrank gaussianRat (IntermediateField.adjoin gaussianRat ({primRoot n} : Set ℂ)) =
      n.totient *
        Module.finrank (IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ))
          (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ))
            ({Complex.I} : Set ℂ)) := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ)
  let L : IntermediateField gaussianRat ℂ :=
    IntermediateField.adjoin gaussianRat ({primRoot n} : Set ℂ)
  let M : IntermediateField K ℂ := IntermediateField.adjoin K ({Complex.I} : Set ℂ)
  have hLM_eq : L.restrictScalars ℚ = M.restrictScalars ℚ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup, ← gaussianRat_def, sup_comm]
  have h1 := Module.finrank_mul_finrank ℚ gaussianRat L
  have h2 := Module.finrank_mul_finrank ℚ K M
  rw [finrank_gaussianRat] at h1
  rw [finrank_adjoin_primRoot_eq_totient hn] at h2
  rw [h1, finrank_restrictScalars_eq L, hLM_eq, ← finrank_restrictScalars_eq M, ← h2]

/-- When `4 ∤ n`, the extension degree `[\mathbb{Q}(i, w_n) : \mathbb{Q}(i)]` equals `\varphi(n)`.
-/
theorem finrank_adjoin_primRoot_over_gaussianRat_of_not_four_dvd {n : ℕ} (hn : 0 < n)
    (h4 : ¬ 4 ∣ n) :
    Module.finrank gaussianRat (IntermediateField.adjoin gaussianRat ({primRoot n} : Set ℂ)) =
      n.totient := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ)
  let M : IntermediateField K ℂ := IntermediateField.adjoin K ({Complex.I} : Set ℂ)
  have hI_int : IsIntegral K Complex.I := (isPrimitiveRoot_I.isIntegral (by norm_num)).tower_top
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hI_int
  have hM_pos : 0 < Module.finrank K M := Module.finrank_pos
  have hM_ne_one : Module.finrank K M ≠ 1 := by
    intro h1
    have hI_mem : Complex.I ∈ M :=
      IntermediateField.subset_adjoin K _ (Set.mem_singleton Complex.I)
    rw [IntermediateField.finrank_eq_one_iff.mp h1, IntermediateField.mem_bot] at hI_mem
    obtain ⟨c, hc⟩ := hI_mem
    exact h4 ((I_mem_adjoin_primRoot_iff hn).mp (hc ▸ c.2))
  have hM_le_two : Module.finrank K M ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hI_int]
    have hdeg_X2 : (Polynomial.X ^ 2 + 1 : K[X]).natDegree = 2 := by compute_degree!
    have hne : (Polynomial.X ^ 2 + 1 : K[X]) ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hdeg_X2; omega
    have hle := Polynomial.natDegree_le_of_dvd
      (minpoly.dvd K Complex.I (by simp [Complex.I_sq] :
        Polynomial.aeval Complex.I (Polynomial.X ^ 2 + 1 : K[X]) = 0)) hne
    omega
  have htower := two_mul_finrank_gaussianRat_adjoin_eq hn
  rw [show Module.finrank K M = 2 by omega] at htower
  omega

/-- When `4 ∤ n`, the `n`-th cyclotomic polynomial `\Phi_n(x)` is irreducible over `\mathbb{Q}(i)`.
-/
theorem cyclotomic_irreducible_gaussianRat_of_not_four_dvd {n : ℕ} (hn : 0 < n) (h4 : ¬ 4 ∣ n) :
    Irreducible (Polynomial.cyclotomic n gaussianRat) := by
  have hprim := isPrimitiveRoot_primRoot hn.ne'
  have hint : IsIntegral gaussianRat (primRoot n) := (hprim.isIntegral hn).tower_top
  have hdeg_min : (minpoly gaussianRat (primRoot n)).natDegree = n.totient := by
    rw [← IntermediateField.adjoin.finrank hint,
      finrank_adjoin_primRoot_over_gaussianRat_of_not_four_dvd hn h4]
  have hroot : Polynomial.aeval (primRoot n) (Polynomial.cyclotomic n gaussianRat) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hprim.isRoot_cyclotomic hn
  have heq : Polynomial.cyclotomic n gaussianRat = minpoly gaussianRat (primRoot n) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (Polynomial.cyclotomic.monic n gaussianRat) (minpoly.dvd gaussianRat _ hroot)
      (by rw [Polynomial.natDegree_cyclotomic, hdeg_min])
  exact heq ▸ minpoly.irreducible hint

/-- When `4 ∣ n`, the extension degree `[\mathbb{Q}(i, w_n) : \mathbb{Q}(i)]` equals
`\varphi(n) / 2`. -/
theorem finrank_adjoin_primRoot_over_gaussianRat_of_four_dvd {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    Module.finrank gaussianRat (IntermediateField.adjoin gaussianRat ({primRoot n} : Set ℂ)) =
      n.totient / 2 := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({primRoot n} : Set ℂ)
  let M : IntermediateField K ℂ := IntermediateField.adjoin K ({Complex.I} : Set ℂ)
  have hM_bot : M = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.mem_bot.mpr ⟨⟨Complex.I, (I_mem_adjoin_primRoot_iff hn).mpr h4⟩, rfl⟩
  have htower := two_mul_finrank_gaussianRat_adjoin_eq hn
  rw [IntermediateField.finrank_eq_one_iff.mpr hM_bot, mul_one] at htower
  omega

end CyclotomicPreliminaries

/-! ### 2. Half-Cyclotomic Polynomials $\Phi_n^1(x)$ and $\Phi_n^3(x)$ -/

section HalfCyclotomic

/-- The first half-cyclotomic polynomial `\Phi_n^1(x) = ∏_{a ∈ G_n^1(1)} (x - w_n^a)` over `ℂ`. -/
noncomputable def phiHalfOne (n : ℕ) : ℂ[X] :=
  ∏ a ∈ gSetMod n 1 1, (Polynomial.X - Polynomial.C (primRoot n ^ a))

theorem phiHalfOne_def (n : ℕ) :
    phiHalfOne n = ∏ a ∈ gSetMod n 1 1, (Polynomial.X - Polynomial.C (primRoot n ^ a)) := by
  unfold phiHalfOne; rfl

/-- The second half-cyclotomic polynomial `\Phi_n^3(x) = ∏_{a ∈ G_n^3(1)} (x - w_n^a)` over `ℂ`. -/
noncomputable def phiHalfThree (n : ℕ) : ℂ[X] :=
  ∏ a ∈ gSetMod n 1 3, (Polynomial.X - Polynomial.C (primRoot n ^ a))

theorem phiHalfThree_def (n : ℕ) :
    phiHalfThree n = ∏ a ∈ gSetMod n 1 3, (Polynomial.X - Polynomial.C (primRoot n ^ a)) := by
  unfold phiHalfThree; rfl

/-- `\Phi_n^1(x)` is monic. -/
theorem phiHalfOne_monic (n : ℕ) : (phiHalfOne n).Monic := by
  rw [phiHalfOne_def]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `\Phi_n^3(x)` is monic. -/
theorem phiHalfThree_monic (n : ℕ) : (phiHalfThree n).Monic := by
  rw [phiHalfThree_def]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- When `0 < n` and `4 ∣ n`, `\Phi_n^1(x)` has degree `\varphi(n) / 2`. -/
theorem natDegree_phiHalfOne {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (phiHalfOne n).natDegree = n.totient / 2 := by
  rw [phiHalfOne_def, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  simpa using card_gSetMod_one (d := 1) (by simpa using h4) hn

/-- When `0 < n` and `4 ∣ n`, `\Phi_n^3(x)` has degree `\varphi(n) / 2`. -/
theorem natDegree_phiHalfThree {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (phiHalfThree n).natDegree = n.totient / 2 := by
  rw [phiHalfThree_def, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  simpa using card_gSetMod_three (d := 1) (by simpa using h4) hn

/-- Every `w_n^a` with `a ∈ G_n^1(1)` is a root of `\Phi_n^1(x)`. -/
theorem eval_phiHalfOne_eq_zero_of_mem {n a : ℕ} (ha : a ∈ gSetMod n 1 1) :
    (phiHalfOne n).eval (primRoot n ^ a) = 0 := by
  rw [phiHalfOne_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ha (by simp)

/-- Every `w_n^a` with `a ∈ G_n^3(1)` is a root of `\Phi_n^3(x)`. -/
theorem eval_phiHalfThree_eq_zero_of_mem {n a : ℕ} (ha : a ∈ gSetMod n 1 3) :
    (phiHalfThree n).eval (primRoot n ^ a) = 0 := by
  rw [phiHalfThree_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ha (by simp)

private lemma disjoint_gSetMod_one_three (n d : ℕ) :
    Disjoint (gSetMod n d 1) (gSetMod n d 3) := by
  rw [Finset.disjoint_left]
  intro m h1 h3
  have hm1 := (mem_gSetMod.mp h1).2.2.2
  have hm3 := (mem_gSetMod.mp h3).2.2.2
  omega

private lemma gSet_one_eq_union_gSetMod {n : ℕ} (h4 : 4 ∣ n) :
    gSet n 1 = gSetMod n 1 1 ∪ gSetMod n 1 3 := by
  ext m
  simp only [Finset.mem_union, mem_gSetMod, mem_gSet, Nat.div_one]
  refine ⟨fun ⟨hm0, hmn, hgcd⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c⟩)
    (fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c⟩)⟩
  have hm_odd : m % 2 = 1 := by
    by_contra hev
    have h2g : 2 ∣ Nat.gcd m n :=
      Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (dvd_trans (by decide : 2 ∣ 4) h4)
    rw [hgcd] at h2g; omega
  omega

/-- When `0 < n` and `4 ∣ n`, `\Phi_n(x) = \Phi_n^1(x) \Phi_n^3(x)` in `ℂ[x]`. -/
theorem phiHalfOne_mul_phiHalfThree_eq_cyclotomic {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    phiHalfOne n * phiHalfThree n = Polynomial.cyclotomic n ℂ := by
  have hprim := isPrimitiveRoot_primRoot hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  rw [phiHalfOne_def, phiHalfThree_def,
    ← Finset.prod_union (disjoint_gSetMod_one_three n 1), ← gSet_one_eq_union_gSetMod h4,
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim]
  refine Finset.prod_nbij (fun a ↦ primRoot n ^ a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    rw [mem_primitiveRoots hn]
    exact hprim.pow_of_coprime a (mem_gSet.mp ha).2.2
  · intro a ha b hb hab
    exact hprim.pow_inj (mem_gSet.mp ha).2.1 (mem_gSet.mp hb).2.1 hab
  · intro μ hμ
    rw [Finset.mem_coe, mem_primitiveRoots hn] at hμ
    obtain ⟨a, han, rfl⟩ := hprim.eq_pow_of_pow_eq_one hμ.pow_eq_one
    have hcop : a.Coprime n := (hprim.pow_iff_coprime hn a).mp hμ
    have ha0 : 0 < a := by
      by_contra h0
      have ha_eq : a = 0 := by omega
      subst ha_eq
      have h1 : n = 1 := by simpa [Nat.Coprime] using hcop
      omega
    exact ⟨a, Finset.mem_coe.mpr (mem_gSet.mpr ⟨ha0, han, hcop⟩), rfl⟩

end HalfCyclotomic

/-! ### 3. Factorization of $x^{n/4} \mp i$ (Lemma `factor`) -/

section FactorLemma

private lemma four_dvd_div_of_odd_dvd {n d : ℕ} (h4 : 4 ∣ n) (hd : d ∣ n) (hodd : Odd d) :
    4 ∣ n / d := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  exact (coprime_four_of_odd hodd).dvd_of_dvd_mul_left (by rwa [hmul])

private lemma mSetMod_partition {n r r1 r3 : ℕ} (hn : 0 < n)
    (hr : r = 1 ∧ r1 = 1 ∧ r3 = 3 ∨ r = 3 ∧ r1 = 3 ∧ r3 = 1) :
    mSetMod n 1 r =
      (oddDivisorsMod n 1).biUnion (fun h ↦ gSetMod n h r1) ∪
        (oddDivisorsMod n 3).biUnion (fun h ↦ gSetMod n h r3) := by
  ext m
  simp only [mem_mSetMod, Finset.mem_union, Finset.mem_biUnion, mem_oddDivisorsMod, mem_gSetMod,
    Nat.div_one, one_dvd, true_and]
  constructor
  · rintro ⟨hmn, hmmod⟩
    have hm0 : 0 < m := by omega
    let h := Nat.gcd m n
    have hdm : h ∣ m := Nat.gcd_dvd_left m n
    have hdn : h ∣ n := Nat.gcd_dvd_right m n
    have hmod_mul : (h % 4 * ((m / h) % 4)) % 4 = m % 4 := by
      rw [← Nat.mul_mod, Nat.mul_div_cancel' hdm]
    have h_odd : h % 2 = 1 := by
      by_contra hev
      have h2m : 2 ∣ m := dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hdm
      omega
    rcases (by omega : h % 4 = 1 ∨ h % 4 = 3) with hh1 | hh3
    · left
      refine ⟨h, ⟨hdn, hn.ne', hh1⟩, hm0, hmn, rfl, ?_⟩
      rw [hh1, one_mul, Nat.mod_mod] at hmod_mul; omega
    · right
      refine ⟨h, ⟨hdn, hn.ne', hh3⟩, hm0, hmn, rfl, ?_⟩
      rw [hh3] at hmod_mul
      have hlt : (m / h) % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
  · rintro (⟨h, ⟨_, _, hh⟩, _, hmn, hgcd, hdiv⟩ | ⟨h, ⟨_, _, hh⟩, _, hmn, hgcd, hdiv⟩) <;>
    · have hdm : h ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
      refine ⟨hmn, ?_⟩
      rw [← Nat.mul_div_cancel' hdm, Nat.mul_mod, hh, hdiv]
      rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide

private lemma card_mSetMod_one {n r : ℕ} (h4 : 4 ∣ n) (hr : r < 4) :
    (mSetMod n 1 r).card = n / 4 := by
  have hbij : (mSetMod n 1 r).card = (Finset.range (n / 4)).card := by
    refine Finset.card_bij (fun m _ ↦ m / 4) ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range]; have := (mem_mSetMod.mp hm).1; omega
    · intro a ha b hb hab
      have hma : a % 4 = r := by simpa using (mem_mSetMod.mp ha).2.2
      have hmb : b % 4 = r := by simpa using (mem_mSetMod.mp hb).2.2
      omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨4 * k + r, mem_mSetMod.mpr ⟨by omega, one_dvd _, ?_⟩, by omega⟩
      simp only [Nat.div_one]; omega
  rwa [Finset.card_range] at hbij

private lemma X_pow_div_four_sub_C_eq_prod_mSetMod {n r : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hr : r < 4) :
    Polynomial.X ^ (n / 4) - Polynomial.C (Complex.I ^ r) =
      ∏ a ∈ mSetMod n 1 r, (Polynomial.X - Polynomial.C (primRoot n ^ a)) := by
  have hprim := isPrimitiveRoot_primRoot hn.ne'
  have hq0 : 0 < n / 4 := by omega
  let f : ℂ[X] := Polynomial.X ^ (n / 4) - Polynomial.C (Complex.I ^ r)
  let P : ℂ[X] := ∏ a ∈ mSetMod n 1 r, (Polynomial.X - Polynomial.C (primRoot n ^ a))
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ hq0.ne'
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_dvd : P ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit fun heq ↦ hab ?_)
      exact hprim.pow_inj (mem_mSetMod.mp ha).1 (mem_mSetMod.mp hb).1 (sub_eq_zero.mp heq)
    · intro a ha
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hmod : a % 4 = r := by simpa using (mem_mSetMod.mp ha).2.2
      have h1 : 4 * (a / 4) * (n / 4) = (a / 4) * n := by
        have hn4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
        calc 4 * (a / 4) * (n / 4) = (a / 4) * (4 * (n / 4)) := by ring
          _ = (a / 4) * n := by rw [hn4]
      have hpow : (primRoot n ^ a) ^ (n / 4) = Complex.I ^ r := by
        rw [← pow_mul, show a = 4 * (a / 4) + r by omega, add_mul, pow_add, h1,
          mul_comm (a / 4) n, pow_mul, primRoot_pow_self hn, one_pow, one_mul,
          mul_comm r (n / 4), pow_mul, primRoot_pow_div_four hn h4]
      rw [hpow, sub_self]
  have hf_deg : f.natDegree = n / 4 := Polynomial.natDegree_X_pow_sub_C (Complex.I ^ r)
  have hP_deg : P.natDegree = n / 4 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_mSetMod_one h4 hr
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hf_monic hP_dvd
    (le_of_eq (hf_deg.trans hP_deg.symm))

private lemma prod_gSetMod_eq_prod_one {n h r : ℕ} (hn : 0 < n) (hd : h ∣ n) :
    ∏ a ∈ gSetMod n h r, (Polynomial.X - Polynomial.C (primRoot n ^ a)) =
      ∏ b ∈ gSetMod (n / h) 1 r, (Polynomial.X - Polynomial.C (primRoot (n / h) ^ b)) := by
  have hh0 : 0 < h := Nat.pos_of_dvd_of_pos hd hn
  rw [gSetMod_eq_image_mul hd hh0,
    Finset.prod_image (fun _ _ _ _ heq ↦ mul_left_cancel₀ hh0.ne' heq)]
  exact Finset.prod_congr rfl fun b _ ↦ by rw [pow_mul, primRoot_pow_mul_div hn hd]

private lemma prod_mSetMod_split {n r r1 r3 : ℕ} (hn : 0 < n)
    (hr : r = 1 ∧ r1 = 1 ∧ r3 = 3 ∨ r = 3 ∧ r1 = 3 ∧ r3 = 1) (f : ℕ → ℂ[X]) :
    ∏ a ∈ mSetMod n 1 r, f a =
      (∏ d ∈ oddDivisorsMod n 1, ∏ a ∈ gSetMod n d r1, f a) *
        (∏ d ∈ oddDivisorsMod n 3, ∏ a ∈ gSetMod n d r3, f a) := by
  have hdisj_union :
      Disjoint ((oddDivisorsMod n 1).biUnion (fun h ↦ gSetMod n h r1))
        ((oddDivisorsMod n 3).biUnion (fun h ↦ gSetMod n h r3)) := by
    rw [Finset.disjoint_biUnion_left]
    intro h1 hh1
    rw [Finset.disjoint_biUnion_right]
    intro h3 hh3
    have hne : h1 ≠ h3 := fun heq ↦
      Finset.disjoint_left.mp (disjoint_oddDivisorsMod_one_three n) hh1 (heq ▸ hh3)
    exact (disjoint_gSet hne).mono (gSetMod_subset_gSet n h1 r1) (gSetMod_subset_gSet n h3 r3)
  have hpw1 : ((oddDivisorsMod n 1 : Set ℕ).PairwiseDisjoint (fun h ↦ gSetMod n h r1)) :=
    fun h1 _ h2 _ hne ↦
      (disjoint_gSet hne).mono (gSetMod_subset_gSet n h1 r1) (gSetMod_subset_gSet n h2 r1)
  have hpw3 : ((oddDivisorsMod n 3 : Set ℕ).PairwiseDisjoint (fun h ↦ gSetMod n h r3)) :=
    fun h1 _ h2 _ hne ↦
      (disjoint_gSet hne).mono (gSetMod_subset_gSet n h1 r3) (gSetMod_subset_gSet n h2 r3)
  rw [mSetMod_partition hn hr, Finset.prod_union hdisj_union, Finset.prod_biUnion hpw1,
    Finset.prod_biUnion hpw3]

/-- Factorization of `x ^ (n / 4) - i` over odd divisors of `n` (for `0 < n`, `4 ∣ n`). -/
theorem X_pow_div_four_sub_I_eq_prod {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    Polynomial.X ^ (n / 4) - Polynomial.C Complex.I =
      (∏ d ∈ oddDivisorsMod n 1, phiHalfOne (n / d)) *
        (∏ d ∈ oddDivisorsMod n 3, phiHalfThree (n / d)) := by
  have h1 := X_pow_div_four_sub_C_eq_prod_mSetMod hn h4 (r := 1) (by decide)
  rw [pow_one, prod_mSetMod_split hn (Or.inl ⟨rfl, rfl, rfl⟩)] at h1
  rw [h1]
  congr 1
  · exact Finset.prod_congr rfl fun d hd ↦
      (prod_gSetMod_eq_prod_one hn (mem_oddDivisorsMod.mp hd).1).trans (phiHalfOne_def _).symm
  · exact Finset.prod_congr rfl fun d hd ↦
      (prod_gSetMod_eq_prod_one hn (mem_oddDivisorsMod.mp hd).1).trans (phiHalfThree_def _).symm

/-- Factorization of `x ^ (n / 4) + i` over odd divisors of `n` (for `0 < n`, `4 ∣ n`). -/
theorem X_pow_div_four_add_I_eq_prod {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    Polynomial.X ^ (n / 4) + Polynomial.C Complex.I =
      (∏ d ∈ oddDivisorsMod n 1, phiHalfThree (n / d)) *
        (∏ d ∈ oddDivisorsMod n 3, phiHalfOne (n / d)) := by
  have h3 := X_pow_div_four_sub_C_eq_prod_mSetMod hn h4 (r := 3) (by decide)
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  rw [hI3, map_neg, sub_neg_eq_add, prod_mSetMod_split hn (Or.inr ⟨rfl, rfl, rfl⟩)] at h3
  rw [h3]
  congr 1
  · exact Finset.prod_congr rfl fun d hd ↦
      (prod_gSetMod_eq_prod_one hn (mem_oddDivisorsMod.mp hd).1).trans (phiHalfThree_def _).symm
  · exact Finset.prod_congr rfl fun d hd ↦
      (prod_gSetMod_eq_prod_one hn (mem_oddDivisorsMod.mp hd).1).trans (phiHalfOne_def _).symm

end FactorLemma

/-! ### 4. Gaussian-Integer Lifts of $\Phi_n^1$ and $\Phi_n^3$ (Corollary `monic`) -/

section GaussianIntLifts

private lemma lift_by_monic_div {p : ℂ[X]} {gZ fZ : GaussianInt[X]}
    (hp_monic : p.Monic) (hfZ_monic : fZ.Monic)
    (heq : gZ.map gaussianIntHom = p * fZ.map gaussianIntHom) :
    ∃ qZ : GaussianInt[X], qZ.Monic ∧ qZ.natDegree = p.natDegree ∧ qZ.map gaussianIntHom = p := by
  let qZ : GaussianInt[X] := gZ /ₘ fZ
  have hfC_monic : (fZ.map gaussianIntHom).Monic := hfZ_monic.map gaussianIntHom
  have huniq :
      (0 : ℂ[X]) + fZ.map gaussianIntHom * p = gZ.map gaussianIntHom ∧
        (0 : ℂ[X]).degree < (fZ.map gaussianIntHom).degree :=
    ⟨by rw [zero_add, mul_comm, heq], by
      rw [Polynomial.degree_zero, bot_lt_iff_ne_bot]
      exact fun h ↦ hfC_monic.ne_zero (Polynomial.degree_eq_bot.mp h)⟩
  have hmap : qZ.map gaussianIntHom = p := by
    rw [Polynomial.map_divByMonic gaussianIntHom hfZ_monic,
      (Polynomial.div_modByMonic_unique p 0 hfC_monic huniq).1]
  have hdeg : qZ.natDegree = p.natDegree := by
    rw [← hmap, Polynomial.natDegree_map_eq_of_injective gaussianIntHom_injective]
  have hmonic : qZ.Monic := by
    rw [Polynomial.Monic]
    apply gaussianIntHom_injective
    rw [← Polynomial.leadingCoeff_map_of_injective gaussianIntHom_injective, hmap,
      hp_monic.leadingCoeff, map_one]
  exact ⟨qZ, hmonic, hdeg, hmap⟩

private lemma exists_gaussianInt_prod {S : Finset ℕ} {P : ℕ → ℂ[X]}
    (h : ∀ d ∈ S, ∃ q : GaussianInt[X], q.Monic ∧ q.map gaussianIntHom = P d) :
    ∃ fZ : GaussianInt[X], fZ.Monic ∧ fZ.map gaussianIntHom = ∏ d ∈ S, P d := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1, Polynomial.monic_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨qa, hqa_m, hqa_map⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨qs, hqs_m, hqs_map⟩ := ih fun d hd ↦ h d (Finset.mem_insert_of_mem hd)
    exact ⟨qa * qs, hqa_m.mul hqs_m, by rw [Polynomial.map_mul, hqa_map, hqs_map,
      Finset.prod_insert ha]⟩

private lemma div_odd_divisor_props {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (hd : d ∣ n)
    (hd1 : 1 < d) (hodd : Odd d) : 0 < n / d ∧ n / d < n ∧ 4 ∣ n / d :=
  ⟨Nat.div_pos (Nat.le_of_dvd hn hd) (by omega), Nat.div_lt_self hn hd1,
    four_dvd_div_of_odd_dvd h4 hd hodd⟩

private lemma exists_gaussianInt_phiHalf_both (n : ℕ) (hn : 0 < n) (h4 : 4 ∣ n) :
    (∃ p : GaussianInt[X], p.Monic ∧ p.natDegree = n.totient / 2 ∧
      p.map gaussianIntHom = phiHalfOne n) ∧
    (∃ p : GaussianInt[X], p.Monic ∧ p.natDegree = n.totient / 2 ∧
      p.map gaussianIntHom = phiHalfThree n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1_mem : 1 ∈ oddDivisorsMod n 1 := mem_oddDivisorsMod.mpr ⟨one_dvd n, hn.ne', rfl⟩
    have hlt_1 : ∀ d ∈ (oddDivisorsMod n 1).erase 1, 0 < n / d ∧ n / d < n ∧ 4 ∣ n / d := by
      intro d hd
      have hne := (Finset.mem_erase.mp hd).1
      have hm := mem_oddDivisorsMod.mp (Finset.mem_erase.mp hd).2
      exact div_odd_divisor_props hn h4 hm.1 (by omega) (Nat.odd_iff.mpr (by omega))
    have hlt_3 : ∀ d ∈ oddDivisorsMod n 3, 0 < n / d ∧ n / d < n ∧ 4 ∣ n / d := by
      intro d hd
      have hm := mem_oddDivisorsMod.mp hd
      exact div_odd_divisor_props hn h4 hm.1 (by omega) (Nat.odd_iff.mpr (by omega))
    obtain ⟨f1a, hf1a_m, hf1a_map⟩ := exists_gaussianInt_prod (S := (oddDivisorsMod n 1).erase 1)
      (P := fun d ↦ phiHalfOne (n / d)) fun d hd ↦ by
        obtain ⟨hp, hl, h4d⟩ := hlt_1 d hd
        obtain ⟨q, hm, _, hmap⟩ := (ih (n / d) hl hp h4d).1; exact ⟨q, hm, hmap⟩
    obtain ⟨f1b, hf1b_m, hf1b_map⟩ := exists_gaussianInt_prod (S := oddDivisorsMod n 3)
      (P := fun d ↦ phiHalfThree (n / d)) fun d hd ↦ by
        obtain ⟨hp, hl, h4d⟩ := hlt_3 d hd
        obtain ⟨q, hm, _, hmap⟩ := (ih (n / d) hl hp h4d).2; exact ⟨q, hm, hmap⟩
    obtain ⟨f3a, hf3a_m, hf3a_map⟩ := exists_gaussianInt_prod (S := (oddDivisorsMod n 1).erase 1)
      (P := fun d ↦ phiHalfThree (n / d)) fun d hd ↦ by
        obtain ⟨hp, hl, h4d⟩ := hlt_1 d hd
        obtain ⟨q, hm, _, hmap⟩ := (ih (n / d) hl hp h4d).2; exact ⟨q, hm, hmap⟩
    obtain ⟨f3b, hf3b_m, hf3b_map⟩ := exists_gaussianInt_prod (S := oddDivisorsMod n 3)
      (P := fun d ↦ phiHalfOne (n / d)) fun d hd ↦ by
        obtain ⟨hp, hl, h4d⟩ := hlt_3 d hd
        obtain ⟨q, hm, _, hmap⟩ := (ih (n / d) hl hp h4d).1; exact ⟨q, hm, hmap⟩
    have hiZ : gaussianIntHom ⟨0, 1⟩ = Complex.I := by
      rw [gaussianIntHom_def]; simp [GaussianInt.toComplex_def]
    constructor
    · have hfac := X_pow_div_four_sub_I_eq_prod hn h4
      rw [← Finset.mul_prod_erase _ _ h1_mem, Nat.div_one, mul_assoc] at hfac
      obtain ⟨q, hqm, hqdeg, hqmap⟩ := lift_by_monic_div (phiHalfOne_monic n) (hf1a_m.mul hf1b_m)
        (gZ := Polynomial.X ^ (n / 4) - Polynomial.C (⟨0, 1⟩ : GaussianInt)) (by
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hiZ,
            Polynomial.map_mul, hf1a_map, hf1b_map, hfac])
      exact ⟨q, hqm, hqdeg.trans (natDegree_phiHalfOne hn h4), hqmap⟩
    · have hfac := X_pow_div_four_add_I_eq_prod hn h4
      rw [← Finset.mul_prod_erase _ _ h1_mem, Nat.div_one, mul_assoc] at hfac
      obtain ⟨q, hqm, hqdeg, hqmap⟩ := lift_by_monic_div (phiHalfThree_monic n) (hf3a_m.mul hf3b_m)
        (gZ := Polynomial.X ^ (n / 4) + Polynomial.C (⟨0, 1⟩ : GaussianInt)) (by
          rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hiZ,
            Polynomial.map_mul, hf3a_map, hf3b_map, hfac])
      exact ⟨q, hqm, hqdeg.trans (natDegree_phiHalfThree hn h4), hqmap⟩

/-- When `0 < n` and `4 ∣ n`, `\Phi_n^1(x)` lifts to a monic polynomial in `\mathbb{Z}[i][x]` of
degree `\varphi(n) / 2`. -/
theorem exists_gaussianInt_poly_phiHalfOne {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ p : GaussianInt[X], p.Monic ∧ p.natDegree = n.totient / 2 ∧
      p.map gaussianIntHom = phiHalfOne n :=
  (exists_gaussianInt_phiHalf_both n hn h4).1

/-- When `0 < n` and `4 ∣ n`, `\Phi_n^3(x)` lifts to a monic polynomial in `\mathbb{Z}[i][x]` of
degree `\varphi(n) / 2`. -/
theorem exists_gaussianInt_poly_phiHalfThree {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ p : GaussianInt[X], p.Monic ∧ p.natDegree = n.totient / 2 ∧
      p.map gaussianIntHom = phiHalfThree n :=
  (exists_gaussianInt_phiHalf_both n hn h4).2

/-- The lifted half-cyclotomic polynomial `\Phi_n^1(x) ∈ \mathbb{Q}(i)[x]` (equal to `1` when
`n = 0` or `4 ∤ n`). -/
noncomputable def phiHalfOneQ (n : ℕ) : gaussianRat[X] :=
  if h : 0 < n ∧ 4 ∣ n then
    (exists_gaussianInt_poly_phiHalfOne h.1 h.2).choose.map gaussianIntToRat
  else 1

theorem phiHalfOneQ_def (n : ℕ) :
    phiHalfOneQ n =
      if h : 0 < n ∧ 4 ∣ n then
        (exists_gaussianInt_poly_phiHalfOne h.1 h.2).choose.map gaussianIntToRat
      else 1 := by
  unfold phiHalfOneQ; rfl

/-- The lifted half-cyclotomic polynomial `\Phi_n^3(x) ∈ \mathbb{Q}(i)[x]` (equal to `1` when
`n = 0` or `4 ∤ n`). -/
noncomputable def phiHalfThreeQ (n : ℕ) : gaussianRat[X] :=
  if h : 0 < n ∧ 4 ∣ n then
    (exists_gaussianInt_poly_phiHalfThree h.1 h.2).choose.map gaussianIntToRat
  else 1

theorem phiHalfThreeQ_def (n : ℕ) :
    phiHalfThreeQ n =
      if h : 0 < n ∧ 4 ∣ n then
        (exists_gaussianInt_poly_phiHalfThree h.1 h.2).choose.map gaussianIntToRat
      else 1 := by
  unfold phiHalfThreeQ; rfl

private lemma comp_gaussianIntToRat :
    (gaussianRat.val : gaussianRat →+* ℂ).comp gaussianIntToRat = gaussianIntHom :=
  RingHom.ext fun z ↦ val_gaussianIntToRat z

/-- Mapping `phiHalfOneQ n` from `\mathbb{Q}(i)[x]` to `ℂ[x]` recovers `phiHalfOne n`. -/
theorem map_phiHalfOneQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (phiHalfOneQ n).map gaussianRat.val = phiHalfOne n := by
  have hcond : 0 < n ∧ 4 ∣ n := ⟨hn, h4⟩
  rw [phiHalfOneQ_def, dite_eq_left_of_eq_true (eq_true hcond), Polynomial.map_map,
    comp_gaussianIntToRat]
  exact (exists_gaussianInt_poly_phiHalfOne hn h4).choose_spec.2.2

/-- Mapping `phiHalfThreeQ n` from `\mathbb{Q}(i)[x]` to `ℂ[x]` recovers `phiHalfThree n`. -/
theorem map_phiHalfThreeQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (phiHalfThreeQ n).map gaussianRat.val = phiHalfThree n := by
  have hcond : 0 < n ∧ 4 ∣ n := ⟨hn, h4⟩
  rw [phiHalfThreeQ_def, dite_eq_left_of_eq_true (eq_true hcond), Polynomial.map_map,
    comp_gaussianIntToRat]
  exact (exists_gaussianInt_poly_phiHalfThree hn h4).choose_spec.2.2

/-- When `0 < n` and `4 ∣ n`, `phiHalfOneQ n` is monic. -/
theorem monic_phiHalfOneQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) : (phiHalfOneQ n).Monic := by
  have hcond : 0 < n ∧ 4 ∣ n := ⟨hn, h4⟩
  rw [phiHalfOneQ_def, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (exists_gaussianInt_poly_phiHalfOne hn h4).choose_spec.1.map gaussianIntToRat

/-- When `0 < n` and `4 ∣ n`, `phiHalfThreeQ n` is monic. -/
theorem monic_phiHalfThreeQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) : (phiHalfThreeQ n).Monic := by
  have hcond : 0 < n ∧ 4 ∣ n := ⟨hn, h4⟩
  rw [phiHalfThreeQ_def, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (exists_gaussianInt_poly_phiHalfThree hn h4).choose_spec.1.map gaussianIntToRat

/-- When `0 < n` and `4 ∣ n`, `phiHalfOneQ n` has degree `\varphi(n) / 2`. -/
theorem natDegree_phiHalfOneQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (phiHalfOneQ n).natDegree = n.totient / 2 := by
  have hinj : Function.Injective (gaussianRat.val : gaussianRat →+* ℂ) := Subtype.val_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, map_phiHalfOneQ hn h4,
    natDegree_phiHalfOne hn h4]

/-- When `0 < n` and `4 ∣ n`, `phiHalfThreeQ n` has degree `\varphi(n) / 2`. -/
theorem natDegree_phiHalfThreeQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    (phiHalfThreeQ n).natDegree = n.totient / 2 := by
  have hinj : Function.Injective (gaussianRat.val : gaussianRat →+* ℂ) := Subtype.val_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, map_phiHalfThreeQ hn h4,
    natDegree_phiHalfThree hn h4]

/-- Evaluating `phiHalfOneQ n` in `ℂ` agrees with evaluating `phiHalfOne n`. -/
theorem aeval_phiHalfOneQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (z : ℂ) :
    Polynomial.aeval z (phiHalfOneQ n) = (phiHalfOne n).eval z := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact congrArg (Polynomial.eval z) (map_phiHalfOneQ hn h4)

/-- Evaluating `phiHalfThreeQ n` in `ℂ` agrees with evaluating `phiHalfThree n`. -/
theorem aeval_phiHalfThreeQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (z : ℂ) :
    Polynomial.aeval z (phiHalfThreeQ n) = (phiHalfThree n).eval z := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact congrArg (Polynomial.eval z) (map_phiHalfThreeQ hn h4)

end GaussianIntLifts

/-! ### 5. Odd-Divisor Totient Identities and Power-of-Two Specialization -/

section TotientAndTwoPow

/-- For `0 < n` with `4 ∣ n`, `n / 2 = ∑_{d ∈ D_n} \varphi(n / d)`. -/
theorem sum_oddDivisors_totient_of_four_dvd {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    n / 2 = ∑ d ∈ oddDivisors n, (n / d).totient := by
  have hdeg := congrArg Polynomial.natDegree (X_pow_div_four_sub_I_eq_prod hn h4)
  have hm1 : (∏ d ∈ oddDivisorsMod n 1, phiHalfOne (n / d)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ phiHalfOne_monic _
  have hm3 : (∏ d ∈ oddDivisorsMod n 3, phiHalfThree (n / d)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ phiHalfThree_monic _
  rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul hm1.ne_zero hm3.ne_zero,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ phiHalfOne_monic _,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ phiHalfThree_monic _] at hdeg
  have hsum1 : ∑ d ∈ oddDivisorsMod n 1, (phiHalfOne (n / d)).natDegree =
      ∑ d ∈ oddDivisorsMod n 1, (n / d).totient / 2 := Finset.sum_congr rfl fun d hd ↦ by
    have hm := mem_oddDivisorsMod.mp hd
    exact natDegree_phiHalfOne (Nat.div_pos (Nat.le_of_dvd hn hm.1) (Nat.pos_of_dvd_of_pos hm.1 hn))
      (four_dvd_div_of_odd_dvd h4 hm.1 (Nat.odd_iff.mpr (by omega)))
  have hsum3 : ∑ d ∈ oddDivisorsMod n 3, (phiHalfThree (n / d)).natDegree =
      ∑ d ∈ oddDivisorsMod n 3, (n / d).totient / 2 := Finset.sum_congr rfl fun d hd ↦ by
    have hm := mem_oddDivisorsMod.mp hd
    exact natDegree_phiHalfThree
      (Nat.div_pos (Nat.le_of_dvd hn hm.1) (Nat.pos_of_dvd_of_pos hm.1 hn))
      (four_dvd_div_of_odd_dvd h4 hm.1 (Nat.odd_iff.mpr (by omega)))
  rw [hsum1, hsum3, ← Finset.sum_union (disjoint_oddDivisorsMod_one_three n),
    ← oddDivisors_eq_union] at hdeg
  have hmul2 : 2 * (n / 4) = ∑ d ∈ oddDivisors n, (n / d).totient := by
    rw [hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hm := mem_oddDivisors.mp hd
    have h4d : 4 ∣ n / d := four_dvd_div_of_odd_dvd h4 hm.1 hm.2.2
    have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hm.1) (Nat.pos_of_dvd_of_pos hm.1 hn)
    exact Nat.mul_div_cancel' (Nat.totient_even (by omega)).two_dvd
  omega

/-- For any positive even integer `n`, `n / 2 = ∑_{d ∈ D_n} \varphi(n / d)`. -/
theorem sum_oddDivisors_totient_of_even {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    n / 2 = ∑ d ∈ oddDivisors n, (n / d).totient := by
  have h4_2n : 4 ∣ 2 * n := by obtain ⟨m, rfl⟩ := h2; exact ⟨m, by ring⟩
  have hodd_eq : oddDivisors (2 * n) = oddDivisors n := by
    ext d
    simp only [mem_oddDivisors]
    exact ⟨fun ⟨hd, _, hodd⟩ ↦ ⟨(coprime_two_of_odd hodd).symm.dvd_of_dvd_mul_left hd, hn.ne',
      hodd⟩, fun ⟨hd, _, hodd⟩ ↦ ⟨dvd_mul_of_dvd_right hd 2, by omega, hodd⟩⟩
  have hcor := sum_oddDivisors_totient_of_four_dvd (by omega : 0 < 2 * n) h4_2n
  rw [hodd_eq] at hcor
  have hsum :
      ∑ d ∈ oddDivisors n, (2 * n / d).totient = 2 * ∑ d ∈ oddDivisors n, (n / d).totient := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hm := mem_oddDivisors.mp hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hm.1
    have h2_nd : Even (n / d) :=
      even_iff_two_dvd.mpr ((coprime_two_of_odd hm.2.2).dvd_of_dvd_mul_left (by rwa [hmul]))
    rw [Nat.mul_div_assoc 2 hm.1, Nat.totient_two_mul_of_even h2_nd]
  rw [hsum] at hcor
  omega

private lemma oddDivisorsMod_two_pow_one {k : ℕ} : oddDivisorsMod (2 ^ k) 1 = {1} := by
  ext d
  simp only [mem_oddDivisorsMod, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _, hmod⟩
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    cases j with
    | zero => rfl
    | succ j => have : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j); omega
  · rintro rfl
    exact ⟨one_dvd _, pow_ne_zero k (by decide), by decide⟩

private lemma oddDivisorsMod_two_pow_three {k : ℕ} : oddDivisorsMod (2 ^ k) 3 = ∅ := by
  ext d
  simp only [mem_oddDivisorsMod, Finset.notMem_empty, iff_false, not_and]
  intro hd _ hmod
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases j with
  | zero => omega
  | succ j => have : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j); omega

/-- For `k ≥ 2`, `\Phi_{2^k}^1(x) = x ^ (2 ^ k / 4) - i` (repaired sign relative to the source). -/
theorem phiHalfOne_two_pow {k : ℕ} (hk : 2 ≤ k) :
    phiHalfOne (2 ^ k) = Polynomial.X ^ (2 ^ k / 4) - Polynomial.C Complex.I := by
  have hpos : 0 < 2 ^ k := pow_pos (by decide) k
  have h4 : 4 ∣ 2 ^ k := by simpa [show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_dvd_pow 2 hk
  have h := X_pow_div_four_sub_I_eq_prod hpos h4
  rw [oddDivisorsMod_two_pow_one, oddDivisorsMod_two_pow_three] at h
  simpa using h.symm

/-- For `k ≥ 2`, `\Phi_{2^k}^3(x) = x ^ (2 ^ k / 4) + i` (repaired sign relative to the source). -/
theorem phiHalfThree_two_pow {k : ℕ} (hk : 2 ≤ k) :
    phiHalfThree (2 ^ k) = Polynomial.X ^ (2 ^ k / 4) + Polynomial.C Complex.I := by
  have hpos : 0 < 2 ^ k := pow_pos (by decide) k
  have h4 : 4 ∣ 2 ^ k := by simpa [show (2 : ℕ) ^ 2 = 4 by decide] using Nat.pow_dvd_pow 2 hk
  have h := X_pow_div_four_add_I_eq_prod hpos h4
  rw [oddDivisorsMod_two_pow_one, oddDivisorsMod_two_pow_three] at h
  simpa using h.symm

/-- Counterexample refuting the swapped signs `\Phi_{2^k}^1(x) = x^{2^k/4} + i` and
`\Phi_{2^k}^3(x) = x^{2^k/4} - i` printed in the source corollary for `n = 2^k` (`k ≥ 2`),
witnessed at `k = 2` (`n = 4`). -/
theorem not_source_corollary_two_pow_signs :
    ¬ (∀ k : ℕ, 2 ≤ k →
      phiHalfOne (2 ^ k) = Polynomial.X ^ (2 ^ k / 4) + Polynomial.C Complex.I ∧
      phiHalfThree (2 ^ k) = Polynomial.X ^ (2 ^ k / 4) - Polynomial.C Complex.I) := by
  intro h
  have heq := congrArg (Polynomial.eval 0)
    ((phiHalfOne_two_pow (k := 2) le_rfl).symm.trans (h 2 le_rfl).1)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    show (2 : ℕ) ^ 2 / 4 = 1 by decide, pow_one, zero_sub, zero_add] at heq
  have him := congrArg Complex.im heq
  simp at him
  norm_num at him

end TotientAndTwoPow

/-! ### 6. Irreducibility over $\mathbb{Q}(i)$ and Root-Transfer Corollaries -/

section IrreducibilityOverGaussianRat

private lemma adjoin_primRoot_pow_eq_adjoin_primRoot {n a : ℕ} (hn : 0 < n) (hcop : a.Coprime n) :
    IntermediateField.adjoin gaussianRat ({primRoot n ^ a} : Set ℂ) =
      IntermediateField.adjoin gaussianRat ({primRoot n} : Set ℂ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hprim_a : IsPrimitiveRoot (primRoot n ^ a) n :=
    (isPrimitiveRoot_primRoot hn.ne').pow_of_coprime a hcop
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact pow_mem (IntermediateField.subset_adjoin gaussianRat _ (Set.mem_singleton _)) a
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    set F : IntermediateField gaussianRat ℂ :=
      IntermediateField.adjoin gaussianRat ({primRoot n ^ a} : Set ℂ)
    obtain ⟨b, _, hb⟩ := hprim_a.eq_pow_of_pow_eq_one (primRoot_pow_self hn)
    have hmem : (primRoot n ^ a) ^ b ∈ F :=
      pow_mem (IntermediateField.subset_adjoin gaussianRat _ (Set.mem_singleton _)) b
    rwa [hb] at hmem

private lemma minpoly_gaussianRat_primRoot_pow_natDegree {n a : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hcop : a.Coprime n) :
    (minpoly gaussianRat (primRoot n ^ a)).natDegree = n.totient / 2 := by
  have hint : IsIntegral gaussianRat (primRoot n ^ a) :=
    (((isPrimitiveRoot_primRoot hn.ne').pow_of_coprime a hcop).isIntegral hn).tower_top
  rw [← IntermediateField.adjoin.finrank hint, adjoin_primRoot_pow_eq_adjoin_primRoot hn hcop,
    finrank_adjoin_primRoot_over_gaussianRat_of_four_dvd hn h4]

/-- When `0 < n` and `4 ∣ n`, `phiHalfOneQ n` is the minimal polynomial over `\mathbb{Q}(i)` of
`w_n^a` for every `a ∈ G_n^1(1)`. -/
theorem minpoly_gaussianRat_primRoot_eq_phiHalfOneQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) {a : ℕ}
    (ha : a ∈ gSetMod n 1 1) :
    minpoly gaussianRat (primRoot n ^ a) = phiHalfOneQ n := by
  have hcop : a.Coprime n := (mem_gSetMod.mp ha).2.2.1
  have hint : IsIntegral gaussianRat (primRoot n ^ a) :=
    (((isPrimitiveRoot_primRoot hn.ne').pow_of_coprime a hcop).isIntegral hn).tower_top
  have hroot : Polynomial.aeval (primRoot n ^ a) (phiHalfOneQ n) = 0 := by
    rw [aeval_phiHalfOneQ hn h4, eval_phiHalfOne_eq_zero_of_mem ha]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_phiHalfOneQ hn h4) (minpoly.dvd gaussianRat _ hroot)
    (by rw [natDegree_phiHalfOneQ hn h4,
      minpoly_gaussianRat_primRoot_pow_natDegree hn h4 hcop])).symm

/-- When `0 < n` and `4 ∣ n`, `phiHalfThreeQ n` is the minimal polynomial over `\mathbb{Q}(i)` of
`w_n^a` for every `a ∈ G_n^3(1)`. -/
theorem minpoly_gaussianRat_primRoot_eq_phiHalfThreeQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) {a : ℕ}
    (ha : a ∈ gSetMod n 1 3) :
    minpoly gaussianRat (primRoot n ^ a) = phiHalfThreeQ n := by
  have hcop : a.Coprime n := (mem_gSetMod.mp ha).2.2.1
  have hint : IsIntegral gaussianRat (primRoot n ^ a) :=
    (((isPrimitiveRoot_primRoot hn.ne').pow_of_coprime a hcop).isIntegral hn).tower_top
  have hroot : Polynomial.aeval (primRoot n ^ a) (phiHalfThreeQ n) = 0 := by
    rw [aeval_phiHalfThreeQ hn h4, eval_phiHalfThree_eq_zero_of_mem ha]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_phiHalfThreeQ hn h4) (minpoly.dvd gaussianRat _ hroot)
    (by rw [natDegree_phiHalfThreeQ hn h4,
      minpoly_gaussianRat_primRoot_pow_natDegree hn h4 hcop])).symm

/-- When `0 < n` and `4 ∣ n`, `phiHalfOneQ n` is irreducible in `\mathbb{Q}(i)[x]`. -/
theorem irreducible_phiHalfOneQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    Irreducible (phiHalfOneQ n) := by
  have h1_mem : 1 ∈ gSetMod n 1 1 :=
    mem_gSetMod.mpr ⟨by decide, by omega, Nat.gcd_one_left n, by decide⟩
  rw [← minpoly_gaussianRat_primRoot_eq_phiHalfOneQ hn h4 h1_mem]
  exact minpoly.irreducible
    (((isPrimitiveRoot_primRoot hn.ne').pow_of_coprime 1 (Nat.coprime_one_left n)).isIntegral
      hn).tower_top

/-- When `0 < n` and `4 ∣ n`, `phiHalfThreeQ n` is irreducible in `\mathbb{Q}(i)[x]`. -/
theorem irreducible_phiHalfThreeQ {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    Irreducible (phiHalfThreeQ n) := by
  have hcop : (n - 1).Coprime n := by
    rw [show n = (n - 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hn1_mem : n - 1 ∈ gSetMod n 1 3 :=
    mem_gSetMod.mpr ⟨by omega, by omega, hcop, by simp only [Nat.div_one]; omega⟩
  rw [← minpoly_gaussianRat_primRoot_eq_phiHalfThreeQ hn h4 hn1_mem]
  exact minpoly.irreducible
    (((isPrimitiveRoot_primRoot hn.ne').pow_of_coprime (n - 1) hcop).isIntegral hn).tower_top

/-- Root-transfer across `G_n^1(d)` for polynomials over `\mathbb{Q}(i)`: if `4 * d ∣ n` and
`p ∈ \mathbb{Q}(i)[x]` vanishes at `w_n^s` for some `s ∈ G_n^1(d)`, then `p` vanishes at `w_n^t`
for all `t ∈ G_n^1(d)`. -/
theorem aeval_eq_zero_of_mem_gSetMod_one {n d s t : ℕ} (h4d : 4 * d ∣ n) {p : gaussianRat[X]}
    (hs : s ∈ gSetMod n d 1) (ht : t ∈ gSetMod n d 1)
    (hp : Polynomial.aeval (primRoot n ^ s) p = 0) :
    Polynomial.aeval (primRoot n ^ t) p = 0 := by
  have hn : 0 < n := lt_trans (mem_gSetMod.mp hs).1 (mem_gSetMod.mp hs).2.1
  obtain ⟨g, hg⟩ := h4d
  have hd0 : 0 < d := by
    by_contra h0; have : d = 0 := by omega
    subst this; simp at hg; omega
  have hdn : d ∣ n := ⟨4 * g, by linarith⟩
  have hnd_eq : n / d = 4 * g := by
    rw [hg, show 4 * d * g = d * (4 * g) by ring, Nat.mul_div_cancel_left _ hd0]
  have hg0 : 0 < g := by
    by_contra h0; have : g = 0 := by omega
    subst this; simp at hg; omega
  have hnd_pos : 0 < n / d := by omega
  have h4_nd : 4 ∣ n / d := ⟨g, hnd_eq⟩
  rw [gSetMod_eq_image_mul hdn hd0, Finset.mem_image] at hs ht
  obtain ⟨s', hs', rfl⟩ := hs
  obtain ⟨t', ht', rfl⟩ := ht
  rw [pow_mul, primRoot_pow_mul_div hn hdn] at hp ⊢
  obtain ⟨q, rfl⟩ : phiHalfOneQ (n / d) ∣ p := by
    rw [← minpoly_gaussianRat_primRoot_eq_phiHalfOneQ hnd_pos h4_nd hs']
    exact minpoly.dvd gaussianRat _ hp
  rw [map_mul, aeval_phiHalfOneQ hnd_pos h4_nd, eval_phiHalfOne_eq_zero_of_mem ht', zero_mul]

/-- Root-transfer across `G_n(d)` for polynomials over `\mathbb{Q}(i)` when `4 * d ∤ n`: if `d ∣ n`,
`d < n`, `¬ 4 * d ∣ n`, and `p ∈ \mathbb{Q}(i)[x]` vanishes at `w_n^r` for some `r ∈ G_n(d)`, then
`p` vanishes at `w_n^s` for all `s ∈ G_n(d)`. -/
theorem aeval_eq_zero_of_mem_gSet_not_four_dvd {n d r s : ℕ} (hd : d ∣ n) (hd_lt : d < n)
    (hnot4 : ¬ 4 * d ∣ n) {p : gaussianRat[X]} (hr : r ∈ gSet n d) (hs : s ∈ gSet n d)
    (hp : Polynomial.aeval (primRoot n ^ r) p = 0) :
    Polynomial.aeval (primRoot n ^ s) p = 0 := by
  have hn : 0 < n := by omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hnd_pos : 0 < n / d := Nat.div_pos hd_lt.le hd0
  have hnot4_nd : ¬ 4 ∣ n / d := fun ⟨g, hg⟩ ↦ hnot4 ⟨g, by
    have hmul := Nat.mul_div_cancel' hd; rw [← hmul, hg]; ring⟩
  rw [gSet_eq_image_mul hd hd0, Finset.mem_image] at hr hs
  obtain ⟨r', hr', rfl⟩ := hr
  obtain ⟨s', hs', rfl⟩ := hs
  rw [pow_mul, primRoot_pow_mul_div hn hd] at hp ⊢
  have hprim_r : IsPrimitiveRoot (primRoot (n / d) ^ r') (n / d) :=
    (isPrimitiveRoot_primRoot hnd_pos.ne').pow_of_coprime r' (mem_gSet.mp hr').2.2
  have hprim_s : IsPrimitiveRoot (primRoot (n / d) ^ s') (n / d) :=
    (isPrimitiveRoot_primRoot hnd_pos.ne').pow_of_coprime s' (mem_gSet.mp hs').2.2
  have : NeZero ((n / d : ℕ) : gaussianRat) := ⟨Nat.cast_ne_zero.mpr hnd_pos.ne'⟩
  have hmin : Polynomial.cyclotomic (n / d) gaussianRat =
      minpoly gaussianRat (primRoot (n / d) ^ r') :=
    hprim_r.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic_irreducible_gaussianRat_of_not_four_dvd hnd_pos hnot4_nd)
  obtain ⟨q, rfl⟩ : Polynomial.cyclotomic (n / d) gaussianRat ∣ p := by
    rw [hmin]; exact minpoly.dvd gaussianRat _ hp
  rw [map_mul, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  have hroot : (Polynomial.cyclotomic (n / d) ℂ).eval (primRoot (n / d) ^ s') = 0 :=
    hprim_s.isRoot_cyclotomic hnd_pos
  rw [hroot, zero_mul]

end IrreducibilityOverGaussianRat

end Papers.arxiv_2106_01261

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.Equivalence

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Particular Characters, Genus, and Characteristic Numbers (`arXiv:2103.17036v1`)

Sections 1.4–1.5 of Celis and Almeida: primitivity invariance, Thm. 1.8,
Obs. 7–8, Thms. 1.9–1.11, Ex. 1.7–1.10, `SameGenus`, Props. 1–4, Obs. 9–10 and 12 (via
`legendreSym`, Hensel lifting, and CRT over `(gaussDet f).natAbs.factorization`), and `(20,10,27)`.

## Main declarations

* Primitivity invariance and Thm. 1.8: `isGaussPrimitive_of_isContainedIn`,
  `isGaussPrimitive_iff_of_isEquiv`, `gaussPrimitive_eval_identity`, `prime_char_dichotomy`.
* Characters & `SameGenus`: `hasPrimeCharRp_or_hasPrimeCharNp`, `mod4_char_of_four_dvd`,
  `mod8_char_of_eight_dvd`, `mod4_char_of_mod_four_eq_three`, `mod8_pair_char_of_mod_eight_eq_two`,
  `mod8_pair_char_of_mod_eight_eq_six`, `SameGenus.refl`/`.symm`/`.trans`, `sameGenus_of_isEquiv`.
* Characteristic numbers & Prop. 1–4: `dvd_gaussDet_of_scaledFormIsQuadResMod`,
  `hasPrimeCharRp_iff_isQuadRes_of_scaledFormIsQuadResMod`, `scaledFormIsQuadResMod_of_prime_pow`,
  `scaledFormIsQuadResMod_of_isCharacteristicNumber`, `isCharacteristicNumber_of_modEq`.

## Source correspondence

* `main.tex` (`arXiv:2103.17036v1`), lines 639–889.

## Source notes

* Thm. 1.8 (`657`): `mm'`/`hg'` for `mm_1`/`hg_1`; Prop. 2 (`772`): omits `μ ≥ 1`;
  Obs. 10 (`810`): `(ab, c)` for `(a, b, c)`, needs `m ∣ D`, primitivity, `μ ≥ 3`;
  Prop. 4 (`830-854`): mixes `p_1^α..` with `p_i^{k_i}`, `p_3^{k_s}`, `v_s'`, needs `D ≠ 0`.
-/

public section

namespace Papers.arxiv_2103_17036

open TauCeti TauCeti.BinaryQuadraticForm

/-! ### Private symmetries and arithmetic helpers -/

private def swapForm (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  gaussForm f.c (gaussB f) f.a
private lemma swapForm_isGaussForm (f : BinaryQuadraticForm ℤ) : IsGaussForm (swapForm f) :=
  isGaussForm_gaussForm f.c (gaussB f) f.a
private lemma swapForm_a (f : BinaryQuadraticForm ℤ) : (swapForm f).a = f.c := by
  rw [swapForm, gaussForm_a]
private lemma swapForm_gaussDet (f : BinaryQuadraticForm ℤ) :
    gaussDet (swapForm f) = gaussDet f := by
  rw [gaussDet_def, gaussDet_def, swapForm, gaussForm_a, gaussB_gaussForm, gaussForm_c]; ring

private lemma exists_eval_swapForm_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (m : ℤ) : (∃ x y : ℤ, (swapForm f).eval x y = m) ↔ (∃ x y : ℤ, f.eval x y = m) := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf; have hgb : gaussB f = b := by simp [gaussB_def, hb]
  have hev (x y : ℤ) : (swapForm f).eval x y = f.eval y x := by
    rw [swapForm, gaussForm_eval, eval_def, hb, hgb]; ring
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨y, x, hev x y ▸ h⟩, fun ⟨x, y, h⟩ ↦ ⟨y, x, (hev y x).symm ▸ h⟩⟩

private lemma hasPrimeCharRp_swapForm_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (p : ℕ) : HasPrimeCharRp (swapForm f) p ↔ HasPrimeCharRp f p := by
  simp only [hasPrimeCharRp_iff, exists_eval_swapForm_iff hf]
private lemma hasMod4Char_swapForm_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (r : ℤ) : HasMod4Char (swapForm f) r ↔ HasMod4Char f r := by
  simp only [hasMod4Char_iff, exists_eval_swapForm_iff hf]
private lemma hasMod8Char_swapForm_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (r : ℤ) : HasMod8Char (swapForm f) r ↔ HasMod8Char f r := by
  simp only [hasMod8Char_iff, exists_eval_swapForm_iff hf]

private lemma formIsQuadResMod_smul_swapForm_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (M m : ℤ) : FormIsQuadResMod (M • swapForm f) m ↔ FormIsQuadResMod (M • f) m := by
  rw [formIsQuadResMod_iff, formIsQuadResMod_iff]
  refine and_congr
    (iff_of_true (isGaussForm_smul M (swapForm_isGaussForm f)) (isGaussForm_smul M hf)) ?_
  rw [smul_a', smul_a', smul_c', smul_c',
    gaussB_smul M (swapForm_isGaussForm f), gaussB_smul M hf, swapForm]
  simp only [gaussForm_a, gaussB_gaussForm, gaussForm_c]
  exact ⟨fun ⟨g, h, hg, hgh, hh⟩ ↦ ⟨h, g, hh, by rwa [mul_comm], hg⟩,
    fun ⟨g, h, hg, hgh, hh⟩ ↦ ⟨h, g, hh, by rwa [mul_comm], hg⟩⟩

private lemma isQuadRes_prime_iff_isSquare {p : ℕ} (hp : p.Prime) (a : ℤ) :
    IsQuadRes (p : ℤ) a ↔ IsSquare (a : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩; rw [isQuadRes_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [← (ZMod.intCast_eq_intCast_iff _ a p).2 hx, Int.cast_pow, sq]⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.val, (ZMod.intCast_eq_intCast_iff _ a p).1
      (by push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr])⟩⟩

private lemma isQuadRes_prime_iff_legendreSym {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : IsQuadRes (p : ℤ) a ↔ legendreSym p a = 1 :=
  (isQuadRes_prime_iff_isSquare Fact.out a).trans
    (legendreSym.eq_one_iff p fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)).symm

private lemma isQuadRes_mul_prime_iff {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) :
    IsQuadRes (p : ℤ) (a * b) ↔ (IsQuadRes (p : ℤ) a ↔ IsQuadRes (p : ℤ) b) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isQuadRes_prime_iff_legendreSym (fun hd ↦ (Int.Prime.dvd_mul' hp hd).elim ha hb),
    isQuadRes_prime_iff_legendreSym ha, isQuadRes_prime_iff_legendreSym hb, legendreSym.mul]
  have h1 : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have h2 : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  rcases legendreSym.eq_one_or_neg_one p h1 with r1 | r1 <;>
    rcases legendreSym.eq_one_or_neg_one p h2 with r2 | r2 <;> simp [r1, r2]

private lemma odd_sq_mod8 {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (2 * (m + m) + 1) ^ 2 = 8 * (2 * m ^ 2 + m) + 1 by ring]; omega
  · rw [show (2 * (2 * m + 1) + 1) ^ 2 = 8 * (2 * m ^ 2 + 3 * m + 1) + 1 by ring]; omega

private lemma odd_mod8 {x : ℤ} (hx : Odd x) :
    x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by obtain ⟨k, rfl⟩ := hx; omega

private lemma odd_of_sq_modEq {x A m : ℤ} (hm : (2 : ℤ) ∣ m) (hA : Odd A)
    (hx : x ^ 2 ≡ A [ZMOD m]) : Odd x := Int.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ by
  have hx2 : (2 : ℤ) ∣ x ^ 2 := ⟨2 * k ^ 2, by rw [hk]; ring⟩
  exact (Int.not_even_iff_odd.mpr hA)
    (even_iff_two_dvd.mpr (by simpa using dvd_add (dvd_trans hm (Int.modEq_iff_dvd.mp hx)) hx2))

private lemma not_dvd_of_isCoprime_prime {M : ℤ} {p : ℕ} (hp : p.Prime)
    (hcop : IsCoprime M (p : ℤ)) : ¬ (p : ℤ) ∣ M := fun hd ↦ by
  have hnc := Int.isCoprime_iff_nat_coprime.mp hcop; rw [Int.natAbs_natCast] at hnc
  exact hp.not_dvd_one (hnc ▸ Nat.dvd_gcd (Int.natCast_dvd.mp (by simpa using hd)) dvd_rfl)

private lemma mod_eq_of_mul_sq_modEq {m m₁ d : ℤ} (hsq : m₁ ^ 2 ≡ 1 [ZMOD d])
    (hprod : m * m₁ ≡ 1 [ZMOD d]) : m % d = m₁ % d := by
  have h1 : m * 1 ≡ m * m₁ ^ 2 [ZMOD d] := hsq.symm.mul_left m
  have h2 : m * m₁ ^ 2 ≡ 1 * m₁ [ZMOD d] := by rw [sq, ← mul_assoc]; exact hprod.mul_right m₁
  exact (by simpa using h1.trans h2 : m ≡ m₁ [ZMOD d])

/-! ### Section 1.4: Primitivity and particular characters -/

/-- If `f` contains `f'` and `f'` is Gauss-primitive, then `f` is Gauss-primitive. -/
theorem isGaussPrimitive_of_isContainedIn {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (h : IsContainedIn f' f) (hprim : IsGaussPrimitive f') : IsGaussPrimitive f := by
  obtain ⟨M, rfl⟩ := isContainedIn_iff.mp h; rw [isGaussPrimitive_iff] at hprim ⊢
  refine ⟨hf, ?_⟩
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf; have hgb : gaussB f = b := by simp [gaussB_def, hb]
  let d : ℕ := Int.gcd f.a (Int.gcd b f.c)
  have hdbc : (d : ℤ) ∣ Int.gcd b f.c := Int.gcd_dvd_right f.a ↑(Int.gcd b f.c)
  obtain ⟨ka, hka⟩ : (d : ℤ) ∣ f.a := Int.gcd_dvd_left f.a ↑(Int.gcd b f.c)
  obtain ⟨kb, hkb⟩ := hdbc.trans (Int.gcd_dvd_left b f.c)
  obtain ⟨kc, hkc⟩ := hdbc.trans (Int.gcd_dvd_right b f.c)
  have hda : (d : ℤ) ∣ (substForm M f).a :=
    ⟨ka * M 0 0 ^ 2 + 2 * kb * M 0 0 * M 1 0 + kc * M 1 0 ^ 2,
      by rw [substForm_a, hb, hka, hkb, hkc]; ring⟩
  have hdb : (d : ℤ) ∣ gaussB (substForm M f) := by
    refine ⟨ka * M 0 0 * M 0 1 + kb * (M 0 0 * M 1 1 + M 0 1 * M 1 0) + kc * M 1 0 * M 1 1, ?_⟩
    have h2 : (substForm M f).b = 2 * ((d : ℤ) * (ka * M 0 0 * M 0 1 +
        kb * (M 0 0 * M 1 1 + M 0 1 * M 1 0) + kc * M 1 0 * M 1 1)) := by
      rw [substForm_b, hb, hka, hkb, hkc]; ring
    rw [gaussB_def, h2, Int.mul_ediv_cancel_left _ (by decide)]
  have hdc : (d : ℤ) ∣ (substForm M f).c :=
    ⟨ka * M 0 1 ^ 2 + 2 * kb * M 0 1 * M 1 1 + kc * M 1 1 ^ 2,
      by rw [substForm_c, hb, hka, hkb, hkc]; ring⟩
  rw [hgb]; exact Nat.dvd_one.mp (hprim.2 ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hda)
    (Nat.dvd_gcd (Int.natCast_dvd.mp hdb) (Int.natCast_dvd.mp hdc)))

/-- Equivalent Gauss forms have the same Gauss primitivity (`main.tex:641-643`). -/
theorem isGaussPrimitive_iff_of_isEquiv {f f' : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (heq : IsEquiv f f') : IsGaussPrimitive f ↔ IsGaussPrimitive f' := by
  obtain ⟨h1, h2⟩ := isEquiv_iff.mp heq; obtain ⟨M, rfl⟩ := isContainedIn_iff.mp h1
  exact ⟨isGaussPrimitive_of_isContainedIn (isGaussForm_substForm M hf) h2,
    isGaussPrimitive_of_isContainedIn hf (isContainedIn_iff.mpr ⟨M, rfl⟩)⟩

/-- Unimodular substitution preserves Gauss primitivity (`M.det ^ 2 = 1`). -/
theorem isGaussPrimitive_substForm_iff {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ^ 2 = 1) :
    IsGaussPrimitive (substForm M f) ↔ IsGaussPrimitive f :=
  isGaussPrimitive_iff_of_isEquiv (isGaussForm_substForm M hf) (isEquiv_iff.mpr
    ⟨isContainedIn_iff.mpr ⟨M.det • M.adjugate, by rw [substForm_mul, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, ← sq, hdet, one_smul, substForm_one]⟩,
      isContainedIn_iff.mpr ⟨M, rfl⟩⟩)

/-- Section 1.4 Theorem 1.8 identity (`main.tex:657`). -/
theorem gaussPrimitive_eval_identity {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (g h g₁ h₁ : ℤ) : f.eval g h * f.eval g₁ h₁ =
      (f.a * g * g₁ + gaussB f * (g * h₁ + h * g₁) + f.c * h * h₁) ^ 2 -
        gaussDet f * (g * h₁ - h * g₁) ^ 2 := by
  obtain ⟨b, hb⟩ := isGaussForm_iff.mp hf; have hgb : gaussB f = b := by simp [gaussB_def, hb]
  rw [eval_def, eval_def, hb, gaussDet_def, hgb]; ring

/-- The product of two values represented by `f` is a quadratic residue modulo `gaussDet f`. -/
theorem mul_isQuadRes_det_of_eval {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {g h g₁ h₁ m m₁ : ℤ} (hm : f.eval g h = m) (hm₁ : f.eval g₁ h₁ = m₁) :
    IsQuadRes (gaussDet f) (m * m₁) := by
  refine isQuadRes_iff.mpr ⟨f.a * g * g₁ + gaussB f * (g * h₁ + h * g₁) + f.c * h * h₁, ?_⟩
  have hid := gaussPrimitive_eval_identity hf g h g₁ h₁; rw [hm, hm₁] at hid
  exact Int.modEq_iff_dvd.mpr ⟨-(g * h₁ - h * g₁) ^ 2, by linear_combination hid⟩

/-- The product of two values represented by `f` is a quadratic residue modulo any `d ∣ D`. -/
theorem mul_isQuadRes_of_dvd_det {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) {d : ℤ}
    (hd : d ∣ gaussDet f) {g h g₁ h₁ m m₁ : ℤ} (hm : f.eval g h = m) (hm₁ : f.eval g₁ h₁ = m₁) :
    IsQuadRes d (m * m₁) :=
  let ⟨x, hx⟩ := isQuadRes_iff.mp (mul_isQuadRes_det_of_eval hf hm hm₁)
  isQuadRes_iff.mpr ⟨x, hx.of_dvd hd⟩

/-- Section 1.4 Theorem 1.8 (`main.tex:646-659`). -/
theorem prime_char_dichotomy {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) {p : ℕ}
    (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) {m m₁ : ℤ} (hm : ∃ g h : ℤ, f.eval g h = m)
    (hm₁ : ∃ g₁ h₁ : ℤ, f.eval g₁ h₁ = m₁) (hpm : ¬ (p : ℤ) ∣ m) (hpm₁ : ¬ (p : ℤ) ∣ m₁) :
    IsQuadRes p m ↔ IsQuadRes p m₁ := by
  obtain ⟨g, h, rfl⟩ := hm; obtain ⟨g₁, h₁, rfl⟩ := hm₁
  exact (isQuadRes_mul_prime_iff hp hpm hpm₁).mp (mul_isQuadRes_of_dvd_det hf hdvd rfl rfl)

/-- Every Gauss form with `p ∣ gaussDet f` has character `Rp` or `Np` (`main.tex:646-659`). -/
theorem hasPrimeCharRp_or_hasPrimeCharNp {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) :
    HasPrimeCharRp f p ∨ HasPrimeCharNp f p := by
  by_cases hRp : HasPrimeCharRp f p
  · exact Or.inl hRp
  · right; rw [hasPrimeCharRp_iff] at hRp; push Not at hRp
    obtain ⟨m₁, hm₁, hpm₁, _⟩ := hRp; rw [hasPrimeCharNp_iff]
    exact fun m hm hpm ↦ by rwa [prime_char_dichotomy hf hp hdvd hm hm₁ hpm hpm₁]

/-- Section 1.4 Observation 8 (`main.tex:708-711`): `p ∤ f.a ∨ p ∤ f.c`. -/
theorem not_dvd_a_or_not_dvd_c_of_prime_dvd_det {f : BinaryQuadraticForm ℤ}
    (hprim : IsGaussPrimitive f) {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) :
    ¬ (p : ℤ) ∣ f.a ∨ ¬ (p : ℤ) ∣ f.c := by
  by_contra h; push Not at h
  have hb := Int.Prime.dvd_pow' hp
    (by simpa [gaussDet_def f] using dvd_add hdvd (dvd_mul_of_dvd_left h.1 f.c))
  have hgcd : p ∣ Int.gcd f.a (Int.gcd (gaussB f) f.c) := Nat.dvd_gcd
    (Int.natCast_dvd.mp h.1) (Nat.dvd_gcd (Int.natCast_dvd.mp hb) (Int.natCast_dvd.mp h.2))
  exact hp.ne_one (Nat.dvd_one.mp ((isGaussPrimitive_iff.mp hprim).2 ▸ hgcd))

/-- Characters `Rp` and `Np` are mutually exclusive for primitive Gauss forms when `p ∣ D`. -/
theorem not_hasPrimeCharRp_and_hasPrimeCharNp {f : BinaryQuadraticForm ℤ}
    (hprim : IsGaussPrimitive f) {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) :
    ¬ (HasPrimeCharRp f p ∧ HasPrimeCharNp f p) := fun ⟨hRp, hNp⟩ ↦
  (not_dvd_a_or_not_dvd_c_of_prime_dvd_det hprim hp hdvd).elim
    (fun h ↦ (hasPrimeCharNp_iff.mp hNp) f.a ⟨1, 0, eval_one_zero f⟩ h
      ((hasPrimeCharRp_iff.mp hRp) f.a ⟨1, 0, eval_one_zero f⟩ h))
    (fun h ↦ (hasPrimeCharNp_iff.mp hNp) f.c ⟨0, 1, eval_zero_one f⟩ h
      ((hasPrimeCharRp_iff.mp hRp) f.c ⟨0, 1, eval_zero_one f⟩ h))

/-- Characterization of `HasPrimeCharNp` as the negation of `HasPrimeCharRp` when `p ∣ D`. -/
theorem hasPrimeCharNp_iff_not_hasPrimeCharRp {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hprim : IsGaussPrimitive f) {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) :
    HasPrimeCharNp f p ↔ ¬ HasPrimeCharRp f p :=
  ⟨fun hNp hRp ↦ not_hasPrimeCharRp_and_hasPrimeCharNp hprim hp hdvd ⟨hRp, hNp⟩,
   fun hnRp ↦ (hasPrimeCharRp_or_hasPrimeCharNp hf hp hdvd).resolve_left hnRp⟩

/-- For primitive Gauss forms, `Odd f.a ∨ Odd f.c` when `4 ∣ D`, `D % 4 = 3`, or `D % 8 ∈ {2,6}`. -/
theorem odd_a_or_odd_c_of_det_mod {f : BinaryQuadraticForm ℤ}
    (hprim : IsGaussPrimitive f)
    (hdet : 4 ∣ gaussDet f ∨ gaussDet f % 4 = 3 ∨ gaussDet f % 8 = 2 ∨ gaussDet f % 8 = 6) :
    Odd f.a ∨ Odd f.c := by
  rcases hdet.elim (fun h4 ↦ Or.inl (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4))
    (fun h ↦ h.elim Or.inr fun _ ↦ Or.inl ⟨gaussDet f / 2, by omega⟩) with h2 | _
  · exact (not_dvd_a_or_not_dvd_c_of_prime_dvd_det hprim Nat.prime_two h2).imp
      (fun ha ↦ Int.not_even_iff_odd.mp fun he ↦ ha (even_iff_two_dvd.mp he))
      (fun hc ↦ Int.not_even_iff_odd.mp fun he ↦ hc (even_iff_two_dvd.mp he))
  · by_contra h; push Not at h
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
    have hdet' : gaussDet f = (gaussB f) ^ 2 - 4 * (k * l) := by rw [gaussDet_def, hk, hl]; ring
    rcases Int.even_or_odd (gaussB f) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show (gaussB f) ^ 2 = 4 * m ^ 2 by rw [hm]; ring] at hdet'; omega
    · rw [show (gaussB f) ^ 2 = 4 * (m * (m + 1)) + 1 by rw [hm]; ring] at hdet'; omega

private lemma eval_mod_eq_of_dvd {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) {d : ℤ}
    (hd2 : (2 : ℤ) ∣ d) (hd8 : d ∣ 8) (hd : d ∣ gaussDet f) {m m₁ : ℤ}
    (hm : ∃ x y, f.eval x y = m) (hm₁ : ∃ x y, f.eval x y = m₁) (ho : Odd m) (ho₁ : Odd m₁) :
    m % d = m₁ % d := by
  obtain ⟨g, h, rfl⟩ := hm; obtain ⟨g₁, h₁, rfl⟩ := hm₁
  obtain ⟨x, hx⟩ := isQuadRes_iff.mp (mul_isQuadRes_of_dvd_det hf hd rfl rfl)
  have hx1 : x ^ 2 ≡ 1 [ZMOD d] :=
    Int.ModEq.of_dvd hd8 (odd_sq_mod8 (odd_of_sq_modEq hd2 (ho.mul ho₁) hx))
  exact mod_eq_of_mul_sq_modEq (Int.ModEq.of_dvd hd8 (odd_sq_mod8 ho₁)) (hx.symm.trans hx1)

private lemma mod4_char_of_pair {f : BinaryQuadraticForm ℤ}
    (hpair : ∀ m m₁ : ℤ, (∃ x y : ℤ, f.eval x y = m) → (∃ x y : ℤ, f.eval x y = m₁) →
      Odd m → Odd m₁ → m % 4 = m₁ % 4) : HasMod4Char f 1 ∨ HasMod4Char f 3 := by
  by_cases h1 : HasMod4Char f 1
  · exact Or.inl h1
  · right; rw [hasMod4Char_iff] at h1 ⊢; push Not at h1
    obtain ⟨m₁, hm₁, ho₁, _⟩ := h1; intro m hm ho
    have := hpair m m₁ hm hm₁ ho ho₁; obtain ⟨_, _⟩ := ho₁; omega

/-- Section 1.4 Observation 7, part 1 (`main.tex:665`): `4 ∣ D` mod-`4` dichotomy. -/
theorem mod4_char_of_four_dvd {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdvd : 4 ∣ gaussDet f) : HasMod4Char f 1 ∨ HasMod4Char f 3 :=
  mod4_char_of_pair fun _ _ hm hm₁ ho ho₁ ↦
    eval_mod_eq_of_dvd hf (by decide) (by decide) hdvd hm hm₁ ho ho₁

/-- For primitive Gauss forms with `4 ∣ D` or `D % 4 = 3`, `1, 4` and `3, 4` are exclusive. -/
theorem not_hasMod4Char_one_and_three {f : BinaryQuadraticForm ℤ}
    (hprim : IsGaussPrimitive f) (hdet : 4 ∣ gaussDet f ∨ gaussDet f % 4 = 3) :
    ¬ (HasMod4Char f 1 ∧ HasMod4Char f 3) := fun ⟨h1, h3⟩ ↦ by
  rcases odd_a_or_odd_c_of_det_mod hprim (by tauto) with ha | hc
  · have := (hasMod4Char_iff.mp h1) f.a ⟨1, 0, eval_one_zero f⟩ ha
    have := (hasMod4Char_iff.mp h3) f.a ⟨1, 0, eval_one_zero f⟩ ha; omega
  · have := (hasMod4Char_iff.mp h1) f.c ⟨0, 1, eval_zero_one f⟩ hc
    have := (hasMod4Char_iff.mp h3) f.c ⟨0, 1, eval_zero_one f⟩ hc; omega

/-- Section 1.4 Observation 7, part 2 (`main.tex:667`): `8 ∣ D` mod-`8` character. -/
theorem mod8_char_of_eight_dvd {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdvd : 8 ∣ gaussDet f) :
    HasMod8Char f 1 ∨ HasMod8Char f 3 ∨ HasMod8Char f 5 ∨ HasMod8Char f 7 := by
  by_cases hrep : ∃ m₁ : ℤ, (∃ x y : ℤ, f.eval x y = m₁) ∧ Odd m₁
  · obtain ⟨m₁, hm₁, ho₁⟩ := hrep
    have hc (r : ℤ) (hr : m₁ % 8 = r % 8) : HasMod8Char f r := hasMod8Char_iff.mpr fun m hm ho ↦
      (eval_mod_eq_of_dvd hf (by decide) (by decide) hdvd hm hm₁ ho ho₁).trans hr
    rcases odd_mod8 ho₁ with h | h | h | h <;> first
      | exact Or.inl (hc 1 (by omega)) | exact Or.inr (Or.inl (hc 3 (by omega)))
      | exact Or.inr (Or.inr (Or.inl (hc 5 (by omega))))
      | exact Or.inr (Or.inr (Or.inr (hc 7 (by omega))))
  · exact Or.inl (hasMod8Char_iff.mpr fun m hm ho ↦ (hrep ⟨m, hm, ho⟩).elim)

/-- Section 1.4 Theorem 1.9 (`main.tex:671-677`): `D ≡ 3 [ZMOD 4]` mod-`4` dichotomy. -/
theorem mod4_char_of_mod_four_eq_three {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hD : gaussDet f % 4 = 3) : HasMod4Char f 1 ∨ HasMod4Char f 3 := by
  refine mod4_char_of_pair ?_; rintro _ _ ⟨g, h, rfl⟩ ⟨g₁, h₁, rfl⟩ hm hm₁
  let p := f.a * g * g₁ + gaussB f * (g * h₁ + h * g₁) + f.c * h * h₁; let q := g * h₁ - h * g₁
  have hid := gaussPrimitive_eval_identity hf g h g₁ h₁
  have sq4 (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hz
    · left; rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]; omega
    · right; have := odd_sq_mod8 hz; omega
  have hodd : (p ^ 2 - gaussDet f * q ^ 2) % 2 = 1 := by
    rw [← hid]; obtain ⟨_, hx⟩ := hm.mul hm₁; omega
  have hrem : (p ^ 2 - gaussDet f * q ^ 2) % 4 =
      (p ^ 2 % 4 - gaussDet f % 4 * (q ^ 2 % 4) % 4) % 4 := by rw [Int.sub_emod, Int.mul_emod]
  rw [hD] at hrem
  refine mod_eq_of_mul_sq_modEq (Int.ModEq.of_dvd (by decide : (4 : ℤ) ∣ 8) (odd_sq_mod8 hm₁)) ?_
  rw [Int.ModEq, hid]; change (p ^ 2 - gaussDet f * q ^ 2) % 4 = 1 % 4
  rcases sq4 p with hp2 | hp2 <;> rcases sq4 q with hq2 | hq2 <;>
    (rw [hp2, hq2] at hrem; norm_num at hrem; omega)

private lemma mod8_pair_char_of_even_det {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hDe : (2 : ℤ) ∣ gaussDet f) {a b c d r : ℤ} (hr : (1 - gaussDet f) % 8 = r)
    (hpart : ∀ m : ℤ, Odd m →
      ((m % 8 = a % 8 ∨ m % 8 = b % 8) ↔ ¬ (m % 8 = c % 8 ∨ m % 8 = d % 8)))
    (hstep : ∀ x y : ℤ, Odd x → Odd y → ((x * y) % 8 = 1 ∨ (x * y) % 8 = r) →
      (x % 8 = a % 8 ∨ x % 8 = b % 8 ↔ y % 8 = a % 8 ∨ y % 8 = b % 8)) :
    HasMod8PairChar f a b ∨ HasMod8PairChar f c d := by
  by_cases hab : HasMod8PairChar f a b
  · exact Or.inl hab
  · right; rw [hasMod8PairChar_iff] at hab ⊢; push Not at hab
    obtain ⟨m₁, ⟨g₁, h₁, rfl⟩, ho₁, hne⟩ := hab; rintro m ⟨g, h, rfl⟩ ho
    let p := f.a * g * g₁ + gaussB f * (g * h₁ + h * g₁) + f.c * h * h₁; let q := g * h₁ - h * g₁
    have hid := gaussPrimitive_eval_identity hf g h g₁ h₁; obtain ⟨d', hd⟩ := hDe
    have hpo : Odd (p ^ 2 - gaussDet f * q ^ 2) := by rw [← hid]; exact ho.mul ho₁
    have hp2 : p ^ 2 % 8 = 1 := odd_sq_mod8 (Int.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦
      (Int.not_even_iff_odd.mpr hpo) ⟨2 * k ^ 2 - d' * q ^ 2, by rw [hk, hd]; ring⟩)
    have hprod : (f.eval g h * f.eval g₁ h₁) % 8 = 1 ∨ (f.eval g h * f.eval g₁ h₁) % 8 = r := by
      rw [hid]; rcases Int.even_or_odd q with ⟨k, hk⟩ | hq_odd
      · left; rw [show p ^ 2 - gaussDet f * q ^ 2 = p ^ 2 - 8 * (d' * k ^ 2) by rw [hd, hk]; ring,
          Int.sub_emod, hp2]; norm_num
      · right; have hq2 := odd_sq_mod8 hq_odd
        rw [← hr, Int.sub_emod, Int.mul_emod, hp2, hq2, mul_one]; simp [Int.sub_emod]
    exact Classical.byContradiction fun hc ↦
      ((hstep _ _ ho ho₁ hprod).mp ((hpart _ ho).mpr hc)).elim hne.1 hne.2

/-- Section 1.4 Theorem 1.10 (`main.tex:683-685`): `D ≡ 2 [ZMOD 8]` character dichotomy. -/
theorem mod8_pair_char_of_mod_eight_eq_two {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hD : gaussDet f % 8 = 2) : HasMod8PairChar f 1 7 ∨ HasMod8PairChar f 3 5 := by
  refine mod8_pair_char_of_even_det hf ⟨gaussDet f / 2, by omega⟩ (r := 7) (by omega)
    (fun _ ⟨_, _⟩ ↦ by omega) fun x y hx hy hprod ↦ ?_
  have hm := Int.mul_emod x y 8
  rcases odd_mod8 hx with a1 | a1 | a1 | a1 <;> rcases odd_mod8 hy with b1 | b1 | b1 | b1 <;>
    (rw [a1, b1] at hm; norm_num at hm; omega)

/-- Section 1.4 Theorem 1.11 (`main.tex:692-694`): `D ≡ 6 [ZMOD 8]` character dichotomy. -/
theorem mod8_pair_char_of_mod_eight_eq_six {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hD : gaussDet f % 8 = 6) : HasMod8PairChar f 1 3 ∨ HasMod8PairChar f 5 7 := by
  refine mod8_pair_char_of_even_det hf ⟨gaussDet f / 2, by omega⟩ (r := 3) (by omega)
    (fun _ ⟨_, _⟩ ↦ by omega) fun x y hx hy hprod ↦ ?_
  have hm := Int.mul_emod x y 8
  rcases odd_mod8 hx with a1 | a1 | a1 | a1 <;> rcases odd_mod8 hy with b1 | b1 | b1 | b1 <;>
    (rw [a1, b1] at hm; norm_num at hm; omega)

/-- Determining `HasPrimeCharRp f p` from `f.a` when `p ∤ f.a` (`main.tex:709-711`). -/
theorem hasPrimeCharRp_iff_of_not_dvd_a {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) (ha : ¬ (p : ℤ) ∣ f.a) :
    HasPrimeCharRp f p ↔ IsQuadRes p f.a := by
  rw [hasPrimeCharRp_iff]
  exact ⟨fun hRp ↦ hRp f.a ⟨1, 0, eval_one_zero f⟩ ha, fun hqr _ hm hpm ↦
    (prime_char_dichotomy hf hp hdvd hm ⟨1, 0, eval_one_zero f⟩ hpm ha).mpr hqr⟩

/-- Determining `HasPrimeCharRp f p` from `f.c` when `p ∤ f.c` (`main.tex:709-711`). -/
theorem hasPrimeCharRp_iff_of_not_dvd_c {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ gaussDet f) (hc : ¬ (p : ℤ) ∣ f.c) :
    HasPrimeCharRp f p ↔ IsQuadRes p f.c :=
  (hasPrimeCharRp_swapForm_iff hf p).symm.trans (by
    rw [← swapForm_a f]; exact hasPrimeCharRp_iff_of_not_dvd_a (swapForm_isGaussForm f) hp
      (by rwa [swapForm_gaussDet]) (by rwa [swapForm_a]))

/-- Determining `HasMod4Char f r` from an odd leading coefficient `f.a` (`main.tex:712`). -/
theorem hasMod4Char_iff_of_odd_a {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : 4 ∣ gaussDet f ∨ gaussDet f % 4 = 3) (ha : Odd f.a) (r : ℤ) :
    HasMod4Char f r ↔ f.a % 4 = r % 4 := by
  refine ⟨fun h ↦ (hasMod4Char_iff.mp h) f.a ⟨1, 0, eval_one_zero f⟩ ha, fun hmod ↦ ?_⟩
  rw [hasMod4Char_iff]; intro m hm ho
  rcases hdet.elim (mod4_char_of_four_dvd hf) (mod4_char_of_mod_four_eq_three hf) with h | h <;>
    (have := (hasMod4Char_iff.mp h) f.a ⟨1, 0, eval_one_zero f⟩ ha
     have := (hasMod4Char_iff.mp h) m hm ho; omega)

/-- Determining `HasMod4Char f r` from an odd last coefficient `f.c` (`main.tex:712`). -/
theorem hasMod4Char_iff_of_odd_c {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : 4 ∣ gaussDet f ∨ gaussDet f % 4 = 3) (hc : Odd f.c) (r : ℤ) :
    HasMod4Char f r ↔ f.c % 4 = r % 4 :=
  (hasMod4Char_swapForm_iff hf r).symm.trans (by
    rw [← swapForm_a f]; exact hasMod4Char_iff_of_odd_a (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) (by rwa [swapForm_a]) r)

/-- Determining `HasMod8Char f r` from an odd leading coefficient `f.a` (`main.tex:712`). -/
theorem hasMod8Char_iff_of_odd_a {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : 8 ∣ gaussDet f) (ha : Odd f.a) (r : ℤ) : HasMod8Char f r ↔ f.a % 8 = r % 8 := by
  refine ⟨fun h ↦ (hasMod8Char_iff.mp h) f.a ⟨1, 0, eval_one_zero f⟩ ha, fun hmod ↦ ?_⟩
  rw [hasMod8Char_iff]; intro m hm ho
  rcases mod8_char_of_eight_dvd hf hdet with h | h | h | h <;>
    (have := (hasMod8Char_iff.mp h) f.a ⟨1, 0, eval_one_zero f⟩ ha
     have := (hasMod8Char_iff.mp h) m hm ho; omega)

/-- Determining `HasMod8Char f r` from an odd last coefficient `f.c` (`main.tex:712`). -/
theorem hasMod8Char_iff_of_odd_c {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdet : 8 ∣ gaussDet f) (hc : Odd f.c) (r : ℤ) : HasMod8Char f r ↔ f.c % 8 = r % 8 :=
  (hasMod8Char_swapForm_iff hf r).symm.trans (by
    rw [← swapForm_a f]; exact hasMod8Char_iff_of_odd_a (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) (by rwa [swapForm_a]) r)

/-- Section 1.4 Example 1.7 (`main.tex:679-681`): `(10, 3, 17)` has character `1, 4`. -/
theorem ex_1_7 : HasMod4Char (gaussForm 10 3 17) 1 := by
  rw [hasMod4Char_iff_of_odd_c (isGaussForm_gaussForm 10 3 17)
    (Or.inr (by norm_num [gaussDet_gaussForm])) ⟨8, by norm_num⟩]; norm_num

/-- Section 1.4 Example 1.8 (`main.tex:687-689`): `(3, 1, 5)` has character `3 & 5, 8`. -/
theorem ex_1_8 : HasMod8PairChar (gaussForm 3 1 5) 3 5 :=
  (mod8_pair_char_of_mod_eight_eq_two (isGaussForm_gaussForm 3 1 5)
    (by norm_num [gaussDet_gaussForm])).resolve_left fun h17 ↦ by
      have h3 := (hasMod8PairChar_iff.mp h17) 3 ⟨1, 0, by simp⟩ ⟨1, by norm_num⟩; norm_num at h3

/-- Section 1.4 Example 1.9 (`main.tex:723-734`): `(10, 3, 17)` characters. -/
theorem ex_1_9 : HasPrimeCharNp (gaussForm 10 3 17) 7 ∧
    HasPrimeCharNp (gaussForm 10 3 17) 23 ∧ HasMod4Char (gaussForm 10 3 17) 1 := by
  have hf := isGaussForm_gaussForm 10 3 17
  have hprim : IsGaussPrimitive (gaussForm 10 3 17) :=
    isGaussPrimitive_iff.mpr ⟨hf, by rw [gaussForm_a, gaussB_gaussForm, gaussForm_c]; decide⟩
  refine ⟨?_, ?_, ex_1_7⟩ <;>
    [rw [hasPrimeCharNp_iff_not_hasPrimeCharRp hf hprim (by decide) ⟨-23, by norm_num⟩,
        hasPrimeCharRp_iff_of_not_dvd_a hf (by decide) ⟨-23, by norm_num⟩ (by norm_num),
        isQuadRes_prime_iff_isSquare (by decide), gaussForm_a];
     rw [hasPrimeCharNp_iff_not_hasPrimeCharRp hf hprim (by decide) ⟨-7, by norm_num⟩,
        hasPrimeCharRp_iff_of_not_dvd_a hf (by decide) ⟨-7, by norm_num⟩ (by norm_num),
        isQuadRes_prime_iff_isSquare (by decide), gaussForm_a]] <;> decide

/-- Reflexivity of `SameGenus` for primitive Gauss forms of nonzero determinant. -/
theorem SameGenus.refl {f : BinaryQuadraticForm ℤ} (hdet : gaussDet f ≠ 0)
    (hprim : IsGaussPrimitive f) : SameGenus f f :=
  sameGenus_iff.mpr ⟨hprim.isGaussForm, hprim.isGaussForm, rfl, hdet, hprim, hprim,
    fun _ _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- Symmetry of `SameGenus`. -/
theorem SameGenus.symm {f₁ f₂ : BinaryQuadraticForm ℤ} (h : SameGenus f₁ f₂) : SameGenus f₂ f₁ := by
  rcases sameGenus_iff.mp h with ⟨hf1, hf2, hd, hne, hp1, hp2, hpr, hm4, hm8, hm82, hm86⟩
  exact sameGenus_iff.mpr ⟨hf2, hf1, hd.symm, hd ▸ hne, hp2, hp1,
    fun p hp hp2 h' ↦ (hpr p hp hp2 (hd ▸ h')).symm, fun h' ↦ (hm4 (hd ▸ h')).symm,
    fun h' r hr ↦ (hm8 (hd ▸ h') r hr).symm, fun h' ↦ (hm82 (hd ▸ h')).symm,
    fun h' ↦ (hm86 (hd ▸ h')).symm⟩

/-- Transitivity of `SameGenus`. -/
theorem SameGenus.trans {f₁ f₂ f₃ : BinaryQuadraticForm ℤ} (h₁ : SameGenus f₁ f₂)
    (h₂ : SameGenus f₂ f₃) : SameGenus f₁ f₃ := by
  rcases sameGenus_iff.mp h₁ with ⟨hf1, _, hd12, hne1, hp1, _, hp_12, m4_12, m8_12, m82_12, m86_12⟩
  rcases sameGenus_iff.mp h₂ with ⟨_, hf3, hd23, _, _, hp3, hp_23, m4_23, m8_23, m82_23, m86_23⟩
  exact sameGenus_iff.mpr ⟨hf1, hf3, hd12.trans hd23, hne1, hp1, hp3,
    fun p hp hp2 h ↦ (hp_12 p hp hp2 h).trans (hp_23 p hp hp2 (hd12 ▸ h)),
    fun h ↦ (m4_12 h).trans (m4_23 (hd12 ▸ h)),
    fun h r hr ↦ (m8_12 h r hr).trans (m8_23 (hd12 ▸ h) r hr),
    fun h ↦ (m82_12 h).trans (m82_23 (hd12 ▸ h)), fun h ↦ (m86_12 h).trans (m86_23 (hd12 ▸ h))⟩

/-- Equivalent primitive Gauss forms of nonzero determinant lie in the same genus. -/
theorem sameGenus_of_isEquiv {f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hdet : gaussDet f₁ ≠ 0) (hprim : IsGaussPrimitive f₁) (heq : IsEquiv f₁ f₂) :
    SameGenus f₁ f₂ := by
  have hev := exists_eval_eq_iff_of_isEquiv heq; rw [sameGenus_iff]
  have hf₂ : IsGaussForm f₂ := by
    obtain ⟨M, rfl⟩ := isContainedIn_iff.mp (isEquiv_iff.mp heq).1
    exact isGaussForm_substForm M hf₁
  refine ⟨hf₁, hf₂, gaussDet_eq_of_isEquiv hf₁ heq, hdet, hprim,
    (isGaussPrimitive_iff_of_isEquiv hf₁ heq).mp hprim, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intros; simp only [hasPrimeCharRp_iff, hasMod4Char_iff, hasMod8Char_iff,
      hasMod8PairChar_iff, hev])

/-- Negative witness showing `SameGenus` separates distinct genera of the same determinant
`-85`: `(1, 0, 85)` represents `1` (a quadratic residue mod `5`) whereas `(2, 1, 43)`
represents `2` (a quadratic nonresidue mod `5`). -/
theorem not_sameGenus_det_neg_85 :
    ¬ SameGenus (gaussForm 1 0 85) (gaussForm 2 1 43) := by
  intro h
  have hrp := (sameGenus_iff.mp h).2.2.2.2.2.2.1 5 (by decide) (by decide)
    ⟨-17, by norm_num [gaussDet_gaussForm]⟩
  have h1 : HasPrimeCharRp (gaussForm 1 0 85) 5 := by
    rw [hasPrimeCharRp_iff_of_not_dvd_a (isGaussForm_gaussForm 1 0 85) (by decide)
      ⟨-17, by norm_num [gaussDet_gaussForm]⟩ (by norm_num), isQuadRes_iff]
    exact ⟨1, by norm_num [Int.ModEq]⟩
  have h2 : IsQuadRes 5 2 := (hasPrimeCharRp_iff.mp (hrp.mp h1)) 2 ⟨1, 0, by simp⟩ (by decide)
  have hsq : IsSquare (2 : ZMod 5) :=
    (isQuadRes_prime_iff_isSquare (p := 5) (by decide) 2).mp h2
  exact (by decide : ¬ IsSquare (2 : ZMod 5)) hsq

/-! ### Section 1.5: Characteristic numbers and quadratic residuosity of forms -/

private lemma scaledFormIsQuadResMod_of_dvd {M : ℤ} {f : BinaryQuadraticForm ℤ} {d m : ℤ}
    (hd : d ∣ m) (hF : ScaledFormIsQuadResMod M f m) : ScaledFormIsQuadResMod M f d := by
  obtain ⟨hf, hcop, hform⟩ := scaledFormIsQuadResMod_iff.mp hF
  obtain ⟨hMf, g, h, hg, hgh, hh⟩ := formIsQuadResMod_iff.mp hform
  exact scaledFormIsQuadResMod_iff.mpr ⟨hf, hcop.of_isCoprime_of_dvd_right hd,
    formIsQuadResMod_iff.mpr ⟨hMf, g, h, hg.of_dvd hd, hgh.of_dvd hd, hh.of_dvd hd⟩⟩

/-- Section 1.5 Example 1.10 (`main.tex:757-761`): `(3, 1, 54)` is a quadratic residue mod `23`. -/
theorem ex_1_10 : FormIsQuadResMod (gaussForm 3 1 54) 23 :=
  formIsQuadResMod_iff.mpr ⟨isGaussForm_gaussForm 3 1 54, 7, 10, by norm_num [Int.ModEq],
    by norm_num [Int.ModEq], by norm_num [Int.ModEq]⟩

/-- Section 1.5 Proposition 1 (`main.tex:763-766`): `ScaledFormIsQuadResMod M f m → m ∣ D`. -/
theorem dvd_gaussDet_of_scaledFormIsQuadResMod {M m : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hscaled : ScaledFormIsQuadResMod M f m) : m ∣ gaussDet f := by
  obtain ⟨_, hcop, hform⟩ := scaledFormIsQuadResMod_iff.mp hscaled
  obtain ⟨_, g, h, hg, hgh, hh⟩ := formIsQuadResMod_iff.mp hform
  rw [smul_a', smul_eq_mul] at hg; rw [gaussB_smul M hf] at hgh; rw [smul_c', smul_eq_mul] at hh
  have hz : 0 ≡ M ^ 2 * gaussDet f [ZMOD m] := by
    rw [show (0 : ℤ) = (g * h) ^ 2 - g ^ 2 * h ^ 2 by ring,
      show M ^ 2 * gaussDet f = (M * gaussB f) ^ 2 - (M * f.a) * (M * f.c) by
        rw [gaussDet_def]; ring]
    exact (hgh.pow 2).sub (hg.mul hh)
  exact hcop.pow_left.symm.dvd_of_dvd_mul_left (by simpa using Int.modEq_iff_dvd.mp hz)

/-- Section 1.5 Proposition 2 (`main.tex:771-781`): `HasPrimeCharRp f p ↔ IsQuadRes p M`. -/
theorem hasPrimeCharRp_iff_isQuadRes_of_scaledFormIsQuadResMod {M : ℤ}
    {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hprim : IsGaussPrimitive f)
    {p μ : ℕ} (hp : p.Prime) (hμ : 1 ≤ μ)
    (hscaled : ScaledFormIsQuadResMod M f ((p : ℤ) ^ μ)) :
    HasPrimeCharRp f p ↔ IsQuadRes p M := by
  have hsp := scaledFormIsQuadResMod_of_dvd (dvd_pow_self (p : ℤ) (by omega)) hscaled
  have hdp := dvd_gaussDet_of_scaledFormIsQuadResMod hf hsp
  have aux (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (hdg : (p : ℤ) ∣ gaussDet g)
      (hform : FormIsQuadResMod (M • g) p) (ha : ¬ (p : ℤ) ∣ g.a) :
      HasPrimeCharRp g p ↔ IsQuadRes p M := by
    obtain ⟨_, x, _, hx, _, _⟩ := formIsQuadResMod_iff.mp hform; rw [smul_a', smul_eq_mul] at hx
    rw [hasPrimeCharRp_iff_of_not_dvd_a hg hp hdg ha, (isQuadRes_mul_prime_iff hp
      (not_dvd_of_isCoprime_prime hp (scaledFormIsQuadResMod_iff.mp hsp).2.1) ha).mp
        (isQuadRes_iff.mpr ⟨x, hx⟩)]
  rcases not_dvd_a_or_not_dvd_c_of_prime_dvd_det hprim hp hdp with ha | hc
  · exact aux f hf hdp (scaledFormIsQuadResMod_iff.mp hsp).2.2 ha
  · simpa [hasPrimeCharRp_swapForm_iff hf] using aux (swapForm f) (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) ((formIsQuadResMod_smul_swapForm_iff hf M p).mpr
        (scaledFormIsQuadResMod_iff.mp hsp).2.2) (by rwa [swapForm_a])

/-- Negative characterization in Proposition 2 (`main.tex:771-781`). -/
theorem hasPrimeCharNp_iff_not_isQuadRes_of_scaledFormIsQuadResMod {M : ℤ}
    {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f) (hprim : IsGaussPrimitive f)
    {p μ : ℕ} (hp : p.Prime) (hμ : 1 ≤ μ)
    (hscaled : ScaledFormIsQuadResMod M f ((p : ℤ) ^ μ)) :
    HasPrimeCharNp f p ↔ ¬ IsQuadRes p M := by
  have hdvd : (p : ℤ) ∣ gaussDet f :=
    dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (dvd_gaussDet_of_scaledFormIsQuadResMod hf hscaled)
  rw [hasPrimeCharNp_iff_not_hasPrimeCharRp hf hprim hp hdvd,
    hasPrimeCharRp_iff_isQuadRes_of_scaledFormIsQuadResMod hf hprim hp hμ hscaled]

/-- Section 1.5 Observation 9, part 1 (`main.tex:788`): mod-`4` character from `M • f` mod `4`. -/
theorem hasMod4Char_iff_of_scaledFormIsQuadResMod_four {M : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hprim : IsGaussPrimitive f)
    (hscaled : ScaledFormIsQuadResMod M f 4) (r : ℤ) : HasMod4Char f r ↔ M % 4 = r % 4 := by
  have hdvd := dvd_gaussDet_of_scaledFormIsQuadResMod hf hscaled
  have hM_odd := Int.isCoprime_two_right.mp
    ((scaledFormIsQuadResMod_iff.mp hscaled).2.1.of_isCoprime_of_dvd_right
      (by decide : (2 : ℤ) ∣ 4))
  have aux (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (hdg : 4 ∣ gaussDet g)
      (hform : FormIsQuadResMod (M • g) 4) (ha : Odd g.a) : HasMod4Char g r ↔ M % 4 = r % 4 := by
    obtain ⟨_, x, _, hx, _, _⟩ := formIsQuadResMod_iff.mp hform; rw [smul_a', smul_eq_mul] at hx
    have hsq1 : x ^ 2 ≡ 1 [ZMOD 4] :=
      Int.ModEq.of_dvd (by decide) (odd_sq_mod8 (odd_of_sq_modEq (by decide) (hM_odd.mul ha) hx))
    rw [hasMod4Char_iff_of_odd_a hg (Or.inl hdg) ha r,
      ← mod_eq_of_mul_sq_modEq (Int.ModEq.of_dvd (by decide) (odd_sq_mod8 ha)) (hx.symm.trans hsq1)]
  rcases odd_a_or_odd_c_of_det_mod hprim (Or.inl hdvd) with ha | hc
  · exact aux f hf hdvd (scaledFormIsQuadResMod_iff.mp hscaled).2.2 ha
  · simpa [hasMod4Char_swapForm_iff hf] using aux (swapForm f) (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) ((formIsQuadResMod_smul_swapForm_iff hf M 4).mpr
        (scaledFormIsQuadResMod_iff.mp hscaled).2.2) (by rwa [swapForm_a])

/-- Section 1.5 Observation 9, part 2 (`main.tex:790`): mod-`8` character from `M • f` mod `2^μ`. -/
theorem hasMod8Char_iff_of_scaledFormIsQuadResMod_pow_two {M : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hprim : IsGaussPrimitive f) {μ : ℕ} (hμ : 3 ≤ μ)
    (hscaled : ScaledFormIsQuadResMod M f ((2 : ℤ) ^ μ)) :
    ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char f r ↔ M % 8 = r := by
  have hs8 := scaledFormIsQuadResMod_of_dvd (d := 8)
    (by rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num]; exact pow_dvd_pow (2 : ℤ) hμ) hscaled
  have hdvd8 := dvd_gaussDet_of_scaledFormIsQuadResMod hf hs8
  have hM_odd := Int.isCoprime_two_right.mp
    ((scaledFormIsQuadResMod_iff.mp hs8).2.1.of_isCoprime_of_dvd_right (by decide : (2 : ℤ) ∣ 8))
  intro r hr
  have hr8 : r % 8 = r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have aux (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (h8 : 8 ∣ gaussDet g)
      (hform : FormIsQuadResMod (M • g) 8) (ha : Odd g.a) : HasMod8Char g r ↔ M % 8 = r := by
    obtain ⟨_, x, _, hx, _, _⟩ := formIsQuadResMod_iff.mp hform; rw [smul_a', smul_eq_mul] at hx
    have hsq1 : x ^ 2 ≡ 1 [ZMOD 8] := odd_sq_mod8 (odd_of_sq_modEq (by decide) (hM_odd.mul ha) hx)
    rw [hasMod8Char_iff_of_odd_a hg h8 ha r,
      ← mod_eq_of_mul_sq_modEq (odd_sq_mod8 ha) (hx.symm.trans hsq1), hr8]
  rcases odd_a_or_odd_c_of_det_mod hprim (Or.inl (dvd_trans (by decide) hdvd8)) with ha | hc
  · exact aux f hf hdvd8 (scaledFormIsQuadResMod_iff.mp hs8).2.2 ha
  · simpa [hasMod8Char_swapForm_iff hf] using aux (swapForm f) (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) ((formIsQuadResMod_smul_swapForm_iff hf M 8).mpr
        (scaledFormIsQuadResMod_iff.mp hs8).2.2) (by rwa [swapForm_a])

/-! ### Hensel lifting and Proposition 3 / Observation 10 -/

private lemma hensel_lift_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {A : ℤ}
    (hA : ¬ (p : ℤ) ∣ A) (hqr : IsQuadRes (p : ℤ) A) :
    ∀ k : ℕ, 1 ≤ k → IsQuadRes ((p : ℤ) ^ k) A := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => simpa using hqr
  | succ k hk ih =>
    obtain ⟨x, hx⟩ := isQuadRes_iff.mp ih
    obtain ⟨t, ht⟩ : (p : ℤ) ^ k ∣ x ^ 2 - A := Int.modEq_iff_dvd.mp hx.symm
    have hpx : ¬ (p : ℤ) ∣ x := fun hd ↦ hA (by
      have hd2 : (p : ℤ) ∣ x ^ 2 := dvd_pow hd two_ne_zero
      have hdk : (p : ℤ) ∣ (p : ℤ) ^ k * t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) t
      simpa [← ht] using dvd_sub hd2 hdk)
    have hp2x : ¬ (p : ℤ) ∣ 2 * x := fun hd ↦ (Int.Prime.dvd_mul' hp hd).elim
      (fun h2 ↦ (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd.mp h2) |>.elim hp.ne_one hp2)
      hpx
    obtain ⟨u, v, huv⟩ : IsCoprime (2 * x) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
      (by rw [Int.natAbs_natCast, Nat.coprime_comm, hp.coprime_iff_not_dvd]
          exact fun hd ↦ hp2x (Int.natCast_dvd.mpr hd))
    refine isQuadRes_iff.mpr ⟨x - u * t * (p : ℤ) ^ k, (Int.modEq_iff_dvd.mpr ?_).symm⟩
    rw [show (x - u * t * (p : ℤ) ^ k) ^ 2 - A =
        (p : ℤ) ^ (k + 1) * (t * v) + (p : ℤ) ^ (2 * k) * (u * t) ^ 2 by
      rw [pow_succ, mul_comm 2 k, pow_mul]; linear_combination ht - (p : ℤ) ^ k * t * huv]
    exact dvd_add ⟨t * v, rfl⟩
      (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) ((u * t) ^ 2))

private lemma hensel_lift_two_pow {A : ℤ} (hA : A % 8 = 1) :
    ∀ k : ℕ, 3 ≤ k → IsQuadRes ((2 : ℤ) ^ k) A := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => exact isQuadRes_iff.mpr ⟨1, by rw [Int.ModEq]; norm_num [hA]⟩
  | succ k hk ih =>
    obtain ⟨x, hx⟩ := isQuadRes_iff.mp ih
    obtain ⟨t, ht⟩ : (2 : ℤ) ^ k ∣ x ^ 2 - A := Int.modEq_iff_dvd.mp hx.symm
    obtain ⟨s, hs⟩ := odd_of_sq_modEq (by decide : (2 : ℤ) ∣ 8) ⟨A / 2, by omega⟩
      (hx.of_dvd (by rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num]; exact pow_dvd_pow (2 : ℤ) hk))
    refine isQuadRes_iff.mpr ⟨x + t * (2 : ℤ) ^ (k - 1), (Int.modEq_iff_dvd.mpr ?_).symm⟩
    have hk1 : 2 * (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [show (x + t * (2 : ℤ) ^ (k - 1)) ^ 2 - A =
        (2 : ℤ) ^ (k + 1) * (t * (s + 1)) + (2 : ℤ) ^ (2 * (k - 1)) * t ^ 2 by
      rw [show (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k by rw [pow_succ, mul_comm], ← hk1,
        show 2 * (k - 1) = (k - 1) * 2 by ring, pow_mul]
      linear_combination (by rw [ht, hk1] : x ^ 2 - A = 2 * (2 : ℤ) ^ (k - 1) * t) +
        2 * t * (2 : ℤ) ^ (k - 1) * hs]
    exact dvd_add ⟨t * (s + 1), rfl⟩
      (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) (t ^ 2))

private lemma formIsQuadResMod_smul_of_isQuadRes_a {M m : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hm : m ∣ gaussDet f) (hcop_a : IsCoprime f.a m)
    (hqr : IsQuadRes m (M * f.a)) : FormIsQuadResMod (M • f) m := by
  obtain ⟨g, hg⟩ := isQuadRes_iff.mp hqr; obtain ⟨inv_a, v, hbez⟩ := hcop_a
  have hinv : inv_a * f.a ≡ 1 [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -hbez⟩
  let h := inv_a * gaussB f * g
  have cancel_a {X Y : ℤ} (hXY : f.a * X ≡ f.a * Y [ZMOD m]) : X ≡ Y [ZMOD m] := by
    have hL : X ≡ inv_a * (f.a * X) [ZMOD m] := by simpa [mul_assoc] using (hinv.mul_right X).symm
    have hR : inv_a * (f.a * Y) ≡ Y [ZMOD m] := by simpa [mul_assoc] using hinv.mul_right Y
    exact hL.trans ((hXY.mul_left inv_a).trans hR)
  have hgh : g * h ≡ M * gaussB f [ZMOD m] := cancel_a (by
    rw [show f.a * (g * h) = (inv_a * f.a) * (gaussB f * g ^ 2) by dsimp only [h]; ring,
      show f.a * (M * gaussB f) = 1 * (gaussB f * (M * f.a)) by ring]
    exact hinv.mul (hg.mul_left _))
  have hdet_mod : (gaussB f) ^ 2 ≡ f.a * f.c [ZMOD m] := Int.modEq_iff_dvd.mpr
    (dvd_trans hm ⟨-1, by rw [gaussDet_def]; ring⟩)
  have ha_hh : f.a * h ^ 2 ≡ f.a * (M * f.c) [ZMOD m] := by
    have s1 : f.a * h ^ 2 ≡ M * (gaussB f) ^ 2 [ZMOD m] := by
      rw [show f.a * h ^ 2 = (inv_a * f.a) * (gaussB f * (g * h)) by dsimp only [h]; ring,
        show M * (gaussB f) ^ 2 = 1 * (gaussB f * (M * gaussB f)) by ring]
      exact hinv.mul (hgh.mul_left _)
    exact s1.trans (by rw [mul_left_comm]; exact hdet_mod.mul_left M)
  exact formIsQuadResMod_iff.mpr ⟨isGaussForm_smul M hf, g, h,
    by simpa [smul_a', smul_eq_mul] using hg, by simpa [gaussB_smul M hf] using hgh,
    by simpa [smul_c', smul_eq_mul] using cancel_a ha_hh⟩

/-- Section 1.5 Proposition 3 (`main.tex:795-808`): odd prime power `p^μ ∣ D`. -/
theorem scaledFormIsQuadResMod_of_prime_pow {M : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hprim : IsGaussPrimitive f) {p μ : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hμ : 1 ≤ μ) (hdvd : (p : ℤ) ^ μ ∣ gaussDet f)
    (hcop : IsCoprime M (p : ℤ)) (hchar : HasPrimeCharRp f p ↔ IsQuadRes p M) :
    ScaledFormIsQuadResMod M f ((p : ℤ) ^ μ) := by
  have hpM := not_dvd_of_isCoprime_prime hp hcop
  have aux (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (hdg : (p : ℤ) ^ μ ∣ gaussDet g)
      (hcg : HasPrimeCharRp g p ↔ IsQuadRes p M) (ha : ¬ (p : ℤ) ∣ g.a) :
      FormIsQuadResMod (M • g) ((p : ℤ) ^ μ) := by
    have hdp : (p : ℤ) ∣ gaussDet g := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdg
    have haM : IsQuadRes p g.a ↔ IsQuadRes p M := by
      rwa [← hasPrimeCharRp_iff_of_not_dvd_a hg hp hdp ha]
    have hMa : ¬ (p : ℤ) ∣ M * g.a := fun hd ↦ (Int.Prime.dvd_mul' hp hd).elim hpM ha
    have hcop_a : IsCoprime g.a ((p : ℤ) ^ μ) := IsCoprime.pow_right
      (Int.isCoprime_iff_nat_coprime.mpr (by
        rw [Int.natAbs_natCast, Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact fun hd ↦ ha (Int.natCast_dvd.mpr hd)))
    exact formIsQuadResMod_smul_of_isQuadRes_a hg hdg hcop_a
      (hensel_lift_odd_prime hp hp2 hMa ((isQuadRes_mul_prime_iff hp hpM ha).mpr haM.symm) μ hμ)
  refine scaledFormIsQuadResMod_iff.mpr ⟨hf, hcop.pow_right, ?_⟩
  rcases not_dvd_a_or_not_dvd_c_of_prime_dvd_det hprim hp
      (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd) with ha | hc
  · exact aux f hf hdvd hchar ha
  · exact (formIsQuadResMod_smul_swapForm_iff hf M _).mp (aux (swapForm f) (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) (by rwa [hasPrimeCharRp_swapForm_iff hf]) (by rwa [swapForm_a]))

/-- `2^1` case for Observation 10: `2 ∣ D → IsCoprime M 2 → ScaledFormIsQuadResMod M f 2`. -/
theorem scaledFormIsQuadResMod_two {M : ℤ} {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hdvd : 2 ∣ gaussDet f) (hcop : IsCoprime M 2) : ScaledFormIsQuadResMod M f 2 := by
  have hsq2 (x : ℤ) : x ^ 2 ≡ x [ZMOD 2] := Int.modEq_iff_dvd.mpr (by
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨-(2 * k ^ 2 - k), by ring⟩
    · exact ⟨-(2 * k ^ 2 + k), by ring⟩)
  refine scaledFormIsQuadResMod_iff.mpr ⟨hf, hcop, formIsQuadResMod_iff.mpr
    ⟨isGaussForm_smul M hf, f.a * M, f.c * M,
      by rw [smul_a', smul_eq_mul, mul_comm M]; exact hsq2 _, ?_,
      by rw [smul_c', smul_eq_mul, mul_comm M]; exact hsq2 _⟩⟩
  rw [gaussB_smul M hf]
  have hdet2 : f.a * f.c ≡ (gaussB f) ^ 2 [ZMOD 2] :=
    Int.modEq_iff_dvd.mpr (by rw [← gaussDet_def]; exact hdvd)
  have h1 : f.a * M * (f.c * M) ≡ (gaussB f) ^ 2 * M [ZMOD 2] := by
    rw [show f.a * M * (f.c * M) = f.a * f.c * M ^ 2 by ring]; exact hdet2.mul (hsq2 M)
  exact h1.trans (by rw [mul_comm]; exact (hsq2 (gaussB f)).mul_left M)

/-- Section 1.5 Observation 10, mod-`4` case (`main.tex:809-810`). -/
theorem scaledFormIsQuadResMod_four {M : ℤ} {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hprim : IsGaussPrimitive f) (hdvd : 4 ∣ gaussDet f) (hcop : IsCoprime M 4)
    (hchar : HasMod4Char f 1 ↔ M % 4 = 1) : ScaledFormIsQuadResMod M f 4 := by
  have hM_odd := Int.isCoprime_two_right.mp
    (hcop.of_isCoprime_of_dvd_right (by decide : (2 : ℤ) ∣ 4))
  have aux (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (hdg : 4 ∣ gaussDet g)
      (hcg : HasMod4Char g 1 ↔ M % 4 = 1) (ha : Odd g.a) : FormIsQuadResMod (M • g) 4 := by
    have h1 : g.a % 4 = 1 ↔ M % 4 = 1 := by
      simpa using (hasMod4Char_iff_of_odd_a hg (Or.inl hdg) ha 1).symm.trans hcg
    have hMg : M ≡ g.a [ZMOD 4] := by
      obtain ⟨k, hk⟩ := hM_odd; obtain ⟨l, hl⟩ := ha; rw [Int.ModEq]; omega
    have hcop_a : IsCoprime g.a 4 := by
      obtain ⟨l, hl⟩ := ha; exact ⟨g.a, -l * (l + 1), by rw [hl]; ring⟩
    have hsq : g.a ^ 2 ≡ 1 [ZMOD 4] := Int.ModEq.of_dvd (by decide) (odd_sq_mod8 ha)
    exact formIsQuadResMod_smul_of_isQuadRes_a hg hdg hcop_a (isQuadRes_iff.mpr ⟨1,
      by simpa using hsq.symm.trans (by rw [sq]; exact hMg.symm.mul_right g.a)⟩)
  refine scaledFormIsQuadResMod_iff.mpr ⟨hf, hcop, ?_⟩
  rcases odd_a_or_odd_c_of_det_mod hprim (Or.inl hdvd) with ha | hc
  · exact aux f hf hdvd hchar ha
  · exact (formIsQuadResMod_smul_swapForm_iff hf M 4).mp (aux (swapForm f) (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) (by rwa [hasMod4Char_swapForm_iff hf]) (by rwa [swapForm_a]))

/-- Section 1.5 Observation 10, `2^μ` (`μ ≥ 3`) case (`main.tex:810-811`). -/
theorem scaledFormIsQuadResMod_two_pow {M : ℤ} {f : BinaryQuadraticForm ℤ} (hf : IsGaussForm f)
    (hprim : IsGaussPrimitive f) {μ : ℕ} (hμ : 3 ≤ μ) (hdvd : (2 : ℤ) ^ μ ∣ gaussDet f)
    (hcop : IsCoprime M 8)
    (hchar : ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char f r ↔ M % 8 = r) :
    ScaledFormIsQuadResMod M f ((2 : ℤ) ^ μ) := by
  have hdvd8 : 8 ∣ gaussDet f := dvd_trans
    (by rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num]; exact pow_dvd_pow (2 : ℤ) hμ) hdvd
  have aux (g : BinaryQuadraticForm ℤ) (hg : IsGaussForm g) (hdg : (2 : ℤ) ^ μ ∣ gaussDet g)
      (h8 : 8 ∣ gaussDet g) (hcg : ∀ r ∈ ({1, 3, 5, 7} : Finset ℤ), HasMod8Char g r ↔ M % 8 = r)
      (ha : Odd g.a) : FormIsQuadResMod (M • g) ((2 : ℤ) ^ μ) := by
    have hr : g.a % 8 ∈ ({1, 3, 5, 7} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact odd_mod8 ha
    have hM_eq : M % 8 = g.a % 8 :=
      (hcg (g.a % 8) hr).mp ((hasMod8Char_iff_of_odd_a hg h8 ha (g.a % 8)).mpr (by omega))
    have hMa8 : (M * g.a) % 8 = 1 := by
      rw [Int.mul_emod, hM_eq, ← Int.mul_emod, ← sq]; exact odd_sq_mod8 ha
    exact formIsQuadResMod_smul_of_isQuadRes_a hg hdg
      (Int.isCoprime_two_right.mpr ha).pow_right (hensel_lift_two_pow hMa8 μ hμ)
  refine scaledFormIsQuadResMod_iff.mpr
    ⟨hf, (hcop.of_isCoprime_of_dvd_right (by decide)).pow_right, ?_⟩
  rcases odd_a_or_odd_c_of_det_mod hprim (Or.inl (dvd_trans (by decide) hdvd8)) with ha | hc
  · exact aux f hf hdvd hdvd8 hchar ha
  · exact (formIsQuadResMod_smul_swapForm_iff hf M _).mp (aux (swapForm f) (swapForm_isGaussForm f)
      (by rwa [swapForm_gaussDet]) (by rwa [swapForm_gaussDet])
      (fun r hr ↦ by rw [hasMod8Char_swapForm_iff hf]; exact hchar r hr) (by rwa [swapForm_a]))

/-- Section 1.5 Proposition 4 (`main.tex:824-875`): characteristic numbers satisfy `M • f` QR. -/
theorem scaledFormIsQuadResMod_of_isCharacteristicNumber {M : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hchar : IsCharacteristicNumber M f) :
    ScaledFormIsQuadResMod M f (gaussDet f) := by
  obtain ⟨_, hprim, hdet_ne, hcop, hprime, hmod4, hmod8⟩ := isCharacteristicNumber_iff.mp hchar
  let D : ℕ := (gaussDet f).natAbs; have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hdet_ne
  let sNat (p : ℕ) := p ^ D.factorization p; let s (p : ℕ) : ℤ := (sNat p : ℤ)
  have hs_pos (p : ℕ) (hp : p ∈ D.primeFactors) : 0 < sNat p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hpair : (D.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime sNat) :=
    fun p hp q hq hpq ↦ Nat.Coprime.pow _ _ ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd
      |>.mpr fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mp hd))
  have hlocal (p : ℕ) (hp : p ∈ D.primeFactors) : FormIsQuadResMod (M • f) (s p) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hμ := (hpp.dvd_iff_one_le_factorization hD0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hdvd : s p ∣ gaussDet f := Int.natCast_dvd.mpr (Nat.ordProj_dvd D p)
    have hcop_s := hcop.of_isCoprime_of_dvd_right hdvd
    by_cases hp2 : p = 2
    · subst hp2; rcases (by omega : D.factorization 2 = 1 ∨ D.factorization 2 = 2 ∨
          3 ≤ D.factorization 2) with h1 | h2 | h3
      · have hs2 : s 2 = 2 := by simp [s, sNat, h1]
        exact hs2 ▸ (scaledFormIsQuadResMod_iff.mp
          (scaledFormIsQuadResMod_two hf (hs2 ▸ hdvd) (hs2 ▸ hcop_s))).2.2
      · have hs4 : s 2 = 4 := by simp [s, sNat, h2]
        exact hs4 ▸ (scaledFormIsQuadResMod_iff.mp (scaledFormIsQuadResMod_four hf hprim
          (hs4 ▸ hdvd) (hs4 ▸ hcop_s) (hmod4 (hs4 ▸ hdvd)))).2.2
      · have hsq : s 2 = (2 : ℤ) ^ D.factorization 2 := by simp [s, sNat]
        have hd8 : (8 : ℤ) ∣ gaussDet f := dvd_trans
          (by rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num]; exact pow_dvd_pow (2 : ℤ) h3)
          (hsq ▸ hdvd)
        exact hsq ▸ (scaledFormIsQuadResMod_iff.mp (scaledFormIsQuadResMod_two_pow hf hprim h3
          (hsq ▸ hdvd) (hcop.of_isCoprime_of_dvd_right hd8) (hmod8 hd8))).2.2
    · have hsq : s p = (p : ℤ) ^ D.factorization p := by simp [s, sNat]
      exact hsq ▸ (scaledFormIsQuadResMod_iff.mp (scaledFormIsQuadResMod_of_prime_pow hf hprim hpp
        hp2 hμ (hsq ▸ hdvd) ((hsq ▸ hcop_s).of_isCoprime_of_dvd_right
          (dvd_pow_self (p : ℤ) (by omega))) (hprime p hpp hp2
            (dvd_trans (dvd_pow_self (p : ℤ) (by omega)) (hsq ▸ hdvd))))).2.2
  choose u v huv using fun (p : D.primeFactors) ↦ (formIsQuadResMod_iff.mp (hlocal p.1 p.2)).2
  have lift_crt (w : D.primeFactors → ℤ) : ∃ z : ℕ, ∀ (p : ℕ) (hp : p ∈ D.primeFactors),
      (z : ℤ) ≡ w ⟨p, hp⟩ [ZMOD s p] := by
    let wFn (p : ℕ) := if hp : p ∈ D.primeFactors then (w ⟨p, hp⟩ % s p).toNat else 0
    let c := Nat.chineseRemainderOfFinset wFn sNat D.primeFactors (fun p hp ↦ (hs_pos p hp).ne')
      hpair
    refine ⟨c.1, fun p hp ↦ (?_ : (c.1 : ℤ) ≡ w ⟨p, hp⟩ % s p [ZMOD s p]).trans
      (Int.mod_modEq _ _)⟩
    have hw : (wFn p : ℤ) = w ⟨p, hp⟩ % s p := by
      simp only [wFn, hp, ↓reduceDIte]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr (hs_pos p hp)).ne')
    exact hw ▸ Int.natCast_modEq_iff.mpr (c.2 p hp)
  obtain ⟨gCrt, hgu⟩ := lift_crt u; obtain ⟨hCrt, hhv⟩ := lift_crt v
  have mk_mod {a b : ℤ} (h : ∀ p ∈ D.primeFactors, a ≡ b [ZMOD s p]) : a ≡ b [ZMOD gaussDet f] :=
    Int.modEq_iff_dvd.mpr (dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) (by
      have hprod : (∏ p ∈ D.primeFactors, s p) = (D : ℤ) := by
        change (∏ p ∈ D.primeFactors, (sNat p : ℤ)) = (D : ℤ)
        rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hD0]
      rw [← hprod]; exact Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦
        Int.isCoprime_iff_nat_coprime.mpr (by simpa [s] using hpair hp hq hpq))
        fun p hp ↦ Int.modEq_iff_dvd.mp (h p hp)))
  exact scaledFormIsQuadResMod_iff.mpr ⟨hf, hcop, formIsQuadResMod_iff.mpr
    ⟨isGaussForm_smul M hf, (gCrt : ℤ), (hCrt : ℤ),
      mk_mod fun p hp ↦ ((hgu p hp).pow 2).trans (huv ⟨p, hp⟩).1,
      mk_mod fun p hp ↦ ((hgu p hp).mul (hhv p hp)).trans (huv ⟨p, hp⟩).2.1,
      mk_mod fun p hp ↦ ((hhv p hp).pow 2).trans (huv ⟨p, hp⟩).2.2⟩⟩

/-- Converse of Proposition 4 (`main.tex:814-815`). -/
theorem isCharacteristicNumber_of_scaledFormIsQuadResMod {M : ℤ} {f : BinaryQuadraticForm ℤ}
    (hf : IsGaussForm f) (hprim : IsGaussPrimitive f) (hdet : gaussDet f ≠ 0)
    (hscaled : ScaledFormIsQuadResMod M f (gaussDet f)) : IsCharacteristicNumber M f :=
  isCharacteristicNumber_iff.mpr ⟨hf, hprim, hdet, (scaledFormIsQuadResMod_iff.mp hscaled).2.1,
    fun p hp _ hdvd ↦ hasPrimeCharRp_iff_isQuadRes_of_scaledFormIsQuadResMod hf hprim hp (le_refl 1)
      (by rw [pow_one]; exact scaledFormIsQuadResMod_of_dvd hdvd hscaled),
    fun hdvd4 ↦ hasMod4Char_iff_of_scaledFormIsQuadResMod_four hf hprim
      (scaledFormIsQuadResMod_of_dvd hdvd4 hscaled) 1,
    fun hdvd8 ↦ hasMod8Char_iff_of_scaledFormIsQuadResMod_pow_two hf hprim (le_refl 3)
      (scaledFormIsQuadResMod_of_dvd (by norm_num at hdvd8 ⊢; exact hdvd8) hscaled)⟩

/-- Section 1.5 Example `(20, 10, 27)` (`main.tex:816-817`): witness `(150, 9)` mod `440`. -/
theorem ex_scaledForm_20_10_27 : ScaledFormIsQuadResMod 3 (gaussForm 20 10 27) 440 := by
  have hf := isGaussForm_gaussForm 20 10 27
  rw [scaledFormIsQuadResMod_iff, formIsQuadResMod_iff]
  refine ⟨hf, by decide, isGaussForm_smul 3 hf, 150, 9, ?_, ?_, ?_⟩ <;>
    simp [smul_a', smul_c', gaussB_smul 3 hf, Int.ModEq]

/-- Section 1.5 Example `(20, 10, 27)` (`main.tex:816-817`): `N5`, `R11`, `3, 8`, and `M = 3`. -/
theorem ex_20_10_27_characters :
    HasPrimeCharNp (gaussForm 20 10 27) 5 ∧ HasPrimeCharRp (gaussForm 20 10 27) 11 ∧
      HasMod8Char (gaussForm 20 10 27) 3 ∧ IsCharacteristicNumber 3 (gaussForm 20 10 27) := by
  have hf := isGaussForm_gaussForm 20 10 27
  have hprim : IsGaussPrimitive (gaussForm 20 10 27) :=
    isGaussPrimitive_iff.mpr ⟨hf, by rw [gaussForm_a, gaussB_gaussForm, gaussForm_c]; decide⟩
  have hs := ex_scaledForm_20_10_27
  have hd : gaussDet (gaussForm 20 10 27) = -440 := by norm_num [gaussDet_gaussForm]
  refine ⟨?_, ?_, (hasMod8Char_iff_of_scaledFormIsQuadResMod_pow_two hf hprim (le_refl 3)
      (scaledFormIsQuadResMod_of_dvd (d := (2 : ℤ) ^ 3) (by norm_num) hs) 3 (by simp)).mpr
      (by norm_num), isCharacteristicNumber_of_scaledFormIsQuadResMod hf hprim
      (by rw [hd]; norm_num) (scaledFormIsQuadResMod_of_dvd (by rw [hd]; decide) hs)⟩ <;>
    [rw [hasPrimeCharNp_iff_not_isQuadRes_of_scaledFormIsQuadResMod hf hprim (by decide) (le_refl 1)
        (scaledFormIsQuadResMod_of_dvd (d := (5 : ℤ) ^ 1) (by norm_num) hs),
        isQuadRes_prime_iff_isSquare (by decide)];
     rw [hasPrimeCharRp_iff_isQuadRes_of_scaledFormIsQuadResMod hf hprim (by decide) (le_refl 1)
        (scaledFormIsQuadResMod_of_dvd (d := (11 : ℤ) ^ 1) (by norm_num) hs),
        isQuadRes_prime_iff_isSquare (by decide)]] <;> decide

/-- Section 1.5 Observation 12, part 1 (`main.tex:883`): congruence mod `D` preserves char. nos. -/
theorem isCharacteristicNumber_of_modEq {M M' : ℤ} {f : BinaryQuadraticForm ℤ}
    (hchar : IsCharacteristicNumber M f) (hmod : M ≡ M' [ZMOD gaussDet f]) :
    IsCharacteristicNumber M' f := by
  obtain ⟨hf, hprim, hdet, ⟨u, v, huv⟩, hprime, hmod4, hmod8⟩ := isCharacteristicNumber_iff.mp hchar
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod; have hM' : M' = M + gaussDet f * k := by omega
  refine isCharacteristicNumber_iff.mpr ⟨hf, hprim, hdet,
    ⟨u, v - u * k, by linear_combination huv + u * hM'⟩, ?_, ?_, ?_⟩
  · intro p hp hp2 hdvd; have hm_p := hmod.of_dvd hdvd
    rw [hprime p hp hp2 hdvd, isQuadRes_iff, isQuadRes_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.trans hm_p⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.trans hm_p.symm⟩⟩
  · intro hd4; rw [hmod4 hd4, hmod.of_dvd hd4]
  · intro hd8 r hr; rw [hmod8 hd8 r hr, hmod.of_dvd hd8]

/-- Section 1.5 Observation 12, part 2 (`main.tex:884`): forms in the same genus agree on `M`. -/
theorem isCharacteristicNumber_iff_of_sameGenus {M : ℤ} {f₁ f₂ : BinaryQuadraticForm ℤ}
    (hgen : SameGenus f₁ f₂) : IsCharacteristicNumber M f₁ ↔ IsCharacteristicNumber M f₂ := by
  have aux {g₁ g₂ : BinaryQuadraticForm ℤ} (hg : SameGenus g₁ g₂)
      (hc : IsCharacteristicNumber M g₁) : IsCharacteristicNumber M g₂ := by
    obtain ⟨_, hf2, hdet_eq, _, _, hp2, hpr, hm4, hm8, _, _⟩ := sameGenus_iff.mp hg
    obtain ⟨_, _, hdet_ne, hcop, hprime, h4, h8⟩ := isCharacteristicNumber_iff.mp hc
    refine isCharacteristicNumber_iff.mpr ⟨hf2, hp2, hdet_eq ▸ hdet_ne, hdet_eq ▸ hcop, ?_, ?_, ?_⟩
    · intro p hp hp2' hd; rw [← hdet_eq] at hd; rw [← hpr p hp hp2' hd]; exact hprime p hp hp2' hd
    · intro hd; rw [← hdet_eq] at hd; rw [← hm4 (Or.inl hd)]; exact h4 hd
    · intro hd r hr; rw [← hdet_eq] at hd; rw [← hm8 hd r hr]; exact h8 hd r hr
  exact ⟨aux hgen, aux hgen.symm⟩

end Papers.arxiv_2103_17036

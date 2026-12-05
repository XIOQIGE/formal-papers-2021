module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Papers.arxiv_2108_09333.CyclotomicNecklace

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Hyperplane Coverings (`n = 65`)

This module formalizes the explicit Dirichlet-character hyperplane coverings modulo $65$ of
Example 3.14 (``) and Figures `KO_ex.jpg` / `ex65.png` from Doyle–Fili–Hyde
(`arXiv:2108.09333v1`). (The explicit $d = 105$ computations live in
`Cyclotomic105Example.lean`.)

## Main declarations
- `Papers.arxiv_2108_09333.units65Equiv`, `Papers.arxiv_2108_09333.lines65_covering`,
  `Papers.arxiv_2108_09333.example_65_covering`,
  `Papers.arxiv_2108_09333.example_65_arrangements`: explicit group isomorphism
  $(\mathbb{Z}/65\mathbb{Z})^\times \simeq (\mathbb{Z}/4\mathbb{Z})^2 \times \mathbb{Z}/3\mathbb{Z}$
  and hyperplane coverings for $d = 440512358437$ and $d_1, d_2, d_3$ (Example 3.14).

## Source correspondence
- Section 3.3 (``): `u47_65`, `u151_65`, `u16_65`, `units65Symm`,
  `units65Equiv`, `lines65_covering`, `example_65_covering`, `example_65_arrangements`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

/-! ### Hyperplane coverings modulo `65` (Example 3.14 & Figures `KO_ex.jpg`, `ex65.png`) -/

/-- The unit `47` in `(ℤ/65ℤ)ˣ`, generating the first `ℤ/4ℤ` factor of `(ℤ/65ℤ)ˣ`. -/
def u47_65 : (ZMod 65)ˣ := ZMod.unitOfCoprime 47 (by decide)

/-- The unit `151` in `(ℤ/65ℤ)ˣ`, generating the second `ℤ/4ℤ` factor of `(ℤ/65ℤ)ˣ`. -/
def u151_65 : (ZMod 65)ˣ := ZMod.unitOfCoprime 151 (by decide)

/-- The unit `16` in `(ℤ/65ℤ)ˣ`, generating the `ℤ/3ℤ` factor of `(ℤ/65ℤ)ˣ`. -/
def u16_65 : (ZMod 65)ˣ := ZMod.unitOfCoprime 16 (by decide)

/-- Explicit group homomorphism `Multiplicative (ZMod 4 × ZMod 4 × ZMod 3) →* (ZMod 65)ˣ` sending
the basis elements to `47`, `151`, and `16`. -/
def units65Symm : Multiplicative (ZMod 4 × ZMod 4 × ZMod 3) →* (ZMod 65)ˣ where
  toFun x :=
    let t := Multiplicative.toAdd x
    u47_65 ^ t.1.val * u151_65 ^ t.2.1.val * u16_65 ^ t.2.2.val
  map_one' := by simp
  map_mul' x y := by
    dsimp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    have hpow (u : (ZMod 65)ˣ) (k : ℕ) [NeZero k] (hu : u ^ k = 1) (a b : ZMod k) :
        u ^ (a + b).val = u ^ a.val * u ^ b.val := by
      rw [ZMod.val_add, ← pow_add]
      conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) k]
      rw [pow_add, pow_mul, hu, one_pow, one_mul]
    rw [hpow u47_65 4 (by ext; decide), hpow u151_65 4 (by ext; decide),
      hpow u16_65 3 (by ext; decide)]
    ac_rfl

lemma units65Symm_injective : Function.Injective units65Symm := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  rcases x with ⟨a, b, c⟩
  have h1 : u47_65 ^ a.val * u151_65 ^ b.val * u16_65 ^ c.val = 1 := hx
  have h3 := congr_arg (· ^ 3) h1
  simp only [mul_pow, ← pow_mul, one_pow] at h3
  have hc3 : u16_65 ^ (c.val * 3) = 1 := by
    rw [mul_comm c.val 3, pow_mul, show u16_65 ^ 3 = 1 by ext; decide, one_pow]
  rw [hc3, mul_one] at h3
  have hab : a = 0 ∧ b = 0 := by
    fin_cases a <;> fin_cases b <;> first | exact ⟨rfl, rfl⟩ | exfalso; revert h3; decide
  rcases hab with ⟨rfl, rfl⟩
  simp only [ZMod.val_zero, pow_zero, one_mul] at h1
  have hc : c = 0 := by fin_cases c <;> first | rfl | exfalso; revert h1; decide
  subst hc; rfl

/-- Example 3.14: Explicit group isomorphism `(ℤ/65ℤ)ˣ ≃* Multiplicative (ZMod 4 × ZMod 4 × ZMod 3)`
sending `47 ↦ ofAdd (1, 0, 0)`, `151 ↦ ofAdd (0, 1, 0)`, and `16 ↦ ofAdd (0, 0, 1)`. -/
noncomputable def units65Equiv : (ZMod 65)ˣ ≃* Multiplicative (ZMod 4 × ZMod 4 × ZMod 3) :=
  (MulEquiv.ofBijective units65Symm <|
    (Fintype.bijective_iff_injective_and_card units65Symm).mpr
      ⟨units65Symm_injective, by rw [ZMod.card_units_eq_totient 65]; decide⟩).symm

lemma units65Equiv_apply_47 :
    units65Equiv (ZMod.unitOfCoprime 47 (by decide)) = Multiplicative.ofAdd (1, 0, 0) :=
  MulEquiv.symm_apply_eq units65Equiv.symm |>.mpr (by ext; decide)

lemma units65Equiv_apply_151 :
    units65Equiv (ZMod.unitOfCoprime 151 (by decide)) = Multiplicative.ofAdd (0, 1, 0) :=
  MulEquiv.symm_apply_eq units65Equiv.symm |>.mpr (by ext; decide)

lemma units65Equiv_apply_16 :
    units65Equiv (ZMod.unitOfCoprime 16 (by decide)) = Multiplicative.ofAdd (0, 0, 1) :=
  MulEquiv.symm_apply_eq units65Equiv.symm |>.mpr (by ext; decide)

/-- Figure `KO_ex.jpg` / `65_intro.png`: the 5 lines `x = 0`, `y = 0`, `-x + 2y = 0`, `2x + 2y = 0`,
and `2x - y = 0` cover all of `(ZMod 4) × (ZMod 4)`. -/
theorem lines65_covering (u v : ZMod 4) :
    u = 0 ∨ v = 0 ∨ -u + 2 * v = 0 ∨ 2 * u + 2 * v = 0 ∨ 2 * u - v = 0 := by
  have hall : ∀ x y : ZMod 4,
      x = 0 ∨ y = 0 ∨ -x + 2 * y = 0 ∨ 2 * x + 2 * y = 0 ∨ 2 * x - y = 0 := by decide
  exact hall u v

private lemma exists_zmod4_pow_I {z : ℂ} (hz : z ^ 4 = 1) :
    ∃ u : ZMod 4, z = Complex.I ^ u.val := by
  have hfac : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    calc (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I)
        = z ^ 4 - z ^ 2 * (Complex.I ^ 2 + 1) + Complex.I ^ 2 := by ring
      _ = 1 - z ^ 2 * (-1 + 1) + (-1) := by rw [hz, Complex.I_sq]
      _ = 0 := by norm_num
  simp only [mul_eq_zero] at hfac
  rcases hfac with ((h1 | h2) | h3) | h4
  · exact ⟨0, by rw [sub_eq_zero.mp h1, show (0 : ZMod 4).val = 0 from rfl, pow_zero]⟩
  · exact ⟨2,
      by rw [add_eq_zero_iff_eq_neg.mp h2, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]⟩
  · exact ⟨1, by rw [sub_eq_zero.mp h3, show (1 : ZMod 4).val = 1 from rfl, pow_one]⟩
  · refine ⟨3, ?_⟩
    rw [add_eq_zero_iff_eq_neg.mp h4, show (3 : ZMod 4).val = 3 from rfl]
    calc -Complex.I = Complex.I ^ 2 * Complex.I := by rw [Complex.I_sq]; ring
      _ = Complex.I ^ 3 := by ring

private lemma char_eval_65_witness {d : ℕ} (p : ℕ) (χ : DirichletCharacter ℂ 65) (u v : ZMod 4)
    (hu : χ (47 : ZMod 65) = Complex.I ^ u.val) (hv : χ (151 : ZMod 65) = Complex.I ^ v.val)
    (hp_prime : p.Prime) (hpd : p ∣ d) (hd0 : d ≠ 0) (hp65 : ¬ p ∣ 65) (a b : ZMod 4)
    (hcoord : (units65Symm (Multiplicative.ofAdd (a, b, 0)) : ZMod 65) = (p : ZMod 65))
    (hline : a * u + b * v = 0) :
    ∃ q ∈ d.primeFactors, ¬ q ∣ 65 ∧ χ (q : ZMod 65) = 1 := by
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd0⟩, hp65, ?_⟩
  have hcast : (p : ZMod 65) = (47 : ZMod 65) ^ a.val * (151 : ZMod 65) ^ b.val := by
    simpa [units65Symm, u47_65, u151_65, ZMod.coe_unitOfCoprime] using hcoord.symm
  rw [hcast, map_mul, map_pow, map_pow, hu, hv, ← pow_mul, ← pow_mul, ← pow_add,
    Nat.mul_comm u.val a.val, Nat.mul_comm v.val b.val]
  have hdvd4 : 4 ∣ a.val * u.val + b.val * v.val := by
    have hmod : ((a.val * u.val + b.val * v.val : ℕ) : ZMod 4) = 0 := by
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]; exact hline
    exact (ZMod.natCast_eq_zero_iff _ 4).mp hmod
  obtain ⟨k, hk⟩ := hdvd4
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  rw [hk, pow_mul, hI4, one_pow]

private lemma forall_char_65_of_cover {d : ℕ} (hd0 : d ≠ 0) (P : List (ℕ × ZMod 4 × ZMod 4))
    (hprimes : ∀ t ∈ P, t.1.Prime ∧ t.1 ∣ d ∧ ¬ t.1 ∣ 65 ∧
      (units65Symm (Multiplicative.ofAdd (t.2.1, t.2.2, 0)) : ZMod 65) = (t.1 : ZMod 65))
    (hcover : ∀ u v : ZMod 4, ∃ t ∈ P, t.2.1 * u + t.2.2 * v = 0) :
    ∀ χ : DirichletCharacter ℂ 65, ∃ q ∈ d.primeFactors, ¬ q ∣ 65 ∧ χ (q : ZMod 65) = 1 := by
  intro χ
  obtain ⟨u, hu⟩ := exists_zmod4_pow_I (z := χ (47 : ZMod 65))
    (by rw [← map_pow χ (47 : ZMod 65) 4, show (47 : ZMod 65) ^ 4 = 1 from rfl, map_one])
  obtain ⟨v, hv⟩ := exists_zmod4_pow_I (z := χ (151 : ZMod 65))
    (by rw [← map_pow χ (151 : ZMod 65) 4, show (151 : ZMod 65) ^ 4 = 1 from rfl, map_one])
  obtain ⟨⟨p, a, b⟩, ht, hline⟩ := hcover u v
  obtain ⟨hp_prime, hpd, hp65, hcoord⟩ := hprimes (p, a, b) ht
  exact char_eval_65_witness p χ u v hu hv hp_prime hpd hd0 hp65 a b hcoord hline

private lemma prime_of_sqrt_bound {p : ℕ} (hp2 : 2 ≤ p) (h : ∀ m ∈ Finset.Icc 2 19, ¬ m ∣ p)
    (hp400 : p < 400) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  have hsq : p.sqrt ≤ 19 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega))
  exact ⟨hp2, fun m hm2 hmsq hm_dvd ↦ h m (Finset.mem_Icc.mpr ⟨hm2, by omega⟩) hm_dvd⟩

private lemma squarefree_mul_prime_of_not_dvd {m p : ℕ} (hm : Squarefree m) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) : Squarefree (m * p) :=
  Nat.squarefree_mul_iff.mpr ⟨(hp.coprime_iff_not_dvd.mpr hndvd).symm, hm, hp.squarefree⟩

private lemma radical_eq_self_of_squarefree {b : ℕ} (hsf : Squarefree b) :
    UniqueFactorizationMonoid.radical b = b := by
  obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.radical_dvd_self (a := b)
  have hk1 : k = 1 := by
    by_contra hne
    have hp : k.minFac.Prime := Nat.minFac_prime hne
    have hpk : k.minFac ∣ k := Nat.minFac_dvd k
    have hpb : k.minFac ∣ b := hk ▸ dvd_mul_of_dvd_right hpk _
    have hprad : k.minFac ∣ UniqueFactorizationMonoid.radical b :=
      (UniqueFactorizationMonoid.dvd_radical_iff hp.squarefree.isRadical hsf.ne_zero).mpr hpb
    exact hp.not_isUnit (hsf k.minFac (hk ▸ mul_dvd_mul hprad hpk))
  conv_rhs => rw [hk, hk1, mul_one]

private lemma gcd_mul_gcd_of_dvd_mul {e a b : ℕ} (he : e ∣ a * b) (hab : Nat.Coprime a b) :
    Nat.gcd e a * Nat.gcd e b = e := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact (hab.coprime_dvd_left (Nat.gcd_dvd_right e a) |>.coprime_dvd_right
      (Nat.gcd_dvd_right e b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left e a) (Nat.gcd_dvd_left e b)
  · rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd_iff.mpr ⟨Nat.dvd_gcd_iff.mpr ⟨dvd_mul_right e e, dvd_mul_left e a⟩,
      Nat.dvd_gcd_iff.mpr ⟨dvd_mul_right e b, he⟩⟩

/-- Example 3.14 (``): For `d = 440512358437 = 47^2 * 73 * 79 * 151 * 229`,
`cocore d = 47`, every Dirichlet character modulo `65` lies in `⋃_{p ∣ d, p ∤ 65} ℋ_p`, and
`X ^ 65 - 1` divides `M_{440512358437}(X)` in `ℚ[X]`. -/
theorem example_65_covering :
    cocore 440512358437 = 47 ∧
      (∀ χ : DirichletCharacter ℂ 65,
        ∃ p ∈ (440512358437 : ℕ).primeFactors, ¬ p ∣ 65 ∧ χ (p : ZMod 65) = 1) ∧
      (Polynomial.X ^ 65 - 1 : ℚ[X]) ∣ necklacePoly 440512358437 := by
  have hp_mem : ∀ p ∈ ({47, 73, 79, 151, 229} : Finset ℕ), p.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl | rfl | rfl) <;>
      exact prime_of_sqrt_bound (by norm_num) (by decide) (by norm_num)
  have hp47 := hp_mem 47 (by decide)
  have hcore : core 440512358437 = 47 * 73 * 79 * 151 * 229 := by
    let step {m p : ℕ} := squarefree_mul_prime_of_not_dvd (m := m) (p := p)
    have hsf : Squarefree (47 * 73 * 79 * 151 * 229 : ℕ) :=
      step (step (step (step hp47.squarefree (hp_mem 73 (by decide)) (by norm_num))
        (hp_mem 79 (by decide)) (by norm_num)) (hp_mem 151 (by decide)) (by norm_num))
        (hp_mem 229 (by decide)) (by norm_num)
    refine Nat.dvd_antisymm ?_
      ((UniqueFactorizationMonoid.dvd_radical_iff hsf.isRadical (by norm_num)).mpr (by norm_num))
    let r := UniqueFactorizationMonoid.radical 440512358437
    have hr_dvd : r ∣ 47 ^ 2 * (73 * 79 * 151 * 229) :=
      UniqueFactorizationMonoid.radical_dvd_self (a := 440512358437)
    have hnot49 : ¬ 47 ^ 2 ∣ r := fun h49 ↦
      hp47.not_isUnit (UniqueFactorizationMonoid.squarefree_radical 47 (sq 47 ▸ h49))
    have hg1 : Nat.gcd r (47 ^ 2) ∣ 47 := by
      by_cases h47g : 47 ∣ Nat.gcd r (47 ^ 2)
      · obtain ⟨m, hm⟩ := h47g
        have hm47 : m ∣ 47 :=
          Nat.dvd_of_mul_dvd_mul_left hp47.pos (hm ▸ Nat.gcd_dvd_right r (47 ^ 2))
        rcases hp47.eq_one_or_self_of_dvd m hm47 with hm1 | hm47'
        · rw [hm, hm1, mul_one]
        · rw [hm47', ← sq] at hm
          have h := Nat.gcd_dvd_left r (47 ^ 2)
          rw [hm] at h; exact absurd h hnot49
      · exact (hp47.coprime_iff_not_dvd.mpr h47g).symm.dvd_of_dvd_mul_right
          (Nat.gcd_dvd_right r (47 ^ 2))
    have hmul_g := gcd_mul_gcd_of_dvd_mul hr_dvd
      (by norm_num : Nat.Coprime (47 ^ 2) (73 * 79 * 151 * 229))
    calc UniqueFactorizationMonoid.radical 440512358437
        = Nat.gcd r (47 ^ 2) * Nat.gcd r (73 * 79 * 151 * 229) := hmul_g.symm
      _ ∣ 47 * (73 * 79 * 151 * 229) := mul_dvd_mul hg1 (Nat.gcd_dvd_right _ _)
      _ = 47 * 73 * 79 * 151 * 229 := by ring
  have hcoc : cocore 440512358437 = 47 := by
    change 440512358437 / core 440512358437 = 47; rw [hcore]
  have hchar : ∀ χ : DirichletCharacter ℂ 65,
      ∃ p ∈ (440512358437 : ℕ).primeFactors, ¬ p ∣ 65 ∧ χ (p : ZMod 65) = 1 := by
    refine forall_char_65_of_cover (by norm_num)
      [(47, 1, 0), (151, 0, 1), (73, 3, 2), (79, 2, 2), (229, 2, 3)] ?_ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨hp_mem _ (by decide), by norm_num, by norm_num, by decide⟩
  exact ⟨hcoc, hchar,
    X_pow_sub_one_dvd_necklacePoly_of_forall_char (by norm_num) (by norm_num) hchar⟩

/-- Example 3.14 / Figure `ex65.png`: The three squarefree integers
`d₁ = 157 * 181 * 337 * 389`, `d₂ = 79 * 181 * 389`, and
`d₃ = 47 * 109 * 151 * 157 * 317 * 337` each have `cocore dᵢ = 1` and satisfy
`X ^ 65 - 1 ∣ M_{dᵢ}(X)` in `ℚ[X]`. -/
theorem example_65_arrangements :
    let d₁ := 157 * 181 * 337 * 389
    let d₂ := 79 * 181 * 389
    let d₃ := 47 * 109 * 151 * 157 * 317 * 337
    (cocore d₁ = 1 ∧ (Polynomial.X ^ 65 - 1 : ℚ[X]) ∣ necklacePoly d₁) ∧
    (cocore d₂ = 1 ∧ (Polynomial.X ^ 65 - 1 : ℚ[X]) ∣ necklacePoly d₂) ∧
    (cocore d₃ = 1 ∧ (Polynomial.X ^ 65 - 1 : ℚ[X]) ∣ necklacePoly d₃) := by
  dsimp only
  have hp_mem : ∀ p ∈ ({47, 79, 109, 151, 157, 181, 317, 337, 389} : Finset ℕ), p.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact prime_of_sqrt_bound (by norm_num) (by decide) (by norm_num)
  have hcoc_of_sf : ∀ d : ℕ, Squarefree d → cocore d = 1 := fun d hsf ↦ by
    have hcore_d : core d = d := radical_eq_self_of_squarefree hsf
    change d / core d = 1
    rw [hcore_d]
    exact Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero)
  let step {m p : ℕ} := squarefree_mul_prime_of_not_dvd (m := m) (p := p)
  have hsf1 : Squarefree (157 * 181 * 337 * 389) :=
    step (step (step (hp_mem 157 (by decide)).squarefree (hp_mem 181 (by decide)) (by norm_num))
      (hp_mem 337 (by decide)) (by norm_num)) (hp_mem 389 (by decide)) (by norm_num)
  have hsf2 : Squarefree (79 * 181 * 389) :=
    step (step (hp_mem 79 (by decide)).squarefree (hp_mem 181 (by decide)) (by norm_num))
      (hp_mem 389 (by decide)) (by norm_num)
  have hsf3 : Squarefree (47 * 109 * 151 * 157 * 317 * 337) :=
    step (step (step (step (step (hp_mem 47 (by decide)).squarefree
      (hp_mem 109 (by decide)) (by norm_num)) (hp_mem 151 (by decide)) (by norm_num))
      (hp_mem 157 (by decide)) (by norm_num)) (hp_mem 317 (by decide)) (by norm_num))
      (hp_mem 337 (by decide)) (by norm_num)
  refine ⟨⟨hcoc_of_sf _ hsf1,
    X_pow_sub_one_dvd_necklacePoly_of_forall_char (by norm_num) (by norm_num)
      (forall_char_65_of_cover (by norm_num) [(157, 1, 3), (181, 0, 2), (337, 1, 1), (389, 2, 0)]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro t (rfl | rfl | rfl | rfl) <;>
              exact ⟨hp_mem _ (by decide), by norm_num, by norm_num, by decide⟩) (by decide))⟩,
    ⟨hcoc_of_sf _ hsf2, X_pow_sub_one_dvd_necklacePoly_of_forall_char (by norm_num) (by norm_num)
      (forall_char_65_of_cover (by norm_num) [(79, 2, 2), (181, 0, 2), (389, 2, 0)]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro t (rfl | rfl | rfl) <;>
          exact ⟨hp_mem _ (by decide), by norm_num, by norm_num, by decide⟩) (by decide))⟩,
    ⟨hcoc_of_sf _ hsf3, X_pow_sub_one_dvd_necklacePoly_of_forall_char (by norm_num) (by norm_num)
      (forall_char_65_of_cover (by norm_num)
        [(47, 1, 0), (109, 2, 1), (151, 0, 1), (157, 1, 3), (317, 1, 2), (337, 1, 1)]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro t (rfl | rfl | rfl | rfl | rfl | rfl) <;>
              exact ⟨hp_mem _ (by decide), by norm_num, by norm_num, by decide⟩) (by decide))⟩⟩

end Papers.arxiv_2108_09333

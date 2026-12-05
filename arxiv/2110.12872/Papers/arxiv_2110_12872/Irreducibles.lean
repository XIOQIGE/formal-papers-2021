module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.Defs

import Mathlib.Data.Nat.Prime.Int

/-!
# Irreducible Elements, Non-Factoriality, and Non-Noetherianity of $\mathfrak{A}$

This module formalizes the irreducible-element classification and its immediate structural
consequences from Section 2 (`main.tex:68-99`) of Béchir Amri, *On the structure of the ring of
integer-valued entire functions* (`arXiv:2110.12872`):

1. **Irreducible and prime elements**: exact classification `irreducible_iff` (Proposition 2.3),
   explicit constructors `exists_irred_intPrime` and `exists_irred_zero`, and equivalence of primes
   and irreducibles `prime_iff_irreducible` (Corollary 2.4).
2. **Non-factoriality and non-Noetherianity**: `not_uniqueFactorizationMonoid` (Proposition 2.5,
   via infinitely many prime divisors of $z$) and `not_isNoetherianRing` (Proposition 2.6).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.irreducible_iff`, `IntValuedEntire.exists_irred_intPrime`,
  `IntValuedEntire.exists_irred_zero`, `IntValuedEntire.prime_iff_irreducible`
* `IntValuedEntire.not_uniqueFactorizationMonoid`, `IntValuedEntire.not_isNoetherianRing`

## Source correspondence

Corresponds to Section 2 (`main.tex:68-99`) of `arXiv:2110.12872`:
* Proposition 2.3 (``, `main.tex:68-80`): `IntValuedEntire.irreducible_iff`,
  `IntValuedEntire.exists_irred_intPrime`, `IntValuedEntire.exists_irred_zero`.
* Corollary 2.4 (`main.tex:82-84`): `IntValuedEntire.prime_iff_irreducible`.
* Proposition 2.5 (`main.tex:85-90`): `IntValuedEntire.not_uniqueFactorizationMonoid`.
* Proposition 2.6 (`main.tex:91-99`): `IntValuedEntire.not_isNoetherianRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section IrreducibleAndPrime

private lemma exists_simple_zero_unit_on_int (a : ℂ) (ha : ∀ k : ℤ, a ≠ k) :
    ∃ g : IntValuedEntire,
      g.zeroSet = {a} ∧ g.orderAt a = 1 ∧ (∀ z : ℂ, z ≠ a → g.orderAt z = 0) ∧
      ∀ k : ℤ, g.intVal k = 1 := by
  obtain ⟨h₀, hh₀_nz, hh₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun k ↦ (((k : ℂ) - a)⁻¹ : ℂ)) (fun k ↦ inv_ne_zero (sub_ne_zero.mpr (ha k).symm))
  let g₀ := (Complex.EntireFunction.coord - Complex.EntireFunction.const a) * h₀
  let g : IntValuedEntire := ⟨g₀, fun k ↦ ⟨1, by
    simp only [g₀, Complex.EntireFunction.mul_apply, Complex.EntireFunction.sub_apply,
      Complex.EntireFunction.coord_apply, Complex.EntireFunction.const_apply, hh₀_eq k]
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr (ha k).symm), Int.cast_one]⟩⟩
  have hg_to : g.toEntire = g₀ := rfl
  have hg_val : ∀ k : ℤ, g.intVal k = 1 := fun k ↦ intVal_eq_iff.mpr (by
    rw [Int.cast_one, ← coe_toEntire, hg_to]
    rw [Complex.EntireFunction.mul_apply, Complex.EntireFunction.sub_apply,
      Complex.EntireFunction.coord_apply, Complex.EntireFunction.const_apply, hh₀_eq k,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ha k).symm)])
  have hg_zero : g.zeroSet = {a} := by
    ext z
    rw [mem_zeroSet_iff, ← coe_toEntire, hg_to]
    simp [g₀, hh₀_nz z, sub_eq_zero]
  have hg_ord_a : g.orderAt a = 1 := by
    rw [orderAt_def, hg_to]
    dsimp only [g₀]
    rw [Complex.EntireFunction.orderAt_mul, Complex.EntireFunction.orderAt_coord_sub_self,
      Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hh₀_nz a), add_zero]
  have hg_ord_ne : ∀ z : ℂ, z ≠ a → g.orderAt z = 0 := fun z hza ↦ by
    rw [orderAt_eq_zero_iff, ← coe_toEntire, hg_to]
    simp [g₀, hh₀_nz z, sub_ne_zero.mpr hza]
  exact ⟨g, hg_zero, hg_ord_a, hg_ord_ne, hg_val⟩

/-- **Classification of irreducible elements** (Proposition 2.3 of `arXiv:2110.12872`): an
element $f \in \mathfrak{A}$ is irreducible if and only if either:
(i) $f$ is nowhere vanishing on $\mathbb{C}$ and there exists a unique $n \in \mathbb{Z}$ with
$f(n)$ prime in $\mathbb{Z}$ while $f(k) \in \{1, -1\}$ for all $k \neq n$; or
(ii) $f$ has a unique zero $a \in \mathbb{C} \setminus \mathbb{Z}$ of multiplicity $1$ and
$f(k) \in \{1, -1\}$ for all $k \in \mathbb{Z}$. -/
theorem irreducible_iff {f : IntValuedEntire} :
    Irreducible f ↔
      ((∀ z : ℂ, f z ≠ 0) ∧
        ∃! n : ℤ, Prime (f.intVal n) ∧
          ∀ k : ℤ, k ≠ n → (f.intVal k = 1 ∨ f.intVal k = -1)) ∨
      ((∃ a : ℂ, a ∉ Set.range ((↑) : ℤ → ℂ) ∧ f.zeroSet = {a} ∧ f.orderAt a = 1) ∧
        ∀ k : ℤ, f.intVal k = 1 ∨ f.intVal k = -1) := by
  constructor
  · intro hf_irr
    have hnu : ¬ IsUnit f := hf_irr.not_isUnit
    have hint_irr_or_unit : ∀ n : ℤ, Prime (f.intVal n) ∨
        (f.intVal n = 1 ∨ f.intVal n = -1) := by
      intro n
      by_cases hfn0 : f.intVal n = 0
      · exfalso
        have ha : f (n : ℂ) = 0 := intVal_eq_zero_iff.mp hfn0
        obtain ⟨g₀, hg₀_nz, hg₀_eq⟩ := exists_isUnit_entire_apply_int_eq
          (a := fun k ↦ ((if k = n then (2 : ℤ) else 1 : ℤ) : ℂ)) (fun k ↦ by
            split_ifs <;> norm_num)
        let g : IntValuedEntire := ⟨g₀, fun k ↦ ⟨if k = n then 2 else 1, hg₀_eq k⟩⟩
        have hg_to : g.toEntire = g₀ := rfl
        have hg_apply : ∀ z : ℂ, g z = g₀ z := fun z ↦ by rw [← coe_toEntire, hg_to]
        have hg_k : ∀ k : ℤ, g.intVal k = if k = n then 2 else 1 := fun k ↦
          intVal_eq_iff.mpr (by rw [hg_apply]; exact hg₀_eq k)
        have hgd : g ∣ f := (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
          rw [hg_k]; split_ifs <;> norm_num)).mpr ⟨fun z ↦ by
            rw [orderAt_eq_zero_iff.mpr (by rw [hg_apply]; exact hg₀_nz z)]
            exact bot_le, fun k ↦ by
            rw [hg_k]; split_ifs with hk
            · rw [hk, hfn0]; exact dvd_zero 2
            · exact one_dvd _⟩
        obtain ⟨q, hfq⟩ := hgd
        rcases hf_irr.isUnit_or_isUnit hfq with hgu | hqu
        · rw [isUnit_iff] at hgu
          have h2 := hgu.2 n
          simp only [hg_k, ↓reduceIte] at h2
          omega
        · rw [isUnit_iff] at hqu
          exact hqu.1 (n : ℂ) (by
            have h1 := congrArg (fun h : IntValuedEntire ↦ h (n : ℂ)) hfq
            rw [ha, mul_apply, hg_apply] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_left (hg₀_nz (n : ℂ)))
      · by_cases hunit : f.intVal n = 1 ∨ f.intVal n = -1
        · exact Or.inr hunit
        · left
          rw [← _root_.irreducible_iff_prime]
          refine ⟨by rw [Int.isUnit_iff]; exact hunit, fun r s hrs ↦ ?_⟩
          have hr0 : r ≠ 0 := by rintro rfl; simp [hfn0] at hrs
          by_cases hru : IsUnit r
          · exact Or.inl hru
          · by_cases hsu : IsUnit s
            · exact Or.inr hsu
            · exfalso
              obtain ⟨g₀, hg₀_nz, hg₀_eq⟩ := exists_isUnit_entire_apply_int_eq
                (a := fun k ↦ ((if k = n then r else 1 : ℤ) : ℂ)) (fun k ↦ by
                  split_ifs
                  · exact Int.cast_ne_zero.mpr hr0
                  · norm_num)
              let g : IntValuedEntire := ⟨g₀, fun k ↦ ⟨if k = n then r else 1, hg₀_eq k⟩⟩
              have hg_to : g.toEntire = g₀ := rfl
              have hg_apply : ∀ z : ℂ, g z = g₀ z := fun z ↦ by rw [← coe_toEntire, hg_to]
              have hg_k : ∀ k : ℤ, g.intVal k = if k = n then r else 1 := fun k ↦
                intVal_eq_iff.mpr (by rw [hg_apply]; exact hg₀_eq k)
              have hgd : g ∣ f := (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
                rw [hg_k]; split_ifs <;> [exact hr0; exact one_ne_zero])).mpr
                  ⟨fun z ↦ by
                    rw [orderAt_eq_zero_iff.mpr (by rw [hg_apply]; exact hg₀_nz z)]
                    exact bot_le, fun k ↦ by
                    rw [hg_k]; split_ifs with hk
                    · exact ⟨s, by rw [hk, hrs]⟩
                    · exact one_dvd _⟩
              obtain ⟨q, hfq⟩ := hgd
              rcases hf_irr.isUnit_or_isUnit hfq with hgu | hqu
              · rw [isUnit_iff] at hgu
                have hr_eq := hgu.2 n
                simp only [hg_k, ↓reduceIte] at hr_eq
                exact hru (Int.isUnit_iff.mpr hr_eq)
              · rw [isUnit_iff] at hqu
                have hq_eq := hqu.2 n
                have hq_n : q.intVal n = s := by
                  have hmul := congrArg (fun h : IntValuedEntire ↦ h.intVal n) hfq
                  simp only [intVal_mul, hg_k, ↓reduceIte, hrs] at hmul
                  exact mul_left_cancel₀ hr0 hmul.symm
                rw [hq_n] at hq_eq
                exact hsu (Int.isUnit_iff.mpr hq_eq)
    by_cases htwo : ∃ n₁ n₂ : ℤ, n₁ ≠ n₂ ∧ Prime (f.intVal n₁) ∧ Prime (f.intVal n₂)
    · exfalso
      obtain ⟨n₁, n₂, hne, hp₁, hp₂⟩ := htwo
      obtain ⟨g₀, hg₀_nz, hg₀_eq⟩ := exists_isUnit_entire_apply_int_eq
        (a := fun k ↦ ((if k = n₁ then f.intVal n₁ else 1 : ℤ) : ℂ)) (fun k ↦ by
          split_ifs
          · exact Int.cast_ne_zero.mpr hp₁.ne_zero
          · norm_num)
      let g : IntValuedEntire :=
        ⟨g₀, fun k ↦ ⟨if k = n₁ then f.intVal n₁ else 1, hg₀_eq k⟩⟩
      have hg_to : g.toEntire = g₀ := rfl
      have hg_apply : ∀ z : ℂ, g z = g₀ z := fun z ↦ by rw [← coe_toEntire, hg_to]
      have hg_k : ∀ k : ℤ, g.intVal k = if k = n₁ then f.intVal n₁ else 1 := fun k ↦
        intVal_eq_iff.mpr (by rw [hg_apply]; exact hg₀_eq k)
      have hgd : g ∣ f := (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
        rw [hg_k]; split_ifs <;> [exact hp₁.ne_zero; exact one_ne_zero])).mpr
          ⟨fun z ↦ by
            rw [orderAt_eq_zero_iff.mpr (by rw [hg_apply]; exact hg₀_nz z)]
            exact bot_le, fun k ↦ by
            rw [hg_k]; split_ifs with hk
            · rw [hk]
            · exact one_dvd _⟩
      obtain ⟨q, hfq⟩ := hgd
      rcases hf_irr.isUnit_or_isUnit hfq with hgu | hqu
      · rw [isUnit_iff] at hgu
        have := hgu.2 n₁
        simp only [hg_k, ↓reduceIte] at this
        exact hp₁.not_isUnit (Int.isUnit_iff.mpr this)
      · rw [isUnit_iff] at hqu
        have := hqu.2 n₂
        have hq_n₂ : q.intVal n₂ = f.intVal n₂ := by
          have hmul := congrArg (fun h : IntValuedEntire ↦ h.intVal n₂) hfq
          simp only [intVal_mul, hg_k, hne.symm, ↓reduceIte, one_mul] at hmul
          exact hmul.symm
        rw [hq_n₂] at this
        exact hp₂.not_isUnit (Int.isUnit_iff.mpr this)
    push Not at htwo
    by_cases hex_prime : ∃ n : ℤ, Prime (f.intVal n)
    · left
      obtain ⟨n, hpn⟩ := hex_prime
      have hrest : ∀ k : ℤ, k ≠ n → (f.intVal k = 1 ∨ f.intVal k = -1) := fun k hkn ↦
        (hint_irr_or_unit k).resolve_left (fun hpk ↦ htwo k n hkn hpk hpn)
      have hfn_nz : ∀ k : ℤ, f.intVal k ≠ 0 := fun k ↦ by
        by_cases hkn : k = n
        · subst hkn; exact hpn.ne_zero
        · rcases hrest k hkn with h | h <;> omega
      have hfz_nz : ∀ z : ℂ, f z ≠ 0 := by
        by_contra hvan
        push Not at hvan
        obtain ⟨a, ha⟩ := hvan
        have ha_nint : ∀ k : ℤ, a ≠ k := fun k hk ↦
          hfn_nz k (intVal_eq_zero_iff.mpr (hk ▸ ha))
        obtain ⟨g, hg_zero, hg_ord_a, hg_ord_ne, hg_one⟩ :=
          exists_simple_zero_unit_on_int a ha_nint
        have hg_ord : ∀ z : ℂ, g.orderAt z ≤ f.orderAt z := fun z ↦ by
          rcases eq_or_ne z a with rfl | hza
          · rw [hg_ord_a]
            exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr ha)
          · rw [hg_ord_ne z hza]; exact bot_le
        obtain ⟨q, hfq⟩ :=
          (dvd_iff_of_forall_intVal_isUnit (fun k ↦ Or.inl (hg_one k))).mpr hg_ord
        rcases hf_irr.isUnit_or_isUnit hfq with hgu | hqu
        · rw [isUnit_iff] at hgu
          exact hgu.1 a (mem_zeroSet_iff.mp (hg_zero ▸ mem_singleton a))
        · rw [isUnit_iff] at hqu
          have hq_n : q.intVal n = f.intVal n := by
            have := congrArg (fun h : IntValuedEntire ↦ h.intVal n) hfq
            rw [intVal_mul, hg_one n, one_mul] at this
            exact this.symm
          have := hqu.2 n
          rw [hq_n] at this
          exact hpn.not_isUnit (Int.isUnit_iff.mpr this)
      refine ⟨hfz_nz, n, ⟨hpn, hrest⟩, fun m ⟨hpm, _⟩ ↦ ?_⟩
      by_contra hmn
      exact htwo m n hmn hpm hpn
    · right
      push Not at hex_prime
      have hint_u : ∀ k : ℤ, f.intVal k = 1 ∨ f.intVal k = -1 := fun k ↦
        (hint_irr_or_unit k).resolve_left (hex_prime k)
      have hex_zero : ∃ a : ℂ, f a = 0 := by
        by_contra hnz
        push Not at hnz
        exact hnu (isUnit_iff.mpr ⟨hnz, hint_u⟩)
      obtain ⟨a, ha⟩ := hex_zero
      have ha_nint : a ∉ Set.range ((↑) : ℤ → ℂ) := by
        rintro ⟨k, rfl⟩
        have hfk0 : f.intVal k = 0 := intVal_eq_zero_iff.mpr ha
        rcases hint_u k with h | h <;> omega
      obtain ⟨g, hg_zero, hg_ord_a, hg_ord_ne, hg_one⟩ :=
        exists_simple_zero_unit_on_int a (fun k hk ↦ ha_nint ⟨k, hk.symm⟩)
      have hg_ord : ∀ z : ℂ, g.orderAt z ≤ f.orderAt z := fun z ↦ by
        rcases eq_or_ne z a with rfl | hza
        · rw [hg_ord_a]
          exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr ha)
        · rw [hg_ord_ne z hza]; exact bot_le
      obtain ⟨q, hfq⟩ :=
        (dvd_iff_of_forall_intVal_isUnit (fun k ↦ Or.inl (hg_one k))).mpr hg_ord
      have hgu : ¬ IsUnit g := fun hu ↦
        (isUnit_iff.mp hu).1 a (mem_zeroSet_iff.mp (hg_zero ▸ mem_singleton a))
      have hqu : IsUnit q := (hf_irr.isUnit_or_isUnit hfq).resolve_left hgu
      have hq_nz : ∀ z : ℂ, q z ≠ 0 := (isUnit_iff.mp hqu).1
      refine ⟨⟨a, ha_nint, ?_, ?_⟩, hint_u⟩
      · ext z
        rw [mem_zeroSet_iff, hfq, mul_apply, mul_eq_zero, or_iff_left (hq_nz z),
          ← mem_zeroSet_iff, hg_zero, mem_singleton_iff]
      · rw [hfq, orderAt_mul, hg_ord_a, orderAt_eq_zero_iff.mpr (hq_nz a), add_zero]
  · rintro (⟨hfz_nz, n, ⟨hpn, hrest⟩, _⟩ | ⟨⟨a, ha_nint, hzero, hord⟩, hint_u⟩)
    · refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
      · exact hpn.not_isUnit (Int.isUnit_iff.mpr ((isUnit_iff.mp hu).2 n))
      · have hp_int : ∀ k : ℤ, p.intVal k ∣ f.intVal k := fun k ↦
          ⟨q.intVal k, by rw [← intVal_mul, ← hpq]⟩
        have hp_n : p.intVal n * q.intVal n = f.intVal n := by
          rw [← intVal_mul, ← hpq]
        rcases (_root_.irreducible_iff_prime.mpr hpn).isUnit_or_isUnit hp_n.symm with
            hpu | hqu
        · left
          refine isUnit_iff.mpr ⟨fun z hz ↦ hfz_nz z (by rw [hpq, mul_apply, hz, zero_mul]),
            fun k ↦ ?_⟩
          by_cases hkn : k = n
          · subst hkn; exact Int.isUnit_iff.mp hpu
          · have hfk : f.intVal k = 1 ∨ f.intVal k = -1 := hrest k hkn
            have hdvd : p.intVal k ∣ 1 := by
              rcases hfk with h | h
              · exact h ▸ hp_int k
              · exact Int.dvd_neg.mp (h ▸ hp_int k)
            exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
        · right
          refine isUnit_iff.mpr ⟨fun z hz ↦ hfz_nz z (by rw [hpq, mul_apply, hz, mul_zero]),
            fun k ↦ ?_⟩
          have hq_int : q.intVal k ∣ f.intVal k :=
            ⟨p.intVal k, by rw [mul_comm, ← intVal_mul, ← hpq]⟩
          by_cases hkn : k = n
          · subst hkn; exact Int.isUnit_iff.mp hqu
          · have hfk : f.intVal k = 1 ∨ f.intVal k = -1 := hrest k hkn
            have hdvd : q.intVal k ∣ 1 := by
              rcases hfk with h | h
              · exact h ▸ hq_int
              · exact Int.dvd_neg.mp (h ▸ hq_int)
            exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    · refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
      · exact (isUnit_iff.mp hu).1 a (mem_zeroSet_iff.mp (hzero ▸ mem_singleton a))
      · have hpq_ord : p.orderAt a + q.orderAt a = 1 := by
          rw [← orderAt_mul, ← hpq, hord]
        have hp_unit_int : ∀ k : ℤ, p.intVal k = 1 ∨ p.intVal k = -1 := fun k ↦ by
          have hdvd : p.intVal k ∣ f.intVal k := ⟨q.intVal k, by rw [← intVal_mul, ← hpq]⟩
          rcases hint_u k with h | h
          · exact Int.isUnit_iff.mp (isUnit_of_dvd_one (h ▸ hdvd))
          · exact Int.isUnit_iff.mp (isUnit_of_dvd_one (Int.dvd_neg.mp (h ▸ hdvd)))
        have hq_unit_int : ∀ k : ℤ, q.intVal k = 1 ∨ q.intVal k = -1 := fun k ↦ by
          have hdvd : q.intVal k ∣ f.intVal k :=
            ⟨p.intVal k, by rw [mul_comm, ← intVal_mul, ← hpq]⟩
          rcases hint_u k with h | h
          · exact Int.isUnit_iff.mp (isUnit_of_dvd_one (h ▸ hdvd))
          · exact Int.isUnit_iff.mp (isUnit_of_dvd_one (Int.dvd_neg.mp (h ▸ hdvd)))
        have hf0 : f ≠ 0 := by
          intro h0
          have := hzero ▸ mem_zeroSet_iff.mpr (by rw [h0, zero_apply] : f (a + 1) = 0)
          norm_num at this
        have hp0 : p ≠ 0 := fun h0 ↦ hf0 (by rw [hpq, h0, zero_mul])
        have hq0 : q ≠ 0 := fun h0 ↦ hf0 (by rw [hpq, h0, mul_zero])
        have hother_nz : ∀ z : ℂ, z ≠ a → f z ≠ 0 := fun z hza hz0 ↦
          hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr hz0))
        obtain ⟨np, hnp⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hp0 a)
        obtain ⟨nq, hnq⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hq0 a)
        have hadd1 : np + nq = 1 := WithTop.coe_injective (by
          have h1 := hpq_ord; rw [← hnp, ← hnq] at h1; exact_mod_cast h1)
        rcases (by omega : np = 0 ∨ nq = 0) with h0 | h0
        · left
          refine isUnit_iff.mpr ⟨fun z ↦ ?_, hp_unit_int⟩
          rcases eq_or_ne z a with rfl | hza
          · rw [← orderAt_eq_zero_iff, ← hnp, h0, Nat.cast_zero]
          · exact fun hpz ↦ hother_nz z hza (by rw [hpq, mul_apply, hpz, zero_mul])
        · right
          refine isUnit_iff.mpr ⟨fun z ↦ ?_, hq_unit_int⟩
          rcases eq_or_ne z a with rfl | hza
          · rw [← orderAt_eq_zero_iff, ← hnq, h0, Nat.cast_zero]
          · exact fun hqz ↦ hother_nz z hza (by rw [hpq, mul_apply, hqz, mul_zero])

/-- Constructs an irreducible element of $\mathfrak{A}$ that is nowhere vanishing on
$\mathbb{C}$, takes value $p$ at $n \in \mathbb{Z}$, and takes value $1$ at all $k \neq n$. -/
theorem exists_irred_intPrime (n : ℤ) {p : ℤ} (hp : Prime p) :
    ∃ δ : IntValuedEntire,
      (∀ z : ℂ, δ z ≠ 0) ∧ δ.intVal n = p ∧ (∀ k : ℤ, k ≠ n → δ.intVal k = 1) ∧
      Irreducible δ := by
  obtain ⟨δ₀, hδ₀_nz, hδ₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun k ↦ ((if k = n then p else 1 : ℤ) : ℂ)) (fun k ↦ by
      split_ifs
      · exact Int.cast_ne_zero.mpr hp.ne_zero
      · norm_num)
  let δ : IntValuedEntire := ⟨δ₀, fun k ↦ ⟨if k = n then p else 1, hδ₀_eq k⟩⟩
  have hδ_to : δ.toEntire = δ₀ := rfl
  have hδ_apply : ∀ z : ℂ, δ z = δ₀ z := fun z ↦ by rw [← coe_toEntire, hδ_to]
  have hδ_val : ∀ k : ℤ, δ.intVal k = if k = n then p else 1 := fun k ↦
    intVal_eq_iff.mpr (by rw [hδ_apply]; exact hδ₀_eq k)
  refine ⟨δ, fun z ↦ by rw [hδ_apply]; exact hδ₀_nz z, by simp only [hδ_val, ↓reduceIte],
    fun k hk ↦ by simp only [hδ_val, hk, ↓reduceIte], ?_⟩
  rw [irreducible_iff]
  left
  refine ⟨fun z ↦ by rw [hδ_apply]; exact hδ₀_nz z, n,
    ⟨by simp only [hδ_val, ↓reduceIte]; exact hp, fun k hk ↦ Or.inl (by
      simp only [hδ_val, hk, ↓reduceIte])⟩, fun m ⟨hpm, _⟩ ↦ ?_⟩
  by_contra hmn
  simp only [hδ_val, hmn, ↓reduceIte] at hpm
  exact hpm.not_isUnit isUnit_one

/-- Constructs an irreducible element of $\mathfrak{A}$ having a unique simple zero at
$a \in \mathbb{C} \setminus \mathbb{Z}$ and taking value $1$ on $\mathbb{Z}$. -/
theorem exists_irred_zero (a : ℂ) (ha : ∀ k : ℤ, a ≠ k) :
    ∃ δ : IntValuedEntire,
      δ.zeroSet = {a} ∧ δ.orderAt a = 1 ∧ (∀ k : ℤ, δ.intVal k = 1) ∧ Irreducible δ := by
  obtain ⟨δ, hδ_zero, hδ_ord, _, hδ_val⟩ := exists_simple_zero_unit_on_int a ha
  refine ⟨δ, hδ_zero, hδ_ord, hδ_val, ?_⟩
  rw [irreducible_iff]
  right
  refine ⟨⟨a, fun ⟨k, hk⟩ ↦ ha k hk.symm, hδ_zero, hδ_ord⟩, fun k ↦ Or.inl (hδ_val k)⟩

/-- **Corollary 2.4** (`arXiv:2110.12872`): the prime elements of $\mathfrak{A}$ are precisely
the irreducible elements. -/
theorem prime_iff_irreducible {f : IntValuedEntire} : Prime f ↔ Irreducible f := by
  refine ⟨Prime.irreducible, fun hf_irr ↦ ?_⟩
  have hf0 : f ≠ 0 := hf_irr.ne_zero
  rcases irreducible_iff.mp hf_irr with
      ⟨hf_nz, n, ⟨hpn, hrest⟩, _⟩ | ⟨⟨a, _, hzero, hord⟩, hint_u⟩
  · refine ⟨hf0, hf_irr.not_isUnit, fun g h hdvd ↦ ?_⟩
    have hg_or_hh : f.intVal n ∣ g.intVal n ∨ f.intVal n ∣ h.intVal n :=
      hpn.dvd_or_dvd (by
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨q.intVal n, by rw [← intVal_mul, hq, intVal_mul]⟩)
    have hfn_nz : ∀ k : ℤ, f.intVal k ≠ 0 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; exact hpn.ne_zero
      · rcases hrest k hkn with h | h <;> omega
    rcases hg_or_hh with hg_n | hh_n
    · left
      refine (dvd_iff_of_forall_intVal_ne_zero hfn_nz).mpr
        ⟨fun z ↦ by rw [orderAt_eq_zero_iff.mpr (hf_nz z)]; exact bot_le, fun k ↦ ?_⟩
      by_cases hkn : k = n
      · rwa [hkn]
      · rcases hrest k hkn with h1 | h1
        · rw [h1]; exact one_dvd _
        · rw [h1]; exact neg_dvd.mpr (one_dvd _)
    · right
      refine (dvd_iff_of_forall_intVal_ne_zero hfn_nz).mpr
        ⟨fun z ↦ by rw [orderAt_eq_zero_iff.mpr (hf_nz z)]; exact bot_le, fun k ↦ ?_⟩
      by_cases hkn : k = n
      · rwa [hkn]
      · rcases hrest k hkn with h1 | h1
        · rw [h1]; exact one_dvd _
        · rw [h1]; exact neg_dvd.mpr (one_dvd _)
  · refine ⟨hf0, hf_irr.not_isUnit, fun g h ⟨q, hq⟩ ↦ ?_⟩
    have hfa : f a = 0 := mem_zeroSet_iff.mp (hzero ▸ mem_singleton a)
    have ha_mul : g a * h a = 0 := by
      have := congrArg (fun u : IntValuedEntire ↦ u a) hq
      simpa [hfa, mul_apply] using this.symm
    have hfz_nz : ∀ z : ℂ, z ≠ a → f z ≠ 0 := fun z hza hz0 ↦
      hza (mem_singleton_iff.mp (hzero ▸ mem_zeroSet_iff.mpr hz0))
    rcases mul_eq_zero.mp ha_mul with hga | hha
    · left
      refine (dvd_iff_of_forall_intVal_isUnit hint_u).mpr fun z ↦ ?_
      rcases eq_or_ne z a with rfl | hza
      · rw [hord]; exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hga)
      · rw [orderAt_eq_zero_iff.mpr (hfz_nz z hza)]; exact bot_le
    · right
      refine (dvd_iff_of_forall_intVal_isUnit hint_u).mpr fun z ↦ ?_
      rcases eq_or_ne z a with rfl | hza
      · rw [hord]; exact Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hha)
      · rw [orderAt_eq_zero_iff.mpr (hfz_nz z hza)]; exact bot_le

end IrreducibleAndPrime

section NonFactorialAndNonNoetherian

/-- **Proposition 2.5** (`arXiv:2110.12872`): the ring $\mathfrak{A}$ is not a unique
factorization domain. -/
theorem not_uniqueFactorizationMonoid : ¬ UniqueFactorizationMonoid IntValuedEntire := by
  classical
  intro hufd
  have hcoord0 : coord ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : IntValuedEntire ↦ f 1) h0
    simp at this
  let F := UniqueFactorizationMonoid.factors coord
  have hdvd_ex : ∀ p : ℕ, Nat.Prime p →
      ∃ δ : IntValuedEntire, Irreducible δ ∧ δ ∣ coord ∧
        δ.intVal (p : ℤ) = p ∧ ∀ k : ℤ, k ≠ p → δ.intVal k = 1 := by
    intro p hp
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    obtain ⟨δ, hδ_nz, hδ_p, hδ_rest, hδ_irr⟩ := exists_irred_intPrime (p : ℤ) hp_int
    refine ⟨δ, hδ_irr, ?_, hδ_p, hδ_rest⟩
    exact (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
      by_cases hkp : k = p
      · subst hkp; rw [hδ_p]; exact_mod_cast hp.ne_zero
      · rw [hδ_rest k hkp]; exact one_ne_zero)).mpr
        ⟨fun z ↦ by rw [orderAt_eq_zero_iff.mpr (hδ_nz z)]; exact bot_le, fun k ↦ by
          by_cases hkp : k = p
          · subst hkp; rw [hδ_p, intVal_coord]
          · rw [hδ_rest k hkp]; exact one_dvd _⟩
  let mapPrime : {p : ℕ // Nat.Prime p} → {q : IntValuedEntire // q ∈ F.toFinset} :=
    fun ⟨p, hp⟩ ↦
      let h := hdvd_ex p hp
      let hex := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hcoord0 h.choose_spec.1
        h.choose_spec.2.1
      ⟨hex.choose, Multiset.mem_toFinset.mpr hex.choose_spec.1⟩
  have hinj : Function.Injective mapPrime := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
    have h₁ := (UniqueFactorizationMonoid.exists_mem_factors_of_dvd hcoord0
      (hdvd_ex p hp).choose_spec.1 (hdvd_ex p hp).choose_spec.2.1).choose_spec.2
    have h₂ := (UniqueFactorizationMonoid.exists_mem_factors_of_dvd hcoord0
      (hdvd_ex q hq).choose_spec.1 (hdvd_ex q hq).choose_spec.2.1).choose_spec.2
    have heqv : (mapPrime ⟨p, hp⟩).1 = (mapPrime ⟨q, hq⟩).1 := congrArg Subtype.val heq
    have h₁' : Associated (hdvd_ex p hp).choose (mapPrime ⟨p, hp⟩).1 := h₁
    have h₂' : Associated (hdvd_ex q hq).choose (mapPrime ⟨q, hq⟩).1 := h₂
    have hass : Associated (hdvd_ex p hp).choose (hdvd_ex q hq).choose :=
      h₁'.trans (heqv ▸ h₂'.symm)
    obtain ⟨u, hu⟩ := hass
    have hu_n : (u : IntValuedEntire).intVal (p : ℤ) = 1 ∨
        (u : IntValuedEntire).intVal (p : ℤ) = -1 := (isUnit_iff.mp u.isUnit).2 (p : ℤ)
    have hval := congrArg (fun g : IntValuedEntire ↦ g.intVal (p : ℤ)) hu
    rw [intVal_mul, (hdvd_ex p hp).choose_spec.2.2.1] at hval
    by_contra hpq
    have hpq_int : (p : ℤ) ≠ q := fun h ↦ hpq (Subtype.ext (by exact_mod_cast h))
    rw [(hdvd_ex q hq).choose_spec.2.2.2 (p : ℤ) hpq_int] at hval
    have hp2 : 2 ≤ p := hp.two_le
    rcases hu_n with h1 | h1 <;> rw [h1] at hval <;> omega
  have hfin : Finite {p : ℕ // Nat.Prime p} := Finite.of_injective mapPrime hinj
  have hinf : ({p : ℕ | Nat.Prime p} : Set ℕ).Infinite := Nat.infinite_setOfPred_prime
  exact hinf (Set.finite_coe_iff.mp hfin)

/-- **Proposition 2.6** (`arXiv:2110.12872`): the ring $\mathfrak{A}$ is not Noetherian. -/
theorem not_isNoetherianRing : ¬ IsNoetherianRing IntValuedEntire := by
  intro hnoeth
  have hg_ex : ∀ n : ℕ, ∃ g : IntValuedEntire,
      (∀ z : ℂ, g z ≠ 0) ∧ ∀ k : ℤ, g.intVal k = if (n : ℤ) ≤ k then 2 else 1 := by
    intro n
    obtain ⟨g₀, hg₀_nz, hg₀_eq⟩ := exists_isUnit_entire_apply_int_eq
      (a := fun k ↦ ((if (n : ℤ) ≤ k then (2 : ℤ) else 1 : ℤ) : ℂ)) (fun k ↦ by
        split_ifs <;> norm_num)
    let g : IntValuedEntire := ⟨g₀, fun k ↦ ⟨if (n : ℤ) ≤ k then 2 else 1, hg₀_eq k⟩⟩
    have hg_to : g.toEntire = g₀ := rfl
    have hg_apply : ∀ z : ℂ, g z = g₀ z := fun z ↦ by rw [← coe_toEntire, hg_to]
    exact ⟨g, fun z ↦ by rw [hg_apply]; exact hg₀_nz z,
      fun k ↦ intVal_eq_iff.mpr (by rw [hg_apply]; exact hg₀_eq k)⟩
  choose g hg_nz hg_val using hg_ex
  have hdvd : ∀ n : ℕ, g (n + 1) ∣ g n := by
    intro n
    refine (dvd_iff_of_forall_intVal_ne_zero (fun k ↦ by
      rw [hg_val]; split_ifs <;> norm_num)).mpr
        ⟨fun z ↦ by rw [orderAt_eq_zero_iff.mpr (hg_nz (n + 1) z)]; exact bot_le, fun k ↦ by
          rw [hg_val, hg_val]
          split_ifs with hk1 hk2
          · exact dvd_refl _
          · omega
          · exact one_dvd _
          · exact dvd_refl _⟩
  let chain : ℕ →o Ideal IntValuedEntire :=
    { toFun := fun n ↦ Ideal.span {g n}
      monotone' := monotone_nat_of_le_succ fun n ↦
        Ideal.span_singleton_le_span_singleton.mpr (hdvd n) }
  rw [isNoetherianRing_iff, monotone_stabilizes_iff_noetherian.symm] at hnoeth
  obtain ⟨N, hN⟩ := hnoeth chain
  have heq : Ideal.span {g N} = Ideal.span {g (N + 1)} := hN (N + 1) (Nat.le_succ N)
  have hmem : g (N + 1) ∈ Ideal.span {g N} :=
    heq ▸ Ideal.mem_span_singleton_self (g (N + 1))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hval := congrArg (fun h : IntValuedEntire ↦ h.intVal (N : ℤ)) hq
  rw [intVal_mul, hg_val (N + 1) (N : ℤ), hg_val N (N : ℤ)] at hval
  simp only [Nat.cast_add, Nat.cast_one, add_le_iff_nonpos_right, ↓reduceIte, le_refl] at hval
  omega

end NonFactorialAndNonNoetherian

end IntValuedEntire

end Papers.arxiv_2110_12872

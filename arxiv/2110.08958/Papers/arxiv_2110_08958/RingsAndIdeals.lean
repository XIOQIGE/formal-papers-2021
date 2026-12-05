module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Maliar, "A bottom-up approach to
   Hilbert's Basis Theorem", arXiv:2110.08958, https://arxiv.org/abs/2110.08958. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Rings, Ideals, Prime Ideals, and Noetherian Conditions

This module formalizes Section 2 ("Rings and ideals") of Marc Maliar's *A bottom-up approach to
Hilbert's Basis Theorem* (`arXiv:2110.08958`), establishing elementary properties of commutative
rings, ideals, quotient-kernel characterizations, prime ideals, and equivalent formulations of
the Noetherian condition.

## Main declarations

- `Papers.arxiv_2110_08958.subsingleton_iff_one_eq_zero`: a ring is trivial iff `1 = 0`.
- `Papers.arxiv_2110_08958.isField_iff_exists_mul_inv`: a commutative ring is a field iff
  `1 ≠ 0` and every nonzero element has a multiplicative inverse.
- `Papers.arxiv_2110_08958.idealOfSubset`: construction of an `Ideal R` from a subset closed
  under `0`, `+`, and left ring multiplication.
- `Papers.arxiv_2110_08958.int_ideal_eq_principal`: every ideal of `ℤ` is principal of the
  form `(z)`.
- `Papers.arxiv_2110_08958.isField_iff_two_ideals`: a commutative ring is a field iff it has
  exactly two ideals, `⊥` and `⊤`.
- `Papers.arxiv_2110_08958.one_mem_ideal_iff_eq_top`: `1 ∈ I ↔ I = ⊤` for an ideal `I`.
- `Papers.arxiv_2110_08958.ideal_iff_exists_ringHom_ker`: every ideal is the kernel of a ring
  homomorphism, and conversely every kernel of a ring homomorphism is an ideal.
- `Papers.arxiv_2110_08958.int_ideal_isPrime_iff`: classification of prime ideals of `ℤ`.
- `Papers.arxiv_2110_08958.isPrime_iff_exists_domain_ker`: an ideal is prime iff it is the
  kernel of a ring homomorphism into an integral domain.
- `Papers.arxiv_2110_08958.noetherian_tfae`: equivalence of finite generation of ideals, the
  ascending chain condition on ideals, and the maximal condition on nonempty families of ideals.

## Source correspondence

- Section 2.1: `subsingleton_iff_one_eq_zero`, `isField_iff_exists_mul_inv`.
- Section 2.2: `idealOfSubset`, `ideal_neg_mem`,
  `ideal_nonempty`, `principalIntIdeal_carrier`, `int_ideal_eq_principal`,
  `field_ideal_eq_bot_or_top`, `isField_iff_two_ideals`, `one_mem_ideal_iff_eq_top`.
- Section 2.3: `ideal_iff_exists_ringHom_ker`,
  `ker_intCastRingHom_zmod`, `ker_ringHom_id`, `ker_to_punit`.
- Section 2.4: `ideal_span_self`,
  `ideal_span_one`, `int_ideal_isPrime_iff`, `isPrime_iff_exists_domain_ker`.
- Section 2.5: `int_isNoetherianRing`, `noetherian_tfae`.

## Formalization notes

None for the results in this module; see `README.md#formalization-notes` for minor
statement discrepancies in Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2110_08958

section RingsAndFields

/-- A ring has at most one element if and only if `1 = 0`. -/
theorem subsingleton_iff_one_eq_zero (R : Type*) [Ring R] :
    Subsingleton R ↔ (1 : R) = 0 := by
  constructor
  · intro _
    exact Subsingleton.elim 1 0
  · intro h10
    refine ⟨fun a b ↦ ?_⟩
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * 0 := by rw [h10]
      _ = 0 := mul_zero a
      _ = b * 0 := (mul_zero b).symm
      _ = b * 1 := by rw [h10]
      _ = b := mul_one b

/-- A commutative ring is a field if and only if `1 ≠ 0` and every nonzero element admits a
multiplicative inverse. -/
theorem isField_iff_exists_mul_inv (R : Type*) [CommRing R] :
    IsField R ↔ (1 : R) ≠ 0 ∧ ∀ a : R, a ≠ 0 → ∃ b : R, a * b = 1 := by
  constructor
  · intro hF
    refine ⟨?_, fun a ha ↦ hF.mul_inv_cancel ha⟩
    rcases hF.exists_pair_ne with ⟨x, y, hxy⟩
    intro h10
    apply hxy
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * 0 := by rw [h10]
      _ = 0 := mul_zero x
      _ = y * 0 := (mul_zero y).symm
      _ = y * 1 := by rw [h10]
      _ = y := mul_one y
  · rintro ⟨h10, hinv⟩
    exact ⟨⟨1, 0, h10⟩, mul_comm, fun {a} ha ↦ hinv a ha⟩

end RingsAndFields

section Ideals

universe u

variable {R : Type u} [CommRing R]

/-- Construct an ideal of a commutative ring from a subset containing `0` and closed under
addition and left multiplication by ring elements. -/
def idealOfSubset (S : Set R) (h0 : (0 : R) ∈ S)
    (hadd : ∀ {a b : R}, a ∈ S → b ∈ S → a + b ∈ S)
    (hmul : ∀ (r : R) {a : R}, a ∈ S → r * a ∈ S) : Ideal R where
  carrier := S
  zero_mem' := h0
  add_mem' := hadd
  smul_mem' r _ ha := by
    rw [smul_eq_mul]
    exact hmul r ha

@[simp]
theorem coe_idealOfSubset (S : Set R) (h0 : (0 : R) ∈ S)
    (hadd : ∀ {a b : R}, a ∈ S → b ∈ S → a + b ∈ S)
    (hmul : ∀ (r : R) {a : R}, a ∈ S → r * a ∈ S) :
    (idealOfSubset S h0 hadd hmul : Set R) = S :=
  rfl

/-- Every ideal contains the additive inverse of each of its elements via multiplication by `-1`. -/
theorem ideal_neg_mem (I : Ideal R) {x : R} (hx : x ∈ I) : -x ∈ I := by
  have h : x * (-1 : R) ∈ I := I.mul_mem_right (-1) hx
  simpa using h

/-- Every ideal is nonempty because it contains `0`. -/
theorem ideal_nonempty (I : Ideal R) : (I : Set R).Nonempty :=
  ⟨0, I.zero_mem⟩

/-- In a commutative ring, `1 ∈ I` if and only if `I = ⊤`. -/
theorem one_mem_ideal_iff_eq_top (I : Ideal R) : (1 : R) ∈ I ↔ I = ⊤ :=
  (Ideal.eq_top_iff_one I).symm

/-- Every ideal of `R` is the kernel of a ring homomorphism out of `R`, and conversely the kernel
of any ring homomorphism out of `R` is an ideal of `R`. -/
theorem ideal_iff_exists_ringHom_ker (S : Set R) :
    (∃ I : Ideal R, (I : Set R) = S) ↔
      ∃ (T : Type u) (_ : CommRing T) (φ : R →+* T), (RingHom.ker φ : Set R) = S := by
  constructor
  · rintro ⟨I, rfl⟩
    refine ⟨R ⧸ I, inferInstance, Ideal.Quotient.mk I, ?_⟩
    ext x
    simp
  · rintro ⟨T, _, φ, rfl⟩
    exact ⟨RingHom.ker φ, rfl⟩

/-- The kernel of the identity ring homomorphism on `R` is the zero ideal `⊥`. -/
theorem ker_ringHom_id : RingHom.ker (RingHom.id R) = ⊥ := by
  ext x
  simp

/-- The trivial ring homomorphism from `R` to the zero ring `PUnit`. -/
def toPUnitRingHom : R →+* PUnit where
  toFun _ := ()
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The kernel of the ring homomorphism from `R` to the zero ring `PUnit` is `⊤`. -/
theorem ker_to_punit : RingHom.ker (toPUnitRingHom (R := R)) = ⊤ := by
  ext x
  simp [toPUnitRingHom]

/-- Every ideal is generated by its own underlying set. -/
theorem ideal_span_self (I : Ideal R) : Ideal.span (I : Set R) = I :=
  Ideal.span_eq I

/-- The ideal generated by `{1}` is the whole ring `⊤`. -/
theorem ideal_span_one : Ideal.span ({(1 : R)} : Set R) = ⊤ :=
  Ideal.span_singleton_one

end Ideals

section IntAndFieldIdeals

/-- For any integer `z`, the carrier of the principal ideal `(z)` in `ℤ` is `{z * r | r : ℤ}`. -/
theorem principalIntIdeal_carrier (z : ℤ) :
    (Ideal.span ({z} : Set ℤ) : Set ℤ) = {x : ℤ | ∃ r : ℤ, x = z * r} := by
  ext x
  simp [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

/-- Every ideal of `ℤ` is generated by a single integer `z`. -/
theorem int_ideal_eq_principal (I : Ideal ℤ) :
    ∃ z : ℤ, I = Ideal.span ({z} : Set ℤ) ∧
      (I : Set ℤ) = {x : ℤ | ∃ r : ℤ, x = z * r} := by
  obtain ⟨z, rfl⟩ := IsPrincipalIdealRing.principal I
  exact ⟨z, rfl, principalIntIdeal_carrier z⟩

/-- The only ideals of a field `k` are `⊥` and `⊤`. -/
theorem field_ideal_eq_bot_or_top (k : Type*) [Field k] (I : Ideal k) :
    I = ⊥ ∨ I = ⊤ :=
  Ideal.eq_bot_or_top I

/-- A commutative ring is a field if and only if `⊥ ≠ ⊤` and every ideal equals `⊥` or `⊤`. -/
theorem isField_iff_two_ideals (R : Type*) [CommRing R] :
    IsField R ↔ (⊥ : Ideal R) ≠ ⊤ ∧ ∀ I : Ideal R, I = ⊥ ∨ I = ⊤ := by
  constructor
  · intro hF
    let : Field R := hF.toField
    refine ⟨bot_ne_top, fun I ↦ Ideal.eq_bot_or_top I⟩
  · rintro ⟨hbot, hideals⟩
    have hnt : Nontrivial R := by
      rw [nontrivial_iff]
      refine ⟨0, 1, fun h01 ↦ hbot ?_⟩
      rw [eq_top_iff]
      intro x _
      have hx : x = 0 := by
        calc
          x = x * 1 := (mul_one x).symm
          _ = x * 0 := by rw [← h01]
          _ = 0 := mul_zero x
      rw [hx]
      exact Submodule.zero_mem ⊥
    refine ⟨exists_pair_ne R, mul_comm, fun {a} ha ↦ ?_⟩
    have hspan_ne_bot : Ideal.span ({a} : Set R) ≠ ⊥ := by
      intro h0
      have ha0 : a ∈ (⊥ : Ideal R) := h0 ▸ Ideal.subset_span (Set.mem_singleton a)
      exact ha (Ideal.mem_bot.mp ha0)
    have hspan_eq_top : Ideal.span ({a} : Set R) = ⊤ :=
      (hideals (Ideal.span ({a} : Set R))).resolve_left hspan_ne_bot
    have h1 : (1 : R) ∈ Ideal.span ({a} : Set R) := hspan_eq_top ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨b, hb⟩
    exact ⟨b, hb.symm⟩

/-- For any natural number `n`, the kernel of the canonical homomorphism `ℤ →+* ZMod n` is the
principal ideal `(n)`. -/
theorem ker_intCastRingHom_zmod (n : ℕ) :
    RingHom.ker (Int.castRingHom (ZMod n)) = Ideal.span ({(n : ℤ)} : Set ℤ) := by
  ext z
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]

end IntAndFieldIdeals

section PrimeIdeals

universe u

/-- An ideal of `ℤ` is prime if and only if it is the zero ideal `⊥` or is generated by a prime
natural number `p`. -/
theorem int_ideal_isPrime_iff (I : Ideal ℤ) :
    I.IsPrime ↔ I = ⊥ ∨ ∃ p : ℕ, p.Prime ∧ I = Ideal.span ({(p : ℤ)} : Set ℤ) := by
  constructor
  · intro hI
    obtain ⟨z, rfl, _⟩ := int_ideal_eq_principal I
    by_cases hz : z = 0
    · left
      subst hz
      simp
    · right
      refine ⟨z.natAbs, ?_, ?_⟩
      · rw [← Int.prime_iff_natAbs_prime]
        exact (Ideal.span_singleton_prime hz).mp hI
      · rw [Ideal.span_singleton_eq_span_singleton]
        exact Int.associated_natAbs z
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · infer_instance
    · rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
      exact Nat.prime_iff_prime_int.mp hp

/-- An ideal `I` of a commutative ring `R` is prime if and only if `I` is the kernel of a ring
homomorphism from `R` to an integral domain `S`. -/
theorem isPrime_iff_exists_domain_ker {R : Type u} [CommRing R] (I : Ideal R) :
    I.IsPrime ↔
      ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (φ : R →+* S), RingHom.ker φ = I := by
  constructor
  · intro hI
    refine ⟨R ⧸ I, inferInstance, Ideal.Quotient.isDomain I, Ideal.Quotient.mk I, ?_⟩
    ext x
    simp
  · rintro ⟨S, _, _, φ, rfl⟩
    exact RingHom.ker_isPrime φ

end PrimeIdeals

section NoetherianConditions

/-- The ring of integers `ℤ` is Noetherian. -/
theorem int_isNoetherianRing : IsNoetherianRing ℤ :=
  inferInstance

/-- Equivalence of three characterizations of Noetherian commutative rings:
1. every ideal is finitely generated;
2. every ascending chain of ideals eventually stabilizes;
3. every nonempty set of ideals has a maximal element with respect to inclusion. -/
theorem noetherian_tfae (R : Type*) [CommRing R] :
    List.TFAE
      [ IsNoetherianRing R,
        ∀ c : ℕ →o Ideal R, ∃ l : ℕ, ∀ k ≥ l, c l = c k,
        ∀ S : Set (Ideal R), S.Nonempty → ∃ M ∈ S, ∀ J ∈ S, M ≤ J → M = J ] := by
  tfae_have 1 → 2 := by
    intro hR c
    exact monotone_stabilizes_iff_noetherian.mpr hR c
  tfae_have 2 → 3 := by
    intro hacc S hS
    by_contra hmax
    push Not at hmax
    choose f hfS hMlt hfne using hmax
    have hstep : ∀ I ∈ S, ∃ J ∈ S, I < J := fun I hI ↦
      ⟨f I hI, hfS I hI, lt_of_le_of_ne (hMlt I hI) (hfne I hI)⟩
    obtain ⟨I₀, hI₀⟩ := hS
    let seq : ℕ → S := Nat.rec ⟨I₀, hI₀⟩ fun _ prev ↦
      let h := hstep prev.1 prev.2
      ⟨h.choose, h.choose_spec.1⟩
    have hlt : ∀ n : ℕ, (seq n).1 < (seq (n + 1)).1 := fun n ↦
      (hstep (seq n).1 (seq n).2).choose_spec.2
    let c : ℕ →o Ideal R :=
      { toFun := fun n ↦ (seq n).1
        monotone' := monotone_nat_of_le_succ fun n ↦ (hlt n).le }
    obtain ⟨l, hl⟩ := hacc c
    exact (hlt l).ne (hl (l + 1) (Nat.le_succ l))
  tfae_have 3 → 1 := by
    intro hmax
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    let S : Set (Ideal R) := {J : Ideal R | J ≤ I ∧ J.FG}
    have hS : S.Nonempty := ⟨⊥, bot_le, Submodule.fg_bot⟩
    obtain ⟨M, ⟨hMI, hMFG⟩, hMmax⟩ := hmax S hS
    have hMeq : M = I := by
      refine le_antisymm hMI fun x hx ↦ ?_
      let M' : Ideal R := M ⊔ Ideal.span ({x} : Set R)
      have hM'I : M' ≤ I := sup_le hMI (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      have hM'FG : M'.FG := Submodule.FG.sup hMFG (Submodule.fg_span_singleton x)
      have hMM' : M = M' := hMmax M' ⟨hM'I, hM'FG⟩ le_sup_left
      have hxM' : x ∈ M' := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))
      rwa [← hMM'] at hxM'
    rwa [← hMeq]
  tfae_finish

end NoetherianConditions

end Papers.arxiv_2110_08958

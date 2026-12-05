module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therrar Kadri, Mohammad El-Hindi, "On the
   Structure of the Generalized Group of Units", arXiv:2101.00103,
   https://arxiv.org/abs/2101.00103. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Cyclic.ElementaryDivisors
import TauCeti.RingTheory.ZMod.UnitsTwoPow

/-!
# Foundations of the Generalized Group of Units

This module formalizes Sections 1 and 2 of Therrar Kadri and Mohammad El-Hindi, *On the Structure
of the Generalized Group of Units* (`arXiv:2101.00103v1`), under standard Lean axioms.

For a finite commutative ring `R` with identity, `Rˣ` decomposes into a finite product of cyclic
groups `∏ i, ZMod (n i)`. Transporting the product multiplication equips `Rˣ` with a commutative
ring structure `UnitRing R`, and iterating defines `GeneralizedUnits k R` (`U^k(R)`). By
`zmod_pi_ringEquiv_of_addEquiv`, additively isomorphic finite products of nonzero residue rings are
ring-isomorphic, so `UnitRing R` and `GeneralizedUnits k R` are invariant up to ring isomorphism.
Following El-Kassar–Chehade and Kadri–El-Hindi, `IsBooleanRing R` means `R` is nontrivial (`1 ≠ 0`)
and idempotent (`x * x = x`), while `{0}` (`ZMod 1`) is trivial (`Subsingleton`).

## Main declarations

* `exists_ring_of_mulEquiv_multiplicative`, `exists_commRing_of_mulEquiv_multiplicative`,
  `exists_ring_of_addEquiv`, `exists_commRing_of_addEquiv`: ring transport along group isomorphisms.
* `zmod_pi_ringEquiv_of_addEquiv`: additively isomorphic `∏ i, ZMod (n i)` are ring-isomorphic.
* `UnitRing`, `GeneralizedUnits`, `generalizedUnits_prod_ringEquiv`,
  `generalizedUnits_pi_ringEquiv`: canonical carrier and product decompositions.
* `IsBooleanRing`, `subsingleton_units_iff_forall_isIdempotentElem`,
  `exists_isBooleanRing_and_subsingleton_succ_generalizedUnits`: boolean/trivial stabilization.
* `generalizedUnits_one_zmod_two_pow_ringEquiv`,
  `generalizedUnits_one_zmod_odd_prime_pow_ringEquiv`,
  `subsingleton_unitRing_zmod_iff`, `isBooleanRing_unitRing_zmod_iff`,
  `subsingleton_generalizedUnits_two_zmod_iff`, `subsingleton_generalizedUnits_three_zmod_iff`:
  prime-power formulas, `ZMod 338`, and divisibility criteria `n ∣ 24` and `n ∣ 131040`.

## Source correspondence

* Section 1, lines 92–140: `generalizedUnits_succ_of_units_mulEquiv_zmod_pi`, `natCard_units_lt`,
  `exists_isBooleanRing_and_subsingleton_succ_generalizedUnits`.
* Section 2, Lemma 1 (, lines 186–199): `generalizedUnits_one_zmod_two_subsingleton`,
  `generalizedUnits_one_zmod_two_pow_ringEquiv`,
  `generalizedUnits_one_zmod_odd_prime_pow_ringEquiv`.
* Section 2, lines 201–221: `generalizedUnits_zmod_primeFactors_ringEquiv`,
  `subsingleton_unitRing_zmod_iff`, `isBooleanRing_unitRing_zmod_iff`,
  `isBooleanRing_unitRing_zmod_of_mem_four_eight_twelve_twentyFour`.
* Section 2, Theorem 1 (lines 227–231): `exists_ring_of_mulEquiv_multiplicative`,
  `exists_commRing_of_mulEquiv_multiplicative`, `exists_ring_of_addEquiv`,
  `exists_commRing_of_addEquiv`.
* Section 2, Theorem 2 (, lines 250–276): `generalizedUnitsZeroRingEquiv`,
  `generalizedUnits_prod_of_ringEquiv`, `generalizedUnits_pi_of_ringEquiv`,
  `generalizedUnits_pi_addEquiv_of_ringEquiv`, `generalizedUnits_pi_mulEquiv_of_ringEquiv`.
* Section 2, lines 279–300: `zmod338RingEquiv` to `subsingleton_generalizedUnits_four_zmod_338`.
* Section 2, Theorem 3 (lines 306–309) & Theorem 4 (lines 314–341):
  `subsingleton_generalizedUnits_two_zmod_iff`, `subsingleton_generalizedUnits_three_zmod_iff`,
  `generalizedUnits_three_zmod_two_pow_ringEquiv`,
  `generalizedUnits_three_zmod_odd_prime_pow_eq_one`,
  `generalizedUnits_three_zmod_odd_prime_pow_eq_two`,
  `generalizedUnits_three_zmod_odd_prime_pow_ge_three`.

## Formalization Notes

* Section 2, lines 217–221: `"Then U(ℤ_n) is a boolean, when n = 2^2, 2^3, 2^2 × 3 or 2^3 × 3."`
  Sufficiency holds (`isBooleanRing_unitRing_zmod_of_mem_four_eight_twelve_twentyFour`), while the
  complete nonzero boolean set also includes `3` and `6` (`isBooleanRing_unitRing_zmod_iff`:
  `{3, 4, 6, 8, 12, 24}`), matching all non-`{1, 2}` divisors of `24` in Theorem 3.
* Section 2, line 332: the left-hand side writes `U^3(ℤ_{p^a})` while the cases use `\alpha`.
-/

public section

universe u v w

namespace Papers.arxiv_2101_00103

open scoped DirectSum

/-! ### Transporting ring structures along group isomorphisms -/

private def mulEquivMultiplicativeToAddEquiv {G : Type u} {A : Type v} [Mul G] [Add A]
    (e : G ≃* Multiplicative A) : Additive G ≃+ A :=
  ⟨⟨fun x ↦ (e x.toMul).toAdd, fun y ↦ Additive.ofMul (e.symm (Multiplicative.ofAdd y)),
    fun x ↦ e.left_inv x.toMul, fun y ↦ e.right_inv (Multiplicative.ofAdd y)⟩,
   fun x y ↦ e.map_mul' x.toMul y.toMul⟩

private def addEquivToMulEquivMultiplicative {G : Type u} {A : Type v} [Mul G] [Add A]
    (e : Additive G ≃+ A) : G ≃* Multiplicative A :=
  ⟨⟨fun x ↦ Multiplicative.ofAdd (e (Additive.ofMul x)), fun y ↦ (e.symm y.toAdd).toMul,
    fun x ↦ e.left_inv (Additive.ofMul x), fun y ↦ e.right_inv y.toAdd⟩,
   fun x y ↦ e.map_add' (Additive.ofMul x) (Additive.ofMul y)⟩

private abbrev pullBackRingOfAddEquiv {A : Type u} {R : Type v} [AddGroup A] [Ring R]
    (e : A ≃+ R) : Ring A :=
  let _ : One A := ⟨e.symm 1⟩; let _ : Mul A := ⟨fun x y ↦ e.symm (e x * e y)⟩
  let _ : Pow A ℕ := ⟨fun x n ↦ e.symm (e x ^ n)⟩
  let _ : NatCast A := ⟨fun n ↦ e.symm n⟩; let _ : IntCast A := ⟨fun n ↦ e.symm n⟩
  e.injective.ring e (map_zero e) (e.apply_symm_apply 1) (map_add e)
    (fun x y ↦ e.apply_symm_apply (e x * e y)) (map_neg e) (map_sub e)
    (fun n x ↦ map_nsmul e n x) (fun n x ↦ map_zsmul e n x)
    (fun x n ↦ e.apply_symm_apply (e x ^ n)) (fun n ↦ e.apply_symm_apply n)
    (fun n ↦ e.apply_symm_apply n)

private abbrev pullBackCommRingOfAddEquiv {A : Type u} {R : Type v} [AddCommGroup A] [CommRing R]
    (e : A ≃+ R) : CommRing A :=
  let _ : One A := ⟨e.symm 1⟩; let _ : Mul A := ⟨fun x y ↦ e.symm (e x * e y)⟩
  let _ : Pow A ℕ := ⟨fun x n ↦ e.symm (e x ^ n)⟩
  let _ : NatCast A := ⟨fun n ↦ e.symm n⟩; let _ : IntCast A := ⟨fun n ↦ e.symm n⟩
  e.injective.commRing e (map_zero e) (e.apply_symm_apply 1) (map_add e)
    (fun x y ↦ e.apply_symm_apply (e x * e y)) (map_neg e) (map_sub e)
    (fun n x ↦ map_nsmul e n x) (fun n x ↦ map_zsmul e n x)
    (fun x n ↦ e.apply_symm_apply (e x ^ n)) (fun n ↦ e.apply_symm_apply n)
    (fun n ↦ e.apply_symm_apply n)

/-- If an additive group `A` is isomorphic to `(R, +)` for a ring `R`, then `A` admits a ring
structure extending its given additive group structure and ring-isomorphic to `R`. -/
theorem exists_ring_of_addEquiv {A : Type u} {R : Type v} [inst : AddCommGroup A] [Ring R]
    (e : A ≃+ R) :
    ∃ r : Ring A, r.toAddCommGroup = inst ∧ Nonempty (@RingEquiv A R r.toMul _ r.toAdd _) :=
  let r : Ring A := pullBackRingOfAddEquiv e
  ⟨r, rfl, ⟨@RingEquiv.mk A R r.toMul _ r.toAdd _ e.toEquiv
    (fun x y ↦ e.apply_symm_apply (e x * e y)) (map_add e)⟩⟩

/-- Commutative version of `exists_ring_of_addEquiv`. -/
theorem exists_commRing_of_addEquiv {A : Type u} {R : Type v} [inst : AddCommGroup A] [CommRing R]
    (e : A ≃+ R) :
    ∃ r : CommRing A, r.toAddCommGroup = inst ∧ Nonempty (@RingEquiv A R r.toMul _ r.toAdd _) :=
  let r : CommRing A := pullBackCommRingOfAddEquiv e
  ⟨r, rfl, ⟨@RingEquiv.mk A R r.toMul _ r.toAdd _ e.toEquiv
    (fun x y ↦ e.apply_symm_apply (e x * e y)) (map_add e)⟩⟩

/-- If a multiplicative group `(G, *)` is isomorphic to `(R, +)` for a ring `R`, then `Additive G`
admits a ring structure extending `G`'s group operation and ring-isomorphic to `R`. -/
theorem exists_ring_of_mulEquiv_multiplicative {G : Type u} {R : Type v} [Group G] [Ring R]
    (e : G ≃* Multiplicative R) :
    ∃ r : Ring (Additive G), r.toAddGroup = Additive.addGroup ∧
      Nonempty (@RingEquiv (Additive G) R r.toMul _ r.toAdd _) :=
  let eAdd : Additive G ≃+ R := mulEquivMultiplicativeToAddEquiv e
  let r : Ring (Additive G) := pullBackRingOfAddEquiv eAdd
  ⟨r, rfl, ⟨@RingEquiv.mk (Additive G) R r.toMul _ r.toAdd _ eAdd.toEquiv
    (fun x y ↦ eAdd.apply_symm_apply (eAdd x * eAdd y)) (map_add eAdd)⟩⟩

/-- Commutative version of `exists_ring_of_mulEquiv_multiplicative`. -/
theorem exists_commRing_of_mulEquiv_multiplicative {G : Type u} {R : Type v} [CommGroup G]
    [CommRing R] (e : G ≃* Multiplicative R) :
    ∃ r : CommRing (Additive G), r.toAddCommGroup = Additive.addCommGroup ∧
      Nonempty (@RingEquiv (Additive G) R r.toMul _ r.toAdd _) :=
  exists_commRing_of_addEquiv (mulEquivMultiplicativeToAddEquiv e)

/-! ### Uniqueness of ring structure on finite products of cyclic residue rings -/

private def sigmaPiRingEquiv {ι : Type*} {α : ι → Type*} (R : ∀ i, α i → Type*)
    [∀ i j, NonAssocSemiring (R i j)] :
    ((i : ι) → (j : α i) → R i j) ≃+* ((s : Σ i, α i) → R s.1 s.2) :=
  ⟨(Equiv.piCurry R).symm, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private def prodAssocRingEquiv (A : Type u) (B : Type v) (C : Type w)
    [NonAssocSemiring A] [NonAssocSemiring B] [NonAssocSemiring C] :
    (A × B) × C ≃+* A × B × C :=
  ⟨Equiv.prodAssoc A B C, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private def subtypeProdEqEquiv {I : Type*} (P E : I → ℕ) (p e : ℕ) :
    {s : I // (P s, E s) = (p, e)} ≃ {s : {s : I // P s = p} // E s.1 = e} :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s, (Prod.mk.inj hs).1⟩, (Prod.mk.inj hs).2⟩,
   fun ⟨⟨s, hp⟩, he⟩ ↦ ⟨s, Prod.ext hp he⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def primaryComponentPiPowAddEquiv {I : Type*} [Fintype I]
    (P E : I → ℕ) (hP : ∀ s, (P s).Prime) {p : ℕ} (hp : p.Prime) :
    AddCommGroup.primaryComponent ((s : I) → ZMod (P s ^ E s)) p ≃+
      ((s : {s : I // P s = p}) → ZMod (p ^ E s.1)) := by
  classical
  have hmem (x : (s : I) → ZMod (P s ^ E s)) :
      x ∈ AddCommGroup.primaryComponent ((s : I) → ZMod (P s ^ E s)) p ↔
        ∀ s : I, P s ≠ p → x s = 0 := by
    rw [AddCommGroup.mem_primaryComponent]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨k, hk⟩ s hs
      have hxk : (p ^ k : ZMod (P s ^ E s)) * x s = 0 := by
        simpa [nsmul_eq_mul] using congr_fun hk s
      have hcop : Nat.Coprime (p ^ k) (P s ^ E s) :=
        (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
          hs ((Nat.prime_dvd_prime_iff_eq hp (hP s)).mp hdvd).symm).pow k (E s)
      have hu : IsUnit (p ^ k : ZMod (P s ^ E s)) := by
        rw [← Nat.cast_pow, ZMod.isUnit_iff_coprime]; exact hcop
      exact hu.mul_right_eq_zero.mp hxk
    · refine ⟨∑ s : I, E s, ?_⟩; ext s
      by_cases hs : P s = p
      · have hle : E s ≤ ∑ i : I, E i :=
          Finset.single_le_sum (fun i _ ↦ Nat.zero_le (E i)) (Finset.mem_univ s)
        have hcast : ((p ^ (∑ i : I, E i) : ℕ) : ZMod (P s ^ E s)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (hs ▸ pow_dvd_pow p hle)
        have hcast' : (p : ZMod (P s ^ E s)) ^ (∑ i : I, E i) = 0 := by
          simpa only [Nat.cast_pow] using hcast
        simp [nsmul_eq_mul, hcast']
      · simp [hx s hs]
  let castEquiv (s : {s : I // P s = p}) : ZMod (P s.1 ^ E s.1) ≃+* ZMod (p ^ E s.1) :=
    ZMod.ringEquivCongr (by rw [s.2])
  exact
    { toFun := fun x s ↦ castEquiv s (x.1 s.1)
      invFun := fun y ↦
        ⟨fun s ↦ if hs : P s = p then (castEquiv ⟨s, hs⟩).symm (y ⟨s, hs⟩) else 0,
         (hmem _).mpr fun s hs ↦ by split_ifs with hs'; exacts [False.elim (hs hs'), rfl]⟩
      left_inv := fun x ↦ by
        ext s; dsimp only; split_ifs with hs
        · exact (castEquiv ⟨s, hs⟩).symm_apply_apply (x.1 s)
        · exact ((hmem x.1).mp x.2 s hs).symm
      right_inv := fun y ↦ by
        ext ⟨s, hs⟩; dsimp only; split_ifs
        exact (castEquiv ⟨s, hs⟩).apply_symm_apply (y ⟨s, hs⟩)
      map_add' := fun x₁ x₂ ↦ by ext s; exact map_add (castEquiv s) (x₁.1 s.1) (x₂.1 s.1) }

private theorem zmod_prime_pow_pi_ringEquiv_of_addEquiv {I J : Type*} [Finite I] [Finite J]
    (P E : I → ℕ) (Q F : J → ℕ) (hP : ∀ s, (P s).Prime) (hE : ∀ s, 0 < E s)
    (hQ : ∀ t, (Q t).Prime) (hF : ∀ t, 0 < F t)
    (g : ((s : I) → ZMod (P s ^ E s)) ≃+ ((t : J) → ZMod (Q t ^ F t))) :
    Nonempty (((s : I) → ZMod (P s ^ E s)) ≃+* ((t : J) → ZMod (Q t ^ F t))) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I; let _ : Fintype J := Fintype.ofFinite J
  have hcard (pe : ℕ × ℕ) :
      Fintype.card {s : I // (P s, E s) = pe} = Fintype.card {t : J // (Q t, F t) = pe} := by
    rcases pe with ⟨p, e⟩
    by_cases hp : p.Prime
    · let gPrim : AddCommGroup.primaryComponent ((s : I) → ZMod (P s ^ E s)) p ≃+
          AddCommGroup.primaryComponent ((t : J) → ZMod (Q t ^ F t)) p :=
        { toEquiv := g.toEquiv.subtypeEquiv fun x ↦ exists_congr fun k ↦ by
            change p ^ k • x = 0 ↔ p ^ k • g x = 0
            rw [← map_nsmul g, map_eq_zero_iff g g.injective]
          map_add' := fun x y ↦ Subtype.ext (map_add g x.1 y.1) }
      let eSub := (primaryComponentPiPowAddEquiv P E hP hp).symm.trans
        (gPrim.trans (primaryComponentPiPowAddEquiv Q F hQ hp))
      obtain ⟨σp, hσp⟩ := ZMod.exists_equiv_exponents_of_pi_pow_addEquiv hp.one_lt
        (fun s : {s : I // P s = p} ↦ E s.1) (fun t : {t : J // Q t = p} ↦ F t.1)
        (fun s ↦ hE s.1) (fun t ↦ hF t.1) eSub
      exact Fintype.card_congr ((subtypeProdEqEquiv P E p e).trans
        ((σp.subtypeEquiv fun s ↦ by rw [hσp s]).trans (subtypeProdEqEquiv Q F p e).symm))
    · have hEmptyL : IsEmpty {s : I // (P s, E s) = (p, e)} :=
        ⟨fun ⟨s, hs⟩ ↦ hp ((Prod.mk.inj hs).1 ▸ hP s)⟩
      have hEmptyR : IsEmpty {t : J // (Q t, F t) = (p, e)} :=
        ⟨fun ⟨t, ht⟩ ↦ hp ((Prod.mk.inj ht).1 ▸ hQ t)⟩
      rw [@Fintype.card_eq_zero _ _ hEmptyL, @Fintype.card_eq_zero _ _ hEmptyR]
  let fI : I → ℕ × ℕ := fun s ↦ (P s, E s)
  let fJ : J → ℕ × ℕ := fun t ↦ (Q t, F t)
  let σ : I ≃ J := Equiv.ofFiberEquiv (f := fI) (g := fJ)
    fun pe ↦ Fintype.equivOfCardEq (hcard pe)
  have hσ (s : I) : P s ^ E s = Q (σ s) ^ F (σ s) := by
    have hpe : fJ (σ s) = fI s := Equiv.ofFiberEquiv_map _ s
    rw [(Prod.mk.inj hpe).1, (Prod.mk.inj hpe).2]
  exact ⟨(RingEquiv.piCongrRight fun s ↦ ZMod.ringEquivCongr (hσ s)).trans
    (RingEquiv.piCongrLeft (fun t ↦ ZMod (Q t ^ F t)) σ)⟩

/-- Any additive group isomorphism between finite products of nonzero cyclic residue rings
`∏ i, ZMod (n i)` and `∏ j, ZMod (m j)` implies the existence of a ring isomorphism between them. -/
theorem zmod_pi_ringEquiv_of_addEquiv {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (n : ι → ℕ) (m : κ → ℕ) [∀ i, NeZero (n i)] [∀ j, NeZero (m j)]
    (h : Nonempty (((i : ι) → ZMod (n i)) ≃+ ((j : κ) → ZMod (m j)))) :
    Nonempty (((i : ι) → ZMod (n i)) ≃+* ((j : κ) → ZMod (m j))) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨f⟩ := h
  let eL : ((i : ι) → ZMod (n i)) ≃+*
      ((s : Σ i : ι, (n i).primeFactors) → ZMod ((s.2 : ℕ) ^ (n s.1).factorization s.2)) :=
    (RingEquiv.piCongrRight fun i ↦ ZMod.equivPi (n i) (NeZero.ne (n i))).trans
      (sigmaPiRingEquiv fun i (p : (n i).primeFactors) ↦ ZMod ((p : ℕ) ^ (n i).factorization p))
  let eR : ((j : κ) → ZMod (m j)) ≃+*
      ((t : Σ j : κ, (m j).primeFactors) → ZMod ((t.2 : ℕ) ^ (m t.1).factorization t.2)) :=
    (RingEquiv.piCongrRight fun j ↦ ZMod.equivPi (m j) (NeZero.ne (m j))).trans
      (sigmaPiRingEquiv fun j (q : (m j).primeFactors) ↦ ZMod ((q : ℕ) ^ (m j).factorization q))
  have hEL (s : Σ i : ι, (n i).primeFactors) : 0 < (n s.1).factorization s.2 :=
    let ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp s.2.2; hp.factorization_pos_of_dvd hn0 hd
  have hER (t : Σ j : κ, (m j).primeFactors) : 0 < (m t.1).factorization t.2 :=
    let ⟨hp, hd, hm0⟩ := Nat.mem_primeFactors.mp t.2.2; hp.factorization_pos_of_dvd hm0 hd
  obtain ⟨eMid⟩ := zmod_prime_pow_pi_ringEquiv_of_addEquiv
    (fun s : Σ i : ι, (n i).primeFactors ↦ (s.2 : ℕ)) (fun s ↦ (n s.1).factorization s.2)
    (fun t : Σ j : κ, (m j).primeFactors ↦ (t.2 : ℕ)) (fun t ↦ (m t.1).factorization t.2)
    (fun s ↦ Nat.prime_of_mem_primeFactors s.2.2) hEL
    (fun t ↦ Nat.prime_of_mem_primeFactors t.2.2) hER
    (eL.symm.toAddEquiv.trans (f.trans eR.toAddEquiv))
  exact ⟨eL.trans (eMid.trans eR.symm)⟩

/-! ### The ring of units `UnitRing` and generalized group of units `GeneralizedUnits` -/

/-- Any two subsingleton semirings are uniquely ring-isomorphic. -/
def ringEquivOfSubsingleton (R : Type u) (S : Type v) [Semiring R] [Semiring S]
    [Subsingleton R] [Subsingleton S] : R ≃+* S :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
   fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A commutative ring is `Subsingleton` if and only if it is ring-isomorphic to `ZMod 1`. -/
theorem subsingleton_iff_ringEquiv_zmod_one (R : Type u) [CommRing R] :
    Subsingleton R ↔ Nonempty (R ≃+* ZMod 1) :=
  ⟨fun _ ↦ ⟨ringEquivOfSubsingleton R (ZMod 1)⟩, fun ⟨e⟩ ↦ e.toEquiv.subsingleton⟩

private lemma subsingleton_pi_ring_iff {ι : Type u} {F : ι → Type v} [∀ i, Zero (F i)] :
    Subsingleton ((i : ι) → F i) ↔ ∀ i, Subsingleton (F i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun x y ↦ ?_⟩,
    fun h ↦ ⟨fun f g ↦ funext fun i ↦ @Subsingleton.elim _ (h i) (f i) (g i)⟩⟩
  let fx : (j : ι) → F j := fun j ↦ if hj : j = i then hj ▸ x else 0
  let fy : (j : ι) → F j := fun j ↦ if hj : j = i then hj ▸ y else 0
  simpa [fx, fy] using congr_fun (@Subsingleton.elim _ h fx fy) i

private structure ZModPiDecomp (A : Type u) [AddCommGroup A] : Type (max 1 u) where
  ι : Type
  fintype : Fintype ι
  n : ι → ℕ
  neZero : ∀ i, NeZero (n i)
  addEquiv : A ≃+ ((i : ι) → ZMod (n i))

private theorem nonempty_zmodPiDecomp (A : Type u) [AddCommGroup A] [Finite A] :
    Nonempty (ZModPiDecomp A) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  exact ⟨⟨ι, hι, n, fun i ↦ ⟨by have := hn i; omega⟩, e.trans (DirectSum.addEquivProd _)⟩⟩

/-- The ring of units `U(R)` of a commutative ring `R`. For every finite commutative ring `R` (and
whenever `Rˣ` is finite), `UnitRing R` has underlying additive group canonically isomorphic to
`Additive Rˣ` and multiplication transported from a finite cyclic decomposition of `Rˣ`. -/
@[ext]
structure UnitRing (R : Type u) [CommRing R] : Type u where
  /-- Construct an element of `UnitRing R` from its underlying unit-group carrier map. -/
  ofFun ::
  /-- Underlying carrier map into `Additive Rˣ` guarded by finiteness of `Rˣ`. -/
  toFun : PLift (Finite Rˣ) → Additive Rˣ

private abbrev unitRingBaseAddCommGroup (R : Type u) [CommRing R] : AddCommGroup (UnitRing R) :=
  let _ : Zero (UnitRing R) := ⟨⟨0⟩⟩
  let _ : Add (UnitRing R) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
  let _ : Neg (UnitRing R) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
  let _ : Sub (UnitRing R) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
  let _ : SMul ℕ (UnitRing R) := ⟨fun n x ↦ ⟨n • x.toFun⟩⟩
  let _ : SMul ℤ (UnitRing R) := ⟨fun z x ↦ ⟨z • x.toFun⟩⟩
  Function.Injective.addCommGroup UnitRing.toFun (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg UnitRing.ofFun h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable def unitRingBaseData (R : Type u) [CommRing R] :
    Σ' r : CommRing (UnitRing R),
      (∀ x y : UnitRing R, (@Add.add (UnitRing R) r.toAdd x y).toFun = x.toFun + y.toFun) ∧
      (∀ _ : Finite Rˣ, ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (_ : ∀ i, NeZero (n i)),
        Nonempty (@RingEquiv (UnitRing R) ((i : ι) → ZMod (n i)) r.toMul _ r.toAdd _)) := by
  classical
  let _ : AddCommGroup (UnitRing R) := unitRingBaseAddCommGroup R
  by_cases hfin : Finite Rˣ
  · let hA : Finite (Additive Rˣ) := hfin
    let d := Classical.choice (@nonempty_zmodPiDecomp (Additive Rˣ) _ hA)
    let _ : Fintype d.ι := d.fintype
    let baseEquiv : UnitRing R ≃+ Additive Rˣ :=
      ⟨⟨fun x ↦ x.toFun ⟨hfin⟩, fun a ↦ ⟨fun _ ↦ a⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let eB : UnitRing R ≃+ ((i : d.ι) → ZMod (d.n i)) := baseEquiv.trans d.addEquiv
    let r : CommRing (UnitRing R) := pullBackCommRingOfAddEquiv eB
    refine ⟨r, fun _ _ ↦ rfl, fun _ ↦ ⟨d.ι, d.fintype, d.n, d.neZero, ⟨?_⟩⟩⟩
    exact @RingEquiv.mk (UnitRing R) ((i : d.ι) → ZMod (d.n i)) r.toMul _ r.toAdd _
      eB.toEquiv (fun x y ↦ eB.apply_symm_apply (eB x * eB y)) (map_add eB)
  · let e0 : UnitRing R ≃+ PUnit.{1} :=
      ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ ⟨fun ⟨h⟩ ↦ False.elim (hfin h)⟩,
        fun ⟨_⟩ ↦ congrArg UnitRing.ofFun (funext fun ⟨h⟩ ↦ False.elim (hfin h)),
        fun ⟨⟩ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact ⟨pullBackCommRingOfAddEquiv e0, fun _ _ ↦ rfl, fun h ↦ False.elim (hfin h)⟩

/-- Commutative ring structure on `UnitRing R` transported from a cyclic decomposition of `Rˣ`. -/
@[instance_reducible]
noncomputable def unitRingCommRing (R : Type u) [CommRing R] : CommRing (UnitRing R) :=
  (unitRingBaseData R).1

/-- Canonical `CommRing` instance on `UnitRing R`. -/
noncomputable instance instCommRingUnitRing (R : Type u) [CommRing R] :
    CommRing (UnitRing R) := unitRingCommRing R

/-- `UnitRing R` is finite for every commutative ring `R`. -/
instance instFiniteUnitRing (R : Type u) [CommRing R] : Finite (UnitRing R) := by
  classical
  by_cases hfin : Finite Rˣ
  · have _ : Finite (Additive Rˣ) := hfin
    exact Finite.of_equiv (Additive Rˣ)
      ⟨fun a ↦ ⟨fun _ ↦ a⟩, fun x ↦ x.toFun ⟨hfin⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have _ : Subsingleton (UnitRing R) :=
      ⟨fun ⟨_⟩ ⟨_⟩ ↦ congrArg UnitRing.ofFun (funext fun ⟨h⟩ ↦ False.elim (hfin h))⟩
    exact Finite.of_subsingleton

/-- Additive group isomorphism from `UnitRing R` to `Additive Rˣ`. -/
noncomputable def unitRingAddEquiv (R : Type u) [CommRing R] [Finite R] :
    UnitRing R ≃+ Additive Rˣ :=
  ⟨⟨fun x ↦ x.toFun ⟨inferInstance⟩, fun a ↦ ⟨fun _ ↦ a⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
   fun x y ↦ congr_fun ((unitRingBaseData R).2.1 x y) ⟨inferInstance⟩⟩

/-- Multiplicative group isomorphism from `Multiplicative (UnitRing R)` to `Rˣ`. -/
noncomputable def unitRingMulEquiv (R : Type u) [CommRing R] [Finite R] :
    Multiplicative (UnitRing R) ≃* Rˣ :=
  (addEquivToMulEquivMultiplicative (unitRingAddEquiv R).symm).symm

private lemma unitRing_exists_zmod_pi (R : Type u) [CommRing R] [Finite R] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (_ : ∀ i, NeZero (n i)),
      Nonempty (UnitRing R ≃+* ((i : ι) → ZMod (n i))) :=
  (unitRingBaseData R).2.2 inferInstance

/-- `UnitRing R` is trivial (`Subsingleton`) if and only if `Rˣ` is trivial. -/
theorem subsingleton_unitRing_iff_units (R : Type u) [CommRing R] [Finite R] :
    Subsingleton (UnitRing R) ↔ Subsingleton Rˣ :=
  ((unitRingAddEquiv R).toEquiv.trans Additive.toMul).subsingleton_congr

/-- `UnitRing R` is `Nontrivial` if and only if `Rˣ` is `Nontrivial`. -/
theorem nontrivial_unitRing_iff_units (R : Type u) [CommRing R] [Finite R] :
    Nontrivial (UnitRing R) ↔ Nontrivial Rˣ :=
  ((unitRingAddEquiv R).toEquiv.trans Additive.toMul).nontrivial_congr

/-- If `Rˣ` is isomorphic to the additive group of `∏ i, ZMod (n i)` (`n i ≠ 0`), then
`UnitRing R` is ring-isomorphic to `∏ i, ZMod (n i)`. -/
theorem unitRing_ringEquiv_of_mulEquiv_zmod_pi {R : Type u} [CommRing R] [Finite R]
    {ι : Type v} [Finite ι] (n : ι → ℕ) [∀ i, NeZero (n i)]
    (e : Rˣ ≃* Multiplicative ((i : ι) → ZMod (n i))) :
    Nonempty (UnitRing R ≃+* ((i : ι) → ZMod (n i))) := by
  obtain ⟨κ, hκ, m, hm, ⟨e₀⟩⟩ := unitRing_exists_zmod_pi R; let _ : Fintype κ := hκ
  obtain ⟨eRing⟩ := zmod_pi_ringEquiv_of_addEquiv m n
    ⟨e₀.symm.toAddEquiv.trans ((unitRingAddEquiv R).trans (mulEquivMultiplicativeToAddEquiv e))⟩
  exact ⟨e₀.trans eRing⟩

/-- Specialization of `unitRing_ringEquiv_of_mulEquiv_zmod_pi` to `ZMod n`. -/
theorem unitRing_ringEquiv_of_mulEquiv_zmod {R : Type u} [CommRing R] [Finite R]
    {n : ℕ} [NeZero n] (e : Rˣ ≃* Multiplicative (ZMod n)) :
    Nonempty (UnitRing R ≃+* ZMod n) := by
  let pEquiv : (Unit → ZMod n) ≃+* ZMod n := RingEquiv.piUnique fun _ ↦ ZMod n
  obtain ⟨e₁⟩ := unitRing_ringEquiv_of_mulEquiv_zmod_pi (fun _ : Unit ↦ n)
    (e.trans (AddEquiv.toMultiplicative pEquiv.symm.toAddEquiv))
  exact ⟨e₁.trans pEquiv⟩

/-- Specialization of `unitRing_ringEquiv_of_mulEquiv_zmod_pi` to `ZMod m × ZMod n`. -/
theorem unitRing_ringEquiv_of_mulEquiv_zmod_prod {R : Type u} [CommRing R] [Finite R]
    {m n : ℕ} [NeZero m] [NeZero n] (e : Rˣ ≃* Multiplicative (ZMod m × ZMod n)) :
    Nonempty (UnitRing R ≃+* ZMod m × ZMod n) := by
  let fam : Bool → ℕ := @Bool.rec (fun _ ↦ ℕ) n m
  have _ : ∀ b : Bool, NeZero (fam b) := fun b ↦ by cases b <;> infer_instance
  let prodEquiv : ((b : Bool) → ZMod (fam b)) ≃+* ZMod m × ZMod n :=
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p ↦ @Bool.rec (fun b ↦ ZMod (fam b)) p.2 p.1
      left_inv := fun f ↦ by ext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  obtain ⟨e₁⟩ := unitRing_ringEquiv_of_mulEquiv_zmod_pi fam
    (e.trans (AddEquiv.toMultiplicative prodEquiv.symm.toAddEquiv))
  exact ⟨e₁.trans prodEquiv⟩

/-- Two finite commutative rings with isomorphic unit groups have ring-isomorphic `UnitRing`s. -/
theorem unitRing_ringEquiv_of_units_mulEquiv {R : Type u} {S : Type v}
    [CommRing R] [Finite R] [CommRing S] [Finite S] (e : Rˣ ≃* Sˣ) :
    Nonempty (UnitRing R ≃+* UnitRing S) := by
  obtain ⟨ι, hι, n, hn, ⟨eR⟩⟩ := unitRing_exists_zmod_pi R
  obtain ⟨κ, hκ, m, hm, ⟨eS⟩⟩ := unitRing_exists_zmod_pi S
  let _ : Fintype ι := hι; let _ : Fintype κ := hκ
  obtain ⟨eMid⟩ := zmod_pi_ringEquiv_of_addEquiv n m
    ⟨eR.symm.toAddEquiv.trans <| (unitRingAddEquiv R).trans <|
      e.toAdditive.trans <| (unitRingAddEquiv S).symm.trans eS.toAddEquiv⟩
  exact ⟨eR.trans (eMid.trans eS.symm)⟩

/-- Ring-isomorphic finite commutative rings have ring-isomorphic `UnitRing`s. -/
theorem unitRing_congr_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [Finite R] [CommRing S] [Finite S] (e : R ≃+* S) :
    Nonempty (UnitRing R ≃+* UnitRing S) :=
  unitRing_ringEquiv_of_units_mulEquiv (Units.mapEquiv e.toMulEquiv)

/-- `UnitRing` preserves binary products of finite commutative rings up to ring isomorphism. -/
theorem unitRing_prod_ringEquiv (R : Type u) (S : Type v)
    [CommRing R] [Finite R] [CommRing S] [Finite S] :
    Nonempty (UnitRing (R × S) ≃+* UnitRing R × UnitRing S) := by
  obtain ⟨ι₁, hι₁, n₁, hn₁, ⟨e₁⟩⟩ := unitRing_exists_zmod_pi R
  obtain ⟨ι₂, hι₂, n₂, hn₂, ⟨e₂⟩⟩ := unitRing_exists_zmod_pi S
  let _ : Fintype ι₁ := hι₁; let _ : Fintype ι₂ := hι₂
  have _ : ∀ s : ι₁ ⊕ ι₂, NeZero (Sum.elim n₁ n₂ s) := fun s ↦
    Sum.casesOn s (fun i ↦ hn₁ i) (fun j ↦ hn₂ j)
  let sumPiEquiv : ((s : ι₁ ⊕ ι₂) → ZMod (Sum.elim n₁ n₂ s)) ≃+*
      ((i : ι₁) → ZMod (n₁ i)) × ((j : ι₂) → ZMod (n₂ j)) :=
    ⟨Equiv.sumPiEquivProdPi fun s ↦ ZMod (Sum.elim n₁ n₂ s), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have eUnitsAdd : Additive (R × S)ˣ ≃+ ((s : ι₁ ⊕ ι₂) → ZMod (Sum.elim n₁ n₂ s)) :=
    MulEquiv.prodUnits.toAdditive.trans <|
      (AddEquiv.prodAdditive (Rˣ) (Sˣ)).trans <|
        (((unitRingAddEquiv R).symm.trans e₁.toAddEquiv).prodCongr
          ((unitRingAddEquiv S).symm.trans e₂.toAddEquiv)).trans sumPiEquiv.symm.toAddEquiv
  obtain ⟨eRS⟩ := unitRing_ringEquiv_of_mulEquiv_zmod_pi (Sum.elim n₁ n₂)
    (addEquivToMulEquivMultiplicative eUnitsAdd)
  exact ⟨eRS.trans (sumPiEquiv.trans (e₁.symm.prodCongr e₂.symm))⟩

/-- `UnitRing` preserves finite indexed products of finite commutative rings. -/
theorem unitRing_pi_ringEquiv {ι : Type u} [Finite ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    Nonempty (UnitRing ((i : ι) → R i) ≃+* ((i : ι) → UnitRing (R i))) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose κ hκ n hn eRing using fun i : ι ↦ unitRing_exists_zmod_pi (R i)
  let _ (i : ι) : Fintype (κ i) := hκ i
  have _ (s : Σ i : ι, κ i) : NeZero (n s.1 s.2) := hn s.1 s.2
  let eFam (i : ι) : UnitRing (R i) ≃+* ((j : κ i) → ZMod (n i j)) := (eRing i).some
  let curryEquiv : ((i : ι) → (j : κ i) → ZMod (n i j)) ≃+* ((s : Σ i, κ i) → ZMod (n s.1 s.2)) :=
    sigmaPiRingEquiv fun i j ↦ ZMod (n i j)
  have eUnitsAdd : Additive ((i : ι) → R i)ˣ ≃+ ((s : Σ i, κ i) → ZMod (n s.1 s.2)) :=
    (MulEquiv.piUnits.toAdditive.trans (AddEquiv.piAdditive fun i ↦ (R i)ˣ)).trans <|
      (AddEquiv.piCongrRight fun i ↦ (unitRingAddEquiv (R i)).symm.trans (eFam i).toAddEquiv).trans
        curryEquiv.toAddEquiv
  obtain ⟨eAll⟩ := unitRing_ringEquiv_of_mulEquiv_zmod_pi (fun s : Σ i, κ i ↦ n s.1 s.2)
    (addEquivToMulEquivMultiplicative eUnitsAdd)
  exact ⟨eAll.trans (curryEquiv.symm.trans (RingEquiv.piCongrRight fun i ↦ (eFam i).symm))⟩

/-! ### Iterated generalized group of units `GeneralizedUnits k R` -/

/-- The `k`-th generalized group of units `U^k(R)` of a commutative ring `R`, defined recursively
with `U^0(R) = R` and `U^{k+1}(R) = U^k(U(R))` (canonically ring-isomorphic to `U(U^k(R))`). -/
@[expose]
def GeneralizedUnits : ℕ → ∀ (R : Type u) [CommRing R], Type u
  | 0, R, _ => R
  | k + 1, R, _ => GeneralizedUnits k (UnitRing R)

/-- Canonical `CommRing` instance on `GeneralizedUnits k R`. -/
noncomputable instance instCommRingGeneralizedUnits :
    ∀ (k : ℕ) (R : Type u) [CommRing R], CommRing (GeneralizedUnits k R)
  | 0, _, inst => inst
  | k + 1, R, _ => instCommRingGeneralizedUnits k (UnitRing R)

/-- `GeneralizedUnits k R` is finite whenever `R` is finite. -/
instance instFiniteGeneralizedUnits :
    ∀ (k : ℕ) (R : Type u) [CommRing R] [Finite R], Finite (GeneralizedUnits k R)
  | 0, _, _, h => h
  | k + 1, R, _, _ => instFiniteGeneralizedUnits k (UnitRing R)

/-- `GeneralizedUnits (k + 1) R` is finite for every commutative ring `R`. -/
instance instFiniteGeneralizedUnitsSucc :
    ∀ (k : ℕ) (R : Type u) [CommRing R], Finite (GeneralizedUnits (k + 1) R)
  | 0, R, _ => instFiniteUnitRing R
  | k + 1, R, _ => instFiniteGeneralizedUnits (k + 1) (UnitRing R)

/-- Index-equality ring equivalence for `GeneralizedUnits`. -/
noncomputable def generalizedUnitsCongrIdx {j k : ℕ} (h : j = k) (R : Type u) [CommRing R] :
    GeneralizedUnits j R ≃+* GeneralizedUnits k R :=
  match j, k, h with | _, _, rfl => RingEquiv.refl _

/-- The zero-th generalized group of units `U^0(R)` is `R` itself. -/
def generalizedUnitsZeroRingEquiv (R : Type u) [CommRing R] :
    GeneralizedUnits 0 R ≃+* R := RingEquiv.refl R

/-- The first generalized group of units `U^1(R)` is `UnitRing R`. -/
noncomputable def generalizedUnitsOneRingEquiv (R : Type u) [CommRing R] :
    GeneralizedUnits 1 R ≃+* UnitRing R := RingEquiv.refl (UnitRing R)

/-- Inner-step recursion `U^{k+1}(R) ≃+* U^k(U(R))`. -/
noncomputable def generalizedUnitsSuccInnerRingEquiv (k : ℕ) (R : Type u) [CommRing R] :
    GeneralizedUnits (k + 1) R ≃+* GeneralizedUnits k (UnitRing R) := RingEquiv.refl _

/-- Iteration law `U^{j+k}(R) ≃+* U^j(U^k(R))` as an explicit ring equivalence. -/
noncomputable def generalizedUnitsAddRingEquiv (j : ℕ) :
    ∀ (k : ℕ) (R : Type u) [CommRing R],
      GeneralizedUnits (j + k) R ≃+* GeneralizedUnits j (GeneralizedUnits k R)
  | 0, R, _ => RingEquiv.refl (GeneralizedUnits j R)
  | k + 1, R, _ => generalizedUnitsAddRingEquiv j k (UnitRing R)

/-- Outer-step recursion `U^{k+1}(R) ≃+* U(U^k(R))` as an explicit ring equivalence. -/
noncomputable def generalizedUnitsSuccRingEquiv (k : ℕ) (R : Type u) [CommRing R] :
    GeneralizedUnits (k + 1) R ≃+* UnitRing (GeneralizedUnits k R) :=
  (generalizedUnitsCongrIdx (Nat.add_comm k 1) R).trans (generalizedUnitsAddRingEquiv 1 k R)

/-- Iteration law `U^{j+k}(R) ≃+* U^j(U^k(R))` as `Nonempty`. -/
theorem generalizedUnits_add_ringEquiv (j k : ℕ) (R : Type u) [CommRing R] :
    Nonempty (GeneralizedUnits (j + k) R ≃+* GeneralizedUnits j (GeneralizedUnits k R)) :=
  ⟨generalizedUnitsAddRingEquiv j k R⟩

/-- Inner-step recursion `U^{k+1}(R) ≃+* U^k(U(R))` as `Nonempty`. -/
theorem generalizedUnits_succ_ringEquiv' (k : ℕ) (R : Type u) [CommRing R] :
    Nonempty (GeneralizedUnits (k + 1) R ≃+* GeneralizedUnits k (UnitRing R)) :=
  ⟨generalizedUnitsSuccInnerRingEquiv k R⟩

/-- Additive group isomorphism from `U^{k+1}(R)` to `Additive (U^k(R))ˣ`. -/
noncomputable def generalizedUnitsSuccAddEquivUnits (k : ℕ) (R : Type u)
    [CommRing R] [Finite R] : GeneralizedUnits (k + 1) R ≃+ Additive (GeneralizedUnits k R)ˣ :=
  (generalizedUnitsSuccRingEquiv k R).toAddEquiv.trans (unitRingAddEquiv (GeneralizedUnits k R))

/-- Multiplicative group isomorphism from `Multiplicative (U^{k+1}(R))` to `(U^k(R))ˣ`. -/
noncomputable def generalizedUnitsSuccMulEquivUnits (k : ℕ) (R : Type u) [CommRing R]
    [Finite R] : Multiplicative (GeneralizedUnits (k + 1) R) ≃* (GeneralizedUnits k R)ˣ :=
  (AddEquiv.toMultiplicative (generalizedUnitsSuccRingEquiv k R).toAddEquiv).trans
    (unitRingMulEquiv (GeneralizedUnits k R))

@[simp] theorem subsingleton_generalizedUnits_zero_iff (R : Type u) [CommRing R] :
    Subsingleton (GeneralizedUnits 0 R) ↔ Subsingleton R := Iff.rfl

@[simp] theorem nontrivial_generalizedUnits_zero_iff (R : Type u) [CommRing R] :
    Nontrivial (GeneralizedUnits 0 R) ↔ Nontrivial R := Iff.rfl

/-- Ring-isomorphic finite commutative rings have ring-isomorphic `U^k` for all `k`. -/
theorem generalizedUnits_congr_ringEquiv {R : Type u} {S : Type v}
    [CommRing R] [Finite R] [CommRing S] [Finite S] (k : ℕ) (e : R ≃+* S) :
    Nonempty (GeneralizedUnits k R ≃+* GeneralizedUnits k S) := by
  induction k generalizing R S with
  | zero => exact ⟨e⟩
  | succ k ih => obtain ⟨eU⟩ := unitRing_congr_ringEquiv e; exact ih eU

/-- `GeneralizedUnits k` preserves binary products of finite commutative rings. -/
theorem generalizedUnits_prod_ringEquiv (k : ℕ) (R : Type u) (S : Type v)
    [CommRing R] [Finite R] [CommRing S] [Finite S] :
    Nonempty (GeneralizedUnits k (R × S) ≃+* GeneralizedUnits k R × GeneralizedUnits k S) := by
  induction k generalizing R S with
  | zero => exact ⟨RingEquiv.refl (R × S)⟩
  | succ k ih =>
    obtain ⟨eU⟩ := unitRing_prod_ringEquiv R S
    obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv k eU
    obtain ⟨eProd⟩ := ih (UnitRing R) (UnitRing S); exact ⟨eCongr.trans eProd⟩

/-- Ring isomorphism decomposition of `U^k(R)` when `R ≃+* R₁ × R₂`. -/
theorem generalizedUnits_prod_of_ringEquiv (k : ℕ) {R : Type u} {R₁ : Type v} {R₂ : Type w}
    [CommRing R] [Finite R] [CommRing R₁] [Finite R₁] [CommRing R₂] [Finite R₂]
    (e : R ≃+* R₁ × R₂) :
    Nonempty (GeneralizedUnits k R ≃+* GeneralizedUnits k R₁ × GeneralizedUnits k R₂) :=
  let ⟨e₁⟩ := generalizedUnits_congr_ringEquiv k e
  let ⟨e₂⟩ := generalizedUnits_prod_ringEquiv k R₁ R₂
  ⟨e₁.trans e₂⟩

/-- Group isomorphism (additive presentation) of `U^k(R)` when `R ≃+* R₁ × R₂`. -/
theorem generalizedUnits_prod_addEquiv_of_ringEquiv (k : ℕ)
    {R : Type u} {R₁ : Type v} {R₂ : Type w}
    [CommRing R] [Finite R] [CommRing R₁] [Finite R₁] [CommRing R₂] [Finite R₂]
    (e : R ≃+* R₁ × R₂) :
    Nonempty (GeneralizedUnits k R ≃+ GeneralizedUnits k R₁ × GeneralizedUnits k R₂) :=
  let ⟨eRing⟩ := generalizedUnits_prod_of_ringEquiv k e; ⟨eRing.toAddEquiv⟩

/-- `GeneralizedUnits k` preserves finite indexed products of finite commutative rings. -/
theorem generalizedUnits_pi_ringEquiv (k : ℕ) {ι : Type u} [Finite ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    Nonempty (GeneralizedUnits k ((i : ι) → R i) ≃+* ((i : ι) → GeneralizedUnits k (R i))) := by
  induction k generalizing R with
  | zero => exact ⟨RingEquiv.refl ((i : ι) → R i)⟩
  | succ k ih =>
    obtain ⟨eU⟩ := unitRing_pi_ringEquiv R
    obtain ⟨eCongr⟩ := generalizedUnits_congr_ringEquiv k eU
    obtain ⟨ePi⟩ := ih fun i ↦ UnitRing (R i); exact ⟨eCongr.trans ePi⟩

/-- Ring isomorphism decomposition of `U^k(R)` across `R ≃+* ∏ i, S i`. -/
theorem generalizedUnits_pi_of_ringEquiv (k : ℕ) {R : Type u} {ι : Type v} [Finite ι]
    {S : ι → Type w} [CommRing R] [Finite R] [∀ i, CommRing (S i)] [∀ i, Finite (S i)]
    (e : R ≃+* ((i : ι) → S i)) :
    Nonempty (GeneralizedUnits k R ≃+* ((i : ι) → GeneralizedUnits k (S i))) :=
  let ⟨e₁⟩ := generalizedUnits_congr_ringEquiv k e
  let ⟨e₂⟩ := generalizedUnits_pi_ringEquiv k S
  ⟨e₁.trans e₂⟩

/-- Additive group isomorphism decomposition of `U^k(R)` across `R ≃+* ∏ i, S i`. -/
theorem generalizedUnits_pi_addEquiv_of_ringEquiv (k : ℕ) {R : Type u} {ι : Type v} [Finite ι]
    {S : ι → Type w} [CommRing R] [Finite R] [∀ i, CommRing (S i)] [∀ i, Finite (S i)]
    (e : R ≃+* ((i : ι) → S i)) :
    Nonempty (GeneralizedUnits k R ≃+ ((i : ι) → GeneralizedUnits k (S i))) :=
  let ⟨eRing⟩ := generalizedUnits_pi_of_ringEquiv k e; ⟨eRing.toAddEquiv⟩

/-- Multiplicative group isomorphism decomposition of `U^k(R)` across `R ≃+* ∏ i, S i`. -/
theorem generalizedUnits_pi_mulEquiv_of_ringEquiv (k : ℕ) {R : Type u} {ι : Type v} [Finite ι]
    {S : ι → Type w} [CommRing R] [Finite R] [∀ i, CommRing (S i)] [∀ i, Finite (S i)]
    (e : R ≃+* ((i : ι) → S i)) :
    Nonempty (Multiplicative (GeneralizedUnits k R) ≃*
      ((i : ι) → Multiplicative (GeneralizedUnits k (S i)))) :=
  let ⟨eAdd⟩ := generalizedUnits_pi_addEquiv_of_ringEquiv k e
  ⟨(AddEquiv.toMultiplicative eAdd).trans (MulEquiv.piMultiplicative _)⟩

/-- If `U(R) ≅ ∏ i, ZMod (n i)` as finite abelian groups, then `U^{k+1}(R)` is ring-isomorphic to
`∏ i, U^k(ZMod (n i))`. -/
theorem generalizedUnits_succ_of_units_mulEquiv_zmod_pi (k : ℕ) {R : Type u}
    [CommRing R] [Finite R] {ι : Type v} [Finite ι] (n : ι → ℕ) [∀ i, NeZero (n i)]
    (e : Rˣ ≃* Multiplicative ((i : ι) → ZMod (n i))) :
    Nonempty (GeneralizedUnits (k + 1) R ≃+* ((i : ι) → GeneralizedUnits k (ZMod (n i)))) :=
  let ⟨eUnit⟩ := unitRing_ringEquiv_of_mulEquiv_zmod_pi n e
  generalizedUnits_pi_of_ringEquiv k eUnit

/-- Dropping a trivial right factor in `GeneralizedUnits k (R × S)`. -/
theorem generalizedUnits_prod_left_of_subsingleton (k : ℕ) (R : Type u) (S : Type v)
    [CommRing R] [Finite R] [CommRing S] [Finite S] [Subsingleton (GeneralizedUnits k S)] :
    Nonempty (GeneralizedUnits k (R × S) ≃+* GeneralizedUnits k R) :=
  let ⟨eProd⟩ := generalizedUnits_prod_ringEquiv k R S
  ⟨eProd.trans (RingEquiv.prodZeroRing (GeneralizedUnits k R) (GeneralizedUnits k S)).symm⟩

/-- Dropping a trivial left factor in `GeneralizedUnits k (R × S)`. -/
theorem generalizedUnits_prod_right_of_subsingleton (k : ℕ) (R : Type u) (S : Type v)
    [CommRing R] [Finite R] [CommRing S] [Finite S] [Subsingleton (GeneralizedUnits k R)] :
    Nonempty (GeneralizedUnits k (R × S) ≃+* GeneralizedUnits k S) :=
  let ⟨eProd⟩ := generalizedUnits_prod_ringEquiv k R S
  ⟨eProd.trans (RingEquiv.prodComm.trans
    (RingEquiv.prodZeroRing (GeneralizedUnits k S) (GeneralizedUnits k R)).symm)⟩

/-! ### Boolean and trivial rings, unit triviality, and finite stabilization -/

/-- A semiring is *boolean* (in the convention of El-Kassar–Chehade and Kadri–El-Hindi) if it is
nontrivial (`1 ≠ 0`) and every element is multiplicatively idempotent (`x * x = x`). -/
@[expose]
def IsBooleanRing (R : Type*) [Semiring R] : Prop := Nontrivial R ∧ ∀ x : R, IsIdempotentElem x

theorem isBooleanRing_def (R : Type*) [Semiring R] :
    IsBooleanRing R = (Nontrivial R ∧ ∀ x : R, IsIdempotentElem x) := rfl

@[grind =]
theorem isBooleanRing_iff (R : Type*) [Semiring R] :
    IsBooleanRing R ↔ Nontrivial R ∧ ∀ x : R, x * x = x := Iff.rfl

theorem IsBooleanRing.nontrivial {R : Type*} [Semiring R] (h : IsBooleanRing R) : Nontrivial R :=
  h.1

theorem IsBooleanRing.isIdempotentElem {R : Type*} [Semiring R] (h : IsBooleanRing R) (x : R) :
    IsIdempotentElem x := h.2 x

theorem IsBooleanRing.mul_self {R : Type*} [Semiring R] (h : IsBooleanRing R) (x : R) :
    x * x = x := h.2 x

/-- Equip a `Ring` satisfying `IsBooleanRing` with Mathlib's `BooleanRing` structure. -/
abbrev IsBooleanRing.toBooleanRing {R : Type*} [Ring R] (h : IsBooleanRing R) : BooleanRing R :=
  { ‹Ring R› with isIdempotentElem := h.2 }

/-- A trivial (`Subsingleton`) semiring is never boolean in the `1 ≠ 0` convention. -/
theorem not_isBooleanRing_of_subsingleton (R : Type*) [Semiring R] [Subsingleton R] :
    ¬ IsBooleanRing R := fun h ↦ @false_of_nontrivial_of_subsingleton R h.1 ‹_›

/-- `IsBooleanRing` is invariant under ring isomorphism. -/
theorem isBooleanRing_congr {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (e : R ≃+* S) : IsBooleanRing R ↔ IsBooleanRing S := by
  refine ⟨fun ⟨hN, hId⟩ ↦ ⟨@Equiv.nontrivial _ _ e.symm.toEquiv hN, fun y ↦ ?_⟩,
    fun ⟨hN, hId⟩ ↦ ⟨@Equiv.nontrivial _ _ e.toEquiv hN, fun x ↦ ?_⟩⟩
  · change y * y = y; rw [← e.apply_symm_apply y, ← map_mul, hId (e.symm y)]
  · change x * x = x; rw [← e.symm_apply_apply x, ← map_mul, hId (e x)]

@[simp] theorem isBooleanRing_generalizedUnits_zero_iff (R : Type u) [CommRing R] :
    IsBooleanRing (GeneralizedUnits 0 R) ↔ IsBooleanRing R := Iff.rfl

theorem forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing (R : Type*) [Semiring R] :
    (∀ x : R, IsIdempotentElem x) ↔ Subsingleton R ∨ IsBooleanRing R := by
  rcases subsingleton_or_nontrivial R with hSub | hNon
  · exact ⟨fun _ ↦ Or.inl hSub, fun _ _ ↦ Subsingleton.elim _ _⟩
  · exact ⟨fun h ↦ Or.inr ⟨hNon, h⟩,
      fun h ↦ h.elim (fun hS ↦ False.elim (@false_of_nontrivial_of_subsingleton R hNon hS))
        And.right⟩

/-- In any finite ring `R`, `Rˣ` is trivial (`Subsingleton`) if and only if every element of `R`
is idempotent (`a * a = a`). -/
theorem subsingleton_units_iff_forall_isIdempotentElem (R : Type u) [Ring R] [Finite R] :
    Subsingleton Rˣ ↔ ∀ a : R, IsIdempotentElem a := by
  refine ⟨fun hU a ↦ ?_, fun h ↦ subsingleton_iff.mpr fun u v ↦ ?_⟩
  · change a * a = a
    have hsq_zero : ∀ x : R, x * x = 0 → x = 0 := fun x hx ↦ by
      let u : Rˣ := ⟨1 + x, 1 - x, by rw [add_mul, one_mul, mul_sub, mul_one, hx]; abel,
        by rw [sub_mul, one_mul, mul_add, mul_one, hx]; abel⟩
      have hu : (1 : R) + x = 1 := congrArg Units.val (Subsingleton.elim u 1)
      calc x = (1 + x) - 1 := by abel
        _ = 0 := by rw [hu, sub_self]
    have hpow_two_zero : ∀ (n : ℕ) (x : R), x ^ (2 ^ n) = 0 → x = 0 := by
      intro n; induction n with
      | zero => intro x hx; simpa using hx
      | succ n ih => intro x hx; rw [pow_succ, pow_mul, sq] at hx; exact ih x (hsq_zero _ hx)
    have hpow_zero : ∀ {m : ℕ} {x : R}, x ^ m = 0 → x = 0 := fun {m x} hx ↦
      hpow_two_zero m x (by rw [← Nat.add_sub_of_le m.lt_two_pow_self.le, pow_add, hx, zero_mul])
    obtain ⟨i₁, i₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ a ^ (n + 1))
    obtain ⟨i, d, hi, hd, hid⟩ : ∃ i d : ℕ, 1 ≤ i ∧ 1 ≤ d ∧ a ^ (i + d) = a ^ i := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨i₁ + 1, i₂ - i₁, by omega, by omega,
          by rw [show i₁ + 1 + (i₂ - i₁) = i₂ + 1 by omega, heq.symm]⟩
      · exact ⟨i₂ + 1, i₁ - i₂, by omega, by omega,
          by rw [show i₂ + 1 + (i₁ - i₂) = i₁ + 1 by omega, heq]⟩
    have hstep : ∀ {m : ℕ}, i ≤ m → a ^ (m + d) = a ^ m := fun {m} hm ↦ by
      rw [show m + d = i + d + (m - i) by omega, pow_add, hid, ← pow_add, Nat.add_sub_of_le hm]
    have hiter : ∀ (t : ℕ) {m : ℕ}, i ≤ m → a ^ (m + t * d) = a ^ m := by
      intro t; induction t with
      | zero => simp
      | succ t ih => intro m hm; rw [Nat.succ_mul, ← add_assoc, hstep (by omega), ih hm]
    let k : ℕ := i * d; have hik : i ≤ k := Nat.le_mul_of_pos_right i hd
    have hk_pos : 1 ≤ k := le_trans hi hik; let e : R := a ^ k
    have he_idem : e * e = e := by dsimp [e]; rw [← pow_add]; exact hiter i hik
    have hade : a ^ d * e = e := by dsimp [e]; rw [← pow_add, add_comm]; exact hstep hik
    have hae_comm : e * a = a * e := by dsimp [e]; rw [← pow_succ, ← pow_succ']
    have hbe_comm : e * a ^ (d - 1) = a ^ (d - 1) * e := by
      dsimp [e]; rw [← pow_add, ← pow_add, add_comm]
    have haeb : (a * e) * (a ^ (d - 1) * e) = e := by
      calc (a * e) * (a ^ (d - 1) * e) = a * (e * a ^ (d - 1)) * e := by simp [mul_assoc]
        _ = (a * a ^ (d - 1)) * (e * e) := by rw [hbe_comm]; simp [mul_assoc]
        _ = e := by rw [he_idem, ← pow_succ', show d - 1 + 1 = d by omega, hade]
    have hbea : (a ^ (d - 1) * e) * (a * e) = e := by
      calc (a ^ (d - 1) * e) * (a * e) = a ^ (d - 1) * (e * a) * e := by simp [mul_assoc]
        _ = (a ^ (d - 1) * a) * (e * e) := by rw [hae_comm]; simp [mul_assoc]
        _ = e := by rw [he_idem, ← pow_succ, show d - 1 + 1 = d by omega, hade]
    have he_ae : e * (a * e) = a * e := by rw [← mul_assoc, hae_comm, mul_assoc, he_idem]
    have he_be : e * (a ^ (d - 1) * e) = a ^ (d - 1) * e := by
      rw [← mul_assoc, hbe_comm, mul_assoc, he_idem]
    have h1 : (1 - e) * (1 - e) = 1 - e := by
      rw [mul_sub, mul_one, sub_mul, one_mul, he_idem, sub_self, sub_zero]
    have h2 : (1 - e) * (a ^ (d - 1) * e) = 0 := by rw [sub_mul, one_mul, he_be, sub_self]
    have h3 : (a * e) * (1 - e) = 0 := by rw [mul_sub, mul_one, mul_assoc, he_idem, sub_self]
    have h4 : (1 - e) * (a * e) = 0 := by rw [sub_mul, one_mul, he_ae, sub_self]
    have h5 : (a ^ (d - 1) * e) * (1 - e) = 0 := by
      rw [mul_sub, mul_one, mul_assoc, he_idem, sub_self]
    let u : Rˣ := ⟨(1 - e) + a * e, (1 - e) + a ^ (d - 1) * e,
      by rw [add_mul, mul_add, mul_add, h1, h2, h3, haeb]; abel,
      by rw [add_mul, mul_add, mul_add, h1, h4, h5, hbea]; abel⟩
    have hu_eq : (1 - e) + a * e = 1 := congrArg Units.val (Subsingleton.elim u 1)
    have hae_eq : a * e = e := by
      calc a * e = (1 - e + a * e) - (1 - e) := by abel
        _ = 1 - (1 - e) := by rw [hu_eq]
        _ = e := by abel
    have hpow_e : ∀ n : ℕ, a ^ (n + 1) * e = e := by
      intro n; induction n with
      | zero => simpa using hae_eq
      | succ n ih => rw [pow_succ', mul_assoc, ih, hae_eq]
    have hsub_pow : ∀ n : ℕ, (a - e) ^ (n + 1) = a ^ (n + 1) - e := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, sub_mul, mul_sub, mul_sub, ← pow_succ, hpow_e n, hae_comm, hae_eq,
          he_idem]; abel
    have hk1 : k = (k - 1) + 1 := by omega
    have hsub_k : (a - e) ^ k = 0 := by rw [hk1, hsub_pow (k - 1), ← hk1, sub_self]
    rw [sub_eq_zero.mp (hpow_zero hsub_k), he_idem]
  · have hon : ∀ w : Rˣ, w = 1 := fun w ↦ by
      have hww : w * w = w := Units.ext (h w)
      rw [← one_mul w, ← inv_mul_cancel w, mul_assoc, hww, inv_mul_cancel]
    rw [hon u, hon v]

theorem subsingleton_units_iff (R : Type u) [Ring R] [Finite R] :
    Subsingleton Rˣ ↔ Subsingleton R ∨ IsBooleanRing R :=
  (subsingleton_units_iff_forall_isIdempotentElem R).trans
    (forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing R)

theorem subsingleton_unitRing_iff (R : Type u) [CommRing R] [Finite R] :
    Subsingleton (UnitRing R) ↔ Subsingleton R ∨ IsBooleanRing R :=
  (subsingleton_unitRing_iff_units R).trans (subsingleton_units_iff R)

theorem subsingleton_unitRing_of_nontrivial_iff (R : Type u) [CommRing R] [Finite R]
    [Nontrivial R] : Subsingleton (UnitRing R) ↔ IsBooleanRing R := by
  rw [subsingleton_unitRing_iff]
  exact ⟨fun h ↦ h.elim (fun hS ↦ False.elim (@false_of_nontrivial_of_subsingleton R ‹_› hS)) id,
    Or.inr⟩

/-- `U^{k+1}(R)` is trivial if and only if `U^k(R)` is trivial or boolean. -/
theorem subsingleton_generalizedUnits_succ_iff (k : ℕ) (R : Type u) [CommRing R] [Finite R] :
    Subsingleton (GeneralizedUnits (k + 1) R) ↔
      Subsingleton (GeneralizedUnits k R) ∨ IsBooleanRing (GeneralizedUnits k R) := by
  rw [(generalizedUnitsSuccRingEquiv k R).toEquiv.subsingleton_congr]
  exact subsingleton_unitRing_iff (GeneralizedUnits k R)

/-- If `R` is trivial (`Subsingleton`), then `U^k(R)` is trivial for every `k`. -/
theorem subsingleton_generalizedUnits_of_subsingleton (k : ℕ) (R : Type u)
    [CommRing R] [Finite R] [Subsingleton R] : Subsingleton (GeneralizedUnits k R) := by
  induction k with
  | zero => exact ‹Subsingleton R›
  | succ k ih => exact (subsingleton_generalizedUnits_succ_iff k R).mpr (Or.inl ih)

/-- Triviality of `U^j(R)` propagates to `U^k(R)` for all `j ≤ k`. -/
theorem subsingleton_generalizedUnits_of_le {j k : ℕ} (hjk : j ≤ k) {R : Type u}
    [CommRing R] [Finite R] (h : Subsingleton (GeneralizedUnits j R)) :
    Subsingleton (GeneralizedUnits k R) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; rw [add_comm]
  exact (generalizedUnitsAddRingEquiv d j R).toEquiv.subsingleton_congr.mpr
    (subsingleton_generalizedUnits_of_subsingleton d (GeneralizedUnits j R))

/-- If `U^j(R)` is boolean, then `U^k(R)` is trivial for every `k > j`. -/
theorem subsingleton_generalizedUnits_of_isBooleanRing_of_lt {j k : ℕ} (hjk : j < k) {R : Type u}
    [CommRing R] [Finite R] (h : IsBooleanRing (GeneralizedUnits j R)) :
    Subsingleton (GeneralizedUnits k R) :=
  subsingleton_generalizedUnits_of_le (Nat.succ_le_of_lt hjk)
    ((subsingleton_generalizedUnits_succ_iff j R).mpr (Or.inr h))

/-- Binary product characterization of `IsBooleanRing`. -/
theorem isBooleanRing_prod_iff {R : Type u} {S : Type v} [Semiring R] [Semiring S] :
    IsBooleanRing (R × S) ↔
      (Subsingleton R ∨ IsBooleanRing R) ∧ (Subsingleton S ∨ IsBooleanRing S) ∧
        (IsBooleanRing R ∨ IsBooleanRing S) := by
  have hidem : (∀ p : R × S, IsIdempotentElem p) ↔
      (∀ r : R, IsIdempotentElem r) ∧ (∀ s : S, IsIdempotentElem s) :=
    ⟨fun h ↦ ⟨fun r ↦ congrArg Prod.fst (h (r, 0)), fun s ↦ congrArg Prod.snd (h (0, s))⟩,
     fun ⟨hr, hs⟩ ⟨r, s⟩ ↦ Prod.ext (hr r) (hs s)⟩
  have hnon : Nontrivial (R × S) ↔ Nontrivial R ∨ Nontrivial S :=
    ⟨fun ⟨⟨r₁, s₁⟩, ⟨r₂, s₂⟩, hne⟩ ↦ by
      by_contra h'; push Not at h'
      exact hne (Prod.ext (@Subsingleton.elim _ h'.1 r₁ r₂) (@Subsingleton.elim _ h'.2 s₁ s₂)),
     fun h ↦ h.elim (fun ⟨r₁, r₂, hr⟩ ↦ ⟨(r₁, 0), (r₂, 0), fun he ↦ hr (congrArg Prod.fst he)⟩)
       (fun ⟨s₁, s₂, hs⟩ ↦ ⟨(0, s₁), (0, s₂), fun he ↦ hs (congrArg Prod.snd he)⟩)⟩
  rw [isBooleanRing_def, hnon, hidem]
  exact ⟨fun ⟨hRS, hR, hS⟩ ↦
      ⟨(forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing R).mp hR,
       (forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing S).mp hS,
       hRS.imp (fun hNR ↦ ⟨hNR, hR⟩) (fun hNS ↦ ⟨hNS, hS⟩)⟩,
    fun ⟨hR, hS, hBool⟩ ↦ ⟨hBool.imp IsBooleanRing.nontrivial IsBooleanRing.nontrivial,
      (forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing R).mpr hR,
      (forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing S).mpr hS⟩⟩

theorem isBooleanRing_prod_of_subsingleton_left {R : Type u} {S : Type v}
    [Semiring R] [Semiring S] [Subsingleton R] : IsBooleanRing (R × S) ↔ IsBooleanRing S :=
  isBooleanRing_congr (RingEquiv.prodComm.trans (RingEquiv.prodZeroRing S R).symm)

theorem isBooleanRing_prod_of_subsingleton_right {R : Type u} {S : Type v}
    [Semiring R] [Semiring S] [Subsingleton S] : IsBooleanRing (R × S) ↔ IsBooleanRing R :=
  isBooleanRing_congr (RingEquiv.prodZeroRing R S).symm

/-- Indexed product characterization of `IsBooleanRing`. -/
theorem isBooleanRing_pi_iff {ι : Type u} {R : ι → Type v} [∀ i, Semiring (R i)] :
    IsBooleanRing ((i : ι) → R i) ↔
      (∀ i, Subsingleton (R i) ∨ IsBooleanRing (R i)) ∧ ∃ i, IsBooleanRing (R i) := by
  classical
  have hidem : (∀ f : (i : ι) → R i, IsIdempotentElem f) ↔ ∀ i, ∀ x : R i, IsIdempotentElem x := by
    refine ⟨fun h i x ↦ ?_, fun h f ↦ funext fun i ↦ h i (f i)⟩
    let f : (j : ι) → R j := fun j ↦ if hj : j = i then hj ▸ x else 0
    change x * x = x; simpa [f] using congr_fun (h f) i
  have hnon : Nontrivial ((i : ι) → R i) ↔ ∃ i, Nontrivial (R i) :=
    ⟨fun ⟨f, g, hfg⟩ ↦ by
      by_contra h; push Not at h
      exact hfg (funext fun i ↦ @Subsingleton.elim _ (h i) (f i) (g i)),
     fun ⟨i, x, y, hxy⟩ ↦ ⟨fun j ↦ if hj : j = i then hj ▸ x else 0,
       fun j ↦ if hj : j = i then hj ▸ y else 0, fun heq ↦ hxy (by simpa using congr_fun heq i)⟩⟩
  rw [isBooleanRing_def, hnon, hidem]
  exact ⟨fun ⟨⟨i, hNi⟩, hall⟩ ↦
      ⟨fun j ↦ (forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing (R j)).mp (hall j),
       ⟨i, hNi, hall i⟩⟩,
    fun ⟨hall, ⟨i, hBi⟩⟩ ↦ ⟨⟨i, hBi.1⟩,
      fun j ↦ (forall_isIdempotentElem_iff_subsingleton_or_isBooleanRing (R j)).mpr (hall j)⟩⟩

/-- `ZMod n` is a boolean ring (`Nontrivial` and idempotent) if and only if `n = 2`. -/
@[simp]
theorem isBooleanRing_zmod_iff (n : ℕ) : IsBooleanRing (ZMod n) ↔ n = 2 := by
  refine ⟨fun ⟨hN, hId⟩ ↦ ?_,
    fun h ↦ by subst h; refine ⟨inferInstance, ?_⟩; change ∀ x : ZMod 2, x * x = x; decide⟩
  have hn1 : n ≠ 1 := ZMod.nontrivial_iff.mp hN
  have htwo_idem : ((2 : ZMod n) * 2) = 2 := hId 2
  have htwo_zero : (2 : ZMod n) = 0 := add_left_cancel (a := (2 : ZMod n)) <| by
    calc (2 : ZMod n) + 2 = 2 * 2 := by ring
      _ = 2 + 0 := by rw [htwo_idem, add_zero]
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using htwo_zero)
  have hn0 : n ≠ 0 := fun h0 ↦ by rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by omega)
  have hle : n ≤ 2 := Nat.le_of_dvd (by omega) hdvd; omega

/-- `ZMod 2` is a boolean ring (`1 ≠ 0` and idempotent). -/
theorem isBooleanRing_zmod_two : IsBooleanRing (ZMod 2) := (isBooleanRing_zmod_iff 2).mpr rfl

theorem subsingleton_or_isBooleanRing_zmod_iff (n : ℕ) :
    Subsingleton (ZMod n) ∨ IsBooleanRing (ZMod n) ↔ n = 1 ∨ n = 2 := by
  rw [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]

/-- In any nontrivial finite ring `R`, `|Rˣ| < |R|` because `0 ∉ Rˣ`. -/
theorem natCard_units_lt (R : Type u) [Ring R] [Finite R] [Nontrivial R] :
    Nat.card Rˣ < Nat.card R := by
  classical
  let _ : Fintype R := Fintype.ofFinite R; let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let s : Finset R := Finset.univ.map ⟨Units.val, Units.val_injective⟩
  have hs_lt : s.card < (Finset.univ : Finset R).card :=
    Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, fun heq ↦ by
      rcases Finset.mem_map.mp (heq ▸ Finset.mem_univ (0 : R)) with ⟨u, -, hu⟩
      have hu0 : (u : R) = 0 := hu; exact not_isUnit_zero (hu0 ▸ u.isUnit)⟩
  simpa [s] using hs_lt

/-- The cardinality of `UnitRing R` equals the cardinality of `Rˣ`. -/
theorem natCard_unitRing_eq_units (R : Type u) [CommRing R] [Finite R] :
    Nat.card (UnitRing R) = Nat.card Rˣ :=
  Nat.card_congr ((unitRingAddEquiv R).toEquiv.trans Additive.toMul)

/-- For any nontrivial finite commutative ring `R`, `|U(R)| < |R|`. -/
theorem natCard_unitRing_lt (R : Type u) [CommRing R] [Finite R] [Nontrivial R] :
    Nat.card (UnitRing R) < Nat.card R := natCard_unitRing_eq_units R ▸ natCard_units_lt R

/-- Strict cardinality decrease `|U^{k+1}(R)| < |U^k(R)|` whenever `U^k(R)` is nontrivial. -/
theorem natCard_generalizedUnits_succ_lt {k : ℕ} {R : Type u} [CommRing R] [Finite R]
    (h : Nontrivial (GeneralizedUnits k R)) :
    Nat.card (GeneralizedUnits (k + 1) R) < Nat.card (GeneralizedUnits k R) := by
  rw [Nat.card_congr (generalizedUnitsSuccRingEquiv k R).toEquiv]
  exact natCard_unitRing_lt (GeneralizedUnits k R)

/-- Every nontrivial finite commutative ring `R` eventually reaches a boolean generalized group of
units `U^k(R)` followed immediately by the trivial ring `U^{k+1}(R)`. -/
theorem exists_isBooleanRing_and_subsingleton_succ_generalizedUnits (R : Type u)
    [CommRing R] [Finite R] [Nontrivial R] :
    ∃ k : ℕ, IsBooleanRing (GeneralizedUnits k R) ∧ Subsingleton (GeneralizedUnits (k + 1) R) := by
  suffices ∀ n : ℕ, ∀ (S : Type u) [CommRing S] [Finite S] [Nontrivial S], Nat.card S ≤ n →
      ∃ k : ℕ, IsBooleanRing (GeneralizedUnits k S) ∧ Subsingleton (GeneralizedUnits (k + 1) S) from
    this (Nat.card R) R le_rfl
  intro n; induction n with
  | zero => intro S _ _ _ hle; have := Nat.card_pos (α := S); omega
  | succ n ih =>
    intro S _ _ _ hle; rcases subsingleton_or_nontrivial (UnitRing S) with hSub | hNon
    · exact ⟨0, (subsingleton_unitRing_of_nontrivial_iff S).mp hSub, hSub⟩
    · exact ih (UnitRing S) (by have := natCard_unitRing_lt S; omega) |>
        fun ⟨k, hB, hT⟩ ↦ ⟨k + 1, hB, hT⟩

/-! ### Section 2 preliminaries: prime-power units of `ZMod n` -/

/-- `U¹(ZMod 2)` is trivial (`Subsingleton`). -/
theorem generalizedUnits_one_zmod_two_subsingleton :
    Subsingleton (GeneralizedUnits 1 (ZMod 2)) :=
  (subsingleton_unitRing_iff_units (ZMod 2)).mpr inferInstance

/-- `U¹(ZMod 2)` is ring-isomorphic to `ZMod 1`. -/
theorem generalizedUnits_one_zmod_two_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 2) ≃+* ZMod 1) :=
  have _ := generalizedUnits_one_zmod_two_subsingleton; ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-- `U^k(ZMod 1)` is trivial (`Subsingleton`) for all `k`. -/
theorem generalizedUnits_zmod_one_subsingleton (k : ℕ) :
    Subsingleton (GeneralizedUnits k (ZMod 1)) :=
  subsingleton_generalizedUnits_of_subsingleton k (ZMod 1)

/-- For `k ≥ 1`, `U^k(ZMod 2)` is trivial (`Subsingleton`). -/
theorem generalizedUnits_zmod_two_subsingleton {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (GeneralizedUnits k (ZMod 2)) :=
  subsingleton_generalizedUnits_of_le hk generalizedUnits_one_zmod_two_subsingleton

/-- For `a ≥ 2`, `(ZMod (2 ^ a))ˣ` is isomorphic to `ZMod 2 × ZMod (2 ^ (a - 2))`. -/
noncomputable def unitsZModTwoPowMulEquiv {a : ℕ} (ha : 2 ≤ a) :
    (ZMod (2 ^ a))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (a - 2))) :=
  (Units.mapEquiv (ZMod.ringEquivCongr (by rw [Nat.sub_add_cancel ha])).toMulEquiv).trans
    (TauCeti.ZMod.unitsTwoPowEquiv (a - 2))

/-- For `a ≥ 2`, `U(ZMod (2 ^ a))` is ring-isomorphic to `ZMod 2 × ZMod (2 ^ (a - 2))`. -/
theorem generalizedUnits_one_zmod_two_pow_ringEquiv {a : ℕ} (ha : 2 ≤ a) :
    Nonempty (GeneralizedUnits 1 (ZMod (2 ^ a)) ≃+* ZMod 2 × ZMod (2 ^ (a - 2))) :=
  unitRing_ringEquiv_of_mulEquiv_zmod_prod (unitsZModTwoPowMulEquiv ha)

/-- `U¹(ZMod 4)` is ring-isomorphic to `ZMod 2`. -/
theorem generalizedUnits_one_zmod_four_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 4) ≃+* ZMod 2) := by
  obtain ⟨e⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv (a := 2) (by omega)
  have _ : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
  exact ⟨e.trans (RingEquiv.prodZeroRing (ZMod 2) (ZMod (2 ^ 0))).symm⟩

/-- For an odd prime `p` and `α ≥ 1`, `(ZMod (p ^ α))ˣ` is isomorphic to
`ZMod (p - 1) × ZMod (p ^ (α - 1))`. -/
noncomputable def unitsZModOddPrimePowMulEquiv {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) :
    (ZMod (p ^ α))ˣ ≃* Multiplicative (ZMod (p - 1) × ZMod (p ^ (α - 1))) := by
  have _ : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hcyc : IsCyclic (ZMod (p ^ α))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 α
  have hcard : Nat.card (ZMod (p ^ α))ˣ = (p - 1) * p ^ (α - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega), mul_comm]
  have hcop : Nat.Coprime (p - 1) (p ^ (α - 1)) :=
    ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).symm.pow_right (α - 1)
  exact (zmodCyclicMulEquiv hcyc).symm.trans <| AddEquiv.toMultiplicative <|
    (ZMod.ringEquivCongr hcard).toAddEquiv.trans (ZMod.chineseRemainder hcop).toAddEquiv

/-- For an odd prime `p` and `α ≥ 1`, `U(ZMod (p ^ α))` is ring-isomorphic to
`ZMod (p - 1) × ZMod (p ^ (α - 1))`. -/
theorem generalizedUnits_one_zmod_odd_prime_pow_ringEquiv {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 1 ≤ α) :
    Nonempty (GeneralizedUnits 1 (ZMod (p ^ α)) ≃+* ZMod (p - 1) × ZMod (p ^ (α - 1))) := by
  have _ : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have _ : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have _ : NeZero (p ^ (α - 1)) := ⟨pow_ne_zero (α - 1) hp.ne_zero⟩
  exact unitRing_ringEquiv_of_mulEquiv_zmod_prod (unitsZModOddPrimePowMulEquiv hp hp2 hα)

/-- For an odd prime `p`, `U¹(ZMod p)` is ring-isomorphic to `ZMod (p - 1)`. -/
theorem generalizedUnits_one_zmod_odd_prime_ringEquiv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nonempty (GeneralizedUnits 1 (ZMod p) ≃+* ZMod (p - 1)) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e0⟩ := generalizedUnits_congr_ringEquiv 1 (ZMod.ringEquivCongr (pow_one p).symm)
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 (le_refl 1)
  have _ : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact ⟨(e0.trans e1).trans (RingEquiv.prodZeroRing (ZMod (p - 1)) (ZMod (p ^ 0))).symm⟩

/-! ### Prime-power CRT decomposition of `ZMod n` and `U^k(ZMod n)` -/

/-- Prime-power Chinese remainder ring decomposition of `ZMod n` for `n ≠ 0`. -/
noncomputable def zmodRingEquivProdPrimeFactors (n : ℕ) [NeZero n] :
    ZMod n ≃+* ((p : n.primeFactors) → ZMod ((p : ℕ) ^ n.factorization p)) :=
  ZMod.equivPi n (NeZero.ne n)

/-- Prime-power Chinese remainder ring decomposition of `U^k(ZMod n)` for `n ≠ 0`. -/
theorem generalizedUnits_zmod_primeFactors_ringEquiv (k n : ℕ) [NeZero n] :
    Nonempty (GeneralizedUnits k (ZMod n) ≃+*
      ((p : n.primeFactors) → GeneralizedUnits k (ZMod ((p : ℕ) ^ n.factorization p)))) := by
  have _ (p : n.primeFactors) : NeZero ((p : ℕ) ^ n.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  exact generalizedUnits_pi_of_ringEquiv k (zmodRingEquivProdPrimeFactors n)

/-- Chinese remainder splitting of `U^k(ZMod (m * n))` for nonzero coprime `m, n`. -/
theorem generalizedUnits_zmod_mul_of_coprime (k : ℕ) {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : Nat.Coprime m n) :
    Nonempty (GeneralizedUnits k (ZMod (m * n)) ≃+*
      GeneralizedUnits k (ZMod m) × GeneralizedUnits k (ZMod n)) := by
  have _ : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  exact generalizedUnits_prod_of_ringEquiv k (ZMod.chineseRemainder hmn)

/-! ### Trivial and boolean `U(ZMod n)` and divisibility criteria -/

private lemma primeFactors_forall_iff_dvd {n M : ℕ} (hn : n ≠ 0) (hM : M ≠ 0)
    (P : ℕ → ℕ → Prop) (hP : ∀ {p α : ℕ}, p.Prime → 1 ≤ α → (P p α ↔ p ^ α ∣ M)) :
    (∀ p : n.primeFactors, P p (n.factorization p)) ↔ n ∣ M := by
  rw [← Nat.factorization_le_iff_dvd hn hM]
  refine ⟨fun h p ↦ ?_, fun hle ⟨p, hp⟩ ↦ ?_⟩
  · by_cases hp : p ∈ n.primeFactors
    · obtain ⟨hp_prime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
      exact (hp_prime.pow_dvd_iff_le_factorization hM).mp
        ((hP hp_prime (hp_prime.factorization_pos_of_dvd hn hdvd)).mp (h ⟨p, hp⟩))
    · simp [Finsupp.notMem_support_iff.mp (fun hs ↦ hp (Nat.support_factorization n ▸ hs))]
  · obtain ⟨hp_prime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact (hP hp_prime (hp_prime.factorization_pos_of_dvd hn hdvd)).mpr
      ((hp_prime.pow_dvd_iff_le_factorization hM).mpr (hle p))

/-- For prime `p` and `α ≥ 1`, `U(ZMod (p ^ α))` is trivial if and only if `p = 2` and `α = 1`. -/
theorem subsingleton_unitRing_zmod_prime_pow_iff {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits 1 (ZMod (p ^ α))) ↔ p = 2 ∧ α = 1 := by
  have _ : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rw [show GeneralizedUnits 1 (ZMod (p ^ α)) = UnitRing (ZMod (p ^ α)) from rfl,
    subsingleton_unitRing_iff_units, ← Fintype.card_le_one_iff_subsingleton,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hpos : 0 < p ^ (α - 1) * (p - 1) :=
    mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)
  rw [show (p ^ (α - 1) * (p - 1) ≤ 1 ↔ p ^ (α - 1) * (p - 1) = 1) by omega, mul_eq_one]
  refine ⟨fun ⟨hpow, hp1⟩ ↦ ?_, fun ⟨hp_eq, hα_eq⟩ ↦ by subst hp_eq; subst hα_eq; norm_num⟩
  have hp_eq : p = 2 := by have := hp.two_le; omega
  subst hp_eq
  have hα0 : α - 1 = 0 := by
    by_contra hne; exact absurd hpow (Nat.one_lt_pow hne (by omega)).ne'
  exact ⟨rfl, by omega⟩

/-- For prime `p` and `α ≥ 1`, `U(ZMod (p ^ α))` is a boolean ring if and only if
`(p = 2 ∧ (α = 2 ∨ α = 3)) ∨ (p = 3 ∧ α = 1)`. -/
theorem isBooleanRing_unitRing_zmod_prime_pow_iff {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    IsBooleanRing (GeneralizedUnits 1 (ZMod (p ^ α))) ↔
      (p = 2 ∧ (α = 2 ∨ α = 3)) ∨ (p = 3 ∧ α = 1) := by
  by_cases hp2 : p = 2
  · subst hp2; rcases eq_or_lt_of_le hα with rfl | hα2
    · rw [pow_one]; have _ := generalizedUnits_one_zmod_two_subsingleton
      exact iff_of_false (not_isBooleanRing_of_subsingleton _) (by omega)
    · obtain ⟨e⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv (a := α) (by omega)
      rw [isBooleanRing_congr e, isBooleanRing_prod_iff]
      simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨-, h1 | h2, -⟩
        · have : α - 2 = 0 := by
            by_contra hne; exact absurd h1 (Nat.one_lt_pow hne (by omega)).ne'
          exact Or.inl ⟨trivial, Or.inl (by omega)⟩
        · have : α - 2 = 1 := by
            rcases h : α - 2 with _ | _ | m
            · rw [h] at h2; norm_num at h2
            · rfl
            · rw [h] at h2
              have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega); omega
          exact Or.inl ⟨trivial, Or.inr (by omega)⟩
      · rintro (⟨-, rfl | rfl⟩ | ⟨hfalse, -⟩)
        · exact ⟨Or.inr trivial, Or.inl rfl, Or.inl trivial⟩
        · exact ⟨Or.inr trivial, Or.inr rfl, Or.inl trivial⟩
        · omega
  · obtain ⟨e⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 hα
    rw [isBooleanRing_congr e, isBooleanRing_prod_iff]
    simp only [ZMod.subsingleton_iff, isBooleanRing_zmod_iff]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    refine ⟨?_, ?_⟩
    · rintro ⟨hp1, h1 | h2, -⟩
      · have hp_eq : p = 3 := by rcases hp1 with h | h <;> omega
        subst hp_eq
        have : α - 1 = 0 := by
          by_contra hne; exact absurd h1 (Nat.one_lt_pow hne (by omega)).ne'
        exact Or.inr ⟨rfl, by omega⟩
      · have hp_eq : p = 3 := by rcases hp1 with h | h <;> omega
        subst hp_eq; rcases h : α - 1 with _ | m
        · rw [h] at h2; norm_num at h2
        · rw [h, pow_succ'] at h2; have : 3 ∣ 2 := ⟨3 ^ m, h2.symm⟩; omega
    · rintro (⟨hfalse, -⟩ | ⟨rfl, rfl⟩)
      · omega
      · exact ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩

/-- For `n ≠ 0`, `U(ZMod n)` is trivial if and only if `n = 1` or `n = 2`. -/
theorem subsingleton_unitRing_zmod_iff (n : ℕ) [NeZero n] :
    Subsingleton (GeneralizedUnits 1 (ZMod n)) ↔ n = 1 ∨ n = 2 := by
  obtain ⟨e⟩ := generalizedUnits_zmod_primeFactors_ringEquiv 1 n
  rw [e.toEquiv.subsingleton_congr, subsingleton_pi_ring_iff]
  have hdvd : (∀ p : n.primeFactors,
      Subsingleton (GeneralizedUnits 1 (ZMod ((p : ℕ) ^ n.factorization p)))) ↔ n ∣ 2 :=
    primeFactors_forall_iff_dvd (NeZero.ne n) (by norm_num)
      (fun p α ↦ Subsingleton (GeneralizedUnits 1 (ZMod (p ^ α)))) fun {p α} hp hα ↦ by
        rw [subsingleton_unitRing_zmod_prime_pow_iff hp hα]
        refine ⟨fun ⟨hp_eq, hα_eq⟩ ↦ by subst hp_eq; subst hα_eq; norm_num, fun hd ↦ ?_⟩
        have hle : p ^ α ≤ 2 := Nat.le_of_dvd (by omega) hd
        have hp_le : p ≤ 2 := le_trans (Nat.le_self_pow (by omega) p) hle
        have hp2 : p = 2 := by have := hp.two_le; omega
        subst hp2; rcases (by omega : α = 1 ∨ 2 ≤ α) with rfl | h2
        · exact ⟨rfl, rfl⟩
        · have : 2 ^ 2 ≤ 2 ^ α := Nat.pow_le_pow_right (by omega) h2; omega
  rw [hdvd]; have hn0 : n ≠ 0 := NeZero.ne n
  exact ⟨fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega,
    fun h ↦ by rcases h with rfl | rfl <;> norm_num⟩

/-- For `n ≠ 0`, `U^2(ZMod n)` is trivial if and only if `n` divides `24`. -/
theorem subsingleton_generalizedUnits_two_zmod_iff (n : ℕ) [NeZero n] :
    Subsingleton (GeneralizedUnits 2 (ZMod n)) ↔ n ∣ 24 := by
  obtain ⟨e⟩ := generalizedUnits_zmod_primeFactors_ringEquiv 2 n
  rw [e.toEquiv.subsingleton_congr, subsingleton_pi_ring_iff]
  exact primeFactors_forall_iff_dvd (NeZero.ne n) (by norm_num)
    (fun p α ↦ Subsingleton (GeneralizedUnits 2 (ZMod (p ^ α)))) fun {p α} hp hα ↦ by
      have _ : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
      rw [subsingleton_generalizedUnits_succ_iff, subsingleton_unitRing_zmod_prime_pow_iff hp hα,
        isBooleanRing_unitRing_zmod_prime_pow_iff hp hα]
      refine ⟨fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
        fun hdvd ↦ ?_⟩
      have hp_dvd : p ∣ 24 := (dvd_pow_self p (by omega : α ≠ 0)).trans hdvd
      have hp_le : p ≤ 24 := Nat.le_of_dvd (by omega) hp_dvd
      have h23 : p = 2 ∨ p = 3 := by
        interval_cases p <;>
          first | exact absurd hp (by decide) | exact absurd hp_dvd (by decide) | omega
      rcases h23 with rfl | rfl
      · have : ¬ 4 ≤ α := fun h4 ↦ absurd ((pow_dvd_pow 2 h4).trans hdvd) (by decide)
        rcases (by omega : α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · have : ¬ 2 ≤ α := fun h2 ↦ absurd ((pow_dvd_pow 3 h2).trans hdvd) (by decide)
        exact Or.inr (Or.inr ⟨rfl, by omega⟩)

/-- For `n ≠ 0`, `U(ZMod n)` is a boolean ring if and only if `n ∈ {3, 4, 6, 8, 12, 24}`. -/
theorem isBooleanRing_unitRing_zmod_iff (n : ℕ) [NeZero n] :
    IsBooleanRing (GeneralizedUnits 1 (ZMod n)) ↔ n ∈ ({3, 4, 6, 8, 12, 24} : Finset ℕ) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hiff : IsBooleanRing (GeneralizedUnits 1 (ZMod n)) ↔
      Subsingleton (GeneralizedUnits 2 (ZMod n)) ∧
        ¬ Subsingleton (GeneralizedUnits 1 (ZMod n)) := by
    rw [subsingleton_generalizedUnits_succ_iff]
    exact ⟨fun hB ↦ ⟨Or.inr hB, fun _ ↦ not_isBooleanRing_of_subsingleton _ hB⟩,
      fun ⟨hSB, hnot⟩ ↦ hSB.elim (fun hS ↦ False.elim (hnot hS)) id⟩
  rw [hiff, subsingleton_generalizedUnits_two_zmod_iff, subsingleton_unitRing_zmod_iff]
  refine ⟨fun ⟨hdvd, hnot⟩ ↦ ?_, fun hmem ↦ by fin_cases hmem <;> decide⟩
  have hle : n ≤ 24 := Nat.le_of_dvd (by omega) hdvd; interval_cases n <;> simp_all

/-- If `n ∈ {4, 8, 12, 24}` (`2^2, 2^3, 2^2 × 3, 2^3 × 3`), then `U(ZMod n)` is a boolean ring. -/
theorem isBooleanRing_unitRing_zmod_of_mem_four_eight_twelve_twentyFour {n : ℕ}
    (hn : n ∈ ({4, 8, 12, 24} : Finset ℕ)) :
    IsBooleanRing (GeneralizedUnits 1 (ZMod n)) := by
  have _ : NeZero n := ⟨by fin_cases hn <;> decide⟩
  rw [isBooleanRing_unitRing_zmod_iff]; fin_cases hn <;> decide

/-! ### Worked example: `R = ZMod 338` -/

/-- Chinese remainder decomposition `ZMod 338 ≃+* ZMod 2 × ZMod (13 ^ 2)`. -/
def zmod338RingEquiv : ZMod 338 ≃+* ZMod 2 × ZMod (13 ^ 2) :=
  (ZMod.ringEquivCongr (by norm_num : 338 = 2 * 13 ^ 2)).trans
    (ZMod.chineseRemainder (by decide : Nat.Coprime 2 (13 ^ 2)))

private lemma unitRing_zmod_twelve_ringEquiv :
    Nonempty (UnitRing (ZMod 12) ≃+* ZMod 2 × ZMod 2) := by
  obtain ⟨eA⟩ := unitRing_congr_ringEquiv <|
    (ZMod.ringEquivCongr (by norm_num : 12 = 4 * 3)).trans
      (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3))
  obtain ⟨eB⟩ := unitRing_prod_ringEquiv (ZMod 4) (ZMod 3)
  obtain ⟨e4⟩ := generalizedUnits_one_zmod_four_ringEquiv
  obtain ⟨e3⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 3) (by decide) (by omega)
  exact ⟨eA.trans (eB.trans (e4.prodCongr e3))⟩

/-- First generalized group of units of `ZMod 338`: `U¹(ZMod 338) ≃+* ZMod 12 × ZMod 13`. -/
theorem generalizedUnits_one_zmod_338_ringEquiv :
    Nonempty (GeneralizedUnits 1 (ZMod 338) ≃+* ZMod 12 × ZMod 13) := by
  have _ := generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e0⟩ := generalizedUnits_congr_ringEquiv 1 zmod338RingEquiv
  obtain ⟨e1⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod (13 ^ 2))
  obtain ⟨e2⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv
    (p := 13) (α := 2) (by decide) (by omega) (by omega)
  exact ⟨e0.trans (e1.trans e2)⟩

/-- Second generalized group of units of `ZMod 338`: `U²(ZMod 338) ≃+* ℤ₂ × ℤ₂ × ℤ₁₂`. -/
theorem generalizedUnits_two_zmod_338_ringEquiv :
    Nonempty (GeneralizedUnits 2 (ZMod 338) ≃+* ZMod 2 × ZMod 2 × ZMod 12) := by
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_338_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e1
  obtain ⟨eProd⟩ := unitRing_prod_ringEquiv (ZMod 12) (ZMod 13)
  obtain ⟨eU12⟩ := unitRing_zmod_twelve_ringEquiv
  obtain ⟨eU13⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv (p := 13) (by decide) (by omega)
  exact ⟨(generalizedUnitsSuccRingEquiv 1 (ZMod 338)).trans <| eStep.trans <|
    eProd.trans ((eU12.prodCongr eU13).trans (prodAssocRingEquiv (ZMod 2) (ZMod 2) (ZMod 12)))⟩

/-- Third generalized group of units of `ZMod 338`: `U³(ZMod 338) ≃+* ZMod 2 × ZMod 2`. -/
theorem generalizedUnits_three_zmod_338_ringEquiv :
    Nonempty (GeneralizedUnits 3 (ZMod 338) ≃+* ZMod 2 × ZMod 2) := by
  have _ := generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_338_ringEquiv
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e2
  obtain ⟨eDrop1⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 2 × ZMod 12)
  obtain ⟨eDrop2⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod 12)
  obtain ⟨eU12⟩ := unitRing_zmod_twelve_ringEquiv
  exact ⟨(generalizedUnitsSuccRingEquiv 2 (ZMod 338)).trans <|
    eStep.trans (eDrop1.trans (eDrop2.trans eU12))⟩

/-- `U³(ZMod 338)` is a boolean ring. -/
theorem isBooleanRing_generalizedUnits_three_zmod_338 :
    IsBooleanRing (GeneralizedUnits 3 (ZMod 338)) := by
  obtain ⟨e3⟩ := generalizedUnits_three_zmod_338_ringEquiv
  rw [isBooleanRing_congr e3, isBooleanRing_prod_iff]
  exact ⟨Or.inr isBooleanRing_zmod_two, Or.inr isBooleanRing_zmod_two,
    Or.inl isBooleanRing_zmod_two⟩

/-- `U⁴(ZMod 338)` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_four_zmod_338 :
    Subsingleton (GeneralizedUnits 4 (ZMod 338)) :=
  (subsingleton_generalizedUnits_succ_iff 3 (ZMod 338)).mpr
    (Or.inr isBooleanRing_generalizedUnits_three_zmod_338)

/-- Fourth generalized group of units of `ZMod 338`: `U⁴(ZMod 338) ≃+* ZMod 1`. -/
theorem generalizedUnits_four_zmod_338_ringEquiv :
    Nonempty (GeneralizedUnits 4 (ZMod 338) ≃+* ZMod 1) :=
  have _ := subsingleton_generalizedUnits_four_zmod_338; ⟨ringEquivOfSubsingleton _ (ZMod 1)⟩

/-! ### `U^3` prime-power formulas and triviality criterion `n ∣ 131040` -/

/-- For `a ≥ 4`, `U²(ZMod (2 ^ a))` is ring-isomorphic to `ZMod 2 × ZMod (2 ^ (a - 4))`. -/
theorem generalizedUnits_two_zmod_two_pow_ringEquiv {a : ℕ} (ha : 4 ≤ a) :
    Nonempty (GeneralizedUnits 2 (ZMod (2 ^ a)) ≃+* ZMod 2 × ZMod (2 ^ (a - 4))) := by
  have _ := generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv (a := a) (by omega)
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e1
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod (2 ^ (a - 2)))
  obtain ⟨e2⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv (a := a - 2) (by omega)
  exact ⟨(generalizedUnitsSuccRingEquiv 1 (ZMod (2 ^ a))).trans <| eStep.trans <| eDrop.trans
    (e2.trans ((RingEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (by rw [show a - 2 - 2 = a - 4 by omega]))))⟩

/-- For `a < 6`, `U³(ZMod (2 ^ a))` is trivial (`Subsingleton`). -/
theorem subsingleton_generalizedUnits_three_zmod_two_pow {a : ℕ} (ha : a < 6) :
    Subsingleton (GeneralizedUnits 3 (ZMod (2 ^ a))) := by
  by_cases ha4 : a < 4
  · exact subsingleton_generalizedUnits_of_le (by omega : 2 ≤ 3)
      ((subsingleton_generalizedUnits_two_zmod_iff (2 ^ a)).mpr (by interval_cases a <;> decide))
  · obtain ⟨e2⟩ := generalizedUnits_two_zmod_two_pow_ringEquiv (a := a) (by omega)
    rw [subsingleton_generalizedUnits_succ_iff, e2.toEquiv.subsingleton_congr,
      isBooleanRing_congr e2]; refine Or.inr ?_; rw [isBooleanRing_prod_iff]; interval_cases a
    · have hsub1 : Subsingleton (ZMod (2 ^ (4 - 4))) := by
        rw [Nat.sub_self, pow_zero]; infer_instance
      exact ⟨Or.inr isBooleanRing_zmod_two, Or.inl hsub1, Or.inl isBooleanRing_zmod_two⟩
    · exact ⟨Or.inr isBooleanRing_zmod_two, Or.inr isBooleanRing_zmod_two,
        Or.inl isBooleanRing_zmod_two⟩

/-- For `a ≥ 6`, `U³(ZMod (2 ^ a))` is ring-isomorphic to `ZMod 2 × ZMod (2 ^ (a - 6))`. -/
theorem generalizedUnits_three_zmod_two_pow_ringEquiv {a : ℕ} (ha : 6 ≤ a) :
    Nonempty (GeneralizedUnits 3 (ZMod (2 ^ a)) ≃+* ZMod 2 × ZMod (2 ^ (a - 6))) := by
  have _ := generalizedUnits_one_zmod_two_subsingleton
  obtain ⟨e2⟩ := generalizedUnits_two_zmod_two_pow_ringEquiv (a := a) (by omega)
  obtain ⟨eStep⟩ := unitRing_congr_ringEquiv e2
  obtain ⟨eDrop⟩ := generalizedUnits_prod_right_of_subsingleton 1 (ZMod 2) (ZMod (2 ^ (a - 4)))
  obtain ⟨e3⟩ := generalizedUnits_one_zmod_two_pow_ringEquiv (a := a - 4) (by omega)
  exact ⟨(generalizedUnitsSuccRingEquiv 2 (ZMod (2 ^ a))).trans <| eStep.trans <| eDrop.trans
    (e3.trans ((RingEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (by rw [show a - 4 - 2 = a - 6 by omega]))))⟩

/-- For an odd prime `p` and `α = 1`, `U^3(ZMod (p ^ 1))` is ring-isomorphic to
`U^2(ZMod (p - 1))`. -/
theorem generalizedUnits_three_zmod_odd_prime_pow_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nonempty (GeneralizedUnits 3 (ZMod (p ^ 1)) ≃+* GeneralizedUnits 2 (ZMod (p - 1))) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩; have _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have _ : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨ePow⟩ := generalizedUnits_congr_ringEquiv 1 (ZMod.ringEquivCongr (pow_one p))
  obtain ⟨eU1⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
  exact generalizedUnits_congr_ringEquiv 2 (ePow.trans eU1)

/-- For an odd prime `p` and `α = 2`, `U^3(ZMod (p ^ 2))` is ring-isomorphic to
`U^2(ZMod (p - 1)) × U(ZMod (p - 1))`. -/
theorem generalizedUnits_three_zmod_odd_prime_pow_eq_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nonempty (GeneralizedUnits 3 (ZMod (p ^ 2)) ≃+*
      GeneralizedUnits 2 (ZMod (p - 1)) × GeneralizedUnits 1 (ZMod (p - 1))) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩; have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have _ : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨eU1⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 (α := 2) (by omega)
  obtain ⟨eProd⟩ := generalizedUnits_prod_of_ringEquiv 2 eU1
  obtain ⟨ePow⟩ := generalizedUnits_congr_ringEquiv 2 (ZMod.ringEquivCongr (pow_one p))
  obtain ⟨eUp⟩ := generalizedUnits_one_zmod_odd_prime_ringEquiv hp hp2
  obtain ⟨eRight⟩ := generalizedUnits_congr_ringEquiv 1 eUp
  exact ⟨eProd.trans ((RingEquiv.refl _).prodCongr (ePow.trans eRight))⟩

/-- For an odd prime `p` and `α ≥ 3`, `U^3(ZMod (p ^ α))` is ring-isomorphic to
`U^2(ZMod (p - 1)) × U(ZMod (p - 1)) × ZMod (p - 1) × ZMod (p ^ (α - 3))`. -/
theorem generalizedUnits_three_zmod_odd_prime_pow_ge_three {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : 3 ≤ α) :
    Nonempty (GeneralizedUnits 3 (ZMod (p ^ α)) ≃+*
      GeneralizedUnits 2 (ZMod (p - 1)) × GeneralizedUnits 1 (ZMod (p - 1)) ×
        ZMod (p - 1) × ZMod (p ^ (α - 3))) := by
  have _ (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have _ : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  obtain ⟨e1⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 (α := α) (by omega)
  obtain ⟨eProd1⟩ := generalizedUnits_prod_of_ringEquiv 2 e1
  obtain ⟨e2⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 (α := α - 1) (by omega)
  let e2' : GeneralizedUnits 1 (ZMod (p ^ (α - 1))) ≃+* ZMod (p - 1) × ZMod (p ^ (α - 2)) :=
    e2.trans ((RingEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (congrArg (p ^ ·) (by omega : α - 1 - 1 = α - 2))))
  obtain ⟨eProd2⟩ := generalizedUnits_prod_of_ringEquiv 1 e2'
  obtain ⟨e3⟩ := generalizedUnits_one_zmod_odd_prime_pow_ringEquiv hp hp2 (α := α - 2) (by omega)
  let e3' : GeneralizedUnits 1 (ZMod (p ^ (α - 2))) ≃+* ZMod (p - 1) × ZMod (p ^ (α - 3)) :=
    e3.trans ((RingEquiv.refl _).prodCongr
      (ZMod.ringEquivCongr (congrArg (p ^ ·) (by omega : α - 2 - 1 = α - 3))))
  exact ⟨eProd1.trans
    ((RingEquiv.refl _).prodCongr (eProd2.trans ((RingEquiv.refl _).prodCongr e3')))⟩

private theorem subsingleton_generalizedUnits_three_zmod_prime_pow_iff {p α : ℕ}
    (hp : p.Prime) (hα : 1 ≤ α) :
    Subsingleton (GeneralizedUnits 3 (ZMod (p ^ α))) ↔
      (p = 2 ∧ α ≤ 5) ∨ (p = 3 ∧ α ≤ 2) ∨ (p = 5 ∧ α = 1) ∨
        (p = 7 ∧ α = 1) ∨ (p = 13 ∧ α = 1) := by
  by_cases hp2 : p = 2
  · subst hp2; by_cases ha : α < 6
    · exact iff_of_true (subsingleton_generalizedUnits_three_zmod_two_pow ha)
        (Or.inl ⟨rfl, by omega⟩)
    · obtain ⟨e⟩ := generalizedUnits_three_zmod_two_pow_ringEquiv (a := α) (by omega)
      refine iff_of_false ?_ (by omega); rw [e.toEquiv.subsingleton_congr]; intro hS
      exact @false_of_nontrivial_of_subsingleton (ZMod 2) inferInstance
        ⟨fun x y ↦ congrArg Prod.fst (@Subsingleton.elim _ hS (x, 0) (y, 0))⟩
  · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    have _ : NeZero (p - 1) := ⟨by omega⟩
    rcases (by omega : α = 1 ∨ α = 2 ∨ 3 ≤ α) with rfl | rfl | hα3
    · obtain ⟨e⟩ := generalizedUnits_three_zmod_odd_prime_pow_eq_one hp hp2
      rw [e.toEquiv.subsingleton_congr, subsingleton_generalizedUnits_two_zmod_iff]
      refine ⟨fun hdvd ↦ ?_,
        fun h ↦ by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num⟩
      have : p - 1 ≤ 24 := Nat.le_of_dvd (by omega) hdvd; have : p ≤ 25 := by omega
      interval_cases p <;>
        first | exact absurd hp (by decide) | exact absurd hdvd (by decide) | omega
    · obtain ⟨e⟩ := generalizedUnits_three_zmod_odd_prime_pow_eq_two hp hp2
      rw [e.toEquiv.subsingleton_congr]; refine ⟨fun hS ↦ ?_, ?_⟩
      · have hU1 : Subsingleton (GeneralizedUnits 1 (ZMod (p - 1))) :=
          ⟨fun x y ↦ congrArg Prod.snd (@Subsingleton.elim _ hS (0, x) (0, y))⟩
        rw [subsingleton_unitRing_zmod_iff] at hU1; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rintro (⟨h, -⟩ | ⟨rfl, -⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> try omega
        have _ := generalizedUnits_one_zmod_two_subsingleton
        have _ := generalizedUnits_zmod_two_subsingleton (k := 2) (by omega); exact inferInstance
    · obtain ⟨e⟩ := generalizedUnits_three_zmod_odd_prime_pow_ge_three hp hp2 hα3
      refine iff_of_false ?_ (by omega); rw [e.toEquiv.subsingleton_congr]; intro hS
      have hZp1 : Subsingleton (ZMod (p - 1)) :=
        ⟨fun x y ↦ congrArg (fun q ↦ q.2.2.1) (@Subsingleton.elim _ hS (0, 0, x, 0) (0, 0, y, 0))⟩
      rw [ZMod.subsingleton_iff] at hZp1; omega

/-- For `n ≠ 0`, `U^3(ZMod n)` is trivial if and only if `n` divides `131040`
(`131040 = 2^5 · 3^2 · 5 · 7 · 13`). -/
theorem subsingleton_generalizedUnits_three_zmod_iff (n : ℕ) [NeZero n] :
    Subsingleton (GeneralizedUnits 3 (ZMod n)) ↔ n ∣ 131040 := by
  obtain ⟨e⟩ := generalizedUnits_zmod_primeFactors_ringEquiv 3 n
  rw [e.toEquiv.subsingleton_congr, subsingleton_pi_ring_iff]
  exact primeFactors_forall_iff_dvd (NeZero.ne n) (by norm_num)
    (fun p α ↦ Subsingleton (GeneralizedUnits 3 (ZMod (p ^ α)))) fun {p α} hp hα ↦ by
      rw [subsingleton_generalizedUnits_three_zmod_prime_pow_iff hp hα]; refine ⟨?_, fun hdvd ↦ ?_⟩
      · rintro (⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          first | exact (pow_dvd_pow _ hle).trans (by decide) | decide
      · have hp_dvd : p ∣ 131040 := (dvd_pow_self p (by omega : α ≠ 0)).trans hdvd
        have eq_of {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp hq).mp h
        have hp_mem : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
          rcases hp.dvd_mul.mp (show p ∣ 10080 * 13 from hp_dvd) with hd1 | hd13
          · rcases hp.dvd_mul.mp (show p ∣ 1440 * 7 from hd1) with hd2 | hd7
            · rcases hp.dvd_mul.mp (show p ∣ 288 * 5 from hd2) with hd3 | hd5
              · rcases hp.dvd_mul.mp (show p ∣ 2 ^ 5 * 3 ^ 2 from hd3) with h2 | h3
                · exact Or.inl (eq_of Nat.prime_two (hp.dvd_of_dvd_pow h2))
                · exact Or.inr (Or.inl (eq_of Nat.prime_three (hp.dvd_of_dvd_pow h3)))
              · exact Or.inr (Or.inr (Or.inl (eq_of (by decide) hd5)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of (by decide) hd7))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_of (by decide) hd13))))
        have bnd (b : ℕ) (hnb : ¬ p ^ b ∣ 131040) : α < b := by
          by_contra hle; exact hnb ((pow_dvd_pow p (by omega : b ≤ α)).trans hdvd)
        rcases hp_mem with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, Nat.lt_succ_iff.mp (bnd 6 (by decide))⟩
        · exact Or.inr (Or.inl ⟨rfl, Nat.lt_succ_iff.mp (bnd 3 (by decide))⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by have := bnd 2 (by decide); omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by have := bnd 2 (by decide); omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by have := bnd 2 (by decide); omega⟩)))

end Papers.arxiv_2101_00103

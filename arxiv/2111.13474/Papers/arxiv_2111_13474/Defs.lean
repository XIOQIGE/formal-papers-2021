module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad El-Hindi, Therrar Kadri, "On The
   Generalized Multiplicative Euler Phi Function", arXiv:2111.13474,
   https://arxiv.org/abs/2111.13474. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing

/-!
# Iterated Groups of Units and the Generalized Euler Phi Function

This module defines the El-Kassar--Chehade canonical commutative ring structure on any finite
commutative group (via its unique invariant-factor decomposition), proves ring-product rigidity for
finite products of modular rings `ZMod m` using Ulm invariants and the Chinese Remainder Theorem,
constructs the $k$-th iterated group of units $U^k(R)$ of any finite commutative ring $R$, and
defines the generalized Euler phi function $\varphi^k(n) = |U^k(\mathbb{Z}/n\mathbb{Z})|$ alongside
the $k$-fold iterated Euler totient $\Phi^k(n) = \varphi^{[k]}(n)$.

## Main declarations

- `canonicalRing`: canonical commutative ring associated to a finite commutative group via its
  invariant factors (`CommGroup.invariantFactors`).
- `nonempty_ringEquiv_of_addEquiv_pi_zmod`: additive isomorphism between finite products of nonzero
  modular rings `ZMod (m i)` upgrades to a ring isomorphism.
- `canonicalRing_congr`, `canonicalRing_zmod_equiv`, `canonicalRing_prod_equiv`,
  `canonicalRing_pi_equiv`: functoriality and product preservation of `canonicalRing`.
- `iteratedUnits`: the $k$-th iterated group of units $U^k(R)$ of a finite commutative ring $R$.
- `iteratedUnits_congr`, `iteratedUnits_prod_equiv`, `iteratedUnits_pi_equiv`,
  `iteratedUnits_zmod_mul_equiv`, `iteratedUnits_succ_equiv_zmod`: isomorphism, product, CRT, and
  step-reduction equivalences for `iteratedUnits`.
- `genTotient`, `genTotientArith`: the generalized Euler phi function $\varphi^k(n)$
  (`\label{der}`).
- `iterTotient`: the $k$-fold iterated Euler totient $\Phi^k(n)$.

## Source correspondence

- `main.tex` (`arXiv:2111.13474`):
  - Section 1--2 (`main.tex:110-153`): `canonicalRing`, `iteratedUnits`.
  - Definition `\label{der}` (`main.tex:234-241`): `genTotient`, `genTotient_def`,
    `genTotient_eq_natCard`.
  - Section 4 (`main.tex:468-470`): `iterTotient`, `iterTotient_def`.
-/

public section

namespace Papers.arxiv_2111_13474

open scoped BigOperators

section CanonicalRing

/-- The canonical commutative ring associated to a finite commutative group `G` via its unique
invariant-factor decomposition (El-Kassar--Chehade 2006). -/
@[expose] def canonicalRing (G : Type*) [CommGroup G] [Finite G] : Type :=
  ∀ i : Fin (CommGroup.invariantFactors G).length, ZMod (CommGroup.invariantFactors G)[i]

private lemma invariantFactors_get_pos (G : Type*) [CommGroup G] [Finite G]
    (i : Fin (CommGroup.invariantFactors G).length) :
    0 < (CommGroup.invariantFactors G)[i] := by
  have hchain := CommGroup.isInvariantFactorChain_invariantFactors (G := G)
  have hmem : (CommGroup.invariantFactors G)[i] ∈ CommGroup.invariantFactors G :=
    List.getElem_mem i.isLt
  have hgt : 1 < (CommGroup.invariantFactors G)[i] :=
    (AddCommGroup.isInvariantFactorChain_iff.mp hchain).1 _ hmem
  omega

/-- Canonical commutative ring instance on `canonicalRing G`. -/
noncomputable instance instCommRingCanonicalRing (G : Type*) [CommGroup G] [Finite G] :
    CommRing (canonicalRing G) :=
  inferInstanceAs (CommRing (∀ i : Fin (CommGroup.invariantFactors G).length,
    ZMod (CommGroup.invariantFactors G)[i]))

/-- Finiteness of `canonicalRing G`. -/
instance instFiniteCanonicalRing (G : Type*) [CommGroup G] [Finite G] :
    Finite (canonicalRing G) := by
  have : ∀ i : Fin (CommGroup.invariantFactors G).length,
      NeZero (CommGroup.invariantFactors G)[i] := fun i ↦
    ⟨Nat.ne_of_gt (invariantFactors_get_pos G i)⟩
  exact inferInstanceAs (Finite (∀ i : Fin (CommGroup.invariantFactors G).length,
    ZMod (CommGroup.invariantFactors G)[i]))

/-- The multiplicative group associated to the additive group of `canonicalRing G` is isomorphic
to `G`. -/
theorem nonempty_mulEquiv_multiplicative_canonicalRing (G : Type*) [CommGroup G] [Finite G] :
    Nonempty (G ≃* Multiplicative (canonicalRing G)) := by
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors (G := G)
  refine ⟨e.trans ?_⟩
  exact
    { toFun := fun f ↦ Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
      invFun := fun f i ↦ Multiplicative.ofAdd ((Multiplicative.toAdd f) i)
      left_inv := fun f ↦ by ext i; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Additive isomorphism between `Additive G` and `canonicalRing G`. -/
theorem nonempty_addEquiv_canonicalRing (G : Type*) [CommGroup G] [Finite G] :
    Nonempty (Additive G ≃+ canonicalRing G) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_multiplicative_canonicalRing G
  exact ⟨(MulEquiv.toAdditive e).trans (AddEquiv.refl _)⟩

/-! ### Ring-product rigidity for finite products of `ZMod` -/

private noncomputable def zmodPiPrimePowRingEquiv {ι : Type*} (m : ι → ℕ)
    (hm : ∀ i, m i ≠ 0) :
    (∀ i, ZMod (m i)) ≃+*
      ∀ x : Σ i : ι, (m i).primeFactors, ZMod (x.2.1 ^ (m x.1).factorization x.2) :=
  (RingEquiv.piCongrRight fun i ↦ ZMod.equivPi (m i) (hm i)).trans
    { toFun := fun f x ↦ f x.1 x.2
      invFun := fun g i p ↦ g ⟨i, p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

private lemma card_filter_primePow_eq_ulmInvariant {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, m i ≠ 0) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((Finset.univ : Finset (Σ i : ι, (m i).primeFactors)).filter
      (fun x ↦ x.2.1 = p ∧ (m x.1).factorization x.2 = k + 1)).card =
      AddCommGroup.ulmInvariant (∀ i, ZMod (m i)) p k := by
  have : ∀ i, NeZero (m i) := fun i ↦ ⟨hm i⟩
  have : ∀ x : Σ i : ι, (m i).primeFactors,
      NeZero (x.2.1 ^ (m x.1).factorization x.2) := fun x ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors x.2.2).ne_zero⟩
  have he := (zmodPiPrimePowRingEquiv m hm).toAddEquiv
  rw [AddCommGroup.ulmInvariant_congr he p k, AddCommGroup.ulmInvariant_pi _ hp k]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hqx : Nat.Prime x.2.1 := Nat.prime_of_mem_primeFactors x.2.2
  rw [AddCommGroup.ulmInvariant_zmod_prime_pow hp hqx ((m x.1).factorization x.2) k]
  by_cases h : x.2.1 = p ∧ (m x.1).factorization x.2 = k + 1
  · simp [h, eq_comm]
  · have h' : ¬ (p = x.2.1 ∧ (m x.1).factorization x.2 = k + 1) := by
      intro ⟨h1, h2⟩; exact h ⟨h1.symm, h2⟩
    simp [h, h']

/-- **Ring-product rigidity**: if two finite products of nonzero modular rings `ZMod (m i)` and
`ZMod (n j)` are isomorphic as additive groups, then they are isomorphic as commutative rings. -/
theorem nonempty_ringEquiv_of_addEquiv_pi_zmod {ι κ : Type*} [Finite ι] [Finite κ]
    (m : ι → ℕ) (n : κ → ℕ) (hm : ∀ i, m i ≠ 0) (hn : ∀ j, n j ≠ 0)
    (e : (∀ i, ZMod (m i)) ≃+ (∀ j, ZMod (n j))) :
    Nonempty ((∀ i, ZMod (m i)) ≃+* (∀ j, ZMod (n j))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  let α := Σ i : ι, (m i).primeFactors
  let β := Σ j : κ, (n j).primeFactors
  let fα : α → ℕ × ℕ := fun x ↦ (x.2.1, (m x.1).factorization x.2)
  let fβ : β → ℕ × ℕ := fun y ↦ (y.2.1, (n y.1).factorization y.2)
  have hcard : ∀ pk : ℕ × ℕ,
      (Finset.univ.filter (fun x : α ↦ fα x = pk)).card =
        (Finset.univ.filter (fun y : β ↦ fβ y = pk)).card := by
    rintro ⟨p, s⟩
    by_cases hps : p.Prime ∧ 1 ≤ s
    · rcases hps with ⟨hp, hs⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
      have hα : (Finset.univ.filter (fun x : α ↦ fα x = (p, k + 1))).card =
          AddCommGroup.ulmInvariant (∀ i, ZMod (m i)) p k := by
        simpa [fα, Prod.mk.injEq] using card_filter_primePow_eq_ulmInvariant m hm hp k
      have hβ : (Finset.univ.filter (fun y : β ↦ fβ y = (p, k + 1))).card =
          AddCommGroup.ulmInvariant (∀ j, ZMod (n j)) p k := by
        simpa [fβ, Prod.mk.injEq] using card_filter_primePow_eq_ulmInvariant n hn hp k
      rw [hα, hβ, AddCommGroup.ulmInvariant_congr e p k]
    · have hemptyα : Finset.univ.filter (fun x : α ↦ fα x = (p, s)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        simp only [fα, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩
        have hpos : 0 < (m x.1).factorization x.2 :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors x.2.2) (hm x.1)
            (Nat.dvd_of_mem_primeFactors x.2.2)
        exact hps ⟨Nat.prime_of_mem_primeFactors x.2.2, hpos⟩
      have hemptyβ : Finset.univ.filter (fun y : β ↦ fβ y = (p, s)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        simp only [fβ, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, rfl⟩
        have hpos : 0 < (n y.1).factorization y.2 :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors y.2.2) (hn y.1)
            (Nat.dvd_of_mem_primeFactors y.2.2)
        exact hps ⟨Nat.prime_of_mem_primeFactors y.2.2, hpos⟩
      rw [hemptyα, hemptyβ, Finset.card_empty, Finset.card_empty]
  have hfiber : ∀ pk : ℕ × ℕ, Nonempty ({x : α // fα x = pk} ≃ {y : β // fβ y = pk}) := by
    intro pk
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa [Fintype.card_subtype] using hcard pk
  let ψ : α ≃ β :=
    (Equiv.sigmaFiberEquiv fα).symm.trans <|
      (Equiv.sigmaCongrRight fun pk ↦ (hfiber pk).some).trans <|
        Equiv.sigmaFiberEquiv fβ
  have hψ : ∀ x : α, fβ (ψ x) = fα x := by
    intro x
    exact ((hfiber (fα x)).some ⟨x, rfl⟩).2
  have hmod : ∀ x : α, (ψ x).2.1 ^ (n (ψ x).1).factorization (ψ x).2 =
      x.2.1 ^ (m x.1).factorization x.2 := by
    intro x
    have h := hψ x
    simp only [fα, fβ, Prod.mk.injEq] at h
    rw [h.2, h.1]
  refine ⟨(zmodPiPrimePowRingEquiv m hm).trans <|
    (RingEquiv.piCongrRight fun x ↦ ZMod.ringEquivCongr (hmod x).symm).trans <|
    (RingEquiv.piCongrLeft (fun y : β ↦ ZMod (y.2.1 ^ (n y.1).factorization y.2)) ψ).trans <|
    (zmodPiPrimePowRingEquiv n hn).symm⟩

/-- Isomorphic finite commutative groups induce isomorphic canonical rings. -/
theorem canonicalRing_congr {G H : Type*} [CommGroup G] [CommGroup H] [Finite G] [Finite H]
    (e : G ≃* H) : Nonempty (canonicalRing G ≃+* canonicalRing H) := by
  have he : canonicalRing G ≃+ canonicalRing H :=
    (nonempty_addEquiv_canonicalRing G).some.symm.trans <|
      (MulEquiv.toAdditive e).trans (nonempty_addEquiv_canonicalRing H).some
  exact nonempty_ringEquiv_of_addEquiv_pi_zmod _ _
    (fun i ↦ Nat.ne_of_gt (invariantFactors_get_pos G i))
    (fun j ↦ Nat.ne_of_gt (invariantFactors_get_pos H j)) he

/-- The canonical ring of `Multiplicative (ZMod n)` (for `n ≠ 0`) is ring-isomorphic to
`ZMod n`. -/
theorem canonicalRing_zmod_equiv {n : ℕ} [NeZero n] :
    Nonempty (canonicalRing (Multiplicative (ZMod n)) ≃+* ZMod n) := by
  have h1 : canonicalRing (Multiplicative (ZMod n)) ≃+ (∀ _ : Unit, ZMod n) :=
    (nonempty_addEquiv_canonicalRing (Multiplicative (ZMod n))).some.symm.trans
      (AddEquiv.piUnique (fun _ : Unit ↦ ZMod n)).symm
  obtain ⟨e⟩ := nonempty_ringEquiv_of_addEquiv_pi_zmod _ (fun _ : Unit ↦ n)
    (fun i ↦ Nat.ne_of_gt (invariantFactors_get_pos (Multiplicative (ZMod n)) i))
    (fun _ ↦ NeZero.ne n) h1
  exact ⟨e.trans (RingEquiv.piUnique (fun _ : Unit ↦ ZMod n))⟩

/-- The canonical ring functor preserves binary products of finite commutative groups. -/
theorem canonicalRing_prod_equiv (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H] :
    Nonempty (canonicalRing (G × H) ≃+* canonicalRing G × canonicalRing H) := by
  let ι := Fin (CommGroup.invariantFactors G).length ⊕ Fin (CommGroup.invariantFactors H).length
  let m : ι → ℕ := Sum.elim
    (fun i ↦ (CommGroup.invariantFactors G)[i])
    (fun j ↦ (CommGroup.invariantFactors H)[j])
  have hm : ∀ x : ι, m x ≠ 0 := by
    rintro (i | j)
    · exact Nat.ne_of_gt (invariantFactors_get_pos G i)
    · exact Nat.ne_of_gt (invariantFactors_get_pos H j)
  let eSum : (∀ x : ι, ZMod (m x)) ≃+* canonicalRing G × canonicalRing H :=
    { toFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
      invFun := fun p x ↦ match x with | Sum.inl i => p.1 i | Sum.inr j => p.2 j
      left_inv := fun f ↦ by ext (i | j) <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eProdAdd : Additive (G × H) ≃+ Additive G × Additive H :=
    { toFun := fun x ↦ (Additive.ofMul (Additive.toMul x).1, Additive.ofMul (Additive.toMul x).2)
      invFun := fun p ↦ Additive.ofMul (Additive.toMul p.1, Additive.toMul p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hadd : canonicalRing (G × H) ≃+ (∀ x : ι, ZMod (m x)) :=
    (nonempty_addEquiv_canonicalRing (G × H)).some.symm.trans <|
      eProdAdd.trans <|
        (AddEquiv.prodCongr (nonempty_addEquiv_canonicalRing G).some
          (nonempty_addEquiv_canonicalRing H).some).trans eSum.symm.toAddEquiv
  obtain ⟨e⟩ := nonempty_ringEquiv_of_addEquiv_pi_zmod _ m
    (fun i ↦ Nat.ne_of_gt (invariantFactors_get_pos (G × H) i)) hm hadd
  exact ⟨e.trans eSum⟩

/-- The canonical ring functor preserves finite products of finite commutative groups. -/
theorem canonicalRing_pi_equiv {ι : Type*} [Finite ι] (G : ι → Type*)
    [∀ i, CommGroup (G i)] [∀ i, Finite (G i)] :
    Nonempty (canonicalRing (∀ i, G i) ≃+* ∀ i, canonicalRing (G i)) := by
  let κ := Σ i : ι, Fin (CommGroup.invariantFactors (G i)).length
  let m : κ → ℕ := fun x ↦ (CommGroup.invariantFactors (G x.1))[x.2]
  have hm : ∀ x : κ, m x ≠ 0 := fun x ↦
    Nat.ne_of_gt (invariantFactors_get_pos (G x.1) x.2)
  let eSigma : (∀ x : κ, ZMod (m x)) ≃+* ∀ i, canonicalRing (G i) :=
    { toFun := fun f i j ↦ f ⟨i, j⟩
      invFun := fun g x ↦ g x.1 x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let ePiAdd : Additive (∀ i, G i) ≃+ ∀ i, Additive (G i) :=
    { toFun := fun x i ↦ Additive.ofMul ((Additive.toMul x) i)
      invFun := fun f ↦ Additive.ofMul (fun i ↦ Additive.toMul (f i))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hadd : canonicalRing (∀ i, G i) ≃+ (∀ x : κ, ZMod (m x)) :=
    (nonempty_addEquiv_canonicalRing (∀ i, G i)).some.symm.trans <|
      ePiAdd.trans <|
      (AddEquiv.piCongrRight fun i ↦ (nonempty_addEquiv_canonicalRing (G i)).some).trans
        eSigma.symm.toAddEquiv
  obtain ⟨e⟩ := nonempty_ringEquiv_of_addEquiv_pi_zmod _ m
    (fun i ↦ Nat.ne_of_gt (invariantFactors_get_pos (∀ i, G i) i)) hm hadd
  exact ⟨e.trans eSigma⟩

/-- If `G` is trivial, then `canonicalRing G` is trivial. -/
theorem subsingleton_canonicalRing_of_subsingleton (G : Type*) [CommGroup G] [Finite G]
    [Subsingleton G] : Subsingleton (canonicalRing G) := by
  obtain ⟨e⟩ := nonempty_addEquiv_canonicalRing G
  exact e.symm.injective.subsingleton

end CanonicalRing

section IteratedUnits

universe u v w

/-- The $k$-th iterated group of units $U^k(R)$ of a finite commutative ring $R$
(El-Kassar--Chehade 2006). For $k = 0$ this is `Multiplicative R`, for $k = 1$ it is `Rˣ`, and for
$k \ge 2$ it iterates via the canonical ring structure `canonicalRing` on the previous unit
group. -/
@[expose] def iteratedUnits : (k : ℕ) → (R : Type u) → [CommRing R] → [Finite R] → Type u
  | 0, R, _, _ => Multiplicative R
  | 1, R, _, _ => Rˣ
  | k + 2, R, _, _ => iteratedUnits (k + 1) (ULift.{u} (canonicalRing Rˣ))

/-- Canonical `CommGroup` structure on `iteratedUnits k R`. -/
noncomputable instance instCommGroupIteratedUnits :
    (k : ℕ) → (R : Type u) → [CommRing R] → [Finite R] → CommGroup (iteratedUnits k R)
  | 0, R, _, _ => inferInstanceAs (CommGroup (Multiplicative R))
  | 1, R, _, _ => inferInstanceAs (CommGroup Rˣ)
  | k + 2, R, _, _ =>
      instCommGroupIteratedUnits (k + 1) (ULift.{u} (canonicalRing Rˣ))

/-- Finiteness of `iteratedUnits k R`. -/
instance instFiniteIteratedUnits :
    (k : ℕ) → (R : Type u) → [CommRing R] → [Finite R] → Finite (iteratedUnits k R)
  | 0, R, _, _ => inferInstanceAs (Finite (Multiplicative R))
  | 1, R, _, _ => inferInstanceAs (Finite Rˣ)
  | k + 2, R, _, _ =>
      instFiniteIteratedUnits (k + 1) (ULift.{u} (canonicalRing Rˣ))

/-- At level `0`, `iteratedUnits 0 R` is canonically `Multiplicative R`. -/
noncomputable def iteratedUnitsZeroEquiv (R : Type u) [CommRing R] [Finite R] :
    iteratedUnits 0 R ≃* Multiplicative R :=
  MulEquiv.refl _

/-- At level `1`, `iteratedUnits 1 R` is canonically `Rˣ`. -/
noncomputable def iteratedUnitsOneEquiv (R : Type u) [CommRing R] [Finite R] :
    iteratedUnits 1 R ≃* Rˣ :=
  MulEquiv.refl _

/-- Recursion step for `iteratedUnits`: at level `k + 2`, `iteratedUnits (k + 2) R` is
`iteratedUnits (k + 1) (ULift (canonicalRing Rˣ))`. -/
noncomputable def iteratedUnitsSuccTwoEquiv (k : ℕ) (R : Type u) [CommRing R] [Finite R] :
    iteratedUnits (k + 2) R ≃* iteratedUnits (k + 1) (ULift.{u} (canonicalRing Rˣ)) :=
  MulEquiv.refl _

/-- A ring isomorphism `R ≃+* S` induces a group isomorphism `iteratedUnits k R ≃*
iteratedUnits k S` at every level `k` (even across universes). -/
theorem iteratedUnits_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Finite R] [Finite S] (e : R ≃+* S) :
    ∀ k : ℕ, Nonempty (iteratedUnits k R ≃* iteratedUnits k S)
  | 0 => ⟨(iteratedUnitsZeroEquiv R).trans <|
      (AddEquiv.toMultiplicative e.toAddEquiv).trans (iteratedUnitsZeroEquiv S).symm⟩
  | 1 => ⟨(iteratedUnitsOneEquiv R).trans <|
      (Units.mapEquiv e.toMulEquiv).trans (iteratedUnitsOneEquiv S).symm⟩
  | k + 2 => by
      obtain ⟨eRing⟩ := canonicalRing_congr (Units.mapEquiv e.toMulEquiv)
      have eLift : ULift.{u} (canonicalRing Rˣ) ≃+* ULift.{v} (canonicalRing Sˣ) :=
        ULift.ringEquiv.trans (eRing.trans ULift.ringEquiv.symm)
      obtain ⟨ih⟩ := iteratedUnits_congr eLift (k + 1)
      exact ⟨(iteratedUnitsSuccTwoEquiv k R).trans <|
        ih.trans (iteratedUnitsSuccTwoEquiv k S).symm⟩

/-- For every `k ≥ 1`, `iteratedUnits (k + 1) R` is isomorphic to the unit group of the canonical
ring on `iteratedUnits k R`. -/
theorem iteratedUnits_succ_equiv {R : Type u} [CommRing R] [Finite R] :
    ∀ k : ℕ, 1 ≤ k →
      Nonempty (iteratedUnits (k + 1) R ≃* (canonicalRing (iteratedUnits k R))ˣ)
  | 0, hk => absurd hk (by decide)
  | 1, _ => by
      have eU : (ULift.{u} (canonicalRing Rˣ))ˣ ≃* (canonicalRing Rˣ)ˣ :=
        Units.mapEquiv ULift.ringEquiv.toMulEquiv
      exact ⟨(iteratedUnitsSuccTwoEquiv 0 R).trans <|
        (iteratedUnitsOneEquiv _).trans eU⟩
  | k + 2, _ => by
      obtain ⟨ih⟩ := iteratedUnits_succ_equiv (R := ULift.{u} (canonicalRing Rˣ)) (k + 1) (by omega)
      obtain ⟨eC⟩ := canonicalRing_congr (iteratedUnitsSuccTwoEquiv k R).symm
      exact ⟨(iteratedUnitsSuccTwoEquiv (k + 1) R).trans <|
        ih.trans (Units.mapEquiv eC.toMulEquiv)⟩

/-- `iteratedUnits k` preserves binary products of finite commutative rings. -/
theorem iteratedUnits_prod_equiv {R S : Type u} [CommRing R] [CommRing S] [Finite R] [Finite S] :
    ∀ k : ℕ, Nonempty (iteratedUnits k (R × S) ≃* iteratedUnits k R × iteratedUnits k S)
  | 0 => by
      let eProd : Multiplicative (R × S) ≃* Multiplicative R × Multiplicative S :=
        { toFun := fun x ↦ (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
            Multiplicative.ofAdd (Multiplicative.toAdd x).2)
          invFun := fun p ↦
            Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact ⟨(iteratedUnitsZeroEquiv (R × S)).trans <| eProd.trans
        (MulEquiv.prodCongr (iteratedUnitsZeroEquiv R).symm (iteratedUnitsZeroEquiv S).symm)⟩
  | 1 => ⟨(iteratedUnitsOneEquiv (R × S)).trans <|
      MulEquiv.prodUnits.trans
      (MulEquiv.prodCongr (iteratedUnitsOneEquiv R).symm (iteratedUnitsOneEquiv S).symm)⟩
  | k + 2 => by
      obtain ⟨e1⟩ := canonicalRing_congr (MulEquiv.prodUnits (M := R) (N := S))
      obtain ⟨e2⟩ := canonicalRing_prod_equiv Rˣ Sˣ
      have eRing : ULift.{u} (canonicalRing (R × S)ˣ) ≃+*
          ULift.{u} (canonicalRing Rˣ) × ULift.{u} (canonicalRing Sˣ) :=
        ULift.ringEquiv.trans <| (e1.trans e2).trans <|
          RingEquiv.prodCongr ULift.ringEquiv.symm ULift.ringEquiv.symm
      obtain ⟨eC⟩ := iteratedUnits_congr eRing (k + 1)
      obtain ⟨ih⟩ := iteratedUnits_prod_equiv (R := ULift.{u} (canonicalRing Rˣ))
        (S := ULift.{u} (canonicalRing Sˣ)) (k + 1)
      exact ⟨(iteratedUnitsSuccTwoEquiv k (R × S)).trans <|
        eC.trans <| ih.trans <|
          MulEquiv.prodCongr (iteratedUnitsSuccTwoEquiv k R).symm
            (iteratedUnitsSuccTwoEquiv k S).symm⟩

/-- `iteratedUnits k` preserves finite products of finite commutative rings. -/
theorem iteratedUnits_pi_equiv {ι : Type w} [Finite ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)] :
    ∀ k : ℕ, Nonempty (iteratedUnits k (∀ i, R i) ≃* ∀ i, iteratedUnits k (R i))
  | 0 => by
      let ePi : Multiplicative (∀ i, R i) ≃* ∀ i, Multiplicative (R i) :=
        { toFun := fun x i ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x) i)
          invFun := fun f ↦ Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact ⟨(iteratedUnitsZeroEquiv _).trans <| ePi.trans
        (MulEquiv.piCongrRight fun i ↦ (iteratedUnitsZeroEquiv (R i)).symm)⟩
  | 1 => ⟨(iteratedUnitsOneEquiv _).trans <|
      MulEquiv.piUnits.trans
      (MulEquiv.piCongrRight fun i ↦ (iteratedUnitsOneEquiv (R i)).symm)⟩
  | k + 2 => by
      obtain ⟨e1⟩ := canonicalRing_congr (MulEquiv.piUnits (M := R))
      obtain ⟨e2⟩ := canonicalRing_pi_equiv (fun i ↦ (R i)ˣ)
      have eRing : ULift.{max w u} (canonicalRing (∀ i, R i)ˣ) ≃+*
          ∀ i, ULift.{u} (canonicalRing (R i)ˣ) :=
        ULift.ringEquiv.trans <| (e1.trans e2).trans <|
          RingEquiv.piCongrRight fun _ ↦ ULift.ringEquiv.symm
      obtain ⟨eC⟩ := iteratedUnits_congr eRing (k + 1)
      obtain ⟨ih⟩ := iteratedUnits_pi_equiv (fun i ↦ ULift.{u} (canonicalRing (R i)ˣ)) (k + 1)
      exact ⟨(iteratedUnitsSuccTwoEquiv k _).trans <|
        eC.trans <| ih.trans <|
          MulEquiv.piCongrRight fun i ↦ (iteratedUnitsSuccTwoEquiv k (R i)).symm⟩

/-- If `R` is a trivial finite commutative ring, then `iteratedUnits k R` is trivial for every
`k`. -/
theorem subsingleton_iteratedUnits_of_subsingleton {R : Type u} [CommRing R] [Finite R]
    [Subsingleton R] : ∀ k : ℕ, Subsingleton (iteratedUnits k R)
  | 0 => (iteratedUnitsZeroEquiv R).injective.subsingleton
  | 1 => (iteratedUnitsOneEquiv R).injective.subsingleton
  | k + 2 => by
      have : Subsingleton Rˣ := inferInstance
      have : Subsingleton (canonicalRing Rˣ) :=
        subsingleton_canonicalRing_of_subsingleton Rˣ
      have : Subsingleton (ULift.{u} (canonicalRing Rˣ)) :=
        ULift.down_injective.subsingleton
      have : Subsingleton (iteratedUnits (k + 1) (ULift.{u} (canonicalRing Rˣ))) :=
        subsingleton_iteratedUnits_of_subsingleton (k + 1)
      exact (iteratedUnitsSuccTwoEquiv k R).injective.subsingleton

/-- Step reduction: if `Rˣ ≃* Multiplicative (ZMod m)` (`m ≠ 0`), then for every `k`,
`iteratedUnits (k + 1) R ≃* iteratedUnits k (ZMod m)`. -/
theorem iteratedUnits_succ_equiv_zmod {R : Type u} [CommRing R] [Finite R] {m : ℕ} [NeZero m]
    (e : Rˣ ≃* Multiplicative (ZMod m)) :
    ∀ k : ℕ, Nonempty (iteratedUnits (k + 1) R ≃* iteratedUnits k (ZMod m))
  | 0 => ⟨(iteratedUnitsOneEquiv R).trans <| e.trans (iteratedUnitsZeroEquiv (ZMod m)).symm⟩
  | k + 1 => by
      obtain ⟨e1⟩ := canonicalRing_congr e
      obtain ⟨e2⟩ := canonicalRing_zmod_equiv (n := m)
      have eRing : ULift.{u} (canonicalRing Rˣ) ≃+* ZMod m :=
        ULift.ringEquiv.trans (e1.trans e2)
      obtain ⟨eU⟩ := iteratedUnits_congr eRing (k + 1)
      exact ⟨(iteratedUnitsSuccTwoEquiv k R).trans eU⟩

/-- Step reduction into a product of modular rings: if `Rˣ ≃* Multiplicative (ZMod m × ZMod n)`
(`m, n ≠ 0`), then `iteratedUnits (k + 1) R` is isomorphic to
`iteratedUnits k (ZMod m) × iteratedUnits k (ZMod n)`. -/
theorem iteratedUnits_succ_equiv_zmod_prod {R : Type u} [CommRing R] [Finite R]
    {m n : ℕ} [NeZero m] [NeZero n] (e : Rˣ ≃* Multiplicative (ZMod m × ZMod n)) (k : ℕ) :
    Nonempty (iteratedUnits (k + 1) R ≃* iteratedUnits k (ZMod m) × iteratedUnits k (ZMod n)) := by
  let eProd : Multiplicative (ZMod m × ZMod n) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
    { toFun := fun x ↦ (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
        Multiplicative.ofAdd (Multiplicative.toAdd x).2)
      invFun := fun p ↦ Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  cases k with
  | zero =>
      exact ⟨(iteratedUnitsOneEquiv R).trans <| (e.trans eProd).trans <|
        MulEquiv.prodCongr (iteratedUnitsZeroEquiv (ZMod m)).symm
          (iteratedUnitsZeroEquiv (ZMod n)).symm⟩
  | succ k =>
      obtain ⟨e1⟩ := canonicalRing_congr (e.trans eProd)
      obtain ⟨e2⟩ := canonicalRing_prod_equiv (Multiplicative (ZMod m)) (Multiplicative (ZMod n))
      obtain ⟨em⟩ := canonicalRing_zmod_equiv (n := m)
      obtain ⟨en⟩ := canonicalRing_zmod_equiv (n := n)
      have eRing : ULift.{u} (canonicalRing Rˣ) ≃+* ZMod m × ZMod n :=
        ULift.ringEquiv.trans <| (e1.trans e2).trans (RingEquiv.prodCongr em en)
      obtain ⟨eC⟩ := iteratedUnits_congr eRing (k + 1)
      obtain ⟨eP⟩ := iteratedUnits_prod_equiv (R := ZMod m) (S := ZMod n) (k + 1)
      exact ⟨(iteratedUnitsSuccTwoEquiv k R).trans (eC.trans eP)⟩

/-- Chinese Remainder Theorem for `iteratedUnits`: for coprime positive integers `m, n`,
`U^k(ZMod (m * n)) ≃* U^k(ZMod m) × U^k(ZMod n)`. -/
theorem iteratedUnits_zmod_mul_equiv {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (k : ℕ) :
    Nonempty (iteratedUnits k (ZMod (m * n)) ≃*
      iteratedUnits k (ZMod m) × iteratedUnits k (ZMod n)) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  obtain ⟨e1⟩ := iteratedUnits_congr (ZMod.chineseRemainder h) k
  obtain ⟨e2⟩ := iteratedUnits_prod_equiv (R := ZMod m) (S := ZMod n) k
  exact ⟨e1.trans e2⟩

/-- Prime-power decomposition of `U^k(ZMod n)` for `n ≠ 0`. -/
theorem iteratedUnits_zmod_equiv_pi {n : ℕ} [NeZero n] (k : ℕ) :
    Nonempty (iteratedUnits k (ZMod n) ≃*
      ∀ p : n.primeFactors,
        have : NeZero (p.1 ^ n.factorization p) :=
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
        iteratedUnits k (ZMod (p.1 ^ n.factorization p))) := by
  have : ∀ p : n.primeFactors, NeZero (p.1 ^ n.factorization p) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  obtain ⟨e1⟩ := iteratedUnits_congr (ZMod.equivPi n (NeZero.ne n)) k
  obtain ⟨e2⟩ := iteratedUnits_pi_equiv (fun p : n.primeFactors ↦ ZMod (p.1 ^ n.factorization p)) k
  exact ⟨e1.trans e2⟩

end IteratedUnits

section GenTotient

/-- The generalized Euler phi function $\varphi^k(n) = |U^k(\mathbb{Z}/n\mathbb{Z})|$ for $n > 0$
(and $0$ at $n = 0$), corresponding to Definition `\label{der}`. -/
noncomputable def genTotient (k n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else
    have : NeZero n := ⟨h⟩
    Nat.card (iteratedUnits k (ZMod n))

/-- Definitional equation for `genTotient`. -/
theorem genTotient_def (k n : ℕ) :
    genTotient k n =
      if h : n = 0 then 0
      else
        have : NeZero n := ⟨h⟩
        Nat.card (iteratedUnits k (ZMod n)) := by rfl

/-- For `n ≠ 0`, `genTotient k n` is the cardinality of `U^k(ZMod n)`. -/
theorem genTotient_eq_natCard (k n : ℕ) [NeZero n] :
    genTotient k n = Nat.card (iteratedUnits k (ZMod n)) := by
  rw [genTotient_def, dite_eq_right (NeZero.ne n)]

@[simp]
theorem genTotient_zero_right (k : ℕ) : genTotient k 0 = 0 := by
  rw [genTotient_def, dite_eq_left rfl]

@[simp]
theorem genTotient_zero_left (n : ℕ) : genTotient 0 n = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact genTotient_zero_right 0
  · have : NeZero n := ⟨hn⟩
    rw [genTotient_eq_natCard, Nat.card_congr (iteratedUnitsZeroEquiv (ZMod n)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

@[simp]
theorem genTotient_one_left (n : ℕ) : genTotient 1 n = Nat.totient n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    rw [genTotient_eq_natCard, Nat.card_congr (iteratedUnitsOneEquiv (ZMod n)).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

@[simp]
theorem genTotient_one_right (k : ℕ) : genTotient k 1 = 1 := by
  rw [genTotient_eq_natCard]
  have : Subsingleton (iteratedUnits k (ZMod 1)) :=
    subsingleton_iteratedUnits_of_subsingleton k
  exact Nat.card_unique

/-- For `n ≠ 0`, `genTotient k n` is strictly positive. -/
theorem genTotient_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < genTotient k n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [genTotient_eq_natCard]
  exact Nat.card_pos

/-- Packaging `genTotient k` as an `ArithmeticFunction ℕ`. -/
noncomputable def genTotientArith (k : ℕ) : ArithmeticFunction ℕ where
  toFun := genTotient k
  map_zero' := genTotient_zero_right k

/-- Evaluation of `genTotientArith`. -/
@[simp]
theorem genTotientArith_apply (k n : ℕ) : genTotientArith k n = genTotient k n := by rfl

/-- The $k$-fold iterated Euler totient function $\Phi^k(n) = \varphi(\varphi(\cdots \varphi(n)))$.
-/
def iterTotient (k n : ℕ) : ℕ := Nat.totient^[k] n

/-- Definitional equation for `iterTotient`. -/
theorem iterTotient_def (k n : ℕ) : iterTotient k n = Nat.totient^[k] n := by rfl

@[simp]
theorem iterTotient_zero (n : ℕ) : iterTotient 0 n = n := by rfl

/-- At `k = 1`, `iterTotient 1 n = Nat.totient n`. -/
theorem iterTotient_one (n : ℕ) : iterTotient 1 n = Nat.totient n := by rfl

@[simp]
theorem iterTotient_succ (k n : ℕ) : iterTotient (k + 1) n = Nat.totient (iterTotient k n) := by
  rw [iterTotient_def, Function.iterate_succ_apply', ← iterTotient_def]

/-- Equivalent recursion stepping from the inside: `iterTotient (k + 1) n = iterTotient k (φ n)`. -/
theorem iterTotient_succ_eq (k n : ℕ) : iterTotient (k + 1) n = iterTotient k (Nat.totient n) := by
  rw [iterTotient_def, Function.iterate_succ_apply, ← iterTotient_def]

@[simp]
theorem iterTotient_zero_right (k : ℕ) : iterTotient k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp]
theorem iterTotient_one_right (k : ℕ) : iterTotient k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- For `n > 0`, `iterTotient k n > 0`. -/
theorem iterTotient_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < iterTotient k n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
      rw [iterTotient_succ]
      exact Nat.totient_pos.mpr ih

end GenTotient

end Papers.arxiv_2111_13474

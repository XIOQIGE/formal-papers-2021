module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Martins-Ferreira, "Semi-biproducts
   of monoids", arXiv:2109.06278, https://arxiv.org/abs/2109.06278. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Papers.arxiv_2109_06278.Equivalence
public import Papers.arxiv_2109_06278.Extensions

/-!
# Examples, Counterexamples, and the Erratum Witness

This module formalizes all concrete examples, non-examples, and characterizations from
Sections 1, 3 (``), and 4 (``) of Nelson Martins-Ferreira's
*Semi-biproducts of monoids* (`arXiv:2109.06278`), together with a compiling counterexample to
the printed identity `` in Remark `` item 1.

## Main declarations

- `Papers.arxiv_2109_06278.not_semiBiproduct_natAdd`: the surjective homomorphism
  `+ : ℕ × ℕ →+ ℕ` has trivial kernel yet admits no semi-biproduct structure.
- `Papers.arxiv_2109_06278.backwardSemiBiproduct`: the general backward construction of a
  semi-biproduct from a relation `R ⊆ X × B` and maps `u : B → X`, `q : R → X`.
- `Papers.arxiv_2109_06278.chainSemiBiproduct`, `signZeroSemiBiproduct`,
  `groupBaseSemiBiproduct`, `natOrderSemiBiproduct`, `natOrderIsoProd`: Section 3 examples.
- `Papers.arxiv_2109_06278.MonoidA`, `ex4SemiBiproduct`, `ex4IsLimitKernelFork`,
  `ex4IsColimitCokernelCofork`, `ex4_not_isColimitCokernelCofork_one`: the eight 5-element
  monoids `A₁ .. A₈` of Section 4 and all seven observed properties.
- `Papers.arxiv_2109_06278.erratumPseudoAction`, `erratum_printed_factsystem_false`:
  compiling counterexample to the printed exponent `b * b'` in ``.

## Source correspondence

- Section 1 (`+ : ℕ × ℕ →+ ℕ`): `natAddHom`, `natAddHom_surjective`, `natAddHom_ker_trivial`,
  `not_semiBiproduct_natAdd`.
- Section 3 (``): `BackwardSpec`, `backwardSemiBiproduct`,
  `backwardSemiBiproduct_add_of_q_fst`, `chainSubmonoid`, `chainBackwardSpec`,
  `chainSemiBiproduct`, `chainSemiBiproductIsoBackward`, `chainSemiBiproduct_table`,
  `ex3_signZero_oplus_fail`, `signZeroSemiBiproduct`, `groupBaseSemiBiproduct`,
  `natOrderBackwardSpec`, `natOrderSemiBiproduct`, `natOrderSemiBiproduct_eq_backward`,
  `natOrderIsoProd`.
- Section 4 (`A₁ .. A₈`, items 1–7): `MonoidA`, `ex4_not_semiBiproduct`, `ex4SemiBiproduct`,
  `ex4_s_isHom_iff`, `ex4_q_not_isHom`, `ex4_comm_iff`, `ex4IsLimitKernelFork`,
  `ex4_not_jointly_mono`, `ex4IsColimitCokernelCofork`, `ex4_not_isColimitCokernelCofork_one`,
  `ex4_not_jointly_epi_one`.
- Erratum witnesses: `erratumPseudoAction`, `erratum_printed_factsystem_false` (Remark
  `` item 1 / ``), and `twistedBackwardSpec`,
  `twistedBackwardSpec_not_add_formula` (Section 3 backward-construction addition formula).

## Formalization Notes

- `erratumPseudoAction` is a genuine pseudo-action of the 3-element commutative monoid
  `TruncFin3` on the 2-element commutative monoid `Chain2` whose associated synthetic
  semi-biproduct has 5 elements (and is non-commutative); in it, the printed equation
  `` with exponent `b * b'` is false at `(b, b', b'') = (0, 1, 1)`
  (`0 ≠ 1`), whereas `PseudoAction.factor_cocycle_corr` with exponent `b' * b''` holds
  universally.
- `twistedBackwardSpec` is a genuine `BackwardSpec` on `ℤ × ℤ` (with `u b = b * b` and
  `q (x, b) = x - b * b`) in which the general backward-construction addition formula of
  Section 3 fails at `(1, 1) + (1, 1)`, whereas `backwardSemiBiproduct_add_of_q_fst` proves that
  formula when `q r = r.1.1` (which implies `u = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2109_06278

open CategoryTheory CategoryTheory.Limits

universe u

section Section1NonExample

/-- The addition homomorphism `+ : ℕ × ℕ →+ ℕ`. -/
def natAddHom : ℕ × ℕ →+ ℕ where
  toFun xy := xy.1 + xy.2
  map_zero' := rfl
  map_add' xy uv := (add_add_add_comm xy.1 xy.2 uv.1 uv.2).symm

/-- `+ : ℕ × ℕ →+ ℕ` is surjective. -/
theorem natAddHom_surjective : Function.Surjective natAddHom :=
  fun n ↦ ⟨(n, 0), Nat.add_zero n⟩

/-- The kernel of `+ : ℕ × ℕ →+ ℕ` is trivial: `x + y = 0 → (x, y) = (0, 0)`. -/
theorem natAddHom_ker_trivial (xy : ℕ × ℕ) (h : natAddHom xy = 0) : xy = (0, 0) := by
  rcases xy with ⟨x, y⟩
  exact Prod.ext (Nat.eq_zero_of_add_eq_zero_right h) (Nat.eq_zero_of_add_eq_zero_left h)

/-- For any additive monoid `X`, there is no semi-biproduct with `p = natAddHom`. -/
theorem not_semiBiproduct_natAdd (X : Type) [AddMonoid X] :
    ¬ ∃ S : SemiBiproduct X (ℕ × ℕ) ℕ, S.p = natAddHom := by
  rintro ⟨S, hSp⟩
  have hk_zero : ∀ x : X, S.k x = (0, 0) := fun x ↦ by
    apply natAddHom_ker_trivial
    rw [← hSp]
    exact S.p_k x
  have h10 : S.s 1 = (1, 0) := by
    have h := S.k_q_add_s_p (1, 0)
    rw [hk_zero, hSp] at h
    change (0 : ℕ × ℕ) + S.s 1 = (1, 0) at h
    rwa [zero_add] at h
  have h01 : S.s 1 = (0, 1) := by
    have h := S.k_q_add_s_p (0, 1)
    rw [hk_zero, hSp] at h
    change (0 : ℕ × ℕ) + S.s 1 = (0, 1) at h
    rwa [zero_add] at h
  have hcontr : ((1, 0) : ℕ × ℕ) = (0, 1) := h10.symm.trans h01
  exact absurd (congrArg Prod.fst hcontr) one_ne_zero

end Section1NonExample

section SchreierAndBackward

/-- Input data for the backward semi-biproduct construction on a relation `R ⊆ X × B`. -/
structure BackwardSpec {X B : Type u} [AddMonoid X] [AddMonoid B]
    (R : Set (X × B)) [AddMonoid R] where
  /-- Neutral element of `R` has underlying pair `(0, 0)`. -/
  zero_val : ((0 : R).1 : X × B) = (0, 0)
  /-- Second projection `R → B` is a monoid homomorphism. -/
  snd_add : ∀ r₁ r₂ : R, (r₁ + r₂).1.2 = r₁.1.2 + r₂.1.2
  /-- Profile map `u : B → X` defining the section `b ↦ (u b, b)`. -/
  u : B → X
  /-- Retraction map `q : R → X`. -/
  q : R → X
  /-- Every `(x, 0)` belongs to `R`. -/
  mem_zero : ∀ x : X, (x, 0) ∈ R
  /-- `q (x, 0) = x`. -/
  q_mem_zero : ∀ x : X, q ⟨(x, 0), mem_zero x⟩ = x
  /-- Every `(u b, b)` belongs to `R`. -/
  mem_u : ∀ b : B, (u b, b) ∈ R
  /-- `q (u b, b) = 0`. -/
  q_mem_u : ∀ b : B, q ⟨(u b, b), mem_u b⟩ = 0
  /-- `(q, π₂) : R → X × B` is injective. -/
  q_snd_inj : ∀ r₁ r₂ : R, r₁.1.2 = r₂.1.2 → q r₁ = q r₂ → r₁ = r₂
  /-- Induced operation `x ⊕ x'` agrees with `x + x'` on `X`. -/
  oplus_eq : ∀ x x' : X, q (⟨(x, 0), mem_zero x⟩ + ⟨(x', 0), mem_zero x'⟩) = x + x'
  /-- Compatibility `q(r)^{r.2} = q(r)`. -/
  q_corr_eq : ∀ r : R,
    q (⟨(q r, 0), mem_zero (q r)⟩ + ⟨(u r.1.2, r.1.2), mem_u r.1.2⟩) = q r

/-- Backward construction of a semi-biproduct from a `BackwardSpec`. -/
def backwardSemiBiproduct {X B : Type u} [AddMonoid X] [AddMonoid B]
    {R : Set (X × B)} [AddMonoid R] (W : BackwardSpec R) :
    SemiBiproduct X R B where
  k :=
    { toFun := fun x ↦ ⟨(x, 0), W.mem_zero x⟩
      map_zero' := Subtype.ext W.zero_val.symm
      map_add' := fun x x' ↦ by
        apply W.q_snd_inj
        · simp [W.snd_add]
        · rw [W.oplus_eq, W.q_mem_zero] }
  p :=
    { toFun := fun r ↦ r.1.2
      map_zero' := congrArg Prod.snd W.zero_val
      map_add' := W.snd_add }
  q :=
    { toFun := W.q
      map_zero' := by
        have hz : (0 : R) = ⟨(0, 0), W.mem_zero 0⟩ := Subtype.ext W.zero_val
        rw [hz]
        exact W.q_mem_zero 0 }
  s :=
    { toFun := fun b ↦ ⟨(W.u b, b), W.mem_u b⟩
      map_zero' := by
        apply W.q_snd_inj
        · exact (congrArg Prod.snd W.zero_val).symm
        · rw [W.q_mem_u]
          have hz : (0 : R) = ⟨(0, 0), W.mem_zero 0⟩ := Subtype.ext W.zero_val
          rw [hz, W.q_mem_zero] }
  p_s _ := rfl
  q_k := W.q_mem_zero
  k_q_add_s_p r := by
    apply W.q_snd_inj
    · change (⟨(W.q r, 0), W.mem_zero (W.q r)⟩ + ⟨(W.u r.1.2, r.1.2), W.mem_u r.1.2⟩ : R).1.2 =
        r.1.2
      rw [W.snd_add]
      exact zero_add r.1.2
    · exact W.q_corr_eq r
  p_k _ := rfl
  q_s := W.q_mem_u

/-- Inclusion map `k` of `backwardSemiBiproduct W`. -/
@[simp]
theorem backwardSemiBiproduct_k {X B : Type u} [AddMonoid X] [AddMonoid B]
    {R : Set (X × B)} [AddMonoid R] (W : BackwardSpec R) (x : X) :
    ((backwardSemiBiproduct W).k x).1 = (x, 0) := rfl

/-- Projection map `p` of `backwardSemiBiproduct W`. -/
@[simp]
theorem backwardSemiBiproduct_p {X B : Type u} [AddMonoid X] [AddMonoid B]
    {R : Set (X × B)} [AddMonoid R] (W : BackwardSpec R) (r : R) :
    (backwardSemiBiproduct W).p r = r.1.2 := rfl

/-- Retraction map `q` of `backwardSemiBiproduct W`. -/
@[simp]
theorem backwardSemiBiproduct_q {X B : Type u} [AddMonoid X] [AddMonoid B]
    {R : Set (X × B)} [AddMonoid R] (W : BackwardSpec R) (r : R) :
    (backwardSemiBiproduct W).q r = W.q r := rfl

/-- Section map `s` of `backwardSemiBiproduct W`. -/
@[simp]
theorem backwardSemiBiproduct_s {X B : Type u} [AddMonoid X] [AddMonoid B]
    {R : Set (X × B)} [AddMonoid R] (W : BackwardSpec R) (b : B) :
    ((backwardSemiBiproduct W).s b).1 = (W.u b, b) := rfl

/-- When `W.q r = r.1.1` in a `BackwardSpec` (which implies `W.u b = 0`), addition in `R`
agrees with the explicit semi-biproduct operation on `X × B`. -/
theorem backwardSemiBiproduct_add_of_q_fst {X B : Type u} [AddMonoid X] [AddMonoid B]
    {R : Set (X × B)} [AddMonoid R] (W : BackwardSpec R)
    (hq : ∀ r : R, W.q r = r.1.1) (r₁ r₂ : R) :
    let S := backwardSemiBiproduct W
    (r₁ + r₂).1 =
      (S.corr (r₁.1.1 + S.act r₁.1.2 r₂.1.1 + S.factor r₁.1.2 r₂.1.2) (r₁.1.2 + r₂.1.2),
        r₁.1.2 + r₂.1.2) := by
  dsimp only
  let S := backwardSemiBiproduct W
  have h := S.add_eq r₁ r₂
  have hq₁ : S.q r₁ = r₁.1.1 := hq r₁
  have hq₂ : S.q r₂ = r₂.1.1 := hq r₂
  have hq₁₂ : S.q (r₁ + r₂) = (r₁ + r₂).1.1 := hq (r₁ + r₂)
  have hp₁ : S.p r₁ = r₁.1.2 := rfl
  have hp₂ : S.p r₂ = r₂.1.2 := rfl
  have hp₁₂ : S.p (r₁ + r₂) = r₁.1.2 + r₂.1.2 := W.snd_add r₁ r₂
  have hq_lhs := congrArg S.q h
  rw [hq₁₂, ← S.corr_def, hq₁, hq₂, hp₁, hp₂, hp₁₂] at hq_lhs
  exact Prod.ext hq_lhs (W.snd_add r₁ r₂)

end SchreierAndBackward

section ChainAndMonoidHelpers

/-- Two-element chain semilattice `{0, 1}` under `max`. -/
@[ext]
structure Chain2 where
  /-- Underlying element in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- `Fintype` instance for `Chain2`. -/
instance : Fintype Chain2 :=
  Fintype.ofEquiv (Fin 2) ⟨Chain2.mk, Chain2.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Addition on `Chain2` given by `max`. -/
def chain2Add (x y : Fin 2) : Fin 2 :=
  ⟨max x.1 y.1, max_lt x.2 y.2⟩

/-- Zero element of `Chain2`. -/
instance : Zero Chain2 where
  zero := ⟨0⟩

/-- Addition on `Chain2`. -/
instance : Add Chain2 where
  add x y := ⟨chain2Add x.val y.val⟩

/-- Additive monoid instance on `Chain2`. -/
instance : AddMonoid Chain2 where
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg Chain2.mk (by revert x y z; decide)
  zero_add := by rintro ⟨x⟩; exact congrArg Chain2.mk (by revert x; decide)
  add_zero := by rintro ⟨x⟩; exact congrArg Chain2.mk (by revert x; decide)
  nsmul := nsmulRec

/-- Three-element chain semilattice `{0, 1, 2}` under `max`. -/
@[ext]
structure Chain3 where
  /-- Underlying element in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- `Fintype` instance for `Chain3`. -/
instance : Fintype Chain3 :=
  Fintype.ofEquiv (Fin 3) ⟨Chain3.mk, Chain3.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Addition on `Chain3` given by `max`. -/
def chain3Add (x y : Fin 3) : Fin 3 :=
  ⟨max x.1 y.1, max_lt x.2 y.2⟩

/-- Zero element of `Chain3`. -/
instance : Zero Chain3 where
  zero := ⟨0⟩

/-- Addition on `Chain3`. -/
instance : Add Chain3 where
  add x y := ⟨chain3Add x.val y.val⟩

/-- Additive monoid instance on `Chain3`. -/
instance : AddMonoid Chain3 where
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg Chain3.mk (by revert x y z; decide)
  zero_add := by rintro ⟨x⟩; exact congrArg Chain3.mk (by revert x; decide)
  add_zero := by rintro ⟨x⟩; exact congrArg Chain3.mk (by revert x; decide)
  nsmul := nsmulRec

/-- The 3-element set `{(0, 0), (1, 0), (0, 1)} ⊆ Chain2 × Chain2`. -/
def chainSubmonoid : Set (Chain2 × Chain2) :=
  {xb | xb = (0, 0) ∨ xb = (⟨1⟩, 0) ∨ xb = (0, ⟨1⟩)}

/-- Zero element `(0, 0)` of `chainSubmonoid`. -/
instance : Zero chainSubmonoid where
  zero := ⟨(0, 0), Or.inl rfl⟩

/-- Chain-semilattice addition on `chainSubmonoid` where `(0, 0) < (1, 0) < (0, 1)`. -/
instance : Add chainSubmonoid where
  add u v :=
    if u.1 = (0, ⟨1⟩) ∨ v.1 = (0, ⟨1⟩) then ⟨(0, ⟨1⟩), Or.inr (Or.inr rfl)⟩
    else if u.1 = (⟨1⟩, 0) ∨ v.1 = (⟨1⟩, 0) then ⟨(⟨1⟩, 0), Or.inr (Or.inl rfl)⟩
    else ⟨(0, 0), Or.inl rfl⟩

/-- `AddMonoid` instance on `chainSubmonoid` (`(0, 0) < (1, 0) < (0, 1)`). -/
instance : AddMonoid chainSubmonoid where
  add_assoc := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;> rfl
  zero_add := by
    rintro ⟨u, hu⟩
    rcases hu with rfl | rfl | rfl <;> rfl
  add_zero := by
    rintro ⟨u, hu⟩
    rcases hu with rfl | rfl | rfl <;> rfl
  nsmul := nsmulRec

/-- `chainSubmonoid` realizes the backward construction with `u b = 0` and `q (x, b) = x`. -/
def chainBackwardSpec : BackwardSpec chainSubmonoid where
  zero_val := rfl
  snd_add u v := by
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rfl
  u _ := 0
  q r := r.1.1
  mem_zero x := by
    rcases x with ⟨⟨x, hx⟩⟩
    match x with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
  q_mem_zero _ := rfl
  mem_u b := by
    rcases b with ⟨⟨b, hb⟩⟩
    match b with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inr rfl)
  q_mem_u _ := rfl
  q_snd_inj r₁ r₂ hp hq := Subtype.ext (Prod.ext hq hp)
  oplus_eq x x' := by
    rcases x with ⟨⟨x, hx⟩⟩
    rcases x' with ⟨⟨x', hx'⟩⟩
    match x, x' with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  q_corr_eq r := by
    rcases r with ⟨r, hr⟩
    rcases hr with rfl | rfl | rfl <;> rfl

/-- Multiplicative submonoid `{-1, 0, 1} ⊆ ℤ`. -/
def signZeroSubmonoid : Submonoid ℤ where
  carrier := {n | n = 1 ∨ n = -1 ∨ n = 0}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

/-- Explicit multiplicative-to-additive decoding on `Additive signZeroSubmonoid`:
`(1 ↦ (0, 0), -1 ↦ (1, 0), 0 ↦ (0, 1))` into `chainSubmonoid`. -/
def signZeroToChain (a : Additive signZeroSubmonoid) : chainSubmonoid :=
  if a.toMul.1 = -1 then ⟨(⟨1⟩, 0), Or.inr (Or.inl rfl)⟩
  else if a.toMul.1 = 0 then ⟨(0, ⟨1⟩), Or.inr (Or.inr rfl)⟩
  else ⟨(0, 0), Or.inl rfl⟩

/-- Explicit retraction `q : Additive signZeroSubmonoid → Chain2` extracting `fst` of
`signZeroToChain`. -/
def signZeroRetract (a : Additive signZeroSubmonoid) : Chain2 :=
  (signZeroToChain a).1.1

/-- In the `{-1, 0, 1}` multiplication model on `chainSubmonoid`, `s ⊕ s = 0 ≠ 1 = s + s`. -/
theorem ex3_signZero_oplus_fail :
    let sElem : Additive signZeroSubmonoid := Additive.ofMul ⟨-1, Or.inr (Or.inl rfl)⟩
    signZeroRetract (sElem + sElem) ≠ (⟨1⟩ : Chain2) + ⟨1⟩ := by
  dsimp only
  intro h
  have hv := congrArg Chain2.val h
  revert hv
  decide

/-- The three-element chain semi-biproduct `Chain2 → Chain3 → Chain2` (`(0,0) < (1,0) < (0,1)`). -/
def chainSemiBiproduct : SemiBiproduct Chain2 Chain3 Chain2 where
  k :=
    { toFun := fun x ↦ ⟨x.val.castSucc⟩
      map_zero' := rfl
      map_add' := fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        fin_cases x <;> fin_cases y <;> decide }
  p :=
    { toFun := fun a ↦ if a.val.1 = 2 then ⟨1⟩ else ⟨0⟩
      map_zero' := rfl
      map_add' := fun a b ↦ by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩
        fin_cases a <;> fin_cases b <;> decide }
  q :=
    { toFun := fun a ↦ if a.val.1 = 1 then ⟨1⟩ else ⟨0⟩
      map_zero' := rfl }
  s :=
    { toFun := fun b ↦ if b.val.1 = 0 then ⟨0⟩ else ⟨2⟩
      map_zero' := rfl }
  p_s b := by rcases b with ⟨b⟩; fin_cases b <;> decide
  q_k x := by rcases x with ⟨x⟩; fin_cases x <;> decide
  k_q_add_s_p a := by rcases a with ⟨a⟩; fin_cases a <;> decide
  p_k x := by rcases x with ⟨x⟩; fin_cases x <;> decide
  q_s b := by rcases b with ⟨b⟩; fin_cases b <;> decide

/-- Isomorphism in `SemiBiproductObj` identifying `chainSemiBiproduct` with the backward
construction `backwardSemiBiproduct chainBackwardSpec` on `chainSubmonoid`. -/
def chainSemiBiproductIsoBackward :
    (⟨Chain2, Chain3, Chain2, chainSemiBiproduct⟩ : SemiBiproductObj) ≅
      ⟨Chain2, chainSubmonoid, Chain2, backwardSemiBiproduct chainBackwardSpec⟩ where
  hom :=
    { f₁ := AddMonoidHom.id Chain2
      f₂ :=
        { toFun := fun a ↦
            match a.val.1 with
            | 0 => ⟨(0, 0), Or.inl rfl⟩
            | 1 => ⟨(⟨1⟩, 0), Or.inr (Or.inl rfl)⟩
            | _ => ⟨(0, ⟨1⟩), Or.inr (Or.inr rfl)⟩
          map_zero' := rfl
          map_add' := fun x y ↦ by
            rcases x with ⟨x⟩; rcases y with ⟨y⟩
            fin_cases x <;> fin_cases y <;> rfl }
      f₃ := AddMonoidHom.id Chain2
      comm_k x := by
        rcases x with ⟨⟨x, hx⟩⟩
        match x with
        | 0 => rfl
        | 1 => rfl
      comm_p a := by rcases a with ⟨a⟩; fin_cases a <;> rfl
      comm_s b := by
        rcases b with ⟨⟨b, hb⟩⟩
        match b with
        | 0 => rfl
        | 1 => rfl
      comm_q a := by rcases a with ⟨a⟩; fin_cases a <;> rfl }
  inv :=
    { f₁ := AddMonoidHom.id Chain2
      f₂ :=
        { toFun := fun r ↦
            if r.1.2.val.1 = 1 then ⟨2⟩ else if r.1.1.val.1 = 1 then ⟨1⟩ else ⟨0⟩
          map_zero' := rfl
          map_add' := fun r₁ r₂ ↦ by
            rcases r₁ with ⟨r₁, h₁⟩; rcases r₂ with ⟨r₂, h₂⟩
            rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> rfl }
      f₃ := AddMonoidHom.id Chain2
      comm_k x := by rcases x with ⟨x⟩; fin_cases x <;> rfl
      comm_p r := by
        rcases r with ⟨r, hr⟩
        rcases hr with rfl | rfl | rfl <;> rfl
      comm_s b := by rcases b with ⟨b⟩; fin_cases b <;> rfl
      comm_q r := by
        rcases r with ⟨r, hr⟩
        rcases hr with rfl | rfl | rfl <;> rfl }
  hom_inv_id := by
    apply SemiBiproductHom.ext
    · ext x; rfl
    · ext a; rcases a with ⟨a⟩; fin_cases a <;> rfl
    · ext b; rfl
  inv_hom_id := by
    apply SemiBiproductHom.ext
    · ext x; rfl
    · apply AddMonoidHom.ext
      rintro ⟨r, rfl | rfl | rfl⟩ <;> rfl
    · ext b; rfl

/-- In `chainBackwardSpec`, all four rows `(x ⊕ x', b × b', b • x, x^b)` match the paper's
table on `chainSubmonoid`. -/
theorem chainSemiBiproduct_table :
    let W := chainBackwardSpec
    let S := backwardSemiBiproduct W
    let oplus (x x' : Chain2) : Chain2 :=
      W.q (⟨(x, 0), W.mem_zero x⟩ + ⟨(x', 0), W.mem_zero x'⟩)
    (oplus 0 0 = 0 ∧ S.factor 0 0 = 0 ∧ S.act 0 0 = 0 ∧ S.corr 0 0 = 0) ∧
    (oplus 0 ⟨1⟩ = ⟨1⟩ ∧ S.factor ⟨1⟩ 0 = 0 ∧ S.act ⟨1⟩ 0 = 0 ∧ S.corr 0 ⟨1⟩ = 0) ∧
    (oplus ⟨1⟩ 0 = ⟨1⟩ ∧ S.factor 0 ⟨1⟩ = 0 ∧ S.act 0 ⟨1⟩ = ⟨1⟩ ∧ S.corr ⟨1⟩ 0 = ⟨1⟩) ∧
    (oplus ⟨1⟩ ⟨1⟩ = ⟨1⟩ ∧ S.factor ⟨1⟩ ⟨1⟩ = 0 ∧ S.act ⟨1⟩ ⟨1⟩ = 0 ∧ S.corr ⟨1⟩ ⟨1⟩ = 0) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `chainSemiBiproduct` is not a Schreier extension (`corr 1 1 = 0 ≠ 1`). -/
theorem chainSemiBiproduct_not_schreier : ¬ chainSemiBiproduct.IsSchreierExtension := by
  rw [SemiBiproduct.isSchreierExtension_iff_corr_eq]
  push Not
  refine ⟨⟨1⟩, ⟨1⟩, ?_⟩
  intro h
  have hv := congrArg Chain2.val h
  revert hv
  decide

/-- The semi-biproduct with `X = ZMod 2` (a group), `A = Additive {-1, 0, 1}`, `B = Chain2`. -/
def signZeroSemiBiproduct : SemiBiproduct (ZMod 2) (Additive signZeroSubmonoid) Chain2 where
  k :=
    { toFun := fun (x : Fin 2) ↦
        if x.1 = 0 then Additive.ofMul 1 else Additive.ofMul ⟨-1, Or.inr (Or.inl rfl)⟩
      map_zero' := rfl
      map_add' := fun (x y : Fin 2) ↦ by
        fin_cases x <;> fin_cases y <;> apply Additive.toMul.injective <;> ext <;> decide }
  p :=
    { toFun := fun a ↦ if a.toMul.1 = 0 then ⟨1⟩ else ⟨0⟩
      map_zero' := by simp; rfl
      map_add' := fun a b ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          apply Chain2.ext <;> simp only [Additive.toMul] <;> decide }
  q :=
    { toFun := fun a ↦ if a.toMul.1 = -1 then (1 : Fin 2) else (0 : Fin 2)
      map_zero' := by simp; rfl }
  s :=
    { toFun := fun b ↦
        if b.val.1 = 0 then Additive.ofMul 1 else Additive.ofMul ⟨0, Or.inr (Or.inr rfl)⟩
      map_zero' := rfl }
  p_s b := by rcases b with ⟨b⟩; fin_cases b <;> apply Chain2.ext <;> decide
  q_k (x : Fin 2) := by
    change (if (Additive.toMul (if x.1 = 0 then (Additive.ofMul 1 : Additive signZeroSubmonoid)
      else Additive.ofMul (⟨-1, Or.inr (Or.inl rfl)⟩ : signZeroSubmonoid))).1 = -1 then
        (1 : Fin 2) else 0) = x
    fin_cases x <;> decide
  k_q_add_s_p a := by
    rcases a with ⟨a, ha⟩
    rcases ha with rfl | rfl | rfl <;> apply Additive.toMul.injective <;> ext <;>
      simp only [Additive.toMul] <;> decide
  p_k (x : Fin 2) := by
    fin_cases x <;> apply Chain2.ext <;> decide
  q_s b := by rcases b with ⟨b⟩; fin_cases b <;> decide

private theorem signZeroSemiBiproduct_k_one :
    signZeroSemiBiproduct.k 1 =
      Additive.ofMul ⟨-1, Or.inr (Or.inl rfl)⟩ :=
  rfl

private theorem signZeroSemiBiproduct_s_one :
    signZeroSemiBiproduct.s ⟨1⟩ =
      Additive.ofMul ⟨0, Or.inr (Or.inr rfl)⟩ :=
  rfl

/-- `signZeroSemiBiproduct` is not a Schreier extension even though `X = ZMod 2` is a group. -/
theorem signZeroSemiBiproduct_not_schreier : ¬ signZeroSemiBiproduct.IsSchreierExtension := by
  rw [SemiBiproduct.isSchreierExtension_iff_corr_eq]
  push Not
  refine ⟨1, ⟨1⟩, ?_⟩
  have hsum :
      signZeroSemiBiproduct.k 1 + signZeroSemiBiproduct.s ⟨1⟩ =
        signZeroSemiBiproduct.s ⟨1⟩ := by
    rw [signZeroSemiBiproduct_k_one, signZeroSemiBiproduct_s_one]
    apply Additive.toMul.injective
    ext
    exact mul_zero (-1 : ℤ)
  have hcorr : signZeroSemiBiproduct.corr 1 ⟨1⟩ = 0 := by
    rw [SemiBiproduct.corr_def, hsum, signZeroSemiBiproduct.q_s]
  rw [hcorr]
  decide

/-- Three-element monoid `{1, a, b}` with `a + a = a`, `b + b = a`, `a + b = b + a = b`. -/
@[ext]
structure GroupBaseCarrier where
  /-- Underlying element in `Fin 3` (`0 = 1`, `1 = a`, `2 = b`). -/
  val : Fin 3
  deriving DecidableEq

/-- `Fintype` instance for `GroupBaseCarrier`. -/
instance : Fintype GroupBaseCarrier :=
  Fintype.ofEquiv (Fin 3) ⟨GroupBaseCarrier.mk, GroupBaseCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Addition table on `GroupBaseCarrier`. -/
def groupBaseAdd (x y : Fin 3) : Fin 3 :=
  match x.1, y.1 with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 1 => 2
  | _, _ => 1

/-- Zero element of `GroupBaseCarrier`. -/
instance : Zero GroupBaseCarrier where
  zero := ⟨0⟩

/-- Addition on `GroupBaseCarrier`. -/
instance : Add GroupBaseCarrier where
  add x y := ⟨groupBaseAdd x.val y.val⟩

/-- Additive monoid instance on `GroupBaseCarrier`. -/
instance : AddMonoid GroupBaseCarrier where
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg GroupBaseCarrier.mk (by revert x y z; decide)
  zero_add := by rintro ⟨x⟩; exact congrArg GroupBaseCarrier.mk (by revert x; decide)
  add_zero := by rintro ⟨x⟩; exact congrArg GroupBaseCarrier.mk (by revert x; decide)
  nsmul := nsmulRec

/-- Semi-biproduct with `X = Chain2`, `A = GroupBaseCarrier`, and `B = ZMod 2` (a group). -/
def groupBaseSemiBiproduct : SemiBiproduct Chain2 GroupBaseCarrier (ZMod 2) where
  k :=
    { toFun := fun x ↦ ⟨x.val.castSucc⟩
      map_zero' := rfl
      map_add' := fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        fin_cases x <;> fin_cases y <;> decide }
  p :=
    { toFun := fun a ↦ if a.val.1 = 2 then (1 : Fin 2) else (0 : Fin 2)
      map_zero' := rfl
      map_add' := fun a b ↦ by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩
        change (if (⟨groupBaseAdd a b⟩ : GroupBaseCarrier).val.1 = 2 then (1 : Fin 2) else 0) =
          ((if a.1 = 2 then (1 : Fin 2) else 0) + (if b.1 = 2 then (1 : Fin 2) else 0))
        fin_cases a <;> fin_cases b <;> decide }
  q :=
    { toFun := fun a ↦ if a.val.1 = 1 then ⟨1⟩ else ⟨0⟩
      map_zero' := rfl }
  s :=
    { toFun := fun (b : Fin 2) ↦ if b.1 = 0 then ⟨0⟩ else ⟨2⟩
      map_zero' := rfl }
  p_s (b : Fin 2) := by
    change (if (if b.1 = 0 then (⟨0⟩ : GroupBaseCarrier) else ⟨2⟩).val.1 = 2 then
      (1 : Fin 2) else 0) = b
    fin_cases b <;> decide
  q_k x := by rcases x with ⟨x⟩; fin_cases x <;> decide
  k_q_add_s_p a := by rcases a with ⟨a⟩; fin_cases a <;> decide
  p_k x := by
    rcases x with ⟨x⟩
    change (if x.castSucc.1 = 2 then (1 : Fin 2) else 0) = (0 : Fin 2)
    fin_cases x <;> decide
  q_s (b : Fin 2) := by
    change (if (if b.1 = 0 then (⟨0⟩ : GroupBaseCarrier) else ⟨2⟩).val.1 = 1 then
      (⟨1⟩ : Chain2) else ⟨0⟩) = ⟨0⟩
    fin_cases b <;> decide

/-- `groupBaseSemiBiproduct` is not a Schreier extension even though `B = ZMod 2` is a group. -/
theorem groupBaseSemiBiproduct_not_schreier : ¬ groupBaseSemiBiproduct.IsSchreierExtension := by
  rw [SemiBiproduct.isSchreierExtension_iff_corr_eq]
  push Not
  refine ⟨⟨1⟩, 1, ?_⟩
  intro h
  have hv := congrArg Chain2.val h
  revert hv
  decide

/-- The submonoid `R = {(x, b) ∈ ℕ × ℕ | b ≤ x}` under componentwise addition. -/
def natOrderSubmonoid : AddSubmonoid (ℕ × ℕ) where
  carrier := {xb | xb.2 ≤ xb.1}
  zero_mem' := Nat.le_refl 0
  add_mem' hu hv := Nat.add_le_add hu hv

/-- `BackwardSpec` data on `natOrderSubmonoid` with `u b = b` and `q (x, b) = x - b`. -/
def natOrderBackwardSpec : BackwardSpec (natOrderSubmonoid : Set (ℕ × ℕ)) where
  zero_val := rfl
  snd_add _ _ := rfl
  u b := b
  q r := r.1.1 - r.1.2
  mem_zero x := Nat.zero_le x
  q_mem_zero x := Nat.sub_zero x
  mem_u b := Nat.le_refl b
  q_mem_u b := Nat.sub_self b
  q_snd_inj r₁ r₂ hp hq := by
    ext
    · have h₁ : r₁.1.2 ≤ r₁.1.1 := r₁.2
      have h₂ : r₂.1.2 ≤ r₂.1.1 := r₂.2
      change r₁.1.1 - r₁.1.2 = r₂.1.1 - r₂.1.2 at hq
      change r₁.1.2 = r₂.1.2 at hp
      omega
    · exact hp
  oplus_eq x x' := Nat.sub_zero (x + x')
  q_corr_eq r := by
    have hr : r.1.2 ≤ r.1.1 := r.2
    change ((r.1.1 - r.1.2) + r.1.2) - (0 + r.1.2) = r.1.1 - r.1.2
    omega

/-- Semi-biproduct on `R = {(x, b) ∈ ℕ × ℕ | b ≤ x}` with `q(x, b) = x - b` and `s b = (b, b)`,
realized via `backwardSemiBiproduct natOrderBackwardSpec`. -/
def natOrderSemiBiproduct : SemiBiproduct ℕ natOrderSubmonoid ℕ :=
  backwardSemiBiproduct natOrderBackwardSpec

/-- `natOrderSemiBiproduct` equals `backwardSemiBiproduct natOrderBackwardSpec` definitionally. -/
theorem natOrderSemiBiproduct_eq_backward :
    natOrderSemiBiproduct = backwardSemiBiproduct natOrderBackwardSpec :=
  rfl

/-- In `natOrderSemiBiproduct`, `q` is a monoid homomorphism. -/
theorem natOrderSemiBiproduct_q_add (r₁ r₂ : natOrderSubmonoid) :
    natOrderSemiBiproduct.q (r₁ + r₂) =
      natOrderSemiBiproduct.q r₁ + natOrderSemiBiproduct.q r₂ := by
  change (r₁.1.1 + r₂.1.1) - (r₁.1.2 + r₂.1.2) = (r₁.1.1 - r₁.1.2) + (r₂.1.1 - r₂.1.2)
  have h₁ : r₁.1.2 ≤ r₁.1.1 := r₁.2
  have h₂ : r₂.1.2 ≤ r₂.1.1 := r₂.2
  omega

/-- In `natOrderSemiBiproduct`, `s` is a monoid homomorphism. -/
theorem natOrderSemiBiproduct_s_add (b₁ b₂ : ℕ) :
    natOrderSemiBiproduct.s (b₁ + b₂) = natOrderSemiBiproduct.s b₁ + natOrderSemiBiproduct.s b₂ :=
  rfl

/-- `natOrderSemiBiproduct` is a Schreier extension (`x^b = x`). -/
theorem natOrderSemiBiproduct_schreier : natOrderSemiBiproduct.IsSchreierExtension := by
  rw [SemiBiproduct.isSchreierExtension_iff_corr_eq]
  intro x b
  change (x + b) - (0 + b) = x
  omega

/-- The direct biproduct on `ℕ × ℕ` with `q = π₁` and `s = ⟨0, 1⟩`. -/
def natProdSemiBiproduct : SemiBiproduct ℕ (ℕ × ℕ) ℕ where
  k := AddMonoidHom.inl ℕ ℕ
  p := AddMonoidHom.snd ℕ ℕ
  q := ⟨Prod.fst, rfl⟩
  s := ⟨fun b ↦ (0, b), rfl⟩
  p_s _ := rfl
  q_k _ := rfl
  k_q_add_s_p ab := by ext <;> simp
  p_k _ := rfl
  q_s _ := rfl

/-- Explicit isomorphism in `SemiBiproductObj` between `natOrderSemiBiproduct` and
`natProdSemiBiproduct`, given by `β(x, b) = (x - b, b)` and `α(x, b) = (x + b, b)`. -/
def natOrderIsoProd :
    (⟨ℕ, natOrderSubmonoid, ℕ, natOrderSemiBiproduct⟩ : SemiBiproductObj) ≅
      ⟨ℕ, ℕ × ℕ, ℕ, natProdSemiBiproduct⟩ where
  hom :=
    { f₁ := AddMonoidHom.id ℕ
      f₂ :=
        { toFun := fun r ↦ (r.1.1 - r.1.2, r.1.2)
          map_zero' := rfl
          map_add' := fun r₁ r₂ ↦ Prod.ext (natOrderSemiBiproduct_q_add r₁ r₂) rfl }
      f₃ := AddMonoidHom.id ℕ
      comm_k x := by
        ext
        · exact Nat.sub_zero x
        · rfl
      comm_p _ := rfl
      comm_s b := by
        ext
        · exact Nat.sub_self b
        · rfl
      comm_q _ := rfl }
  inv :=
    { f₁ := AddMonoidHom.id ℕ
      f₂ :=
        { toFun := fun xb ↦ ⟨(xb.1 + xb.2, xb.2), Nat.le_add_left xb.2 xb.1⟩
          map_zero' := rfl
          map_add' := fun u v ↦ by
            ext
            · change (u.1 + v.1) + (u.2 + v.2) = (u.1 + u.2) + (v.1 + v.2)
              omega
            · rfl }
      f₃ := AddMonoidHom.id ℕ
      comm_k x := by
        apply Subtype.ext
        ext
        · exact Nat.add_zero x
        · rfl
      comm_p _ := rfl
      comm_s b := by
        apply Subtype.ext
        ext
        · exact Nat.zero_add b
        · rfl
      comm_q xb := by
        change (xb.1 + xb.2) - xb.2 = xb.1
        omega }
  hom_inv_id := by
    apply SemiBiproductHom.ext
    · ext; rfl
    · ext r
      · exact Nat.sub_add_cancel r.2
      · rfl
    · ext; rfl
  inv_hom_id := by
    apply SemiBiproductHom.ext
    · ext; rfl
    · ext xb
      · change (xb.1 + xb.2) - xb.2 = xb.1
        omega
      · rfl
    · ext; rfl

end ChainAndMonoidHelpers

section Section4EightExamples

/-- Addition tables for the eight 5-element monoids `A₁ .. A₈`. -/
def ex4Table : Fin 8 → Fin 5 → Fin 5 → Fin 5
  | 0, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3 | 1, 4 => 4
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 4
      | 3, 1 => 3 | 3, 2 => 4 | 3, 3 => 4 | 3, 4 => 4
      | _, _ => 4
  | 1, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3 | 1, 4 => 4
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 4
      | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 3
      | 4, 1 => 4 | 4, 2 => 4 | 4, 3 => 3 | _, _ => 4
  | 2, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3 | 1, 4 => 3
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 3
      | 3, _ => 3
      | 4, 1 => 4 | _, _ => 3
  | 3, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3 | 1, 4 => 3
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 3 | 2, 4 => 3
      | _, _ => 3
  | 4, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 4
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 4 | 2, 4 => 4
      | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 4 | 3, 4 => 4
      | _, _ => 4
  | 5, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 4
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 4 | 2, 4 => 4
      | 3, 1 => 4 | 3, 2 => 4 | 3, 3 => 4 | 3, 4 => 4
      | _, _ => 4
  | 6, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 4
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 4 | 2, 4 => 4
      | 3, _ => 3
      | _, _ => 4
  | 7, x, y =>
      match x.1, y.1 with
      | 0, _ => y | _, 0 => x
      | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 4
      | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 4 | 2, 4 => 4
      | 3, 1 => 4 | 3, 2 => 4 | 3, 3 => 3 | 3, 4 => 4
      | _, _ => 4

/-- The eight 5-element monoids `A₁ .. A₈` (indexed by `i : Fin 8`). -/
@[ext]
structure MonoidA (i : Fin 8) where
  /-- Underlying element in `Fin 5` (`0 = 0, 1 = a, 2 = b, 3 = c, 4 = d`). -/
  val : Fin 5
  deriving DecidableEq

/-- `Fintype` instance for `MonoidA i`. -/
instance (i : Fin 8) : Fintype (MonoidA i) :=
  Fintype.ofEquiv (Fin 5) ⟨MonoidA.mk, MonoidA.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Zero element of `MonoidA i`. -/
instance (i : Fin 8) : Zero (MonoidA i) where
  zero := ⟨0⟩

/-- Addition on `MonoidA i`. -/
instance (i : Fin 8) : Add (MonoidA i) where
  add x y := ⟨ex4Table i x.val y.val⟩

/-- Additive monoid instance on `MonoidA i`. -/
instance (i : Fin 8) : AddMonoid (MonoidA i) where
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact congrArg MonoidA.mk (by fin_cases i <;> revert x y z <;> decide)
  zero_add := by
    rintro ⟨x⟩; exact congrArg MonoidA.mk (by fin_cases i <;> revert x <;> decide)
  add_zero := by
    rintro ⟨x⟩; exact congrArg MonoidA.mk (by fin_cases i <;> revert x <;> decide)
  nsmul := nsmulRec

/-- Inclusion homomorphism `k : Chain3 →+ MonoidA i`. -/
def ex4K (i : Fin 8) : Chain3 →+ MonoidA i where
  toFun x := ⟨x.val.castLE (by decide)⟩
  map_zero' := rfl
  map_add' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide

/-- Projection homomorphism `p : MonoidA i →+ Chain2`. -/
def ex4P (i : Fin 8) : MonoidA i →+ Chain2 where
  toFun a := if a.val.1 < 3 then ⟨0⟩ else ⟨1⟩
  map_zero' := rfl
  map_add' a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> decide

/-- Zero-preserving retraction `q : ZeroHom (MonoidA i) Chain3`. -/
def ex4Q (i : Fin 8) : ZeroHom (MonoidA i) Chain3 where
  toFun a :=
    match a.val.1 with
    | 0 => ⟨0⟩
    | 1 => ⟨1⟩
    | 2 => ⟨2⟩
    | 3 => ⟨0⟩
    | _ => ⟨1⟩
  map_zero' := rfl

/-- Zero-preserving section `s : ZeroHom Chain2 (MonoidA i)`. -/
def ex4S (i : Fin 8) : ZeroHom Chain2 (MonoidA i) where
  toFun b := if b.val.1 = 0 then ⟨0⟩ else ⟨3⟩
  map_zero' := rfl

/-- `ex4K i ≫ ex4P i = 0` in `AddMonCat` for every `i : Fin 8`. -/
@[simp]
theorem ex4_k_comp_p_eq_zero (i : Fin 8) :
    (AddMonCat.ofHom (ex4K i) : AddMonCat.of Chain3 ⟶ AddMonCat.of (MonoidA i)) ≫
      AddMonCat.ofHom (ex4P i) = 0 := by
  ext x
  rcases x with ⟨x⟩
  fin_cases i <;> fin_cases x <;> decide

/-- For `i < 4` (`A₁ .. A₄`), `(ex4K i, ex4P i, ex4Q i, ex4S i)` fails
`k (q d) + s (p d) = d`. -/
theorem ex4_not_semiBiproduct (i : Fin 8) (hi : i.1 < 4) :
    ex4K i (ex4Q i ⟨4⟩) + ex4S i (ex4P i ⟨4⟩) ≠ ⟨4⟩ := by
  intro h
  have hv := congrArg MonoidA.val h
  fin_cases i <;> dsimp at hi hv <;> first | omega | (revert hv; decide)

/-- For `4 ≤ i` (`A₅ .. A₈`), `(ex4K i, ex4P i, ex4Q i, ex4S i)` is a
semi-biproduct. -/
def ex4SemiBiproduct (i : Fin 8) (hi : 4 ≤ i.1) : SemiBiproduct Chain3 (MonoidA i) Chain2 where
  k := ex4K i
  p := ex4P i
  q := ex4Q i
  s := ex4S i
  p_s b := by rcases b with ⟨b⟩; fin_cases i <;> fin_cases b <;> decide
  q_k x := by rcases x with ⟨x⟩; fin_cases i <;> fin_cases x <;> decide
  k_q_add_s_p a := by
    rcases a with ⟨a⟩
    fin_cases i <;> dsimp at hi <;> first | omega | (fin_cases a <;> decide)
  p_k x := by rcases x with ⟨x⟩; fin_cases i <;> fin_cases x <;> decide
  q_s b := by rcases b with ⟨b⟩; fin_cases i <;> fin_cases b <;> decide

/-- `ex4S i` is a monoid homomorphism iff `i ∈ {2, 3, 6, 7}` (`A₃, A₄, A₇, A₈`). -/
theorem ex4_s_isHom_iff (i : Fin 8) :
    (∀ b b' : Chain2, ex4S i (b + b') = ex4S i b + ex4S i b') ↔
      (i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7) := by
  fin_cases i
  all_goals
    constructor
    · intro h
      have h11 := congrArg MonoidA.val (h ⟨1⟩ ⟨1⟩)
      revert h11
      decide
    · intro h b b'
      rcases b with ⟨b⟩; rcases b' with ⟨b'⟩
      fin_cases b <;> fin_cases b' <;>
        first | decide | (dsimp at h; rcases h with h | h | h | h <;> cases h)

/-- `ex4Q i` is never a monoid homomorphism. -/
theorem ex4_q_not_isHom (i : Fin 8) :
    ¬ (∀ a a' : MonoidA i, ex4Q i (a + a') = ex4Q i a + ex4Q i a') := by
  intro h
  have h23 := congrArg Chain3.val (h ⟨2⟩ ⟨3⟩)
  fin_cases i <;> revert h23 <;> decide

/-- `MonoidA i` is commutative iff `i ∈ {1, 3, 5, 7}` (`A₂, A₄, A₆, A₈`). -/
theorem ex4_comm_iff (i : Fin 8) :
    (∀ a a' : MonoidA i, a + a' = a' + a) ↔ (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7) := by
  fin_cases i
  all_goals
    constructor
    · intro h
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | (have h14 := congrArg MonoidA.val (h ⟨1⟩ ⟨4⟩); revert h14; decide)
        | (have h23 := congrArg MonoidA.val (h ⟨2⟩ ⟨3⟩); revert h23; decide)
    · intro h a a'
      rcases a with ⟨a⟩; rcases a' with ⟨a'⟩
      first
        | (fin_cases a <;> fin_cases a' <;> decide)
        | (dsimp at h; rcases h with h | h | h | h <;> cases h)

/-- In all eight cases, `ex4K i` is the categorical kernel of `ex4P i` in `AddMonCat`. -/
noncomputable def ex4IsLimitKernelFork (i : Fin 8) :
    IsLimit (KernelFork.ofι (AddMonCat.ofHom (ex4K i)) (ex4_k_comp_p_eq_zero i)) := by
  refine KernelFork.IsLimit.ofι _ _ (fun {Z} f hf ↦ AddMonCat.ofHom ?_) ?_ ?_
  · refine
      { toFun := fun z ↦
          match (f z).val.1 with
          | 0 => ⟨0⟩
          | 1 => ⟨1⟩
          | _ => ⟨2⟩
        map_zero' := by
          have h0 : (f 0).val.1 = 0 := congrArg (fun a : MonoidA i ↦ a.val.1) (map_zero f.hom)
          rw [h0]
          rfl
        map_add' := fun z z' ↦ ?_ }
    have hfz : (ex4P i (f z)).val.1 = 0 :=
      congrArg (fun b : Chain2 ↦ b.val.1) (ConcreteCategory.congr_hom hf z)
    have hfz' : (ex4P i (f z')).val.1 = 0 :=
      congrArg (fun b : Chain2 ↦ b.val.1) (ConcreteCategory.congr_hom hf z')
    have hz : (f z).val.1 < 3 := by
      by_contra h
      have hp1 : (if (f z).val.1 < 3 then (⟨0⟩ : Chain2) else ⟨1⟩).val.1 = 0 := hfz
      simp only [h, ↓reduceIte] at hp1
      exact absurd hp1 (by decide)
    have hz' : (f z').val.1 < 3 := by
      by_contra h
      have hp1 : (if (f z').val.1 < 3 then (⟨0⟩ : Chain2) else ⟨1⟩).val.1 = 0 := hfz'
      simp only [h, ↓reduceIte] at hp1
      exact absurd hp1 (by decide)
    have hadd : (f (z + z')).val = ex4Table i (f z).val (f z').val :=
      congrArg MonoidA.val (map_add f.hom z z')
    generalize ha : (f z).val = a at hz hadd ⊢
    generalize hb : (f z').val = b at hz' hadd ⊢
    rw [hadd]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> first | omega | decide
  · intro Z f hf
    ext z
    have hfz : (ex4P i (f z)).val.1 = 0 :=
      congrArg (fun b : Chain2 ↦ b.val.1) (ConcreteCategory.congr_hom hf z)
    have hz : (f z).val.1 < 3 := by
      by_contra h
      have hp1 : (if (f z).val.1 < 3 then (⟨0⟩ : Chain2) else ⟨1⟩).val.1 = 0 := hfz
      simp only [h, ↓reduceIte] at hp1
      exact absurd hp1 (by decide)
    change ((match (f z).val.1 with
      | 0 => (⟨0⟩ : Chain3) | 1 => ⟨1⟩ | _ => ⟨2⟩).val.castLE (by decide : 3 ≤ 5)).1 =
      (f z).val.1
    generalize ha : (f z).val.1 = n at hz ⊢
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · omega
  · intro Z f hf m hm
    ext z
    have hmz : (ex4K i (m z)).val.1 = (f z).val.1 :=
      congrArg (fun u : MonoidA i ↦ u.val.1) (ConcreteCategory.congr_hom hm z)
    have hkx : (ex4K i (m z)).val.1 = (m z).val.1 := rfl
    change (m z).val.1 =
      (match (f z).val.1 with | 0 => (⟨0⟩ : Chain3) | 1 => ⟨1⟩ | _ => ⟨2⟩).val.1
    rw [← hmz, hkx]
    have hlt : (m z).val.1 < 3 := (m z).val.2
    generalize (m z).val.1 = n at hlt ⊢
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · omega

/-- For `i = 0, 1` (`A₁, A₂`), `{0, d} ⊆ MonoidA i` shows `(q, p)` is not jointly
monomorphic. -/
theorem ex4_not_jointly_mono (i : Fin 8) (hi : i = 0 ∨ i = 1) :
    ∃ f : Chain2 →+ MonoidA i,
      f ⟨1⟩ ≠ ex4K i (ex4Q i (f ⟨1⟩)) + ex4S i (ex4P i (f ⟨1⟩)) := by
  refine ⟨{
    toFun := fun b ↦ if b.val.1 = 0 then ⟨0⟩ else ⟨4⟩
    map_zero' := rfl
    map_add' := fun x y ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      rcases hi with rfl | rfl <;> fin_cases x <;> fin_cases y <;> decide
  }, ?_⟩
  rcases hi with rfl | rfl <;> decide

/-- For `i ≠ 1` (`i ≠ A₂`), `ex4P i` is the categorical cokernel of `ex4K i` in
`AddMonCat`. -/
noncomputable def ex4IsColimitCokernelCofork (i : Fin 8) (hi : i ≠ 1) :
    IsColimit (CokernelCofork.ofπ (AddMonCat.ofHom (ex4P i)) (ex4_k_comp_p_eq_zero i)) := by
  by_cases h4 : 4 ≤ i.1
  · exact (ex4SemiBiproduct i h4).isColimitCokernelCofork
  · have hcases : i = 0 ∨ i = 2 ∨ i = 3 := by
      fin_cases i <;> simp_all
    let s' : Chain2 →+ MonoidA i :=
      { toFun := fun b ↦ if b.val.1 = 0 then ⟨0⟩ else if i = 0 then ⟨4⟩ else ⟨3⟩
        map_zero' := rfl
        map_add' := fun b b' ↦ by
          rcases b with ⟨b⟩; rcases b' with ⟨b'⟩
          rcases hcases with rfl | rfl | rfl <;> fin_cases b <;> fin_cases b' <;> decide }
    have hps' : ∀ b : Chain2, ex4P i (s' b) = b := fun b ↦ by
      rcases b with ⟨b⟩
      rcases hcases with rfl | rfl | rfl <;> fin_cases b <;> simp [s', ex4P]
    refine CokernelCofork.IsColimit.ofπ _ _ (fun {Y} g hg ↦ AddMonCat.ofHom (g.hom.comp s'))
      ?_ ?_
    · intro Y g hg
      ext a
      have hg0 : g ⟨0⟩ = 0 := map_zero g.hom
      have hg1 : g ⟨1⟩ = 0 := ConcreteCategory.congr_hom hg ⟨1⟩
      have hg2 : g ⟨2⟩ = 0 := ConcreteCategory.congr_hom hg ⟨2⟩
      have hg34 : g ⟨3⟩ = g ⟨4⟩ := by
        rcases hcases with rfl | rfl | rfl
        · have h13 : g (⟨1⟩ + ⟨3⟩) = g ⟨3⟩ := rfl
          have h23 : g (⟨3⟩ + ⟨2⟩) = g ⟨4⟩ := congrArg g (by decide : (⟨3⟩ : MonoidA 0) + ⟨2⟩ = ⟨4⟩)
          rw [map_add g.hom, hg1, zero_add] at h13
          rw [map_add g.hom, hg2, add_zero] at h23
          exact h13.symm.trans h23
        · have h14 : g (⟨1⟩ + ⟨4⟩) = g ⟨3⟩ := rfl
          have h41 : g (⟨4⟩ + ⟨1⟩) = g ⟨4⟩ := rfl
          rw [map_add g.hom, hg1, zero_add] at h14
          rw [map_add g.hom, hg1, add_zero] at h41
          exact h14.symm.trans h41
        · have h34 : (⟨4⟩ : MonoidA 3) + ⟨1⟩ = ⟨3⟩ := rfl
          have hg41 : g (⟨4⟩ + ⟨1⟩) = g ⟨3⟩ := congrArg g h34
          rw [map_add g.hom, hg1, add_zero] at hg41
          exact hg41.symm
      change g (s' (ex4P i a)) = g a
      rcases a with ⟨⟨a, ha⟩⟩
      match a with
      | 0 =>
        have h0eq : (⟨⟨0, ha⟩⟩ : MonoidA i) = ⟨0⟩ := rfl
        have hs0 : s' (ex4P i ⟨0⟩) = ⟨0⟩ := by rcases hcases with rfl | rfl | rfl <;> rfl
        rw [h0eq, hs0, hg0]
      | 1 =>
        have h1eq : (⟨⟨1, ha⟩⟩ : MonoidA i) = ⟨1⟩ := rfl
        have hs1 : s' (ex4P i ⟨1⟩) = ⟨0⟩ := by rcases hcases with rfl | rfl | rfl <;> rfl
        rw [h1eq, hs1, hg0, hg1]
      | 2 =>
        have h2eq : (⟨⟨2, ha⟩⟩ : MonoidA i) = ⟨2⟩ := rfl
        have hs2 : s' (ex4P i ⟨2⟩) = ⟨0⟩ := by rcases hcases with rfl | rfl | rfl <;> rfl
        rw [h2eq, hs2, hg0, hg2]
      | 3 =>
        have h3eq : (⟨⟨3, ha⟩⟩ : MonoidA i) = ⟨3⟩ := rfl
        rw [h3eq]
        rcases hcases with rfl | rfl | rfl
        · have hs3 : s' (ex4P 0 ⟨3⟩) = ⟨4⟩ := rfl
          rw [hs3]; exact hg34.symm
        · have hs3 : s' (ex4P 2 ⟨3⟩) = ⟨3⟩ := rfl
          rw [hs3]
        · have hs3 : s' (ex4P 3 ⟨3⟩) = ⟨3⟩ := rfl
          rw [hs3]
      | 4 =>
        have h4eq : (⟨⟨4, ha⟩⟩ : MonoidA i) = ⟨4⟩ := rfl
        rw [h4eq]
        rcases hcases with rfl | rfl | rfl
        · have hs4 : s' (ex4P 0 ⟨4⟩) = ⟨4⟩ := rfl
          rw [hs4]
        · have hs4 : s' (ex4P 2 ⟨4⟩) = ⟨3⟩ := rfl
          rw [hs4]; exact hg34
        · have hs4 : s' (ex4P 3 ⟨4⟩) = ⟨3⟩ := rfl
          rw [hs4]; exact hg34
    · intro Y g hg m hm
      ext b
      have hmb := ConcreteCategory.congr_hom hm (s' b)
      change m (ex4P i (s' b)) = g (s' b) at hmb
      rw [hps' b] at hmb
      exact hmb

/-- Three-element monoid `{0, c, d}` obtained from `A₂` by collapsing `{0, a, b} ↦ 0`. -/
@[ext]
structure Ex4CokernelCounter where
  /-- Underlying element in `Fin 3` (`0 = 0`, `1 = c`, `2 = d`). -/
  val : Fin 3
  deriving DecidableEq

/-- `Fintype` instance for `Ex4CokernelCounter`. -/
instance : Fintype Ex4CokernelCounter :=
  Fintype.ofEquiv (Fin 3)
    ⟨Ex4CokernelCounter.mk, Ex4CokernelCounter.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Addition table on `Ex4CokernelCounter`. -/
def ex4CokernelCounterAdd (x y : Fin 3) : Fin 3 :=
  match x.1, y.1 with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => 2
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 2

/-- Zero element of `Ex4CokernelCounter`. -/
instance : Zero Ex4CokernelCounter where
  zero := ⟨0⟩

/-- Addition on `Ex4CokernelCounter`. -/
instance : Add Ex4CokernelCounter where
  add x y := ⟨ex4CokernelCounterAdd x.val y.val⟩

/-- Additive monoid instance on `Ex4CokernelCounter`. -/
instance : AddMonoid Ex4CokernelCounter where
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg Ex4CokernelCounter.mk (by revert x y z; decide)
  zero_add := by rintro ⟨x⟩; exact congrArg Ex4CokernelCounter.mk (by revert x; decide)
  add_zero := by rintro ⟨x⟩; exact congrArg Ex4CokernelCounter.mk (by revert x; decide)
  nsmul := nsmulRec

/-- The quotient homomorphism `g : MonoidA 1 →+ Ex4CokernelCounter` witnessing non-cokernel
behavior for `A₂`. -/
def ex4CounterG : MonoidA 1 →+ Ex4CokernelCounter where
  toFun a :=
    match a.val.1 with
    | 0 => ⟨0⟩
    | 1 => ⟨0⟩
    | 2 => ⟨0⟩
    | 3 => ⟨1⟩
    | _ => ⟨2⟩
  map_zero' := rfl
  map_add' a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    fin_cases a <;> fin_cases b <;> decide

/-- For `i = 1` (`A₂`), `ex4CounterG` vanishes on `ex4K 1`, is not determined by
`ex4K 1` and `ex4S 1`, and does not factor through `ex4P 1`, so `ex4P 1` is not a cokernel. -/
theorem ex4_not_jointly_epi_one :
    AddMonCat.ofHom (ex4K 1) ≫ AddMonCat.ofHom ex4CounterG = 0 ∧
      ex4CounterG ⟨4⟩ ≠ ex4CounterG (ex4K 1 (ex4Q 1 ⟨4⟩)) +
        ex4CounterG (ex4S 1 (ex4P 1 ⟨4⟩)) ∧
      ¬ ∃ m : AddMonCat.of Chain2 ⟶ AddMonCat.of Ex4CokernelCounter,
          AddMonCat.ofHom (ex4P 1) ≫ m = AddMonCat.ofHom ex4CounterG := by
  refine ⟨by ext x; rcases x with ⟨x⟩; fin_cases x <;> decide, ?_, ?_⟩
  · intro h
    have hv := congrArg Ex4CokernelCounter.val h
    revert hv
    decide
  · rintro ⟨m, hm⟩
    have h3 := ConcreteCategory.congr_hom hm ⟨3⟩
    have h4 := ConcreteCategory.congr_hom hm ⟨4⟩
    have hp34 : ex4P 1 ⟨3⟩ = ex4P 1 ⟨4⟩ := rfl
    change m (ex4P 1 ⟨3⟩) = ex4CounterG ⟨3⟩ at h3
    change m (ex4P 1 ⟨4⟩) = ex4CounterG ⟨4⟩ at h4
    rw [hp34] at h3
    have hcontr : ex4CounterG ⟨3⟩ = ex4CounterG ⟨4⟩ := h3.symm.trans h4
    have hv := congrArg Ex4CokernelCounter.val hcontr
    revert hv
    decide

/-- `ex4P 1` (`A₂`) is not the categorical cokernel of `ex4K 1` in `AddMonCat`. -/
theorem ex4_not_isColimitCokernelCofork_one :
    IsEmpty (IsColimit (CokernelCofork.ofπ (AddMonCat.ofHom (ex4P 1))
      (ex4_k_comp_p_eq_zero 1))) := by
  refine ⟨fun hc ↦ ?_⟩
  rcases ex4_not_jointly_epi_one with ⟨hk, _, hno⟩
  let m := hc.desc (CokernelCofork.ofπ (AddMonCat.ofHom ex4CounterG) hk)
  have hm : AddMonCat.ofHom (ex4P 1) ≫ m = AddMonCat.ofHom ex4CounterG := by
    simpa using hc.fac (CokernelCofork.ofπ (AddMonCat.ofHom ex4CounterG) hk)
      WalkingParallelPair.one
  exact hno ⟨m, hm⟩

end Section4EightExamples

section ErratumCounterexamples

/-- Three-element commutative multiplicative monoid `{0, 1, 2}` with multiplication
`min (i + j, 2)` and identity `0`. -/
@[ext]
structure TruncFin3 where
  /-- Underlying element in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- `Fintype` instance for `TruncFin3`. -/
instance : Fintype TruncFin3 :=
  Fintype.ofEquiv (Fin 3) ⟨TruncFin3.mk, TruncFin3.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Multiplication on `TruncFin3` given by `min (x + y, 2)`. -/
def truncFin3Mul (x y : Fin 3) : Fin 3 :=
  ⟨min (x.1 + y.1) 2, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)⟩

/-- Multiplicative identity `0` in `TruncFin3`. -/
instance : One TruncFin3 where
  one := ⟨0⟩

/-- Multiplication on `TruncFin3`. -/
instance : Mul TruncFin3 where
  mul x y := ⟨truncFin3Mul x.val y.val⟩

/-- Monoid instance on `TruncFin3`. -/
instance : Monoid TruncFin3 where
  mul_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg TruncFin3.mk (by revert x y z; decide)
  one_mul := by rintro ⟨x⟩; exact congrArg TruncFin3.mk (by revert x; decide)
  mul_one := by rintro ⟨x⟩; exact congrArg TruncFin3.mk (by revert x; decide)

/-- Genuine pseudo-action of `TruncFin3` on `Chain2` whose synthetic semi-biproduct
has 5 elements (and is non-commutative), refuting the factor-system identity with exponent `b * b'`.
-/
def erratumPseudoAction : PseudoAction Chain2 TruncFin3 where
  corr x b := if b.val.1 = 1 then ⟨0⟩ else x
  act b x := if b.val.1 = 0 then x else ⟨0⟩
  factor b b' := if b.val.1 = 0 ∨ b'.val.1 = 0 then ⟨0⟩ else ⟨1⟩
  corr_one _ := rfl
  zero_corr b := by rcases b with ⟨b⟩; fin_cases b <;> decide
  one_act _ := rfl
  act_zero b := by rcases b with ⟨b⟩; fin_cases b <;> decide
  one_factor b := by rcases b with ⟨b⟩; fin_cases b <;> decide
  factor_one b := by rcases b with ⟨b⟩; fin_cases b <;> decide
  assoc_cond x x' x'' b b' b'' := by
    rcases x with ⟨x⟩; rcases x' with ⟨x'⟩; rcases x'' with ⟨x''⟩
    rcases b with ⟨b⟩; rcases b' with ⟨b'⟩; rcases b'' with ⟨b''⟩
    fin_cases x <;> fin_cases x' <;> fin_cases x'' <;>
      fin_cases b <;> fin_cases b' <;> fin_cases b'' <;> decide
  corr_act b x := by
    rcases b with ⟨b⟩; rcases x with ⟨x⟩
    fin_cases b <;> fin_cases x <;> decide
  corr_factor b b' := by
    rcases b with ⟨b⟩; rcases b' with ⟨b'⟩
    fin_cases b <;> fin_cases b' <;> decide

/-- Counterexample showing the factor-system identity with exponent `b * b'` (replacing `b' * b''`
in `(b' × b'')^(b' * b'')`) is false on `erratumPseudoAction` at `(b, b', b'') = (0, 1, 1)`. -/
theorem erratum_printed_factsystem_false :
    let P := erratumPseudoAction
    let b : TruncFin3 := ⟨0⟩
    let b' : TruncFin3 := ⟨1⟩
    let b'' : TruncFin3 := ⟨1⟩
    P.corr (P.act b (P.corr (P.factor b' b'') (b * b')) + P.factor b (b' * b'')) (b * b' * b'') ≠
      P.corr (P.corr (P.factor b b') (b * b') + P.factor (b * b') b'') (b * b' * b'') := by
  dsimp only
  intro h
  have hv := congrArg Chain2.val h
  revert hv
  decide

/-- Twisted monoid operation on `ℤ × ℤ` via
`(x₁, b₁) +_R (x₂, b₂) = (x₁ + x₂ + 2 * b₁ * b₂, b₁ + b₂)`, isomorphic to `ℤ × ℤ`. -/
@[ext]
structure TwistedIntPair where
  /-- Underlying pair in `ℤ × ℤ`. -/
  val : ℤ × ℤ
  deriving DecidableEq

/-- Zero element `(0, 0)` of `TwistedIntPair`. -/
instance : Zero TwistedIntPair where
  zero := ⟨(0, 0)⟩

/-- Twisted addition on `TwistedIntPair`. -/
instance : Add TwistedIntPair where
  add u v := ⟨(u.val.1 + v.val.1 + 2 * u.val.2 * v.val.2, u.val.2 + v.val.2)⟩

/-- Additive monoid instance on `TwistedIntPair`. -/
instance : AddMonoid TwistedIntPair where
  add_assoc := by
    rintro ⟨⟨x₁, b₁⟩⟩ ⟨⟨x₂, b₂⟩⟩ ⟨⟨x₃, b₃⟩⟩
    apply TwistedIntPair.ext
    change (x₁ + x₂ + 2 * b₁ * b₂ + x₃ + 2 * (b₁ + b₂) * b₃, b₁ + b₂ + b₃) =
      (x₁ + (x₂ + x₃ + 2 * b₂ * b₃) + 2 * b₁ * (b₂ + b₃), b₁ + (b₂ + b₃))
    exact Prod.ext (by ring) (by ring)
  zero_add := by
    rintro ⟨⟨x, b⟩⟩
    apply TwistedIntPair.ext
    change (0 + x + 2 * 0 * b, 0 + b) = (x, b)
    exact Prod.ext (by ring) (by ring)
  add_zero := by
    rintro ⟨⟨x, b⟩⟩
    apply TwistedIntPair.ext
    change (x + 0 + 2 * b * 0, b + 0) = (x, b)
    exact Prod.ext (by ring) (by ring)
  nsmul := nsmulRec

/-- Carrier `{(x, b) ∈ ℤ × ℤ}` equipped with the twisted monoid operation of `TwistedIntPair`. -/
def twistedRelation : Set (ℤ × ℤ) := Set.univ

/-- Zero element `(0, 0)` of `twistedRelation`. -/
instance : Zero twistedRelation where
  zero := ⟨(0, 0), Set.mem_univ _⟩

/-- Twisted addition on `twistedRelation` inherited from `TwistedIntPair`. -/
instance : Add twistedRelation where
  add u v := ⟨((⟨u.1⟩ : TwistedIntPair) + ⟨v.1⟩).val, Set.mem_univ _⟩

/-- `AddMonoid` instance on `twistedRelation` inherited from `TwistedIntPair`. -/
instance : AddMonoid twistedRelation where
  add_assoc u v w := by
    apply Subtype.ext
    exact congrArg TwistedIntPair.val (add_assoc (⟨u.1⟩ : TwistedIntPair) ⟨v.1⟩ ⟨w.1⟩)
  zero_add u := by
    apply Subtype.ext
    exact congrArg TwistedIntPair.val (zero_add (⟨u.1⟩ : TwistedIntPair))
  add_zero u := by
    apply Subtype.ext
    exact congrArg TwistedIntPair.val (add_zero (⟨u.1⟩ : TwistedIntPair))
  nsmul := nsmulRec

/-- Genuine `BackwardSpec` on `twistedRelation ⊆ ℤ × ℤ` with `u b = b * b` and
`q (x, b) = x - b * b`. -/
def twistedBackwardSpec : BackwardSpec twistedRelation where
  zero_val := rfl
  snd_add _ _ := rfl
  u b := b * b
  q r := r.1.1 - r.1.2 * r.1.2
  mem_zero _ := Set.mem_univ _
  q_mem_zero x := by simp
  mem_u _ := Set.mem_univ _
  q_mem_u b := sub_self (b * b)
  q_snd_inj r₁ r₂ hp hq := by
    apply Subtype.ext
    ext
    · change r₁.1.2 = r₂.1.2 at hp
      change r₁.1.1 - r₁.1.2 * r₁.1.2 = r₂.1.1 - r₂.1.2 * r₂.1.2 at hq
      rw [hp] at hq
      linarith
    · exact hp
  oplus_eq x x' := by
    change (x + x' + 2 * 0 * 0) - 0 * 0 = x + x'
    ring
  q_corr_eq r := by
    change ((r.1.1 - r.1.2 * r.1.2) + r.1.2 * r.1.2 + 2 * 0 * r.1.2) -
        (0 + r.1.2) * (0 + r.1.2) = r.1.1 - r.1.2 * r.1.2
    ring

/-- Counterexample showing that for a general `BackwardSpec` with nonzero `u`, the addition formula
`((x₁ + b₁ • x₂ + b₁ × b₂)^(b₁ + b₂), b₁ + b₂)` stated without `q`-decoding fails on
`twistedBackwardSpec` at `(1, 1) + (1, 1)`. -/
theorem twistedBackwardSpec_not_add_formula :
    let S := backwardSemiBiproduct twistedBackwardSpec
    let r : twistedRelation := ⟨(1, 1), Set.mem_univ _⟩
    (r + r).1 ≠
      (S.corr (r.1.1 + S.act r.1.2 r.1.1 + S.factor r.1.2 r.1.2) (r.1.2 + r.1.2),
        r.1.2 + r.1.2) := by
  dsimp only
  intro h
  have hf := congrArg Prod.fst h
  have hlhs : ((⟨(1, 1), Set.mem_univ _⟩ + ⟨(1, 1), Set.mem_univ _⟩ :
      twistedRelation).1).1 = 4 := by
    decide
  have hrhs : (backwardSemiBiproduct twistedBackwardSpec).corr
      (1 + (backwardSemiBiproduct twistedBackwardSpec).act 1 1 +
        (backwardSemiBiproduct twistedBackwardSpec).factor 1 1) (1 + 1) = 2 := by
    change ((1 + ((1 * 1 + 1 + 2 * 1 * 0) - (1 + 0) * (1 + 0)) +
        ((1 * 1 + 1 * 1 + 2 * 1 * 1) - (1 + 1) * (1 + 1))) + (1 + 1) * (1 + 1) +
        2 * 0 * (1 + 1)) - (0 + (1 + 1)) * (0 + (1 + 1)) = (2 : ℤ)
    ring
  rw [hlhs, hrhs] at hf
  norm_num at hf

end ErratumCounterexamples

end Papers.arxiv_2109_06278

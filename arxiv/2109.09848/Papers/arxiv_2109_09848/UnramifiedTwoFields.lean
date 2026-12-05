module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848, https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Papers.arxiv_2109_09848.Defs
public import Papers.arxiv_2109_09848.LocalUnits
public import Papers.arxiv_2109_09848.OddPrimeCharacters
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Unramified
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Rigidity
import TauCeti.RingTheory.DedekindDomain.AdicValuation.NatCastValuation

/-!
# Local Fields and Unit Groups at Unramified Dyadic Primes

This module formalizes Lemmas `\label{localfield}`, `\label{multi4}`, and `\label{multi8}` of
Section 6 ("Conductors", `thesis.tex`, lines 332–356) of Alexandr Beneš, *Counting extensions of
imaginary quadratic fields* (`arXiv:2109.09848v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Papers.«arxiv-2109.09848».multiFourEquiv`: isomorphism
  $((\mathbb{Z}/4\mathbb{Z})[X]/(X^2+X+1))^\times \cong \mathbb{Z}/3\mathbb{Z} \times
  \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ (`\label{multi4}`).
* `Papers.«arxiv-2109.09848».multiEightEquiv`: isomorphism
  $((\mathbb{Z}/8\mathbb{Z})[X]/(X^2+X+1))^\times \cong \mathbb{Z}/3\mathbb{Z} \times
  \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$
  (`\label{multi8}`).
* `Papers.«arxiv-2109.09848».nonempty_adicCompletion_algEquiv_padicTwo_of_split`,
  `Papers.«arxiv-2109.09848».nonempty_adicCompletion_algEquiv_unramifiedQuadratic_of_inert`,
  `Papers.«arxiv-2109.09848».unitFiltrationZero_padicTwo_equiv`,
  `Papers.«arxiv-2109.09848».unitFiltrationZero_unramifiedQuadratic_equiv`,
  `Papers.«arxiv-2109.09848».localfield_split_two`, and
  `Papers.«arxiv-2109.09848».localfield_inert_two` (**Lemma `\label{localfield}`**):
  local field isomorphisms $K_v \cong \mathbb{Q}_2$ (split) and
  $K_2 \cong \mathbb{Q}_2(\zeta_3)$ (inert) together with unit group decompositions
  $\mathcal{U}_v \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}_2$ and
  $\mathcal{U}_2 \cong \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}_2^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti

/-! ### Cyclotomic quotients mod $4$ and mod $8$ (`\label{multi4}`, `\label{multi8}`) -/

section LocalFieldAndMulti

private def adjoinCyclotomicThreeToQA (N : ℕ) :
    ((ZMod N)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])}) →+*
      QuadraticAlgebra (ZMod N) (-1) (-1) :=
  Ideal.Quotient.lift (Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])})
    (Polynomial.eval₂RingHom (algebraMap (ZMod N) (QuadraticAlgebra (ZMod N) (-1) (-1)))
      QuadraticAlgebra.omega)
    (fun _ hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      have hroot : (X ^ 2 + X + 1 : (ZMod N)[X]).eval₂
          (algebraMap (ZMod N) (QuadraticAlgebra (ZMod N) (-1) (-1))) QuadraticAlgebra.omega =
          0 := by
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_one]
        rw [QuadraticAlgebra.omega_pow_two_eq_add]; ext <;> simp
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, hroot, zero_mul])

private def qaToAdjoinCyclotomicThree (N : ℕ) :
    QuadraticAlgebra (ZMod N) (-1) (-1) →+*
      ((ZMod N)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])}) :=
  (QuadraticAlgebra.lift (R := ZMod N) (a := (-1 : ZMod N)) (b := (-1 : ZMod N))
    ⟨Ideal.Quotient.mk (Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])}) X, by
      rw [← map_mul, ← sub_eq_zero]
      simp only [neg_smul, one_smul, ← neg_add, sub_neg_eq_add]
      rw [← map_one (Ideal.Quotient.mk (Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])})),
        ← map_add, ← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨1, by rw [mul_one, ← sq]; ring⟩⟩).toRingHom

private def adjoinCyclotomicThreeEquivQuadraticAlgebra (N : ℕ) :
    ((ZMod N)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])}) ≃+*
      QuadraticAlgebra (ZMod N) (-1) (-1) where
  toFun := adjoinCyclotomicThreeToQA N
  invFun := qaToAdjoinCyclotomicThree N
  left_inv x := by
    let I : Ideal (ZMod N)[X] := Ideal.span {(X ^ 2 + X + 1 : (ZMod N)[X])}
    suffices h : (qaToAdjoinCyclotomicThree N).comp (adjoinCyclotomicThreeToQA N) =
        RingHom.id ((ZMod N)[X] ⧸ I) from RingHom.congr_fun h x
    refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
    · change qaToAdjoinCyclotomicThree N
          (adjoinCyclotomicThreeToQA N (Ideal.Quotient.mk I (Polynomial.C a))) =
        Ideal.Quotient.mk I (Polynomial.C a)
      dsimp only [adjoinCyclotomicThreeToQA, qaToAdjoinCyclotomicThree]
      rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change (QuadraticAlgebra.lift (R := ZMod N) (A := (ZMod N)[X] ⧸ I)
        ⟨Ideal.Quotient.mk I X, _⟩)
          (algebraMap (ZMod N) (QuadraticAlgebra (ZMod N) (-1) (-1)) a) = _
      rw [AlgHom.commutes]
      rfl
    · change qaToAdjoinCyclotomicThree N
          (adjoinCyclotomicThreeToQA N (Ideal.Quotient.mk I X)) =
        Ideal.Quotient.mk I X
      dsimp only [adjoinCyclotomicThreeToQA, qaToAdjoinCyclotomicThree]
      rw [Ideal.Quotient.lift_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      simp [QuadraticAlgebra.lift, I]
  right_inv x := by
    have hx : x = algebraMap (ZMod N) _ x.re +
        algebraMap (ZMod N) _ x.im * QuadraticAlgebra.omega := by ext <;> simp
    conv_lhs => rw [hx]
    have hC : ∀ r : ZMod N,
        adjoinCyclotomicThreeToQA N (qaToAdjoinCyclotomicThree N (algebraMap (ZMod N) _ r)) =
          algebraMap (ZMod N) _ r := fun r ↦ by
      dsimp only [qaToAdjoinCyclotomicThree, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
      rw [AlgHom.commutes]
      change adjoinCyclotomicThreeToQA N (Ideal.Quotient.mk _ (Polynomial.C r)) = _
      simp [adjoinCyclotomicThreeToQA]
    rw [map_add, map_add, map_mul, map_mul, hC, hC]
    have hω : adjoinCyclotomicThreeToQA N (qaToAdjoinCyclotomicThree N QuadraticAlgebra.omega) =
        QuadraticAlgebra.omega := by
      dsimp only [qaToAdjoinCyclotomicThree, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
      simp [QuadraticAlgebra.lift, adjoinCyclotomicThreeToQA]
    rw [hω, ← hx]
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _

private lemma pow_zmod_val_add {G : Type*} [Monoid G] {u : G} {n : ℕ} [NeZero n]
    (hu : u ^ n = 1) (a b : ZMod n) : u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  rw [ZMod.val_add]
  calc u ^ ((a.val + b.val) % n)
      = (u ^ n) ^ ((a.val + b.val) / n) * u ^ ((a.val + b.val) % n) := by
        rw [hu, one_pow, one_mul]
    _ = u ^ (n * ((a.val + b.val) / n) + (a.val + b.val) % n) := by rw [pow_add, pow_mul]
    _ = u ^ (a.val + b.val) := by rw [Nat.div_add_mod]
    _ = u ^ a.val * u ^ b.val := pow_add _ _ _

private instance instDecidableEqQA (N : ℕ) :
    DecidableEq (QuadraticAlgebra (ZMod N) (-1) (-1)) :=
  fun x y ↦ decidable_of_iff (x.re = y.re ∧ x.im = y.im)
    ⟨fun h ↦ by ext <;> [exact h.1; exact h.2], fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

private def qa4_u3 : (QuadraticAlgebra (ZMod 4) (-1) (-1))ˣ :=
  ⟨⟨0, 1⟩, ⟨3, 3⟩, by ext <;> decide, by ext <;> decide⟩
private def qa4_u2a : (QuadraticAlgebra (ZMod 4) (-1) (-1))ˣ := -1
private def qa4_u2b : (QuadraticAlgebra (ZMod 4) (-1) (-1))ˣ :=
  ⟨⟨1, 2⟩, ⟨1, 2⟩, by ext <;> decide, by ext <;> decide⟩

private def qa4MulHom :
    Multiplicative (ZMod 3 × ZMod 2 × ZMod 2) →*
      (QuadraticAlgebra (ZMod 4) (-1) (-1))ˣ where
  toFun x := qa4_u3 ^ x.toAdd.1.val * qa4_u2a ^ x.toAdd.2.1.val * qa4_u2b ^ x.toAdd.2.2.val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add,
      pow_zmod_val_add (by ext <;> decide : qa4_u3 ^ 3 = 1),
      pow_zmod_val_add (by ext <;> decide : qa4_u2a ^ 2 = 1),
      pow_zmod_val_add (by ext <;> decide : qa4_u2b ^ 2 = 1)]
    ac_rfl

private lemma not_mul_zero_of_isUnit_qa {N : ℕ} (k : ZMod N) (hk : k ≠ 0)
    (u : (QuadraticAlgebra (ZMod N) (-1) (-1))ˣ) :
    ¬ (k * u.1.re = 0 ∧ k * u.1.im = 0) := by
  rintro ⟨hre, him⟩
  have h0 : (algebraMap (ZMod N) (QuadraticAlgebra (ZMod N) (-1) (-1)) k) * u.1 = 0 := by
    ext <;> simp [hre, him]
  have hk0 : algebraMap (ZMod N) (QuadraticAlgebra (ZMod N) (-1) (-1)) k = 0 := by
    calc _ = (algebraMap (ZMod N) _ k * u.1) * u⁻¹.1 := by simp [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  exact hk (congrArg QuadraticAlgebra.re hk0)

private lemma qa4MulHom_bijective : Function.Bijective qa4MulHom := by
  have hinj : ∀ a : ZMod 3, ∀ b c : ZMod 2,
      qa4_u3.1 ^ a.val * qa4_u2a.1 ^ b.val * qa4_u2b.1 ^ c.val = 1 →
      a = 0 ∧ b = 0 ∧ c = 0 := by decide
  have hsurj : ∀ x y : ZMod 4, ¬ (2 * x = 0 ∧ 2 * y = 0) →
      ∃ p : ZMod 3 × ZMod 2 × ZMod 2,
        qa4_u3.1 ^ p.1.val * qa4_u2a.1 ^ p.2.1.val * qa4_u2b.1 ^ p.2.2.val = ⟨x, y⟩ := by decide
  refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
  · rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at hxy
    obtain ⟨⟨a, b, c⟩, hbc⟩ := Multiplicative.ofAdd.surjective (x * y⁻¹)
    obtain ⟨rfl, rfl, rfl⟩ := hinj a b c (congrArg Units.val (hbc ▸ hxy))
    rw [← mul_inv_eq_one, ← hbc]; rfl
  · obtain ⟨p, hp⟩ := hsurj u.1.re u.1.im (not_mul_zero_of_isUnit_qa 2 (by decide) u)
    exact ⟨Multiplicative.ofAdd p, Units.ext hp⟩

/-- **Section 6, Lemma `\label{multi4}`**:
`((\mathbb{Z}/4\mathbb{Z})[X]/(X^2+X+1))^\times \cong
\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$. -/
def multiFourEquiv :
    ((ZMod 4)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod 4)[X])})ˣ ≃*
      Multiplicative (ZMod 3 × ZMod 2 × ZMod 2) :=
  (Units.mapEquiv (adjoinCyclotomicThreeEquivQuadraticAlgebra 4).toMulEquiv).trans
    (MulEquiv.ofBijective qa4MulHom qa4MulHom_bijective).symm

/-- Image of `-1` under `multiFourEquiv`. -/
theorem multiFourEquiv_neg_one :
    multiFourEquiv (-1) = Multiplicative.ofAdd (0, 1, 0) := by
  apply (MulEquiv.ofBijective qa4MulHom qa4MulHom_bijective).symm_apply_eq.mpr
  apply Units.ext
  change (((Units.mapEquiv (adjoinCyclotomicThreeEquivQuadraticAlgebra 4).toMulEquiv (-1) :
    (QuadraticAlgebra (ZMod 4) (-1) (-1))ˣ) : QuadraticAlgebra (ZMod 4) (-1) (-1))) = _
  rw [Units.coe_mapEquiv]
  change adjoinCyclotomicThreeEquivQuadraticAlgebra 4 (-1) = _
  rw [map_neg, map_one]
  change (-1 : QuadraticAlgebra (ZMod 4) (-1) (-1)) =
    qa4_u3.1 ^ (0 : ZMod 3).val * qa4_u2a.1 ^ (1 : ZMod 2).val * qa4_u2b.1 ^ (0 : ZMod 2).val
  ext <;> decide

private def qa8_u3 : (QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ :=
  ⟨⟨0, 1⟩, ⟨7, 7⟩, by ext <;> decide, by ext <;> decide⟩

/-- Order-2 element `-1` in `(QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ`. -/
def qa8_u2a : (QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ := -1

/-- Order-2 element `1 + 4ω` in `(QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ`. -/
def qa8_u2b : (QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ :=
  ⟨⟨1, 4⟩, ⟨1, 4⟩, by ext <;> decide, by ext <;> decide⟩

/-- Order-4 element `1 + 2ω` in `(QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ`. -/
def qa8_u4 : (QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ :=
  ⟨⟨1, 2⟩, ⟨5, 2⟩, by ext <;> decide, by ext <;> decide⟩

/-- Multiplicative homomorphism `ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4 →*`
`(QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ`. -/
def qa8MulHom :
    Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4) →*
      (QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ where
  toFun x := qa8_u3 ^ x.toAdd.1.val * qa8_u2a ^ x.toAdd.2.1.val *
    qa8_u2b ^ x.toAdd.2.2.1.val * qa8_u4 ^ x.toAdd.2.2.2.val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add,
      pow_zmod_val_add (by ext <;> decide : qa8_u3 ^ 3 = 1),
      pow_zmod_val_add (by ext <;> decide : qa8_u2a ^ 2 = 1),
      pow_zmod_val_add (by ext <;> decide : qa8_u2b ^ 2 = 1),
      pow_zmod_val_add (by ext <;> decide : qa8_u4 ^ 4 = 1)]
    ac_rfl

private def qa8Inv (x y : ZMod 8) : ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4 :=
  let a : ZMod 3 := if 4 * y = 0 then 0 else if 4 * x = 0 then 1 else 2
  let z := (⟨x, y⟩ : QuadraticAlgebra (ZMod 8) (-1) (-1)) * qa8_u3.1 ^ (3 - a.val)
  let b : ZMod 2 := if z.re.val % 4 = 1 then 0 else 1
  let w := z * qa8_u2a.1 ^ b.val
  let c : ZMod 2 := if w.im.val < 4 then 0 else 1
  let d : ZMod 4 :=
    if w.re = 1 then (if w.im.val % 4 = 0 then 0 else 1)
    else (if w.im.val % 4 = 0 then 2 else 3)
  (a, b, c, d)

private lemma qa8MulHom_bijective : Function.Bijective qa8MulHom := by
  have hinj : ∀ a : ZMod 3, ∀ b c : ZMod 2, ∀ d : ZMod 4,
      qa8_u3.1 ^ a.val * qa8_u2a.1 ^ b.val * qa8_u2b.1 ^ c.val * qa8_u4.1 ^ d.val = 1 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide
  have hsurj : ∀ x y : ZMod 8, ¬ (4 * x = 0 ∧ 4 * y = 0) →
      let p := qa8Inv x y
      qa8_u3.1 ^ p.1.val * qa8_u2a.1 ^ p.2.1.val * qa8_u2b.1 ^ p.2.2.1.val *
        qa8_u4.1 ^ p.2.2.2.val = ⟨x, y⟩ := by decide
  refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
  · rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at hxy
    obtain ⟨⟨a, b, c, d⟩, hbcd⟩ := Multiplicative.ofAdd.surjective (x * y⁻¹)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hinj a b c d (congrArg Units.val (hbcd ▸ hxy))
    rw [← mul_inv_eq_one, ← hbcd]; rfl
  · exact ⟨Multiplicative.ofAdd (qa8Inv u.1.re u.1.im),
      Units.ext (hsurj u.1.re u.1.im (not_mul_zero_of_isUnit_qa 4 (by decide) u))⟩

/-- Multiplicative equivalence `(QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ ≃*`
`Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4)`. -/
def qa8UnitsEquiv :
    (QuadraticAlgebra (ZMod 8) (-1) (-1))ˣ ≃*
      Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4) :=
  (MulEquiv.ofBijective qa8MulHom qa8MulHom_bijective).symm

/-- Evaluation of `qa8UnitsEquiv.symm` via `qa8MulHom`. -/
theorem qa8UnitsEquiv_symm_eq (x : Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4)) :
    qa8UnitsEquiv.symm x = qa8MulHom x := by
  apply qa8UnitsEquiv.injective
  rw [qa8UnitsEquiv.apply_symm_apply]
  exact ((MulEquiv.ofBijective qa8MulHom qa8MulHom_bijective).symm_apply_eq.mpr rfl).symm

/-- **Section 6, Lemma `\label{multi8}`**:
`((\mathbb{Z}/8\mathbb{Z})[X]/(X^2+X+1))^\times \cong
\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z}$. -/
def multiEightEquiv :
    ((ZMod 8)[X] ⧸ Ideal.span {(X ^ 2 + X + 1 : (ZMod 8)[X])})ˣ ≃*
      Multiplicative (ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4) :=
  (Units.mapEquiv (adjoinCyclotomicThreeEquivQuadraticAlgebra 8).toMulEquiv).trans qa8UnitsEquiv

/-- Image of `-1` under `multiEightEquiv`. -/
theorem multiEightEquiv_neg_one :
    multiEightEquiv (-1) = Multiplicative.ofAdd (0, 1, 0, 0) := by
  dsimp only [multiEightEquiv, MulEquiv.trans_apply]
  apply qa8UnitsEquiv.symm.injective
  rw [qa8UnitsEquiv.symm_apply_apply, qa8UnitsEquiv_symm_eq]
  apply Units.ext
  rw [Units.coe_mapEquiv]
  change adjoinCyclotomicThreeEquivQuadraticAlgebra 8 (-1) = _
  rw [map_neg, map_one]
  change (-1 : QuadraticAlgebra (ZMod 8) (-1) (-1)) =
    qa8_u3.1 ^ (0 : ZMod 3).val * qa8_u2a.1 ^ (1 : ZMod 2).val *
      qa8_u2b.1 ^ (0 : ZMod 2).val * qa8_u4.1 ^ (0 : ZMod 4).val
  ext <;> decide

/-- Explicit value of `qa8_u2a`. -/
theorem qa8_u2a_eq : qa8_u2a = -1 := by rfl

/-- Explicit components of `qa8_u2b`. -/
theorem qa8_u2b_val : (qa8_u2b : QuadraticAlgebra (ZMod 8) (-1) (-1)) = ⟨1, 4⟩ := by rfl

/-- Explicit components of `qa8_u4`. -/
theorem qa8_u4_val : (qa8_u4 : QuadraticAlgebra (ZMod 8) (-1) (-1)) = ⟨1, 2⟩ := by rfl

/-- Image of `(0, 1, 0, 0)` under `qa8MulHom`. -/
theorem qa8MulHom_one_zero_zero :
    qa8MulHom (Multiplicative.ofAdd (0, 1, 0, 0)) = qa8_u2a := by
  apply Units.ext
  change qa8_u3.1 ^ (0 : ZMod 3).val * qa8_u2a.1 ^ (1 : ZMod 2).val *
    qa8_u2b.1 ^ (0 : ZMod 2).val * qa8_u4.1 ^ (0 : ZMod 4).val = qa8_u2a.1
  ext <;> decide

/-- Image of `(0, 0, 1, 0)` under `qa8MulHom`. -/
theorem qa8MulHom_zero_one_zero :
    qa8MulHom (Multiplicative.ofAdd (0, 0, 1, 0)) = qa8_u2b := by
  apply Units.ext
  change qa8_u3.1 ^ (0 : ZMod 3).val * qa8_u2a.1 ^ (0 : ZMod 2).val *
    qa8_u2b.1 ^ (1 : ZMod 2).val * qa8_u4.1 ^ (0 : ZMod 4).val = qa8_u2b.1
  ext <;> decide

/-- Image of `(0, 0, 0, 1)` under `qa8MulHom`. -/
theorem qa8MulHom_zero_zero_one :
    qa8MulHom (Multiplicative.ofAdd (0, 0, 0, 1)) = qa8_u4 := by
  apply Units.ext
  change qa8_u3.1 ^ (0 : ZMod 3).val * qa8_u2a.1 ^ (0 : ZMod 2).val *
    qa8_u2b.1 ^ (0 : ZMod 2).val * qa8_u4.1 ^ (1 : ZMod 4).val = qa8_u4.1
  ext <;> decide

/-- Elements of `qa8MulHom` reducing to `1` mod `4` satisfy `a = 0`, `b = 0`, and `d ∈ {0, 2}`. -/
theorem qa8MulHom_cast_four_eq_one (q : ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4)
    (hre : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
      (qa8MulHom (Multiplicative.ofAdd q) : QuadraticAlgebra (ZMod 8) (-1) (-1)).re = 1)
    (him : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
      (qa8MulHom (Multiplicative.ofAdd q) : QuadraticAlgebra (ZMod 8) (-1) (-1)).im = 0) :
    q.1 = 0 ∧ q.2.1 = 0 ∧ (q.2.2.2 = 0 ∨ q.2.2.2 = 2) := by
  have hdec : ∀ p : ZMod 3 × ZMod 2 × ZMod 2 × ZMod 4,
      ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
        (qa8MulHom (Multiplicative.ofAdd p) : QuadraticAlgebra (ZMod 8) (-1) (-1)).re = 1 →
      ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
        (qa8MulHom (Multiplicative.ofAdd p) : QuadraticAlgebra (ZMod 8) (-1) (-1)).im = 0 →
      p.1 = 0 ∧ p.2.1 = 0 ∧ (p.2.2.2 = 0 ∨ p.2.2.2 = 2) := by decide
  exact hdec q hre him

/-- `Algebra.IsAlgebraic ℚ_[2] ℚ_[2]`. -/
theorem isAlgebraic_padicTwo : Algebra.IsAlgebraic ℚ_[2] ℚ_[2] :=
  @Algebra.IsAlgebraic.of_finite ℚ_[2] ℚ_[2] _ Semifield.toNontrivial _ _ _

/-- `Algebra.IsAlgebraic ℚ_[2] TauCeti.UnramifiedQuadratic`. -/
theorem isAlgebraic_unramifiedQuadratic :
    Algebra.IsAlgebraic ℚ_[2] TauCeti.UnramifiedQuadratic :=
  @Algebra.IsAlgebraic.of_finite ℚ_[2] TauCeti.UnramifiedQuadratic _ Semifield.toNontrivial _ _ _

/-- Multiplicative equivalence `U_A ≃* U_B` induced by a `ℚ_[2]`-algebra isomorphism `A ≃ₐ B`. -/
def unitFiltrationZeroEquivOfAlgEquiv {A B : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Algebra ℚ_[2] A]
    [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] (e : A ≃ₐ[ℚ_[2]] B) :
    TauCeti.unitFiltration A 0 ≃* TauCeti.unitFiltration B 0 :=
  (TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A)).trans
    ((Units.mapEquiv e.integerRingEquiv.toRingEquiv.toMulEquiv).trans
      (TauCeti.unitFiltrationZeroEquivIntegerUnits (K := B)).symm)

private lemma unitFiltrationZeroEquivOfAlgEquiv_negOne {A B : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Algebra ℚ_[2] A]
    [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] (e : A ≃ₐ[ℚ_[2]] B) :
    unitFiltrationZeroEquivOfAlgEquiv e (negOneLocalUnit A) = negOneLocalUnit B := by
  apply Subtype.ext; apply Units.ext
  have h1 : TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A) (negOneLocalUnit A) = -1 := by
    apply Units.ext; apply Subtype.coe_injective
    change (((TauCeti.unitFiltrationZeroEquivIntegerUnits (K := A) (negOneLocalUnit A) :
      𝒪[A]ˣ) : 𝒪[A]) : A) = -1
    rw [TauCeti.coe_unitFiltrationZeroEquivIntegerUnits, coe_negOneLocalUnit]; simp
  change (((unitFiltrationZeroEquivOfAlgEquiv e (negOneLocalUnit A) : TauCeti.unitFiltration B 0) :
    Bˣ) : B) = (((negOneLocalUnit B : TauCeti.unitFiltration B 0) : Bˣ) : B)
  rw [unitFiltrationZeroEquivOfAlgEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, h1,
    show (Units.mapEquiv e.integerRingEquiv.toRingEquiv.toMulEquiv (-1) : 𝒪[B]ˣ) = -1 from
      Units.ext (by simp),
    TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm, coe_negOneLocalUnit]
  simp

private lemma mem_unitFiltration_iff_of_algEquiv {A B : Type*} [Field A] [ValuativeRel A]
    [TopologicalSpace A] [IsNonarchimedeanLocalField A] [Algebra ℚ_[2] A]
    [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] (e : A ≃ₐ[ℚ_[2]] B) (n : ℕ)
    (u : TauCeti.unitFiltration A 0) :
    ((unitFiltrationZeroEquivOfAlgEquiv e u : TauCeti.unitFiltration B 0) : Bˣ) ∈
        TauCeti.unitFiltration B n ↔
      (u : Aˣ) ∈ TauCeti.unitFiltration A n := by
  have hcoe : (((unitFiltrationZeroEquivOfAlgEquiv e u : TauCeti.unitFiltration B 0) : Bˣ) : B) =
      e ((u : Aˣ) : A) := by
    rw [unitFiltrationZeroEquivOfAlgEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
      TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm]
    change ((e.integerRingEquiv (TauCeti.unitFiltrationZeroEquivIntegerUnits u : 𝒪[A]ˣ) :
      𝒪[B]) : B) = _
    rw [AlgEquiv.coe_integerRingEquiv_apply, TauCeti.coe_unitFiltrationZeroEquivIntegerUnits]
  have hmax : (𝓂[A] : Ideal 𝒪[A]).map e.integerRingEquiv.toRingHom = 𝓂[B] :=
    IsLocalRing.map_maximalIdeal_of_surjective _ e.integerRingEquiv.surjective
  have hpow : (𝓂[A] ^ n : Ideal 𝒪[A]).map e.integerRingEquiv.toRingHom = 𝓂[B] ^ n := by
    rw [Ideal.map_pow, hmax]
  have hmem_pow : ∀ x : 𝒪[A], x ∈ 𝓂[A] ^ n ↔ e.integerRingEquiv x ∈ 𝓂[B] ^ n := fun x ↦ by
    rw [← hpow]
    refine ⟨fun hx ↦ Ideal.mem_map_of_mem _ hx, fun hx ↦ ?_⟩
    obtain ⟨x', hx', hxx'⟩ :=
      (Ideal.mem_map_iff_of_surjective _ e.integerRingEquiv.surjective).mp hx
    exact e.integerRingEquiv.injective hxx' ▸ hx'
  rw [TauCeti.mem_unitFiltration_iff_exists, TauCeti.mem_unitFiltration_iff_exists]
  constructor
  · rintro ⟨v, hv_sub, hv_coe⟩
    let vA := (Units.mapEquiv e.integerRingEquiv.toRingEquiv.toMulEquiv).symm v
    have hvA : e.integerRingEquiv (vA : 𝒪[A]) = (v : 𝒪[B]) := by
      change ((Units.mapEquiv e.integerRingEquiv.toRingEquiv.toMulEquiv vA : 𝒪[B]ˣ) : 𝒪[B]) = v
      simp [vA]
    refine ⟨vA, (hmem_pow _).mpr (by simpa [hvA] using hv_sub), e.injective ?_⟩
    rw [← hcoe, ← hv_coe, ← AlgEquiv.coe_integerRingEquiv_apply e, hvA]
  · rintro ⟨v, hv_sub, hv_coe⟩
    have hsub : ((Units.mapEquiv e.integerRingEquiv.toRingEquiv.toMulEquiv v : 𝒪[B]ˣ) : 𝒪[B]) -
        1 = e.integerRingEquiv ((v : 𝒪[A]) - 1) := by
      simp [Units.coe_mapEquiv]
    refine ⟨Units.mapEquiv e.integerRingEquiv.toRingEquiv.toMulEquiv v,
      hsub ▸ (hmem_pow _).mp hv_sub, ?_⟩
    rw [hcoe, ← hv_coe]; exact AlgEquiv.coe_integerRingEquiv_apply e (v : 𝒪[A])

/-- Conductor invariance under `unitFiltrationZeroEquivOfAlgEquiv`. -/
theorem localArtinConductor_comp_unitFiltrationZeroEquivOfAlgEquiv
    {A B H : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    [Algebra ℚ_[2] A] [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] [Group H] (e : A ≃ₐ[ℚ_[2]] B)
    (χ : TauCeti.unitFiltration B 0 →* H) :
    localArtinConductor (χ.comp (unitFiltrationZeroEquivOfAlgEquiv e).toMonoidHom) =
      localArtinConductor χ := by
  simp only [localArtinConductor_def]
  refine congrArg sInf (Set.ext fun m ↦ ⟨fun h u hu ↦ ?_, fun h u hu ↦ h _ ?_⟩)
  · let uA := (unitFiltrationZeroEquivOfAlgEquiv e).symm ⟨u, TauCeti.unitFiltration_antitone
      (Nat.zero_le m) hu⟩
    have huA : (uA : Aˣ) ∈ TauCeti.unitFiltration A m := by
      rw [← mem_unitFiltration_iff_of_algEquiv e m uA]; simpa [uA] using hu
    simpa [uA] using h uA.1 huA
  · exact (mem_unitFiltration_iff_of_algEquiv e m
      ⟨u, TauCeti.unitFiltration_antitone (Nat.zero_le m) hu⟩).mpr hu

/-- Parity invariance under `unitFiltrationZeroEquivOfAlgEquiv`. -/
theorem isEvenLocalChar_comp_unitFiltrationZeroEquivOfAlgEquiv
    {A B : Type*} [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
    [Algebra ℚ_[2] A] [ValuativeExtension ℚ_[2] A] [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [Algebra ℚ_[2] B] [ValuativeExtension ℚ_[2] B]
    [Algebra.IsAlgebraic ℚ_[2] B] (e : A ≃ₐ[ℚ_[2]] B)
    (χ : TauCeti.unitFiltration B 0 →* Multiplicative (ZMod 2)) :
    IsEvenLocalChar (χ.comp (unitFiltrationZeroEquivOfAlgEquiv e).toMonoidHom) ↔
      IsEvenLocalChar χ := by
  rw [isEvenLocalChar_iff, isEvenLocalChar_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    unitFiltrationZeroEquivOfAlgEquiv_negOne]

/-- **Section 6, Lemma `\label{localfield}` (split case, field)**:
At a split prime `v` over `2`, `v.adicCompletion K ≃ₐ[ℚ_[2]] ℚ_[2]`. -/
theorem nonempty_adicCompletion_algEquiv_padicTwo_of_split
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 1) :
    let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
    Nonempty (v.adicCompletion K ≃ₐ[ℚ_[2]] ℚ_[2]) := by
  intro alg
  have hfin : Module.finrank ℚ_[2] (v.adicCompletion K) = 1 := by
    have hfr := finrank_adicCompletion_over_padic (p := 2) v
    dsimp only at hfr
    rw [he, hf, mul_one] at hfr
    exact hfr
  have hdeg : Module.finrank ℚ_[2] ℚ_[2] = Module.finrank ℚ_[2] (v.adicCompletion K) := by
    rw [CommSemiring.finrank_self, hfin]
  let f : ℚ_[2] →ₐ[ℚ_[2]] v.adicCompletion K := Algebra.ofId ℚ_[2] (v.adicCompletion K)
  exact ⟨(AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdeg
      (f := f.toLinearMap)).1 f.injective⟩).symm⟩

/-- **Section 6, Lemma `\label{localfield}` (inert case, field)**:
At an inert prime `v` over `2`, `v.adicCompletion K ≃ₐ[ℚ_[2]] TauCeti.UnramifiedQuadratic`. -/
theorem nonempty_adicCompletion_algEquiv_unramifiedQuadratic_of_inert
    {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]
    (he : v.asIdeal.ramificationIdx ℤ = 1) (hf : v.asIdeal.inertiaDeg ℤ = 2) :
    let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
    Nonempty (v.adicCompletion K ≃ₐ[ℚ_[2]] TauCeti.UnramifiedQuadratic) := by
  intro alg
  have _ : ValuativeExtension ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toValuativeExtension
  have _ : Module.Finite ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toModuleFinite
  have hunram : TauCeti.IsUnramified ℚ_[2] (v.adicCompletion K) := by
    rw [TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      ← TauCeti.absoluteRamificationIndex_eq_ramificationIndex,
      TauCeti.absoluteRamificationIndex_eq_natCastValuation,
      ← ramificationIdx_int_eq_natCastValuation Nat.prime_two, he]
  have hcard1 : Nat.card 𝓀[v.adicCompletion K] = 4 := by
    rw [natCard_residueField_adicCompletion_eq_pow_inertiaDeg Nat.prime_two, hf]; norm_num
  have hcard2 : Nat.card 𝓀[TauCeti.UnramifiedQuadratic] = 4 := by
    have _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 := TauCeti.charP_residueField _ 2
    rw [TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree,
      ← TauCeti.eq_residueChar_of_charP_residueField TauCeti.UnramifiedQuadratic 2,
      ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree TauCeti.UnramifiedQuadratic 2,
      TauCeti.IsUnramified.inertiaDegree_eq_finrank, TauCeti.UnramifiedQuadratic.finrank_eq_two]
    norm_num
  have _ : CharP 𝓀[v.adicCompletion K] 2 :=
    charP_residueField_adicCompletion_of_liesOver Nat.prime_two
  have _ : CharP 𝓀[TauCeti.UnramifiedQuadratic] 2 := TauCeti.charP_residueField _ 2
  have _ : Algebra (ZMod 2) 𝓀[v.adicCompletion K] := ZMod.algebra _ 2
  have _ : Algebra (ZMod 2) 𝓀[TauCeti.UnramifiedQuadratic] := ZMod.algebra _ 2
  let _ := Fintype.ofFinite 𝓀[v.adicCompletion K]
  let _ := Fintype.ofFinite 𝓀[TauCeti.UnramifiedQuadratic]
  have hcard_eq :
      Fintype.card 𝓀[v.adicCompletion K] = Fintype.card 𝓀[TauCeti.UnramifiedQuadratic] := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard1, hcard2]
  let φ₀ := FiniteField.algEquivOfCardEq 2 hcard_eq
  classical
  let _ := Fintype.ofFinite 𝓀[ℚ_[2]]
  have hk2_card : Fintype.card 𝓀[ℚ_[2]] = 2 := by
    rw [← Nat.card_eq_fintype_card, Padic.natCard_residueField]
  have hk2_01 : ∀ r : 𝓀[ℚ_[2]], r = 0 ∨ r = 1 := fun r ↦ by
    have huniv : ({0, 1} : Finset 𝓀[ℚ_[2]]) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hk2_card])
    have hr := Finset.mem_univ r
    rw [← huniv, Finset.mem_insert, Finset.mem_singleton] at hr
    exact hr
  let φ : 𝓀[v.adicCompletion K] ≃ₐ[𝓀[ℚ_[2]]] 𝓀[TauCeti.UnramifiedQuadratic] :=
    { toRingEquiv := φ₀.toRingEquiv
      commutes' := fun r ↦ by rcases hk2_01 r with rfl | rfl <;> simp }
  obtain ⟨e, -, -⟩ := TauCeti.IsUnramified.existsUnique_algEquiv_residueFieldHom_eq
    (K := ℚ_[2]) (L := v.adicCompletion K) (M := TauCeti.UnramifiedQuadratic) φ
  exact ⟨e⟩

private lemma padicInt_toZModPow_surjective (n : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := 2) n) := fun y ↦
  ⟨(y.val : ℤ_[2]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- Ring equivalence `𝒪[ℚ_[2]] ⧸ 𝓂[ℚ_[2]]^n ≃+* ZMod (2^n)`. -/
def padicTwoQuotRingEquiv (n : ℕ) :
    (𝒪[ℚ_[2]] ⧸ (𝓂[ℚ_[2]] ^ n : Ideal 𝒪[ℚ_[2]])) ≃+* ZMod (2 ^ n) := by
  let f : 𝒪[ℚ_[2]] →+* ZMod (2 ^ n) :=
    (PadicInt.toZModPow n).comp (Padic.integerRingEquiv 2).toRingHom
  have hsurj : Function.Surjective f :=
    (padicInt_toZModPow_surjective n).comp (Padic.integerRingEquiv 2).surjective
  have hker : RingHom.ker f = 𝓂[ℚ_[2]] ^ n := by
    have himg : Ideal.map (Padic.integerRingEquiv 2).toRingHom
        (Ideal.span {((2 : ℕ) : 𝒪[ℚ_[2]]) ^ n}) = Ideal.span {((2 : ℕ) : ℤ_[2]) ^ n} := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
    ext z
    have hmem : (Padic.integerRingEquiv 2).toRingHom z ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ n} ↔
        z ∈ Ideal.span {((2 : ℕ) : 𝒪[ℚ_[2]]) ^ n} := by
      rw [← himg, Ideal.mem_map_iff_of_surjective (f := (Padic.integerRingEquiv 2).toRingHom)
        (Padic.integerRingEquiv 2).surjective]
      exact ⟨fun ⟨z', hz', hzz'⟩ ↦ (Padic.integerRingEquiv 2).injective hzz' ▸ hz',
        fun hz ↦ ⟨z, hz, rfl⟩⟩
    rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Nat.cast_ofNat]
    simpa only [Nat.cast_ofNat, (TauCeti.Padic.irreducible_natCast_self (p := 2)).maximalIdeal_eq,
      Ideal.span_singleton_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hmem
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- Reduction homomorphism `U_{ℚ_[2]} →* (ZMod (2^n))ˣ`. -/
def padicTwoModHom (n : ℕ) : TauCeti.unitFiltration ℚ_[2] 0 →* (ZMod (2 ^ n))ˣ :=
  (Units.map (padicTwoQuotRingEquiv n).toMonoidHom).comp
    ((Units.map (Ideal.Quotient.mk (𝓂[ℚ_[2]] ^ n : Ideal 𝒪[ℚ_[2]])).toMonoidHom).comp
      (TauCeti.unitFiltrationToIntegerUnits 0))

/-- Kernel of `padicTwoModHom n` (`1 ≤ n`) is `U_{ℚ_[2]}^(n)`. -/
theorem padicTwoModHom_ker {n : ℕ} (hn : 1 ≤ n) :
    (padicTwoModHom n).ker = (TauCeti.unitFiltration ℚ_[2] n).subgroupOf _ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  ext u
  have hsub : Units.map (Subring.subtype 𝒪[ℚ_[2]]).toMonoidHom
      (TauCeti.unitFiltrationToIntegerUnits 0 u) = (u : ℚ_[2]ˣ) :=
    TauCeti.unitsMap_subtype_unitFiltrationToIntegerUnits 0 u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, padicTwoModHom, MonoidHom.comp_apply,
    MonoidHom.comp_apply, map_eq_one_iff _
      (Units.map_injective (padicTwoQuotRingEquiv (m + 1)).injective),
    Units.ext_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Units.val_one, ← (Ideal.Quotient.mk (𝓂[ℚ_[2]] ^ (m + 1))).map_one, Ideal.Quotient.eq,
    ← hsub, TauCeti.mem_unitFiltration_succ_congr]

/-- Image of `-1` under `padicTwoModHom n` is `-1`. -/
theorem padicTwoModHom_negOne (n : ℕ) :
    padicTwoModHom n (negOneLocalUnit ℚ_[2]) = -1 := by
  apply Units.ext
  simp [padicTwoModHom, unitFiltrationZeroToIntegerUnits_negOne]

/-- Value of `padicTwoModHom n u` when `(unitFiltrationToIntegerUnits 0 u : 𝒪[ℚ_[2]]) = m`. -/
theorem padicTwoModHom_of_natCast {n m : ℕ} (u : TauCeti.unitFiltration ℚ_[2] 0)
    (hu : (TauCeti.unitFiltrationToIntegerUnits 0 u : 𝒪[ℚ_[2]]) = (m : 𝒪[ℚ_[2]])) :
    ((padicTwoModHom n u : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = (m : ZMod (2 ^ n)) := by
  change padicTwoQuotRingEquiv n (Ideal.Quotient.mk _
    (TauCeti.unitFiltrationToIntegerUnits 0 u : 𝒪[ℚ_[2]])) = (m : ZMod (2 ^ n))
  rw [hu]
  have h1 : Ideal.Quotient.mk (𝓂[ℚ_[2]] ^ n : Ideal 𝒪[ℚ_[2]]) (m : 𝒪[ℚ_[2]]) =
      (m : 𝒪[ℚ_[2]] ⧸ (𝓂[ℚ_[2]] ^ n : Ideal 𝒪[ℚ_[2]])) := map_natCast _ m
  rw [h1, map_natCast]

/-- Compatibility of `padicTwoModHom 2` and `padicTwoModHom 3`. -/
theorem padicTwoModHom_two_eq_unitsMap (u : TauCeti.unitFiltration ℚ_[2] 0) :
    ZMod.unitsMap (by decide : 4 ∣ 8) (padicTwoModHom 3 u) = padicTwoModHom 2 u := by
  apply Units.ext
  let z := Padic.integerRingEquiv 2 (TauCeti.unitFiltrationToIntegerUnits 0 u : 𝒪[ℚ_[2]])
  change ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (PadicInt.toZModPow 3 z) =
    PadicInt.toZModPow 2 z
  exact congrFun (congrArg DFunLike.coe (PadicInt.zmod_cast_comp_toZModPow 2 3 (by decide))) z

private lemma zmod2_unit_add_rule (a b : ZMod 2) :
    (if a + b = 0 then (1 : TauCeti.unitFiltration ℚ_[2] 0) else negOneLocalUnit ℚ_[2]) =
      (if a = 0 then 1 else negOneLocalUnit ℚ_[2]) *
        (if b = 0 then 1 else negOneLocalUnit ℚ_[2]) := by
  have hsq : negOneLocalUnit ℚ_[2] * negOneLocalUnit ℚ_[2] = 1 := by ext; simp
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases (by decide +revert : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by decide +revert : b = 0 ∨ b = 1) with rfl | rfl <;>
    simp [hsq, h10, h11]

/-- **Section 6, Lemma `\label{localfield}` (split unit group)**:
`U_{ℚ_2} ≃* ZMod 2 × ℤ_2`. -/
theorem unitFiltrationZero_padicTwo_equiv :
    Nonempty (TauCeti.unitFiltration ℚ_[2] 0 ≃* Multiplicative (ZMod 2 × ℤ_[2])) := by
  have hn : @TauCeti.absoluteRamificationIndex ℚ_[2] _ _ _ _ 2 ⟨Nat.prime_two⟩
      (TauCeti.FinitePadicExtension.ofInstances ℚ_[2] 2) < (2 - 1) * 2 := by
    rw [TauCeti.absoluteRamificationIndex_padic]; norm_num
  let e2 : TauCeti.unitFiltration ℚ_[2] 2 ≃* Multiplicative ℤ_[2] :=
    (deepUnitExpEquiv (A := ℚ_[2]) (p := 2) (n := 2) hn).symm.toMulEquiv.trans
      ((maximalIdealPowAddEquivIntegerRing (TauCeti.Padic.irreducible_natCast_self (p := 2))
        2).toMultiplicative.trans (Padic.integerRingEquiv 2).toAddEquiv.toMultiplicative)
  let mod4 := padicTwoModHom 2
  have hmem2 : ∀ u : TauCeti.unitFiltration ℚ_[2] 0,
      (u : ℚ_[2]ˣ) ∈ TauCeti.unitFiltration ℚ_[2] 2 ↔ mod4 u = 1 := fun u ↦ by
    simpa [Subgroup.mem_subgroupOf] using
      (SetLike.ext_iff.mp (padicTwoModHom_ker (n := 2) (by decide)) u).symm
  have hmod4_unit : ∀ u : TauCeti.unitFiltration ℚ_[2] 0, mod4 u = 1 ∨ mod4 u = -1 := fun u ↦
    (by decide : ∀ x : (ZMod (2 ^ 2))ˣ, x = 1 ∨ x = -1) (mod4 u)
  have hneg_sq : negOneLocalUnit ℚ_[2] * negOneLocalUnit ℚ_[2] = 1 := by ext; simp
  have hneg_mod4 : mod4 (negOneLocalUnit ℚ_[2]) = -1 := padicTwoModHom_negOne 2
  have hm1_ne1 : (-1 : (ZMod (2 ^ 2))ˣ) ≠ 1 := by decide
  let e02 : Multiplicative (ZMod 2) × TauCeti.unitFiltration ℚ_[2] 2 ≃*
      TauCeti.unitFiltration ℚ_[2] 0 :=
    { toFun := fun p ↦ (if p.1.toAdd = 0 then 1 else negOneLocalUnit ℚ_[2]) *
        ⟨p.2.1, TauCeti.unitFiltration_antitone (Nat.zero_le 2) p.2.2⟩
      invFun := fun u ↦
        (if mod4 u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2),
         ⟨(if mod4 u = 1 then u else negOneLocalUnit ℚ_[2] * u).1,
          (hmem2 _).mpr (by
            split_ifs with h
            · exact h
            · rw [map_mul, hneg_mod4, (hmod4_unit u).resolve_left h]; decide)⟩)
      left_inv := fun ⟨b, v⟩ ↦ by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective b
        have hv1 : mod4 ⟨v.1, TauCeti.unitFiltration_antitone (Nat.zero_le 2) v.2⟩ = 1 :=
          (hmem2 _).mp v.2
        rcases (by decide +revert : a = 0 ∨ a = 1) with rfl | rfl
        · refine Prod.ext (by simp [hv1]) ?_
          apply Subtype.ext; simp [hv1]
        · have h1 : (1 : ZMod 2) ≠ 0 := by decide
          have hm : mod4 (negOneLocalUnit ℚ_[2] *
              ⟨v.1, TauCeti.unitFiltration_antitone (Nat.zero_le 2) v.2⟩) ≠ 1 := by
            rw [map_mul, hneg_mod4, hv1, mul_one]; exact hm1_ne1
          refine Prod.ext (by
            dsimp only
            simp only [toAdd_ofAdd, h1, ↓reduceIte, hm]) ?_
          apply Subtype.ext
          dsimp only
          simp only [toAdd_ofAdd, h1, ↓reduceIte, hm, Subgroup.coe_mul]
          calc (negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ) * ((negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ) * v.1)
              = ((negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ) * (negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ)) * v.1 := by
                  rw [← mul_assoc]
            _ = ((negOneLocalUnit ℚ_[2] * negOneLocalUnit ℚ_[2] : TauCeti.unitFiltration ℚ_[2] 0) :
                  ℚ_[2]ˣ) * v.1 := by rw [← Subgroup.coe_mul]
            _ = v.1 := by rw [hneg_sq]; simp
      right_inv := fun u ↦ by
        by_cases h : mod4 u = 1
        · simp [h]
        · dsimp only
          rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h), toAdd_ofAdd,
            ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by decide : (1 : ZMod 2) ≠ 0))]
          apply Subtype.ext
          simp only [Subgroup.coe_mul]
          split_ifs
          calc (negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ) *
                ((negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ) * (u : ℚ_[2]ˣ))
              = ((negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ) * (negOneLocalUnit ℚ_[2] : ℚ_[2]ˣ)) *
                  (u : ℚ_[2]ˣ) := by rw [← mul_assoc]
            _ = ((negOneLocalUnit ℚ_[2] * negOneLocalUnit ℚ_[2] : TauCeti.unitFiltration ℚ_[2] 0) :
                  ℚ_[2]ˣ) * (u : ℚ_[2]ˣ) := by rw [← Subgroup.coe_mul]
            _ = (u : ℚ_[2]ˣ) := by rw [hneg_sq]; simp
      map_mul' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
        change (if (p₁ * q₁).toAdd = 0 then 1 else negOneLocalUnit ℚ_[2]) *
            ⟨(p₂ * q₂).1, TauCeti.unitFiltration_antitone (Nat.zero_le 2) (p₂ * q₂).2⟩ =
          ((if p₁.toAdd = 0 then 1 else negOneLocalUnit ℚ_[2]) *
            ⟨p₂.1, TauCeti.unitFiltration_antitone (Nat.zero_le 2) p₂.2⟩) *
          ((if q₁.toAdd = 0 then 1 else negOneLocalUnit ℚ_[2]) *
            ⟨q₂.1, TauCeti.unitFiltration_antitone (Nat.zero_le 2) q₂.2⟩)
        rw [toAdd_mul, zmod2_unit_add_rule]
        apply Subtype.ext; apply Units.ext
        simp only [Subgroup.coe_mul, Units.val_mul]
        ring }
  let eProd : Multiplicative (ZMod 2) × Multiplicative ℤ_[2] ≃* Multiplicative (ZMod 2 × ℤ_[2]) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      invFun := fun z ↦ (Multiplicative.ofAdd z.toAdd.1, Multiplicative.ofAdd z.toAdd.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  exact ⟨e02.symm.trans ((MulEquiv.prodCongr (MulEquiv.refl _) e2).trans eProd)⟩

/-- **Section 6, Lemma `\label{localfield}` (inert unit group)**:
`U_{ℚ_2(ζ_3)} ≃* ZMod 3 × ZMod 2 × ℤ_2^2`. -/
theorem unitFiltrationZero_unramifiedQuadratic_equiv :
    Nonempty (TauCeti.unitFiltration TauCeti.UnramifiedQuadratic 0 ≃*
      Multiplicative (ZMod 3 × ZMod 2 × (Fin 2 → ℤ_[2]))) := by
  let U := TauCeti.UnramifiedQuadratic
  let _ : TauCeti.FinitePadicExtension U 2 := TauCeti.FinitePadicExtension.ofInstances U 2
  obtain ⟨a, ⟨eO⟩⟩ := integerUnitsStructure (A := U) 2
  have hcard : Nat.card 𝓀[U] = 4 := by
    have _ : CharP 𝓀[U] 2 := TauCeti.charP_residueField _ 2
    rw [TauCeti.natCard_residueField_eq_pow_absoluteInertiaDegree,
      ← TauCeti.eq_residueChar_of_charP_residueField U 2,
      ← TauCeti.inertiaDegree_padic_eq_absoluteInertiaDegree U 2,
      TauCeti.IsUnramified.inertiaDegree_eq_finrank, TauCeti.UnramifiedQuadratic.finrank_eq_two]
    norm_num
  rw [hcard, TauCeti.UnramifiedQuadratic.finrank_eq_two] at eO
  have eU := (TauCeti.unitFiltrationZeroEquivIntegerUnits (K := U)).trans eO
  have ha1 : a = 1 := by
    have ha_ne0 : a ≠ 0 := by
      rintro rfl
      rw [pow_zero] at eU
      have hneg_ne : (negOneLocalUnit U) ^ 3 ≠ 1 := fun h ↦ by
        have hval : (-1 : U) ^ 3 = 1 := by
          simpa [Units.ext_iff] using
            congrArg (fun u : TauCeti.unitFiltration U 0 ↦ ((u : Uˣ) : U)) h
        norm_num at hval
      apply hneg_ne; apply eU.injective; rw [map_pow, map_one]
      refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_)
      · change (eU (negOneLocalUnit U)).1 ^ 3 = 1
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      · have hsq : (eU (negOneLocalUnit U)).2.2 ^ 2 = 1 := by
          have h := congrArg (fun p ↦ p.2.2)
            (congrArg eU (show (negOneLocalUnit U) ^ 2 = 1 by ext; simp))
          simpa using h
        apply Multiplicative.toAdd.injective; funext i
        have h2i : (2 : ℤ_[2]) * (eU (negOneLocalUnit U)).2.2.toAdd i = 0 := by
          simpa [toAdd_pow, nsmul_eq_mul] using congrFun (congrArg Multiplicative.toAdd hsq) i
        simp [toAdd_pow, (mul_eq_zero.mp h2i).resolve_left (by norm_num)]
    let f : ZMod (2 ^ a) → TauCeti.pPowerRootsOfUnity 2 U := fun t ↦
      ⟨(eU.symm ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd t,
        (1 : Multiplicative (Fin 2 → ℤ_[2])))).1,
       (TauCeti.mem_pPowerRootsOfUnity_iff 2 U _).mpr ⟨a, by
        have hp : (eU.symm ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd t,
            (1 : Multiplicative (Fin 2 → ℤ_[2])))) ^ (2 ^ a) = 1 := by
          apply eU.injective; simp only [map_pow, map_one, eU.apply_symm_apply]
          refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
          apply Multiplicative.toAdd.injective
          change Multiplicative.toAdd ((Multiplicative.ofAdd t) ^ (2 ^ a)) = 0
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        exact (SubgroupClass.coe_pow _ (2 ^ a)).symm.trans
          (congrArg (fun x : TauCeti.unitFiltration U 0 ↦ (x : Uˣ)) hp)⟩⟩
    have hf_inj : Function.Injective f := fun t₁ t₂ ht ↦ by
      have hsub : eU.symm ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd t₁,
          (1 : Multiplicative (Fin 2 → ℤ_[2]))) =
          eU.symm ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd t₂,
          (1 : Multiplicative (Fin 2 → ℤ_[2]))) :=
        Subtype.ext (congrArg (fun z : TauCeti.pPowerRootsOfUnity 2 U ↦ (z : Uˣ)) ht)
      have h : ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd t₁,
          (1 : Multiplicative (Fin 2 → ℤ_[2]))) =
          ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd t₂,
          (1 : Multiplicative (Fin 2 → ℤ_[2]))) := eU.symm.injective hsub
      exact Multiplicative.ofAdd.injective (congrArg (fun p ↦ p.2.1) h)
    have hcard_p : Nat.card (TauCeti.pPowerRootsOfUnity 2 U) = 2 := by
      rw [← TauCeti.localRootOfUnityOrder_def 2 U (TauCeti.finite_pPowerRootsOfUnity (K := U)
        (p := 2) (by norm_num))]
      exact TauCeti.localRootOfUnityOrder_two_unramifiedQuadratic
    have hle : 2 ^ a ≤ 2 := by
      have _ := TauCeti.finite_pPowerRootsOfUnity (K := U) (p := 2) (by norm_num)
      let _ := Fintype.ofFinite (TauCeti.pPowerRootsOfUnity 2 U)
      calc 2 ^ a = Fintype.card (ZMod (2 ^ a)) := (ZMod.card _).symm
        _ ≤ Fintype.card (TauCeti.pPowerRootsOfUnity 2 U) := Fintype.card_le_of_injective f hf_inj
        _ = 2 := by rw [← Nat.card_eq_fintype_card, hcard_p]
    have hpow_le : a ≤ 1 := by
      by_contra hgt; have h2a : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega); omega
    omega
  rw [ha1, pow_one] at eU
  let eProd : Multiplicative (ZMod 3) × Multiplicative (ZMod 2) ×
      Multiplicative (Fin 2 → ℤ_[2]) ≃*
      Multiplicative (ZMod 3 × ZMod 2 × (Fin 2 → ℤ_[2])) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.1.toAdd, p.2.2.toAdd)
      invFun := fun z ↦ (Multiplicative.ofAdd z.toAdd.1, Multiplicative.ofAdd z.toAdd.2.1,
        Multiplicative.ofAdd z.toAdd.2.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  exact ⟨eU.trans eProd⟩

/-- **Section 6, Lemma `\label{localfield}` (split local unit group)**:
when `2` splits in a quadratic field `K`, each prime `v` over `2` has
`U_v ≃* ZMod 2 × ℤ_2`. -/
theorem localfield_split_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (hsplit : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 2) :
    ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
      (2 : 𝓞 K) ∈ v₁.asIdeal ∧ (2 : 𝓞 K) ∈ v₂.asIdeal ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v = v₁ ∨ v = v₂) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal →
        Nonempty (TauCeti.unitFiltration (v.adicCompletion K) 0 ≃*
          Multiplicative (ZMod 2 × ℤ_[2])) := by
  obtain ⟨v₁, v₂, hne, hv₁, hv₂, huniv⟩ :=
    exists_two_heightOneSpectrum_of_ncard_primesOver_eq_two Nat.prime_two hsplit
  refine ⟨v₁, v₂, hne, hv₁, hv₂, huniv, fun v hv ↦ ?_⟩
  have : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := liesOver_span_natCast_of_mem Nat.prime_two hv
  let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
  have _ : ValuativeExtension ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toValuativeExtension
  have _ : Module.Finite ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toModuleFinite
  have _ : Algebra.IsAlgebraic ℚ_[2] ℚ_[2] := isAlgebraic_padicTwo
  obtain ⟨he, hf⟩ := split_ramificationIdx_inertiaDeg_eq_one hK Nat.prime_two hsplit (v := v)
  obtain ⟨eA⟩ := nonempty_adicCompletion_algEquiv_padicTwo_of_split he hf
  obtain ⟨eU⟩ := unitFiltrationZero_padicTwo_equiv
  exact ⟨(unitFiltrationZeroEquivOfAlgEquiv eA).trans eU⟩

/-- **Section 6, Lemma `\label{localfield}` (inert local unit group)**:
when `2` is inert in a quadratic field `K`, the unique prime `v` over `2` has
`U_v ≃* ZMod 3 × ZMod 2 × ℤ_2^2`. -/
theorem localfield_inert_two {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (hinert : ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1)
    (hunram : 2 ∉ NumberField.ramifiedPrimes K) :
    ∃! v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal ∧
      v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 2 ∧
      Nonempty (TauCeti.unitFiltration (v.adicCompletion K) 0 ≃*
        Multiplicative (ZMod 3 × ZMod 2 × (Fin 2 → ℤ_[2]))) := by
  obtain ⟨v, hv, hv_uniq⟩ :=
    existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one Nat.prime_two hinert
  have hv_lies := liesOver_span_natCast_of_mem Nat.prime_two hv
  have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) := by
    rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hunram; exact hunram Nat.prime_two
  have := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal := hunramIn v.asIdeal v.isPrime hv_lies
  have he : v.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one (R := ℤ) v.asIdeal
  have hf : v.asIdeal.inertiaDeg ℤ = 2 := by
    have hmul := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK Nat.prime_two hinert (v := v)
    rwa [he, one_mul] at hmul
  let _ : Algebra ℚ_[2] (v.adicCompletion K) := (finitePadicExtensionAdicCompletion v).algebra
  have _ : ValuativeExtension ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toValuativeExtension
  have _ : Module.Finite ℚ_[2] (v.adicCompletion K) :=
    (finitePadicExtensionAdicCompletion v).toModuleFinite
  have _ : Algebra.IsAlgebraic ℚ_[2] TauCeti.UnramifiedQuadratic :=
    isAlgebraic_unramifiedQuadratic
  obtain ⟨eA⟩ := nonempty_adicCompletion_algEquiv_unramifiedQuadratic_of_inert he hf
  obtain ⟨eU⟩ := unitFiltrationZero_unramifiedQuadratic_equiv
  exact ⟨v, ⟨hv, he, hf, ⟨(unitFiltrationZeroEquivOfAlgEquiv eA).trans eU⟩⟩,
    fun w hw ↦ hv_uniq w hw.1⟩

end LocalFieldAndMulti

end Papers.arxiv_2109_09848

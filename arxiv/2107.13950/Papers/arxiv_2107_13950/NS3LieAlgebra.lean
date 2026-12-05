module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Twisted
   Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras", arXiv:2107.13950,
   https://arxiv.org/abs/2107.13950, DOI: https://doi.org/10.1142/S0219887821502236. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13950.TwistedRotaBaxter

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# NS-3-Lie Algebras (§3)

This module formalizes Section 3 (`main.tex` L804–944) of Shuai Hou and Yunhe Sheng,
*Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras* (`arXiv:2107.13950v1`):

1. **NS-3-Lie rings and NS-3-Lie algebras** (`NSThreeLieRing`, `NSThreeLieAlgebra`,
   `NSThreeLieRing.courantBracket`, `NSThreeLieRing.ofSkew`): modules equipped with two ternary
   operations `{·, ·, ·}` (`nsCurl`, alternating in the first two arguments) and `[·, ·, ·]`
   (`nsBracket`, fully alternating) satisfying the three five-variable compatibility identities
   with respect to the sub-adjacent ternary commutator
   `⟦x, y, z⟧ = {x, y, z} + {y, z, x} + {z, x, y} + [x, y, z]`.
2. **Specializations to 3-Lie algebras and 3-pre-Lie algebras** (`ThreePreLieRing`,
   `ThreePreLieAlgebra`, `NSThreeLieRing.ofThreeLie`, `NSThreeLieAlgebra.ofThreeLie`,
   `NSThreeLieRing.nsBracket_fundamental_identity_of_nsCurl_eq_zero`,
   `NSThreeLieRing.toThreeLieRingOfNsCurlEqZero`, `NSThreeLieRing.ofThreePreLie`,
   `NSThreeLieAlgebra.ofThreePreLie`, `ThreePreLieRing.ofNSThreeLie`,
   `ThreePreLieAlgebra.ofNSThreeLie`).
3. **Sub-adjacent 3-Lie algebra `A^c` and left-multiplication representation `(A; L)`**
   (`SubAdjacentThreeLie`, `subAdjacentRep`).
4. **NS-3-Lie algebra induced by a `Φ`-twisted Rota-Baxter operator** (`InducedNSThreeLie`,
   `InducedNSThreeLie.inducedNSThreeLieRing`, `InducedNSThreeLie.inducedNSThreeLieAlgebra`,
   `subAdjacentEquivInducedThreeLie`).
5. **Homomorphisms, equivalences, and functoriality from `Φ`-twisted Rota-Baxter operators**
   (`NSThreeLieHom`, `NSThreeLieEquiv`, `nsHomOfTwistedRBHom`, `nsHomOfTwistedRBHom_id`,
   `nsHomOfTwistedRBHom_comp`, `nsEquivOfTwistedRBIso`).

## Main declarations

- `Papers.arxiv_2107_13950.NSThreeLieRing`, `Papers.arxiv_2107_13950.NSThreeLieAlgebra`,
  `Papers.arxiv_2107_13950.NSThreeLieRing.courantBracket`,
  `Papers.arxiv_2107_13950.NSThreeLieRing.ofSkew`
- `Papers.arxiv_2107_13950.ThreePreLieRing`, `Papers.arxiv_2107_13950.ThreePreLieAlgebra`
- `Papers.arxiv_2107_13950.SubAdjacentThreeLie`, `Papers.arxiv_2107_13950.subAdjacentRep`
- `Papers.arxiv_2107_13950.InducedNSThreeLie`,
  `Papers.arxiv_2107_13950.subAdjacentEquivInducedThreeLie`
- `Papers.arxiv_2107_13950.NSThreeLieHom`, `Papers.arxiv_2107_13950.NSThreeLieEquiv`,
  `Papers.arxiv_2107_13950.nsHomOfTwistedRBHom`

## Source correspondence

- `main.tex` (§3, L804–944):
  - Definition L809 (``, ``–``) —
    `NSThreeLieRing`, `NSThreeLieAlgebra`, `NSThreeLieRing.courantBracket`,
    `NSThreeLieRing.nsCurl_swap_left`, `NSThreeLieRing.ofSkew`
  - Remark L827 — `ThreePreLieRing`, `ThreePreLieAlgebra`, `NSThreeLieRing.ofThreeLie`,
    `NSThreeLieAlgebra.ofThreeLie`,
    `NSThreeLieRing.nsBracket_fundamental_identity_of_nsCurl_eq_zero`,
    `NSThreeLieRing.toThreeLieRingOfNsCurlEqZero`,
    `NSThreeLieAlgebra.toThreeLieAlgebraOfNsCurlEqZero`, `NSThreeLieRing.ofThreePreLie`,
    `NSThreeLieAlgebra.ofThreePreLie`, `ThreePreLieRing.ofNSThreeLie`,
    `ThreePreLieAlgebra.ofNSThreeLie`
  - Theorem L834 — `SubAdjacentThreeLie`, `SubAdjacentThreeLie.instThreeLieRing`,
    `SubAdjacentThreeLie.instThreeLieAlgebra`, `subAdjacentRep`
  - Theorem L871 (``, ``) —
    `InducedNSThreeLie`, `InducedNSThreeLie.inducedNSThreeLieRing`,
    `InducedNSThreeLie.inducedNSThreeLieAlgebra`, `InducedNSThreeLie.instNSThreeLieRing`,
    `InducedNSThreeLie.instNSThreeLieAlgebra`
  - Note L917 — `subAdjacentEquivInducedThreeLie`
  - Definition L920 — `NSThreeLieHom`, `NSThreeLieEquiv`, `NSThreeLieHom.toSubAdjacentHom`
  - Proposition L929 & L943 — `nsHomOfTwistedRBHom`, `nsHomOfTwistedRBHom_id`,
    `nsHomOfTwistedRBHom_comp`, `nsEquivOfTwistedRBIso`
-/

public section

universe u v w w₁

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

private lemma update_cons3_zero {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_one {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by ext i; fin_cases i <;> rfl

private lemma update_cons3_two {M : Type*} (a b c d : M) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by ext i; fin_cases i <;> rfl

private lemma alt3_swap_left {R : Type*} {M : Type*} {N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Ψ : M [⋀^Fin 3]→ₗ[R] N) (a b c : M) : Ψ ![a, b, c] = -Ψ ![b, a, c] := by
  have h0 : Ψ ![a + b, a + b, c] = 0 :=
    Ψ.map_eq_zero_of_eq ![a + b, a + b, c] (i := 0) (j := 1) rfl (by decide)
  have hadd0 : Ψ ![a + b, a + b, c] = Ψ ![a, a + b, c] + Ψ ![b, a + b, c] := by
    simpa only [update_cons3_zero] using Ψ.map_update_add ![a + b, a + b, c] 0 a b
  have hadd1a : Ψ ![a, a + b, c] = Ψ ![a, a, c] + Ψ ![a, b, c] := by
    simpa only [update_cons3_one] using Ψ.map_update_add ![a, a + b, c] 1 a b
  have hadd1b : Ψ ![b, a + b, c] = Ψ ![b, a, c] + Ψ ![b, b, c] := by
    simpa only [update_cons3_one] using Ψ.map_update_add ![b, a + b, c] 1 a b
  have haa : Ψ ![a, a, c] = 0 :=
    Ψ.map_eq_zero_of_eq ![a, a, c] (i := 0) (j := 1) rfl (by decide)
  have hbb : Ψ ![b, b, c] = 0 :=
    Ψ.map_eq_zero_of_eq ![b, b, c] (i := 0) (j := 1) rfl (by decide)
  rw [hadd0, hadd1a, hadd1b, haa, hbb, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma alt3_swap_right {R : Type*} {M : Type*} {N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Ψ : M [⋀^Fin 3]→ₗ[R] N) (a b c : M) : Ψ ![a, b, c] = -Ψ ![a, c, b] := by
  have h0 : Ψ ![a, b + c, b + c] = 0 :=
    Ψ.map_eq_zero_of_eq ![a, b + c, b + c] (i := 1) (j := 2) rfl (by decide)
  have hadd1 : Ψ ![a, b + c, b + c] = Ψ ![a, b, b + c] + Ψ ![a, c, b + c] := by
    simpa only [update_cons3_one] using Ψ.map_update_add ![a, b + c, b + c] 1 b c
  have hadd2b : Ψ ![a, b, b + c] = Ψ ![a, b, b] + Ψ ![a, b, c] := by
    simpa only [update_cons3_two] using Ψ.map_update_add ![a, b, b + c] 2 b c
  have hadd2c : Ψ ![a, c, b + c] = Ψ ![a, c, b] + Ψ ![a, c, c] := by
    simpa only [update_cons3_two] using Ψ.map_update_add ![a, c, b + c] 2 b c
  have hbb : Ψ ![a, b, b] = 0 :=
    Ψ.map_eq_zero_of_eq ![a, b, b] (i := 1) (j := 2) rfl (by decide)
  have hcc : Ψ ![a, c, c] = 0 :=
    Ψ.map_eq_zero_of_eq ![a, c, c] (i := 1) (j := 2) rfl (by decide)
  rw [hadd1, hadd2b, hadd2c, hbb, hcc, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

private lemma alt3_cycle {R : Type*} {M : Type*} {N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Ψ : M [⋀^Fin 3]→ₗ[R] N) (a b c : M) : Ψ ![a, b, c] = Ψ ![b, c, a] := by
  rw [alt3_swap_left, alt3_swap_right Ψ b a c, neg_neg]

/-! ### Definition `` (L809–825): NS-3-Lie Rings and Algebras -/

/-- An NS-3-Lie ring is an additive commutative group `A` equipped with two tri-additive ternary
operations `nsCurl` (`{·, ·, ·}`, alternating in the first two arguments) and `nsBracket`
(`[·, ·, ·]`, alternating in all three arguments) satisfying the three five-variable NS-3-Lie
identities relative to `⟦x, y, z⟧ = {x, y, z} + {y, z, x} + {z, x, y} + [x, y, z]`. -/
class NSThreeLieRing (A : Type v) extends AddCommGroup A where
  /-- First ternary operation `{x, y, z}` of an NS-3-Lie ring. -/
  nsCurl : A → A → A → A
  /-- Second (fully alternating) ternary operation `[x, y, z]` of an NS-3-Lie ring. -/
  nsBracket : A → A → A → A
  /-- Additivity of `nsCurl` in the first argument. -/
  add_nsCurl : ∀ x₁ x₂ y z : A, nsCurl (x₁ + x₂) y z = nsCurl x₁ y z + nsCurl x₂ y z
  /-- Additivity of `nsCurl` in the second argument. -/
  nsCurl_add_mid : ∀ x y₁ y₂ z : A, nsCurl x (y₁ + y₂) z = nsCurl x y₁ z + nsCurl x y₂ z
  /-- Additivity of `nsCurl` in the third argument. -/
  nsCurl_add_right : ∀ x y z₁ z₂ : A, nsCurl x y (z₁ + z₂) = nsCurl x y z₁ + nsCurl x y z₂
  /-- Additivity of `nsBracket` in the first argument. -/
  add_nsBracket : ∀ x₁ x₂ y z : A, nsBracket (x₁ + x₂) y z = nsBracket x₁ y z + nsBracket x₂ y z
  /-- Additivity of `nsBracket` in the second argument. -/
  nsBracket_add_mid : ∀ x y₁ y₂ z : A,
    nsBracket x (y₁ + y₂) z = nsBracket x y₁ z + nsBracket x y₂ z
  /-- Additivity of `nsBracket` in the third argument. -/
  nsBracket_add_right : ∀ x y z₁ z₂ : A,
    nsBracket x y (z₁ + z₂) = nsBracket x y z₁ + nsBracket x y z₂
  /-- Characteristic-free alternating axiom `{x, x, z} = 0` in the first two arguments. -/
  nsCurl_self_left : ∀ x z : A, nsCurl x x z = 0
  /-- Characteristic-free alternating axiom `[x, x, z] = 0` in the first two arguments. -/
  nsBracket_self_left : ∀ x z : A, nsBracket x x z = 0
  /-- Characteristic-free alternating axiom `[x, y, y] = 0` in the last two arguments. -/
  nsBracket_self_right : ∀ x y : A, nsBracket x y y = 0
  /-- Second NS-3-Lie identity. -/
  ns_lie_two : ∀ x₁ x₂ x₃ x₄ x₅ : A,
    nsCurl x₁ x₂ (nsCurl x₃ x₄ x₅) =
      nsCurl x₃ x₄ (nsCurl x₁ x₂ x₅) +
        nsCurl (nsCurl x₁ x₂ x₃ + nsCurl x₂ x₃ x₁ + nsCurl x₃ x₁ x₂ + nsBracket x₁ x₂ x₃) x₄ x₅ +
        nsCurl x₃ (nsCurl x₁ x₂ x₄ + nsCurl x₂ x₄ x₁ + nsCurl x₄ x₁ x₂ + nsBracket x₁ x₂ x₄) x₅
  /-- Third NS-3-Lie identity. -/
  ns_lie_three : ∀ x₁ x₂ x₃ x₄ x₅ : A,
    nsCurl (nsCurl x₁ x₂ x₃ + nsCurl x₂ x₃ x₁ + nsCurl x₃ x₁ x₂ + nsBracket x₁ x₂ x₃) x₄ x₅ =
      nsCurl x₁ x₂ (nsCurl x₃ x₄ x₅) +
        nsCurl x₂ x₃ (nsCurl x₁ x₄ x₅) +
        nsCurl x₃ x₁ (nsCurl x₂ x₄ x₅)
  /-- Fourth NS-3-Lie identity. -/
  ns_lie_four : ∀ x₁ x₂ x₃ x₄ x₅ : A,
    nsBracket x₁ x₂ (nsCurl x₃ x₄ x₅ + nsCurl x₄ x₅ x₃ + nsCurl x₅ x₃ x₄ + nsBracket x₃ x₄ x₅) =
      (nsBracket x₃ x₄
          (nsCurl x₁ x₂ x₅ + nsCurl x₂ x₅ x₁ + nsCurl x₅ x₁ x₂ + nsBracket x₁ x₂ x₅) +
        nsBracket x₄ x₅
          (nsCurl x₁ x₂ x₃ + nsCurl x₂ x₃ x₁ + nsCurl x₃ x₁ x₂ + nsBracket x₁ x₂ x₃) +
        nsBracket x₅ x₃
          (nsCurl x₁ x₂ x₄ + nsCurl x₂ x₄ x₁ + nsCurl x₄ x₁ x₂ + nsBracket x₁ x₂ x₄)) -
        nsCurl x₁ x₂ (nsBracket x₃ x₄ x₅) +
        (nsCurl x₃ x₄ (nsBracket x₁ x₂ x₅) +
          nsCurl x₄ x₅ (nsBracket x₁ x₂ x₃) +
          nsCurl x₅ x₃ (nsBracket x₁ x₂ x₄))

/-- An NS-3-Lie algebra over a commutative ring `R` is an NS-3-Lie ring carrying an `R`-module
structure such that `{·, ·, ·}` and `[·, ·, ·]` are `R`-trilinear. -/
class NSThreeLieAlgebra (R : Type u) (A : Type v) [CommRing R] [NSThreeLieRing A]
    extends Module R A where
  /-- Scalar compatibility of `nsCurl` in the first argument. -/
  smul_nsCurl : ∀ (r : R) (x y z : A),
    NSThreeLieRing.nsCurl (r • x) y z = r • NSThreeLieRing.nsCurl x y z
  /-- Scalar compatibility of `nsCurl` in the third argument. -/
  nsCurl_smul_right : ∀ (r : R) (x y z : A),
    NSThreeLieRing.nsCurl x y (r • z) = r • NSThreeLieRing.nsCurl x y z
  /-- Scalar compatibility of `nsBracket` in the first argument. -/
  smul_nsBracket : ∀ (r : R) (x y z : A),
    NSThreeLieRing.nsBracket (r • x) y z = r • NSThreeLieRing.nsBracket x y z

namespace NSThreeLieRing

section RingAPI

variable {A : Type v} [NSThreeLieRing A]

/-- Sub-adjacent ternary commutator `⟦x, y, z⟧ = {x, y, z} + {y, z, x} + {z, x, y} + [x, y, z]`.
-/
def courantBracket (x y z : A) : A :=
  nsCurl x y z + nsCurl y z x + nsCurl z x y + nsBracket x y z

/-- Definitional formula for `courantBracket`. -/
theorem courantBracket_def (x y z : A) :
    courantBracket x y z = nsCurl x y z + nsCurl y z x + nsCurl z x y + nsBracket x y z := by rfl

private def curlAddHomLeft (y z : A) : A →+ A :=
  AddMonoidHom.mk' (fun x ↦ nsCurl x y z) fun x₁ x₂ ↦ add_nsCurl x₁ x₂ y z
private def curlAddHomMid (x z : A) : A →+ A :=
  AddMonoidHom.mk' (fun y ↦ nsCurl x y z) fun y₁ y₂ ↦ nsCurl_add_mid x y₁ y₂ z
private def curlAddHomRight (x y : A) : A →+ A :=
  AddMonoidHom.mk' (fun z ↦ nsCurl x y z) fun z₁ z₂ ↦ nsCurl_add_right x y z₁ z₂
private def bracketAddHomLeft (y z : A) : A →+ A :=
  AddMonoidHom.mk' (fun x ↦ nsBracket x y z) fun x₁ x₂ ↦ add_nsBracket x₁ x₂ y z
private def bracketAddHomMid (x z : A) : A →+ A :=
  AddMonoidHom.mk' (fun y ↦ nsBracket x y z) fun y₁ y₂ ↦ nsBracket_add_mid x y₁ y₂ z
private def bracketAddHomRight (x y : A) : A →+ A :=
  AddMonoidHom.mk' (fun z ↦ nsBracket x y z) fun z₁ z₂ ↦ nsBracket_add_right x y z₁ z₂

attribute [simp, grind =] nsCurl_self_left nsBracket_self_left nsBracket_self_right

@[simp, grind =] theorem zero_nsCurl (y z : A) : nsCurl (0 : A) y z = 0 :=
  (curlAddHomLeft y z).map_zero
@[simp, grind =] theorem nsCurl_zero_mid (x z : A) : nsCurl x (0 : A) z = 0 :=
  (curlAddHomMid x z).map_zero
@[simp, grind =] theorem nsCurl_zero_right (x y : A) : nsCurl x y (0 : A) = 0 :=
  (curlAddHomRight x y).map_zero
@[simp, grind =] theorem neg_nsCurl (x y z : A) : nsCurl (-x) y z = -nsCurl x y z :=
  (curlAddHomLeft y z).map_neg x
@[simp, grind =] theorem nsCurl_neg_mid (x y z : A) : nsCurl x (-y) z = -nsCurl x y z :=
  (curlAddHomMid x z).map_neg y
@[simp, grind =] theorem nsCurl_neg_right (x y z : A) : nsCurl x y (-z) = -nsCurl x y z :=
  (curlAddHomRight x y).map_neg z
@[simp] theorem sub_nsCurl (x₁ x₂ y z : A) :
    nsCurl (x₁ - x₂) y z = nsCurl x₁ y z - nsCurl x₂ y z := (curlAddHomLeft y z).map_sub x₁ x₂
@[simp] theorem nsCurl_sub_mid (x y₁ y₂ z : A) :
    nsCurl x (y₁ - y₂) z = nsCurl x y₁ z - nsCurl x y₂ z := (curlAddHomMid x z).map_sub y₁ y₂
@[simp] theorem nsCurl_sub_right (x y z₁ z₂ : A) :
    nsCurl x y (z₁ - z₂) = nsCurl x y z₁ - nsCurl x y z₂ := (curlAddHomRight x y).map_sub z₁ z₂
theorem zsmul_nsCurl (k : ℤ) (x y z : A) : nsCurl (k • x) y z = k • nsCurl x y z :=
  (curlAddHomLeft y z).map_zsmul k x
theorem nsCurl_zsmul_right (k : ℤ) (x y z : A) : nsCurl x y (k • z) = k • nsCurl x y z :=
  (curlAddHomRight x y).map_zsmul k z

/-- Swapping the first two arguments of `nsCurl` negates the value. -/
theorem nsCurl_swap_left (x y z : A) : nsCurl x y z = -nsCurl y x z := by
  have h := nsCurl_self_left (x + y) z
  rw [add_nsCurl, nsCurl_add_mid, nsCurl_add_mid,
    nsCurl_self_left, nsCurl_self_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp, grind =] theorem zero_nsBracket (y z : A) : nsBracket (0 : A) y z = 0 :=
  (bracketAddHomLeft y z).map_zero
@[simp, grind =] theorem nsBracket_zero_mid (x z : A) : nsBracket x (0 : A) z = 0 :=
  (bracketAddHomMid x z).map_zero
@[simp, grind =] theorem nsBracket_zero_right (x y : A) : nsBracket x y (0 : A) = 0 :=
  (bracketAddHomRight x y).map_zero
@[simp, grind =] theorem neg_nsBracket (x y z : A) : nsBracket (-x) y z = -nsBracket x y z :=
  (bracketAddHomLeft y z).map_neg x
@[simp, grind =] theorem nsBracket_neg_mid (x y z : A) : nsBracket x (-y) z = -nsBracket x y z :=
  (bracketAddHomMid x z).map_neg y
@[simp, grind =] theorem nsBracket_neg_right (x y z : A) :
    nsBracket x y (-z) = -nsBracket x y z := (bracketAddHomRight x y).map_neg z
@[simp] theorem sub_nsBracket (x₁ x₂ y z : A) :
    nsBracket (x₁ - x₂) y z = nsBracket x₁ y z - nsBracket x₂ y z :=
  (bracketAddHomLeft y z).map_sub x₁ x₂
@[simp] theorem nsBracket_sub_mid (x y₁ y₂ z : A) :
    nsBracket x (y₁ - y₂) z = nsBracket x y₁ z - nsBracket x y₂ z :=
  (bracketAddHomMid x z).map_sub y₁ y₂
@[simp] theorem nsBracket_sub_right (x y z₁ z₂ : A) :
    nsBracket x y (z₁ - z₂) = nsBracket x y z₁ - nsBracket x y z₂ :=
  (bracketAddHomRight x y).map_sub z₁ z₂
theorem zsmul_nsBracket (k : ℤ) (x y z : A) : nsBracket (k • x) y z = k • nsBracket x y z :=
  (bracketAddHomLeft y z).map_zsmul k x

/-- Swapping the first two arguments of `nsBracket` negates the value. -/
theorem nsBracket_swap_left (x y z : A) : nsBracket x y z = -nsBracket y x z := by
  have h := nsBracket_self_left (x + y) z
  rw [add_nsBracket, nsBracket_add_mid, nsBracket_add_mid,
    nsBracket_self_left, nsBracket_self_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Swapping the last two arguments of `nsBracket` negates the value. -/
theorem nsBracket_swap_right (x y z : A) : nsBracket x y z = -nsBracket x z y := by
  have h := nsBracket_self_right x (y + z)
  rw [nsBracket_add_mid, nsBracket_add_right, nsBracket_add_right,
    nsBracket_self_right, nsBracket_self_right, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

@[simp, grind =] theorem nsBracket_self_outer (x y : A) : nsBracket x y x = 0 := by
  rw [nsBracket_swap_right, nsBracket_self_left, neg_zero]
/-- Swapping the outer two arguments of `nsBracket` negates the value. -/
theorem nsBracket_swap_outer (x y z : A) : nsBracket x y z = -nsBracket z y x := by
  rw [nsBracket_swap_right, nsBracket_swap_left x z y, nsBracket_swap_right z x y, neg_neg]
/-- Cyclic invariance `[x, y, z] = [y, z, x]` of `nsBracket`. -/
theorem nsBracket_cycle (x y z : A) : nsBracket x y z = nsBracket y z x := by
  rw [nsBracket_swap_left, nsBracket_swap_right y x z, neg_neg]

theorem add_courantBracket (x₁ x₂ y z : A) :
    courantBracket (x₁ + x₂) y z = courantBracket x₁ y z + courantBracket x₂ y z := by
  simp only [courantBracket_def, add_nsCurl, nsCurl_add_mid, nsCurl_add_right, add_nsBracket]
  abel
theorem courantBracket_add_mid (x y₁ y₂ z : A) :
    courantBracket x (y₁ + y₂) z = courantBracket x y₁ z + courantBracket x y₂ z := by
  simp only [courantBracket_def, add_nsCurl, nsCurl_add_mid, nsCurl_add_right, nsBracket_add_mid]
  abel
theorem courantBracket_add_right (x y z₁ z₂ : A) :
    courantBracket x y (z₁ + z₂) = courantBracket x y z₁ + courantBracket x y z₂ := by
  simp only [courantBracket_def, add_nsCurl, nsCurl_add_mid, nsCurl_add_right,
    nsBracket_add_right]; abel

@[simp, grind =] theorem zero_courantBracket (y z : A) : courantBracket (0 : A) y z = 0 := by
  simp [courantBracket_def]
@[simp, grind =] theorem courantBracket_zero_mid (x z : A) : courantBracket x (0 : A) z = 0 := by
  simp [courantBracket_def]
@[simp, grind =] theorem courantBracket_zero_right (x y : A) :
    courantBracket x y (0 : A) = 0 := by simp [courantBracket_def]
@[simp, grind =] theorem neg_courantBracket (x y z : A) :
    courantBracket (-x) y z = -courantBracket x y z := by
  simp only [courantBracket_def, neg_nsCurl, nsCurl_neg_mid, nsCurl_neg_right, neg_nsBracket]
  abel
@[simp, grind =] theorem courantBracket_neg_mid (x y z : A) :
    courantBracket x (-y) z = -courantBracket x y z := by
  simp only [courantBracket_def, neg_nsCurl, nsCurl_neg_mid, nsCurl_neg_right, nsBracket_neg_mid]
  abel
@[simp, grind =] theorem courantBracket_neg_right (x y z : A) :
    courantBracket x y (-z) = -courantBracket x y z := by
  simp only [courantBracket_def, neg_nsCurl, nsCurl_neg_mid, nsCurl_neg_right,
    nsBracket_neg_right]; abel
@[simp] theorem sub_courantBracket (x₁ x₂ y z : A) :
    courantBracket (x₁ - x₂) y z = courantBracket x₁ y z - courantBracket x₂ y z := by
  rw [sub_eq_add_neg, add_courantBracket, neg_courantBracket, ← sub_eq_add_neg]
@[simp] theorem courantBracket_sub_mid (x y₁ y₂ z : A) :
    courantBracket x (y₁ - y₂) z = courantBracket x y₁ z - courantBracket x y₂ z := by
  rw [sub_eq_add_neg, courantBracket_add_mid, courantBracket_neg_mid, ← sub_eq_add_neg]
@[simp] theorem courantBracket_sub_right (x y z₁ z₂ : A) :
    courantBracket x y (z₁ - z₂) = courantBracket x y z₁ - courantBracket x y z₂ := by
  rw [sub_eq_add_neg, courantBracket_add_right, courantBracket_neg_right, ← sub_eq_add_neg]

/-- Alternating vanishing `⟦x, x, z⟧ = 0` of `courantBracket` in the first two arguments. -/
@[simp, grind =] theorem courantBracket_self_left (x z : A) : courantBracket x x z = 0 := by
  rw [courantBracket_def, nsCurl_self_left, nsBracket_self_left, zero_add, add_zero,
    nsCurl_swap_left x z x, neg_add_cancel]
/-- Alternating vanishing `⟦x, y, y⟧ = 0` of `courantBracket` in the last two arguments. -/
@[simp, grind =] theorem courantBracket_self_right (x y : A) : courantBracket x y y = 0 := by
  rw [courantBracket_def, nsCurl_self_left, nsBracket_self_right, add_zero,
    nsCurl_swap_left x y y]; abel
@[simp, grind =] theorem courantBracket_self_outer (x y : A) : courantBracket x y x = 0 := by
  rw [courantBracket_def, nsCurl_self_left, nsBracket_self_outer, add_zero,
    nsCurl_swap_left x y x]; abel

theorem courantBracket_swap_left (x y z : A) :
    courantBracket x y z = -courantBracket y x z := by
  have h := courantBracket_self_left (x + y) z
  rw [add_courantBracket, courantBracket_add_mid, courantBracket_add_mid,
    courantBracket_self_left, courantBracket_self_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h
theorem courantBracket_swap_right (x y z : A) :
    courantBracket x y z = -courantBracket x z y := by
  have h := courantBracket_self_right x (y + z)
  rw [courantBracket_add_mid, courantBracket_add_right, courantBracket_add_right,
    courantBracket_self_right, courantBracket_self_right, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h
theorem courantBracket_swap_outer (x y z : A) :
    courantBracket x y z = -courantBracket z y x := by
  rw [courantBracket_swap_right, courantBracket_swap_left x z y,
    courantBracket_swap_right z x y, neg_neg]
theorem courantBracket_cycle (x y z : A) : courantBracket x y z = courantBracket y z x := by
  rw [courantBracket_swap_left, courantBracket_swap_right y x z, neg_neg]

/-- Restated second NS-3-Lie identity in terms of `courantBracket`. -/
theorem ns_lie_two_courant (x₁ x₂ x₃ x₄ x₅ : A) :
    nsCurl x₁ x₂ (nsCurl x₃ x₄ x₅) =
      nsCurl x₃ x₄ (nsCurl x₁ x₂ x₅) + nsCurl (courantBracket x₁ x₂ x₃) x₄ x₅ +
        nsCurl x₃ (courantBracket x₁ x₂ x₄) x₅ :=
  ns_lie_two x₁ x₂ x₃ x₄ x₅

/-- Restated third NS-3-Lie identity in terms of `courantBracket`. -/
theorem ns_lie_three_courant (x₁ x₂ x₃ x₄ x₅ : A) :
    nsCurl (courantBracket x₁ x₂ x₃) x₄ x₅ =
      nsCurl x₁ x₂ (nsCurl x₃ x₄ x₅) + nsCurl x₂ x₃ (nsCurl x₁ x₄ x₅) +
        nsCurl x₃ x₁ (nsCurl x₂ x₄ x₅) :=
  ns_lie_three x₁ x₂ x₃ x₄ x₅

/-- Restated fourth NS-3-Lie identity in terms of `courantBracket`. -/
theorem ns_lie_four_courant (x₁ x₂ x₃ x₄ x₅ : A) :
    nsBracket x₁ x₂ (courantBracket x₃ x₄ x₅) =
      (nsBracket x₃ x₄ (courantBracket x₁ x₂ x₅) + nsBracket x₄ x₅ (courantBracket x₁ x₂ x₃) +
        nsBracket x₅ x₃ (courantBracket x₁ x₂ x₄)) - nsCurl x₁ x₂ (nsBracket x₃ x₄ x₅) +
        (nsCurl x₃ x₄ (nsBracket x₁ x₂ x₅) + nsCurl x₄ x₅ (nsBracket x₁ x₂ x₃) +
          nsCurl x₅ x₃ (nsBracket x₁ x₂ x₄)) :=
  ns_lie_four x₁ x₂ x₃ x₄ x₅

instance instNSThreeLieAlgebraInt : NSThreeLieAlgebra ℤ A where
  smul_nsCurl := zsmul_nsCurl
  nsCurl_smul_right := nsCurl_zsmul_right
  smul_nsBracket := zsmul_nsBracket

end RingAPI

section OfSkew

private lemma eq_zero_of_eq_neg_of_invertible_two (R : Type u) {M : Type v}
    [CommRing R] [AddCommGroup M] [Module R M] [Invertible (2 : R)] {x : M} (h : x = -x) :
    x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  calc
    x = (1 : R) • x := (one_smul R x).symm
    _ = (⅟(2 : R) * (2 : R)) • x := by rw [invOf_mul_self]
    _ = ⅟(2 : R) • ((2 : R) • x) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

/-- Construct an `NSThreeLieRing` over a ring `R` in which `2` is invertible directly from the
skew-symmetry identities `{x, y, z} = -{y, x, z}`, `[x, y, z] = -{y, x, z}`, and
`[x, y, z] = -{x, z, y}` without separate diagonal-vanishing hypotheses. -/
@[expose, instance_reducible]
def ofSkew (R : Type u) {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
    [Invertible (2 : R)] (nsCurl nsBracket : A → A → A → A)
    (add_nsCurl : ∀ x₁ x₂ y z : A, nsCurl (x₁ + x₂) y z = nsCurl x₁ y z + nsCurl x₂ y z)
    (nsCurl_add_mid : ∀ x y₁ y₂ z : A, nsCurl x (y₁ + y₂) z = nsCurl x y₁ z + nsCurl x y₂ z)
    (nsCurl_add_right : ∀ x y z₁ z₂ : A, nsCurl x y (z₁ + z₂) = nsCurl x y z₁ + nsCurl x y z₂)
    (add_nsBracket : ∀ x₁ x₂ y z : A,
      nsBracket (x₁ + x₂) y z = nsBracket x₁ y z + nsBracket x₂ y z)
    (nsBracket_add_mid : ∀ x y₁ y₂ z : A,
      nsBracket x (y₁ + y₂) z = nsBracket x y₁ z + nsBracket x y₂ z)
    (nsBracket_add_right : ∀ x y z₁ z₂ : A,
      nsBracket x y (z₁ + z₂) = nsBracket x y z₁ + nsBracket x y z₂)
    (nsCurl_swap : ∀ x y z : A, nsCurl x y z = -nsCurl y x z)
    (nsBracket_swap_left : ∀ x y z : A, nsBracket x y z = -nsBracket y x z)
    (nsBracket_swap_right : ∀ x y z : A, nsBracket x y z = -nsBracket x z y)
    (ns_lie_two : ∀ x₁ x₂ x₃ x₄ x₅ : A,
      nsCurl x₁ x₂ (nsCurl x₃ x₄ x₅) =
        nsCurl x₃ x₄ (nsCurl x₁ x₂ x₅) +
          nsCurl
            (nsCurl x₁ x₂ x₃ + nsCurl x₂ x₃ x₁ + nsCurl x₃ x₁ x₂ + nsBracket x₁ x₂ x₃) x₄ x₅ +
          nsCurl x₃
            (nsCurl x₁ x₂ x₄ + nsCurl x₂ x₄ x₁ + nsCurl x₄ x₁ x₂ + nsBracket x₁ x₂ x₄) x₅)
    (ns_lie_three : ∀ x₁ x₂ x₃ x₄ x₅ : A,
      nsCurl (nsCurl x₁ x₂ x₃ + nsCurl x₂ x₃ x₁ + nsCurl x₃ x₁ x₂ + nsBracket x₁ x₂ x₃) x₄ x₅ =
        nsCurl x₁ x₂ (nsCurl x₃ x₄ x₅) + nsCurl x₂ x₃ (nsCurl x₁ x₄ x₅) +
          nsCurl x₃ x₁ (nsCurl x₂ x₄ x₅))
    (ns_lie_four : ∀ x₁ x₂ x₃ x₄ x₅ : A,
      nsBracket x₁ x₂ (nsCurl x₃ x₄ x₅ + nsCurl x₄ x₅ x₃ + nsCurl x₅ x₃ x₄ + nsBracket x₃ x₄ x₅) =
        (nsBracket x₃ x₄
            (nsCurl x₁ x₂ x₅ + nsCurl x₂ x₅ x₁ + nsCurl x₅ x₁ x₂ + nsBracket x₁ x₂ x₅) +
          nsBracket x₄ x₅
            (nsCurl x₁ x₂ x₃ + nsCurl x₂ x₃ x₁ + nsCurl x₃ x₁ x₂ + nsBracket x₁ x₂ x₃) +
          nsBracket x₅ x₃
            (nsCurl x₁ x₂ x₄ + nsCurl x₂ x₄ x₁ + nsCurl x₄ x₁ x₂ + nsBracket x₁ x₂ x₄)) -
          nsCurl x₁ x₂ (nsBracket x₃ x₄ x₅) +
          (nsCurl x₃ x₄ (nsBracket x₁ x₂ x₅) + nsCurl x₄ x₅ (nsBracket x₁ x₂ x₃) +
            nsCurl x₅ x₃ (nsBracket x₁ x₂ x₄))) :
    NSThreeLieRing A where
  toAddCommGroup := inferInstance
  nsCurl := nsCurl
  nsBracket := nsBracket
  add_nsCurl := add_nsCurl
  nsCurl_add_mid := nsCurl_add_mid
  nsCurl_add_right := nsCurl_add_right
  add_nsBracket := add_nsBracket
  nsBracket_add_mid := nsBracket_add_mid
  nsBracket_add_right := nsBracket_add_right
  nsCurl_self_left x z := by
    exact eq_zero_of_eq_neg_of_invertible_two R (nsCurl_swap x x z)
  nsBracket_self_left x z := by
    exact eq_zero_of_eq_neg_of_invertible_two R (nsBracket_swap_left x x z)
  nsBracket_self_right x y := by
    exact eq_zero_of_eq_neg_of_invertible_two R (nsBracket_swap_right x y y)
  ns_lie_two := ns_lie_two
  ns_lie_three := ns_lie_three
  ns_lie_four := ns_lie_four

end OfSkew

end NSThreeLieRing

namespace NSThreeLieAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [NSThreeLieRing A] [NSThreeLieAlgebra R A]

@[simp, grind =] theorem smul_nsCurl_apply (r : R) (x y z : A) :
    NSThreeLieRing.nsCurl (r • x) y z = r • NSThreeLieRing.nsCurl x y z :=
  NSThreeLieAlgebra.smul_nsCurl r x y z

@[simp, grind =] theorem nsCurl_smul_mid (r : R) (x y z : A) :
    NSThreeLieRing.nsCurl x (r • y) z = r • NSThreeLieRing.nsCurl x y z := by
  rw [NSThreeLieRing.nsCurl_swap_left, smul_nsCurl_apply, ← smul_neg,
    ← NSThreeLieRing.nsCurl_swap_left]

@[simp, grind =] theorem nsCurl_smul_right_apply (r : R) (x y z : A) :
    NSThreeLieRing.nsCurl x y (r • z) = r • NSThreeLieRing.nsCurl x y z :=
  NSThreeLieAlgebra.nsCurl_smul_right r x y z

@[simp, grind =] theorem smul_nsBracket_apply (r : R) (x y z : A) :
    NSThreeLieRing.nsBracket (r • x) y z = r • NSThreeLieRing.nsBracket x y z :=
  NSThreeLieAlgebra.smul_nsBracket r x y z

@[simp, grind =] theorem nsBracket_smul_mid (r : R) (x y z : A) :
    NSThreeLieRing.nsBracket x (r • y) z = r • NSThreeLieRing.nsBracket x y z := by
  rw [NSThreeLieRing.nsBracket_swap_left, smul_nsBracket_apply, ← smul_neg,
    ← NSThreeLieRing.nsBracket_swap_left]

@[simp, grind =] theorem nsBracket_smul_right (r : R) (x y z : A) :
    NSThreeLieRing.nsBracket x y (r • z) = r • NSThreeLieRing.nsBracket x y z := by
  rw [← NSThreeLieRing.nsBracket_cycle (r • z) x y, smul_nsBracket_apply,
    ← NSThreeLieRing.nsBracket_cycle z x y]

@[simp, grind =] theorem smul_courantBracket (r : R) (x y z : A) :
    NSThreeLieRing.courantBracket (r • x) y z = r • NSThreeLieRing.courantBracket x y z := by
  simp [NSThreeLieRing.courantBracket_def, smul_add]

@[simp, grind =] theorem courantBracket_smul_mid (r : R) (x y z : A) :
    NSThreeLieRing.courantBracket x (r • y) z = r • NSThreeLieRing.courantBracket x y z := by
  simp [NSThreeLieRing.courantBracket_def, smul_add]

@[simp, grind =] theorem courantBracket_smul_right (r : R) (x y z : A) :
    NSThreeLieRing.courantBracket x y (r • z) = r • NSThreeLieRing.courantBracket x y z := by
  simp [NSThreeLieRing.courantBracket_def, smul_add]

end NSThreeLieAlgebra

/-! ### Remark L827–832: Specializations to 3-Lie Algebras and 3-Pre-Lie Algebras -/

/-- A 3-pre-Lie ring is an additive commutative group `A` equipped with a tri-additive ternary
operation `preBracket` alternating in its first two arguments and satisfying the two five-variable
3-pre-Lie identities relative to `[x, y, z]_C = {x, y, z} + {y, z, x} + {z, x, y}`. -/
class ThreePreLieRing (A : Type v) extends AddCommGroup A where
  /-- Ternary product `{x, y, z}` of a 3-pre-Lie ring. -/
  preBracket : A → A → A → A
  /-- Additivity of `preBracket` in the first argument. -/
  add_preBracket : ∀ x₁ x₂ y z : A,
    preBracket (x₁ + x₂) y z = preBracket x₁ y z + preBracket x₂ y z
  /-- Additivity of `preBracket` in the second argument. -/
  preBracket_add_mid : ∀ x y₁ y₂ z : A,
    preBracket x (y₁ + y₂) z = preBracket x y₁ z + preBracket x y₂ z
  /-- Additivity of `preBracket` in the third argument. -/
  preBracket_add_right : ∀ x y z₁ z₂ : A,
    preBracket x y (z₁ + z₂) = preBracket x y z₁ + preBracket x y z₂
  /-- Characteristic-free alternating axiom `{x, x, z} = 0` in the first two arguments. -/
  preBracket_self_left : ∀ x z : A, preBracket x x z = 0
  /-- First five-variable 3-pre-Lie identity. -/
  pre_lie_two : ∀ x₁ x₂ x₃ x₄ x₅ : A,
    preBracket x₁ x₂ (preBracket x₃ x₄ x₅) =
      preBracket x₃ x₄ (preBracket x₁ x₂ x₅) +
        preBracket (preBracket x₁ x₂ x₃ + preBracket x₂ x₃ x₁ + preBracket x₃ x₁ x₂) x₄ x₅ +
        preBracket x₃ (preBracket x₁ x₂ x₄ + preBracket x₂ x₄ x₁ + preBracket x₄ x₁ x₂) x₅
  /-- Second five-variable 3-pre-Lie identity. -/
  pre_lie_three : ∀ x₁ x₂ x₃ x₄ x₅ : A,
    preBracket (preBracket x₁ x₂ x₃ + preBracket x₂ x₃ x₁ + preBracket x₃ x₁ x₂) x₄ x₅ =
      preBracket x₁ x₂ (preBracket x₃ x₄ x₅) +
        preBracket x₂ x₃ (preBracket x₁ x₄ x₅) +
        preBracket x₃ x₁ (preBracket x₂ x₄ x₅)

/-- A 3-pre-Lie algebra over a commutative ring `R` is a 3-pre-Lie ring carrying an `R`-module
structure such that `preBracket` is `R`-trilinear. -/
class ThreePreLieAlgebra (R : Type u) (A : Type v) [CommRing R] [ThreePreLieRing A]
    extends Module R A where
  /-- Scalar compatibility of `preBracket` in the first argument. -/
  smul_preBracket : ∀ (r : R) (x y z : A),
    ThreePreLieRing.preBracket (r • x) y z = r • ThreePreLieRing.preBracket x y z
  /-- Scalar compatibility of `preBracket` in the third argument. -/
  preBracket_smul_right : ∀ (r : R) (x y z : A),
    ThreePreLieRing.preBracket x y (r • z) = r • ThreePreLieRing.preBracket x y z

namespace ThreePreLieRing

variable {A : Type v} [ThreePreLieRing A]

attribute [simp, grind =] preBracket_self_left

@[simp, grind =] theorem zero_preBracket (y z : A) : preBracket (0 : A) y z = 0 :=
  (AddMonoidHom.mk' (fun x ↦ preBracket x y z) fun x₁ x₂ ↦ add_preBracket x₁ x₂ y z).map_zero
@[simp, grind =] theorem preBracket_zero_mid (x z : A) : preBracket x (0 : A) z = 0 :=
  (AddMonoidHom.mk' (fun y ↦ preBracket x y z) fun y₁ y₂ ↦ preBracket_add_mid x y₁ y₂ z).map_zero
@[simp, grind =] theorem preBracket_zero_right (x y : A) : preBracket x y (0 : A) = 0 :=
  (AddMonoidHom.mk' (fun z ↦ preBracket x y z)
    fun z₁ z₂ ↦ preBracket_add_right x y z₁ z₂).map_zero

theorem preBracket_swap_left (x y z : A) : preBracket x y z = -preBracket y x z := by
  have h := preBracket_self_left (x + y) z
  rw [add_preBracket, preBracket_add_mid, preBracket_add_mid,
    preBracket_self_left, preBracket_self_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

end ThreePreLieRing

namespace ThreePreLieAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [ThreePreLieRing A] [ThreePreLieAlgebra R A]

@[simp, grind =] theorem smul_preBracket_apply (r : R) (x y z : A) :
    ThreePreLieRing.preBracket (r • x) y z = r • ThreePreLieRing.preBracket x y z :=
  ThreePreLieAlgebra.smul_preBracket r x y z

@[simp, grind =] theorem preBracket_smul_mid (r : R) (x y z : A) :
    ThreePreLieRing.preBracket x (r • y) z = r • ThreePreLieRing.preBracket x y z := by
  rw [ThreePreLieRing.preBracket_swap_left, smul_preBracket_apply, ← smul_neg,
    ← ThreePreLieRing.preBracket_swap_left]

@[simp, grind =] theorem preBracket_smul_right_apply (r : R) (x y z : A) :
    ThreePreLieRing.preBracket x y (r • z) = r • ThreePreLieRing.preBracket x y z :=
  ThreePreLieAlgebra.preBracket_smul_right r x y z

end ThreePreLieAlgebra

/-- Every 3-Lie ring gives an NS-3-Lie ring with `nsCurl = 0` and `nsBracket = ⦃·, ·, ·⦄`. -/
@[expose, instance_reducible]
def NSThreeLieRing.ofThreeLie (L : Type v) [ThreeLie.Ring L] : NSThreeLieRing L where
  toAddCommGroup := inferInstance
  nsCurl _ _ _ := 0
  nsBracket := ThreeLie.Ring.bracket
  add_nsCurl _ _ _ _ := (zero_add 0).symm
  nsCurl_add_mid _ _ _ _ := (zero_add 0).symm
  nsCurl_add_right _ _ _ _ := (zero_add 0).symm
  add_nsBracket := ThreeLie.Ring.add_bracket
  nsBracket_add_mid := ThreeLie.Ring.bracket_add_mid
  nsBracket_add_right := ThreeLie.Ring.bracket_add_right
  nsCurl_self_left _ _ := rfl
  nsBracket_self_left := ThreeLie.Ring.bracket_self_left
  nsBracket_self_right := ThreeLie.Ring.bracket_self_right
  ns_lie_two _ _ _ _ _ := by simp
  ns_lie_three _ _ _ _ _ := by simp
  ns_lie_four x₁ x₂ x₃ x₄ x₅ := by
    simp only [zero_add, sub_zero, add_zero]
    rw [ThreeLie.Ring.fundamental_identity x₁ x₂ x₃ x₄ x₅,
      ThreeLie.Ring.bracket_cycle ⦃x₁, x₂, x₃⦄ x₄ x₅,
      ← ThreeLie.Ring.bracket_cycle x₅ x₃ ⦃x₁, x₂, x₄⦄]
    abel

/-- Every 3-Lie `R`-algebra gives an NS-3-Lie `R`-algebra with `nsCurl = 0`. -/
@[expose, instance_reducible]
def NSThreeLieAlgebra.ofThreeLie (R : Type u) (L : Type v) [CommRing R] [ThreeLie.Ring L]
    [ThreeLie.Algebra R L] :
    @NSThreeLieAlgebra R L _ (NSThreeLieRing.ofThreeLie L) :=
  let _ : NSThreeLieRing L := NSThreeLieRing.ofThreeLie L
  { toModule := inferInstance
    smul_nsCurl := fun r _ _ _ ↦ (smul_zero r).symm
    nsCurl_smul_right := fun r _ _ _ ↦ (smul_zero r).symm
    smul_nsBracket := ThreeLie.Algebra.smul_bracket }

/-- Conversely, in any NS-3-Lie ring whose first operation `nsCurl` vanishes identically,
`nsBracket` satisfies Filippov's 3-Lie fundamental identity. -/
theorem NSThreeLieRing.nsBracket_fundamental_identity_of_nsCurl_eq_zero {A : Type v}
    [NSThreeLieRing A] (h : ∀ x y z : A, NSThreeLieRing.nsCurl x y z = 0) (x₁ x₂ x₃ x₄ x₅ : A) :
    NSThreeLieRing.nsBracket x₁ x₂ (NSThreeLieRing.nsBracket x₃ x₄ x₅) =
      NSThreeLieRing.nsBracket (NSThreeLieRing.nsBracket x₁ x₂ x₃) x₄ x₅ +
        NSThreeLieRing.nsBracket x₃ (NSThreeLieRing.nsBracket x₁ x₂ x₄) x₅ +
        NSThreeLieRing.nsBracket x₃ x₄ (NSThreeLieRing.nsBracket x₁ x₂ x₅) := by
  have h4 := NSThreeLieRing.ns_lie_four x₁ x₂ x₃ x₄ x₅
  simp only [h, zero_add, sub_zero, add_zero] at h4
  rw [h4, NSThreeLieRing.nsBracket_cycle (NSThreeLieRing.nsBracket x₁ x₂ x₃) x₄ x₅,
    ← NSThreeLieRing.nsBracket_cycle x₅ x₃ (NSThreeLieRing.nsBracket x₁ x₂ x₄)]
  abel

/-- Packaging an NS-3-Lie ring with `nsCurl = 0` as a `ThreeLie.Ring`. -/
@[expose, instance_reducible]
def NSThreeLieRing.toThreeLieRingOfNsCurlEqZero {A : Type v} [NSThreeLieRing A]
    (h : ∀ x y z : A, NSThreeLieRing.nsCurl x y z = 0) : ThreeLie.Ring A where
  toAddCommGroup := inferInstance
  bracket := NSThreeLieRing.nsBracket
  add_bracket := NSThreeLieRing.add_nsBracket
  bracket_add_mid := NSThreeLieRing.nsBracket_add_mid
  bracket_add_right := NSThreeLieRing.nsBracket_add_right
  bracket_self_left := NSThreeLieRing.nsBracket_self_left
  bracket_self_right := NSThreeLieRing.nsBracket_self_right
  fundamental_identity := NSThreeLieRing.nsBracket_fundamental_identity_of_nsCurl_eq_zero h

/-- Packaging an NS-3-Lie `R`-algebra with `nsCurl = 0` as a `ThreeLie.Algebra R A`. -/
@[expose, instance_reducible]
def NSThreeLieAlgebra.toThreeLieAlgebraOfNsCurlEqZero (R : Type u) {A : Type v} [CommRing R]
    [NSThreeLieRing A] [NSThreeLieAlgebra R A]
    (h : ∀ x y z : A, NSThreeLieRing.nsCurl x y z = 0) :
    @ThreeLie.Algebra R A _ (NSThreeLieRing.toThreeLieRingOfNsCurlEqZero h) :=
  let _ : ThreeLie.Ring A := NSThreeLieRing.toThreeLieRingOfNsCurlEqZero h
  { toModule := inferInstance, smul_bracket := NSThreeLieAlgebra.smul_nsBracket }

/-- Every 3-pre-Lie ring gives an NS-3-Lie ring with `nsBracket = 0`. -/
@[expose, instance_reducible]
def NSThreeLieRing.ofThreePreLie (A : Type v) [ThreePreLieRing A] : NSThreeLieRing A where
  toAddCommGroup := inferInstance
  nsCurl := ThreePreLieRing.preBracket
  nsBracket _ _ _ := 0
  add_nsCurl := ThreePreLieRing.add_preBracket
  nsCurl_add_mid := ThreePreLieRing.preBracket_add_mid
  nsCurl_add_right := ThreePreLieRing.preBracket_add_right
  add_nsBracket _ _ _ _ := (zero_add 0).symm
  nsBracket_add_mid _ _ _ _ := (zero_add 0).symm
  nsBracket_add_right _ _ _ _ := (zero_add 0).symm
  nsCurl_self_left := ThreePreLieRing.preBracket_self_left
  nsBracket_self_left _ _ := rfl
  nsBracket_self_right _ _ := rfl
  ns_lie_two x₁ x₂ x₃ x₄ x₅ := by
    simpa only [add_zero] using ThreePreLieRing.pre_lie_two x₁ x₂ x₃ x₄ x₅
  ns_lie_three x₁ x₂ x₃ x₄ x₅ := by
    simpa only [add_zero] using ThreePreLieRing.pre_lie_three x₁ x₂ x₃ x₄ x₅
  ns_lie_four _ _ _ _ _ := by simp

/-- Every 3-pre-Lie `R`-algebra gives an NS-3-Lie `R`-algebra with `nsBracket = 0`. -/
@[expose, instance_reducible]
def NSThreeLieAlgebra.ofThreePreLie (R : Type u) (A : Type v) [CommRing R] [ThreePreLieRing A]
    [ThreePreLieAlgebra R A] :
    @NSThreeLieAlgebra R A _ (NSThreeLieRing.ofThreePreLie A) :=
  let _ : NSThreeLieRing A := NSThreeLieRing.ofThreePreLie A
  { toModule := inferInstance
    smul_nsCurl := ThreePreLieAlgebra.smul_preBracket
    nsCurl_smul_right := ThreePreLieAlgebra.preBracket_smul_right
    smul_nsBracket := fun r _ _ _ ↦ (smul_zero r).symm }

/-- Conversely, any NS-3-Lie ring with `nsBracket = 0` is a 3-pre-Lie ring under `nsCurl`. -/
@[expose, instance_reducible]
def ThreePreLieRing.ofNSThreeLie {A : Type v} [NSThreeLieRing A]
    (h : ∀ x y z : A, NSThreeLieRing.nsBracket x y z = 0) : ThreePreLieRing A where
  toAddCommGroup := inferInstance
  preBracket := NSThreeLieRing.nsCurl
  add_preBracket := NSThreeLieRing.add_nsCurl
  preBracket_add_mid := NSThreeLieRing.nsCurl_add_mid
  preBracket_add_right := NSThreeLieRing.nsCurl_add_right
  preBracket_self_left := NSThreeLieRing.nsCurl_self_left
  pre_lie_two x₁ x₂ x₃ x₄ x₅ := by
    simpa only [h, add_zero] using NSThreeLieRing.ns_lie_two x₁ x₂ x₃ x₄ x₅
  pre_lie_three x₁ x₂ x₃ x₄ x₅ := by
    simpa only [h, add_zero] using NSThreeLieRing.ns_lie_three x₁ x₂ x₃ x₄ x₅

/-- Conversely, any NS-3-Lie `R`-algebra with `nsBracket = 0` is a 3-pre-Lie `R`-algebra. -/
@[expose, instance_reducible]
def ThreePreLieAlgebra.ofNSThreeLie (R : Type u) {A : Type v} [CommRing R] [NSThreeLieRing A]
    [NSThreeLieAlgebra R A] (h : ∀ x y z : A, NSThreeLieRing.nsBracket x y z = 0) :
    @ThreePreLieAlgebra R A _ (ThreePreLieRing.ofNSThreeLie h) :=
  let _ : ThreePreLieRing A := ThreePreLieRing.ofNSThreeLie h
  { toModule := inferInstance
    smul_preBracket := NSThreeLieAlgebra.smul_nsCurl
    preBracket_smul_right := NSThreeLieAlgebra.nsCurl_smul_right }

/-! ### Theorem L834–867: Sub-Adjacent 3-Lie Algebra `A^c` and Representation `(A; L)` -/

/-- Single-field wrapper equipping an NS-3-Lie algebra `A` with its sub-adjacent 3-Lie algebra
structure `A^c = (A, ⟦·, ·, ·⟧)` defined by `NSThreeLieRing.courantBracket`. -/
structure SubAdjacentThreeLie (A : Type v) where
  /-- Underlying element of `A`. -/
  val : A

namespace SubAdjacentThreeLie

@[ext] theorem ext {A : Type v} {x y : SubAdjacentThreeLie A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem val_injective {A : Type v} : Function.Injective (val : SubAdjacentThreeLie A → A) :=
  fun _ _ h ↦ ext h

section ModuleStructure

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

instance instZero : Zero (SubAdjacentThreeLie A) := ⟨⟨0⟩⟩
instance instAdd : Add (SubAdjacentThreeLie A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (SubAdjacentThreeLie A) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (SubAdjacentThreeLie A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (SubAdjacentThreeLie A) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (SubAdjacentThreeLie A) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (SubAdjacentThreeLie A) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (SubAdjacentThreeLie A) := ⟨0⟩

@[simp] theorem zero_val : (0 : SubAdjacentThreeLie A).val = 0 := by rfl
@[simp] theorem add_val (x y : SubAdjacentThreeLie A) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : SubAdjacentThreeLie A) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : SubAdjacentThreeLie A) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : R) (x : SubAdjacentThreeLie A) : (r • x).val = r • x.val := by rfl

instance instAddCommGroup : AddCommGroup (SubAdjacentThreeLie A) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (SubAdjacentThreeLie A) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence identifying `SubAdjacentThreeLie A` with `A`. -/
def toModule : SubAdjacentThreeLie A ≃ₗ[R] A where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toModule_apply (x : SubAdjacentThreeLie A) :
    (toModule (R := R) x) = x.val := by rfl

@[simp, grind =] theorem toModule_symm_val (a : A) :
    ((toModule (R := R)).symm a : SubAdjacentThreeLie A).val = a := by rfl

end ModuleStructure

section ThreeLieStructure

variable {R : Type u} {A : Type v} [CommRing R] [NSThreeLieRing A]

/-- Sub-adjacent 3-Lie ring structure on `SubAdjacentThreeLie A` with ternary bracket
`NSThreeLieRing.courantBracket`. -/
instance instThreeLieRing : ThreeLie.Ring (SubAdjacentThreeLie A) where
  toAddCommGroup := inferInstance
  bracket x y z := ⟨NSThreeLieRing.courantBracket x.val y.val z.val⟩
  add_bracket x₁ x₂ y z := ext <| NSThreeLieRing.add_courantBracket x₁.val x₂.val y.val z.val
  bracket_add_mid x y₁ y₂ z :=
    ext <| NSThreeLieRing.courantBracket_add_mid x.val y₁.val y₂.val z.val
  bracket_add_right x y z₁ z₂ :=
    ext <| NSThreeLieRing.courantBracket_add_right x.val y.val z₁.val z₂.val
  bracket_self_left x z := ext <| NSThreeLieRing.courantBracket_self_left x.val z.val
  bracket_self_right x y := ext <| NSThreeLieRing.courantBracket_self_right x.val y.val
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := ext <| by
    rcases x₁ with ⟨a₁⟩; rcases x₂ with ⟨a₂⟩; rcases x₃ with ⟨a₃⟩
    rcases x₄ with ⟨a₄⟩; rcases x₅ with ⟨a₅⟩
    let c₃₄₅ := NSThreeLieRing.courantBracket a₃ a₄ a₅
    let c₁₂₃ := NSThreeLieRing.courantBracket a₁ a₂ a₃
    let c₁₂₄ := NSThreeLieRing.courantBracket a₁ a₂ a₄
    let c₁₂₅ := NSThreeLieRing.courantBracket a₁ a₂ a₅
    have h_t1 : NSThreeLieRing.courantBracket a₁ a₂ c₃₄₅ =
        NSThreeLieRing.nsCurl a₁ a₂ (NSThreeLieRing.nsCurl a₃ a₄ a₅) +
          NSThreeLieRing.nsCurl a₁ a₂ (NSThreeLieRing.nsCurl a₄ a₅ a₃) +
          NSThreeLieRing.nsCurl a₁ a₂ (NSThreeLieRing.nsCurl a₅ a₃ a₄) +
          NSThreeLieRing.nsCurl a₁ a₂ (NSThreeLieRing.nsBracket a₃ a₄ a₅) +
          (NSThreeLieRing.nsCurl a₃ a₄ (NSThreeLieRing.nsCurl a₂ a₅ a₁) +
            NSThreeLieRing.nsCurl a₄ a₅ (NSThreeLieRing.nsCurl a₂ a₃ a₁) +
            NSThreeLieRing.nsCurl a₅ a₃ (NSThreeLieRing.nsCurl a₂ a₄ a₁)) +
          (NSThreeLieRing.nsCurl a₃ a₄ (NSThreeLieRing.nsCurl a₅ a₁ a₂) +
            NSThreeLieRing.nsCurl a₄ a₅ (NSThreeLieRing.nsCurl a₃ a₁ a₂) +
            NSThreeLieRing.nsCurl a₅ a₃ (NSThreeLieRing.nsCurl a₄ a₁ a₂)) +
          NSThreeLieRing.nsBracket a₁ a₂ c₃₄₅ := by
      rw [NSThreeLieRing.courantBracket_def a₁ a₂ c₃₄₅,
        NSThreeLieRing.nsCurl_swap_left a₂ c₃₄₅ a₁,
        NSThreeLieRing.ns_lie_three_courant a₃ a₄ a₅ a₂ a₁,
        NSThreeLieRing.ns_lie_three_courant a₃ a₄ a₅ a₁ a₂,
        NSThreeLieRing.nsCurl_swap_left a₅ a₂ a₁,
        NSThreeLieRing.nsCurl_swap_left a₃ a₂ a₁,
        NSThreeLieRing.nsCurl_swap_left a₄ a₂ a₁]
      simp only [c₃₄₅, NSThreeLieRing.courantBracket_def a₃ a₄ a₅,
        NSThreeLieRing.nsCurl_add_right, NSThreeLieRing.nsCurl_neg_right]; abel
    have h_t2 : NSThreeLieRing.courantBracket c₁₂₃ a₄ a₅ =
        NSThreeLieRing.nsCurl c₁₂₃ a₄ a₅ +
          (NSThreeLieRing.nsCurl a₄ a₅ (NSThreeLieRing.nsCurl a₁ a₂ a₃) +
            NSThreeLieRing.nsCurl a₄ a₅ (NSThreeLieRing.nsCurl a₂ a₃ a₁) +
            NSThreeLieRing.nsCurl a₄ a₅ (NSThreeLieRing.nsCurl a₃ a₁ a₂) +
            NSThreeLieRing.nsCurl a₄ a₅ (NSThreeLieRing.nsBracket a₁ a₂ a₃)) +
          NSThreeLieRing.nsCurl a₅ c₁₂₃ a₄ + NSThreeLieRing.nsBracket a₄ a₅ c₁₂₃ := by
      rw [NSThreeLieRing.courantBracket_def c₁₂₃ a₄ a₅,
        NSThreeLieRing.nsBracket_cycle c₁₂₃ a₄ a₅]
      simp only [c₁₂₃, NSThreeLieRing.courantBracket_def a₁ a₂ a₃,
        NSThreeLieRing.nsCurl_add_right]
    have h_t3 : NSThreeLieRing.courantBracket a₃ c₁₂₄ a₅ =
        NSThreeLieRing.nsCurl a₃ c₁₂₄ a₅ + NSThreeLieRing.nsCurl c₁₂₄ a₅ a₃ +
          (NSThreeLieRing.nsCurl a₅ a₃ (NSThreeLieRing.nsCurl a₁ a₂ a₄) +
            NSThreeLieRing.nsCurl a₅ a₃ (NSThreeLieRing.nsCurl a₂ a₄ a₁) +
            NSThreeLieRing.nsCurl a₅ a₃ (NSThreeLieRing.nsCurl a₄ a₁ a₂) +
            NSThreeLieRing.nsCurl a₅ a₃ (NSThreeLieRing.nsBracket a₁ a₂ a₄)) +
          NSThreeLieRing.nsBracket a₅ a₃ c₁₂₄ := by
      rw [NSThreeLieRing.courantBracket_def a₃ c₁₂₄ a₅,
        ← NSThreeLieRing.nsBracket_cycle a₅ a₃ c₁₂₄]
      simp only [c₁₂₄, NSThreeLieRing.courantBracket_def a₁ a₂ a₄,
        NSThreeLieRing.nsCurl_add_right]
    have h_t4 : NSThreeLieRing.courantBracket a₃ a₄ c₁₂₅ =
        (NSThreeLieRing.nsCurl a₃ a₄ (NSThreeLieRing.nsCurl a₁ a₂ a₅) +
            NSThreeLieRing.nsCurl a₃ a₄ (NSThreeLieRing.nsCurl a₂ a₅ a₁) +
            NSThreeLieRing.nsCurl a₃ a₄ (NSThreeLieRing.nsCurl a₅ a₁ a₂) +
            NSThreeLieRing.nsCurl a₃ a₄ (NSThreeLieRing.nsBracket a₁ a₂ a₅)) +
          NSThreeLieRing.nsCurl a₄ c₁₂₅ a₃ + NSThreeLieRing.nsCurl c₁₂₅ a₃ a₄ +
          NSThreeLieRing.nsBracket a₃ a₄ c₁₂₅ := by
      rw [NSThreeLieRing.courantBracket_def a₃ a₄ c₁₂₅]
      simp only [c₁₂₅, NSThreeLieRing.courantBracket_def a₁ a₂ a₅,
        NSThreeLieRing.nsCurl_add_right]
    have h2_a := NSThreeLieRing.ns_lie_two_courant a₁ a₂ a₃ a₄ a₅
    have h2_b := NSThreeLieRing.ns_lie_two_courant a₁ a₂ a₄ a₅ a₃
    have h2_c := NSThreeLieRing.ns_lie_two_courant a₁ a₂ a₅ a₃ a₄
    have h4 := NSThreeLieRing.ns_lie_four_courant a₁ a₂ a₃ a₄ a₅
    change NSThreeLieRing.courantBracket a₁ a₂ c₃₄₅ =
      NSThreeLieRing.courantBracket c₁₂₃ a₄ a₅ +
        NSThreeLieRing.courantBracket a₃ c₁₂₄ a₅ +
        NSThreeLieRing.courantBracket a₃ a₄ c₁₂₅
    rw [h_t1, h_t2, h_t3, h_t4]
    dsimp only [c₃₄₅, c₁₂₃, c₁₂₄, c₁₂₅] at h4 ⊢
    rw [h2_a, h2_b, h2_c, h4]; abel

/-- Sub-adjacent 3-Lie `R`-algebra structure on `SubAdjacentThreeLie A`. -/
instance instThreeLieAlgebra [NSThreeLieAlgebra R A] :
    ThreeLie.Algebra R (SubAdjacentThreeLie A) where
  toModule := inferInstance
  smul_bracket r x y z := ext <| NSThreeLieAlgebra.smul_courantBracket r x.val y.val z.val

@[simp, grind =] theorem bracket_val (x y z : SubAdjacentThreeLie A) :
    ⦃x, y, z⦄.val = NSThreeLieRing.courantBracket x.val y.val z.val := by rfl

end ThreeLieStructure

end SubAdjacentThreeLie

/-- Left-multiplication Kasymov representation `(A; L)` of the sub-adjacent 3-Lie algebra
`SubAdjacentThreeLie A` on `A`, given by `L(x, y) z = {x, y, z}`. -/
def subAdjacentRep (R : Type u) (A : Type v) [CommRing R] [NSThreeLieRing A]
    [NSThreeLieAlgebra R A] : ThreeLie.Rep R (SubAdjacentThreeLie A) A where
  toAlt :=
    { toFun := fun v ↦
        { toFun := fun z ↦ NSThreeLieRing.nsCurl (v 0).val (v 1).val z
          map_add' := fun z₁ z₂ ↦ NSThreeLieRing.nsCurl_add_right (v 0).val (v 1).val z₁ z₂
          map_smul' := fun r z ↦
            NSThreeLieAlgebra.nsCurl_smul_right_apply r (v 0).val (v 1).val z }
      map_update_add' := by
        intro dec v i x y
        have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
        subst hdec; ext z
        fin_cases i <;> simp [NSThreeLieRing.add_nsCurl, NSThreeLieRing.nsCurl_add_mid]
      map_update_smul' := by
        intro dec v i r x
        have hdec : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
        subst hdec; ext z
        fin_cases i <;> simp
      map_eq_zero_of_eq' := fun v i j h hij ↦ LinearMap.ext fun z ↦ by
        have hv : (v i).val = (v j).val := congrArg SubAdjacentThreeLie.val h
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        interval_cases i <;> interval_cases j
        · exact absurd rfl hij
        · exact (congrArg (NSThreeLieRing.nsCurl · (v 1).val z) hv).trans
            (NSThreeLieRing.nsCurl_self_left (v 1).val z)
        · exact (congrArg (NSThreeLieRing.nsCurl (v 0).val · z) hv).trans
            (NSThreeLieRing.nsCurl_self_left (v 0).val z)
        · exact absurd rfl hij }
  lie_act' x₁ x₂ x₃ x₄ := LinearMap.ext fun x₅ ↦ by
    change NSThreeLieRing.nsCurl x₁.val x₂.val (NSThreeLieRing.nsCurl x₃.val x₄.val x₅) -
        NSThreeLieRing.nsCurl x₃.val x₄.val (NSThreeLieRing.nsCurl x₁.val x₂.val x₅) =
      NSThreeLieRing.nsCurl (NSThreeLieRing.courantBracket x₁.val x₂.val x₃.val) x₄.val x₅ +
        NSThreeLieRing.nsCurl x₃.val (NSThreeLieRing.courantBracket x₁.val x₂.val x₄.val) x₅
    rw [NSThreeLieRing.ns_lie_two_courant x₁.val x₂.val x₃.val x₄.val x₅]; abel
  act_bracket' x₁ x₂ x₃ x₄ := LinearMap.ext fun x₅ ↦
    NSThreeLieRing.ns_lie_three_courant x₁.val x₂.val x₃.val x₄.val x₅

@[simp, grind =] theorem subAdjacentRep_act_apply {R : Type u} {A : Type v} [CommRing R]
    [NSThreeLieRing A] [NSThreeLieAlgebra R A] (x y : SubAdjacentThreeLie A) (z : A) :
    (subAdjacentRep R A).act x y z = NSThreeLieRing.nsCurl x.val y.val z := by
  rw [ThreeLie.Rep.act_def]; rfl

/-! ### Theorem `` (L871–917): Induced NS-3-Lie Algebra -/

/-- Single-field wrapper equipping `V` with the NS-3-Lie algebra structure
`{u₁, u₂, u₃} = ρ(T u₁, T u₂) u₃` and `[u₁, u₂, u₃] = Φ(T u₁, T u₂, T u₃)` induced by a
`Φ`-twisted Rota-Baxter operator `T : V →ₗ[R] L`. -/
structure InducedNSThreeLie (R : Type u) (L : Type v) (V : Type w)
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    (ρ : ThreeLie.Rep R L V) (Φ : L [⋀^Fin 3]→ₗ[R] V) (T : V →ₗ[R] L) where
  /-- Underlying vector in `V`. -/
  val : V

namespace InducedNSThreeLie

section ModuleStructure

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
variable {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}

@[ext] theorem ext {x y : InducedNSThreeLie R L V ρ Φ T} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instZero : Zero (InducedNSThreeLie R L V ρ Φ T) := ⟨⟨0⟩⟩
instance instAdd : Add (InducedNSThreeLie R L V ρ Φ T) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (InducedNSThreeLie R L V ρ Φ T) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (InducedNSThreeLie R L V ρ Φ T) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (InducedNSThreeLie R L V ρ Φ T) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (InducedNSThreeLie R L V ρ Φ T) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (InducedNSThreeLie R L V ρ Φ T) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (InducedNSThreeLie R L V ρ Φ T) := ⟨0⟩

@[simp] theorem zero_val : (0 : InducedNSThreeLie R L V ρ Φ T).val = 0 := by rfl
@[simp] theorem add_val (x y : InducedNSThreeLie R L V ρ Φ T) : (x + y).val = x.val + y.val := by
  rfl
@[simp] theorem neg_val (x : InducedNSThreeLie R L V ρ Φ T) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : InducedNSThreeLie R L V ρ Φ T) : (x - y).val = x.val - y.val := by
  rfl
@[simp] theorem smul_val (r : R) (x : InducedNSThreeLie R L V ρ Φ T) :
    (r • x).val = r • x.val := by rfl

theorem val_injective : Function.Injective (val : InducedNSThreeLie R L V ρ Φ T → V) :=
  fun _ _ h ↦ ext h

instance instAddCommGroup : AddCommGroup (InducedNSThreeLie R L V ρ Φ T) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (InducedNSThreeLie R L V ρ Φ T) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear identification of `InducedNSThreeLie R L V ρ Φ T` with `V`. -/
def toModule : InducedNSThreeLie R L V ρ Φ T ≃ₗ[R] V where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toModule_apply (x : InducedNSThreeLie R L V ρ Φ T) :
    toModule x = x.val := by rfl

@[simp, grind =] theorem toModule_symm_val (u : V) :
    (toModule.symm u : InducedNSThreeLie R L V ρ Φ T).val = u := by rfl

end ModuleStructure

section NSThreeLieStructure

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
variable {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}

/-- Explicit constructor equipping `InducedNSThreeLie R L V ρ Φ T` with its induced
`NSThreeLieRing` structure for a 2-cocycle `Φ` and `Φ`-twisted Rota-Baxter operator `T`. -/
@[expose, instance_reducible]
def inducedNSThreeLieRing (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ)
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    NSThreeLieRing (InducedNSThreeLie R L V ρ Φ T) where
  toAddCommGroup := inferInstance
  nsCurl x y z := ⟨ρ.act (T x.val) (T y.val) z.val⟩
  nsBracket x y z := ⟨Φ ![T x.val, T y.val, T z.val]⟩
  add_nsCurl x₁ x₂ y z := ext <| by simp [map_add, ρ.act_add_left]
  nsCurl_add_mid x y₁ y₂ z := ext <| by simp [map_add, ρ.act_add_right]
  nsCurl_add_right x y z₁ z₂ := ext <| by simp [map_add]
  add_nsBracket x₁ x₂ y z := ext <| by
    simpa only [add_val, map_add, update_cons3_zero] using
      Φ.map_update_add ![T x₁.val, T y.val, T z.val] 0 (T x₁.val) (T x₂.val)
  nsBracket_add_mid x y₁ y₂ z := ext <| by
    simpa only [add_val, map_add, update_cons3_one] using
      Φ.map_update_add ![T x.val, T y₁.val, T z.val] 1 (T y₁.val) (T y₂.val)
  nsBracket_add_right x y z₁ z₂ := ext <| by
    simpa only [add_val, map_add, update_cons3_two] using
      Φ.map_update_add ![T x.val, T y.val, T z₁.val] 2 (T z₁.val) (T z₂.val)
  nsCurl_self_left x z := ext <| by simp
  nsBracket_self_left x z := ext <|
    Φ.map_eq_zero_of_eq ![T x.val, T x.val, T z.val] (i := 0) (j := 1) rfl (by decide)
  nsBracket_self_right x y := ext <|
    Φ.map_eq_zero_of_eq ![T x.val, T y.val, T y.val] (i := 1) (j := 2) rfl (by decide)
  ns_lie_two u₁ u₂ u₃ u₄ u₅ := ext <| by
    simp only [add_val]
    rw [← hT.map_bracket u₁.val u₂.val u₃.val, ← hT.map_bracket u₁.val u₂.val u₄.val,
      ← sub_eq_zero]
    have hrep := ρ.act_act_sub (T u₁.val) (T u₂.val) (T u₃.val) (T u₄.val) u₅.val
    have h0 := sub_eq_zero.mpr hrep
    rw [← h0]; abel
  ns_lie_three u₁ u₂ u₃ u₄ u₅ := ext <| by
    simp only [add_val]
    rw [← hT.map_bracket u₁.val u₂.val u₃.val]
    exact ρ.act_bracket_apply (T u₁.val) (T u₂.val) (T u₃.val) (T u₄.val) u₅.val
  ns_lie_four u₁ u₂ u₃ u₄ u₅ := ext <| by
    simp only [add_val, sub_val]
    rw [← hT.map_bracket u₃.val u₄.val u₅.val, ← hT.map_bracket u₁.val u₂.val u₅.val,
      ← hT.map_bracket u₁.val u₂.val u₃.val, ← hT.map_bracket u₁.val u₂.val u₄.val]
    have hcoc := (ThreeLie.isCocycle2_iff ρ Φ).mp hΦ
      (T u₁.val) (T u₂.val) (T u₃.val) (T u₄.val) (T u₅.val)
    have hc1 : Φ ![⦃T u₁.val, T u₂.val, T u₃.val⦄, T u₄.val, T u₅.val] =
        Φ ![T u₄.val, T u₅.val, ⦃T u₁.val, T u₂.val, T u₃.val⦄] :=
      alt3_cycle Φ ⦃T u₁.val, T u₂.val, T u₃.val⦄ (T u₄.val) (T u₅.val)
    have hc2 : Φ ![T u₃.val, ⦃T u₁.val, T u₂.val, T u₄.val⦄, T u₅.val] =
        Φ ![T u₅.val, T u₃.val, ⦃T u₁.val, T u₂.val, T u₄.val⦄] :=
      (alt3_cycle Φ (T u₅.val) (T u₃.val) ⦃T u₁.val, T u₂.val, T u₄.val⦄).symm
    rw [hc1, hc2] at hcoc
    apply sub_eq_zero.mp
    rw [← hcoc]
    abel

/-- Automatic `NSThreeLieRing` instance on `InducedNSThreeLie R L V ρ Φ T` under `Fact`
hypotheses. -/
instance instNSThreeLieRing [hΦ : Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    NSThreeLieRing (InducedNSThreeLie R L V ρ Φ T) :=
  inducedNSThreeLieRing hΦ.out hT.out

/-- Explicit constructor equipping `InducedNSThreeLie R L V ρ Φ T` with its induced
`NSThreeLieAlgebra R` structure. -/
@[expose, instance_reducible]
def inducedNSThreeLieAlgebra (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ)
    (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    @NSThreeLieAlgebra R (InducedNSThreeLie R L V ρ Φ T) _ (inducedNSThreeLieRing hΦ hT) :=
  let _ : NSThreeLieRing (InducedNSThreeLie R L V ρ Φ T) := inducedNSThreeLieRing hΦ hT
  { toModule := inferInstance
    smul_nsCurl := fun r x y z ↦ ext <| by
      change ρ.act (T (r • x.val)) (T y.val) z.val = r • ρ.act (T x.val) (T y.val) z.val
      simp [map_smul, ρ.act_smul_left]
    nsCurl_smul_right := fun r x y z ↦ ext <| map_smul (ρ.act (T x.val) (T y.val)) r z.val
    smul_nsBracket := fun r x y z ↦ ext <| by
      change Φ ![T (r • x.val), T y.val, T z.val] = r • Φ ![T x.val, T y.val, T z.val]
      simpa only [map_smul, update_cons3_zero] using
        Φ.map_update_smul ![T x.val, T y.val, T z.val] 0 r (T x.val) }

/-- Automatic `NSThreeLieAlgebra R` instance on `InducedNSThreeLie R L V ρ Φ T`. -/
instance instNSThreeLieAlgebra [hΦ : Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [hT : Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    NSThreeLieAlgebra R (InducedNSThreeLie R L V ρ Φ T) :=
  inducedNSThreeLieAlgebra hΦ.out hT.out

@[simp, grind =] theorem nsCurl_val [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x y z : InducedNSThreeLie R L V ρ Φ T) :
    (NSThreeLieRing.nsCurl x y z).val = ρ.act (T x.val) (T y.val) z.val := by rfl

@[simp, grind =] theorem nsBracket_val [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x y z : InducedNSThreeLie R L V ρ Φ T) :
    (NSThreeLieRing.nsBracket x y z).val = Φ ![T x.val, T y.val, T z.val] := by rfl

@[simp, grind =] theorem courantBracket_val [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x y z : InducedNSThreeLie R L V ρ Φ T) :
    (NSThreeLieRing.courantBracket x y z).val =
      ρ.act (T x.val) (T y.val) z.val + ρ.act (T y.val) (T z.val) x.val +
        ρ.act (T z.val) (T x.val) y.val + Φ ![T x.val, T y.val, T z.val] := by rfl

theorem courantBracket_val_eq_inducedBracket [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x y z : InducedNSThreeLie R L V ρ Φ T) :
    (NSThreeLieRing.courantBracket x y z).val =
      inducedBracket R L V ρ Φ T x.val y.val z.val := by
  rw [courantBracket_val, inducedBracket_def]

end NSThreeLieStructure

end InducedNSThreeLie

/-- Explicit top-level alias for `InducedNSThreeLie.inducedNSThreeLieRing`. -/
@[expose, instance_reducible]
def inducedNSThreeLieRing {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ) (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    NSThreeLieRing (InducedNSThreeLie R L V ρ Φ T) :=
  InducedNSThreeLie.inducedNSThreeLieRing hΦ hT

/-- Explicit top-level alias for `InducedNSThreeLie.inducedNSThreeLieAlgebra`. -/
@[expose, instance_reducible]
def inducedNSThreeLieAlgebra {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    (hΦ : ThreeLie.IsCocycle2 R L V ρ Φ) (hT : IsTwistedRotaBaxterOp R L V ρ Φ T) :
    @NSThreeLieAlgebra R (InducedNSThreeLie R L V ρ Φ T) _ (inducedNSThreeLieRing hΦ hT) :=
  InducedNSThreeLie.inducedNSThreeLieAlgebra hΦ hT

/-- The sub-adjacent 3-Lie algebra of the NS-3-Lie algebra induced on `V` by a `Φ`-twisted
Rota-Baxter operator `T` coincides (via the identity map on `V`) with the induced 3-Lie algebra
`InducedThreeLie R L V ρ Φ T`. -/
def subAdjacentEquivInducedThreeLie {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] :
    ThreeLie.Equiv R (SubAdjacentThreeLie (InducedNSThreeLie R L V ρ Φ T))
      (InducedThreeLie R L V ρ Φ T) where
  toLinearEquiv :=
    { toFun := fun x ↦ ⟨x.val.val⟩
      invFun := fun y ↦ ⟨⟨y.val⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_bracket' x y z := InducedThreeLie.ext <| by
    change (NSThreeLieRing.courantBracket x.val y.val z.val).val =
      (⦃(⟨x.val.val⟩ : InducedThreeLie R L V ρ Φ T), ⟨y.val.val⟩, ⟨z.val.val⟩⦄).val
    rw [InducedThreeLie.bracket_val, InducedNSThreeLie.courantBracket_val]

@[simp, grind =] theorem subAdjacentEquivInducedThreeLie_val
    {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
    {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V} {T : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    (x : SubAdjacentThreeLie (InducedNSThreeLie R L V ρ Φ T)) :
    (subAdjacentEquivInducedThreeLie x).val = x.val.val := by rfl

/-! ### Definition L920–927, Proposition L929–941, and Functoriality L943 -/

/-- An `R`-linear homomorphism of NS-3-Lie algebras preserving both `nsCurl` and `nsBracket`. -/
structure NSThreeLieHom (R : Type u) (A : Type v) (B : Type w) [CommRing R]
    [NSThreeLieRing A] [NSThreeLieAlgebra R A] [NSThreeLieRing B] [NSThreeLieAlgebra R B]
    extends A →ₗ[R] B where
  /-- Preservation of `nsCurl` (`ψ({x, y, z}) = {ψ x, ψ y, ψ z}'`). -/
  map_nsCurl' : ∀ x y z : A,
    toFun (NSThreeLieRing.nsCurl x y z) = NSThreeLieRing.nsCurl (toFun x) (toFun y) (toFun z)
  /-- Preservation of `nsBracket` (`ψ([x, y, z]) = [ψ x, ψ y, ψ z]'`). -/
  map_nsBracket' : ∀ x y z : A,
    toFun (NSThreeLieRing.nsBracket x y z) =
      NSThreeLieRing.nsBracket (toFun x) (toFun y) (toFun z)

namespace NSThreeLieHom

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [NSThreeLieRing A] [NSThreeLieAlgebra R A]
variable [NSThreeLieRing B] [NSThreeLieAlgebra R B]
variable [NSThreeLieRing C] [NSThreeLieAlgebra R C]

attribute [coe] NSThreeLieHom.toLinearMap

instance instCoeToLinearMap : CoeOut (NSThreeLieHom R A B) (A →ₗ[R] B) :=
  ⟨NSThreeLieHom.toLinearMap⟩

instance instFunLike : FunLike (NSThreeLieHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

instance instLinearMapClass : LinearMapClass (NSThreeLieHom R A B) R A B where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

theorem toFun_eq_coe (f : NSThreeLieHom R A B) : f.toFun = ⇑f := by rfl
@[simp, norm_cast] theorem coe_toLinearMap (f : NSThreeLieHom R A B) :
    ⇑(f : A →ₗ[R] B) = f := by rfl
@[simp] theorem mk_apply (f : A →ₗ[R] B) (h₁ h₂) (x : A) :
    (⟨f, h₁, h₂⟩ : NSThreeLieHom R A B) x = f x := by rfl
@[simp] theorem toLinearMap_mk (f : A →ₗ[R] B) (h₁ h₂) :
    ((⟨f, h₁, h₂⟩ : NSThreeLieHom R A B) : A →ₗ[R] B) = f := by rfl
@[simp, grind =] theorem map_nsCurl (f : NSThreeLieHom R A B) (x y z : A) :
    f (NSThreeLieRing.nsCurl x y z) = NSThreeLieRing.nsCurl (f x) (f y) (f z) :=
  f.map_nsCurl' x y z
@[simp, grind =] theorem map_nsBracket (f : NSThreeLieHom R A B) (x y z : A) :
    f (NSThreeLieRing.nsBracket x y z) = NSThreeLieRing.nsBracket (f x) (f y) (f z) :=
  f.map_nsBracket' x y z

/-- Every NS-3-Lie algebra homomorphism preserves the sub-adjacent `courantBracket`. -/
@[simp, grind =] theorem map_courantBracket (f : NSThreeLieHom R A B) (x y z : A) :
    f (NSThreeLieRing.courantBracket x y z) =
      NSThreeLieRing.courantBracket (f x) (f y) (f z) := by
  simp [NSThreeLieRing.courantBracket_def, map_add]

@[ext] theorem ext {f g : NSThreeLieHom R A B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity homomorphism of an NS-3-Lie algebra. -/
def id : NSThreeLieHom R A A :=
  ⟨LinearMap.id, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp] theorem coe_id : ⇑(id : NSThreeLieHom R A A) = _root_.id := by rfl
@[simp, grind =] theorem id_apply (x : A) : (id : NSThreeLieHom R A A) x = x := by rfl

instance instInhabited : Inhabited (NSThreeLieHom R A B) :=
  ⟨⟨0, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩

/-- Composition of NS-3-Lie algebra homomorphisms. -/
def comp (g : NSThreeLieHom R B C) (f : NSThreeLieHom R A B) : NSThreeLieHom R A C :=
  { toLinearMap := g.toLinearMap.comp f.toLinearMap
    map_nsCurl' := fun x y z ↦ by simp
    map_nsBracket' := fun x y z ↦ by simp }

@[simp] theorem coe_comp (g : NSThreeLieHom R B C) (f : NSThreeLieHom R A B) :
    ⇑(g.comp f) = g ∘ f := by rfl
@[simp, grind =] theorem comp_apply (g : NSThreeLieHom R B C) (f : NSThreeLieHom R A B) (x : A) :
    g.comp f x = g (f x) := by rfl
@[simp] theorem comp_id (f : NSThreeLieHom R A B) : f.comp id = f := by ext; rfl
@[simp] theorem id_comp (f : NSThreeLieHom R A B) : id.comp f = f := by ext; rfl

/-- Induced 3-Lie algebra homomorphism between sub-adjacent 3-Lie algebras `A^c → B^c`. -/
def toSubAdjacentHom (f : NSThreeLieHom R A B) :
    ThreeLie.Hom R (SubAdjacentThreeLie A) (SubAdjacentThreeLie B) where
  toLinearMap :=
    (SubAdjacentThreeLie.toModule (R := R)).symm.toLinearMap.comp
      (f.toLinearMap.comp (SubAdjacentThreeLie.toModule (R := R)).toLinearMap)
  map_bracket' x y z := SubAdjacentThreeLie.ext <| f.map_courantBracket x.val y.val z.val

@[simp, grind =] theorem toSubAdjacentHom_val (f : NSThreeLieHom R A B)
    (x : SubAdjacentThreeLie A) : (f.toSubAdjacentHom x).val = f x.val := by rfl

end NSThreeLieHom

/-- An `R`-linear equivalence of NS-3-Lie algebras preserving both `nsCurl` and `nsBracket`. -/
structure NSThreeLieEquiv (R : Type u) (A : Type v) (B : Type w) [CommRing R]
    [NSThreeLieRing A] [NSThreeLieAlgebra R A] [NSThreeLieRing B] [NSThreeLieAlgebra R B]
    extends A ≃ₗ[R] B where
  /-- Preservation of `nsCurl`. -/
  map_nsCurl' : ∀ x y z : A,
    toFun (NSThreeLieRing.nsCurl x y z) = NSThreeLieRing.nsCurl (toFun x) (toFun y) (toFun z)
  /-- Preservation of `nsBracket`. -/
  map_nsBracket' : ∀ x y z : A,
    toFun (NSThreeLieRing.nsBracket x y z) =
      NSThreeLieRing.nsBracket (toFun x) (toFun y) (toFun z)

namespace NSThreeLieEquiv

variable {R : Type u} {A : Type v} {B : Type w} {C : Type w₁} [CommRing R]
variable [NSThreeLieRing A] [NSThreeLieAlgebra R A]
variable [NSThreeLieRing B] [NSThreeLieAlgebra R B]
variable [NSThreeLieRing C] [NSThreeLieAlgebra R C]

/-- Underlying `NSThreeLieHom` of an `NSThreeLieEquiv`. -/
def toHom (e : NSThreeLieEquiv R A B) : NSThreeLieHom R A B :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_nsCurl', e.map_nsBracket'⟩

attribute [coe] NSThreeLieEquiv.toLinearEquiv

instance instCoeToLinearEquiv : CoeOut (NSThreeLieEquiv R A B) (A ≃ₗ[R] B) :=
  ⟨NSThreeLieEquiv.toLinearEquiv⟩

instance instEquivLike : EquivLike (NSThreeLieEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

instance instLinearEquivClass : LinearEquivClass (NSThreeLieEquiv R A B) R A B where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

@[simp, norm_cast] theorem coe_toLinearEquiv (e : NSThreeLieEquiv R A B) :
    ⇑(e : A ≃ₗ[R] B) = e := by rfl
@[simp, grind =] theorem toHom_apply (e : NSThreeLieEquiv R A B) (x : A) :
    e.toHom x = e x := by rfl
@[simp, grind =] theorem map_nsCurl (e : NSThreeLieEquiv R A B) (x y z : A) :
    e (NSThreeLieRing.nsCurl x y z) = NSThreeLieRing.nsCurl (e x) (e y) (e z) :=
  e.map_nsCurl' x y z
@[simp, grind =] theorem map_nsBracket (e : NSThreeLieEquiv R A B) (x y z : A) :
    e (NSThreeLieRing.nsBracket x y z) = NSThreeLieRing.nsBracket (e x) (e y) (e z) :=
  e.map_nsBracket' x y z
@[simp, grind =] theorem map_courantBracket (e : NSThreeLieEquiv R A B) (x y z : A) :
    e (NSThreeLieRing.courantBracket x y z) = NSThreeLieRing.courantBracket (e x) (e y) (e z) :=
  e.toHom.map_courantBracket x y z
@[ext] theorem ext {e₁ e₂ : NSThreeLieEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Identity equivalence of an NS-3-Lie algebra. -/
def refl : NSThreeLieEquiv R A A :=
  ⟨LinearEquiv.refl R A, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (x : A) : (refl : NSThreeLieEquiv R A A) x = x := by rfl

/-- Inverse of an NS-3-Lie algebra equivalence. -/
def symm (e : NSThreeLieEquiv R A B) : NSThreeLieEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_nsCurl' x y z := by
    apply e.toLinearEquiv.injective
    change e (e.toLinearEquiv.symm (NSThreeLieRing.nsCurl x y z)) =
      e (NSThreeLieRing.nsCurl (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
        (e.toLinearEquiv.symm z))
    rw [e.map_nsCurl]; simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]
  map_nsBracket' x y z := by
    apply e.toLinearEquiv.injective
    change e (e.toLinearEquiv.symm (NSThreeLieRing.nsBracket x y z)) =
      e (NSThreeLieRing.nsBracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
        (e.toLinearEquiv.symm z))
    rw [e.map_nsBracket]; simp only [← coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem symm_apply_apply (e : NSThreeLieEquiv R A B) (x : A) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : NSThreeLieEquiv R A B) (y : B) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Composition of NS-3-Lie algebra equivalences. -/
def trans (e₁ : NSThreeLieEquiv R A B) (e₂ : NSThreeLieEquiv R B C) : NSThreeLieEquiv R A C where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_nsCurl' x y z := by
    change e₂ (e₁ (NSThreeLieRing.nsCurl x y z)) =
      NSThreeLieRing.nsCurl (e₂ (e₁ x)) (e₂ (e₁ y)) (e₂ (e₁ z))
    rw [e₁.map_nsCurl, e₂.map_nsCurl]
  map_nsBracket' x y z := by
    change e₂ (e₁ (NSThreeLieRing.nsBracket x y z)) =
      NSThreeLieRing.nsBracket (e₂ (e₁ x)) (e₂ (e₁ y)) (e₂ (e₁ z))
    rw [e₁.map_nsBracket, e₂.map_nsBracket]

@[simp, grind =] theorem trans_apply (e₁ : NSThreeLieEquiv R A B) (e₂ : NSThreeLieEquiv R B C)
    (x : A) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

end NSThreeLieEquiv

section Functoriality

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [ThreeLie.Ring L] [ThreeLie.Algebra R L] [AddCommGroup V] [Module R V]
variable {ρ : ThreeLie.Rep R L V} {Φ : L [⋀^Fin 3]→ₗ[R] V}

/-- Every homomorphism `(φ, ψ)` from a `Φ`-twisted Rota-Baxter operator `T` to `T'` induces a
homomorphism `ψ` between the corresponding induced NS-3-Lie algebras on `V`. -/
def nsHomOfTwistedRBHom {T T' : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T')]
    (f : TwistedRBHom R L V ρ Φ T T') :
    NSThreeLieHom R (InducedNSThreeLie R L V ρ Φ T) (InducedNSThreeLie R L V ρ Φ T') where
  toLinearMap :=
    InducedNSThreeLie.toModule.symm.toLinearMap.comp
      (f.snd.comp InducedNSThreeLie.toModule.toLinearMap)
  map_nsCurl' u v w := InducedNSThreeLie.ext <| by
    change f.snd (ρ.act (T u.val) (T v.val) w.val) =
      ρ.act (T' (f.snd u.val)) (T' (f.snd v.val)) (f.snd w.val)
    rw [f.map_act, f.comm_op, f.comm_op]
  map_nsBracket' u v w := InducedNSThreeLie.ext <| by
    change f.snd (Φ ![T u.val, T v.val, T w.val]) =
      Φ ![T' (f.snd u.val), T' (f.snd v.val), T' (f.snd w.val)]
    rw [f.map_cocycle, f.comm_op, f.comm_op, f.comm_op]

@[simp, grind =] theorem nsHomOfTwistedRBHom_val {T T' : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T')]
    (f : TwistedRBHom R L V ρ Φ T T') (u : InducedNSThreeLie R L V ρ Φ T) :
    (nsHomOfTwistedRBHom f u).val = f.snd u.val := by rfl

/-- Functoriality on identity morphisms: any `TwistedRBHom` with `f.snd = LinearMap.id` induces
`NSThreeLieHom.id`. -/
theorem nsHomOfTwistedRBHom_id {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    {f : TwistedRBHom R L V ρ Φ T T} (hf : f.snd = LinearMap.id) :
    nsHomOfTwistedRBHom f = NSThreeLieHom.id := by ext u; simp [hf]

/-- Functoriality on explicit identity `TwistedRBHom`s `⟨ThreeLie.Hom.id, LinearMap.id, ...⟩`. -/
@[simp] theorem nsHomOfTwistedRBHom_mk_id {T : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] (h₁ h₂ h₃) :
    nsHomOfTwistedRBHom
        (⟨ThreeLie.Hom.id, LinearMap.id, h₁, h₂, h₃⟩ : TwistedRBHom R L V ρ Φ T T) =
      NSThreeLieHom.id :=
  nsHomOfTwistedRBHom_id rfl

/-- Functoriality on compositions: any composite `TwistedRBHom` with `fg.snd = g.snd.comp f.snd`
maps to `(nsHomOfTwistedRBHom g).comp (nsHomOfTwistedRBHom f)`. -/
theorem nsHomOfTwistedRBHom_comp {T₁ T₂ T₃ : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T₁)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T₂)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T₃)]
    {g : TwistedRBHom R L V ρ Φ T₂ T₃} {f : TwistedRBHom R L V ρ Φ T₁ T₂}
    {fg : TwistedRBHom R L V ρ Φ T₁ T₃} (hfg : fg.snd = g.snd.comp f.snd) :
    nsHomOfTwistedRBHom fg = (nsHomOfTwistedRBHom g).comp (nsHomOfTwistedRBHom f) := by
  ext u; simp [hfg]

/-- Functoriality on explicit composite `TwistedRBHom`s. -/
@[simp] theorem nsHomOfTwistedRBHom_mk_comp {T₁ T₂ T₃ : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T₁)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T₂)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T₃)]
    (g : TwistedRBHom R L V ρ Φ T₂ T₃) (f : TwistedRBHom R L V ρ Φ T₁ T₂) (h₁ h₂ h₃) :
    nsHomOfTwistedRBHom
        (⟨g.fst.comp f.fst, g.snd.comp f.snd, h₁, h₂, h₃⟩ : TwistedRBHom R L V ρ Φ T₁ T₃) =
      (nsHomOfTwistedRBHom g).comp (nsHomOfTwistedRBHom f) :=
  nsHomOfTwistedRBHom_comp rfl

/-- Every isomorphism `(φ, ψ)` of `Φ`-twisted Rota-Baxter operators from `T` to `T'` induces an
isomorphism between the corresponding induced NS-3-Lie algebras on `V`. -/
def nsEquivOfTwistedRBIso {T T' : V →ₗ[R] L} [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T')]
    (e : TwistedRBIso R L V ρ Φ T T') :
    NSThreeLieEquiv R (InducedNSThreeLie R L V ρ Φ T) (InducedNSThreeLie R L V ρ Φ T') where
  toLinearEquiv := InducedNSThreeLie.toModule.trans (e.snd.trans InducedNSThreeLie.toModule.symm)
  map_nsCurl' u v w := InducedNSThreeLie.ext <| by
    obtain ⟨hc, ha, _⟩ := (isTwistedRBHom_iff ρ Φ T T' e.fst.toHom e.snd.toLinearMap).mp e.isHom
    change e.snd.toLinearMap (ρ.act (T u.val) (T v.val) w.val) =
      ρ.act (T' (e.snd.toLinearMap u.val)) (T' (e.snd.toLinearMap v.val))
        (e.snd.toLinearMap w.val)
    rw [ha, hc, hc]
  map_nsBracket' u v w := InducedNSThreeLie.ext <| by
    obtain ⟨hc, _, hΦ⟩ := (isTwistedRBHom_iff ρ Φ T T' e.fst.toHom e.snd.toLinearMap).mp e.isHom
    change e.snd.toLinearMap (Φ ![T u.val, T v.val, T w.val]) =
      Φ ![T' (e.snd.toLinearMap u.val), T' (e.snd.toLinearMap v.val),
        T' (e.snd.toLinearMap w.val)]
    rw [hΦ, hc, hc, hc]

@[simp, grind =] theorem nsEquivOfTwistedRBIso_val {T T' : V →ₗ[R] L}
    [Fact (ThreeLie.IsCocycle2 R L V ρ Φ)] [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T)]
    [Fact (IsTwistedRotaBaxterOp R L V ρ Φ T')]
    (e : TwistedRBIso R L V ρ Φ T T') (u : InducedNSThreeLie R L V ρ Φ T) :
    (nsEquivOfTwistedRBIso e u).val = e.snd u.val := by rfl

end Functoriality

end Papers.arxiv_2107_13950

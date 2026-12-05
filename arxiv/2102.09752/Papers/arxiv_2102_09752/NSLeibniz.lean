module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, Shuangjian Guo, "Twisted
   relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras",
   arXiv:2102.09752v1, https://arxiv.org/abs/2102.09752. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2102_09752.TwistedRotaBaxter

/-!
# NS-Leibniz Algebras and Twisted Relative Rota–Baxter Bridges

This module formalizes Section 5 of Apurba Das and Shuangjian Guo, *Twisted relative Rota-Baxter
operators on Leibniz algebras and NS-Leibniz algebras* (`arXiv:2102.09752v1`), in Lean with standard
axioms over an arbitrary commutative ring `R` without finite-dimensionality restrictions, together
with a concrete non-degenerate intended-domain witness over `ℂ`.

## Main declarations

- `Papers.«arxiv-2102.09752».NSLeibnizRing`, `Papers.«arxiv-2102.09752».NSLeibnizAlgebra`,
  `Papers.«arxiv-2102.09752».nsStar`, `Papers.«arxiv-2102.09752».IsLeibnizDendriform`:
  NS-Leibniz rings and `R`-algebras with three bilinear operations `(▷, ◁, ⋄)`, their total product
  `x * y = x ▷ y + x ◁ y + x ⋄ y`, and specialization to Leibniz-dendriform algebras when `⋄ = 0`.
- `Papers.«arxiv-2102.09752».nsStar_leibniz`, `Papers.«arxiv-2102.09752».SubadjacentLeibniz`,
  `Papers.«arxiv-2102.09752».CompatibleNSLeibniz`: subadjacent left Leibniz algebras `(A, [·, ·]_*)`
  and compatible NS-Leibniz structures splitting a given left Leibniz algebra.
- `Papers.«arxiv-2102.09752».nijenhuisBracket_compat`,
  `Papers.«arxiv-2102.09752».NijenhuisNSLeibniz`,
  `Papers.«arxiv-2102.09752».subadjacentNijenhuisNSEquiv`: NS-Leibniz algebras induced by Nijenhuis
  operators on left Leibniz algebras and identification of their subadjacent algebra with `L_N`.
- `Papers.«arxiv-2102.09752».nsBimodule`, `Papers.«arxiv-2102.09752».nsCocycle`,
  `Papers.«arxiv-2102.09752».d2_nsCocycle`, `Papers.«arxiv-2102.09752».isTwistedRotaBaxterOp_ns_id`:
  canonical representation `(A, L_◁, R_▷)`, `2`-cocycle `H(x, y) = x ⋄ y`, and identity `H`-twisted
  relative Rota–Baxter operator on `(A, [·, ·]_*)`.
- `Papers.«arxiv-2102.09752».TwistedRotaBaxterNS`,
  `Papers.«arxiv-2102.09752».subadjacentTwistedRotaBaxterNSEquiv`: NS-Leibniz algebra structure on
  `V` induced by an `H`-twisted relative Rota–Baxter operator `K : V → L` and isomorphism of its
  subadjacent left Leibniz algebra with `(V, [·, ·]_K)`.
- `Papers.«arxiv-2102.09752».compatibleNSOfLinearEquiv`,
  `Papers.«arxiv-2102.09752».nonempty_compatibleNSLeibniz_iff`: necessary and sufficient criterion
  for compatible NS-Leibniz structures via invertible `H`-twisted relative Rota–Baxter operators.
- `Papers.«arxiv-2102.09752».cyclicShearNS_complex_benchmark`: non-degenerate witness over `ℂ` on
  `CyclicLeibniz ℂ` separating NS-Leibniz algebras from both Leibniz-dendriform algebras and Lie
  algebras.

## Source correspondence

- `main.tex`, Section 5, Definition 5.1: `NSLeibnizRing`,
  `NSLeibnizAlgebra`, `nsStar`, `IsLeibnizDendriform`.
- `main.tex`, Section 5, Proposition 5.2: `nsStar_leibniz`,
  `SubadjacentLeibniz`, `CompatibleNSLeibniz`.
- `main.tex`, Section 5, Proposition 5.3 and Eq. (5.1):
  `nijenhuisBracket_compat`, `lie_add_nijenhuisBracket_leibniz`, `NijenhuisNSLeibniz`,
  `subadjacentNijenhuisNSEquiv`.
- `main.tex`, Section 5, Proposition 5.4: `nsBimodule`,
  `nsCocycle`, `d2_nsCocycle`, `isTwistedRotaBaxterOp_ns_id`.
- `main.tex`, Section 5, Proposition 5.5 and Remark 5.6:
  `TwistedRotaBaxterNS`, `subadjacentTwistedRotaBaxterNSEquiv`.
- `main.tex`, Section 5, Proposition 5.7:
  `compatibleNSOfLinearEquiv`, `nonempty_compatibleNSLeibniz_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2102_09752

universe u v w

/-! ### Definition 5.1: NS-Leibniz rings, algebras, and Leibniz-dendriform specialization -/

/-- An NS-Leibniz ring is an additive commutative group `A` equipped with three bi-additive binary
operations `nsRight` (`x ▷ y`), `nsLeft` (`x ◁ y`), and `nsMid` (`x ⋄ y`) satisfying the four
NS-Leibniz identities with respect to `x * y = x ▷ y + x ◁ y + x ⋄ y`. -/
class NSLeibnizRing (A : Type*) extends AddCommGroup A where
  /-- Right NS-Leibniz binary operation `x ▷ y`. -/
  nsRight : A → A → A
  /-- Left NS-Leibniz binary operation `x ◁ y`. -/
  nsLeft : A → A → A
  /-- Middle NS-Leibniz binary operation `x ⋄ y`. -/
  nsMid : A → A → A
  /-- Left additivity of `nsRight`. -/
  add_nsRight (x y z : A) : nsRight (x + y) z = nsRight x z + nsRight y z
  /-- Right additivity of `nsRight`. -/
  nsRight_add (x y z : A) : nsRight x (y + z) = nsRight x y + nsRight x z
  /-- Left additivity of `nsLeft`. -/
  add_nsLeft (x y z : A) : nsLeft (x + y) z = nsLeft x z + nsLeft y z
  /-- Right additivity of `nsLeft`. -/
  nsLeft_add (x y z : A) : nsLeft x (y + z) = nsLeft x y + nsLeft x z
  /-- Left additivity of `nsMid`. -/
  add_nsMid (x y z : A) : nsMid (x + y) z = nsMid x z + nsMid y z
  /-- Right additivity of `nsMid`. -/
  nsMid_add (x y z : A) : nsMid x (y + z) = nsMid x y + nsMid x z
  /-- First NS-Leibniz identity `x ▷ (y * z) = (x ▷ y) ▷ z + y ◁ (x ▷ z)`. -/
  nsRight_star (x y z : A) :
    nsRight x (nsRight y z + nsLeft y z + nsMid y z) =
      nsRight (nsRight x y) z + nsLeft y (nsRight x z)
  /-- Second NS-Leibniz identity `x ◁ (y ▷ z) = (x ◁ y) ▷ z + y ▷ (x * z)`. -/
  nsLeft_nsRight (x y z : A) :
    nsLeft x (nsRight y z) =
      nsRight (nsLeft x y) z + nsRight y (nsRight x z + nsLeft x z + nsMid x z)
  /-- Third NS-Leibniz identity `x ◁ (y ◁ z) = (x * y) ◁ z + y ◁ (x ◁ z)`. -/
  nsLeft_nsLeft (x y z : A) :
    nsLeft x (nsLeft y z) =
      nsLeft (nsRight x y + nsLeft x y + nsMid x y) z + nsLeft y (nsLeft x z)
  /-- Fourth NS-Leibniz identity relating `nsMid` with `nsLeft`, `nsRight`, and `x * y`. -/
  nsLeft_nsMid_add (x y z : A) :
    nsLeft x (nsMid y z) + nsMid x (nsRight y z + nsLeft y z + nsMid y z) =
      nsRight (nsMid x y) z + nsMid (nsRight x y + nsLeft x y + nsMid x y) z +
        nsLeft y (nsMid x z) + nsMid y (nsRight x z + nsLeft x z + nsMid x z)

/-- An NS-Leibniz `R`-algebra is an NS-Leibniz ring carrying an `R`-module structure for which all
three operations `nsRight`, `nsLeft`, and `nsMid` are `R`-bilinear. -/
@[ext]
class NSLeibnizAlgebra (R : Type u) (A : Type v) [CommRing R] [NSLeibnizRing A]
    extends Module R A where
  /-- Left `R`-linearity of `nsRight`. -/
  smul_nsRight (r : R) (x y : A) : NSLeibnizRing.nsRight (r • x) y = r • NSLeibnizRing.nsRight x y
  /-- Right `R`-linearity of `nsRight`. -/
  nsRight_smul (r : R) (x y : A) : NSLeibnizRing.nsRight x (r • y) = r • NSLeibnizRing.nsRight x y
  /-- Left `R`-linearity of `nsLeft`. -/
  smul_nsLeft (r : R) (x y : A) : NSLeibnizRing.nsLeft (r • x) y = r • NSLeibnizRing.nsLeft x y
  /-- Right `R`-linearity of `nsLeft`. -/
  nsLeft_smul (r : R) (x y : A) : NSLeibnizRing.nsLeft x (r • y) = r • NSLeibnizRing.nsLeft x y
  /-- Left `R`-linearity of `nsMid`. -/
  smul_nsMid (r : R) (x y : A) : NSLeibnizRing.nsMid (r • x) y = r • NSLeibnizRing.nsMid x y
  /-- Right `R`-linearity of `nsMid`. -/
  nsMid_smul (r : R) (x y : A) : NSLeibnizRing.nsMid x (r • y) = r • NSLeibnizRing.nsMid x y

attribute [local simp] NSLeibnizRing.add_nsRight NSLeibnizRing.nsRight_add
  NSLeibnizRing.add_nsLeft NSLeibnizRing.nsLeft_add
  NSLeibnizRing.add_nsMid NSLeibnizRing.nsMid_add
attribute [local simp] NSLeibnizAlgebra.smul_nsRight NSLeibnizAlgebra.nsRight_smul
  NSLeibnizAlgebra.smul_nsLeft NSLeibnizAlgebra.nsLeft_smul
  NSLeibnizAlgebra.smul_nsMid NSLeibnizAlgebra.nsMid_smul

section NSLeibnizBasic

variable {R : Type u} {A : Type v} [CommRing R] [NSLeibnizRing A]

/-- Evaluating `nsRight` at `0` on the left yields `0`. -/
@[simp] theorem zero_nsRight (x : A) : NSLeibnizRing.nsRight (0 : A) x = 0 :=
  add_left_cancel (by rw [← NSLeibnizRing.add_nsRight, zero_add, add_zero])

/-- Evaluating `nsRight` at `0` on the right yields `0`. -/
@[simp] theorem nsRight_zero (x : A) : NSLeibnizRing.nsRight x (0 : A) = 0 :=
  add_left_cancel (by rw [← NSLeibnizRing.nsRight_add, zero_add, add_zero])

/-- Negation pulls out of the left argument of `nsRight`. -/
@[simp] theorem neg_nsRight (x y : A) : NSLeibnizRing.nsRight (-x) y = -NSLeibnizRing.nsRight x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← NSLeibnizRing.add_nsRight, neg_add_cancel, zero_nsRight]

/-- Negation pulls out of the right argument of `nsRight`. -/
@[simp] theorem nsRight_neg (x y : A) : NSLeibnizRing.nsRight x (-y) = -NSLeibnizRing.nsRight x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← NSLeibnizRing.nsRight_add, neg_add_cancel, nsRight_zero]

/-- Subtraction distributes over the left argument of `nsRight`. -/
@[simp] theorem sub_nsRight (x y z : A) :
    NSLeibnizRing.nsRight (x - y) z = NSLeibnizRing.nsRight x z - NSLeibnizRing.nsRight y z := by
  rw [sub_eq_add_neg, NSLeibnizRing.add_nsRight, neg_nsRight, ← sub_eq_add_neg]

/-- Subtraction distributes over the right argument of `nsRight`. -/
@[simp] theorem nsRight_sub (x y z : A) :
    NSLeibnizRing.nsRight x (y - z) = NSLeibnizRing.nsRight x y - NSLeibnizRing.nsRight x z := by
  rw [sub_eq_add_neg, NSLeibnizRing.nsRight_add, nsRight_neg, ← sub_eq_add_neg]

/-- Evaluating `nsLeft` at `0` on the left yields `0`. -/
@[simp] theorem zero_nsLeft (x : A) : NSLeibnizRing.nsLeft (0 : A) x = 0 :=
  add_left_cancel (by rw [← NSLeibnizRing.add_nsLeft, zero_add, add_zero])

/-- Evaluating `nsLeft` at `0` on the right yields `0`. -/
@[simp] theorem nsLeft_zero (x : A) : NSLeibnizRing.nsLeft x (0 : A) = 0 :=
  add_left_cancel (by rw [← NSLeibnizRing.nsLeft_add, zero_add, add_zero])

/-- Negation pulls out of the left argument of `nsLeft`. -/
@[simp] theorem neg_nsLeft (x y : A) : NSLeibnizRing.nsLeft (-x) y = -NSLeibnizRing.nsLeft x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← NSLeibnizRing.add_nsLeft, neg_add_cancel, zero_nsLeft]

/-- Negation pulls out of the right argument of `nsLeft`. -/
@[simp] theorem nsLeft_neg (x y : A) : NSLeibnizRing.nsLeft x (-y) = -NSLeibnizRing.nsLeft x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← NSLeibnizRing.nsLeft_add, neg_add_cancel, nsLeft_zero]

/-- Subtraction distributes over the left argument of `nsLeft`. -/
@[simp] theorem sub_nsLeft (x y z : A) :
    NSLeibnizRing.nsLeft (x - y) z = NSLeibnizRing.nsLeft x z - NSLeibnizRing.nsLeft y z := by
  rw [sub_eq_add_neg, NSLeibnizRing.add_nsLeft, neg_nsLeft, ← sub_eq_add_neg]

/-- Subtraction distributes over the right argument of `nsLeft`. -/
@[simp] theorem nsLeft_sub (x y z : A) :
    NSLeibnizRing.nsLeft x (y - z) = NSLeibnizRing.nsLeft x y - NSLeibnizRing.nsLeft x z := by
  rw [sub_eq_add_neg, NSLeibnizRing.nsLeft_add, nsLeft_neg, ← sub_eq_add_neg]

/-- Evaluating `nsMid` at `0` on the left yields `0`. -/
@[simp] theorem zero_nsMid (x : A) : NSLeibnizRing.nsMid (0 : A) x = 0 :=
  add_left_cancel (by rw [← NSLeibnizRing.add_nsMid, zero_add, add_zero])

/-- Evaluating `nsMid` at `0` on the right yields `0`. -/
@[simp] theorem nsMid_zero (x : A) : NSLeibnizRing.nsMid x (0 : A) = 0 :=
  add_left_cancel (by rw [← NSLeibnizRing.nsMid_add, zero_add, add_zero])

/-- Negation pulls out of the left argument of `nsMid`. -/
@[simp] theorem neg_nsMid (x y : A) : NSLeibnizRing.nsMid (-x) y = -NSLeibnizRing.nsMid x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← NSLeibnizRing.add_nsMid, neg_add_cancel, zero_nsMid]

/-- Negation pulls out of the right argument of `nsMid`. -/
@[simp] theorem nsMid_neg (x y : A) : NSLeibnizRing.nsMid x (-y) = -NSLeibnizRing.nsMid x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← NSLeibnizRing.nsMid_add, neg_add_cancel, nsMid_zero]

/-- Subtraction distributes over the left argument of `nsMid`. -/
@[simp] theorem sub_nsMid (x y z : A) :
    NSLeibnizRing.nsMid (x - y) z = NSLeibnizRing.nsMid x z - NSLeibnizRing.nsMid y z := by
  rw [sub_eq_add_neg, NSLeibnizRing.add_nsMid, neg_nsMid, ← sub_eq_add_neg]

/-- Subtraction distributes over the right argument of `nsMid`. -/
@[simp] theorem nsMid_sub (x y z : A) :
    NSLeibnizRing.nsMid x (y - z) = NSLeibnizRing.nsMid x y - NSLeibnizRing.nsMid x z := by
  rw [sub_eq_add_neg, NSLeibnizRing.nsMid_add, nsMid_neg, ← sub_eq_add_neg]

/-- Total NS-Leibniz binary operation `x * y = x ▷ y + x ◁ y + x ⋄ y`. -/
def nsStar (x y : A) : A :=
  NSLeibnizRing.nsRight x y + NSLeibnizRing.nsLeft x y + NSLeibnizRing.nsMid x y

/-- Definitional expansion of `nsStar x y` as `nsRight x y + nsLeft x y + nsMid x y`. -/
theorem nsStar_def (x y : A) :
    nsStar x y = NSLeibnizRing.nsRight x y + NSLeibnizRing.nsLeft x y + NSLeibnizRing.nsMid x y :=
  rfl

/-- Left additivity of `nsStar`. -/
@[simp] theorem add_nsStar (x y z : A) : nsStar (x + y) z = nsStar x z + nsStar y z := by
  simp only [nsStar_def, NSLeibnizRing.add_nsRight, NSLeibnizRing.add_nsLeft,
    NSLeibnizRing.add_nsMid]; abel

/-- Right additivity of `nsStar`. -/
@[simp] theorem nsStar_add (x y z : A) : nsStar x (y + z) = nsStar x y + nsStar x z := by
  simp only [nsStar_def, NSLeibnizRing.nsRight_add, NSLeibnizRing.nsLeft_add,
    NSLeibnizRing.nsMid_add]; abel

/-- Evaluating `nsStar` at `0` on the left yields `0`. -/
@[simp] theorem zero_nsStar (x : A) : nsStar (0 : A) x = 0 := by simp [nsStar_def]

/-- Evaluating `nsStar` at `0` on the right yields `0`. -/
@[simp] theorem nsStar_zero (x : A) : nsStar x (0 : A) = 0 := by simp [nsStar_def]

/-- Negation pulls out of the left argument of `nsStar`. -/
@[simp] theorem neg_nsStar (x y : A) : nsStar (-x) y = -nsStar x y := by
  simp only [nsStar_def, neg_nsRight, neg_nsLeft, neg_nsMid]; abel

/-- Negation pulls out of the right argument of `nsStar`. -/
@[simp] theorem nsStar_neg (x y : A) : nsStar x (-y) = -nsStar x y := by
  simp only [nsStar_def, nsRight_neg, nsLeft_neg, nsMid_neg]; abel

/-- Subtraction distributes over the left argument of `nsStar`. -/
@[simp] theorem sub_nsStar (x y z : A) : nsStar (x - y) z = nsStar x z - nsStar y z := by
  rw [sub_eq_add_neg, add_nsStar, neg_nsStar, ← sub_eq_add_neg]

/-- Subtraction distributes over the right argument of `nsStar`. -/
@[simp] theorem nsStar_sub (x y z : A) : nsStar x (y - z) = nsStar x y - nsStar x z := by
  rw [sub_eq_add_neg, nsStar_add, nsStar_neg, ← sub_eq_add_neg]

/-- Left `R`-linearity of `nsStar`. -/
@[simp] theorem smul_nsStar [NSLeibnizAlgebra R A] (r : R) (x y : A) :
    nsStar (r • x) y = r • nsStar x y := by
  simp only [nsStar_def, NSLeibnizAlgebra.smul_nsRight, NSLeibnizAlgebra.smul_nsLeft,
    NSLeibnizAlgebra.smul_nsMid, smul_add]

/-- Right `R`-linearity of `nsStar`. -/
@[simp] theorem nsStar_smul [NSLeibnizAlgebra R A] (r : R) (x y : A) :
    nsStar x (r • y) = r • nsStar x y := by
  simp only [nsStar_def, NSLeibnizAlgebra.nsRight_smul, NSLeibnizAlgebra.nsLeft_smul,
    NSLeibnizAlgebra.nsMid_smul, smul_add]

/-- First NS-Leibniz identity stated in terms of `nsStar`. -/
theorem nsRight_nsStar (x y z : A) :
    NSLeibnizRing.nsRight x (nsStar y z) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsRight x y) z +
        NSLeibnizRing.nsLeft y (NSLeibnizRing.nsRight x z) :=
  NSLeibnizRing.nsRight_star x y z

/-- Second NS-Leibniz identity stated in terms of `nsStar`. -/
theorem nsLeft_nsRight_eq (x y z : A) :
    NSLeibnizRing.nsLeft x (NSLeibnizRing.nsRight y z) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsLeft x y) z + NSLeibnizRing.nsRight y (nsStar x z) :=
  NSLeibnizRing.nsLeft_nsRight x y z

/-- Third NS-Leibniz identity stated in terms of `nsStar`. -/
theorem nsLeft_nsLeft_eq (x y z : A) :
    NSLeibnizRing.nsLeft x (NSLeibnizRing.nsLeft y z) =
      NSLeibnizRing.nsLeft (nsStar x y) z + NSLeibnizRing.nsLeft y (NSLeibnizRing.nsLeft x z) :=
  NSLeibnizRing.nsLeft_nsLeft x y z

/-- Fourth NS-Leibniz identity stated in terms of `nsStar`. -/
theorem nsLeft_nsMid_add_nsMid_nsStar (x y z : A) :
    NSLeibnizRing.nsLeft x (NSLeibnizRing.nsMid y z) + NSLeibnizRing.nsMid x (nsStar y z) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsMid x y) z + NSLeibnizRing.nsMid (nsStar x y) z +
        NSLeibnizRing.nsLeft y (NSLeibnizRing.nsMid x z) + NSLeibnizRing.nsMid y (nsStar x z) :=
  NSLeibnizRing.nsLeft_nsMid_add x y z

variable (R A) in
/-- Right NS-Leibniz operation `x ▷ y` bundled as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def nsRightBil [NSLeibnizAlgebra R A] : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R NSLeibnizRing.nsRight NSLeibnizRing.add_nsRight NSLeibnizAlgebra.smul_nsRight
    NSLeibnizRing.nsRight_add NSLeibnizAlgebra.nsRight_smul

/-- Evaluating `nsRightBil R A x y` yields `NSLeibnizRing.nsRight x y`. -/
@[simp, grind =] theorem nsRightBil_apply [NSLeibnizAlgebra R A] (x y : A) :
    nsRightBil R A x y = NSLeibnizRing.nsRight x y := rfl

variable (R A) in
/-- Left NS-Leibniz operation `x ◁ y` bundled as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def nsLeftBil [NSLeibnizAlgebra R A] : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R NSLeibnizRing.nsLeft NSLeibnizRing.add_nsLeft NSLeibnizAlgebra.smul_nsLeft
    NSLeibnizRing.nsLeft_add NSLeibnizAlgebra.nsLeft_smul

/-- Evaluating `nsLeftBil R A x y` yields `NSLeibnizRing.nsLeft x y`. -/
@[simp, grind =] theorem nsLeftBil_apply [NSLeibnizAlgebra R A] (x y : A) :
    nsLeftBil R A x y = NSLeibnizRing.nsLeft x y := rfl

variable (R A) in
/-- Middle NS-Leibniz operation `x ⋄ y` bundled as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def nsMidBil [NSLeibnizAlgebra R A] : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R NSLeibnizRing.nsMid NSLeibnizRing.add_nsMid NSLeibnizAlgebra.smul_nsMid
    NSLeibnizRing.nsMid_add NSLeibnizAlgebra.nsMid_smul

/-- Evaluating `nsMidBil R A x y` yields `NSLeibnizRing.nsMid x y`. -/
@[simp, grind =] theorem nsMidBil_apply [NSLeibnizAlgebra R A] (x y : A) :
    nsMidBil R A x y = NSLeibnizRing.nsMid x y := rfl

variable (R A) in
/-- Total NS-Leibniz operation `x * y` bundled as an `R`-bilinear map `A →ₗ[R] A →ₗ[R] A`. -/
def nsStarBil [NSLeibnizAlgebra R A] : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R nsStar add_nsStar smul_nsStar nsStar_add nsStar_smul

/-- Evaluating `nsStarBil R A x y` yields `nsStar x y`. -/
@[simp, grind =] theorem nsStarBil_apply [NSLeibnizAlgebra R A] (x y : A) :
    nsStarBil R A x y = nsStar x y := rfl

/-- `nsStarBil R A` decomposes as `nsRightBil R A + nsLeftBil R A + nsMidBil R A`. -/
theorem nsStarBil_eq_add [NSLeibnizAlgebra R A] :
    nsStarBil R A = nsRightBil R A + nsLeftBil R A + nsMidBil R A := by ext x y; rfl

variable (A) in
/-- An NS-Leibniz ring `A` is a Sheng–Tang Leibniz-dendriform algebra if its middle operation
`nsMid` vanishes identically. -/
def IsLeibnizDendriform : Prop := ∀ x y : A, NSLeibnizRing.nsMid x y = 0

/-- Definitional unfolding of `IsLeibnizDendriform A`. -/
theorem isLeibnizDendriform_def :
    IsLeibnizDendriform A = ∀ x y : A, NSLeibnizRing.nsMid x y = 0 := rfl

/-- Pointwise characterization of `IsLeibnizDendriform A`. -/
@[simp, grind =] theorem isLeibnizDendriform_iff :
    IsLeibnizDendriform A ↔ ∀ x y : A, NSLeibnizRing.nsMid x y = 0 := Iff.rfl

/-- In a Leibniz-dendriform algebra (`nsMid = 0`), `nsStar x y = nsRight x y + nsLeft x y`. -/
theorem IsLeibnizDendriform.nsStar_eq (h : IsLeibnizDendriform A) (x y : A) :
    nsStar x y = NSLeibnizRing.nsRight x y + NSLeibnizRing.nsLeft x y := by
  rw [nsStar_def, h x y, add_zero]

/-- First Sheng–Tang Leibniz-dendriform identity recovered when `IsLeibnizDendriform A` holds. -/
theorem IsLeibnizDendriform.nsRight_add_nsLeft (h : IsLeibnizDendriform A) (x y z : A) :
    NSLeibnizRing.nsRight x (NSLeibnizRing.nsRight y z + NSLeibnizRing.nsLeft y z) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsRight x y) z +
        NSLeibnizRing.nsLeft y (NSLeibnizRing.nsRight x z) := by
  rw [← h.nsStar_eq y z, nsRight_nsStar]

/-- Second Sheng–Tang Leibniz-dendriform identity recovered when `IsLeibnizDendriform A` holds. -/
theorem IsLeibnizDendriform.nsLeft_nsRight (h : IsLeibnizDendriform A) (x y z : A) :
    NSLeibnizRing.nsLeft x (NSLeibnizRing.nsRight y z) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsLeft x y) z +
        NSLeibnizRing.nsRight y (NSLeibnizRing.nsRight x z + NSLeibnizRing.nsLeft x z) := by
  rw [← h.nsStar_eq x z, nsLeft_nsRight_eq]

/-- Third Sheng–Tang Leibniz-dendriform identity recovered when `IsLeibnizDendriform A` holds. -/
theorem IsLeibnizDendriform.nsLeft_nsLeft (h : IsLeibnizDendriform A) (x y z : A) :
    NSLeibnizRing.nsLeft x (NSLeibnizRing.nsLeft y z) =
      NSLeibnizRing.nsLeft (NSLeibnizRing.nsRight x y + NSLeibnizRing.nsLeft x y) z +
        NSLeibnizRing.nsLeft y (NSLeibnizRing.nsLeft x z) := by
  rw [← h.nsStar_eq x y, nsLeft_nsLeft_eq]

end NSLeibnizBasic

/-! ### Proposition 5.2: Subadjacent left Leibniz algebra and compatible NS-Leibniz structures -/

/-- Summing the four NS-Leibniz identities shows that `nsStar` satisfies the left Leibniz
derivation identity `x * (y * z) = (x * y) * z + y * (x * z)`. -/
theorem nsStar_leibniz {A : Type v} [NSLeibnizRing A] (x y z : A) :
    nsStar x (nsStar y z) = nsStar (nsStar x y) z + nsStar y (nsStar x z) := by
  have hlhs : nsStar x (nsStar y z) =
      NSLeibnizRing.nsRight x (nsStar y z) +
        NSLeibnizRing.nsLeft x (NSLeibnizRing.nsRight y z) +
        NSLeibnizRing.nsLeft x (NSLeibnizRing.nsLeft y z) +
        (NSLeibnizRing.nsLeft x (NSLeibnizRing.nsMid y z) + NSLeibnizRing.nsMid x (nsStar y z)) :=
    calc
      nsStar x (nsStar y z) = NSLeibnizRing.nsRight x (nsStar y z) +
          NSLeibnizRing.nsLeft x
            (NSLeibnizRing.nsRight y z + NSLeibnizRing.nsLeft y z + NSLeibnizRing.nsMid y z) +
          NSLeibnizRing.nsMid x (nsStar y z) := rfl
      _ = _ := by simp only [NSLeibnizRing.nsLeft_add]; abel
  have hrhs : nsStar (nsStar x y) z + nsStar y (nsStar x z) =
      (NSLeibnizRing.nsRight (NSLeibnizRing.nsRight x y) z +
        NSLeibnizRing.nsLeft y (NSLeibnizRing.nsRight x z)) +
      (NSLeibnizRing.nsRight (NSLeibnizRing.nsLeft x y) z + NSLeibnizRing.nsRight y (nsStar x z)) +
      (NSLeibnizRing.nsLeft (nsStar x y) z + NSLeibnizRing.nsLeft y (NSLeibnizRing.nsLeft x z)) +
      (NSLeibnizRing.nsRight (NSLeibnizRing.nsMid x y) z + NSLeibnizRing.nsMid (nsStar x y) z +
        NSLeibnizRing.nsLeft y (NSLeibnizRing.nsMid x z) + NSLeibnizRing.nsMid y (nsStar x z)) :=
    calc
      nsStar (nsStar x y) z + nsStar y (nsStar x z) =
          (NSLeibnizRing.nsRight
              (NSLeibnizRing.nsRight x y + NSLeibnizRing.nsLeft x y + NSLeibnizRing.nsMid x y) z +
            NSLeibnizRing.nsLeft (nsStar x y) z + NSLeibnizRing.nsMid (nsStar x y) z) +
          (NSLeibnizRing.nsRight y (nsStar x z) +
            NSLeibnizRing.nsLeft y
              (NSLeibnizRing.nsRight x z + NSLeibnizRing.nsLeft x z + NSLeibnizRing.nsMid x z) +
            NSLeibnizRing.nsMid y (nsStar x z)) := rfl
      _ = _ := by simp only [NSLeibnizRing.add_nsRight, NSLeibnizRing.nsLeft_add]; abel
  rw [hlhs, hrhs, nsRight_nsStar x y z, nsLeft_nsRight_eq x y z, nsLeft_nsLeft_eq x y z,
    nsLeft_nsMid_add_nsMid_nsStar x y z]

/-- Type carrier `(A, [·, ·]_*)` equipping an NS-Leibniz ring or algebra `A` with its subadjacent
left Leibniz bracket `⁅x, y⁆ = nsStar x y`. -/
def SubadjacentLeibniz (A : Type v) : Type v := A

namespace SubadjacentLeibniz

/-- Canonical equivalence `A ≃ SubadjacentLeibniz A`. -/
def ofSubadjacent {A : Type v} : A ≃ SubadjacentLeibniz A := Equiv.refl A

/-- Additive commutative group structure on `SubadjacentLeibniz A` inherited from `A`. -/
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (SubadjacentLeibniz A) :=
  inferInstanceAs (AddCommGroup A)

/-- `R`-module structure on `SubadjacentLeibniz A` inherited from `A`. -/
instance instModule {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A] :
    Module R (SubadjacentLeibniz A) := inferInstanceAs (Module R A)

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] SubadjacentLeibniz A`. -/
def ofSubadjacentLinear {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] SubadjacentLeibniz A := LinearEquiv.refl R A

/-- Identity `R`-linear map `Id : A →ₗ[R] SubadjacentLeibniz A`. -/
def idToSubadjacent (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] :
    A →ₗ[R] SubadjacentLeibniz A :=
  { toFun := ofSubadjacent, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Subadjacent bracket `⁅x, y⁆ = nsStar x y` on `SubadjacentLeibniz A`. -/
instance instBracket {A : Type v} [NSLeibnizRing A] :
    Bracket (SubadjacentLeibniz A) (SubadjacentLeibniz A) where
  bracket x y := ofSubadjacent (nsStar (ofSubadjacent.symm x) (ofSubadjacent.symm y))

/-- `ofSubadjacent.symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero {A : Type v} [AddCommGroup A] :
    ofSubadjacent.symm (0 : SubadjacentLeibniz A) = 0 := rfl

/-- `ofSubadjacent.symm` preserves addition. -/
@[simp, grind =] theorem symm_add {A : Type v} [AddCommGroup A] (x y : SubadjacentLeibniz A) :
    ofSubadjacent.symm (x + y) = ofSubadjacent.symm x + ofSubadjacent.symm y := rfl

/-- `ofSubadjacent.symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A]
    [Module R A] (r : R) (x : SubadjacentLeibniz A) :
    ofSubadjacent.symm (r • x) = r • ofSubadjacent.symm x := rfl

/-- Evaluating `ofSubadjacent.symm` on `idToSubadjacent R A x` recovers `x`. -/
@[simp, grind =] theorem symm_idToSubadjacent {R : Type u} {A : Type v} [CommRing R]
    [AddCommGroup A] [Module R A] (x : A) : ofSubadjacent.symm (idToSubadjacent R A x) = x := rfl

/-- Subadjacent bracket evaluation formula under `ofSubadjacent.symm`. -/
@[simp, grind =] theorem symm_lie {A : Type v} [NSLeibnizRing A] (x y : SubadjacentLeibniz A) :
    ofSubadjacent.symm ⁅x, y⁆ = nsStar (ofSubadjacent.symm x) (ofSubadjacent.symm y) := rfl

/-- Subadjacent `LeftLeibnizRing` instance on `SubadjacentLeibniz A`. -/
instance instLeftLeibnizRing {A : Type v} [NSLeibnizRing A] :
    LeftLeibnizRing (SubadjacentLeibniz A) where
  add_lie x y z := ofSubadjacent.symm.injective <| by simp [add_nsStar]
  lie_add x y z := ofSubadjacent.symm.injective <| by simp [nsStar_add]
  leibniz_lie x y z := ofSubadjacent.symm.injective <| by
    simp only [symm_lie, symm_add]; exact nsStar_leibniz _ _ _

/-- Subadjacent `LeftLeibnizAlgebra R` instance on `SubadjacentLeibniz A`. -/
instance instLeftLeibnizAlgebra {R : Type u} {A : Type v} [CommRing R] [NSLeibnizRing A]
    [NSLeibnizAlgebra R A] : LeftLeibnizAlgebra R (SubadjacentLeibniz A) where
  smul_lie r x y := ofSubadjacent.symm.injective <| by simp
  lie_smul r x y := ofSubadjacent.symm.injective <| by simp

end SubadjacentLeibniz

/-- A compatible NS-Leibniz `R`-algebra structure on a left Leibniz `R`-algebra `L`, consisting of
three `R`-bilinear operations `(rightOp, leftOp, midOp)` satisfying the four NS-Leibniz identities
and splitting the bracket via `rightOp x y + leftOp x y + midOp x y = ⁅x, y⁆`. -/
@[ext]
structure CompatibleNSLeibniz (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] where
  /-- Right `R`-bilinear NS-Leibniz operation `x ▷ y` on `L`. -/
  rightOp : L →ₗ[R] L →ₗ[R] L
  /-- Left `R`-bilinear NS-Leibniz operation `x ◁ y` on `L`. -/
  leftOp : L →ₗ[R] L →ₗ[R] L
  /-- Middle `R`-bilinear NS-Leibniz operation `x ⋄ y` on `L`. -/
  midOp : L →ₗ[R] L →ₗ[R] L
  /-- First NS-Leibniz identity for `(rightOp, leftOp, midOp)`. -/
  rightOp_star : ∀ x y z : L,
    rightOp x (rightOp y z + leftOp y z + midOp y z) =
      rightOp (rightOp x y) z + leftOp y (rightOp x z)
  /-- Second NS-Leibniz identity for `(rightOp, leftOp, midOp)`. -/
  leftOp_rightOp : ∀ x y z : L,
    leftOp x (rightOp y z) =
      rightOp (leftOp x y) z + rightOp y (rightOp x z + leftOp x z + midOp x z)
  /-- Third NS-Leibniz identity for `(rightOp, leftOp, midOp)`. -/
  leftOp_leftOp : ∀ x y z : L,
    leftOp x (leftOp y z) =
      leftOp (rightOp x y + leftOp x y + midOp x y) z + leftOp y (leftOp x z)
  /-- Fourth NS-Leibniz identity for `(rightOp, leftOp, midOp)`. -/
  leftOp_midOp_add : ∀ x y z : L,
    leftOp x (midOp y z) + midOp x (rightOp y z + leftOp y z + midOp y z) =
      rightOp (midOp x y) z + midOp (rightOp x y + leftOp x y + midOp x y) z +
        leftOp y (midOp x z) + midOp y (rightOp x z + leftOp x z + midOp x z)
  /-- Bracket-splitting compatibility `rightOp x y + leftOp x y + midOp x y = ⁅x, y⁆`. -/
  add_ops_eq_lie : ∀ x y : L, rightOp x y + leftOp x y + midOp x y = ⁅x, y⁆

namespace CompatibleNSLeibniz

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- First NS-Leibniz identity of `s : CompatibleNSLeibniz R L` expressed with `⁅y, z⁆`. -/
theorem rightOp_lie (s : CompatibleNSLeibniz R L) (x y z : L) :
    s.rightOp x ⁅y, z⁆ = s.rightOp (s.rightOp x y) z + s.leftOp y (s.rightOp x z) := by
  rw [← s.add_ops_eq_lie y z, s.rightOp_star]

/-- Second NS-Leibniz identity of `s : CompatibleNSLeibniz R L` expressed with `⁅x, z⁆`. -/
theorem leftOp_rightOp_lie (s : CompatibleNSLeibniz R L) (x y z : L) :
    s.leftOp x (s.rightOp y z) = s.rightOp (s.leftOp x y) z + s.rightOp y ⁅x, z⁆ := by
  rw [← s.add_ops_eq_lie x z, s.leftOp_rightOp]

/-- Third NS-Leibniz identity of `s : CompatibleNSLeibniz R L` expressed with `⁅x, y⁆`. -/
theorem leftOp_leftOp_lie (s : CompatibleNSLeibniz R L) (x y z : L) :
    s.leftOp x (s.leftOp y z) = s.leftOp ⁅x, y⁆ z + s.leftOp y (s.leftOp x z) := by
  rw [← s.add_ops_eq_lie x y, s.leftOp_leftOp]

/-- Fourth NS-Leibniz identity of `s : CompatibleNSLeibniz R L` expressed with `⁅·, ·⁆`. -/
theorem leftOp_midOp_add_lie (s : CompatibleNSLeibniz R L) (x y z : L) :
    s.leftOp x (s.midOp y z) + s.midOp x ⁅y, z⁆ =
      s.rightOp (s.midOp x y) z + s.midOp ⁅x, y⁆ z +
        s.leftOp y (s.midOp x z) + s.midOp y ⁅x, z⁆ := by
  rw [← s.add_ops_eq_lie y z, ← s.add_ops_eq_lie x y, ← s.add_ops_eq_lie x z, s.leftOp_midOp_add]

/-- Type carrier equipping `L` with the `NSLeibnizRing` and `NSLeibnizAlgebra R` instances of a
compatible NS-Leibniz structure `s : CompatibleNSLeibniz R L`. -/
def Carrier (_s : CompatibleNSLeibniz R L) : Type v := L

/-- Canonical equivalence `L ≃ s.Carrier`. -/
def ofCarrier (s : CompatibleNSLeibniz R L) : L ≃ s.Carrier := Equiv.refl L

/-- Additive commutative group structure on `s.Carrier` inherited from `L`. -/
instance instAddCommGroupCarrier (s : CompatibleNSLeibniz R L) : AddCommGroup s.Carrier :=
  inferInstanceAs (AddCommGroup L)

/-- `R`-module structure on `s.Carrier` inherited from `L`. -/
instance instModuleCarrier (s : CompatibleNSLeibniz R L) : Module R s.Carrier :=
  inferInstanceAs (Module R L)

/-- Canonical `R`-linear equivalence `L ≃ₗ[R] s.Carrier`. -/
def ofCarrierLinear (s : CompatibleNSLeibniz R L) : L ≃ₗ[R] s.Carrier := LinearEquiv.refl R L

/-- `s.ofCarrier.symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero (s : CompatibleNSLeibniz R L) :
    s.ofCarrier.symm (0 : s.Carrier) = 0 := rfl

/-- `s.ofCarrier.symm` preserves addition. -/
@[simp, grind =] theorem symm_add (s : CompatibleNSLeibniz R L) (x y : s.Carrier) :
    s.ofCarrier.symm (x + y) = s.ofCarrier.symm x + s.ofCarrier.symm y := rfl

/-- `s.ofCarrier.symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (s : CompatibleNSLeibniz R L) (r : R) (x : s.Carrier) :
    s.ofCarrier.symm (r • x) = r • s.ofCarrier.symm x := rfl

/-- `NSLeibnizRing` instance on `s.Carrier`. -/
instance instNSLeibnizRingCarrier (s : CompatibleNSLeibniz R L) : NSLeibnizRing s.Carrier where
  nsRight x y := s.ofCarrier (s.rightOp (s.ofCarrier.symm x) (s.ofCarrier.symm y))
  nsLeft x y := s.ofCarrier (s.leftOp (s.ofCarrier.symm x) (s.ofCarrier.symm y))
  nsMid x y := s.ofCarrier (s.midOp (s.ofCarrier.symm x) (s.ofCarrier.symm y))
  add_nsRight x y z := s.ofCarrier.symm.injective <| by simp
  nsRight_add x y z := s.ofCarrier.symm.injective <| by simp
  add_nsLeft x y z := s.ofCarrier.symm.injective <| by simp
  nsLeft_add x y z := s.ofCarrier.symm.injective <| by simp
  add_nsMid x y z := s.ofCarrier.symm.injective <| by simp
  nsMid_add x y z := s.ofCarrier.symm.injective <| by simp
  nsRight_star x y z := s.ofCarrier.symm.injective <|
    s.rightOp_star (s.ofCarrier.symm x) (s.ofCarrier.symm y) (s.ofCarrier.symm z)
  nsLeft_nsRight x y z := s.ofCarrier.symm.injective <|
    s.leftOp_rightOp (s.ofCarrier.symm x) (s.ofCarrier.symm y) (s.ofCarrier.symm z)
  nsLeft_nsLeft x y z := s.ofCarrier.symm.injective <|
    s.leftOp_leftOp (s.ofCarrier.symm x) (s.ofCarrier.symm y) (s.ofCarrier.symm z)
  nsLeft_nsMid_add x y z := s.ofCarrier.symm.injective <|
    s.leftOp_midOp_add (s.ofCarrier.symm x) (s.ofCarrier.symm y) (s.ofCarrier.symm z)

/-- Right NS-Leibniz operation on `s.Carrier` under `s.ofCarrier.symm`. -/
@[simp, grind =] theorem symm_nsRight (s : CompatibleNSLeibniz R L) (x y : s.Carrier) :
    s.ofCarrier.symm (NSLeibnizRing.nsRight x y) =
      s.rightOp (s.ofCarrier.symm x) (s.ofCarrier.symm y) := rfl

/-- Left NS-Leibniz operation on `s.Carrier` under `s.ofCarrier.symm`. -/
@[simp, grind =] theorem symm_nsLeft (s : CompatibleNSLeibniz R L) (x y : s.Carrier) :
    s.ofCarrier.symm (NSLeibnizRing.nsLeft x y) =
      s.leftOp (s.ofCarrier.symm x) (s.ofCarrier.symm y) := rfl

/-- Middle NS-Leibniz operation on `s.Carrier` under `s.ofCarrier.symm`. -/
@[simp, grind =] theorem symm_nsMid (s : CompatibleNSLeibniz R L) (x y : s.Carrier) :
    s.ofCarrier.symm (NSLeibnizRing.nsMid x y) =
      s.midOp (s.ofCarrier.symm x) (s.ofCarrier.symm y) := rfl

/-- `NSLeibnizAlgebra R` instance on `s.Carrier`. -/
instance instNSLeibnizAlgebraCarrier (s : CompatibleNSLeibniz R L) :
    NSLeibnizAlgebra R s.Carrier where
  smul_nsRight r x y := s.ofCarrier.symm.injective <| by simp
  nsRight_smul r x y := s.ofCarrier.symm.injective <| by simp
  smul_nsLeft r x y := s.ofCarrier.symm.injective <| by simp
  nsLeft_smul r x y := s.ofCarrier.symm.injective <| by simp
  smul_nsMid r x y := s.ofCarrier.symm.injective <| by simp
  nsMid_smul r x y := s.ofCarrier.symm.injective <| by simp

/-- Total NS-Leibniz operation `nsStar` on `s.Carrier` recovers the bracket of `L`. -/
@[simp, grind =] theorem symm_nsStar (s : CompatibleNSLeibniz R L) (x y : s.Carrier) :
    s.ofCarrier.symm (nsStar x y) = ⁅s.ofCarrier.symm x, s.ofCarrier.symm y⁆ := by
  simp only [nsStar_def, symm_add, symm_nsRight, symm_nsLeft, symm_nsMid, s.add_ops_eq_lie]

/-- Canonical left Leibniz `R`-algebra isomorphism `SubadjacentLeibniz s.Carrier ≃ L` induced by
the identity map on `L`. -/
def subadjacentEquiv (s : CompatibleNSLeibniz R L) :
    LeibnizEquiv R (SubadjacentLeibniz s.Carrier) L where
  toLinearEquiv := SubadjacentLeibniz.ofSubadjacentLinear.symm.trans s.ofCarrierLinear.symm
  map_lie' x y := by
    change s.ofCarrier.symm (SubadjacentLeibniz.ofSubadjacent.symm ⁅x, y⁆) =
      ⁅s.ofCarrier.symm (SubadjacentLeibniz.ofSubadjacent.symm x),
        s.ofCarrier.symm (SubadjacentLeibniz.ofSubadjacent.symm y)⁆
    rw [SubadjacentLeibniz.symm_lie, s.symm_nsStar]

/-- Applying `s.subadjacentEquiv` unwraps `SubadjacentLeibniz` and `s.Carrier`. -/
@[simp] theorem subadjacentEquiv_apply (s : CompatibleNSLeibniz R L)
    (x : SubadjacentLeibniz s.Carrier) :
    s.subadjacentEquiv x = s.ofCarrier.symm (SubadjacentLeibniz.ofSubadjacent.symm x) := rfl

end CompatibleNSLeibniz

/-- Every NS-Leibniz `R`-algebra `A` canonically defines a `CompatibleNSLeibniz` structure on its
subadjacent left Leibniz `R`-algebra `SubadjacentLeibniz A`. -/
def SubadjacentLeibniz.compatibleNS (R : Type u) (A : Type v) [CommRing R] [NSLeibnizRing A]
    [NSLeibnizAlgebra R A] : CompatibleNSLeibniz R (SubadjacentLeibniz A) :=
  let e : A ≃ₗ[R] SubadjacentLeibniz A := ofSubadjacentLinear
  { rightOp := LinearMap.mk₂ R (fun x y ↦ e (NSLeibnizRing.nsRight (e.symm x) (e.symm y)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    leftOp := LinearMap.mk₂ R (fun x y ↦ e (NSLeibnizRing.nsLeft (e.symm x) (e.symm y)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    midOp := LinearMap.mk₂ R (fun x y ↦ e (NSLeibnizRing.nsMid (e.symm x) (e.symm y)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    rightOp_star := fun x y z ↦ e.symm.injective <| by
      simpa [e] using NSLeibnizRing.nsRight_star (e.symm x) (e.symm y) (e.symm z)
    leftOp_rightOp := fun x y z ↦ e.symm.injective <| by
      simpa [e] using NSLeibnizRing.nsLeft_nsRight (e.symm x) (e.symm y) (e.symm z)
    leftOp_leftOp := fun x y z ↦ e.symm.injective <| by
      simpa [e] using NSLeibnizRing.nsLeft_nsLeft (e.symm x) (e.symm y) (e.symm z)
    leftOp_midOp_add := fun x y z ↦ e.symm.injective <| by
      simpa [e] using NSLeibnizRing.nsLeft_nsMid_add (e.symm x) (e.symm y) (e.symm z)
    add_ops_eq_lie := fun x y ↦ ofSubadjacent.symm.injective <| by
      simp only [LinearMap.mk₂_apply, symm_add, symm_lie, nsStar_def]; rfl }

/-! ### Proposition 5.3: NS-Leibniz algebra from a Nijenhuis operator and Eq. (5.1) -/

section NijenhuisNS

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Deformed bilinear bracket `⁅x, y⁆_N = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆` associated with an
`R`-linear endomorphism `N : L →ₗ[R] L`. -/
def nijenhuisBracket (N : L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆)
    (fun _ _ _ ↦ by simp only [map_add, LeftLeibnizRing.add_lie]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LeftLeibnizAlgebra.smul_lie, smul_sub, smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LeftLeibnizRing.lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LeftLeibnizAlgebra.lie_smul, smul_sub, smul_add])

/-- Pointwise evaluation formula `nijenhuisBracket N x y = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆`. -/
@[simp, grind =] theorem nijenhuisBracket_apply (N : L →ₗ[R] L) (x y : L) :
    nijenhuisBracket N x y = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆ := rfl

/-- Agreement of `nijenhuisBracket N` with the bracket of `NijenhuisDeformed N`. -/
theorem nijenhuisDeformed_symm_lie_eq (N : L →ₗ[R] L) (x y : NijenhuisDeformed N) :
    (NijenhuisDeformed.ofDeformed N).symm ⁅x, y⁆ =
      nijenhuisBracket N ((NijenhuisDeformed.ofDeformed N).symm x)
        ((NijenhuisDeformed.ofDeformed N).symm y) := rfl

/-- Bracket compatibility identity
`⁅x, ⁅y, z⁆⁆_N + ⁅x, ⁅y, z⁆_N⁆ = ⁅⁅x, y⁆, z⁆_N + ⁅⁅x, y⁆_N, z⁆ + ⁅y, ⁅x, z⁆⁆_N + ⁅y, ⁅x, z⁆_N⁆`
relating the original left Leibniz bracket `⁅·, ·⁆` and `nijenhuisBracket N`. -/
theorem nijenhuisBracket_compat (N : L →ₗ[R] L) (x y z : L) :
    nijenhuisBracket N x ⁅y, z⁆ + ⁅x, nijenhuisBracket N y z⁆ =
      nijenhuisBracket N ⁅x, y⁆ z + ⁅nijenhuisBracket N x y, z⁆ +
        nijenhuisBracket N y ⁅x, z⁆ + ⁅y, nijenhuisBracket N x z⁆ := by
  simp only [nijenhuisBracket_apply, LeftLeibnizRing.lie_sub, LeftLeibnizRing.lie_add,
    LeftLeibnizRing.sub_lie, LeftLeibnizRing.add_lie]
  rw [leibniz_lie (N x) y z, leibniz_lie x (N y) z, leibniz_lie x y (N z), leibniz_lie x y z]
  simp only [map_add]; abel

/-- For any Nijenhuis operator `N`, the sum `(x, y) ↦ ⁅x, y⁆ + nijenhuisBracket N x y` of the
original and deformed brackets also satisfies the left Leibniz derivation identity. -/
theorem lie_add_nijenhuisBracket_leibniz (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N] (x y z : L) :
    let b := fun u v : L ↦ ⁅u, v⁆ + nijenhuisBracket N u v
    b x (b y z) = b (b x y) z + b y (b x z) := by
  intro b
  have hdef : nijenhuisBracket N x (nijenhuisBracket N y z) =
      nijenhuisBracket N (nijenhuisBracket N x y) z +
        nijenhuisBracket N y (nijenhuisBracket N x z) := by
    simpa only [NijenhuisDeformed.symm_add, nijenhuisDeformed_symm_lie_eq,
      Equiv.symm_apply_apply] using congrArg (NijenhuisDeformed.ofDeformed N).symm
        (leibniz_lie (NijenhuisDeformed.ofDeformed N x)
          (NijenhuisDeformed.ofDeformed N y) (NijenhuisDeformed.ofDeformed N z))
  dsimp only [b]
  simp only [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, map_add, LinearMap.add_apply]
  rw [leibniz_lie x y z, hdef]
  calc
    (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ + ⁅x, nijenhuisBracket N y z⁆) +
        (nijenhuisBracket N x ⁅y, z⁆ + (nijenhuisBracket N (nijenhuisBracket N x y) z +
          nijenhuisBracket N y (nijenhuisBracket N x z)))
      = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ + (nijenhuisBracket N x ⁅y, z⁆ + ⁅x, nijenhuisBracket N y z⁆) +
          nijenhuisBracket N (nijenhuisBracket N x y) z +
          nijenhuisBracket N y (nijenhuisBracket N x z) := by abel
    _ = ((⁅⁅x, y⁆, z⁆ + ⁅nijenhuisBracket N x y, z⁆) +
          (nijenhuisBracket N ⁅x, y⁆ z + nijenhuisBracket N (nijenhuisBracket N x y) z)) +
        ((⁅y, ⁅x, z⁆⁆ + ⁅y, nijenhuisBracket N x z⁆) +
          (nijenhuisBracket N y ⁅x, z⁆ + nijenhuisBracket N y (nijenhuisBracket N x z))) := by
        rw [nijenhuisBracket_compat N x y z]; abel

/-- Type carrier equipping a left Leibniz algebra `L` and Nijenhuis operator `N : L →ₗ[R] L` with
the NS-Leibniz operations `x ▷ y = ⁅x, N y⁆`, `x ◁ y = ⁅N x, y⁆`, and `x ⋄ y = -N ⁅x, y⁆`. -/
def NijenhuisNSLeibniz (_N : L →ₗ[R] L) : Type v := L

namespace NijenhuisNSLeibniz

/-- Canonical equivalence `L ≃ NijenhuisNSLeibniz N`. -/
def ofNijenhuisNS (N : L →ₗ[R] L) : L ≃ NijenhuisNSLeibniz N := Equiv.refl L

/-- Additive commutative group structure on `NijenhuisNSLeibniz N` inherited from `L`. -/
instance instAddCommGroup (N : L →ₗ[R] L) : AddCommGroup (NijenhuisNSLeibniz N) :=
  inferInstanceAs (AddCommGroup L)

/-- `R`-module structure on `NijenhuisNSLeibniz N` inherited from `L`. -/
instance instModule (N : L →ₗ[R] L) : Module R (NijenhuisNSLeibniz N) :=
  inferInstanceAs (Module R L)

/-- `(ofNijenhuisNS N).symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero (N : L →ₗ[R] L) : (ofNijenhuisNS N).symm 0 = 0 := rfl

/-- `(ofNijenhuisNS N).symm` preserves addition. -/
@[simp, grind =] theorem symm_add (N : L →ₗ[R] L) (x y : NijenhuisNSLeibniz N) :
    (ofNijenhuisNS N).symm (x + y) = (ofNijenhuisNS N).symm x + (ofNijenhuisNS N).symm y := rfl

/-- `(ofNijenhuisNS N).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (N : L →ₗ[R] L) (r : R) (x : NijenhuisNSLeibniz N) :
    (ofNijenhuisNS N).symm (r • x) = r • (ofNijenhuisNS N).symm x := rfl

/-- `NSLeibnizRing` instance on `NijenhuisNSLeibniz N` for any Nijenhuis operator `N`. -/
instance instNSLeibnizRing (N : L →ₗ[R] L) [hN : IsLeibnizNijenhuisOp N] :
    NSLeibnizRing (NijenhuisNSLeibniz N) where
  nsRight x y := ofNijenhuisNS N ⁅(ofNijenhuisNS N).symm x, N ((ofNijenhuisNS N).symm y)⁆
  nsLeft x y := ofNijenhuisNS N ⁅N ((ofNijenhuisNS N).symm x), (ofNijenhuisNS N).symm y⁆
  nsMid x y := ofNijenhuisNS N (-N ⁅(ofNijenhuisNS N).symm x, (ofNijenhuisNS N).symm y⁆)
  add_nsRight x y z := (ofNijenhuisNS N).symm.injective <| by simp
  nsRight_add x y z := (ofNijenhuisNS N).symm.injective <| by simp
  add_nsLeft x y z := (ofNijenhuisNS N).symm.injective <| by simp
  nsLeft_add x y z := (ofNijenhuisNS N).symm.injective <| by simp
  add_nsMid x y z := (ofNijenhuisNS N).symm.injective <| by simp; abel
  nsMid_add x y z := (ofNijenhuisNS N).symm.injective <| by simp; abel
  nsRight_star x y z := (ofNijenhuisNS N).symm.injective <| by
    let a := (ofNijenhuisNS N).symm x; let b := (ofNijenhuisNS N).symm y
    let c := (ofNijenhuisNS N).symm z
    have hsum : ⁅b, N c⁆ + ⁅N b, c⁆ + -N ⁅b, c⁆ = ⁅N b, c⁆ + ⁅b, N c⁆ - N ⁅b, c⁆ := by abel
    simp only [symm_add, Equiv.symm_apply_apply]
    rw [hsum, ← hN.map_lie_nijenhuis b c, leibniz_lie a (N b) (N c)]
  nsLeft_nsRight x y z := (ofNijenhuisNS N).symm.injective <| by
    let a := (ofNijenhuisNS N).symm x; let b := (ofNijenhuisNS N).symm y
    let c := (ofNijenhuisNS N).symm z
    have hsum : ⁅a, N c⁆ + ⁅N a, c⁆ + -N ⁅a, c⁆ = ⁅N a, c⁆ + ⁅a, N c⁆ - N ⁅a, c⁆ := by abel
    simp only [symm_add, Equiv.symm_apply_apply]
    rw [hsum, ← hN.map_lie_nijenhuis a c, leibniz_lie (N a) b (N c)]
  nsLeft_nsLeft x y z := (ofNijenhuisNS N).symm.injective <| by
    let a := (ofNijenhuisNS N).symm x; let b := (ofNijenhuisNS N).symm y
    let c := (ofNijenhuisNS N).symm z
    have hsum : ⁅a, N b⁆ + ⁅N a, b⁆ + -N ⁅a, b⁆ = ⁅N a, b⁆ + ⁅a, N b⁆ - N ⁅a, b⁆ := by abel
    simp only [symm_add, Equiv.symm_apply_apply]
    rw [hsum, ← hN.map_lie_nijenhuis a b, leibniz_lie (N a) (N b) c]
  nsLeft_nsMid_add x y z := (ofNijenhuisNS N).symm.injective <| by
    let a := (ofNijenhuisNS N).symm x; let b := (ofNijenhuisNS N).symm y
    let c := (ofNijenhuisNS N).symm z
    have hnb : ∀ u v : L, ⁅u, N v⁆ + ⁅N u, v⁆ + -N ⁅u, v⁆ = nijenhuisBracket N u v := fun u v ↦ by
      rw [nijenhuisBracket_apply]; abel
    simp only [symm_add, Equiv.symm_apply_apply]
    rw [hnb b c, hnb a b, hnb a c, LeftLeibnizRing.lie_neg, LeftLeibnizRing.neg_lie,
      LeftLeibnizRing.lie_neg, hN.map_lie_nijenhuis a ⁅b, c⁆, hN.map_lie_nijenhuis ⁅a, b⁆ c,
      hN.map_lie_nijenhuis b ⁅a, c⁆]
    change -N (nijenhuisBracket N a ⁅b, c⁆) + -N ⁅a, nijenhuisBracket N b c⁆ =
      -N (nijenhuisBracket N ⁅a, b⁆ c) + -N ⁅nijenhuisBracket N a b, c⁆ +
        -N (nijenhuisBracket N b ⁅a, c⁆) + -N ⁅b, nijenhuisBracket N a c⁆
    have hcomp := congrArg (fun w ↦ -N w) (nijenhuisBracket_compat N a b c)
    simp only [map_add, neg_add_rev] at hcomp
    calc
      -N (nijenhuisBracket N a ⁅b, c⁆) + -N ⁅a, nijenhuisBracket N b c⁆ =
          -N ⁅a, nijenhuisBracket N b c⁆ + -N (nijenhuisBracket N a ⁅b, c⁆) := by abel
      _ = -N ⁅b, nijenhuisBracket N a c⁆ + (-N (nijenhuisBracket N b ⁅a, c⁆) +
            (-N ⁅nijenhuisBracket N a b, c⁆ + -N (nijenhuisBracket N ⁅a, b⁆ c))) := hcomp
      _ = _ := by abel

/-- Right NS-Leibniz operation `x ▷ y = ⁅x, N y⁆` on `NijenhuisNSLeibniz N`. -/
@[simp, grind =] theorem symm_nsRight (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x y : NijenhuisNSLeibniz N) :
    (ofNijenhuisNS N).symm (NSLeibnizRing.nsRight x y) =
      ⁅(ofNijenhuisNS N).symm x, N ((ofNijenhuisNS N).symm y)⁆ := rfl

/-- Left NS-Leibniz operation `x ◁ y = ⁅N x, y⁆` on `NijenhuisNSLeibniz N`. -/
@[simp, grind =] theorem symm_nsLeft (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x y : NijenhuisNSLeibniz N) :
    (ofNijenhuisNS N).symm (NSLeibnizRing.nsLeft x y) =
      ⁅N ((ofNijenhuisNS N).symm x), (ofNijenhuisNS N).symm y⁆ := rfl

/-- Middle NS-Leibniz operation `x ⋄ y = -N ⁅x, y⁆` on `NijenhuisNSLeibniz N`. -/
@[simp, grind =] theorem symm_nsMid (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x y : NijenhuisNSLeibniz N) :
    (ofNijenhuisNS N).symm (NSLeibnizRing.nsMid x y) =
      -N ⁅(ofNijenhuisNS N).symm x, (ofNijenhuisNS N).symm y⁆ := rfl

/-- `NSLeibnizAlgebra R` instance on `NijenhuisNSLeibniz N`. -/
instance instNSLeibnizAlgebra (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N] :
    NSLeibnizAlgebra R (NijenhuisNSLeibniz N) where
  smul_nsRight r x y := (ofNijenhuisNS N).symm.injective <| by simp
  nsRight_smul r x y := (ofNijenhuisNS N).symm.injective <| by simp
  smul_nsLeft r x y := (ofNijenhuisNS N).symm.injective <| by simp
  nsLeft_smul r x y := (ofNijenhuisNS N).symm.injective <| by simp
  smul_nsMid r x y := (ofNijenhuisNS N).symm.injective <| by simp
  nsMid_smul r x y := (ofNijenhuisNS N).symm.injective <| by simp

/-- Total NS-Leibniz operation `nsStar` on `NijenhuisNSLeibniz N` equals `nijenhuisBracket N`. -/
@[simp, grind =] theorem symm_nsStar (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x y : NijenhuisNSLeibniz N) :
    (ofNijenhuisNS N).symm (nsStar x y) =
      nijenhuisBracket N ((ofNijenhuisNS N).symm x) ((ofNijenhuisNS N).symm y) := by
  simp only [nsStar_def, symm_add, symm_nsRight, symm_nsLeft, symm_nsMid, nijenhuisBracket_apply]
  abel

end NijenhuisNSLeibniz

/-- Canonical left Leibniz `R`-algebra isomorphism identifying the subadjacent Leibniz algebra of
`NijenhuisNSLeibniz N` with `NijenhuisDeformed N`. -/
def subadjacentNijenhuisNSEquiv (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N] :
    LeibnizEquiv R (SubadjacentLeibniz (NijenhuisNSLeibniz N)) (NijenhuisDeformed N) where
  toLinearEquiv :=
    { toFun := fun x ↦ NijenhuisDeformed.ofDeformed N
        ((NijenhuisNSLeibniz.ofNijenhuisNS N).symm (SubadjacentLeibniz.ofSubadjacent.symm x))
      invFun := fun x ↦ SubadjacentLeibniz.ofSubadjacent
        (NijenhuisNSLeibniz.ofNijenhuisNS N ((NijenhuisDeformed.ofDeformed N).symm x))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_lie' x y := (NijenhuisDeformed.ofDeformed N).symm.injective <| by
    change (NijenhuisNSLeibniz.ofNijenhuisNS N).symm (SubadjacentLeibniz.ofSubadjacent.symm ⁅x, y⁆)
      = (NijenhuisDeformed.ofDeformed N).symm
          ⁅NijenhuisDeformed.ofDeformed N ((NijenhuisNSLeibniz.ofNijenhuisNS N).symm
              (SubadjacentLeibniz.ofSubadjacent.symm x)),
            NijenhuisDeformed.ofDeformed N ((NijenhuisNSLeibniz.ofNijenhuisNS N).symm
              (SubadjacentLeibniz.ofSubadjacent.symm y))⁆
    simp

/-- Underlying action of `subadjacentNijenhuisNSEquiv N` is the identity on `L`. -/
@[simp] theorem symm_subadjacentNijenhuisNSEquiv (N : L →ₗ[R] L) [IsLeibnizNijenhuisOp N]
    (x : SubadjacentLeibniz (NijenhuisNSLeibniz N)) :
    (NijenhuisDeformed.ofDeformed N).symm (subadjacentNijenhuisNSEquiv N x) =
      (NijenhuisNSLeibniz.ofNijenhuisNS N).symm (SubadjacentLeibniz.ofSubadjacent.symm x) := rfl

end NijenhuisNS

/-! ### Proposition 5.4: Canonical representation, `2`-cocycle, and identity Rota–Baxter map -/

section NSBimoduleAndCocycle

variable (R : Type u) (A : Type v) [CommRing R] [NSLeibnizRing A] [NSLeibnizAlgebra R A]

/-- Canonical representation `(A, L_◁, R_▷)` of the subadjacent left Leibniz algebra
`SubadjacentLeibniz A` on `A`, with left action `L_◁(x) y = x ◁ y` and right action
`R_▷(x) y = y ▷ x`. -/
def nsBimodule : LeibnizBimodule R (SubadjacentLeibniz A) A where
  lact := (nsLeftBil R A).comp SubadjacentLeibniz.ofSubadjacentLinear.symm.toLinearMap
  ract := (nsRightBil R A).compl₂ SubadjacentLeibniz.ofSubadjacentLinear.symm.toLinearMap
  lact_lact x y z := by
    change NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x)
        (NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm y) z) =
      NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm ⁅x, y⁆) z +
        NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm y)
          (NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x) z)
    rw [SubadjacentLeibniz.symm_lie, nsLeft_nsLeft_eq]
  lact_ract x y z := by
    change NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x)
        (NSLeibnizRing.nsRight z (SubadjacentLeibniz.ofSubadjacent.symm y)) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x) z)
        (SubadjacentLeibniz.ofSubadjacent.symm y) +
        NSLeibnizRing.nsRight z (SubadjacentLeibniz.ofSubadjacent.symm ⁅x, y⁆)
    rw [SubadjacentLeibniz.symm_lie, nsLeft_nsRight_eq]
  ract_lie x y z := by
    change NSLeibnizRing.nsRight z (SubadjacentLeibniz.ofSubadjacent.symm ⁅x, y⁆) =
      NSLeibnizRing.nsRight (NSLeibnizRing.nsRight z (SubadjacentLeibniz.ofSubadjacent.symm x))
        (SubadjacentLeibniz.ofSubadjacent.symm y) +
        NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x)
          (NSLeibnizRing.nsRight z (SubadjacentLeibniz.ofSubadjacent.symm y))
    rw [SubadjacentLeibniz.symm_lie, nsRight_nsStar]

/-- Left action formula `(nsBimodule R A).lact x y = x ◁ y`. -/
@[simp, grind =] theorem nsBimodule_lact_apply (x : SubadjacentLeibniz A) (y : A) :
    (nsBimodule R A).lact x y =
      NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x) y := rfl

/-- Right action formula `(nsBimodule R A).ract y x = y ▷ x`. -/
@[simp, grind =] theorem nsBimodule_ract_apply (y : A) (x : SubadjacentLeibniz A) :
    (nsBimodule R A).ract y x =
      NSLeibnizRing.nsRight y (SubadjacentLeibniz.ofSubadjacent.symm x) := rfl

/-- Operator-form left action `L_◁(x) y = x ◁ y` of `nsBimodule R A`. -/
theorem rhoLeft_nsBimodule_apply (x : SubadjacentLeibniz A) (y : A) :
    rhoLeft (nsBimodule R A) x y =
      NSLeibnizRing.nsLeft (SubadjacentLeibniz.ofSubadjacent.symm x) y := rfl

/-- Operator-form right action `R_▷(x) y = y ▷ x` of `nsBimodule R A`. -/
theorem rhoRight_nsBimodule_apply (x : SubadjacentLeibniz A) (y : A) :
    rhoRight (nsBimodule R A) x y =
      NSLeibnizRing.nsRight y (SubadjacentLeibniz.ofSubadjacent.symm x) := rfl

/-- Canonical `2`-cochain `H : SubadjacentLeibniz A × SubadjacentLeibniz A → A` of an NS-Leibniz
algebra given by `H(x, y) = x ⋄ y`. -/
def nsCocycle : SubadjacentLeibniz A →ₗ[R] SubadjacentLeibniz A →ₗ[R] A :=
  ((nsMidBil R A).comp SubadjacentLeibniz.ofSubadjacentLinear.symm.toLinearMap).compl₂
    SubadjacentLeibniz.ofSubadjacentLinear.symm.toLinearMap

/-- Pointwise evaluation formula `nsCocycle R A x y = x ⋄ y`. -/
@[simp, grind =] theorem nsCocycle_apply (x y : SubadjacentLeibniz A) :
    nsCocycle R A x y =
      NSLeibnizRing.nsMid (SubadjacentLeibniz.ofSubadjacent.symm x)
        (SubadjacentLeibniz.ofSubadjacent.symm y) := rfl

/-- The middle NS-Leibniz operation `nsCocycle R A` (`H(x, y) = x ⋄ y`) is a Loday–Pirashvili
`2`-cocycle of `SubadjacentLeibniz A` with coefficients in `nsBimodule R A`. -/
@[simp] theorem d2_nsCocycle : (nsBimodule R A).d2 (nsCocycle R A) = 0 := by
  ext x y z
  let a := SubadjacentLeibniz.ofSubadjacent.symm x
  let b := SubadjacentLeibniz.ofSubadjacent.symm y
  let c := SubadjacentLeibniz.ofSubadjacent.symm z
  simp only [LeibnizBimodule.d2_apply, LinearMap.zero_apply, nsBimodule_lact_apply,
    nsBimodule_ract_apply, nsCocycle_apply, SubadjacentLeibniz.symm_lie]
  calc
    NSLeibnizRing.nsLeft a (NSLeibnizRing.nsMid b c) -
        NSLeibnizRing.nsLeft b (NSLeibnizRing.nsMid a c) -
        NSLeibnizRing.nsRight (NSLeibnizRing.nsMid a b) c - NSLeibnizRing.nsMid (nsStar a b) c +
        NSLeibnizRing.nsMid a (nsStar b c) - NSLeibnizRing.nsMid b (nsStar a c) =
      (NSLeibnizRing.nsLeft a (NSLeibnizRing.nsMid b c) + NSLeibnizRing.nsMid a (nsStar b c)) -
        (NSLeibnizRing.nsRight (NSLeibnizRing.nsMid a b) c + NSLeibnizRing.nsMid (nsStar a b) c +
          NSLeibnizRing.nsLeft b (NSLeibnizRing.nsMid a c) + NSLeibnizRing.nsMid b (nsStar a c)) :=
      by abel
    _ = 0 := by rw [nsLeft_nsMid_add_nsMid_nsStar a b c, sub_self]

/-- The identity map `Id : A →ₗ[R] SubadjacentLeibniz A` is an `(nsCocycle R A)`-twisted relative
Rota–Baxter operator on `SubadjacentLeibniz A` with respect to `nsBimodule R A`. -/
theorem isTwistedRotaBaxterOp_ns_id :
    IsTwistedRotaBaxterOp (nsBimodule R A) (nsCocycle R A)
      (SubadjacentLeibniz.idToSubadjacent R A) := by
  intro u v; apply SubadjacentLeibniz.ofSubadjacent.symm.injective
  simp only [SubadjacentLeibniz.symm_lie, SubadjacentLeibniz.symm_idToSubadjacent,
    nsBimodule_lact_apply, nsBimodule_ract_apply, nsCocycle_apply, nsStar_def]; abel

end NSBimoduleAndCocycle

/-! ### Proposition 5.5 and Remark 5.6: NS-Leibniz algebra from a twisted Rota–Baxter operator -/

section TwistedRotaBaxterToNS

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Type carrier equipping `V` with the NS-Leibniz algebra operations
`u ▷ v = B.ract u (K v)`, `u ◁ v = B.lact (K u) v`, and `u ⋄ v = H (K u) (K v)` induced by a
`2`-cocycle `H` and an `H`-twisted relative Rota–Baxter operator `K : V →ₗ[R] L`. -/
def TwistedRotaBaxterNS (_B : LeibnizBimodule R L V) (_H : L →ₗ[R] L →ₗ[R] V) (_K : V →ₗ[R] L)
    (_hH : _B.d2 _H = 0) (_hK : IsTwistedRotaBaxterOp _B _H _K) : Type w := V

namespace TwistedRotaBaxterNS

/-- Canonical equivalence `V ≃ TwistedRotaBaxterNS B H K hH hK`. -/
def ofTwistedRBNS (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    V ≃ TwistedRotaBaxterNS B H K hH hK := Equiv.refl V

/-- Additive commutative group structure on `TwistedRotaBaxterNS B H K hH hK` inherited from `V`. -/
instance instAddCommGroup (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    AddCommGroup (TwistedRotaBaxterNS B H K hH hK) := inferInstanceAs (AddCommGroup V)

/-- `R`-module structure on `TwistedRotaBaxterNS B H K hH hK` inherited from `V`. -/
instance instModule (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    Module R (TwistedRotaBaxterNS B H K hH hK) := inferInstanceAs (Module R V)

/-- `(ofTwistedRBNS B H K hH hK).symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K} :
    (ofTwistedRBNS B H K hH hK).symm 0 = 0 := rfl

/-- `(ofTwistedRBNS B H K hH hK).symm` preserves addition. -/
@[simp, grind =] theorem symm_add {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : TwistedRotaBaxterNS B H K hH hK) :
    (ofTwistedRBNS B H K hH hK).symm (u + v) =
      (ofTwistedRBNS B H K hH hK).symm u + (ofTwistedRBNS B H K hH hK).symm v := rfl

/-- `(ofTwistedRBNS B H K hH hK).symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (r : R) (u : TwistedRotaBaxterNS B H K hH hK) :
    (ofTwistedRBNS B H K hH hK).symm (r • u) = r • (ofTwistedRBNS B H K hH hK).symm u := rfl

private theorem map_K_star {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} (hK : IsTwistedRotaBaxterOp B H K) (a b : V) :
    K (B.ract a (K b) + B.lact (K a) b + H (K a) (K b)) = ⁅K a, K b⁆ := by
  have hc : B.ract a (K b) + B.lact (K a) b + H (K a) (K b) =
      B.lact (K a) b + B.ract a (K b) + H (K a) (K b) := by abel
  rw [hc, ← hK a b]

/-- `NSLeibnizRing` instance on `TwistedRotaBaxterNS B H K hH hK`. -/
instance instNSLeibnizRing (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    NSLeibnizRing (TwistedRotaBaxterNS B H K hH hK) where
  nsRight u v := ofTwistedRBNS B H K hH hK
    (B.ract ((ofTwistedRBNS B H K hH hK).symm u) (K ((ofTwistedRBNS B H K hH hK).symm v)))
  nsLeft u v := ofTwistedRBNS B H K hH hK
    (B.lact (K ((ofTwistedRBNS B H K hH hK).symm u)) ((ofTwistedRBNS B H K hH hK).symm v))
  nsMid u v := ofTwistedRBNS B H K hH hK
    (H (K ((ofTwistedRBNS B H K hH hK).symm u)) (K ((ofTwistedRBNS B H K hH hK).symm v)))
  add_nsRight u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsRight_add u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  add_nsLeft u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsLeft_add u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  add_nsMid u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsMid_add u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsRight_star u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, map_K_star hK]; exact B.ract_lie _ _ _
  nsLeft_nsRight u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, map_K_star hK]; exact B.lact_ract _ _ _
  nsLeft_nsLeft u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by
    simp only [symm_add, Equiv.symm_apply_apply, map_K_star hK]; exact B.lact_lact _ _ _
  nsLeft_nsMid_add u v w := (ofTwistedRBNS B H K hH hK).symm.injective <| by
    let u₀ := (ofTwistedRBNS B H K hH hK).symm u
    let v₀ := (ofTwistedRBNS B H K hH hK).symm v
    let w₀ := (ofTwistedRBNS B H K hH hK).symm w
    simp only [symm_add, Equiv.symm_apply_apply, map_K_star hK]
    have hd2 : B.d2 H (K u₀) (K v₀) (K w₀) = 0 := by rw [hH]; rfl
    rw [LeibnizBimodule.d2_apply] at hd2
    apply sub_eq_zero.mp; rw [← hd2]; abel

/-- Right NS-Leibniz operation `u ▷ v = B.ract u (K v)` on `TwistedRotaBaxterNS B H K hH hK`. -/
@[simp, grind =] theorem symm_nsRight {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : TwistedRotaBaxterNS B H K hH hK) :
    (ofTwistedRBNS B H K hH hK).symm (NSLeibnizRing.nsRight u v) =
      B.ract ((ofTwistedRBNS B H K hH hK).symm u) (K ((ofTwistedRBNS B H K hH hK).symm v)) := rfl

/-- Left NS-Leibniz operation `u ◁ v = B.lact (K u) v` on `TwistedRotaBaxterNS B H K hH hK`. -/
@[simp, grind =] theorem symm_nsLeft {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : TwistedRotaBaxterNS B H K hH hK) :
    (ofTwistedRBNS B H K hH hK).symm (NSLeibnizRing.nsLeft u v) =
      B.lact (K ((ofTwistedRBNS B H K hH hK).symm u)) ((ofTwistedRBNS B H K hH hK).symm v) := rfl

/-- Middle NS-Leibniz operation `u ⋄ v = H (K u) (K v)` on `TwistedRotaBaxterNS B H K hH hK`. -/
@[simp, grind =] theorem symm_nsMid {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : TwistedRotaBaxterNS B H K hH hK) :
    (ofTwistedRBNS B H K hH hK).symm (NSLeibnizRing.nsMid u v) =
      H (K ((ofTwistedRBNS B H K hH hK).symm u)) (K ((ofTwistedRBNS B H K hH hK).symm v)) := rfl

/-- `NSLeibnizAlgebra R` instance on `TwistedRotaBaxterNS B H K hH hK`. -/
instance instNSLeibnizAlgebra (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L)
    (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    NSLeibnizAlgebra R (TwistedRotaBaxterNS B H K hH hK) where
  smul_nsRight r u v := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsRight_smul r u v := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  smul_nsLeft r u v := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsLeft_smul r u v := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  smul_nsMid r u v := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp
  nsMid_smul r u v := (ofTwistedRBNS B H K hH hK).symm.injective <| by simp

/-- Total NS-Leibniz product `nsStar u v` on `TwistedRotaBaxterNS B H K hH hK`. -/
@[simp, grind =] theorem symm_nsStar {B : LeibnizBimodule R L V} {H : L →ₗ[R] L →ₗ[R] V}
    {K : V →ₗ[R] L} {hH : B.d2 H = 0} {hK : IsTwistedRotaBaxterOp B H K}
    (u v : TwistedRotaBaxterNS B H K hH hK) :
    (ofTwistedRBNS B H K hH hK).symm (nsStar u v) =
      B.ract ((ofTwistedRBNS B H K hH hK).symm u) (K ((ofTwistedRBNS B H K hH hK).symm v)) +
        B.lact (K ((ofTwistedRBNS B H K hH hK).symm u)) ((ofTwistedRBNS B H K hH hK).symm v) +
        H (K ((ofTwistedRBNS B H K hH hK).symm u)) (K ((ofTwistedRBNS B H K hH hK).symm v)) := rfl

end TwistedRotaBaxterNS

/-- Identity left Leibniz `R`-algebra isomorphism identifying the subadjacent Leibniz algebra of
`TwistedRotaBaxterNS B H K hH hK` with `InducedLeibniz B H K hH hK`. -/
def subadjacentTwistedRotaBaxterNSEquiv (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : V →ₗ[R] L) (hH : B.d2 H = 0) (hK : IsTwistedRotaBaxterOp B H K) :
    LeibnizEquiv R (SubadjacentLeibniz (TwistedRotaBaxterNS B H K hH hK))
      (InducedLeibniz B H K hH hK) where
  toLinearEquiv :=
    { toFun := fun u ↦ InducedLeibniz.ofInduced B H K hH hK
        ((TwistedRotaBaxterNS.ofTwistedRBNS B H K hH hK).symm
          (SubadjacentLeibniz.ofSubadjacent.symm u))
      invFun := fun u ↦ SubadjacentLeibniz.ofSubadjacent
        (TwistedRotaBaxterNS.ofTwistedRBNS B H K hH hK
          ((InducedLeibniz.ofInduced B H K hH hK).symm u))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_lie' u v := (InducedLeibniz.ofInduced B H K hH hK).symm.injective <| by
    change (TwistedRotaBaxterNS.ofTwistedRBNS B H K hH hK).symm
        (SubadjacentLeibniz.ofSubadjacent.symm ⁅u, v⁆) =
      (InducedLeibniz.ofInduced B H K hH hK).symm
        ⁅InducedLeibniz.ofInduced B H K hH hK
            ((TwistedRotaBaxterNS.ofTwistedRBNS B H K hH hK).symm
              (SubadjacentLeibniz.ofSubadjacent.symm u)),
          InducedLeibniz.ofInduced B H K hH hK
            ((TwistedRotaBaxterNS.ofTwistedRBNS B H K hH hK).symm
              (SubadjacentLeibniz.ofSubadjacent.symm v))⁆
    simp only [SubadjacentLeibniz.symm_lie, TwistedRotaBaxterNS.symm_nsStar,
      InducedLeibniz.symm_lie, Equiv.symm_apply_apply]; abel

/-- Underlying evaluation of `subadjacentTwistedRotaBaxterNSEquiv` is the identity on `V`. -/
@[simp] theorem symm_subadjacentTwistedRotaBaxterNSEquiv (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L) (hH : B.d2 H = 0)
    (hK : IsTwistedRotaBaxterOp B H K)
    (u : SubadjacentLeibniz (TwistedRotaBaxterNS B H K hH hK)) :
    (InducedLeibniz.ofInduced B H K hH hK).symm
      (subadjacentTwistedRotaBaxterNSEquiv B H K hH hK u) =
      (TwistedRotaBaxterNS.ofTwistedRBNS B H K hH hK).symm
        (SubadjacentLeibniz.ofSubadjacent.symm u) := rfl

end TwistedRotaBaxterToNS

/-! ### Proposition 5.7: Invertible twisted Rota–Baxter criterion for compatible NS-Leibniz -/

section InvertibleRotaBaxterCharacterization

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Compatible NS-Leibniz algebra structure on `L` induced by a `LeibnizBimodule` `B`, a
`2`-cocycle `H`, and an `R`-linear equivalence `K : V ≃ₗ[R] L` whose underlying linear map is an
`H`-twisted relative Rota–Baxter operator, with operations `x ▷ y = K (B.ract (K⁻¹ x) y)`,
`x ◁ y = K (B.lact x (K⁻¹ y))`, and `x ⋄ y = K (H x y)`. -/
def compatibleNSOfLinearEquiv (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (hH : B.d2 H = 0) (K : V ≃ₗ[R] L) (hK : IsTwistedRotaBaxterOp B H K.toLinearMap) :
    CompatibleNSLeibniz R L :=
  let f := TwistedRotaBaxterNS.ofTwistedRBNS B H K.toLinearMap hH hK
  have hsum : ∀ a b : L, K (B.ract (K.symm a) b) + K (B.lact a (K.symm b)) + K (H a b) =
      K (f.symm (nsStar (f (K.symm a)) (f (K.symm b)))) := fun a b ↦ by
    simp [f, TwistedRotaBaxterNS.symm_nsStar, K.apply_symm_apply, map_add]
  { rightOp := LinearMap.mk₂ R (fun x y ↦ K (B.ract (K.symm x) y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    leftOp := LinearMap.mk₂ R (fun x y ↦ K (B.lact x (K.symm y)))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    midOp := LinearMap.mk₂ R (fun x y ↦ K (H x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    rightOp_star := fun x y z ↦ by
      simp only [LinearMap.mk₂_apply]; rw [hsum y z]
      simpa [f, map_add, K.symm_apply_apply, K.apply_symm_apply] using
        congrArg (fun w ↦ K (f.symm w))
          (nsRight_nsStar (f (K.symm x)) (f (K.symm y)) (f (K.symm z)))
    leftOp_rightOp := fun x y z ↦ by
      simp only [LinearMap.mk₂_apply]; rw [hsum x z]
      simpa [f, map_add, K.symm_apply_apply, K.apply_symm_apply] using
        congrArg (fun w ↦ K (f.symm w))
          (nsLeft_nsRight_eq (f (K.symm x)) (f (K.symm y)) (f (K.symm z)))
    leftOp_leftOp := fun x y z ↦ by
      simp only [LinearMap.mk₂_apply]; rw [hsum x y]
      simpa [f, map_add, K.symm_apply_apply, K.apply_symm_apply] using
        congrArg (fun w ↦ K (f.symm w))
          (nsLeft_nsLeft_eq (f (K.symm x)) (f (K.symm y)) (f (K.symm z)))
    leftOp_midOp_add := fun x y z ↦ by
      simp only [LinearMap.mk₂_apply]; rw [hsum y z, hsum x y, hsum x z]
      simpa [f, map_add, K.symm_apply_apply, K.apply_symm_apply] using
        congrArg (fun w ↦ K (f.symm w))
          (nsLeft_nsMid_add_nsMid_nsStar (f (K.symm x)) (f (K.symm y)) (f (K.symm z)))
    add_ops_eq_lie := fun x y ↦ by
      simp only [LinearMap.mk₂_apply]
      have hxy := hK (K.symm x) (K.symm y)
      simp only [LinearEquiv.coe_coe, K.apply_symm_apply] at hxy
      rw [hxy, map_add, map_add]; abel }

/-- Right operation formula `(compatibleNSOfLinearEquiv ...).rightOp x y = K (B.ract (K.symm x) y)`.
-/
@[simp, grind =] theorem compatibleNSOfLinearEquiv_rightOp_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V ≃ₗ[R] L)
    (hK : IsTwistedRotaBaxterOp B H K.toLinearMap) (x y : L) :
    (compatibleNSOfLinearEquiv B H hH K hK).rightOp x y = K (B.ract (K.symm x) y) := rfl

/-- Left operation formula `(compatibleNSOfLinearEquiv ...).leftOp x y = K (B.lact x (K.symm y))`.
-/
@[simp, grind =] theorem compatibleNSOfLinearEquiv_leftOp_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V ≃ₗ[R] L)
    (hK : IsTwistedRotaBaxterOp B H K.toLinearMap) (x y : L) :
    (compatibleNSOfLinearEquiv B H hH K hK).leftOp x y = K (B.lact x (K.symm y)) := rfl

/-- Middle operation formula `(compatibleNSOfLinearEquiv ...).midOp x y = K (H x y)`. -/
@[simp, grind =] theorem compatibleNSOfLinearEquiv_midOp_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0) (K : V ≃ₗ[R] L)
    (hK : IsTwistedRotaBaxterOp B H K.toLinearMap) (x y : L) :
    (compatibleNSOfLinearEquiv B H hH K hK).midOp x y = K (H x y) := rfl

/-- Canonical `LeibnizBimodule R L L` (`(L, L_◁, R_▷)`) associated with a compatible NS-Leibniz
structure `s : CompatibleNSLeibniz R L`. -/
def CompatibleNSLeibniz.bimodule (s : CompatibleNSLeibniz R L) : LeibnizBimodule R L L where
  lact := s.leftOp
  ract := s.rightOp
  lact_lact x y z := s.leftOp_leftOp_lie x y z
  lact_ract x y z := s.leftOp_rightOp_lie x z y
  ract_lie x y z := s.rightOp_lie z x y

/-- Left action of `s.bimodule` is `s.leftOp`. -/
@[simp, grind =] theorem CompatibleNSLeibniz.bimodule_lact_apply (s : CompatibleNSLeibniz R L)
    (x y : L) : s.bimodule.lact x y = s.leftOp x y := rfl

/-- Right action of `s.bimodule` is `s.rightOp`. -/
@[simp, grind =] theorem CompatibleNSLeibniz.bimodule_ract_apply (s : CompatibleNSLeibniz R L)
    (y x : L) : s.bimodule.ract y x = s.rightOp y x := rfl

/-- For any `s : CompatibleNSLeibniz R L`, `s.midOp` is a `2`-cocycle of `L` with coefficients in
`s.bimodule`. -/
@[simp] theorem CompatibleNSLeibniz.d2_midOp (s : CompatibleNSLeibniz R L) :
    s.bimodule.d2 s.midOp = 0 := by
  ext x y z
  simp only [LeibnizBimodule.d2_apply, LinearMap.zero_apply, bimodule_lact_apply,
    bimodule_ract_apply]
  calc
    s.leftOp x (s.midOp y z) - s.leftOp y (s.midOp x z) - s.rightOp (s.midOp x y) z -
        s.midOp ⁅x, y⁆ z + s.midOp x ⁅y, z⁆ - s.midOp y ⁅x, z⁆ =
      (s.leftOp x (s.midOp y z) + s.midOp x ⁅y, z⁆) -
        (s.rightOp (s.midOp x y) z + s.midOp ⁅x, y⁆ z +
          s.leftOp y (s.midOp x z) + s.midOp y ⁅x, z⁆) := by abel
    _ = 0 := by rw [s.leftOp_midOp_add_lie x y z, sub_self]

/-- For any `s : CompatibleNSLeibniz R L`, `LinearMap.id : L →ₗ[R] L` is an `s.midOp`-twisted
relative Rota–Baxter operator on `L` with respect to `s.bimodule`. -/
theorem CompatibleNSLeibniz.isTwistedRotaBaxterOp_id (s : CompatibleNSLeibniz R L) :
    IsTwistedRotaBaxterOp s.bimodule s.midOp (LinearMap.id : L →ₗ[R] L) := by
  intro x y
  simp only [LinearMap.id_coe, id_eq, bimodule_lact_apply, bimodule_ract_apply,
    ← s.add_ops_eq_lie x y]; abel

/-- Applying `compatibleNSOfLinearEquiv` to `(s.bimodule, s.midOp, LinearEquiv.refl R L)` recovers
`s` identically. -/
@[simp] theorem CompatibleNSLeibniz.compatibleNSOfLinearEquiv_self (s : CompatibleNSLeibniz R L) :
    compatibleNSOfLinearEquiv s.bimodule s.midOp s.d2_midOp (LinearEquiv.refl R L)
      s.isTwistedRotaBaxterOp_id = s := by ext x y <;> rfl

end InvertibleRotaBaxterCharacterization

/-- Necessary and sufficient criterion for the existence of a compatible NS-Leibniz `R`-algebra
structure on a left Leibniz `R`-algebra `L`: such a structure exists if and only if there exist an
`R`-module `V`, a representation `B : LeibnizBimodule R L V`, a `2`-cocycle `H`, and a bijective
`H`-twisted relative Rota–Baxter operator `K : V →ₗ[R] L`. -/
theorem nonempty_compatibleNSLeibniz_iff (R : Type u) (L : Type v) [CommRing R]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] :
    Nonempty (CompatibleNSLeibniz R L) ↔
      ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module R V)
        (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K : V →ₗ[R] L),
        B.d2 H = 0 ∧ Function.Bijective K ∧ IsTwistedRotaBaxterOp B H K := by
  constructor
  · rintro ⟨s⟩
    exact ⟨L, inferInstance, inferInstance, s.bimodule, s.midOp, LinearMap.id,
      s.d2_midOp, Function.bijective_id, s.isTwistedRotaBaxterOp_id⟩
  · rintro ⟨V, _, _, B, H, K, hH, hbij, hK⟩
    let e : V ≃ₗ[R] L := LinearEquiv.ofBijective K hbij
    have he : e.toLinearMap = K := LinearMap.ext fun _ ↦ rfl
    exact ⟨compatibleNSOfLinearEquiv B H hH e (he.symm ▸ hK)⟩

/-! ### Non-degenerate intended-domain `ℂ` witness and separation benchmark -/

section ComplexBenchmark

/-- Right NS-Leibniz operation on `NijenhuisNSLeibniz (cyclicShearNijenhuis R)` evaluates
`(a₁, b₁) ▷ (a₂, b₂) = (0, a₁ * a₂)`. -/
theorem cyclicShearNS_nsRight_mk {R : Type u} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R)).symm
      (NSLeibnizRing.nsRight
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₁ b₁))
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₂ b₂))) =
      CyclicLeibniz.mk 0 (a₁ * a₂) := rfl

/-- Left NS-Leibniz operation on `NijenhuisNSLeibniz (cyclicShearNijenhuis R)` evaluates
`(a₁, b₁) ◁ (a₂, b₂) = (0, a₁ * a₂)`. -/
theorem cyclicShearNS_nsLeft_mk {R : Type u} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R)).symm
      (NSLeibnizRing.nsLeft
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₁ b₁))
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₂ b₂))) =
      CyclicLeibniz.mk 0 (a₁ * a₂) := rfl

/-- Middle NS-Leibniz operation on `NijenhuisNSLeibniz (cyclicShearNijenhuis R)` evaluates
`(a₁, b₁) ⋄ (a₂, b₂) = (0, -(a₁ * a₂))`. -/
theorem cyclicShearNS_nsMid_mk {R : Type u} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R)).symm
      (NSLeibnizRing.nsMid
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₁ b₁))
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₂ b₂))) =
      CyclicLeibniz.mk 0 (-(a₁ * a₂)) :=
  Prod.ext neg_zero (by change -(0 + a₁ * a₂) = -(a₁ * a₂); ring)

/-- Total NS-Leibniz product `nsStar` on `NijenhuisNSLeibniz (cyclicShearNijenhuis R)` evaluates
`(a₁, b₁) * (a₂, b₂) = (0, a₁ * a₂)`. -/
theorem cyclicShearNS_nsStar_mk {R : Type u} [CommRing R] (a₁ b₁ a₂ b₂ : R) :
    (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R)).symm
      (nsStar
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₁ b₁))
        (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis R) (CyclicLeibniz.mk a₂ b₂))) =
      CyclicLeibniz.mk 0 (a₁ * a₂) := by
  rw [nsStar_def, NijenhuisNSLeibniz.symm_add, NijenhuisNSLeibniz.symm_add,
    cyclicShearNS_nsRight_mk, cyclicShearNS_nsLeft_mk, cyclicShearNS_nsMid_mk]
  exact Prod.ext (by change (0 : R) + 0 + 0 = 0; ring)
    (by change a₁ * a₂ + a₁ * a₂ + -(a₁ * a₂) = a₁ * a₂; ring)

/-- Identity `R`-linear equivalence between `CyclicLeibniz R` and
`NijenhuisDeformed (cyclicShearNijenhuis R)` lifting `NijenhuisDeformed.idMap`. -/
def cyclicShearDeformedLinearEquiv (R : Type u) [CommRing R] :
    CyclicLeibniz R ≃ₗ[R] NijenhuisDeformed (cyclicShearNijenhuis R) where
  toLinearMap := NijenhuisDeformed.idMap (cyclicShearNijenhuis R)
  invFun := (NijenhuisDeformed.ofDeformed (cyclicShearNijenhuis R)).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Compatible NS-Leibniz algebra structure on `NijenhuisDeformed (cyclicShearNijenhuis R)`
constructed from the invertible twisted relative Rota–Baxter operator
`cyclicShearDeformedLinearEquiv R`. -/
def cyclicShearCompatibleNS (R : Type u) [CommRing R] :
    CompatibleNSLeibniz R (NijenhuisDeformed (cyclicShearNijenhuis R)) :=
  compatibleNSOfLinearEquiv (nijenhuisBimodule (cyclicShearNijenhuis R))
    (nijenhuisCocycle (cyclicShearNijenhuis R)) (d2_nijenhuisCocycle (cyclicShearNijenhuis R))
    (cyclicShearDeformedLinearEquiv R) (isTwistedRotaBaxterOp_nijenhuis_id (cyclicShearNijenhuis R))

/-- Over `ℂ`, `NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)` is not a Leibniz-dendriform algebra
(`nsMid ≠ 0`). -/
theorem not_isLeibnizDendriform_cyclicShearNS_complex :
    ¬ IsLeibnizDendriform (NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)) := by
  intro hdend
  let e₁ := NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis ℂ) (CyclicLeibniz.mk 1 0)
  have h0 : (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis ℂ)).symm
      (NSLeibnizRing.nsMid e₁ e₁) = 0 := by rw [hdend e₁ e₁]; rfl
  dsimp only [e₁] at h0; rw [cyclicShearNS_nsMid_mk] at h0
  have h1 : (-(1 * 1) : ℂ) = 0 := congrArg Prod.snd h0
  rw [mul_one, neg_eq_zero] at h1; exact one_ne_zero h1

/-- Over `ℂ`, the subadjacent left Leibniz algebra of `NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)`
has a nonzero diagonal bracket and is therefore genuinely non-Lie. -/
theorem subadjacent_cyclicShearNS_not_lie_complex :
    ∃ x : SubadjacentLeibniz (NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)), ⁅x, x⁆ ≠ 0 := by
  let x : SubadjacentLeibniz (NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)) :=
    SubadjacentLeibniz.ofSubadjacent
      (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis ℂ) (CyclicLeibniz.mk 1 0))
  refine ⟨x, fun h ↦ ?_⟩
  have h0 : (NijenhuisNSLeibniz.ofNijenhuisNS (cyclicShearNijenhuis ℂ)).symm
      (SubadjacentLeibniz.ofSubadjacent.symm ⁅x, x⁆) = 0 := by rw [h]; rfl
  simp only [x, SubadjacentLeibniz.symm_lie, Equiv.symm_apply_apply,
    cyclicShearNS_nsStar_mk] at h0
  have h1 : ((1 : ℂ) * 1) = 0 := congrArg Prod.snd h0
  rw [mul_one] at h1; exact one_ne_zero h1

/-- Over `ℂ`, the twisting `2`-cocycle `nijenhuisCocycle (cyclicShearNijenhuis ℂ)` is nonzero. -/
theorem nijenhuisCocycle_cyclicShear_ne_zero_complex :
    nijenhuisCocycle (cyclicShearNijenhuis ℂ) ≠ 0 := by
  intro h
  let u := NijenhuisDeformed.ofDeformed (cyclicShearNijenhuis ℂ) (CyclicLeibniz.mk 1 0)
  have hu : nijenhuisCocycle (cyclicShearNijenhuis ℂ) u u = 0 := by rw [h]; rfl
  simp only [u, nijenhuisCocycle_apply, Equiv.symm_apply_apply, CyclicLeibniz.mk_lie_mk, mul_one]
    at hu
  have h1 : (-(0 + 1) : ℂ) = 0 := congrArg Prod.snd hu
  rw [zero_add, neg_eq_zero] at h1; exact one_ne_zero h1

/-- Non-degeneracy and separation benchmark over `ℂ`: `NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)`
is an `NSLeibnizAlgebra ℂ` that is not Leibniz-dendriform (`nsMid ≠ 0`), has non-Lie subadjacent
left Leibniz algebra (`∃ x, ⁅x, x⁆ ≠ 0`), and induces the compatible NS-Leibniz structure
`cyclicShearCompatibleNS ℂ` with all three operations nonzero via a bijective `H`-twisted relative
Rota–Baxter operator with `H ≠ 0`. -/
theorem cyclicShearNS_complex_benchmark :
    ¬ IsLeibnizDendriform (NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)) ∧
      (∃ x : SubadjacentLeibniz (NijenhuisNSLeibniz (cyclicShearNijenhuis ℂ)), ⁅x, x⁆ ≠ 0) ∧
      nijenhuisCocycle (cyclicShearNijenhuis ℂ) ≠ 0 ∧
      Function.Bijective (NijenhuisDeformed.idMap (cyclicShearNijenhuis ℂ)) ∧
      IsTwistedRotaBaxterOp (nijenhuisBimodule (cyclicShearNijenhuis ℂ))
        (nijenhuisCocycle (cyclicShearNijenhuis ℂ))
        (NijenhuisDeformed.idMap (cyclicShearNijenhuis ℂ)) ∧
      (cyclicShearCompatibleNS ℂ).rightOp ≠ 0 ∧
      (cyclicShearCompatibleNS ℂ).leftOp ≠ 0 ∧
      (cyclicShearCompatibleNS ℂ).midOp ≠ 0 := by
  let u := NijenhuisDeformed.ofDeformed (cyclicShearNijenhuis ℂ) (CyclicLeibniz.mk 1 0)
  refine ⟨not_isLeibnizDendriform_cyclicShearNS_complex,
    subadjacent_cyclicShearNS_not_lie_complex,
    nijenhuisCocycle_cyclicShear_ne_zero_complex,
    (cyclicShearDeformedLinearEquiv ℂ).bijective,
    isTwistedRotaBaxterOp_nijenhuis_id (cyclicShearNijenhuis ℂ), ?_, ?_, ?_⟩
  · intro hr
    have hu : (cyclicShearCompatibleNS ℂ).rightOp u u = 0 := by rw [hr]; rfl
    have hval : ((NijenhuisDeformed.ofDeformed (cyclicShearNijenhuis ℂ)).symm
        ((cyclicShearCompatibleNS ℂ).rightOp u u)).2 = 1 := by
      change (⁅CyclicLeibniz.mk (1 : ℂ) 0, cyclicShearNijenhuis ℂ (CyclicLeibniz.mk 1 0)⁆).2 = 1
      change (1 : ℂ) * 1 = 1; ring
    rw [hu] at hval; exact zero_ne_one hval
  · intro hl
    have hu : (cyclicShearCompatibleNS ℂ).leftOp u u = 0 := by rw [hl]; rfl
    have hval : ((NijenhuisDeformed.ofDeformed (cyclicShearNijenhuis ℂ)).symm
        ((cyclicShearCompatibleNS ℂ).leftOp u u)).2 = 1 := by
      change (⁅cyclicShearNijenhuis ℂ (CyclicLeibniz.mk (1 : ℂ) 0),
        CyclicLeibniz.mk (1 : ℂ) 0⁆).2 = 1
      change (1 : ℂ) * 1 = 1; ring
    rw [hu] at hval; exact zero_ne_one hval
  · intro hm
    have hu : (cyclicShearCompatibleNS ℂ).midOp u u = 0 := by rw [hm]; rfl
    have hval : ((NijenhuisDeformed.ofDeformed (cyclicShearNijenhuis ℂ)).symm
        ((cyclicShearCompatibleNS ℂ).midOp u u)).2 = -1 := by
      change (-cyclicShearNijenhuis ℂ ⁅CyclicLeibniz.mk (1 : ℂ) 0,
        CyclicLeibniz.mk (1 : ℂ) 0⁆).2 = -1
      change -(0 + (1 : ℂ) * 1) = -1; ring
    rw [hu] at hval; exact one_ne_zero (α := ℂ) (neg_eq_zero.mp hval.symm)

end ComplexBenchmark

end Papers.arxiv_2102_09752

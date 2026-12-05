module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lance Tan, Virgilio Sison,
   "Quaternions over Galois rings and their codes", arXiv:2109.00735 (v1),
   https://arxiv.org/abs/2109.00735. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.Algebra.Quaternion.Split
public import TauCeti.Algebra.Quaternion.SymbolEquiv
public import TauCeti.Data.ZMod.SumSquares
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.BinaryForm

/-!
# Quaternion Rings over Residue Class Rings and One-Sided Block Codes

This module formalizes Section 2.4 (Quaternion rings) and Section 2.5 (One-sided block codes) of
Pierre Lance A. Tan and Virgilio P. Sison, *Quaternions over Galois rings and their codes*
(`arXiv:2109.00735v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_00735.QuaternionRing`, `Papers.arxiv_2109_00735.HamiltonQuaternionRing`,
  `Papers.arxiv_2109_00735.SplitLanczosQuaternionRing`, `Papers.arxiv_2109_00735.quatI`,
  `Papers.arxiv_2109_00735.quatJ`, `Papers.arxiv_2109_00735.quatK`:
  the quaternion ring $\mathcal{H}_{a,b}(R) = \mathbb{H}[R, a, 0, b]$, Hamilton's quaternion ring
  $\mathcal{H}(R) = \mathcal{H}_{-1,-1}(R)$, the split/Lanczos quaternion ring
  $\mathcal{L}(R) = \mathcal{H}_{1,1}(R)$, and standard basis units $\{i, j, k\}$.
* `Papers.arxiv_2109_00735.quatRightMulNegFirstEquiv`,
  `Papers.arxiv_2109_00735.exists_sq_sub_mul_sq_eq_zmod`,
  `Papers.arxiv_2109_00735.exists_sq_add_sq_eq_zmod_of_not_four_dvd`,
  `Papers.arxiv_2109_00735.exists_sq_add_sq_eq_zmod_iff_of_four_dvd`:
  symbol equivalences and binary quadratic / sum-of-two-squares representations of units in
  $\mathbb{Z}_n$.
* `Papers.arxiv_2109_00735.quaternionRing_zmod_iso_hamilton_or_lanczos`,
  `Papers.arxiv_2109_00735.quaternionRing_zmod_algEquiv_hamilton_iff_of_four_dvd`,
  `Papers.arxiv_2109_00735.quaternionRing_zmod_ringEquiv_hamilton_iff_of_four_dvd`,
  `Papers.arxiv_2109_00735.quaternionRing_zmod_algEquiv_lanczos_iff_of_four_dvd`,
  `Papers.arxiv_2109_00735.quaternionRing_zmod_ringEquiv_lanczos_iff_of_four_dvd`,
  `Papers.arxiv_2109_00735.quaternionRing_zmod_algEquiv_matrix_iff_odd`,
  `Papers.arxiv_2109_00735.quaternionRing_zmod_ringEquiv_matrix_iff_odd`:
  classification of $\mathcal{H}_{a,b}(\mathbb{Z}_n)$ up to algebra and ring isomorphism and the
  matrix-ring characterization $\mathcal{H}_{a,b}(\mathbb{Z}_n) \cong M_2(\mathbb{Z}_n) \iff n$
  is odd (Section 2.4, Theorem 2.2).
* `Papers.arxiv_2109_00735.all_quaternionRing_zmod_iso_iff_not_four_dvd`,
  `Papers.arxiv_2109_00735.all_quaternionRing_zmod_prime_pow_iso_iff`,
  `Papers.arxiv_2109_00735.counterexample_corollary_2_3_mod_six`:
  characterization of when all quaternion rings $\mathcal{H}_{a,b}(\mathbb{Z}_n)$,
  $\mathcal{H}(\mathbb{Z}_n)$, and $\mathcal{L}(\mathbb{Z}_n)$ coincide (`¬ (4 ∣ n)`, which for a
  prime power $n = p^r$ is equivalent to $n$ odd or $n = 2$), together with the composite
  witness $n = 6$ (Section 2.4, Corollary 2.3).
* `Papers.arxiv_2109_00735.BlockCode`, `Papers.arxiv_2109_00735.LeftLinearBlockCode`,
  `Papers.arxiv_2109_00735.RightLinearBlockCode`,
  `Papers.arxiv_2109_00735.IsTwoSidedLinearBlockCode`,
  `Papers.arxiv_2109_00735.leftCodeOfGeneratorMatrix`,
  `Papers.arxiv_2109_00735.rightCodeOfGeneratorMatrix`,
  `Papers.arxiv_2109_00735.IsLeftGeneratorMatrix`,
  `Papers.arxiv_2109_00735.IsFreeLeftCodeOfRank`,
  `Papers.arxiv_2109_00735.IsFreeRightCodeOfRank`, `Papers.arxiv_2109_00735.codeRate`:
  one-sided and two-sided block codes, generator matrices, free codes, and code rate (Section 2.5).
* `Papers.arxiv_2109_00735.wordWeight`, `Papers.arxiv_2109_00735.wordDist`,
  `Papers.arxiv_2109_00735.minCodeWeight`, `Papers.arxiv_2109_00735.minCodeDist`,
  `Papers.arxiv_2109_00735.minCodeDist_eq_minCodeWeight_leftLinear`,
  `Papers.arxiv_2109_00735.minCodeDist_eq_minCodeWeight_rightLinear`,
  `Papers.arxiv_2109_00735.singleton_bound_ncard`,
  `Papers.arxiv_2109_00735.singleton_bound_logb`:
  coordinate-wise weights, minimum distance equals minimum weight for linear codes, and the
  Singleton bound $d_H \le n - \log_m(|C|) + 1$ (Section 2.5, Equation (10)).
* `Papers.arxiv_2109_00735.quasiCyclicShift`, `Papers.arxiv_2109_00735.IsQuasiCyclicCode`,
  `Papers.arxiv_2109_00735.IsCyclicBlockCode`,
  `Papers.arxiv_2109_00735.isQuasiCyclicCode_one_iff_isCyclicBlockCode`:
  cyclic and $\ell$-quasi-cyclic block codes (Section 2.5).

## Source correspondence

* Section 2.4 (lines 113–130): `QuaternionRing`, `HamiltonQuaternionRing`,
  `SplitLanczosQuaternionRing`, Theorem 2.2, and Corollary 2.3.
* Section 2.5 (lines 131–145): `BlockCode`, `LeftLinearBlockCode`, `RightLinearBlockCode`,
  `wordWeight`, `minCodeWeight`, `minCodeDist`, Equation (10) (`singleton_bound_logb`),
  `IsCyclicBlockCode`, and `IsQuasiCyclicCode`.

## Formalization notes

* Theorem 2.2 (`main.tex:123-125`): the $a \equiv b \equiv -1 \pmod 4$ condition is well-defined on
  $\mathbb{Z}_n$ and characterizes $\mathcal{H}_{a,b}(\mathbb{Z}_n) \cong \mathcal{H}(\mathbb{Z}_n)$
  iff $4 \mid n$ (`quaternionRing_zmod_ringEquiv_hamilton_iff_of_four_dvd`); for $4 \nmid n$ (e.g.
  $n = 3$, `counterexample_theorem_2_2_mod_three`), all $\mathcal{H}_{a,b}(\mathbb{Z}_n)$ are
  isomorphic (`all_quaternionRing_zmod_iso_iff_not_four_dvd`).
* Corollary 2.3 (`main.tex:127-129`) states $\mathcal{H}_{a,b}(\mathbb{Z}_n) \cong
  \mathcal{H}(\mathbb{Z}_n) \cong \mathcal{L}(\mathbb{Z}_n) \iff n$ odd or $n = 2$. The exact
  condition on positive $n$ is $4 \nmid n$ (`all_quaternionRing_zmod_iso_iff_not_four_dvd`),
  matching odd/$2$ on prime powers (`all_quaternionRing_zmod_prime_pow_iso_iff`) and refuted at
  $n = 6$ (`counterexample_corollary_2_3_mod_six`).
-/

public section

open scoped Matrix Quaternion
open Finset

namespace Papers.arxiv_2109_00735

/-! ### Section 2.4: Quaternion rings -/

section QuaternionRingDefs

/-- The quaternion ring $\mathcal{H}_{a,b}(R)$ over a commutative ring $R$ with parameters
$a, b \in R$, realized on Mathlib's canonical `QuaternionAlgebra R a 0 b`. -/
abbrev QuaternionRing (R : Type*) [CommRing R] (a b : R) : Type _ := QuaternionAlgebra R a 0 b

/-- Hamilton's quaternion ring $\mathcal{H}(R) = \mathcal{H}_{-1,-1}(R)$ over a commutative
ring $R$. -/
abbrev HamiltonQuaternionRing (R : Type*) [CommRing R] : Type _ := QuaternionAlgebra R (-1) 0 (-1)

/-- The split (Lanczos) quaternion ring $\mathcal{L}(R) = \mathcal{H}_{1,1}(R)$ over a commutative
ring $R$. -/
abbrev SplitLanczosQuaternionRing (R : Type*) [CommRing R] : Type _ := QuaternionAlgebra R 1 0 1

variable {R : Type*} [CommRing R] {a b : R}

/-- The first imaginary basis unit $i = \langle 0, 1, 0, 0 \rangle \in \mathcal{H}_{a,b}(R)$. -/
def quatI : QuaternionRing R a b := ⟨0, 1, 0, 0⟩

/-- The second imaginary basis unit $j = \langle 0, 0, 1, 0 \rangle \in \mathcal{H}_{a,b}(R)$. -/
def quatJ : QuaternionRing R a b := ⟨0, 0, 1, 0⟩

/-- The third imaginary basis unit $k = \langle 0, 0, 0, 1 \rangle \in \mathcal{H}_{a,b}(R)$. -/
def quatK : QuaternionRing R a b := ⟨0, 0, 0, 1⟩

/-- Defining equation for `quatI`. -/
theorem quatI_def : (quatI : QuaternionRing R a b) = ⟨0, 1, 0, 0⟩ := by rfl

/-- Defining equation for `quatJ`. -/
theorem quatJ_def : (quatJ : QuaternionRing R a b) = ⟨0, 0, 1, 0⟩ := by rfl

/-- Defining equation for `quatK`. -/
theorem quatK_def : (quatK : QuaternionRing R a b) = ⟨0, 0, 0, 1⟩ := by rfl

/-- In $\mathcal{H}_{a,b}(R)$, $i \cdot i = a$. -/
@[simp, grind =]
theorem quatI_mul_quatI :
    (quatI : QuaternionRing R a b) * quatI = algebraMap R (QuaternionRing R a b) a := by
  ext <;> simp [quatI]

/-- In $\mathcal{H}_{a,b}(R)$, $i^2 = a$. -/
@[simp, grind =]
theorem quatI_sq : (quatI : QuaternionRing R a b) ^ 2 = algebraMap R (QuaternionRing R a b) a := by
  rw [sq, quatI_mul_quatI]

/-- In $\mathcal{H}_{a,b}(R)$, $j \cdot j = b$. -/
@[simp, grind =]
theorem quatJ_mul_quatJ :
    (quatJ : QuaternionRing R a b) * quatJ = algebraMap R (QuaternionRing R a b) b := by
  ext <;> simp [quatJ]

/-- In $\mathcal{H}_{a,b}(R)$, $j^2 = b$. -/
@[simp, grind =]
theorem quatJ_sq : (quatJ : QuaternionRing R a b) ^ 2 = algebraMap R (QuaternionRing R a b) b := by
  rw [sq, quatJ_mul_quatJ]

/-- In $\mathcal{H}_{a,b}(R)$, $k \cdot k = -a b$. -/
@[simp, grind =]
theorem quatK_mul_quatK :
    (quatK : QuaternionRing R a b) * quatK = -algebraMap R (QuaternionRing R a b) (a * b) := by
  ext <;> simp [quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $k^2 = -a b$. -/
@[simp, grind =]
theorem quatK_sq :
    (quatK : QuaternionRing R a b) ^ 2 = -algebraMap R (QuaternionRing R a b) (a * b) := by
  rw [sq, quatK_mul_quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $i j = k$. -/
@[simp, grind =]
theorem quatI_mul_quatJ : (quatI : QuaternionRing R a b) * quatJ = quatK := by
  ext <;> simp [quatI, quatJ, quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $j i = -k$. -/
@[simp, grind =]
theorem quatJ_mul_quatI : (quatJ : QuaternionRing R a b) * quatI = -quatK := by
  ext <;> simp [quatI, quatJ, quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $i k = a j$. -/
@[simp, grind =]
theorem quatI_mul_quatK : (quatI : QuaternionRing R a b) * quatK = a • quatJ := by
  ext <;> simp [quatI, quatJ, quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $k i = -a j$. -/
@[simp, grind =]
theorem quatK_mul_quatI : (quatK : QuaternionRing R a b) * quatI = -(a • quatJ) := by
  ext <;> simp [quatI, quatJ, quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $j k = -b i$. -/
@[simp, grind =]
theorem quatJ_mul_quatK : (quatJ : QuaternionRing R a b) * quatK = -(b • quatI) := by
  ext <;> simp [quatI, quatJ, quatK]

/-- In $\mathcal{H}_{a,b}(R)$, $k j = b i$. -/
@[simp, grind =]
theorem quatK_mul_quatJ : (quatK : QuaternionRing R a b) * quatJ = b • quatI := by
  ext <;> simp [quatI, quatJ, quatK]

/-- Expansion of any quaternion $x \in \mathcal{H}_{a,b}(R)$ as
$x_0 + x_1 i + x_2 j + x_3 k$. -/
theorem quaternionRing_eq_basis_sum (x : QuaternionRing R a b) :
    x = algebraMap R (QuaternionRing R a b) x.re + x.imI • quatI +
      x.imJ • quatJ + x.imK • quatK := by
  ext <;> simp [quatI, quatJ, quatK]

/-- Every commutator $x y - y x$ in $\mathcal{H}_{a,b}(R)$ is of the form $2 z$. -/
theorem exists_commutator_eq_two_mul (x y : QuaternionRing R a b) :
    ∃ z : QuaternionRing R a b, x * y - y * x = 2 * z := by
  refine ⟨⟨0, b * (x.imK * y.imJ - x.imJ * y.imK), a * (x.imI * y.imK - x.imK * y.imI),
    x.imI * y.imJ - x.imJ * y.imI⟩, ?_⟩
  rw [two_mul]; ext <;> simp <;> ring

end QuaternionRingDefs

/-! ### Symbol equivalences for quaternion rings over commutative rings -/

section SymbolEquivalences

variable {R : Type*} [CommRing R]

private def rightMulNegFirstBasis (a : Rˣ) (b : R) :
    QuaternionAlgebra.Basis ℍ[R,(a : R),0,-(a : R) * b] (a : R) 0 b where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, 0, ↑a⁻¹⟩
  k := ⟨0, 0, 1, 0⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by
    ext
    · dsimp
      calc
        0 * 0 + (a : R) * 0 * 0 + -(a : R) * b * 0 * 0 + 0 * (-(a : R) * b) * 0 * ↑a⁻¹ -
            (a : R) * (-(a : R) * b) * ↑a⁻¹ * ↑a⁻¹
            = ((a : R) * ↑a⁻¹) * ((a : R) * ↑a⁻¹) * b := by ring
        _ = b * 1 := by simp
    · simp
    · simp
    · simp
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp

private def rightMulNegFirstInvBasis (a : Rˣ) (b : R) :
    QuaternionAlgebra.Basis ℍ[R,(a : R),0,b] (a : R) 0 (-(a : R) * b) where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, 0, 1⟩
  k := ⟨0, 0, a, 0⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by ext <;> simp
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp

/-- For any unit $a \in R^\times$ and $b \in R$, exchanging the roles of $j$ and $k$ yields an
$R$-algebra isomorphism $\mathcal{H}_{a,b}(R) \simeq_{\text{alg}} \mathcal{H}_{a,-ab}(R)$. -/
def quatRightMulNegFirstEquiv (a : Rˣ) (b : R) :
    QuaternionRing R (a : R) b ≃ₐ[R] QuaternionRing R (a : R) (-(a : R) * b) :=
  AlgEquiv.ofAlgHom (rightMulNegFirstBasis a b).liftHom (rightMulNegFirstInvBasis a b).liftHom
    (by
      ext <;>
        simp [rightMulNegFirstBasis, rightMulNegFirstInvBasis, QuaternionAlgebra.Basis.lift])
    (by
      ext <;>
        simp [rightMulNegFirstBasis, rightMulNegFirstInvBasis, QuaternionAlgebra.Basis.lift])

/-- Over any commutative ring $R$, $\mathcal{H}_{1,1}(R) \simeq_{\text{alg}} \mathcal{H}_{1,-1}(R)$.
-/
def splitLanczosEquivOneNegOne : SplitLanczosQuaternionRing R ≃ₐ[R] QuaternionRing R 1 (-1) :=
  (quatRightMulNegFirstEquiv (1 : Rˣ) (1 : R)).trans
    (AlgEquiv.cast (A := fun t ↦ QuaternionRing R 1 t) (by simp))

/-- Over any commutative ring $R$, $\mathcal{H}_{-1,1}(R) \simeq_{\text{alg}} \mathcal{H}_{1,1}(R)$.
-/
def negOneOneEquivSplitLanczos : QuaternionRing R (-1) 1 ≃ₐ[R] SplitLanczosQuaternionRing R :=
  (QuaternionAlgebra.swapEquiv (-1 : R) (1 : R)).trans splitLanczosEquivOneNegOne.symm

/-- If $x^2 - a y^2 = u$ for a unit $u \in R^\times$, then $\langle x, y \rangle$ is a unit of
`QuadraticAlgebra R a 0` of norm $u$, inducing an $R$-algebra equivalence
$\mathcal{H}_{a, u c}(R) \simeq_{\text{alg}} \mathcal{H}_{a, c}(R)$. -/
def quatNormMulEquivOfSqSubMulSq (a c : R) (u : Rˣ) (x y : R)
    (hxy : x ^ 2 - a * y ^ 2 = (u : R)) :
    QuaternionRing R a ((u : R) * c) ≃ₐ[R] QuaternionRing R a c := by
  let z : (QuadraticAlgebra R a 0)ˣ :=
    { val := ⟨x, y⟩
      inv := ⟨x * ↑u⁻¹, -y * ↑u⁻¹⟩
      val_inv := by
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
          rw [show x * (x * ↑u⁻¹) + a * y * (-y * ↑u⁻¹) = (x ^ 2 - a * y ^ 2) * ↑u⁻¹ by ring,
            hxy, Units.mul_inv]
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; ring
      inv_val := by
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
          rw [show x * ↑u⁻¹ * x + a * (-y * ↑u⁻¹) * y = (x ^ 2 - a * y ^ 2) * ↑u⁻¹ by ring,
            hxy, Units.mul_inv]
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; ring }
  have hnorm : (z : QuadraticAlgebra R a 0).norm * c = (u : R) * c := by
    rw [QuadraticAlgebra.norm_def]; dsimp [z]
    rw [show x * x + 0 * x * y - a * y * y = x ^ 2 - a * y ^ 2 by ring, hxy]
  exact (AlgEquiv.cast (A := fun t ↦ QuaternionRing R a t) hnorm.symm).trans
    (TauCeti.QuaternionAlgebra.normMulEquiv a 0 c z)

end SymbolEquivalences

/-! ### Binary quadratic and sum-of-two-squares representations of units in $\mathbb{Z}_n$ -/

section ZModUnitRepresentations

/-- For every odd prime power $p^k$ and any units $a, c \in (\mathbb{Z}_{p^k})^\times$, the binary
quadratic equation $x^2 - a y^2 = c$ is solvable in $\mathbb{Z}_{p^k}$. -/
theorem exists_sq_sub_mul_sq_eq_of_isUnit_odd_prime_pow (p k : ℕ) [Fact p.Prime]
    (hp : Odd p) (a c : (ZMod (p ^ k))ˣ) :
    ∃ x y : ZMod (p ^ k), x ^ 2 - (a : ZMod (p ^ k)) * y ^ 2 = (c : ZMod (p ^ k)) := by
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  · have : NeZero k := ⟨hk⟩
    let : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let : IsArtinianRing (ZMod (p ^ k)) := isArtinian_of_finite
    let : Finite (IsLocalRing.ResidueField (ZMod (p ^ k))) :=
      Finite.of_surjective (IsLocalRing.residue _) IsLocalRing.residue_surjective
    have htwo : IsUnit (2 : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime (2 : ℕ) (p ^ k)).mpr
        ((Nat.coprime_two_left.mpr hp).pow_right k)
    obtain ⟨x, y, hxy⟩ := TauCeti.exists_mul_sq_add_mul_sq_eq_of_isUnit
      htwo (a := 1) (b := -(a : ZMod (p ^ k))) isUnit_one a.isUnit.neg c.isUnit
    exact ⟨x, y, by linear_combination hxy⟩

/-- Henselian lifting modulo $2^k$ in $\mathbb{Z}$: every integer $v \equiv 1 \pmod 8$ is a square
modulo $2^k$ for all $k \in \mathbb{N}$. -/
private theorem exists_int_sq_sub_dvd_two_pow (k : ℕ) {v : ℤ} (hv : v % 8 = 1) :
    ∃ x : ℤ, x % 2 = 1 ∧ ((2 : ℤ) ^ k ∣ x ^ 2 - v) := by
  induction k with
  | zero => exact ⟨1, by decide, one_dvd _⟩
  | succ k ih =>
    rcases ih with ⟨x, hxodd, m, hm⟩
    rcases k with _ | _ | k
    · exact ⟨1, by decide, (1 - v) / 2, by omega⟩
    · exact ⟨1, by decide, (1 - v) / 4, by omega⟩
    · by_cases hk0 : k = 0
      · subst hk0; exact ⟨1, by decide, (1 - v) / 8, by omega⟩
      · let x' : ℤ := x + m * (2 : ℤ) ^ (k + 1)
        have hpow1 : m * (2 : ℤ) ^ (k + 1) = 2 * (m * (2 : ℤ) ^ k) := by rw [pow_succ']; ring
        have hx'odd : x' % 2 = 1 := by dsimp [x']; rw [hpow1]; omega
        have h2k : (2 : ℤ) * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) := by rw [← pow_succ']
        have h2k2 :
            (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ k := by
          rw [← pow_add, ← pow_add, show (k + 1) + (k + 1) = (k + 2) + k by omega]
        have hsq : x' ^ 2 - v =
            (2 : ℤ) ^ (k + 2) * (m * (1 + x) + m ^ 2 * (2 : ℤ) ^ k) := by
          calc
            x' ^ 2 - v = (x ^ 2 - v) + x * m * ((2 : ℤ) * (2 : ℤ) ^ (k + 1)) +
                m ^ 2 * ((2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1)) := by dsimp [x']; ring
            _ = (2 : ℤ) ^ (k + 2) * m + x * m * (2 : ℤ) ^ (k + 2) +
                m ^ 2 * ((2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ k) := by rw [hm, h2k, h2k2]
            _ = (2 : ℤ) ^ (k + 2) * (m * (1 + x) + m ^ 2 * (2 : ℤ) ^ k) := by ring
        have heven : (2 : ℤ) ∣ m * (1 + x) + m ^ 2 * (2 : ℤ) ^ k := by
          have h1x : (2 : ℤ) ∣ 1 + x := by omega
          have hk2 : (2 : ℤ) ∣ (2 : ℤ) ^ k := by
            rw [show k = (k - 1) + 1 by omega, pow_succ']
            exact dvd_mul_right 2 _
          exact dvd_add (dvd_mul_of_dvd_right h1x m) (dvd_mul_of_dvd_right hk2 (m ^ 2))
        rcases heven with ⟨q, hq⟩
        refine ⟨x', hx'odd, q, ?_⟩
        rw [hsq, hq, pow_succ]; ring

/-- Over $\mathbb{Z}_{2^k}$, for any units $a, c \in (\mathbb{Z}_{2^k})^\times$ such that
$c \equiv 1 \pmod 4$ when $k \ge 2$, there exist $x, y \in \mathbb{Z}_{2^k}$ with
$x^2 - a y^2 = c$. -/
theorem exists_sq_sub_mul_sq_eq_zmod_two_pow (k : ℕ) (a c : (ZMod (2 ^ k))ˣ)
    (hc : ∀ hk : 2 ≤ k,
      ZMod.castHom (pow_dvd_pow 2 hk) (ZMod 4) (c : ZMod (2 ^ k)) = 1) :
    ∃ x y : ZMod (2 ^ k), x ^ 2 - (a : ZMod (2 ^ k)) * y ^ 2 = (c : ZMod (2 ^ k)) := by
  rcases k with _ | _ | k
  · have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr rfl
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  · refine ⟨1, 0, ?_⟩
    have hc1 : (c : ZMod 2) = 1 := by fin_cases c; rfl
    simp [hc1]
  · have hk2 : 2 ≤ k + 2 := by omega
    have hc4 := hc hk2
    let a_int : ℤ := ((a : ZMod (2 ^ (k + 2))).val : ℤ)
    let c_int : ℤ := ((c : ZMod (2 ^ (k + 2))).val : ℤ)
    have ha_cop : Nat.Coprime (a : ZMod (2 ^ (k + 2))).val (2 ^ (k + 2)) :=
      (ZMod.isUnit_iff_coprime (a : ZMod (2 ^ (k + 2))).val (2 ^ (k + 2))).mp (by simp)
    have ha_odd : a_int % 2 = 1 := by
      have hcop2 : Nat.Coprime (a : ZMod (2 ^ (k + 2))).val 2 :=
        ha_cop.coprime_dvd_right (dvd_pow_self 2 (by omega))
      have hodd : (a : ZMod (2 ^ (k + 2))).val % 2 = 1 :=
        Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop2)
      omega
    have hc_mod4 : c_int % 4 = 1 := by
      have : Fact (1 < 4) := ⟨by decide⟩
      have hval : ((c : ZMod (2 ^ (k + 2))).val : ZMod 4) = 1 := by
        rw [← map_natCast (ZMod.castHom (pow_dvd_pow 2 hk2) (ZMod 4)),
          ZMod.natCast_zmod_val, hc4]
      have h4 : (c : ZMod (2 ^ (k + 2))).val % 4 = 1 := by
        have hcongr := congrArg ZMod.val hval
        rwa [ZMod.val_natCast, ZMod.val_one] at hcongr
      omega
    have hcases : c_int % 8 = 1 ∨ (c_int + 4 * a_int) % 8 = 1 := by omega
    rcases hcases with h1 | h5
    · obtain ⟨x, -, hx⟩ := exists_int_sq_sub_dvd_two_pow (k + 2) h1
      refine ⟨(x : ZMod (2 ^ (k + 2))), 0, ?_⟩
      have hcast : ((x ^ 2 - c_int : ℤ) : ZMod (2 ^ (k + 2))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - c_int) (2 ^ (k + 2))).mpr
          (by simpa using hx)
      have hcint_cast : (c_int : ZMod (2 ^ (k + 2))) = (c : ZMod (2 ^ (k + 2))) := by simp [c_int]
      simp only [Int.cast_sub, Int.cast_pow, hcint_cast, sub_eq_zero] at hcast
      simp [hcast]
    · obtain ⟨x, -, hx⟩ := exists_int_sq_sub_dvd_two_pow (k + 2) h5
      refine ⟨(x : ZMod (2 ^ (k + 2))), 2, ?_⟩
      have hcast : ((x ^ 2 - (c_int + 4 * a_int) : ℤ) : ZMod (2 ^ (k + 2))) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ (k + 2))).mpr (by simpa using hx)
      have hcint_cast : (c_int : ZMod (2 ^ (k + 2))) = (c : ZMod (2 ^ (k + 2))) := by simp [c_int]
      have haint_cast : (a_int : ZMod (2 ^ (k + 2))) = (a : ZMod (2 ^ (k + 2))) := by simp [a_int]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        hcint_cast, haint_cast] at hcast
      linear_combination hcast

/-- Combining solutions to $x^2 - a y^2 = c$ across coprime factors $m \cdot n = N$ via the
Chinese Remainder Theorem. -/
private theorem exists_sq_sub_mul_sq_of_mul_eq {N m n : ℕ} (hmul : m * n = N)
    (hcop : Nat.Coprime m n) (a c : ZMod N)
    (hm : ∃ x y : ZMod m,
      x ^ 2 - ZMod.castHom ⟨n, hmul.symm⟩ (ZMod m) a * y ^ 2 =
        ZMod.castHom ⟨n, hmul.symm⟩ (ZMod m) c)
    (hn : ∃ x y : ZMod n,
      x ^ 2 - ZMod.castHom ⟨m, by rw [mul_comm, hmul]⟩ (ZMod n) a * y ^ 2 =
        ZMod.castHom ⟨m, by rw [mul_comm, hmul]⟩ (ZMod n) c) :
    ∃ x y : ZMod N, x ^ 2 - a * y ^ 2 = c := by
  subst hmul
  rcases hm with ⟨xm, ym, hxm⟩
  rcases hn with ⟨xn, yn, hxn⟩
  let e := ZMod.chineseRemainder hcop
  have hfst : ∀ z : ZMod (m * n),
      (e z).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) z :=
    DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) _)
  have hsnd : ∀ z : ZMod (m * n),
      (e z).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) z :=
    DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) _)
  refine ⟨e.symm (xm, xn), e.symm (ym, yn), e.injective ?_⟩
  simp only [map_sub, map_pow, map_mul, RingEquiv.apply_symm_apply]
  ext
  · simp only [sq, Prod.fst_sub, Prod.fst_mul, hfst]
    simpa only [sq] using hxm
  · simp only [sq, Prod.snd_sub, Prod.snd_mul, hsnd]
    simpa only [sq] using hxn

/-- For any odd modulus $m$ and any units $a, c \in (\mathbb{Z}_m)^\times$, the binary quadratic
equation $x^2 - a y^2 = c$ is solvable in $\mathbb{Z}_m$. -/
theorem exists_sq_sub_mul_sq_eq_zmod_of_odd :
    ∀ {m : ℕ}, Odd m → ∀ a c : (ZMod m)ˣ,
      ∃ x y : ZMod m, x ^ 2 - (a : ZMod m) * y ^ 2 = (c : ZMod m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hodd a c
    by_cases hm1 : m = 1
    · subst hm1
      have : Subsingleton (ZMod 1) := inferInstance
      exact ⟨0, 0, Subsingleton.elim _ _⟩
    · have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
      let p := m.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hm1
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      let k := m.factorization p
      have hk_pos : 0 < k := hp_prime.factorization_pos_of_dvd hm0 hp_dvd
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      let m' := m / p ^ k
      have hmul : p ^ k * m' = m := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime (p ^ k) m' :=
        (Nat.coprime_ordCompl hp_prime hm0).pow_left k
      have hm'_lt : m' < m :=
        Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (one_lt_pow₀ hp_prime.one_lt hk_pos.ne')
      have hm'_odd : Odd m' := hodd.of_dvd_nat ⟨p ^ k, by rw [mul_comm, hmul]⟩
      let π₁ : ZMod m →+* ZMod (p ^ k) := ZMod.castHom ⟨m', hmul.symm⟩ (ZMod (p ^ k))
      let π₂ : ZMod m →+* ZMod m' :=
        ZMod.castHom ⟨p ^ k, by rw [mul_comm, hmul]⟩ (ZMod m')
      exact exists_sq_sub_mul_sq_of_mul_eq hmul hcop (a : ZMod m) (c : ZMod m)
        (exists_sq_sub_mul_sq_eq_of_isUnit_odd_prime_pow p k hp_odd
          (Units.map π₁.toMonoidHom a) (Units.map π₁.toMonoidHom c))
        (ih m' hm'_lt hm'_odd
          (Units.map π₂.toMonoidHom a) (Units.map π₂.toMonoidHom c))

/-- For any positive integer $n$ and any units $a, c \in (\mathbb{Z}_n)^\times$ such that
$c \equiv 1 \pmod 4$ whenever $4 \mid n$, there exist $x, y \in \mathbb{Z}_n$ satisfying
$x^2 - a y^2 = c$. -/
theorem exists_sq_sub_mul_sq_eq_zmod {n : ℕ} [NeZero n] (a c : (ZMod n)ˣ)
    (hc : ∀ h4 : 4 ∣ n, ZMod.castHom h4 (ZMod 4) (c : ZMod n) = 1) :
    ∃ x y : ZMod n, x ^ 2 - (a : ZMod n) * y ^ 2 = (c : ZMod n) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  let k := n.factorization 2
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  let m := n / 2 ^ k
  have hmul : 2 ^ k * m = n := Nat.mul_div_cancel' h2k_dvd
  have hcop2 : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hn0
  have hcop : Nat.Coprime (2 ^ k) m := hcop2.pow_left k
  have hm_odd : Odd m := Nat.coprime_two_left.mp hcop2
  let π₁ : ZMod n →+* ZMod (2 ^ k) := ZMod.castHom ⟨m, hmul.symm⟩ (ZMod (2 ^ k))
  let π₂ : ZMod n →+* ZMod m :=
    ZMod.castHom ⟨2 ^ k, by rw [mul_comm, hmul]⟩ (ZMod m)
  have hc_two : ∀ hk : 2 ≤ k,
      ZMod.castHom (pow_dvd_pow 2 hk) (ZMod 4)
        (Units.map π₁.toMonoidHom c : ZMod (2 ^ k)) = 1 := by
    intro hk
    have h4 : 4 ∣ n := dvd_trans (pow_dvd_pow 2 hk) h2k_dvd
    have hhom :
        (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod 4)).comp π₁ = ZMod.castHom h4 (ZMod 4) :=
      RingHom.ext_zmod _ _
    exact DFunLike.congr_fun hhom (c : ZMod n) |>.trans (hc h4)
  exact exists_sq_sub_mul_sq_of_mul_eq hmul hcop (a : ZMod n) (c : ZMod n)
    (exists_sq_sub_mul_sq_eq_zmod_two_pow k
      (Units.map π₁.toMonoidHom a) (Units.map π₁.toMonoidHom c) hc_two)
    (exists_sq_sub_mul_sq_eq_zmod_of_odd hm_odd
      (Units.map π₂.toMonoidHom a) (Units.map π₂.toMonoidHom c))

/-- When $4 \nmid n$, every unit $u \in (\mathbb{Z}_n)^\times$ is a sum of two squares in
$\mathbb{Z}_n$. -/
theorem exists_sq_add_sq_eq_zmod_of_not_four_dvd {n : ℕ} [NeZero n] (h4 : ¬ (4 ∣ n))
    (u : (ZMod n)ˣ) : ∃ x y : ZMod n, x ^ 2 + y ^ 2 = (u : ZMod n) := by
  obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_eq_zmod (-1 : (ZMod n)ˣ) u (fun h ↦ absurd h h4)
  exact ⟨x, y, by simpa using hxy⟩

/-- In $\mathbb{Z}_4$, every unit is either $1$ or $-1$. -/
theorem zmod_four_unit_eq_one_or_neg_one (u : (ZMod 4)ˣ) :
    (u : ZMod 4) = 1 ∨ (u : ZMod 4) = -1 := by fin_cases u <;> decide

/-- In $\mathbb{Z}_4$, no sum of two squares equals $-1$. -/
theorem zmod_four_sq_add_sq_ne_neg_one (x y : ZMod 4) : x ^ 2 + y ^ 2 ≠ -1 := by
  fin_cases x <;> fin_cases y <;> decide

/-- When $4 \mid n$, a unit $u \in (\mathbb{Z}_n)^\times$ is a sum of two squares in
$\mathbb{Z}_n$ if and only if $u \equiv 1 \pmod 4$. -/
theorem exists_sq_add_sq_eq_zmod_iff_of_four_dvd {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (u : (ZMod n)ˣ) :
    (∃ x y : ZMod n, x ^ 2 + y ^ 2 = (u : ZMod n)) ↔
      ZMod.castHom h4 (ZMod 4) (u : ZMod n) = 1 := by
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ?_, fun hu1 ↦ ?_⟩
  · let π := ZMod.castHom h4 (ZMod 4)
    have hπ : π x ^ 2 + π y ^ 2 = π (u : ZMod n) := by
      simpa [map_add, map_pow] using congrArg π hxy
    rcases zmod_four_unit_eq_one_or_neg_one (Units.map π.toMonoidHom u) with h1 | hneg1
    · exact h1
    · exact absurd (hπ.trans hneg1) (zmod_four_sq_add_sq_ne_neg_one (π x) (π y))
  · obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_eq_zmod (-1 : (ZMod n)ˣ) u (fun _ ↦ hu1)
    exact ⟨x, y, by simpa using hxy⟩

/-- When $4 \mid n$ and a unit $u \in (\mathbb{Z}_n)^\times$ is not congruent to $1 \pmod 4$,
we have $u \equiv -1 \pmod 4$ and $-u$ is a sum of two squares in $\mathbb{Z}_n$. -/
theorem zmod_neg_unit_eq_sq_add_sq_of_four_dvd {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (u : (ZMod n)ˣ) (hu : ZMod.castHom h4 (ZMod 4) (u : ZMod n) ≠ 1) :
    ZMod.castHom h4 (ZMod 4) (u : ZMod n) = -1 ∧
      ∃ x y : ZMod n, x ^ 2 + y ^ 2 = -(u : ZMod n) := by
  let π := ZMod.castHom h4 (ZMod 4)
  have hneg1 : π (u : ZMod n) = -1 := by
    rcases zmod_four_unit_eq_one_or_neg_one (Units.map π.toMonoidHom u) with h1 | hneg1
    · exact absurd h1 hu
    · exact hneg1
  have hnegu : π ((-u : (ZMod n)ˣ) : ZMod n) = 1 := by simp [hneg1]
  exact ⟨hneg1, (exists_sq_add_sq_eq_zmod_iff_of_four_dvd h4 (-u)).mpr hnegu⟩

end ZModUnitRepresentations

/-! ### Structure of quaternion rings over $\mathbb{Z}_n$ -/

section ZModQuaternionStructure

/-- Single-parameter reduction in $\mathbb{Z}_n$: if $c \equiv 1 \pmod 4$ whenever $4 \mid n$, then
$\mathcal{H}_{a,c}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{H}_{a,1}(\mathbb{Z}_n)$. -/
theorem nonempty_quaternionRing_zmod_algEquiv_right_one {n : ℕ} [NeZero n]
    (a c : (ZMod n)ˣ) (hc : ∀ h4 : 4 ∣ n, ZMod.castHom h4 (ZMod 4) (c : ZMod n) = 1) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (c : ZMod n) ≃ₐ[ZMod n]
      QuaternionRing (ZMod n) (a : ZMod n) 1) := by
  obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_eq_zmod a c hc
  exact ⟨(AlgEquiv.cast (A := fun t ↦ QuaternionRing (ZMod n) (a : ZMod n) t)
    (mul_one (c : ZMod n)).symm).trans
    (quatNormMulEquivOfSqSubMulSq (a : ZMod n) 1 c x y hxy)⟩

/-- Single-parameter reduction in $\mathbb{Z}_n$: if $-c \equiv 1 \pmod 4$ whenever $4 \mid n$, then
$\mathcal{H}_{a,c}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{H}_{a,-1}(\mathbb{Z}_n)$. -/
theorem nonempty_quaternionRing_zmod_algEquiv_right_neg_one {n : ℕ} [NeZero n]
    (a c : (ZMod n)ˣ)
    (hc : ∀ h4 : 4 ∣ n, ZMod.castHom h4 (ZMod 4) ((-c : (ZMod n)ˣ) : ZMod n) = 1) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (c : ZMod n) ≃ₐ[ZMod n]
      QuaternionRing (ZMod n) (a : ZMod n) (-1)) := by
  obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_eq_zmod a (-c) hc
  have hmul : ((-c : (ZMod n)ˣ) : ZMod n) * (-1) = (c : ZMod n) := by simp
  exact ⟨(AlgEquiv.cast (A := fun t ↦ QuaternionRing (ZMod n) (a : ZMod n) t) hmul.symm).trans
    (quatNormMulEquivOfSqSubMulSq (a : ZMod n) (-1) (-c) x y hxy)⟩

/-- Over $\mathbb{Z}_n$, for any unit $a \in (\mathbb{Z}_n)^\times$,
$\mathcal{H}_{1,a}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{L}(\mathbb{Z}_n)$. -/
theorem nonempty_quaternionRing_zmod_one_left_algEquiv_lanczos {n : ℕ} [NeZero n]
    (a : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) 1 (a : ZMod n) ≃ₐ[ZMod n]
      SplitLanczosQuaternionRing (ZMod n)) := by
  by_cases h4 : 4 ∣ n
  · let π := ZMod.castHom h4 (ZMod 4)
    rcases zmod_four_unit_eq_one_or_neg_one (Units.map π.toMonoidHom a) with ha1 | haneg1
    · exact nonempty_quaternionRing_zmod_algEquiv_right_one (1 : (ZMod n)ˣ) a (fun _ ↦ ha1)
    · have haneg1' :
          ∀ h4' : 4 ∣ n, ZMod.castHom h4' (ZMod 4) ((-a : (ZMod n)ˣ) : ZMod n) = 1 := by
        intro _; change π (a : ZMod n) = -1 at haneg1; change π ((-a : (ZMod n)ˣ) : ZMod n) = 1
        rw [Units.val_neg, map_neg, haneg1, neg_neg]
      obtain ⟨e⟩ := nonempty_quaternionRing_zmod_algEquiv_right_neg_one (1 : (ZMod n)ˣ) a haneg1'
      exact ⟨e.trans splitLanczosEquivOneNegOne.symm⟩
  · exact nonempty_quaternionRing_zmod_algEquiv_right_one (1 : (ZMod n)ˣ) a
      (fun h ↦ absurd h h4)

/-- When $4 \nmid n$, every quaternion ring $\mathcal{H}_{a,b}(\mathbb{Z}_n)$ with units
$a, b \in (\mathbb{Z}_n)^\times$ is isomorphic as a $\mathbb{Z}_n$-algebra to
$\mathcal{L}(\mathbb{Z}_n)$. -/
theorem nonempty_quaternionRing_zmod_algEquiv_lanczos_of_not_four_dvd {n : ℕ} [NeZero n]
    (h4 : ¬ (4 ∣ n)) (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      SplitLanczosQuaternionRing (ZMod n)) := by
  obtain ⟨e₁⟩ := nonempty_quaternionRing_zmod_algEquiv_right_one a b (fun h ↦ absurd h h4)
  obtain ⟨e₂⟩ := nonempty_quaternionRing_zmod_one_left_algEquiv_lanczos a
  exact ⟨e₁.trans ((QuaternionAlgebra.swapEquiv (a : ZMod n) 1).trans e₂)⟩

/-- When $4 \mid n$ and $a \equiv b \equiv -1 \pmod 4$,
$\mathcal{H}_{a,b}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{H}(\mathbb{Z}_n)$. -/
theorem nonempty_quaternionRing_zmod_algEquiv_hamilton_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (a b : (ZMod n)ˣ)
    (ha : ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1)
    (hb : ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      HamiltonQuaternionRing (ZMod n)) := by
  have hna : ∀ h4' : 4 ∣ n, ZMod.castHom h4' (ZMod 4) ((-a : (ZMod n)ˣ) : ZMod n) = 1 := by
    intro _; rw [Units.val_neg, map_neg, ha, neg_neg]
  have hnb : ∀ h4' : 4 ∣ n, ZMod.castHom h4' (ZMod 4) ((-b : (ZMod n)ˣ) : ZMod n) = 1 := by
    intro _; rw [Units.val_neg, map_neg, hb, neg_neg]
  obtain ⟨e₁⟩ := nonempty_quaternionRing_zmod_algEquiv_right_neg_one a b hnb
  obtain ⟨e₂⟩ := nonempty_quaternionRing_zmod_algEquiv_right_neg_one (-1 : (ZMod n)ˣ) a hna
  have hcast :
      QuaternionRing (ZMod n) ((-1 : (ZMod n)ˣ) : ZMod n) (-1) ≃ₐ[ZMod n]
        HamiltonQuaternionRing (ZMod n) :=
    AlgEquiv.cast (A := fun t ↦ QuaternionRing (ZMod n) t (-1)) (by simp)
  exact ⟨e₁.trans ((QuaternionAlgebra.swapEquiv (a : ZMod n) (-1)).trans
    ((AlgEquiv.cast (A := fun t ↦ QuaternionRing (ZMod n) t (a : ZMod n)) (by simp)).trans
      (e₂.trans hcast)))⟩

/-- When $4 \mid n$ and it is not the case that $a \equiv b \equiv -1 \pmod 4$,
$\mathcal{H}_{a,b}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{L}(\mathbb{Z}_n)$. -/
theorem nonempty_quaternionRing_zmod_algEquiv_lanczos_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (a b : (ZMod n)ˣ)
    (hab : ¬ (ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1 ∧
      ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1)) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      SplitLanczosQuaternionRing (ZMod n)) := by
  let π := ZMod.castHom h4 (ZMod 4)
  rcases zmod_four_unit_eq_one_or_neg_one (Units.map π.toMonoidHom b) with hb1 | hbneg1
  · obtain ⟨e₁⟩ := nonempty_quaternionRing_zmod_algEquiv_right_one a b (fun _ ↦ hb1)
    obtain ⟨e₂⟩ := nonempty_quaternionRing_zmod_one_left_algEquiv_lanczos a
    exact ⟨e₁.trans ((QuaternionAlgebra.swapEquiv (a : ZMod n) 1).trans e₂)⟩
  · rcases zmod_four_unit_eq_one_or_neg_one (Units.map π.toMonoidHom a) with ha1 | haneg1
    · obtain ⟨e₁⟩ := nonempty_quaternionRing_zmod_algEquiv_right_one b a (fun _ ↦ ha1)
      obtain ⟨e₂⟩ := nonempty_quaternionRing_zmod_one_left_algEquiv_lanczos b
      exact ⟨(QuaternionAlgebra.swapEquiv (a : ZMod n) (b : ZMod n)).trans
        (e₁.trans ((QuaternionAlgebra.swapEquiv (b : ZMod n) 1).trans e₂))⟩
    · exact absurd ⟨haneg1, hbneg1⟩ hab

/-- For every positive integer $n$ and units $a, b \in (\mathbb{Z}_n)^\times$,
$\mathcal{H}_{a,b}(\mathbb{Z}_n)$ is isomorphic as a $\mathbb{Z}_n$-algebra either to
$\mathcal{H}(\mathbb{Z}_n)$ or to $\mathcal{L}(\mathbb{Z}_n)$. -/
theorem quaternionRing_zmod_iso_hamilton_or_lanczos {n : ℕ} [NeZero n] (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      HamiltonQuaternionRing (ZMod n)) ∨
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      SplitLanczosQuaternionRing (ZMod n)) := by
  by_cases h4 : 4 ∣ n
  · by_cases hab :
        ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1 ∧
          ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1
    · exact Or.inl (nonempty_quaternionRing_zmod_algEquiv_hamilton_of_four_dvd h4 a b hab.1 hab.2)
    · exact Or.inr (nonempty_quaternionRing_zmod_algEquiv_lanczos_of_four_dvd h4 a b hab)
  · exact Or.inr (nonempty_quaternionRing_zmod_algEquiv_lanczos_of_not_four_dvd h4 a b)

/-- Exhaustive check in $\mathbb{Z}_4$: any quaternion $z \in \mathcal{H}(\mathbb{Z}_4)$ satisfying
$z^2 = 0$ has $2 z = 0$. -/
private theorem zmod_four_hamilton_sq_eq_zero :
    ∀ a₀ a₁ a₂ a₃ : ZMod 4,
      a₀ * a₀ + (-1) * a₁ * a₁ + (-1) * a₂ * a₂ - (-1) * (-1) * a₃ * a₃ = 0 →
      a₀ * a₁ + a₁ * a₀ - (-1) * a₂ * a₃ + (-1) * a₃ * a₂ = 0 →
      a₀ * a₂ + (-1) * a₁ * a₃ + a₂ * a₀ - (-1) * a₃ * a₁ = 0 →
      a₀ * a₃ + a₁ * a₂ - a₂ * a₁ + a₃ * a₀ = 0 →
      2 * a₀ = 0 ∧ 2 * a₁ = 0 ∧ 2 * a₂ = 0 ∧ 2 * a₃ = 0 := by
  decide

/-- When $4 \mid n$, any element $x \in \mathbb{Z}_n$ reducing to $0 \pmod 4$ is a multiple of
$4$ in $\mathbb{Z}_n$. -/
private theorem exists_eq_four_mul_of_castHom_zmod_four_eq_zero {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) {x : ZMod n} (hx : ZMod.castHom h4 (ZMod 4) x = 0) :
    ∃ y : ZMod n, x = 4 * y := by
  have hval : (x.val : ZMod 4) = 0 := by
    rw [← map_natCast (ZMod.castHom h4 (ZMod 4)), ZMod.natCast_zmod_val, hx]
  have hmod : x.val % 4 = 0 := by
    have hcongr := congrArg ZMod.val hval
    rwa [ZMod.val_natCast, ZMod.val_zero] at hcongr
  have hdiv : x.val = 4 * (x.val / 4) := by omega
  refine ⟨((x.val / 4 : ℕ) : ZMod n), ?_⟩
  calc
    x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
    _ = ((4 * (x.val / 4) : ℕ) : ZMod n) := by rw [← hdiv]
    _ = 4 * ((x.val / 4 : ℕ) : ZMod n) := by push_cast; rfl

/-- In $\mathcal{H}(\mathbb{Z}_n)$ with $4 \mid n$, every element $z$ with $z^2 = 0$ satisfies
$z + z = (w + w) + (w + w)$ for some $w \in \mathcal{H}(\mathbb{Z}_n)$. -/
private theorem hamilton_zmod_exists_double_eq_quadruple_of_sq_eq_zero {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (z : HamiltonQuaternionRing (ZMod n)) (hz : z * z = 0) :
    ∃ w : HamiltonQuaternionRing (ZMod n), z + z = (w + w) + (w + w) := by
  let π := ZMod.castHom h4 (ZMod 4)
  have hre : π (z * z).re = 0 := by rw [hz]; simp
  have himI : π (z * z).imI = 0 := by rw [hz]; simp
  have himJ : π (z * z).imJ = 0 := by rw [hz]; simp
  have himK : π (z * z).imK = 0 := by rw [hz]; simp
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, zero_mul, add_zero, map_add, map_sub, map_mul,
    map_neg, map_one] at hre himI himJ himK
  obtain ⟨h0, h1, h2, h3⟩ :=
    zmod_four_hamilton_sq_eq_zero (π z.re) (π z.imI) (π z.imJ) (π z.imK) hre himI himJ himK
  have h0' : π (2 * z.re) = 0 := by rw [map_mul, map_ofNat]; exact h0
  have h1' : π (2 * z.imI) = 0 := by rw [map_mul, map_ofNat]; exact h1
  have h2' : π (2 * z.imJ) = 0 := by rw [map_mul, map_ofNat]; exact h2
  have h3' : π (2 * z.imK) = 0 := by rw [map_mul, map_ofNat]; exact h3
  obtain ⟨w₀, hw₀⟩ := exists_eq_four_mul_of_castHom_zmod_four_eq_zero h4 h0'
  obtain ⟨w₁, hw₁⟩ := exists_eq_four_mul_of_castHom_zmod_four_eq_zero h4 h1'
  obtain ⟨w₂, hw₂⟩ := exists_eq_four_mul_of_castHom_zmod_four_eq_zero h4 h2'
  obtain ⟨w₃, hw₃⟩ := exists_eq_four_mul_of_castHom_zmod_four_eq_zero h4 h3'
  refine ⟨⟨w₀, w₁, w₂, w₃⟩, ?_⟩
  ext
  · simp only [QuaternionAlgebra.re_add]; linear_combination hw₀
  · simp only [QuaternionAlgebra.imI_add]; linear_combination hw₁
  · simp only [QuaternionAlgebra.imJ_add]; linear_combination hw₂
  · simp only [QuaternionAlgebra.imK_add]; linear_combination hw₃

/-- When $4 \mid n$, $\mathcal{H}(\mathbb{Z}_n)$ and $\mathcal{L}(\mathbb{Z}_n)$ are not isomorphic
as rings. -/
theorem not_nonempty_hamilton_zmod_ringEquiv_lanczos_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) :
    ¬ Nonempty (HamiltonQuaternionRing (ZMod n) ≃+* SplitLanczosQuaternionRing (ZMod n)) := by
  rintro ⟨e⟩
  let q : SplitLanczosQuaternionRing (ZMod n) := ⟨0, 1, 0, 1⟩
  have hq_sq : q * q = 0 := by ext <;> simp [q]
  have heq_sq : e.symm q * e.symm q = 0 := by rw [← map_mul, hq_sq, map_zero]
  obtain ⟨w, hw⟩ :=
    hamilton_zmod_exists_double_eq_quadruple_of_sq_eq_zero h4 (e.symm q) heq_sq
  have hqw : q + q = (e w + e w) + (e w + e w) := by
    have hmap := congrArg e hw
    simpa [map_add] using hmap
  have himI : (2 : ZMod n) = 4 * (e w).imI := by
    have h := congrArg QuaternionAlgebra.imI hqw
    simp only [QuaternionAlgebra.imI_add, q] at h
    linear_combination h
  let π := ZMod.castHom h4 (ZMod 4)
  have hπ := congrArg π himI
  simp only [map_ofNat, map_mul] at hπ
  have h40 : (4 : ZMod 4) = 0 := rfl
  rw [h40, zero_mul] at hπ
  exact absurd hπ (by decide)

/-- When $4 \mid n$, $\mathcal{H}_{a,b}(\mathbb{Z}_n) \cong \mathcal{H}(\mathbb{Z}_n)$ as rings if
and only if $a \equiv b \equiv -1 \pmod 4$. -/
theorem quaternionRing_zmod_ringEquiv_hamilton_iff_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃+*
      HamiltonQuaternionRing (ZMod n)) ↔
      (ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1 ∧
        ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
  · by_contra hab
    obtain ⟨eL⟩ := nonempty_quaternionRing_zmod_algEquiv_lanczos_of_four_dvd h4 a b hab
    exact not_nonempty_hamilton_zmod_ringEquiv_lanczos_of_four_dvd h4
      ⟨e.symm.trans eL.toRingEquiv⟩
  · obtain ⟨e⟩ := nonempty_quaternionRing_zmod_algEquiv_hamilton_of_four_dvd h4 a b ha hb
    exact ⟨e.toRingEquiv⟩

/-- When $4 \mid n$, $\mathcal{H}_{a,b}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{H}(\mathbb{Z}_n)$
if and only if $a \equiv b \equiv -1 \pmod 4$. -/
theorem quaternionRing_zmod_algEquiv_hamilton_iff_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      HamiltonQuaternionRing (ZMod n)) ↔
      (ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1 ∧
        ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1) :=
  ⟨fun ⟨e⟩ ↦ (quaternionRing_zmod_ringEquiv_hamilton_iff_of_four_dvd h4 a b).mp ⟨e.toRingEquiv⟩,
    fun ⟨ha, hb⟩ ↦ nonempty_quaternionRing_zmod_algEquiv_hamilton_of_four_dvd h4 a b ha hb⟩

/-- When $4 \mid n$, $\mathcal{H}_{a,b}(\mathbb{Z}_n) \cong \mathcal{L}(\mathbb{Z}_n)$ as rings if
and only if it is not the case that $a \equiv b \equiv -1 \pmod 4$. -/
theorem quaternionRing_zmod_ringEquiv_lanczos_iff_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃+*
      SplitLanczosQuaternionRing (ZMod n)) ↔
      ¬ (ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1 ∧
        ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1) := by
  refine ⟨fun ⟨e⟩ ⟨ha, hb⟩ ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨eH⟩ := nonempty_quaternionRing_zmod_algEquiv_hamilton_of_four_dvd h4 a b ha hb
    exact not_nonempty_hamilton_zmod_ringEquiv_lanczos_of_four_dvd h4
      ⟨eH.toRingEquiv.symm.trans e⟩
  · obtain ⟨e⟩ := nonempty_quaternionRing_zmod_algEquiv_lanczos_of_four_dvd h4 a b hab
    exact ⟨e.toRingEquiv⟩

/-- When $4 \mid n$, $\mathcal{H}_{a,b}(\mathbb{Z}_n) \simeq_{\text{alg}} \mathcal{L}(\mathbb{Z}_n)$
if and only if it is not the case that $a \equiv b \equiv -1 \pmod 4$. -/
theorem quaternionRing_zmod_algEquiv_lanczos_iff_of_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      SplitLanczosQuaternionRing (ZMod n)) ↔
      ¬ (ZMod.castHom h4 (ZMod 4) (a : ZMod n) = -1 ∧
        ZMod.castHom h4 (ZMod 4) (b : ZMod n) = -1) :=
  ⟨fun ⟨e⟩ ↦ (quaternionRing_zmod_ringEquiv_lanczos_iff_of_four_dvd h4 a b).mp ⟨e.toRingEquiv⟩,
    nonempty_quaternionRing_zmod_algEquiv_lanczos_of_four_dvd h4 a b⟩

/-- For any positive integer $n$ and units $a, b \in (\mathbb{Z}_n)^\times$,
$\mathcal{H}_{a,b}(\mathbb{Z}_n) \cong M_2(\mathbb{Z}_n)$ as rings if and only if $n$ is odd. -/
theorem quaternionRing_zmod_ringEquiv_matrix_iff_odd {n : ℕ} [NeZero n] (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃+*
      Matrix (Fin 2) (Fin 2) (ZMod n)) ↔ Odd n := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hodd ↦ ?_⟩
  · let X : Matrix (Fin 2) (Fin 2) (ZMod n) := !![1, 0; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) (ZMod n) := !![0, 1; 0, 0]
    obtain ⟨z, hz⟩ := exists_commutator_eq_two_mul (e.symm X) (e.symm Y)
    have hXY : X * Y - Y * X = e z + e z := by
      have hmap := congrArg e hz; rw [two_mul] at hmap
      simpa [map_sub, map_mul, map_add] using hmap
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod n) ↦ M 0 1) hXY
    have hLHS : (X * Y - Y * X) 0 1 = 1 := by simp [X, Y]
    have hRHS : (e z + e z) 0 1 = 2 * (e z 0 1) := by rw [Matrix.add_apply, two_mul]
    rw [hLHS, hRHS] at hentry
    exact Nat.coprime_two_left.mp
      ((ZMod.isUnit_iff_coprime 2 n).mp (IsUnit.of_mul_eq_one (e z 0 1) hentry.symm))
  · have hnot4 : ¬ (4 ∣ n) := by rintro ⟨k, rfl⟩; obtain ⟨m, hm⟩ := hodd; omega
    obtain ⟨eL⟩ := nonempty_quaternionRing_zmod_algEquiv_lanczos_of_not_four_dvd hnot4 a b
    let _ : Invertible (2 : ZMod n) :=
      ((ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)).invertible
    exact ⟨eL.toRingEquiv.trans
      (TauCeti.QuaternionAlgebra.oneEquivMatrix (1 : (ZMod n)ˣ)).toRingEquiv⟩

/-- For any positive integer $n$ and units $a, b \in (\mathbb{Z}_n)^\times$,
$\mathcal{H}_{a,b}(\mathbb{Z}_n) \simeq_{\text{alg}} M_2(\mathbb{Z}_n)$ if and only if $n$ is
odd. -/
theorem quaternionRing_zmod_algEquiv_matrix_iff_odd {n : ℕ} [NeZero n] (a b : (ZMod n)ˣ) :
    Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
      Matrix (Fin 2) (Fin 2) (ZMod n)) ↔ Odd n := by
  refine ⟨fun ⟨e⟩ ↦ (quaternionRing_zmod_ringEquiv_matrix_iff_odd a b).mp ⟨e.toRingEquiv⟩,
    fun hodd ↦ ?_⟩
  have hnot4 : ¬ (4 ∣ n) := by rintro ⟨k, rfl⟩; obtain ⟨m, hm⟩ := hodd; omega
  obtain ⟨eL⟩ := nonempty_quaternionRing_zmod_algEquiv_lanczos_of_not_four_dvd hnot4 a b
  let _ : Invertible (2 : ZMod n) :=
    ((ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hodd)).invertible
  exact ⟨eL.trans (TauCeti.QuaternionAlgebra.oneEquivMatrix (1 : (ZMod n)ˣ))⟩

/-- For any positive integer $n$, all quaternion rings $\mathcal{H}_{a,b}(\mathbb{Z}_n)$
($a, b \in \mathbb{Z}_n^\times$), $\mathcal{H}(\mathbb{Z}_n)$, and $\mathcal{L}(\mathbb{Z}_n)$
are mutually isomorphic if and only if $4 \nmid n$. -/
theorem all_quaternionRing_zmod_iso_iff_not_four_dvd {n : ℕ} [NeZero n] :
    (∀ a b : (ZMod n)ˣ,
      Nonempty (QuaternionRing (ZMod n) (a : ZMod n) (b : ZMod n) ≃ₐ[ZMod n]
        HamiltonQuaternionRing (ZMod n)) ∧
      Nonempty (HamiltonQuaternionRing (ZMod n) ≃ₐ[ZMod n]
        SplitLanczosQuaternionRing (ZMod n))) ↔ ¬ (4 ∣ n) := by
  refine ⟨fun hall h4 ↦ ?_, fun hnot4 a b ↦ ?_⟩
  · obtain ⟨-, ⟨e⟩⟩ := hall 1 1
    exact not_nonempty_hamilton_zmod_ringEquiv_lanczos_of_four_dvd h4 ⟨e.toRingEquiv⟩
  · obtain ⟨eab⟩ := nonempty_quaternionRing_zmod_algEquiv_lanczos_of_not_four_dvd hnot4 a b
    obtain ⟨eHL₀⟩ :=
      nonempty_quaternionRing_zmod_algEquiv_lanczos_of_not_four_dvd hnot4
        (-1 : (ZMod n)ˣ) (-1 : (ZMod n)ˣ)
    let ecast :
        HamiltonQuaternionRing (ZMod n) ≃ₐ[ZMod n]
          QuaternionRing (ZMod n) ((-1 : (ZMod n)ˣ) : ZMod n) ((-1 : (ZMod n)ˣ) : ZMod n) :=
      AlgEquiv.cast (A := fun t ↦ QuaternionRing (ZMod n) t t) (by simp)
    let eHL := ecast.trans eHL₀
    exact ⟨⟨eab.trans eHL.symm⟩, ⟨eHL⟩⟩

/-- For a prime power $p^r$ ($p$ prime), $4 \nmid p^r$ if and only if $p^r$ is odd or $p^r = 2$. -/
theorem not_four_dvd_prime_pow_iff {p r : ℕ} (hp : p.Prime) :
    ¬ (4 ∣ p ^ r) ↔ (Odd (p ^ r) ∨ p ^ r = 2) := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · rcases r with _ | _ | r
    · simp
    · simp
    · refine ⟨fun hnot4 ↦ absurd ⟨2 ^ r, by ring⟩ hnot4, ?_⟩
      rintro (hodd | heq)
      · exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨2 ^ (r + 1), by ring⟩)
      · have : 4 ≤ 2 ^ (r + 2) :=
          Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 2 ≤ r + 2)
        omega
  · refine ⟨fun _ ↦ Or.inl hp_odd.pow, fun _ ⟨k, hk⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ := hp_odd.pow (n := r)
    omega

/-- For any prime power $n = p^r$, all quaternion rings $\mathcal{H}_{a,b}(\mathbb{Z}_{p^r})$,
$\mathcal{H}(\mathbb{Z}_{p^r})$, and $\mathcal{L}(\mathbb{Z}_{p^r})$ are mutually isomorphic if and
only if $p^r$ is odd or $p^r = 2$. -/
theorem all_quaternionRing_zmod_prime_pow_iso_iff {p r : ℕ} (hp : p.Prime) :
    (∀ a b : (ZMod (p ^ r))ˣ,
      Nonempty (QuaternionRing (ZMod (p ^ r)) (a : ZMod (p ^ r)) (b : ZMod (p ^ r))
        ≃ₐ[ZMod (p ^ r)] HamiltonQuaternionRing (ZMod (p ^ r))) ∧
      Nonempty (HamiltonQuaternionRing (ZMod (p ^ r)) ≃ₐ[ZMod (p ^ r)]
        SplitLanczosQuaternionRing (ZMod (p ^ r)))) ↔
      (Odd (p ^ r) ∨ p ^ r = 2) := by
  let _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [all_quaternionRing_zmod_iso_iff_not_four_dvd, not_four_dvd_prime_pow_iff hp]

/-- At the composite modulus $n = 6$, $6$ is neither odd nor equal to $2$, yet $4 \nmid 6$ so all
quaternion rings $\mathcal{H}_{a,b}(\mathbb{Z}_6)$, $\mathcal{H}(\mathbb{Z}_6)$, and
$\mathcal{L}(\mathbb{Z}_6)$ are mutually isomorphic. -/
theorem counterexample_corollary_2_3_mod_six :
    ¬ (Odd 6 ∨ 6 = 2) ∧
      ∀ a b : (ZMod 6)ˣ,
        Nonempty (QuaternionRing (ZMod 6) (a : ZMod 6) (b : ZMod 6) ≃ₐ[ZMod 6]
          HamiltonQuaternionRing (ZMod 6)) ∧
        Nonempty (HamiltonQuaternionRing (ZMod 6) ≃ₐ[ZMod 6]
          SplitLanczosQuaternionRing (ZMod 6)) :=
  ⟨by decide, all_quaternionRing_zmod_iso_iff_not_four_dvd.mpr (by decide)⟩

/-- At $n = 3$, $1 \in \mathbb{Z}_3$ lifts to $a_0 = 1 \not\equiv -1 \pmod 4$ and
$a_1 = 7 \equiv -1 \pmod 4$, so $a \equiv b \equiv -1 \pmod 4$ is ill-defined on $\mathbb{Z}_3$,
while $\mathcal{H}_{1,1}(\mathbb{Z}_3) \cong \mathcal{H}(\mathbb{Z}_3)$. -/
theorem counterexample_theorem_2_2_mod_three : (∃ a₀ a₁ : ℤ,
      (a₀ : ZMod 3) = 1 ∧ (a₁ : ZMod 3) = 1 ∧ (a₀ : ZMod 4) ≠ -1 ∧ (a₁ : ZMod 4) = -1) ∧
    Nonempty (QuaternionRing (ZMod 3) 1 1 ≃ₐ[ZMod 3] HamiltonQuaternionRing (ZMod 3)) :=
  ⟨⟨1, 7, by decide⟩, (all_quaternionRing_zmod_iso_iff_not_four_dvd.mpr (by decide) 1 1).1⟩

end ZModQuaternionStructure

/-! ### Section 2.5: One-sided block codes, generator matrices, weights, Singleton bound,
and quasi-cyclic codes -/

section BlockCodesAndGenerators

/-- A block code of length $n$ over a ring $R$ is a subset of $R^n = (\mathrm{Fin}\, n \to R)$. -/
abbrev BlockCode (R : Type*) (n : ℕ) : Type _ := Set (Fin n → R)

/-- A left $R$-linear block code of length $n$ is a left $R$-submodule of $R^n$
(`TauCeti.LinearCode R (Fin n)`). -/
abbrev LeftLinearBlockCode (R : Type*) [Ring R] (n : ℕ) : Type _ := TauCeti.LinearCode R (Fin n)

/-- A right $R$-linear block code of length $n$ is a right $R$-submodule
($R^{\mathrm{op}}$-submodule) of $R^n$. -/
abbrev RightLinearBlockCode (R : Type*) [Ring R] (n : ℕ) : Type _ := Submodule Rᵐᵒᵖ (Fin n → R)

/-- A block code $C \subseteq R^n$ is a (two-sided) linear block code over $R$ if it is both a
left $R$-submodule and a right $R$-submodule of $R^n$. -/
def IsTwoSidedLinearBlockCode {R : Type*} [Ring R] {n : ℕ} (C : Set (Fin n → R)) : Prop :=
  (∃ C_L : LeftLinearBlockCode R n, (C_L : Set (Fin n → R)) = C) ∧
    (∃ C_R : RightLinearBlockCode R n, (C_R : Set (Fin n → R)) = C)

/-- Defining equation for `IsTwoSidedLinearBlockCode`. -/
@[simp, grind =]
theorem isTwoSidedLinearBlockCode_iff {R : Type*} [Ring R] {n : ℕ} (C : Set (Fin n → R)) :
    IsTwoSidedLinearBlockCode C ↔
      (∃ C_L : LeftLinearBlockCode R n, (C_L : Set (Fin n → R)) = C) ∧
        (∃ C_R : RightLinearBlockCode R n, (C_R : Set (Fin n → R)) = C) := Iff.rfl

/-- Over a commutative ring $R$, every left $R$-linear block code is a two-sided linear block
code. -/
theorem isTwoSidedLinearBlockCode_of_commRing {R : Type*} [CommRing R] {n : ℕ}
    (C : LeftLinearBlockCode R n) : IsTwoSidedLinearBlockCode (C : Set (Fin n → R)) := by
  refine ⟨⟨C, rfl⟩, ⟨{
    carrier := (C : Set (Fin n → R))
    zero_mem' := C.zero_mem
    add_mem' := fun hx hy ↦ C.add_mem hx hy
    smul_mem' := fun c x hx ↦ by
      have hcomm : c • x = (MulOpposite.unop c) • x :=
        funext fun i ↦ mul_comm (x i) (MulOpposite.unop c)
      rw [hcomm]; exact C.smul_mem (MulOpposite.unop c) hx }, rfl⟩⟩

/-- The left $R$-linear block code $\{v \in R^n \mid \exists u \in R^k,\, v = u G\}$ generated by
the rows of a $k \times n$ matrix $G$ over a (not necessarily commutative) ring $R$. -/
def leftCodeOfGeneratorMatrix {R : Type*} [Ring R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) : LeftLinearBlockCode R n where
  carrier := {v : Fin n → R | ∃ u : Fin k → R, v = fun j ↦ ∑ i : Fin k, u i * G i j}
  zero_mem' := ⟨0, by ext j; simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    exact ⟨u₁ + u₂, by ext j; simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    exact ⟨fun i ↦ c * u i, by ext j; simp [mul_assoc, Finset.mul_sum]⟩

/-- Membership in `leftCodeOfGeneratorMatrix G`. -/
@[simp, grind =]
theorem mem_leftCodeOfGeneratorMatrix {R : Type*} [Ring R] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) R} {v : Fin n → R} :
    v ∈ leftCodeOfGeneratorMatrix G ↔
      ∃ u : Fin k → R, v = fun j ↦ ∑ i : Fin k, u i * G i j := Iff.rfl

/-- `leftCodeOfGeneratorMatrix G` coincides with the left $R$-submodule spanned by the rows of
$G$. -/
theorem leftCodeOfGeneratorMatrix_eq_span {R : Type*} [Ring R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) :
    leftCodeOfGeneratorMatrix G = Submodule.span R (Set.range G) := by
  apply le_antisymm
  · rintro v ⟨u, rfl⟩
    have hsum : (fun j ↦ ∑ i : Fin k, u i * G i j) = ∑ i : Fin k, u i • G i := by ext j; simp
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (u i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]; rintro v ⟨i₀, rfl⟩; classical
    exact ⟨Pi.single i₀ 1, by ext j; simp [Pi.single_apply]⟩

/-- The right $R$-linear block code
$\{v \in R^n \mid \exists u \in R^k,\, v_j = \sum_i G_{i,j} u_i\}$ generated by the rows of a
$k \times n$ matrix $G$ under right scalar combinations. -/
def rightCodeOfGeneratorMatrix {R : Type*} [Ring R] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) R) : RightLinearBlockCode R n where
  carrier := {v : Fin n → R | ∃ u : Fin k → R, v = fun j ↦ ∑ i : Fin k, G i j * u i}
  zero_mem' := ⟨0, by ext j; simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    exact ⟨u₁ + u₂, by ext j; simp [mul_add, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    refine ⟨fun i ↦ u i * MulOpposite.unop c, ?_⟩
    ext j
    change (∑ i : Fin k, G i j * u i) * MulOpposite.unop c =
      ∑ i : Fin k, G i j * (u i * MulOpposite.unop c)
    simp [mul_assoc, Finset.sum_mul]

/-- Membership in `rightCodeOfGeneratorMatrix G`. -/
@[simp, grind =]
theorem mem_rightCodeOfGeneratorMatrix {R : Type*} [Ring R] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) R} {v : Fin n → R} :
    v ∈ rightCodeOfGeneratorMatrix G ↔
      ∃ u : Fin k → R, v = fun j ↦ ∑ i : Fin k, G i j * u i := Iff.rfl

/-- A $k \times n$ matrix $G$ over $R$ is a left generator matrix of $C$ if its rows span $C$ and
no proper subset of its rows spans $C$. -/
def IsLeftGeneratorMatrix {R : Type*} [Ring R] {k n : ℕ}
    (C : LeftLinearBlockCode R n) (G : Matrix (Fin k) (Fin n) R) : Prop :=
  leftCodeOfGeneratorMatrix G = C ∧
    ∀ s : Finset (Fin k), s ≠ Finset.univ → Submodule.span R (G '' (s : Set (Fin k))) < C

/-- Defining equation for `IsLeftGeneratorMatrix`. -/
@[simp, grind =]
theorem isLeftGeneratorMatrix_iff {R : Type*} [Ring R] {k n : ℕ}
    (C : LeftLinearBlockCode R n) (G : Matrix (Fin k) (Fin n) R) :
    IsLeftGeneratorMatrix C G ↔
      leftCodeOfGeneratorMatrix G = C ∧
        ∀ s : Finset (Fin k), s ≠ Finset.univ →
          Submodule.span R (G '' (s : Set (Fin k))) < C := Iff.rfl

/-- A left $R$-linear code $C \le R^n$ is a free left code of rank $k$ if it admits a $k \times n$
generator matrix $G$ whose row-combination encoding map $u \mapsto u G$ is injective. -/
@[expose] def IsFreeLeftCodeOfRank {R : Type*} [Ring R] {n : ℕ}
    (C : LeftLinearBlockCode R n) (k : ℕ) : Prop :=
  ∃ G : Matrix (Fin k) (Fin n) R,
    leftCodeOfGeneratorMatrix G = C ∧
      Function.Injective (fun u : Fin k → R ↦ fun j : Fin n ↦ ∑ i : Fin k, u i * G i j)

/-- A right $R$-linear code $C \le R^n$ is a free right code of rank $k$ if it admits a $k \times n$
matrix $G$ whose right row-combination encoding map is injective. -/
@[expose] def IsFreeRightCodeOfRank {R : Type*} [Ring R] {n : ℕ}
    (C : RightLinearBlockCode R n) (k : ℕ) : Prop :=
  ∃ G : Matrix (Fin k) (Fin n) R,
    rightCodeOfGeneratorMatrix G = C ∧
      Function.Injective (fun u : Fin k → R ↦ fun j : Fin n ↦ ∑ i : Fin k, G i j * u i)

/-- Over a nontrivial ring $R$, any $k \times n$ matrix $G$ spanning $C$ with injective encoding
map $u \mapsto u G$ is a left generator matrix of $C$ (no proper subset of its rows spans $C$). -/
theorem isLeftGeneratorMatrix_of_injective {R : Type*} [Ring R] [Nontrivial R] {k n : ℕ}
    {C : LeftLinearBlockCode R n} {G : Matrix (Fin k) (Fin n) R}
    (hG : leftCodeOfGeneratorMatrix G = C)
    (hinj : Function.Injective (fun u : Fin k → R ↦ fun j : Fin n ↦ ∑ i : Fin k, u i * G i j)) :
    IsLeftGeneratorMatrix C G := by
  classical
  refine ⟨hG, fun s hs ↦ lt_of_le_of_ne ?_ fun heq ↦ ?_⟩
  · rw [← hG, leftCodeOfGeneratorMatrix_eq_span]
    exact Submodule.span_mono (Set.image_subset_range G (s : Set (Fin k)))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ s := by
    by_contra hall; push Not at hall; exact hs (Finset.eq_univ_iff_forall.mpr hall)
  have hmem : G i₀ ∈ Submodule.span R (G '' (s : Set (Fin k))) := by
    rw [heq, ← hG, leftCodeOfGeneratorMatrix_eq_span]; exact Submodule.subset_span ⟨i₀, rfl⟩
  let S : LeftLinearBlockCode R n :=
    { carrier := {v : Fin n → R | ∃ u : Fin k → R, u i₀ = 0 ∧ v = fun j ↦ ∑ i, u i * G i j}
      zero_mem' := ⟨0, rfl, by ext j; simp⟩
      add_mem' := by rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩; exact ⟨u₁ + u₂, by simp [hu₁, hu₂],
        by ext j; simp [add_mul, Finset.sum_add_distrib]⟩
      smul_mem' := by rintro c _ ⟨u, hu, rfl⟩; exact ⟨fun i ↦ c * u i, by simp [hu],
        by ext j; simp [mul_assoc, Finset.mul_sum]⟩ }
  have hspan_le : Submodule.span R (G '' (s : Set (Fin k))) ≤ S := by
    rw [Submodule.span_le]; rintro v ⟨i, his, rfl⟩
    exact ⟨(Pi.single i (1 : R) : Fin k → R), by simp [show i₀ ≠ i from fun h ↦ hi₀ (h ▸ his)],
      by ext j; simp [Pi.single_apply]⟩
  obtain ⟨u, hui₀, hu_eq⟩ := hspan_le hmem
  have hsingle : G i₀ = fun j ↦ ∑ i : Fin k, (Pi.single i₀ (1 : R) : Fin k → R) i * G i j := by
    ext j; simp [Pi.single_apply]
  exact (one_ne_zero : (1 : R) ≠
    0) (by simpa [hui₀] using congrFun (hinj (hsingle.symm.trans hu_eq)) i₀)

/-- The cardinality of a free left linear block code of rank $k$ over a finite ring $R$ is
$|R|^k$. -/
theorem natCard_of_isFreeLeftCodeOfRank {R : Type*} [Ring R] [Finite R] {n : ℕ}
    {C : LeftLinearBlockCode R n} {k : ℕ} (hC : IsFreeLeftCodeOfRank C k) :
    Nat.card C = Nat.card R ^ k := by
  rcases hC with ⟨G, rfl, hinj⟩; let _ := Fintype.ofFinite R
  rw [← Nat.card_eq_of_bijective (fun u : Fin k → R ↦
      (⟨fun j ↦ ∑ i, u i * G i j, ⟨u, rfl⟩⟩ : leftCodeOfGeneratorMatrix G))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- The cardinality of a free right linear block code of rank $k$ over a finite ring $R$ is
$|R|^k$. -/
theorem natCard_of_isFreeRightCodeOfRank {R : Type*} [Ring R] [Finite R] {n : ℕ}
    {C : RightLinearBlockCode R n} {k : ℕ} (hC : IsFreeRightCodeOfRank C k) :
    Nat.card C = Nat.card R ^ k := by
  rcases hC with ⟨G, rfl, hinj⟩; let _ := Fintype.ofFinite R
  rw [← Nat.card_eq_of_bijective (fun u : Fin k → R ↦
      (⟨fun j ↦ ∑ i, G i j * u i, ⟨u, rfl⟩⟩ : rightCodeOfGeneratorMatrix G))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

/-- A $k \times n$ matrix $G$ over $R$ is a right generator matrix of $C'$. -/
def IsRightGeneratorMatrix {R : Type*} [Ring R] {k n : ℕ} (C' : RightLinearBlockCode R n)
    (G : Matrix (Fin k) (Fin n) R) : Prop := rightCodeOfGeneratorMatrix G = C' ∧
  ∀ s : Finset (Fin k), s ≠ Finset.univ → Submodule.span Rᵐᵒᵖ (G '' (s : Set (Fin k))) < C'

/-- Defining equation for `IsRightGeneratorMatrix`. -/
@[simp, grind =] theorem isRightGeneratorMatrix_iff {R : Type*} [Ring R] {k n : ℕ}
    (C' : RightLinearBlockCode R n) (G : Matrix (Fin k) (Fin n) R) :
    IsRightGeneratorMatrix C' G ↔ rightCodeOfGeneratorMatrix G = C' ∧ ∀ s : Finset (Fin k),
      s ≠ Finset.univ → Submodule.span Rᵐᵒᵖ (G '' (s : Set (Fin k))) < C' := Iff.rfl

/-- Any $k \times n$ matrix $G$ right-spanning $C'$ with injective encoding is a right generator. -/
theorem isRightGeneratorMatrix_of_injective {R : Type*} [Ring R] [Nontrivial R] {k n : ℕ}
    {C' : RightLinearBlockCode R n} {G : Matrix (Fin k) (Fin n) R}
    (hG : rightCodeOfGeneratorMatrix G = C')
    (hinj : Function.Injective (fun u : Fin k → R ↦ fun j : Fin n ↦ ∑ i : Fin k, G i j * u i)) :
    IsRightGeneratorMatrix C' G := by
  classical
  have hspan : Submodule.span Rᵐᵒᵖ (Set.range G) = C' := by
    rw [← hG]; refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i₀, rfl⟩; exact ⟨Pi.single i₀ 1, by ext j; simp [Pi.single_apply]⟩
    · rintro v ⟨u, rfl⟩; have h : (fun j ↦ ∑ i, G i j * u i) = ∑ i, MulOpposite.op (u i) • G i :=
        by ext j; simp [MulOpposite.smul_eq_mul_unop]
      rw [h]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨hG, fun s hs ↦ lt_of_le_of_ne (hspan ▸ Submodule.span_mono (Set.image_subset_range G _))
    fun heq ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ s := by
    by_contra h; push Not at h; exact hs (Finset.eq_univ_iff_forall.mpr h)
  let S : RightLinearBlockCode R n :=
    { carrier := {v | ∃ u : Fin k → R, u i₀ = 0 ∧ v = fun j ↦ ∑ i, G i j * u i},
      zero_mem' := ⟨0, rfl, by ext j; simp⟩,
      add_mem' := by rintro _ _ ⟨u₁, h₁, rfl⟩ ⟨u₂, h₂, rfl⟩; exact ⟨u₁ + u₂, by simp [h₁, h₂],
        by ext j; simp [mul_add, Finset.sum_add_distrib]⟩,
      smul_mem' := by rintro c _ ⟨u, hu, rfl⟩; exact ⟨fun i ↦ u i * MulOpposite.unop c,
        by simp [hu], by ext j; simp [MulOpposite.smul_eq_mul_unop, mul_assoc, Finset.sum_mul]⟩ }
  have hle : Submodule.span Rᵐᵒᵖ (G '' (s : Set (Fin k))) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨i, his, rfl⟩; exact ⟨Pi.single i 1,
      by simp [show i₀ ≠ i from fun h ↦ hi₀ (h ▸ his)], by ext j; simp [Pi.single_apply]⟩
  obtain ⟨u, hui₀, hu_eq⟩ := hle (heq ▸ hspan ▸ Submodule.subset_span (Set.mem_range_self i₀))
  have hsingle : G i₀ = fun j ↦ ∑ i, G i j * (Pi.single i₀ (1 : R) : Fin k → R) i := by
    ext j; simp [Pi.single_apply]
  exact (one_ne_zero : (1 : R) ≠
    0) (by simpa [hui₀] using congrFun (hinj (hsingle.symm.trans hu_eq)) i₀)

/-- A left $R$-linear block code of length $n$ is free of rank $k$ iff it has an $R$-basis. -/
theorem isFreeLeftCodeOfRank_iff_nonempty_basis {R : Type*} [Ring R] {n : ℕ}
    (C : LeftLinearBlockCode R n) (k : ℕ) :
    IsFreeLeftCodeOfRank C k ↔ Nonempty (Module.Basis (Fin k) R C) := by
  refine ⟨fun ⟨G, hG, hinj⟩ ↦ ?_, fun ⟨b⟩ ↦ ⟨Matrix.of fun i ↦ (b i : Fin n → R), ?_, ?_⟩⟩
  · let f : (Fin k → R) →ₗ[R] C :=
      { toFun := fun u ↦ ⟨fun j ↦ ∑ i, u i * G i j, hG ▸ ⟨u, rfl⟩⟩,
        map_add' := fun _ _ ↦ Subtype.ext (by ext j; simp [add_mul, Finset.sum_add_distrib]),
        map_smul' := fun _ _ ↦ Subtype.ext (by ext j; simp [mul_assoc, Finset.mul_sum]) }
    exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨fun _ _ h ↦
      hinj (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
        rw [← hG] at hv; obtain ⟨u, rfl⟩ := hv; exact ⟨u, rfl⟩⟩).symm⟩
  · ext v; refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ by convert (∑ i, u i • b i).2; simp, fun hv ↦ ⟨fun i ↦
      b.repr ⟨v, hv⟩ i, ?_⟩⟩
    have h : v = ↑(∑ i, b.repr ⟨v, hv⟩ i • b i) := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩).symm
    ext j; rw [congrFun h j]; push_cast; simp
  · intro u₁ u₂ h; have heq : (∑ i, u₁ i • b i : C) = ∑ i, u₂ i • b i :=
      Subtype.ext (by ext j; simpa using congrFun h j)
    ext i; simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply] using
      DFunLike.congr_fun (congrArg b.repr heq) i

/-- Every free left $R$-linear block code of rank $k$ is a free left $R$-module. -/
theorem IsFreeLeftCodeOfRank.moduleFree {R : Type*} [Ring R] {n k : ℕ}
    {C : LeftLinearBlockCode R n} (hC : IsFreeLeftCodeOfRank C k) : Module.Free R C :=
  let ⟨b⟩ := (isFreeLeftCodeOfRank_iff_nonempty_basis C k).mp hC; Module.Free.of_basis b

/-- A right $R$-linear block code of length $n$ is free of rank $k$ iff it has an
$R^{\mathrm{op}}$-basis. -/
theorem isFreeRightCodeOfRank_iff_nonempty_basis {R : Type*} [Ring R] {n : ℕ}
    (C' : RightLinearBlockCode R n) (k : ℕ) :
    IsFreeRightCodeOfRank C' k ↔ Nonempty (Module.Basis (Fin k) Rᵐᵒᵖ C') := by
  refine ⟨fun ⟨G, hG, hinj⟩ ↦ ?_, fun ⟨b⟩ ↦ ⟨Matrix.of fun i ↦ (b i : Fin n → R), ?_, ?_⟩⟩
  · let f : (Fin k → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] C' :=
      { toFun := fun u ↦ ⟨fun j ↦ ∑ i, G i j * (u i).unop, hG ▸ ⟨fun i ↦ (u i).unop, rfl⟩⟩,
        map_add' := fun _ _ ↦ Subtype.ext (by ext j; simp [mul_add, Finset.sum_add_distrib]),
        map_smul' := fun _ _ ↦ Subtype.ext (by
          ext j; simp [MulOpposite.smul_eq_mul_unop, mul_assoc, Finset.sum_mul]) }
    exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨fun _ _ h ↦ funext fun i ↦
      MulOpposite.unop_injective (congrFun (hinj (congrArg Subtype.val h)) i), fun ⟨_, hv⟩ ↦ by
        rw [← hG] at hv; obtain ⟨u, rfl⟩ := hv; exact ⟨fun i ↦ MulOpposite.op (u i), rfl⟩⟩).symm⟩
  · ext v; refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ by convert (∑ i, MulOpposite.op (u i) • b i).2; simp,
      fun hv ↦ ⟨fun i ↦ (b.repr ⟨v, hv⟩ i).unop, ?_⟩⟩
    have h : v = ↑(∑ i, b.repr ⟨v, hv⟩ i • b i) := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩).symm
    ext j; rw [congrFun h j]; push_cast; simp [MulOpposite.smul_eq_mul_unop]
  · intro u₁ u₂ h; have heq : (∑ i, MulOpposite.op (u₁ i) • b i : C') =
      ∑ i, MulOpposite.op (u₂ i) • b i :=
        Subtype.ext (by ext j; simpa [MulOpposite.smul_eq_mul_unop] using congrFun h j)
    ext i; exact MulOpposite.op_injective (by simpa [map_sum, map_smul, b.repr_self,
      Finsupp.single_apply] using DFunLike.congr_fun (congrArg b.repr heq) i)

/-- Every free right $R$-linear block code of rank $k$ is a free right $R$-module. -/
theorem IsFreeRightCodeOfRank.moduleFree {R : Type*} [Ring R] {n k : ℕ}
    {C' : RightLinearBlockCode R n} (hC' : IsFreeRightCodeOfRank C' k) : Module.Free Rᵐᵒᵖ C' :=
  let ⟨b⟩ := (isFreeRightCodeOfRank_iff_nonempty_basis C' k).mp hC'; Module.Free.of_basis b

/-- Over a field $F$, $G$ is a left generator matrix iff it is a `TauCeti.LinearCode` generator
matrix. -/
theorem isLeftGeneratorMatrix_iff_tauCeti_isGeneratorMatrix {F : Type*} [Field F] {k n : ℕ}
    (C : LeftLinearBlockCode F n) (G : Matrix (Fin k) (Fin n) F) :
    IsLeftGeneratorMatrix C G ↔ C.IsGeneratorMatrix G ∧ LinearIndependent F G.row := by
  have hspan : leftCodeOfGeneratorMatrix G = C ↔ C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows,
      leftCodeOfGeneratorMatrix_eq_span]; rfl
  refine ⟨fun ⟨hG, hmin⟩ ↦ ⟨hspan.mp hG, Fintype.linearIndependent_iff.mpr fun g hg i₀ ↦ ?_⟩,
    fun ⟨hC, hli⟩ ↦ isLeftGeneratorMatrix_of_injective (hspan.mpr hC) fun u₁ u₂ h ↦ funext fun i ↦
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (u₁ - u₂) (by ext j; simp [sub_mul,
        Finset.sum_sub_distrib, congrFun h j]) i)⟩
  by_contra hne
  have hmem : G i₀ ∈ Submodule.span F (G '' (Finset.univ.erase i₀ : Set (Fin k))) := by
    have hrow : G i₀ = ∑ i ∈ Finset.univ.erase i₀, (-((g i₀)⁻¹ * g i)) • G.row i := by
      ext j; have hm := congrArg ((g i₀)⁻¹ * ·) (eq_neg_of_add_eq_zero_left
        ((Finset.add_sum_erase Finset.univ (fun i ↦ g i * G i j) (Finset.mem_univ i₀)).trans
          (by simpa using congrFun hg j)))
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_neg, Finset.mul_sum] at hm
      simpa [mul_assoc] using hm
    exact hrow ▸ Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  refine not_lt_of_ge ?_ (hmin (Finset.univ.erase i₀)
    fun h ↦ Finset.notMem_erase i₀ _ (h ▸ Finset.mem_univ i₀))
  rw [← hG, leftCodeOfGeneratorMatrix_eq_span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
  by_cases hi : i = i₀; · exact hi ▸ hmem
  · exact Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hi,
      Finset.mem_univ i⟩), rfl⟩

/-- The rate $k / n \in \mathbb{Q}$ of a block code of length $n$ with $k$-row generator matrix. -/
def codeRate (k n : ℕ) : ℚ := (k : ℚ) / (n : ℚ)

/-- Defining equation for `codeRate`. -/
@[simp, grind =] theorem codeRate_def (k n : ℕ) : codeRate k n = (k : ℚ) / (n : ℚ) := by rfl

end BlockCodesAndGenerators

/-! ### Coordinate-wise weights, minimum distance equals minimum weight, and Singleton bound -/

section WeightsAndSingletonBound

/-- Coordinate-wise extension $w(x) = \sum_{i=0}^{n-1} w(x_i)$ to $R^n$. -/
def wordWeight {R : Type*} {n : ℕ} (w : R → ℝ) (x : Fin n → R) : ℝ := ∑ i : Fin n, w (x i)

/-- Defining equation for `wordWeight`. -/
@[simp, grind =] theorem wordWeight_def {R : Type*} {n : ℕ} (w : R → ℝ) (x : Fin n → R) :
    wordWeight w x = ∑ i : Fin n, w (x i) := by rfl

/-- If $w(0) = 0$, the zero word has coordinate-wise weight $0$. -/
theorem wordWeight_zero {R : Type*} [Zero R] {n : ℕ} {w : R → ℝ} (hw0 : w 0 = 0) :
    wordWeight w (0 : Fin n → R) = 0 := by simp [wordWeight, hw0]

/-- The distance $d(x, y) = w(x - y)$ on $R^n$ induced by $w : R \to \mathbb{R}$. -/
def wordDist {R : Type*} [Ring R] {n : ℕ} (w : R → ℝ) (x y : Fin n → R) : ℝ := wordWeight w (x - y)

/-- Defining equation for `wordDist`. -/
@[simp, grind =] theorem wordDist_def {R : Type*} [Ring R] {n : ℕ} (w : R → ℝ) (x y : Fin n → R) :
    wordDist w x y = wordWeight w (x - y) := by rfl

/-- The minimum weight $\min \{w(x) \mid x \in C,\, x \ne 0\}$ of $C \subseteq R^n$ under $w$. -/
noncomputable def minCodeWeight {R : Type*} [Zero R] {n : ℕ}
    (w : R → ℝ) (C : Set (Fin n → R)) : ℝ := sInf (wordWeight w '' {x ∈ C | x ≠ 0})

/-- Defining equation for `minCodeWeight`. -/
theorem minCodeWeight_def {R : Type*} [Zero R] {n : ℕ} (w : R → ℝ) (C : Set (Fin n → R)) :
    minCodeWeight w C = sInf (wordWeight w '' {x ∈ C | x ≠ 0}) := by rfl

/-- The minimum distance $\min \{d(x, y) \mid x, y \in C,\, x \ne y\}$ of $C \subseteq R^n$. -/
noncomputable def minCodeDist {R : Type*} [Ring R] {n : ℕ} (w : R → ℝ) (C : Set (Fin n → R)) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ wordDist w x y = d}

/-- Defining equation for `minCodeDist`. -/
theorem minCodeDist_def {R : Type*} [Ring R] {n : ℕ} (w : R → ℝ) (C : Set (Fin n → R)) :
    minCodeDist w C = sInf {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ wordDist w x y = d} := by rfl

/-- For an additive subgroup code $C \le R^n$, minimum distance equals minimum weight. -/
theorem minCodeDist_eq_minCodeWeight_of_addSubgroup {R : Type*} [Ring R] {n : ℕ}
    (w : R → ℝ) (C : AddSubgroup (Fin n → R)) :
    minCodeDist w (C : Set (Fin n → R)) = minCodeWeight w (C : Set (Fin n → R)) := by
  rw [minCodeDist_def, minCodeWeight_def]; congr 1; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, y, hy, hne, h⟩ ↦ ⟨x - y, ⟨C.sub_mem hx hy, sub_ne_zero.mpr hne⟩, h⟩,
    fun ⟨z, ⟨hz, hz0⟩, h⟩ ↦ ⟨z, hz, 0, C.zero_mem, hz0, by simpa [wordDist] using h⟩⟩

/-- For a left $R$-linear block code $C$, minimum distance equals minimum weight. -/
theorem minCodeDist_eq_minCodeWeight_leftLinear {R : Type*} [Ring R] {n : ℕ}
    (w : R → ℝ) (C : LeftLinearBlockCode R n) :
    minCodeDist w (C : Set (Fin n → R)) = minCodeWeight w (C : Set (Fin n → R)) :=
  minCodeDist_eq_minCodeWeight_of_addSubgroup w C.toAddSubgroup

/-- For a right $R$-linear block code $C$, minimum distance equals minimum weight. -/
theorem minCodeDist_eq_minCodeWeight_rightLinear {R : Type*} [Ring R] {n : ℕ}
    (w : R → ℝ) (C : RightLinearBlockCode R n) :
    minCodeDist w (C : Set (Fin n → R)) = minCodeWeight w (C : Set (Fin n → R)) :=
  minCodeDist_eq_minCodeWeight_of_addSubgroup w C.toAddSubgroup

/-- The Hamming symbol weight on $R$, equal to $0$ at $0$ and $1$ at every nonzero element. -/
def hammingSymbolWeight {R : Type*} [Zero R] [DecidableEq R] (r : R) : ℝ := if r = 0 then 0 else 1

/-- Coordinate-wise weight under `hammingSymbolWeight` coincides with `(hammingNorm x : ℝ)`. -/
theorem wordWeight_hammingSymbolWeight {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (x : Fin n → R) : wordWeight hammingSymbolWeight x = (hammingNorm x : ℝ) := by
  simp only [wordWeight, hammingSymbolWeight, hammingNorm]; rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp_all

/-- Coordinate-wise distance under `hammingSymbolWeight` coincides with `(hammingDist x y : ℝ)`. -/
theorem wordDist_hammingSymbolWeight {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    (x y : Fin n → R) : wordDist hammingSymbolWeight x y = (hammingDist x y : ℝ) := by
  simp only [wordDist, wordWeight, hammingSymbolWeight, hammingDist, Pi.sub_apply, sub_eq_zero]
  rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp_all

/-- Minimum distance under `hammingSymbolWeight` coincides with `(C.hammingMinDist : ℝ)`. -/
@[simp] theorem minCodeDist_hammingSymbolWeight {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    (C : Set (Fin n → R)) : minCodeDist hammingSymbolWeight C = (C.hammingMinDist : ℝ) := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [Set.hammingMinDist_eq_zero_of_subsingleton hs, Nat.cast_zero, minCodeDist_def,
      (Set.eq_empty_of_forall_notMem fun _ ⟨x, hx, y, hy, hxy, _⟩ ↦ hxy (hs hx hy) :
        {d : ℝ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ wordDist hammingSymbolWeight x y = d} = ∅),
      Real.sInf_empty]
  · rw [minCodeDist_def]
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hd₀⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    have hm₀ : wordDist hammingSymbolWeight x₀ y₀ = (C.hammingMinDist : ℝ) := by
      rw [wordDist_hammingSymbolWeight, hd₀]
    refine le_antisymm (csInf_le ⟨0, fun _ ⟨x, _, y, _, _, h⟩ ↦ h ▸ ?_⟩
        ⟨x₀, hx₀, y₀, hy₀, hxy₀, hm₀⟩)
      (le_csInf ⟨(C.hammingMinDist : ℝ), x₀, hx₀, y₀, hy₀, hxy₀, hm₀⟩
        fun _ ⟨x, hx, y, hy, hxy, h⟩ ↦ ?_)
    · rw [wordDist_hammingSymbolWeight]; exact Nat.cast_nonneg _
    · rw [← h, wordDist_hammingSymbolWeight]
      exact Nat.cast_le.mpr (Set.hammingMinDist_le hx hy hxy)

/-- Multiplicative Singleton bound: $|C| \le |R|^{n - d_H(C) + 1}$ for nontrivial $C$. -/
theorem singleton_bound_ncard {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    {C : Set (Fin n → R)} (hC : C.Nontrivial) :
    C.ncard ≤ Fintype.card R ^ (n - C.hammingMinDist + 1) := by
  rw [← Nat.card_coe_set_eq]; simpa only [Fintype.card_fin] using
    Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC

/-- Logarithmic Singleton bound: $d_H(C) \le n - \log_{|R|}(|C|) + 1$. -/
theorem singleton_bound_logb {R : Type*} [Fintype R] [DecidableEq R] {n : ℕ}
    {C : Set (Fin n → R)} (hC : C.Nontrivial) :
    (C.hammingMinDist : ℝ) ≤ (n : ℝ) - Real.logb (Fintype.card R : ℝ) (C.ncard : ℝ) + 1 := by
  rcases hC with ⟨x, hx, y, hy, hxy⟩; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have hntR : Nontrivial R := ⟨⟨x i, y i, hi⟩⟩
  have hm_gt : (1 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlog := Real.logb_le_logb_of_le hm_gt
    (by exact_mod_cast (Set.ncard_pos (Set.toFinite C)).mpr ⟨x, hx⟩ : (0 : ℝ) < (C.ncard : ℝ))
    (by exact_mod_cast singleton_bound_ncard ⟨x, hx, y, hy, hxy⟩ :
      (C.ncard : ℝ) ≤ ((Fintype.card R : ℝ)) ^ (n - C.hammingMinDist + 1))
  have hlog_pow : Real.logb (Fintype.card R : ℝ)
      ((Fintype.card R : ℝ) ^ (n - C.hammingMinDist + 1)) =
        ((n - C.hammingMinDist + 1 : ℕ) : ℝ) := by
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hm_gt).ne']
  rw [hlog_pow] at hlog
  have hd_le : C.hammingMinDist ≤ n := by
    simpa only [Fintype.card_fin] using (Set.hammingMinDist_le_card (C := C))
  rw [Nat.cast_add, Nat.cast_sub hd_le, Nat.cast_one] at hlog; linarith

end WeightsAndSingletonBound

/-! ### Cyclic and $\ell$-quasi-cyclic block codes -/

section QuasiCyclicCodes

/-- The $\ell$-step cyclic coordinate shift on $R^n$. -/
def quasiCyclicShift (R : Type*) (n ℓ : ℕ) (v : Fin n → R) : Fin n → R :=
  fun i ↦ v (((TauCeti.cyclicShiftPerm n) ^ ℓ).symm i)

/-- Defining equation for `quasiCyclicShift`. -/
theorem quasiCyclicShift_def (R : Type*) (n ℓ : ℕ) (v : Fin n → R) :
    quasiCyclicShift R n ℓ v = fun i ↦ v (((TauCeti.cyclicShiftPerm n) ^ ℓ).symm i) := by rfl

/-- Coordinate evaluation of `quasiCyclicShift`. -/
@[simp, grind =] theorem quasiCyclicShift_apply {R : Type*} (n ℓ : ℕ) (v : Fin n → R) (i : Fin n) :
    quasiCyclicShift R n ℓ v i = v (((TauCeti.cyclicShiftPerm n) ^ ℓ).symm i) := by rfl

/-- Shifting by $0$ positions is the identity on $R^n$. -/
@[simp] theorem quasiCyclicShift_zero (R : Type*) (n : ℕ) (v : Fin n → R) :
    quasiCyclicShift R n 0 v = v := by rfl

/-- Shifting by $1$ position coincides with `TauCeti.cyclicShift R n`. -/
@[simp] theorem quasiCyclicShift_one {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) :
    quasiCyclicShift R n 1 v = TauCeti.cyclicShift R n v := by ext i; simp [quasiCyclicShift]

/-- Shift addition law: shifting by $\ell_1$ and then by $\ell_2$ shifts by $\ell_1 + \ell_2$. -/
theorem quasiCyclicShift_add (R : Type*) (n ℓ₁ ℓ₂ : ℕ) (v : Fin n → R) :
    quasiCyclicShift R n ℓ₂ (quasiCyclicShift R n ℓ₁ v) = quasiCyclicShift R n (ℓ₁ + ℓ₂) v := by
  ext i; simp only [quasiCyclicShift_apply, add_comm ℓ₁ ℓ₂, pow_add]; rfl

/-- Explicit index formula for `quasiCyclicShift` when $n \ne 0$ and $\ell \le n$. -/
theorem quasiCyclicShift_apply_of_le {R : Type*} {n ℓ : ℕ} [NeZero n] (hℓ : ℓ ≤ n)
    (v : Fin n → R) (i : Fin n) :
    quasiCyclicShift R n ℓ v i = v ⟨((i : ℕ) + (n - ℓ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [quasiCyclicShift_apply]; congr 1; apply ((TauCeti.cyclicShiftPerm n) ^ ℓ).injective
  rw [Equiv.apply_symm_apply]; ext
  have hpow : ∀ (k : ℕ) (j : Fin n),
      (((TauCeti.cyclicShiftPerm n) ^ k) j : ℕ) = ((j : ℕ) + k) % n := by
    intro k; induction k with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.2]
    | succ k ih => intro j; rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val,
        ih, Nat.mod_add_mod, Nat.add_assoc]
  rw [hpow, Fin.val_mk, Nat.mod_add_mod, show (i : ℕ) + (n - ℓ) + ℓ = (i : ℕ) + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- A block code $C \subseteq R^n$ is $\ell$-quasi-cyclic if it is closed under $\ell$-shifts. -/
def IsQuasiCyclicCode {R : Type*} {n : ℕ} (ℓ : ℕ) (C : Set (Fin n → R)) : Prop :=
  ∀ c ∈ C, quasiCyclicShift R n ℓ c ∈ C

/-- Unfolding lemma for `IsQuasiCyclicCode`. -/
@[simp, grind =] theorem isQuasiCyclicCode_iff {R : Type*} {n : ℕ} (ℓ : ℕ) (C : Set (Fin n → R)) :
    IsQuasiCyclicCode ℓ C ↔ ∀ c ∈ C, quasiCyclicShift R n ℓ c ∈ C := Iff.rfl

/-- A block code $C \subseteq R^n$ is cyclic if it is closed under $1$-step cyclic shifts. -/
def IsCyclicBlockCode {R : Type*} {n : ℕ} (C : Set (Fin n → R)) : Prop :=
  ∀ c ∈ C, quasiCyclicShift R n 1 c ∈ C

/-- Unfolding lemma for `IsCyclicBlockCode`. -/
@[simp, grind =] theorem isCyclicBlockCode_iff {R : Type*} {n : ℕ} (C : Set (Fin n → R)) :
    IsCyclicBlockCode C ↔ ∀ c ∈ C, quasiCyclicShift R n 1 c ∈ C := Iff.rfl

/-- A $1$-quasi-cyclic code is a cyclic code. -/
@[grind =] theorem isQuasiCyclicCode_one_iff_isCyclicBlockCode {R : Type*} {n : ℕ}
    (C : Set (Fin n → R)) : IsQuasiCyclicCode 1 C ↔ IsCyclicBlockCode C := Iff.rfl

/-- Every cyclic block code is $\ell$-quasi-cyclic for every $\ell \in \mathbb{N}$. -/
theorem IsCyclicBlockCode.isQuasiCyclicCode {R : Type*} {n : ℕ} {C : Set (Fin n → R)}
    (hC : IsCyclicBlockCode C) (ℓ : ℕ) : IsQuasiCyclicCode ℓ C := by
  induction ℓ with
  | zero => intro c hc; simpa using hc
  | succ ℓ ih => intro c hc; rw [← quasiCyclicShift_add]; exact hC _ (ih c hc)

/-- On left $R$-linear codes, `IsCyclicBlockCode` agrees with `TauCeti.IsCyclicCode`. -/
theorem isCyclicBlockCode_coe_iff_isCyclicCode {R : Type*} [Ring R] {n : ℕ}
    (C : LeftLinearBlockCode R n) :
    IsCyclicBlockCode (C : Set (Fin n → R)) ↔ TauCeti.IsCyclicCode C := by simp [IsCyclicBlockCode]

/-- On left $R$-linear codes, `IsQuasiCyclicCode` agrees with `TauCeti.IsQuasiCyclicCode`. -/
theorem isQuasiCyclicCode_coe_iff_isQuasiCyclicCode {R : Type*} [Ring R] {n : ℕ} (ℓ : ℕ)
    (C : LeftLinearBlockCode R n) :
    IsQuasiCyclicCode ℓ (C : Set (Fin n → R)) ↔ TauCeti.IsQuasiCyclicCode ℓ C := by
  have hshift : ∀ v : Fin n → R,
      quasiCyclicShift R n ℓ v = ((TauCeti.cyclicShiftEquiv R n) ^ ℓ) v := by
    induction ℓ with
    | zero => intro v; simp
    | succ ℓ ih => intro v; rw [← quasiCyclicShift_add, pow_succ', mul_apply_eq_comp, ← ih]
                   exact quasiCyclicShift_one n _
  simp only [isQuasiCyclicCode_iff, TauCeti.isQuasiCyclicCode_iff, SetLike.mem_coe, hshift]

end QuasiCyclicCodes

end Papers.arxiv_2109_00735

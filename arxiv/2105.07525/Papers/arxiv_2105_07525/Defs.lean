module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Card
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Monomial-Size vs. Bit-Complexity in SOS and PCR

This module defines the twin-variable Boolean ideal, Sums-of-Squares (SOS) proofs and refutations
with degree, monomial-size, distinct explicit/significant monomials, coefficient norm, and
bit-complexity measures, explicit DAG-structured Polynomial Calculus Resolution (PCR/ℚ)
derivations with height, R-boundedness, and bit-complexity, and the knapsack-chain constraint
family `Q_n` from Tuomas Hakoniemi, *Monomial-size vs. Bit-complexity in Sums-of-Squares and
Polynomial Calculus* (`arXiv:2105.07525`, Sections 2 and 4).

## Main definitions

* `Papers.arxiv_2105_07525.monomialProd`: product set `S^2` of a set of monomials `S`.
* `Papers.arxiv_2105_07525.polySpan`: subspace `R[S]` of polynomials supported in `S`.
* `Papers.arxiv_2105_07525.maxCoeffNorm`: maximum absolute value `‖p‖` of coefficients of `p`.
* `Papers.arxiv_2105_07525.SOSProof`: an explicit SOS proof of non-negativity over twin Boolean
  variables.
* `Papers.arxiv_2105_07525.SOSRefutation`: an SOS proof of `-1 ≥ 0`.
* `Papers.arxiv_2105_07525.SOSDerives`: `Q ⊢_S p ≥ 0`.
* `Papers.arxiv_2105_07525.PCRDerivation`: DAG-structured PCR/ℚ derivation tracking height,
  scalars, monomials, and bit-complexity.
* `Papers.arxiv_2105_07525.knapsackPoly`, `Papers.arxiv_2105_07525.ksPoly`,
  `Papers.arxiv_2105_07525.constraintsQ`: the Knapsack and `Q_n` constraint systems.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

/-! ### Monomial Sets, Polynomial Subspaces, and Coefficient Norms -/

section MonomialSets

variable {σ : Type*}

/-- A monomial in variables `σ`, represented as a finitely supported exponent vector. -/
abbrev Monomial (σ : Type*) := σ →₀ ℕ

/-- The product set `S^2 = {m₁ + m₂ | m₁, m₂ ∈ S}` of a finite set of monomials. -/
noncomputable def monomialProd (S : Finset (Monomial σ)) : Finset (Monomial σ) := by
  classical
  exact S.biUnion fun m₁ => S.image fun m₂ => m₁ + m₂

theorem mem_monomialProd {S : Finset (Monomial σ)} {m : Monomial σ} :
    m ∈ monomialProd S ↔ ∃ m₁ ∈ S, ∃ m₂ ∈ S, m₁ + m₂ = m := by
  classical
  simp [monomialProd]

theorem add_mem_monomialProd {S : Finset (Monomial σ)} {m₁ m₂ : Monomial σ}
    (h₁ : m₁ ∈ S) (h₂ : m₂ ∈ S) : m₁ + m₂ ∈ monomialProd S :=
  mem_monomialProd.2 ⟨m₁, h₁, m₂, h₂, rfl⟩

theorem subset_monomialProd_of_zero_mem {S : Finset (Monomial σ)} (h0 : (0 : Monomial σ) ∈ S) :
    S ⊆ monomialProd S := fun m hm => by
  simpa using add_mem_monomialProd hm h0

theorem zero_mem_monomialProd {S : Finset (Monomial σ)} (h0 : (0 : Monomial σ) ∈ S) :
    (0 : Monomial σ) ∈ monomialProd S :=
  subset_monomialProd_of_zero_mem h0 h0

theorem monomialProd_mono {S T : Finset (Monomial σ)} (h : S ⊆ T) :
    monomialProd S ⊆ monomialProd T := fun _ hm => by
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := mem_monomialProd.1 hm
  exact add_mem_monomialProd (h h₁) (h h₂)

theorem card_monomialProd_le (S : Finset (Monomial σ)) :
    (monomialProd S).card ≤ S.card ^ 2 := by
  classical
  calc (monomialProd S).card
      ≤ ∑ m₁ ∈ S, (S.image fun m₂ => m₁ + m₂).card := Finset.card_biUnion_le
    _ ≤ ∑ _m₁ ∈ S, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = S.card ^ 2 := by simp [sq]

/-- The `R`-submodule `R[S]` of polynomials supported on the finite set of monomials `S`. -/
noncomputable def polySpan (R : Type*) [CommRing R] (S : Finset (Monomial σ)) :
    Submodule R (MvPolynomial σ R) where
  carrier := {p | p.support ⊆ S}
  add_mem' {p q} hp hq := by
    classical
    exact MvPolynomial.support_add.trans (Finset.union_subset hp hq)
  zero_mem' := by simp
  smul_mem' c {p} hp := MvPolynomial.support_smul.trans hp

variable {R : Type*} [CommRing R]

theorem mem_polySpan {S : Finset (Monomial σ)} {p : MvPolynomial σ R} :
    p ∈ polySpan R S ↔ p.support ⊆ S := Iff.rfl

theorem polySpan_mono {S T : Finset (Monomial σ)} (h : S ⊆ T) :
    polySpan R S ≤ polySpan R T := fun _ hp => (mem_polySpan.1 hp).trans h

theorem monomial_mem_polySpan {S : Finset (Monomial σ)} {m : Monomial σ} (hm : m ∈ S) (c : R) :
    monomial m c ∈ polySpan R S := by
  rw [mem_polySpan]
  intro m' hm'
  exact (Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm')) ▸ hm

theorem one_mem_polySpan {S : Finset (Monomial σ)} (h0 : (0 : Monomial σ) ∈ S) :
    (1 : MvPolynomial σ R) ∈ polySpan R S := by
  rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero']
  exact monomial_mem_polySpan h0 1

theorem mul_mem_polySpan_monomialProd {S : Finset (Monomial σ)} {p q : MvPolynomial σ R}
    (hp : p ∈ polySpan R S) (hq : q ∈ polySpan R S) :
    p * q ∈ polySpan R (monomialProd S) := by
  classical
  rw [mem_polySpan] at hp hq ⊢
  intro m hm
  have hsub := MvPolynomial.support_mul p q hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 hsub
  exact add_mem_monomialProd (hp h₁) (hq h₂)

theorem sq_mem_polySpan_monomialProd {S : Finset (Monomial σ)} {p : MvPolynomial σ R}
    (hp : p ∈ polySpan R S) : p ^ 2 ∈ polySpan R (monomialProd S) := by
  rw [sq]
  exact mul_mem_polySpan_monomialProd hp hp

end MonomialSets

section MaxCoeffNorm

variable {σ : Type*}

/-- The maximum absolute value `‖p‖` of the coefficients of a real polynomial `p`. -/
noncomputable def maxCoeffNorm (p : MvPolynomial σ ℝ) : ℝ :=
  if h : p.support.Nonempty then p.support.sup' h (fun m => |p.coeff m|) else 0

/-- Clean specification of `maxCoeffNorm`: `0` for `p = 0`, else `max_{m ∈ supp(p)} |p.coeff m|`. -/
theorem maxCoeffNorm_eq_dite (p : MvPolynomial σ ℝ) :
    maxCoeffNorm p = if h : p.support.Nonempty then
      p.support.sup' h (fun m => |p.coeff m|) else 0 := by
  rw [maxCoeffNorm]

theorem maxCoeffNorm_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ maxCoeffNorm p := by
  rw [maxCoeffNorm_eq_dite]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun m => |p.coeff m|) hm)
  · exact le_rfl

theorem abs_coeff_le_maxCoeffNorm (p : MvPolynomial σ ℝ) (m : Monomial σ) :
    |p.coeff m| ≤ maxCoeffNorm p := by
  rw [maxCoeffNorm_eq_dite]
  by_cases hm : m ∈ p.support
  · rw [dite_eq_left_of_eq_true (eq_true ⟨m, hm⟩)]
    exact Finset.le_sup' (f := fun m => |p.coeff m|) hm
  · have hc : p.coeff m = 0 := MvPolynomial.notMem_support_iff.1 hm
    rw [hc, abs_zero]
    split_ifs with h
    · obtain ⟨m', hm'⟩ := h
      exact (abs_nonneg _).trans (Finset.le_sup' (f := fun m => |p.coeff m|) hm')
    · exact le_rfl

theorem maxCoeffNorm_le_iff {p : MvPolynomial σ ℝ} {B : ℝ} (hB : 0 ≤ B) :
    maxCoeffNorm p ≤ B ↔ ∀ m, |p.coeff m| ≤ B := by
  refine ⟨fun h m => (abs_coeff_le_maxCoeffNorm p m).trans h, fun h => ?_⟩
  rw [maxCoeffNorm_eq_dite]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun m _ => h m
  · exact hB

@[simp] theorem maxCoeffNorm_zero : maxCoeffNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [maxCoeffNorm_eq_dite]

theorem maxCoeffNorm_C_mul (a : ℝ) (p : MvPolynomial σ ℝ) :
    maxCoeffNorm (C a * p) = |a| * maxCoeffNorm p := by
  apply le_antisymm
  · rw [maxCoeffNorm_le_iff (mul_nonneg (abs_nonneg a) (maxCoeffNorm_nonneg p))]
    intro m
    rw [MvPolynomial.coeff_C_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coeff_le_maxCoeffNorm p m) (abs_nonneg a)
  · by_cases ha : a = 0
    · simp [ha]
    · by_cases hp : p.support.Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hp (fun m => |p.coeff m|)
        rw [maxCoeffNorm_eq_dite, dite_eq_left_of_eq_true (eq_true hp), hmax]
        calc |a| * |p.coeff m| = |(C a * p).coeff m| := by rw [MvPolynomial.coeff_C_mul, abs_mul]
          _ ≤ maxCoeffNorm (C a * p) := abs_coeff_le_maxCoeffNorm _ _
      · rw [maxCoeffNorm_eq_dite, dite_eq_right_of_eq_false (eq_false hp), mul_zero]
        exact maxCoeffNorm_nonneg _

theorem exists_coeff_eq_maxCoeffNorm {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    ∃ m ∈ p.support, |p.coeff m| = maxCoeffNorm p := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.2 hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun m => |p.coeff m|)
  exact ⟨m, hm, by rw [maxCoeffNorm_eq_dite, dite_eq_left_of_eq_true (eq_true hne), hmax]⟩

/-- Rational polynomial coefficient map to real polynomials. -/
noncomputable abbrev toRealPoly (p : MvPolynomial σ ℚ) : MvPolynomial σ ℝ :=
  MvPolynomial.map (Rat.castHom ℝ) p

theorem toRealPoly_eq (p : MvPolynomial σ ℚ) :
    toRealPoly p = MvPolynomial.map (Rat.castHom ℝ) p := by rfl

@[simp] theorem coeff_toRealPoly (p : MvPolynomial σ ℚ) (m : Monomial σ) :
    (toRealPoly p).coeff m = (p.coeff m : ℝ) :=
  MvPolynomial.coeff_map (Rat.castHom ℝ) p m

@[simp] theorem support_toRealPoly (p : MvPolynomial σ ℚ) :
    (toRealPoly p).support = p.support := by
  ext m
  simp [MvPolynomial.mem_support_iff]

@[simp] theorem totalDegree_toRealPoly (p : MvPolynomial σ ℚ) :
    (toRealPoly p).totalDegree = p.totalDegree := by
  simp [MvPolynomial.totalDegree, support_toRealPoly]

end MaxCoeffNorm

/-! ### Twin Boolean Variables and the Boolean Ideal `I_n` -/

section BooleanVars

variable {ι R : Type*} [CommRing R]

/-- The positive variable `x_i` in twin-variable polynomials. -/
noncomputable abbrev posVar (i : ι) : MvPolynomial (Literal ι) R := X (i, true)

theorem posVar_eq (i : ι) : (posVar i : MvPolynomial (Literal ι) R) = X (i, true) := by rfl

/-- The twin (negated) variable `\bar{x}_i` in twin-variable polynomials. -/
noncomputable abbrev negVar (i : ι) : MvPolynomial (Literal ι) R := X (i, false)

/-- The Boolean axiom `x_i^2 - x_i` for the positive variable `x_i`. -/
noncomputable abbrev posBoolAxiom (i : ι) : MvPolynomial (Literal ι) R :=
  Algebraic.boolAxiom (i, true)

theorem posBoolAxiom_eq (i : ι) :
    (posBoolAxiom i : MvPolynomial (Literal ι) R) = X (i, true) ^ 2 - X (i, true) := by rfl

/-- The twin complementarity axiom `x_i + \bar{x}_i - 1`. -/
noncomputable abbrev twinCompAxiom (i : ι) : MvPolynomial (Literal ι) R :=
  PCR.complementAxiom i

theorem twinCompAxiom_eq (i : ι) :
    (twinCompAxiom i : MvPolynomial (Literal ι) R) = X (i, true) + X (i, false) - 1 := by rfl

end BooleanVars

/-- The Boolean ideal `I_ι = ⟨x_i^2 - x_i, x_i + \bar{x}_i - 1 : i ∈ ι⟩`. -/
noncomputable def twinBoolIdeal (ι R : Type*) [CommRing R] : Ideal (MvPolynomial (Literal ι) R) :=
  Ideal.span (Set.range (posBoolAxiom (ι := ι) (R := R)) ∪
    Set.range (twinCompAxiom (ι := ι) (R := R)))

section BooleanIdeal

variable {ι R : Type*} [CommRing R]

theorem posBoolAxiom_mem_twinBoolIdeal (i : ι) :
    (posBoolAxiom i : MvPolynomial (Literal ι) R) ∈ twinBoolIdeal ι R :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

theorem twinCompAxiom_mem_twinBoolIdeal (i : ι) :
    (twinCompAxiom i : MvPolynomial (Literal ι) R) ∈ twinBoolIdeal ι R :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)

/-- The algebraic identity `\bar{x}_i^2 - \bar{x}_i = (x_i^2 - x_i) + (\bar{x}_i - x_i)(x_i +
\bar{x}_i - 1)`. -/
theorem negBoolAxiom_eq_posBoolAxiom_add (i : ι) :
    (Algebraic.boolAxiom (i, false) : MvPolynomial (Literal ι) R) =
      posBoolAxiom i + (negVar i - posVar i) * twinCompAxiom i := by
  simp only [Algebraic.boolAxiom, posBoolAxiom, twinCompAxiom, PCR.complementAxiom, posVar, negVar]
  ring

/-- The algebraic identity `x_i \bar{x}_i = -(x_i^2 - x_i) + x_i (x_i + \bar{x}_i - 1)`. -/
theorem posVar_mul_negVar_eq (i : ι) :
    (posVar i * negVar i : MvPolynomial (Literal ι) R) =
      -posBoolAxiom i + posVar i * twinCompAxiom i := by
  simp only [posBoolAxiom, Algebraic.boolAxiom, twinCompAxiom, PCR.complementAxiom, posVar, negVar]
  ring

theorem boolAxiom_mem_twinBoolIdeal (l : Literal ι) :
    (Algebraic.boolAxiom l : MvPolynomial (Literal ι) R) ∈ twinBoolIdeal ι R := by
  rcases l with ⟨i, false | true⟩
  · rw [negBoolAxiom_eq_posBoolAxiom_add]
    exact Ideal.add_mem _ (posBoolAxiom_mem_twinBoolIdeal i)
      (Ideal.mul_mem_left _ _ (twinCompAxiom_mem_twinBoolIdeal i))
  · exact posBoolAxiom_mem_twinBoolIdeal i

/-- Every monomial satisfies `m^2 - m ∈ I_ι`. -/
theorem monomial_sq_sub_self_mem_twinBoolIdeal (m : Monomial (Literal ι)) :
    (monomial m (1 : R)) ^ 2 - monomial m 1 ∈ twinBoolIdeal ι R := by
  classical
  induction m using Finsupp.induction with
  | zero => simp
  | single_add l k f hl hk ih =>
    have hmul : monomial (Finsupp.single l k + f) (1 : R) =
        X l ^ k * monomial f 1 := by
      rw [X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, mul_pow]
    have hpow : ∀ n : ℕ, (X l : MvPolynomial (Literal ι) R) ^ n * X l ^ n - X l ^ n ∈
        twinBoolIdeal ι R := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hid : (X l : MvPolynomial (Literal ι) R) ^ (n + 1) * X l ^ (n + 1) - X l ^ (n + 1) =
            X l ^ 2 * (X l ^ n * X l ^ n - X l ^ n) +
              X l ^ n * (X l ^ 2 - X l) := by ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihn)
          (Ideal.mul_mem_left _ _ (boolAxiom_mem_twinBoolIdeal l))
    have hid2 : ((X l : MvPolynomial (Literal ι) R) ^ k) ^ 2 * (monomial f 1) ^ 2 -
        X l ^ k * monomial f 1 =
        (X l ^ k * X l ^ k - X l ^ k) * (monomial f 1) ^ 2 +
          X l ^ k * ((monomial f 1) ^ 2 - monomial f 1) := by ring
    rw [hid2]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hpow k)) (Ideal.mul_mem_left _ _ ih)

/-- Any element of `I_ι` is a finite linear combination of the Boolean and complementarity
axioms. -/
theorem mem_twinBoolIdeal_iff [Fintype ι] {p : MvPolynomial (Literal ι) R} :
    p ∈ twinBoolIdeal ι R ↔
      ∃ (u v : ι → MvPolynomial (Literal ι) R),
        p = ∑ i : ι, (u i * posBoolAxiom i + v i * twinCompAxiom i) := by
  classical
  constructor
  · intro hp
    refine Submodule.span_induction (p := fun p _ => ∃ u v : ι → MvPolynomial (Literal ι) R,
        p = ∑ i : ι, (u i * posBoolAxiom i + v i * twinCompAxiom i)) ?_ ?_ ?_ ?_ hp
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨fun j => if j = i then 1 else 0, fun _ => 0, ?_⟩
        simp
      · refine ⟨fun _ => 0, fun j => if j = i then 1 else 0, ?_⟩
        simp
    · exact ⟨fun _ => 0, fun _ => 0, by simp⟩
    · rintro x y _ _ ⟨ux, vx, rfl⟩ ⟨uy, vy, rfl⟩
      refine ⟨fun i => ux i + uy i, fun i => vx i + vy i, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro a x _ ⟨u, v, rfl⟩
      refine ⟨fun i => a * u i, fun i => a * v i, ?_⟩
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨u, v, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (posBoolAxiom_mem_twinBoolIdeal i))
      (Ideal.mul_mem_left _ _ (twinCompAxiom_mem_twinBoolIdeal i))

/-- Every polynomial in `I_ι` vanishes at every Boolean assignment with complementary twin
variables. -/
theorem eval_eq_zero_of_mem_twinBoolIdeal (σ : ι → Bool) {p : MvPolynomial (Literal ι) R}
    (hp : p ∈ twinBoolIdeal ι R) :
    eval (Literal.toPolyAssignment R σ) p = 0 := by
  refine Submodule.span_induction (p := fun p _ => eval (Literal.toPolyAssignment R σ) p = 0)
    ?_ ?_ ?_ ?_ hp
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · cases h : σ i <;> simp [posBoolAxiom, Algebraic.boolAxiom, h]
    · exact PCR.eval_complementAxiom σ i
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro a x _ hx; simp [smul_eq_mul, hx]

end BooleanIdeal

/-! ### Bit-Complexity of Rationals, Monomials, and Polynomials -/

section BitComplexity

/-- Binary bit-length of a natural number (at least 1 bit even for 0). -/
def natBitSize (n : ℕ) : ℕ := max 1 n.size

theorem natBitSize_pos (n : ℕ) : 1 ≤ natBitSize n := le_max_left 1 n.size

theorem lt_two_pow_natBitSize (n : ℕ) : n < 2 ^ natBitSize n :=
  (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) (le_max_right 1 n.size))

/-- Binary bit-length of a rational number represented as a reduced fraction `num / den`. -/
def ratBitSize (q : ℚ) : ℕ := natBitSize q.num.natAbs + natBitSize q.den

theorem two_le_ratBitSize (q : ℚ) : 2 ≤ ratBitSize q :=
  Nat.add_le_add (natBitSize_pos _) (natBitSize_pos _)

theorem abs_rat_lt_two_pow_ratBitSize (q : ℚ) : (|q| : ℝ) < (2 : ℝ) ^ (ratBitSize q : ℕ) := by
  have hnum : (q.num.natAbs : ℝ) < (2 : ℝ) ^ (natBitSize q.num.natAbs) := by
    exact_mod_cast lt_two_pow_natBitSize q.num.natAbs
  have hden : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hq : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  calc (|q| : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
        simpa only [Rat.cast_abs] using hq
    _ ≤ (q.num.natAbs : ℝ) := div_le_self (Nat.cast_nonneg _) hden
    _ < (2 : ℝ) ^ (natBitSize q.num.natAbs) := hnum
    _ ≤ (2 : ℝ) ^ (ratBitSize q) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)

/-- Binary bit-length of a monomial `m`: 1 delimiter bit plus variable-exponent bits. -/
def monomialBitSize {σ : Type*} (m : Monomial σ) : ℕ :=
  1 + m.sum fun _ k => 1 + natBitSize k

theorem one_le_monomialBitSize {σ : Type*} (m : Monomial σ) : 1 ≤ monomialBitSize m :=
  Nat.le_add_right 1 _

/-- Binary bit-length of a rational polynomial represented explicitly by its nonzero monomials
and reduced-fraction coefficients. -/
noncomputable def polyBitSize {σ : Type*} (p : MvPolynomial σ ℚ) : ℕ :=
  ∑ m ∈ p.support, (monomialBitSize m + ratBitSize (p.coeff m))

theorem card_support_le_polyBitSize {σ : Type*} (p : MvPolynomial σ ℚ) :
    p.support.card ≤ polyBitSize p := by
  calc p.support.card = ∑ _m ∈ p.support, 1 := by simp
    _ ≤ ∑ m ∈ p.support, (monomialBitSize m + ratBitSize (p.coeff m)) :=
      Finset.sum_le_sum fun m _ => le_trans (one_le_monomialBitSize m) (Nat.le_add_right _ _)

theorem ratBitSize_coeff_le_polyBitSize {σ : Type*} (p : MvPolynomial σ ℚ)
    {m : Monomial σ} (hm : m ∈ p.support) : ratBitSize (p.coeff m) ≤ polyBitSize p :=
  (Nat.le_add_left _ _).trans
    (Finset.single_le_sum (f := fun m => monomialBitSize m + ratBitSize (p.coeff m))
      (fun _ _ => Nat.zero_le _) hm)

theorem abs_coeff_lt_two_pow_polyBitSize {σ : Type*} (p : MvPolynomial σ ℚ) (m : Monomial σ) :
    (|p.coeff m| : ℝ) < (2 : ℝ) ^ (polyBitSize p) := by
  by_cases hm : m ∈ p.support
  · exact (abs_rat_lt_two_pow_ratBitSize _).trans_le
      (pow_le_pow_right₀ (by norm_num) (ratBitSize_coeff_le_polyBitSize p hm))
  · have hc : p.coeff m = 0 := MvPolynomial.notMem_support_iff.1 hm
    simp only [hc, abs_zero, Rat.cast_zero]
    positivity

end BitComplexity

/-! ### Sums-of-Squares Proofs and Complexity Measures -/

theorem totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (v : σ) :
    (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans (by simp)

section SOS

variable {ι R : Type*} [CommRing R] [Fintype ι]

/-- An explicit Sums-of-Squares (SOS) proof of non-negativity of `p` from polynomial equality
constraints `Q` over twin Boolean variables `x_i, \bar{x}_i` (`i : ι`), matching equation (1) of
Section 2.2 of `arXiv:2105.07525`:
`p = ∑ r_j^2 + ∑_{q ∈ Q} t_q q + ∑_{i ∈ ι} (u_i (x_i^2 - x_i) + v_i (x_i + \bar{x}_i - 1))`. -/
structure SOSProof (Q : Finset (MvPolynomial (Literal ι) R))
    (p : MvPolynomial (Literal ι) R) where
  /-- The polynomials whose squares form the SOS part. -/
  squares : List (MvPolynomial (Literal ι) R)
  /-- The lifts `t_q` of the non-logical axioms `q ∈ Q`. -/
  lifts : MvPolynomial (Literal ι) R → MvPolynomial (Literal ι) R
  /-- The lifts `u_i` of the Boolean axioms `x_i^2 - x_i`. -/
  boolLifts : ι → MvPolynomial (Literal ι) R
  /-- The lifts `v_i` of the twin complementarity axioms `x_i + \bar{x}_i - 1`. -/
  compLifts : ι → MvPolynomial (Literal ι) R
  /-- The polynomial identity certifying `p ≥ 0` from `Q` modulo `I_ι`. -/
  eq : p = (squares.map (· ^ 2)).sum + ∑ q ∈ Q, lifts q * q +
    ∑ i : ι, (boolLifts i * posBoolAxiom i + compLifts i * twinCompAxiom i)

/-- An SOS refutation of `Q` is an SOS proof of `-1 ≥ 0` from `Q`. -/
abbrev SOSRefutation (Q : Finset (MvPolynomial (Literal ι) R)) := SOSProof Q (-1)

namespace SOSProof

variable {Q : Finset (MvPolynomial (Literal ι) R)} {p : MvPolynomial (Literal ι) R}

/-- An SOS proof has degree at most `d` when every `r_j^2`, `t_q q`, `u_i (x_i^2 - x_i)`, and
`v_i (x_i + \bar{x}_i - 1)` has total degree at most `d`. -/
def DegreeLe (π : SOSProof Q p) (d : ℕ) : Prop :=
  (∀ r ∈ π.squares, (r ^ 2).totalDegree ≤ d) ∧
  (∀ q ∈ Q, (π.lifts q * q).totalDegree ≤ d) ∧
  (∀ i : ι, (π.boolLifts i * posBoolAxiom i).totalDegree ≤ d) ∧
  (∀ i : ι, (π.compLifts i * twinCompAxiom i).totalDegree ≤ d)

theorem degreeLe_iff {π : SOSProof Q p} {d : ℕ} :
    π.DegreeLe d ↔
      (∀ r ∈ π.squares, (r ^ 2).totalDegree ≤ d) ∧
      (∀ q ∈ Q, (π.lifts q * q).totalDegree ≤ d) ∧
      (∀ i : ι, (π.boolLifts i * posBoolAxiom i).totalDegree ≤ d) ∧
      (∀ i : ι, (π.compLifts i * twinCompAxiom i).totalDegree ≤ d) :=
  Iff.rfl

theorem DegreeLe.mono {π : SOSProof Q p} {d d' : ℕ} (h : π.DegreeLe d) (hd : d ≤ d') :
    π.DegreeLe d' :=
  ⟨fun r hr => (h.1 r hr).trans hd, fun q hq => (h.2.1 q hq).trans hd,
   fun i => (h.2.2.1 i).trans hd, fun i => (h.2.2.2 i).trans hd⟩

/-- The finite set of distinct significant monomials (appearing in `r_j` and `t_q`). -/
noncomputable def significantMonomials (π : SOSProof Q p) : Finset (Monomial (Literal ι)) := by
  classical
  exact (π.squares.map MvPolynomial.support).foldr (· ∪ ·) ∅ ∪
    Q.biUnion (fun q => (π.lifts q).support)

theorem mem_significantMonomials {π : SOSProof Q p} {m : Monomial (Literal ι)} :
    m ∈ π.significantMonomials ↔
      (∃ r ∈ π.squares, m ∈ r.support) ∨ (∃ q ∈ Q, m ∈ (π.lifts q).support) := by
  classical
  have hfold : ∀ (L : List (MvPolynomial (Literal ι) R)),
      m ∈ (L.map MvPolynomial.support).foldr (· ∪ ·) (∅ : Finset (Monomial (Literal ι))) ↔
        ∃ r ∈ L, m ∈ r.support := by
    intro L
    induction L with
    | nil => simp
    | cons r rs ih => simp [ih]
  simp only [significantMonomials, Finset.mem_union, Finset.mem_biUnion, hfold]

/-- The finite set of all distinct explicit monomials appearing anywhere in the proof. -/
noncomputable def explicitMonomials (π : SOSProof Q p) : Finset (Monomial (Literal ι)) := by
  classical
  exact π.significantMonomials ∪
    Q.biUnion MvPolynomial.support ∪
    Finset.univ.biUnion (fun i : ι =>
      (π.boolLifts i).support ∪ (π.compLifts i).support ∪
      (posBoolAxiom i : MvPolynomial (Literal ι) R).support ∪
      (twinCompAxiom i : MvPolynomial (Literal ι) R).support)

theorem significantMonomials_subset_explicitMonomials (π : SOSProof Q p) :
    π.significantMonomials ⊆ π.explicitMonomials := fun _ hm => by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)

theorem support_mem_explicitMonomials_of_mem_squares {π : SOSProof Q p}
    {r : MvPolynomial (Literal ι) R} (hr : r ∈ π.squares) :
    r.support ⊆ π.explicitMonomials := fun _ hm =>
  π.significantMonomials_subset_explicitMonomials (mem_significantMonomials.2 (Or.inl ⟨r, hr, hm⟩))

theorem support_lifts_subset_explicitMonomials {π : SOSProof Q p}
    {q : MvPolynomial (Literal ι) R} (hq : q ∈ Q) :
    (π.lifts q).support ⊆ π.explicitMonomials := fun _ hm =>
  π.significantMonomials_subset_explicitMonomials (mem_significantMonomials.2 (Or.inr ⟨q, hq, hm⟩))

theorem support_axiom_subset_explicitMonomials {π : SOSProof Q p}
    {q : MvPolynomial (Literal ι) R} (hq : q ∈ Q) :
    q.support ⊆ π.explicitMonomials := fun _ hm => by
  classical
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hq, hm⟩))

theorem support_boolLifts_subset_explicitMonomials (π : SOSProof Q p) (i : ι) :
    (π.boolLifts i).support ⊆ π.explicitMonomials := fun _ hm => by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))⟩)

theorem support_compLifts_subset_explicitMonomials (π : SOSProof Q p) (i : ι) :
    (π.compLifts i).support ⊆ π.explicitMonomials := fun _ hm => by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))⟩)

theorem support_posBoolAxiom_subset_explicitMonomials (π : SOSProof Q p) (i : ι) :
    (posBoolAxiom i : MvPolynomial (Literal ι) R).support ⊆ π.explicitMonomials := fun _ hm => by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    Finset.mem_union_left _ (Finset.mem_union_right _ hm)⟩)

theorem support_twinCompAxiom_subset_explicitMonomials (π : SOSProof Q p) (i : ι) :
    (twinCompAxiom i : MvPolynomial (Literal ι) R).support ⊆ π.explicitMonomials := fun _ hm => by
  classical
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    Finset.mem_union_right _ hm⟩)

/-- The monomial-size of an SOS proof: explicit monomials counted with multiplicity. -/
noncomputable def monomialSize (π : SOSProof Q p) : ℕ :=
  (π.squares.map fun r => r.support.card).sum +
    ∑ q ∈ Q, ((π.lifts q).support.card + q.support.card) +
    ∑ i : ι, ((π.boolLifts i).support.card + (π.compLifts i).support.card +
      (posBoolAxiom i : MvPolynomial (Literal ι) R).support.card +
      (twinCompAxiom i : MvPolynomial (Literal ι) R).support.card)

theorem monomialSize_eq (π : SOSProof Q p) :
    π.monomialSize =
      (π.squares.map fun r => r.support.card).sum +
        ∑ q ∈ Q, ((π.lifts q).support.card + q.support.card) +
        ∑ i : ι, ((π.boolLifts i).support.card + (π.compLifts i).support.card +
          (posBoolAxiom i : MvPolynomial (Literal ι) R).support.card +
          (twinCompAxiom i : MvPolynomial (Literal ι) R).support.card) := by
  rfl

/-- `π` is an SOS proof over the monomial set `S` when all significant monomials lie in `S`. -/
def Over (π : SOSProof Q p) (S : Finset (Monomial (Literal ι))) : Prop :=
  π.significantMonomials ⊆ S

theorem over_iff {π : SOSProof Q p} {S : Finset (Monomial (Literal ι))} :
    π.Over S ↔ (∀ r ∈ π.squares, r ∈ polySpan R S) ∧ (∀ q ∈ Q, π.lifts q ∈ polySpan R S) := by
  constructor
  · intro h
    refine ⟨fun r hr => mem_polySpan.2 fun m hm =>
              h (mem_significantMonomials.2 (Or.inl ⟨r, hr, hm⟩)),
            fun q hq => mem_polySpan.2 fun m hm =>
              h (mem_significantMonomials.2 (Or.inr ⟨q, hq, hm⟩))⟩
  · rintro ⟨hr, hq⟩ m hm
    rcases mem_significantMonomials.1 hm with ⟨r, hr', hm'⟩ | ⟨q, hq', hm'⟩
    · exact mem_polySpan.1 (hr r hr') hm'
    · exact mem_polySpan.1 (hq q hq') hm'

/-- Image of a finite set of rational polynomials under `toRealPoly`. -/
noncomputable def imageToRealPoly (Q : Finset (MvPolynomial (Literal ι) ℚ)) :
    Finset (MvPolynomial (Literal ι) ℝ) := by
  classical
  exact Q.image toRealPoly

omit [Fintype ι] in
theorem mem_imageToRealPoly {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℝ} :
    p ∈ imageToRealPoly Q ↔ ∃ q ∈ Q, toRealPoly q = p := by
  classical
  simp [imageToRealPoly]

/-- Cast a rational SOS proof to a real SOS proof. -/
noncomputable def toReal {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) :
    SOSProof (imageToRealPoly Q) (toRealPoly p) := by
  classical
  refine
    { squares := π.squares.map toRealPoly
      lifts := fun q' =>
        if h : ∃ q ∈ Q, toRealPoly q = q' then toRealPoly (π.lifts h.choose) else 0
      boolLifts := fun i => toRealPoly (π.boolLifts i)
      compLifts := fun i => toRealPoly (π.compLifts i)
      eq := ?_ }
  have hmap := congrArg toRealPoly π.eq
  have hinj : Function.Injective (toRealPoly (σ := Literal ι)) :=
    MvPolynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective
  have hsumQ :
      ∑ q' ∈ imageToRealPoly Q,
        (if h : ∃ q ∈ Q, toRealPoly q = q' then toRealPoly (π.lifts h.choose) else 0) * q' =
      ∑ q ∈ Q, toRealPoly (π.lifts q) * toRealPoly q := by
    unfold imageToRealPoly
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hex : ∃ q₀ ∈ Q, toRealPoly q₀ = toRealPoly q := ⟨q, hq, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), hinj hex.choose_spec.2]
  have hbool (i : ι) :
      MvPolynomial.map (Rat.castHom ℝ) (posBoolAxiom i) = posBoolAxiom i := by
    simp [posBoolAxiom, Algebraic.boolAxiom]
  have hcomp (i : ι) :
      MvPolynomial.map (Rat.castHom ℝ) (twinCompAxiom i) = twinCompAxiom i := by
    simp [twinCompAxiom, PCR.complementAxiom]
  rw [hsumQ, hmap]
  simp only [toRealPoly, map_add, map_list_sum, List.map_map, map_sum, map_mul, map_pow,
    Function.comp_def, hbool, hcomp]

theorem toReal_squares {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) :
    π.toReal.squares = π.squares.map toRealPoly := by rfl

theorem toReal_boolLifts {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) (i : ι) :
    π.toReal.boolLifts i = toRealPoly (π.boolLifts i) := by rfl

theorem toReal_compLifts {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) (i : ι) :
    π.toReal.compLifts i = toRealPoly (π.compLifts i) := by rfl

theorem toReal_lifts_apply {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p)
    {q : MvPolynomial (Literal ι) ℚ} (hq : q ∈ Q) :
    π.toReal.lifts (toRealPoly q) = toRealPoly (π.lifts q) := by
  classical
  have hinj : Function.Injective (toRealPoly (σ := Literal ι)) :=
    MvPolynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective
  have hex : ∃ q₀ ∈ Q, toRealPoly q₀ = toRealPoly q := ⟨q, hq, rfl⟩
  unfold toReal
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex), hinj hex.choose_spec.2]

theorem toReal_explicitMonomials {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) :
    π.toReal.explicitMonomials = π.explicitMonomials := by
  classical
  ext m
  simp only [explicitMonomials, Finset.mem_union, mem_significantMonomials, Finset.mem_biUnion,
    Finset.mem_univ, true_and, toReal_squares, toReal_boolLifts, toReal_compLifts,
    List.mem_map, mem_imageToRealPoly]
  have hbool (i : ι) : (posBoolAxiom i : MvPolynomial (Literal ι) ℝ).support =
      (posBoolAxiom i : MvPolynomial (Literal ι) ℚ).support := by
    have h : (posBoolAxiom i : MvPolynomial (Literal ι) ℝ) = toRealPoly (posBoolAxiom i) := by
      simp [toRealPoly, posBoolAxiom, Algebraic.boolAxiom]
    rw [h, support_toRealPoly]
  have hcomp (i : ι) : (twinCompAxiom i : MvPolynomial (Literal ι) ℝ).support =
      (twinCompAxiom i : MvPolynomial (Literal ι) ℚ).support := by
    have h : (twinCompAxiom i : MvPolynomial (Literal ι) ℝ) = toRealPoly (twinCompAxiom i) := by
      simp [toRealPoly, twinCompAxiom, PCR.complementAxiom]
    rw [h, support_toRealPoly]
  simp only [support_toRealPoly, hbool, hcomp]
  constructor
  · rintro (((⟨_, ⟨r, hr, rfl⟩, hm⟩ | ⟨_, ⟨q, hq, rfl⟩, hm⟩) | ⟨_, ⟨q, hq, rfl⟩, hm⟩) | hI)
    · rw [support_toRealPoly] at hm; exact Or.inl (Or.inl (Or.inl ⟨r, hr, hm⟩))
    · rw [toReal_lifts_apply π hq, support_toRealPoly] at hm
      exact Or.inl (Or.inl (Or.inr ⟨q, hq, hm⟩))
    · rw [support_toRealPoly] at hm; exact Or.inl (Or.inr ⟨q, hq, hm⟩)
    · exact Or.inr hI
  · rintro (((⟨r, hr, hm⟩ | ⟨q, hq, hm⟩) | ⟨q, hq, hm⟩) | hI)
    · exact Or.inl (Or.inl (Or.inl ⟨toRealPoly r, ⟨r, hr, rfl⟩, by rwa [support_toRealPoly]⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨toRealPoly q, ⟨q, hq, rfl⟩, by
        rwa [toReal_lifts_apply π hq, support_toRealPoly]⟩))
    · exact Or.inl (Or.inr ⟨toRealPoly q, ⟨q, hq, rfl⟩, by rwa [support_toRealPoly]⟩)
    · exact Or.inr hI

theorem toReal_monomialSize {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) :
    π.toReal.monomialSize = π.monomialSize := by
  let _ := Classical.decEq (MvPolynomial (Literal ι) ℝ)
  have hinj : Function.Injective (toRealPoly (σ := Literal ι)) :=
    MvPolynomial.map_injective (Rat.castHom ℝ) Rat.cast_injective
  unfold monomialSize
  congr 1
  · congr 1
    · rw [toReal_squares, List.map_map]
      congr 1
      exact List.map_congr_left fun r _ => by simp
    · have hset : imageToRealPoly Q = Q.image toRealPoly := by
        ext p; simp [mem_imageToRealPoly]
      rw [Finset.sum_congr hset fun _ _ => rfl, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [toReal_lifts_apply π hq, support_toRealPoly, support_toRealPoly]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hbool : (posBoolAxiom i : MvPolynomial (Literal ι) ℝ) = toRealPoly (posBoolAxiom i) := by
      simp [toRealPoly, posBoolAxiom, Algebraic.boolAxiom]
    have hcomp : (twinCompAxiom i : MvPolynomial (Literal ι) ℝ) =
        toRealPoly (twinCompAxiom i) := by
      simp [toRealPoly, twinCompAxiom, PCR.complementAxiom]
    rw [toReal_boolLifts, toReal_compLifts, hbool, hcomp, support_toRealPoly, support_toRealPoly,
      support_toRealPoly, support_toRealPoly]

/-- Explicit binary bit-complexity of a rational SOS proof (reduced fractions written in binary). -/
noncomputable def bitComplexity {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) : ℕ :=
  (π.squares.map polyBitSize).sum +
    ∑ q ∈ Q, (polyBitSize (π.lifts q) + polyBitSize q) +
    ∑ i : ι, (polyBitSize (π.boolLifts i) + polyBitSize (π.compLifts i) +
      polyBitSize (posBoolAxiom i : MvPolynomial (Literal ι) ℚ) +
      polyBitSize (twinCompAxiom i : MvPolynomial (Literal ι) ℚ))

theorem card_explicitMonomials_le_bitComplexity {Q : Finset (MvPolynomial (Literal ι) ℚ)}
    {p : MvPolynomial (Literal ι) ℚ} (π : SOSProof Q p) :
    π.explicitMonomials.card ≤ π.bitComplexity := by
  classical
  let foldSup (L : List (MvPolynomial (Literal ι) ℚ)) : Finset (Monomial (Literal ι)) :=
    (L.map MvPolynomial.support).foldr (· ∪ ·) ∅
  have hfold : ∀ (L : List (MvPolynomial (Literal ι) ℚ)),
      (foldSup L).card ≤ (L.map polyBitSize).sum := by
    intro L
    induction L with
    | nil => simp [foldSup]
    | cons r rs ih =>
      calc (foldSup (r :: rs)).card
          = (r.support ∪ foldSup rs).card := rfl
        _ ≤ r.support.card + (foldSup rs).card := Finset.card_union_le _ _
        _ ≤ polyBitSize r + (rs.map polyBitSize).sum :=
            Nat.add_le_add (card_support_le_polyBitSize r) ih
  have hsig : π.significantMonomials.card ≤
      (π.squares.map polyBitSize).sum + ∑ q ∈ Q, polyBitSize (π.lifts q) := by
    calc π.significantMonomials.card
        ≤ (foldSup π.squares).card + (Q.biUnion (fun q => (π.lifts q).support)).card :=
          Finset.card_union_le _ _
      _ ≤ (π.squares.map polyBitSize).sum + ∑ q ∈ Q, (π.lifts q).support.card :=
          Nat.add_le_add (hfold π.squares) Finset.card_biUnion_le
      _ ≤ (π.squares.map polyBitSize).sum + ∑ q ∈ Q, polyBitSize (π.lifts q) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun q _ => card_support_le_polyBitSize _) _
  have hQ : (Q.biUnion MvPolynomial.support).card ≤ ∑ q ∈ Q, polyBitSize q :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => card_support_le_polyBitSize q)
  have hI : (Finset.univ.biUnion (fun i : ι =>
      (π.boolLifts i).support ∪ (π.compLifts i).support ∪
      (posBoolAxiom i : MvPolynomial (Literal ι) ℚ).support ∪
      (twinCompAxiom i : MvPolynomial (Literal ι) ℚ).support)).card ≤
      ∑ i : ι, (polyBitSize (π.boolLifts i) + polyBitSize (π.compLifts i) +
        polyBitSize (posBoolAxiom i : MvPolynomial (Literal ι) ℚ) +
        polyBitSize (twinCompAxiom i : MvPolynomial (Literal ι) ℚ)) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := Finset.card_union_le ((π.boolLifts i).support ∪ (π.compLifts i).support ∪
      (posBoolAxiom i : MvPolynomial (Literal ι) ℚ).support)
      (twinCompAxiom i : MvPolynomial (Literal ι) ℚ).support
    have h2 := Finset.card_union_le ((π.boolLifts i).support ∪ (π.compLifts i).support)
      (posBoolAxiom i : MvPolynomial (Literal ι) ℚ).support
    have h3 := Finset.card_union_le (π.boolLifts i).support (π.compLifts i).support
    have c1 := card_support_le_polyBitSize (π.boolLifts i)
    have c2 := card_support_le_polyBitSize (π.compLifts i)
    have c3 := card_support_le_polyBitSize (posBoolAxiom i : MvPolynomial (Literal ι) ℚ)
    have c4 := card_support_le_polyBitSize (twinCompAxiom i : MvPolynomial (Literal ι) ℚ)
    omega
  have hexp : π.explicitMonomials.card ≤ π.significantMonomials.card +
      (Q.biUnion MvPolynomial.support).card +
      (Finset.univ.biUnion (fun i : ι =>
        (π.boolLifts i).support ∪ (π.compLifts i).support ∪
        (posBoolAxiom i : MvPolynomial (Literal ι) ℚ).support ∪
        (twinCompAxiom i : MvPolynomial (Literal ι) ℚ).support)).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hsum_add : ∑ q ∈ Q, (polyBitSize (π.lifts q) + polyBitSize q) =
      ∑ q ∈ Q, polyBitSize (π.lifts q) + ∑ q ∈ Q, polyBitSize q := Finset.sum_add_distrib
  have hbc : π.bitComplexity =
      (π.squares.map polyBitSize).sum +
        ∑ q ∈ Q, (polyBitSize (π.lifts q) + polyBitSize q) +
        ∑ i : ι, (polyBitSize (π.boolLifts i) + polyBitSize (π.compLifts i) +
          polyBitSize (posBoolAxiom i : MvPolynomial (Literal ι) ℚ) +
          polyBitSize (twinCompAxiom i : MvPolynomial (Literal ι) ℚ)) := rfl
  omega

/-- Maximum absolute coefficient appearing in the proof polynomials (`r_j`, `t_q`, `u_i`, `v_i`)
of a real SOS proof. -/
noncomputable def maxCoeff {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {p : MvPolynomial (Literal ι) ℝ} (π : SOSProof Q p) : ℝ :=
  max (max ((π.squares.map maxCoeffNorm).foldr max 0)
        (Finset.sup Q (fun q => (⟨maxCoeffNorm (π.lifts q), maxCoeffNorm_nonneg _⟩ : NNReal)) :
          NNReal))
    (max (Finset.sup Finset.univ (fun i =>
            (⟨maxCoeffNorm (π.boolLifts i), maxCoeffNorm_nonneg _⟩ : NNReal)) : NNReal)
         (Finset.sup Finset.univ (fun i =>
            (⟨maxCoeffNorm (π.compLifts i), maxCoeffNorm_nonneg _⟩ : NNReal)) : NNReal))

theorem maxCoeffNorm_lifts_le_maxCoeff {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {p : MvPolynomial (Literal ι) ℝ} (π : SOSProof Q p)
    {q : MvPolynomial (Literal ι) ℝ} (hq : q ∈ Q) :
    maxCoeffNorm (π.lifts q) ≤ π.maxCoeff := by
  let f : MvPolynomial (Literal ι) ℝ → NNReal :=
    fun q => ⟨maxCoeffNorm (π.lifts q), maxCoeffNorm_nonneg _⟩
  have h1 : f q ≤ Finset.sup Q f := Finset.le_sup hq
  have h2 : maxCoeffNorm (π.lifts q) ≤ ((Finset.sup Q f : NNReal) : ℝ) := h1
  exact h2.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem maxCoeffNorm_lifts_lt_two_pow_bitComplexity
    {Q : Finset (MvPolynomial (Literal ι) ℚ)} {p : MvPolynomial (Literal ι) ℚ}
    (π : SOSProof Q p) {q : MvPolynomial (Literal ι) ℚ} (hq : q ∈ Q) :
    maxCoeffNorm (toRealPoly (π.lifts q)) < (2 : ℝ) ^ π.bitComplexity := by
  have hle : polyBitSize (π.lifts q) ≤ π.bitComplexity := by
    have hqle : polyBitSize (π.lifts q) + polyBitSize q ≤
        ∑ q' ∈ Q, (polyBitSize (π.lifts q') + polyBitSize q') :=
      Finset.single_le_sum (f := fun q' => polyBitSize (π.lifts q') + polyBitSize q')
        (fun _ _ => Nat.zero_le _) hq
    have hbc : π.bitComplexity =
        (π.squares.map polyBitSize).sum +
          ∑ q' ∈ Q, (polyBitSize (π.lifts q') + polyBitSize q') +
          ∑ i : ι, (polyBitSize (π.boolLifts i) + polyBitSize (π.compLifts i) +
            polyBitSize (posBoolAxiom i : MvPolynomial (Literal ι) ℚ) +
            polyBitSize (twinCompAxiom i : MvPolynomial (Literal ι) ℚ)) := rfl
    omega
  by_cases hne : (toRealPoly (π.lifts q)).support.Nonempty
  · rw [maxCoeffNorm_eq_dite, dite_eq_left_of_eq_true (eq_true hne), Finset.sup'_lt_iff]
    intro m _
    rw [coeff_toRealPoly]
    exact (abs_coeff_lt_two_pow_polyBitSize (π.lifts q) m).trans_le
      (pow_le_pow_right₀ (by norm_num) hle)
  · rw [maxCoeffNorm_eq_dite, dite_eq_right_of_eq_false (eq_false hne)]
    positivity

end SOSProof

/-- `Q ⊢_S p ≥ 0`: there exists a real SOS proof of non-negativity of `p` from `Q` over `S`. -/
def SOSDerives (Q : Finset (MvPolynomial (Literal ι) ℝ))
    (S : Finset (Monomial (Literal ι))) (p : MvPolynomial (Literal ι) ℝ) : Prop :=
  ∃ π : SOSProof Q p, π.Over S

theorem sosDerives_iff {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {S : Finset (Monomial (Literal ι))} {p : MvPolynomial (Literal ι) ℝ} :
    SOSDerives Q S p ↔ ∃ π : SOSProof Q p, π.Over S := Iff.rfl

/-- `Q` has a real SOS refutation over `S` (`Q ⊢_S -1 ≥ 0`). -/
def SOSRefutableOver (Q : Finset (MvPolynomial (Literal ι) ℝ))
    (S : Finset (Monomial (Literal ι))) : Prop :=
  SOSDerives Q S (-1)

theorem sosRefutableOver_iff {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {S : Finset (Monomial (Literal ι))} :
    SOSRefutableOver Q S ↔ SOSDerives Q S (-1) := Iff.rfl

/-- `Q` has a real SOS refutation of degree at most `d`. -/
def SOSRefutableInDegree (Q : Finset (MvPolynomial (Literal ι) ℝ)) (d : ℕ) : Prop :=
  ∃ π : SOSRefutation Q, π.DegreeLe d

theorem sosRefutableInDegree_iff {Q : Finset (MvPolynomial (Literal ι) ℝ)} {d : ℕ} :
    SOSRefutableInDegree Q d ↔ ∃ π : SOSRefutation Q, π.DegreeLe d := Iff.rfl

theorem SOSRefutableInDegree.mono {Q : Finset (MvPolynomial (Literal ι) ℝ)} {d d' : ℕ}
    (h : SOSRefutableInDegree Q d) (hd : d ≤ d') : SOSRefutableInDegree Q d' :=
  let ⟨π, hπ⟩ := h
  ⟨π, hπ.mono hd⟩

/-- Bridge to upstream `Cslib.Logic.PL.SOS.RefutableInDegree`: every twin-variable SOS refutation
of degree at most `d` induces a `Cslib.Logic.PL.SOS.Refutation` of the combined system
`Q.toList ++ boolAxioms ++ complementAxioms` of degree at most `d`. -/
theorem SOSRefutableInDegree.toCslibSOS {Q : Finset (MvPolynomial (Literal ι) ℝ)} {d : ℕ}
    (h : SOSRefutableInDegree Q d) :
    Cslib.Logic.PL.SOS.RefutableInDegree
      (Q.toList ++ (Finset.univ.toList.map (posBoolAxiom (ι := ι) (R := ℝ))) ++
        (Finset.univ.toList.map (twinCompAxiom (ι := ι) (R := ℝ)))) d := by
  classical
  obtain ⟨π, hdeg⟩ := h
  let g : (Q ⊕ ι ⊕ ι) → MvPolynomial (Literal ι) ℝ := fun x =>
    match x with
    | .inl q => π.lifts q.1
    | .inr (.inl i) => π.boolLifts i
    | .inr (.inr i) => π.compLifts i
  let f : (Q ⊕ ι ⊕ ι) → MvPolynomial (Literal ι) ℝ := fun x =>
    match x with
    | .inl q => q.1
    | .inr (.inl i) => posBoolAxiom i
    | .inr (.inr i) => twinCompAxiom i
  refine Cslib.Logic.PL.SOS.RefutableInDegree.of_sum g f ?_ ?_
    (π.squares.map fun r => ((1 : ℝ), r)) ?_ ?_ ?_
  · rintro (⟨q, hq⟩ | i | i)
    · exact List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.2 hq))
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩))
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩)
  · rintro (⟨q, hq⟩ | i | i)
    · exact hdeg.2.1 q hq
    · exact hdeg.2.2.1 i
    · exact hdeg.2.2.2 i
  · intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hp
    exact zero_le_one
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hsq := hdeg.1 r hr
      rw [sq, MvPolynomial.totalDegree_mul_of_isDomain hr0 hr0, ← two_mul] at hsq
      exact hsq
  · simp only [Fintype.sum_sum_type, g, f, List.map_map, Function.comp_def, map_one, one_mul]
    have hQsum : ∑ x : Q, π.lifts x.1 * x.1 = ∑ q ∈ Q, π.lifts q * q :=
      Finset.sum_coe_sort Q fun q => π.lifts q * q
    have hIsum : ∑ i : ι, (π.boolLifts i * posBoolAxiom i + π.compLifts i * twinCompAxiom i) =
        ∑ i : ι, π.boolLifts i * posBoolAxiom i + ∑ i : ι, π.compLifts i * twinCompAxiom i :=
      Finset.sum_add_distrib
    have heq := π.eq
    rw [hQsum]
    linear_combination -heq - hIsum

end SOS

/-! ### Polynomial Calculus Resolution over Rationals (`PCR/ℚ`) -/

section PCR

variable {ι : Type*} [Fintype ι]

/-- A single inference step in an explicit DAG-structured `PCR/ℚ` derivation of length `ℓ`. -/
inductive PCRStep (Q : Finset (MvPolynomial (Literal ι) ℚ)) (i : ℕ) where
  /-- Non-logical axiom `q ∈ Q`. -/
  | nonLogical (q : MvPolynomial (Literal ι) ℚ) (hq : q ∈ Q)
  /-- Logical axiom from `B_ι` (`x_j^2 - x_j`, `\bar{x}_j^2 - \bar{x}_j`, or
  `x_j + \bar{x}_j - 1`). -/
  | logical (p : MvPolynomial (Literal ι) ℚ) (hp : p ∈ PCR.axioms ι ℚ)
  /-- Variable lift `x * p_j` from an earlier line `j < i`. -/
  | mulVar (v : Literal ι) (j : ℕ) (hj : j < i)
  /-- Linear combination `a * p_j + b * p_k` of earlier lines `j, k < i`. -/
  | linComb (a b : ℚ) (j k : ℕ) (hj : j < i) (hk : k < i)

/-- An explicit DAG-structured `PCR/ℚ` derivation from `Q` of length `len`. -/
structure PCRDerivation (Q : Finset (MvPolynomial (Literal ι) ℚ)) where
  /-- Number of lines `ℓ` in the derivation. -/
  len : ℕ
  /-- The justification for each line `i < len`. -/
  step : ∀ i : Fin len, PCRStep Q i.1

namespace PCRDerivation

variable {Q : Finset (MvPolynomial (Literal ι) ℚ)}

/-- The polynomial derived at line `i` of a `PCR/ℚ` derivation. -/
noncomputable def linePoly (π : PCRDerivation Q) (i : ℕ) (hi : i < π.len) :
    MvPolynomial (Literal ι) ℚ :=
  match π.step ⟨i, hi⟩ with
  | .nonLogical q _ => q
  | .logical p _ => p
  | .mulVar v j hj => X v * π.linePoly j (hj.trans hi)
  | .linComb a b j k hj hk =>
    C a * π.linePoly j (hj.trans hi) + C b * π.linePoly k (hk.trans hi)
termination_by i

theorem linePoly_eq (π : PCRDerivation Q) (i : ℕ) (hi : i < π.len) :
    π.linePoly i hi =
      match π.step ⟨i, hi⟩ with
      | .nonLogical q _ => q
      | .logical p _ => p
      | .mulVar v j hj => X v * π.linePoly j (hj.trans hi)
      | .linComb a b j k hj hk =>
        C a * π.linePoly j (hj.trans hi) + C b * π.linePoly k (hk.trans hi) := by
  rw [linePoly]
  cases π.step ⟨i, hi⟩ <;> rfl

/-- The DAG height of line `i`: length of the longest path from an axiom leaf to line `i`. -/
def lineHeight (π : PCRDerivation Q) (i : ℕ) (hi : i < π.len) : ℕ :=
  match π.step ⟨i, hi⟩ with
  | .nonLogical _ _ => 0
  | .logical _ _ => 0
  | .mulVar _ j hj => π.lineHeight j (hj.trans hi) + 1
  | .linComb _ _ j k hj hk =>
    max (π.lineHeight j (hj.trans hi)) (π.lineHeight k (hk.trans hi)) + 1
termination_by i

theorem lineHeight_eq (π : PCRDerivation Q) (i : ℕ) (hi : i < π.len) :
    π.lineHeight i hi =
      match π.step ⟨i, hi⟩ with
      | .nonLogical _ _ => 0
      | .logical _ _ => 0
      | .mulVar _ j hj => π.lineHeight j (hj.trans hi) + 1
      | .linComb _ _ j k hj hk =>
        max (π.lineHeight j (hj.trans hi)) (π.lineHeight k (hk.trans hi)) + 1 := by
  rw [lineHeight]
  cases π.step ⟨i, hi⟩ <;> rfl

/-- Every line has height at most its index `i`, hence strictly less than `π.len`. -/
theorem lineHeight_le_index (π : PCRDerivation Q) (i : Fin π.len) :
    π.lineHeight i.1 i.2 ≤ i.1 := by
  rcases i with ⟨i, hi⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [lineHeight_eq π i hi]
    cases hst : π.step ⟨i, hi⟩ with
    | nonLogical _ _ => exact Nat.zero_le _
    | logical _ _ => exact Nat.zero_le _
    | mulVar _ j hj =>
      exact Nat.add_one_le_iff.2 ((ih j hj (hj.trans hi)).trans_lt hj)
    | linComb _ _ j k hj hk =>
      exact Nat.add_one_le_iff.2
        (max_lt ((ih j hj (hj.trans hi)).trans_lt hj) ((ih k hk (hk.trans hi)).trans_lt hk))

/-- The height of a derivation: DAG height of its final line. -/
def height (π : PCRDerivation Q) : ℕ :=
  if h : 0 < π.len then π.lineHeight (π.len - 1) (Nat.sub_lt h Nat.zero_lt_one) else 0

theorem height_eq_of_pos (π : PCRDerivation Q) (h : 0 < π.len) :
    π.height = π.lineHeight (π.len - 1) (Nat.sub_lt h Nat.zero_lt_one) := by
  simp [height, h]

/-- The maximum DAG height over all lines in the derivation. -/
def maxHeight (π : PCRDerivation Q) : ℕ :=
  Finset.univ.sup fun i : Fin π.len => π.lineHeight i.1 i.2

theorem lineHeight_le_maxHeight (π : PCRDerivation Q) (i : Fin π.len) :
    π.lineHeight i.1 i.2 ≤ π.maxHeight :=
  Finset.le_sup (f := fun j : Fin π.len => π.lineHeight j.1 j.2) (Finset.mem_univ i)

theorem height_le_maxHeight (π : PCRDerivation Q) : π.height ≤ π.maxHeight := by
  unfold height maxHeight
  split_ifs with h
  · exact Finset.le_sup (f := fun i : Fin π.len => π.lineHeight i.1 i.2)
      (Finset.mem_univ ⟨π.len - 1, Nat.sub_lt h Nat.zero_lt_one⟩)
  · exact Nat.zero_le _

theorem maxHeight_lt_len (π : PCRDerivation Q) (h : 0 < π.len) : π.maxHeight < π.len := by
  unfold maxHeight
  rw [Finset.sup_lt_iff h]
  intro i _
  exact (π.lineHeight_le_index i).trans_lt i.2

/-- A `PCR/ℚ` derivation is a refutation if it is nonempty and its final line is `1`. -/
def IsRefutation (π : PCRDerivation Q) : Prop :=
  ∃ h : 0 < π.len, π.linePoly (π.len - 1) (Nat.sub_lt h Nat.zero_lt_one) = 1

theorem isRefutation_iff {π : PCRDerivation Q} :
    π.IsRefutation ↔ ∃ h : 0 < π.len, π.linePoly (π.len - 1) (Nat.sub_lt h Nat.zero_lt_one) = 1 :=
  Iff.rfl

/-- The derivation has degree at most `d`. -/
def DegreeLe (π : PCRDerivation Q) (d : ℕ) : Prop :=
  ∀ i : Fin π.len, (π.linePoly i.1 i.2).totalDegree ≤ d

theorem degreeLe_iff {π : PCRDerivation Q} {d : ℕ} :
    π.DegreeLe d ↔ ∀ i : Fin π.len, (π.linePoly i.1 i.2).totalDegree ≤ d := Iff.rfl

/-- The set of all distinct monomials appearing in the derivation. -/
noncomputable def distinctMonomials (π : PCRDerivation Q) : Finset (Monomial (Literal ι)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin π.len => (π.linePoly i.1 i.2).support

theorem mem_distinctMonomials {π : PCRDerivation Q} {m : Monomial (Literal ι)} :
    m ∈ π.distinctMonomials ↔ ∃ i : Fin π.len, m ∈ (π.linePoly i.1 i.2).support := by
  classical
  simp [distinctMonomials]

/-- The monomial-size of the derivation (monomials counted with multiplicity across lines). -/
noncomputable def monomialSize (π : PCRDerivation Q) : ℕ :=
  ∑ i : Fin π.len, (π.linePoly i.1 i.2).support.card

theorem monomialSize_eq (π : PCRDerivation Q) :
    π.monomialSize = ∑ i : Fin π.len, (π.linePoly i.1 i.2).support.card := by rfl

/-- `π` uses only monomials from `S`. -/
def UsesMonomials (π : PCRDerivation Q) (S : Finset (Monomial (Literal ι))) : Prop :=
  π.distinctMonomials ⊆ S

theorem usesMonomials_iff {π : PCRDerivation Q} {S : Finset (Monomial (Literal ι))} :
    π.UsesMonomials S ↔ π.distinctMonomials ⊆ S := Iff.rfl

/-- `π` is `R`-bounded: every coefficient in every line and every linear-combination scalar has
absolute value at most `R`. -/
def IsBounded (π : PCRDerivation Q) (R : ℝ) : Prop :=
  (∀ i : Fin π.len, ∀ m, (|(π.linePoly i.1 i.2).coeff m| : ℝ) ≤ R) ∧
  (∀ i : Fin π.len, ∀ a b j k hj hk, π.step i = .linComb a b j k hj hk →
    (|a| : ℝ) ≤ R ∧ (|b| : ℝ) ≤ R)

theorem isBounded_iff {π : PCRDerivation Q} {R : ℝ} :
    π.IsBounded R ↔
      (∀ i : Fin π.len, ∀ m, (|(π.linePoly i.1 i.2).coeff m| : ℝ) ≤ R) ∧
      (∀ i : Fin π.len, ∀ a b j k hj hk, π.step i = .linComb a b j k hj hk →
        (|a| : ℝ) ≤ R ∧ (|b| : ℝ) ≤ R) := Iff.rfl

/-- Binary bit-length of the scalar parameters of a single PCR step. -/
def stepScalarBitSize {i : ℕ} : PCRStep Q i → ℕ
  | .nonLogical _ _ => 1
  | .logical _ _ => 1
  | .mulVar _ _ _ => 1
  | .linComb a b _ _ _ _ => 1 + ratBitSize a + ratBitSize b

/-- Explicit binary bit-complexity of a `PCR/ℚ` derivation: sum over all lines of the binary
lengths of the line polynomial and any linear-combination scalars (in reduced binary form). -/
noncomputable def bitComplexity (π : PCRDerivation Q) : ℕ :=
  ∑ i : Fin π.len, (polyBitSize (π.linePoly i.1 i.2) + stepScalarBitSize (π.step i))

theorem len_le_bitComplexity (π : PCRDerivation Q) : π.len ≤ π.bitComplexity := by
  calc π.len = ∑ _i : Fin π.len, 1 := by simp
    _ ≤ ∑ i : Fin π.len, (polyBitSize (π.linePoly i.1 i.2) + stepScalarBitSize (π.step i)) :=
      Finset.sum_le_sum fun i _ => by
        cases π.step i <;> simp only [stepScalarBitSize] <;> omega

theorem card_distinctMonomials_le_bitComplexity (π : PCRDerivation Q) :
    π.distinctMonomials.card ≤ π.bitComplexity := by
  classical
  calc π.distinctMonomials.card
      ≤ ∑ i : Fin π.len, (π.linePoly i.1 i.2).support.card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin π.len, polyBitSize (π.linePoly i.1 i.2) :=
      Finset.sum_le_sum fun i _ => card_support_le_polyBitSize _
    _ ≤ π.bitComplexity :=
      Finset.sum_le_sum fun i _ => Nat.le_add_right _ _

theorem isBounded_two_pow_bitComplexity (π : PCRDerivation Q) :
    π.IsBounded ((2 : ℝ) ^ π.bitComplexity) := by
  constructor
  · intro i m
    have hle : polyBitSize (π.linePoly i.1 i.2) ≤ π.bitComplexity :=
      (Nat.le_add_right _ _).trans
        (Finset.single_le_sum (f := fun j : Fin π.len =>
            polyBitSize (π.linePoly j.1 j.2) + stepScalarBitSize (π.step j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact ((abs_coeff_lt_two_pow_polyBitSize _ m).trans_le
      (pow_le_pow_right₀ (by norm_num) hle)).le
  · intro i a b j k hj hk hst
    have hle : stepScalarBitSize (π.step i) ≤ π.bitComplexity :=
      (Nat.le_add_left _ _).trans
        (Finset.single_le_sum (f := fun l : Fin π.len =>
            polyBitSize (π.linePoly l.1 l.2) + stepScalarBitSize (π.step l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [hst, stepScalarBitSize] at hle
    exact ⟨((abs_rat_lt_two_pow_ratBitSize a).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega))).le,
      ((abs_rat_lt_two_pow_ratBitSize b).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega))).le⟩

/-- Prefix lines of a `PCR/ℚ` derivation, in reverse order matching `Cslib.Logic.PL.PC.IsProof`. -/
noncomputable def toPCListPrefix (π : PCRDerivation Q) : ∀ k : ℕ, k ≤ π.len →
    List (MvPolynomial (Literal ι) ℚ)
  | 0, _ => []
  | k + 1, hk => π.linePoly k hk :: π.toPCListPrefix k (Nat.le_of_succ_le hk)

theorem linePoly_mem_toPCListPrefix (π : PCRDerivation Q) {k j : ℕ} (hk : k ≤ π.len) (hj : j < k) :
    π.linePoly j (hj.trans_le hk) ∈ π.toPCListPrefix k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [toPCListPrefix, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · exact Or.inr (ih (Nat.le_of_succ_le hk) hlt)
    · exact Or.inl rfl

/-- Bridge to upstream `Cslib.Logic.PL.PC.IsProof`: every `PCRDerivation Q` yields a valid
`PC.IsProof (Q.toList ++ PCR.axioms ι ℚ)` with matching `size` and `degree`. -/
theorem toPCListPrefix_isProof (π : PCRDerivation Q) (k : ℕ) (hk : k ≤ π.len) :
    PC.IsProof (Q.toList ++ PCR.axioms ι ℚ) (π.toPCListPrefix k hk) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    simp only [toPCListPrefix]
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [linePoly_eq π k hk]
    cases hst : π.step ⟨k, hk⟩ with
    | nonLogical q hq =>
      exact hprev.mem (List.mem_append_left _ (Finset.mem_toList.2 hq))
    | logical p hp =>
      exact hprev.mem (List.mem_append_right _ hp)
    | mulVar v j hj =>
      exact hprev.mulVar v (π.linePoly_mem_toPCListPrefix (Nat.le_of_succ_le hk) hj)
    | linComb a b j k' hj hk' =>
      exact hprev.linear a b (π.linePoly_mem_toPCListPrefix (Nat.le_of_succ_le hk) hj)
        (π.linePoly_mem_toPCListPrefix (Nat.le_of_succ_le hk) hk')

theorem toPCList_isProof (π : PCRDerivation Q) :
    PC.IsProof (Q.toList ++ PCR.axioms ι ℚ) (π.toPCListPrefix π.len le_rfl) :=
  π.toPCListPrefix_isProof π.len le_rfl

theorem IsRefutation.one_mem_toPCList {π : PCRDerivation Q} (h : π.IsRefutation) :
    (1 : MvPolynomial (Literal ι) ℚ) ∈ π.toPCListPrefix π.len le_rfl := by
  obtain ⟨hlen, h1⟩ := h
  rw [← h1]
  exact π.linePoly_mem_toPCListPrefix le_rfl (Nat.sub_lt hlen Nat.zero_lt_one)

end PCRDerivation

end PCR

/-! ### Knapsack and the Constraint Family `Q_n` (Section 4) -/

section Constraints

variable {R : Type*} [CommRing R]

/-- The Knapsack polynomial `KNAPSACK(m, k)`: `∑_{j ∈ [m]} x_j - k`. -/
noncomputable def knapsackPoly (m : ℕ) (k : R) : MvPolynomial (Literal (Fin m)) R :=
  (∑ j : Fin m, posVar j) - C k

theorem knapsackPoly_eq (m : ℕ) (k : R) :
    knapsackPoly m k = (∑ j : Fin m, posVar j) - C k := by rfl

/-- The variable index type for `Q_n`: `n` blocks of `2n` twin-variable pairs. -/
abbrev QVar (n : ℕ) := Fin n × Fin (2 * n)

theorem card_QVar (n : ℕ) : Fintype.card (QVar n) = n * (2 * n) := by
  simp [QVar]

/-- The `i`-th centered knapsack polynomial `ks_i = ∑_{j ∈ [2n]} x_{i, j} - n`. -/
noncomputable def ksPoly (n : ℕ) (i : Fin n) : MvPolynomial (Literal (QVar n)) R :=
  (∑ j : Fin (2 * n), posVar (i, j)) - C (n : R)

theorem ksPoly_eq (n : ℕ) (i : Fin n) :
    ksPoly (R := R) n i = (∑ j : Fin (2 * n), posVar (i, j)) - C (n : R) := by rfl

end Constraints

section ConstraintsQ

/-- The constraint set `Q_n` (for `n ≥ 1`, over a field `R`):
I) `ks_0 - 1/2 = 0`,
II) `ks_i^2 - ks_{i+1} = 0` for `i < n - 1`,
III) `ks_{n-1}^2 = 0`. -/
noncomputable def constraintsQ (R : Type*) [Field R] (n : ℕ) (hn : 0 < n) :
    Finset (MvPolynomial (Literal (QVar n)) R) := by
  classical
  let q1 : MvPolynomial (Literal (QVar n)) R := ksPoly n ⟨0, hn⟩ - C ((2 : R)⁻¹)
  let q3 : MvPolynomial (Literal (QVar n)) R :=
    (ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2
  let q2 : Finset (MvPolynomial (Literal (QVar n)) R) :=
    (Finset.univ : Finset (Fin (n - 1))).image fun i =>
      (ksPoly n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩) ^ 2 -
        ksPoly n ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  exact insert q1 (insert q3 q2)

theorem mem_constraintsQ_iff {R : Type*} [Field R] {n : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Literal (QVar n)) R} :
    p ∈ constraintsQ R n hn ↔
      p = ksPoly n ⟨0, hn⟩ - C ((2 : R)⁻¹) ∨
      p = (ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2 ∨
      ∃ i : Fin (n - 1),
        (ksPoly n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩) ^ 2 -
          ksPoly n ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ = p := by
  classical
  simp [constraintsQ]

theorem ks1_sub_half_mem_constraintsQ {R : Type*} [Field R] {n : ℕ} (hn : 0 < n) :
    (ksPoly n ⟨0, hn⟩ - C ((2 : R)⁻¹)) ∈ constraintsQ R n hn := by
  classical
  simp [constraintsQ]

theorem ksLast_sq_mem_constraintsQ {R : Type*} [Field R] {n : ℕ} (hn : 0 < n) :
    ((ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2 : MvPolynomial (Literal (QVar n)) R) ∈
      constraintsQ R n hn := by
  classical
  simp [constraintsQ]

theorem ksStep_mem_constraintsQ {R : Type*} [Field R] {n : ℕ} (hn : 0 < n) (i : Fin (n - 1)) :
    ((ksPoly n ⟨i.1, by omega⟩) ^ 2 - ksPoly n ⟨i.1 + 1, by omega⟩ :
      MvPolynomial (Literal (QVar n)) R) ∈ constraintsQ R n hn := by
  classical
  simp only [constraintsQ, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem toRealPoly_ksPoly (n : ℕ) (i : Fin n) :
    toRealPoly (ksPoly (R := ℚ) n i) = ksPoly (R := ℝ) n i := by
  simp [toRealPoly, ksPoly, posVar]

theorem image_toRealPoly_constraintsQ {n : ℕ} (hn : 0 < n) :
    SOSProof.imageToRealPoly (constraintsQ ℚ n hn) = constraintsQ ℝ n hn := by
  have h1 : toRealPoly (ksPoly (R := ℚ) n ⟨0, hn⟩ - C ((2 : ℚ)⁻¹)) =
      ksPoly (R := ℝ) n ⟨0, hn⟩ - C ((2 : ℝ)⁻¹) := by
    change MvPolynomial.map (Rat.castHom ℝ) (ksPoly (R := ℚ) n ⟨0, hn⟩ - C ((2 : ℚ)⁻¹)) = _
    rw [map_sub, MvPolynomial.map_C]
    change toRealPoly (ksPoly (R := ℚ) n ⟨0, hn⟩) - _ = _
    rw [toRealPoly_ksPoly]
    simp
  have h3 : toRealPoly ((ksPoly (R := ℚ) n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2) =
      (ksPoly (R := ℝ) n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2 := by
    change MvPolynomial.map (Rat.castHom ℝ)
      ((ksPoly (R := ℚ) n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2) = _
    rw [map_pow]
    change toRealPoly (ksPoly (R := ℚ) n _) ^ 2 = _
    rw [toRealPoly_ksPoly]
  have h2 (i : Fin (n - 1)) :
      toRealPoly ((ksPoly (R := ℚ) n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩) ^ 2 -
        ksPoly (R := ℚ) n ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) =
      (ksPoly (R := ℝ) n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩) ^ 2 -
        ksPoly (R := ℝ) n ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := by
    change MvPolynomial.map (Rat.castHom ℝ) _ = _
    rw [map_sub, map_pow]
    change toRealPoly (ksPoly (R := ℚ) n _) ^ 2 - toRealPoly (ksPoly (R := ℚ) n _) = _
    rw [toRealPoly_ksPoly, toRealPoly_ksPoly]
  ext p
  simp only [SOSProof.imageToRealPoly, Finset.mem_image, constraintsQ, Finset.mem_insert,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl | rfl | ⟨i, rfl⟩, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨i, (h2 i).symm⟩)
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact ⟨_, Or.inl rfl, h1⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h3⟩
    · exact ⟨_, Or.inr (Or.inr ⟨i, rfl⟩), h2 i⟩

end ConstraintsQ

end Papers.arxiv_2105_07525

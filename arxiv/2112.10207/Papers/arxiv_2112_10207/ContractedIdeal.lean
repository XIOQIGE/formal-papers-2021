module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung Kyu Jun, "On the non primality of
   certain symmetric ideals", arXiv:2112.10207, https://arxiv.org/abs/2112.10207. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Logic.Equiv.Basic
public import Papers.arxiv_2112_10207.BettiTables
public import Papers.arxiv_2112_10207.LinearAlgebra

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifted Power Ideals, Contracted Monomials, and Examples

In `MvPolynomial (Fin 3) k` (modeling $S = k[\delta, x, y]$ with `X 0` for $\delta$, `X 1` for $x$,
and `X 2` for $y$) and `MvPolynomial (Fin 2) k` (modeling $k[x, y]$ with `X 0` for $x$ and `X 1`
for $y$, embedded via `MvPolynomial.rename Fin.succ`), this module formalizes the four-generator
shifted power ideal
$$J(N) = \langle \delta^N, (\delta + x)^N, (\delta + y)^N, (\delta + x + y)^N \rangle$$
and its contraction $\mathfrak{J}(N) = J(N) \cap k[x, y]$, proved unconditionally in Lean with
standard axioms:

1. **Shifted power ideals, contractions, and symmetries**:
   we define $J(N)$ (`shiftedPowerIdeal`) and $\mathfrak{J}(N)$ (`contractedShiftedIdeal`), identify
   $J(N)$ with the $r = 2$ subset-sum power ideal $I_2^{(N)}$, prove invariance under swapping
   $x \leftrightarrow y$, and construct the involutive $k$-algebra automorphism $\phi$ sending
   $\delta \mapsto \delta + x$, $x \mapsto -x$, $y \mapsto y$ (`phiSymmetry`), which preserves
   $J(N)$ by interchanging $\delta \leftrightarrow \delta + x$ and
   $\delta + y \leftrightarrow \delta + x + y$.
2. **Contracted monomial inclusion and change-of-variables membership**:
   via the anti-diagonal binomial Sylvester solver from `LinearAlgebra` and an injective
   localization-free homogenization homomorphism over arbitrary commutative rings, we prove that
   $x^{2i + 1} y^{2j + 1} \in \mathfrak{J}(N)$ whenever $i + j + 2 = N$ and the lower-left binomial
   minors of order $\le N$ are units (`mem_contractedShiftedIdeal_of_isUnit_minors`), deduce over
   any characteristic-zero field that
   $$\langle x^{2N - 1}, y^{2N - 1}, x^{2i + 1} y^{2j + 1} \mid i + j = N - 2 \rangle \subseteq
     \mathfrak{J}(N)$$
   (`monomialIdeal_le_contractedShiftedIdeal`), obtain $(xy)^{2n - 1} \in J(2n)$
   (`xy_pow_mem_shiftedPowerIdeal`), and establish the $r = 2$ case of the multi-variable subset-sum
   power conjecture (`moreVariablesConjectureAt_two`).
3. **Explicit degree-$4$ identity and contracted-ideal conjecture**:
   we formalize the explicit degree-$2$ cofactor polynomials witnessing $(xy)^3 \in J(4)$
   (`example_four_identity`), state the conjecture that $\mathfrak{J}(N)$ equals its expected
   monomial subideal (`ContractedIdealConjecture`), and prove the base cases $N = 1$ over any
   commutative ring (`contractedIdealConjectureAt_one`) and $N = 2$ over any characteristic-zero
   field (`contractedIdealConjectureAt_two`).

## Main declarations

* `Papers.«arxiv-2112.10207».shiftedPowerIdeal`,
  `Papers.«arxiv-2112.10207».contractedShiftedIdeal`: $J(N)$ and $\mathfrak{J}(N) = J(N) \cap
  k[x, y]$.
* `Papers.«arxiv-2112.10207».phiSymmetry`, `Papers.«arxiv-2112.10207».phiSymmetry_involutive`,
  `Papers.«arxiv-2112.10207».map_phiSymmetry_shiftedPowerIdeal`: involutive symmetry automorphism
  $\phi$ preserving $J(N)$.
* `Papers.«arxiv-2112.10207».mem_contractedShiftedIdeal_of_isUnit_minors`: commutative-ring
  criterion for $x^{2i + 1} y^{2j + 1} \in \mathfrak{J}(N)$ under unit lower-left binomial minors.
* `Papers.«arxiv-2112.10207».monomialIdeal_le_contractedShiftedIdeal`: inclusion of the expected
  monomial ideal in $\mathfrak{J}(N)$ for $N \ge 1$ over characteristic-zero fields.
* `Papers.«arxiv-2112.10207».xy_pow_mem_shiftedPowerIdeal`: $(xy)^{2n - 1} \in J(2n)$ for $n \ge 1$.
* `Papers.«arxiv-2112.10207».moreVariablesConjectureAt_two`: proof of `MoreVariablesConjectureAt K 2
  n` for $n \ge 1$.
* `Papers.«arxiv-2112.10207».exampleA`, `Papers.«arxiv-2112.10207».exampleB`,
  `Papers.«arxiv-2112.10207».exampleC`, `Papers.«arxiv-2112.10207».exampleD`,
  `Papers.«arxiv-2112.10207».example_four_identity`: explicit polynomial identity for $(xy)^3 \in
  J(4)$.
* `Papers.«arxiv-2112.10207».expectedContractedIdeal`,
  `Papers.«arxiv-2112.10207».ContractedIdealConjectureAt`,
  `Papers.«arxiv-2112.10207».ContractedIdealConjecture`,
  `Papers.«arxiv-2112.10207».contractedIdealConjectureAt_one`,
  `Papers.«arxiv-2112.10207».contractedIdealConjectureAt_two`: contracted-ideal monomial conjecture
  and unconditional proofs for $N = 1$ and $N = 2$.

## Source correspondence

* Section 3, Lemma 3.2 (`\label{lemma:changeofvariables}`) and Section 3.1 proof (Equations
  `\label{eqn:xy in I(2n)}`, `\label{eqn:for st}`, `\label{relbnd}`,
  `\label{relations between c,d}`, `\label{eqn:theeqn}`): `shiftedPowerIdeal`,
  `xy_pow_mem_shiftedPowerIdeal`.
* Section 3.1, Remark (lines 516–526): `phiSymmetry`, `phiSymmetry_involutive`,
  `map_phiSymmetry_shiftedPowerIdeal`.
* Section 3.1, Example 3.4 (lines 528–557): `exampleA`, `exampleB`, `exampleC`, `exampleD`,
  `example_four_identity`.
* Section 3.1, Remark 3.5 (lines 559–560): `mem_contractedShiftedIdeal_of_isUnit_minors`.
* Section 3.1, Theorem 3.6 (`\label{theorem:generalization}`): `contractedShiftedIdeal`,
  `monomialIdeal_le_contractedShiftedIdeal`.
* Section 3.1, Conjecture 3.7 (`\label{Conj:contracted ideal}`): `expectedContractedIdeal`,
  `ContractedIdealConjectureAt`, `ContractedIdealConjecture`, `contractedIdealConjectureAt_one`,
  `contractedIdealConjectureAt_two`.
* Section 4.1, line 588 ($r = 2$ case of `\label{Conj:more variables}`):
  `subsetPowerIdeal_two_eq_shiftedPowerIdeal`, `moreVariablesConjectureAt_two`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2112_10207

/-! ### Part A: Shifted Power Ideals, Contractions, and Symmetries -/

/-- The shifted power ideal
`J(N) = ⟨δ^N, (δ + x)^N, (δ + y)^N, (δ + x + y)^N⟩` in `MvPolynomial (Fin 3) k`, where `X 0`
models `δ`, `X 1` models `x`, and `X 2` models `y`. -/
noncomputable def shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span
    { (MvPolynomial.X 0) ^ N,
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ N,
      (MvPolynomial.X 0 + MvPolynomial.X 2) ^ N,
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ N }

/-- Definitional unfolding of `shiftedPowerIdeal`. -/
theorem shiftedPowerIdeal_def (k : Type*) [CommSemiring k] (N : ℕ) :
    shiftedPowerIdeal k N =
      Ideal.span
        { (MvPolynomial.X 0) ^ N,
          (MvPolynomial.X 0 + MvPolynomial.X 1) ^ N,
          (MvPolynomial.X 0 + MvPolynomial.X 2) ^ N,
          (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ N } := by
  rfl

/-- The first generator `X 0 ^ N` belongs to `shiftedPowerIdeal k N`. -/
theorem X_zero_pow_mem_shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ N ∈ shiftedPowerIdeal k N := by
  exact Ideal.subset_span (by simp)

/-- The second generator `(X 0 + X 1) ^ N` belongs to `shiftedPowerIdeal k N`. -/
theorem add_X_one_pow_mem_shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ N ∈ shiftedPowerIdeal k N := by
  exact Ideal.subset_span (by simp)

/-- The third generator `(X 0 + X 2) ^ N` belongs to `shiftedPowerIdeal k N`. -/
theorem add_X_two_pow_mem_shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ^ N ∈ shiftedPowerIdeal k N := by
  exact Ideal.subset_span (by simp)

/-- The fourth generator `(X 0 + X 1 + X 2) ^ N` belongs to `shiftedPowerIdeal k N`. -/
theorem add_X_one_add_X_two_pow_mem_shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ^ N ∈
      shiftedPowerIdeal k N := by
  exact Ideal.subset_span (by simp)

/-- At `r = 2`, the subset-sum power ideal `subsetPowerIdeal k 2 N` coincides with
`shiftedPowerIdeal k N`. -/
theorem subsetPowerIdeal_two_eq_shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    subsetPowerIdeal k 2 N = shiftedPowerIdeal k N := by
  apply le_antisymm
  · rw [subsetPowerIdeal_def, Ideal.span_le]
    rintro _ ⟨S, rfl⟩
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      have hsum : shiftedSubsetSumVar k S =
          MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
        rw [hS, shiftedSubsetSumVar_def, subsetSumVar_def, Fin.sum_univ_two, add_assoc]; rfl
      rw [hsum]; exact add_X_one_add_X_two_pow_mem_shiftedPowerIdeal k N
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, shiftedSubsetSumVar_singleton]; exact add_X_one_pow_mem_shiftedPowerIdeal k N
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, shiftedSubsetSumVar_singleton]; exact add_X_two_pow_mem_shiftedPowerIdeal k N
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hS, shiftedSubsetSumVar_empty]; exact X_zero_pow_mem_shiftedPowerIdeal k N
  · rw [shiftedPowerIdeal_def, Ideal.span_le]
    rintro p (rfl | rfl | rfl | rfl)
    · simpa using shiftedSubsetSumVar_pow_mem_subsetPowerIdeal k N (∅ : Finset (Fin 2))
    · simpa using shiftedSubsetSumVar_pow_mem_subsetPowerIdeal k N ({0} : Finset (Fin 2))
    · simpa using shiftedSubsetSumVar_pow_mem_subsetPowerIdeal k N ({1} : Finset (Fin 2))
    · have hsum : (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 :
          MvPolynomial (Fin 3) k) = shiftedSubsetSumVar k (Finset.univ : Finset (Fin 2)) := by
        rw [shiftedSubsetSumVar_def, subsetSumVar_def, Fin.sum_univ_two, add_assoc]; rfl
      rw [hsum]; exact shiftedSubsetSumVar_pow_mem_subsetPowerIdeal k N Finset.univ

/-- The contracted ideal `𝔙(N) = J(N) ∩ k[x, y]` in `MvPolynomial (Fin 2) k`, defined as the
preimage of `shiftedPowerIdeal k N` under `MvPolynomial.rename Fin.succ` (`X 0 ↦ X 1`,
`X 1 ↦ X 2`). -/
noncomputable def contractedShiftedIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    Ideal (MvPolynomial (Fin 2) k) :=
  (shiftedPowerIdeal k N).comap (MvPolynomial.rename Fin.succ)

/-- Definitional unfolding of `contractedShiftedIdeal`. -/
theorem contractedShiftedIdeal_def (k : Type*) [CommSemiring k] (N : ℕ) :
    contractedShiftedIdeal k N =
      (shiftedPowerIdeal k N).comap (MvPolynomial.rename Fin.succ) := by
  rfl

/-- Membership in `contractedShiftedIdeal k N` holds if and only if renaming `X 0 ↦ X 1` and
`X 1 ↦ X 2` lands in `shiftedPowerIdeal k N`. -/
@[simp, grind =]
theorem mem_contractedShiftedIdeal_iff {k : Type*} [CommSemiring k] {N : ℕ}
    {f : MvPolynomial (Fin 2) k} :
    f ∈ contractedShiftedIdeal k N ↔
      MvPolynomial.rename Fin.succ f ∈ shiftedPowerIdeal k N := by
  rfl

private theorem rename_swap_mem_shiftedPowerIdeal {k : Type*} [CommSemiring k] {N : ℕ}
    {g : MvPolynomial (Fin 3) k} (hg : g ∈ shiftedPowerIdeal k N) :
    MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) g ∈ shiftedPowerIdeal k N := by
  have hs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  have hle : shiftedPowerIdeal k N ≤
      (shiftedPowerIdeal k N).comap (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)) := by
    rw [shiftedPowerIdeal_def, Ideal.span_le]
    rintro p (rfl | rfl | rfl | rfl) <;>
      change MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) _ ∈ shiftedPowerIdeal k N
    · simp only [map_pow, MvPolynomial.rename_X, hs0]
      exact X_zero_pow_mem_shiftedPowerIdeal k N
    · simp only [map_pow, map_add, MvPolynomial.rename_X, hs0, hs1]
      exact add_X_two_pow_mem_shiftedPowerIdeal k N
    · simp only [map_pow, map_add, MvPolynomial.rename_X, hs0, hs2]
      exact add_X_one_pow_mem_shiftedPowerIdeal k N
    · simp only [map_pow, map_add, MvPolynomial.rename_X, hs0, hs1, hs2, add_right_comm]
      exact add_X_one_add_X_two_pow_mem_shiftedPowerIdeal k N
  exact hle hg

/-- Swapping `X 1` and `X 2` preserves `shiftedPowerIdeal k N`. -/
theorem map_swap_shiftedPowerIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    Ideal.map (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)).toRingHom
      (shiftedPowerIdeal k N) = shiftedPowerIdeal k N := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; intro g hg; exact rename_swap_mem_shiftedPowerIdeal hg
  · intro g hg
    have hinv : MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)
        (MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) g) = g := by
      rw [MvPolynomial.rename_rename]
      have hswap : (Equiv.swap (1 : Fin 3) 2) ∘ (Equiv.swap (1 : Fin 3) 2) = id := by
        funext i; simp
      rw [hswap, MvPolynomial.rename_id, AlgHom.id_apply]
    rw [← hinv]; exact Ideal.mem_map_of_mem _ (rename_swap_mem_shiftedPowerIdeal hg)

/-- Swapping `X 0` and `X 1` preserves membership in `contractedShiftedIdeal k N`. -/
theorem rename_swap_mem_contractedShiftedIdeal_iff {k : Type*} [CommSemiring k] {N : ℕ}
    (f : MvPolynomial (Fin 2) k) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f ∈ contractedShiftedIdeal k N ↔
      f ∈ contractedShiftedIdeal k N := by
  have hcomm : (Fin.succ : Fin 2 → Fin 3) ∘ Equiv.swap (0 : Fin 2) 1 =
      Equiv.swap (1 : Fin 3) 2 ∘ Fin.succ := by funext i; fin_cases i <;> decide
  constructor
  · intro hf
    rw [mem_contractedShiftedIdeal_iff, MvPolynomial.rename_rename, hcomm,
      ← MvPolynomial.rename_rename] at hf
    have hf' := rename_swap_mem_shiftedPowerIdeal hf
    rw [MvPolynomial.rename_rename] at hf'
    have hswap : (Equiv.swap (1 : Fin 3) 2) ∘ (Equiv.swap (1 : Fin 3) 2) = id := by funext i; simp
    rwa [hswap, MvPolynomial.rename_id, AlgHom.id_apply] at hf'
  · intro hf
    rw [mem_contractedShiftedIdeal_iff, MvPolynomial.rename_rename, hcomm,
      ← MvPolynomial.rename_rename]
    exact rename_swap_mem_shiftedPowerIdeal hf

/-- Swapping `X 0` and `X 1` maps `contractedShiftedIdeal k N` onto itself. -/
theorem map_swap_contractedShiftedIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    Ideal.map (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
      (contractedShiftedIdeal k N) = contractedShiftedIdeal k N := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; intro f hf
    exact (rename_swap_mem_contractedShiftedIdeal_iff f).mpr hf
  · intro f hf
    have hf' := (rename_swap_mem_contractedShiftedIdeal_iff f).mpr hf
    have hinv : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f) = f := by
      rw [MvPolynomial.rename_rename]
      have hswap : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
        funext i; simp
      rw [hswap, MvPolynomial.rename_id, AlgHom.id_apply]
    rw [← hinv]; exact Ideal.mem_map_of_mem _ hf'

private def fin3Vec {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] private theorem fin3Vec_zero {α : Type*} (a b c : α) : fin3Vec a b c 0 = a := rfl
@[simp] private theorem fin3Vec_one {α : Type*} (a b c : α) : fin3Vec a b c 1 = b := rfl
@[simp] private theorem fin3Vec_two {α : Type*} (a b c : α) : fin3Vec a b c 2 = c := rfl

private noncomputable def phiAlgHom (k : Type*) [CommRing k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval (fin3Vec (MvPolynomial.X 0 + MvPolynomial.X 1) (-MvPolynomial.X 1)
    (MvPolynomial.X 2))

private theorem phiAlgHom_comp_self (k : Type*) [CommRing k] :
    (phiAlgHom k).comp (phiAlgHom k) = AlgHom.id k (MvPolynomial (Fin 3) k) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [phiAlgHom]

/-- The involutive `k`-algebra automorphism `ϕ` of `MvPolynomial (Fin 3) k` sending `X 0 ↦ X 0 +
X 1`, `X 1 ↦ -X 1`, and `X 2 ↦ X 2`, which interchanges `δ ↔ δ + x` and `δ + y ↔ δ + x + y`. -/
noncomputable def phiSymmetry (k : Type*) [CommRing k] :
    MvPolynomial (Fin 3) k ≃ₐ[k] MvPolynomial (Fin 3) k :=
  AlgEquiv.ofAlgHom (phiAlgHom k) (phiAlgHom k) (phiAlgHom_comp_self k) (phiAlgHom_comp_self k)

/-- On `X 0`, `phiSymmetry` evaluates to `X 0 + X 1`. -/
@[simp, grind =]
theorem phiSymmetry_X_zero (k : Type*) [CommRing k] :
    phiSymmetry k (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [phiSymmetry, phiAlgHom]

/-- On `X 1`, `phiSymmetry` evaluates to `-X 1`. -/
@[simp, grind =]
theorem phiSymmetry_X_one (k : Type*) [CommRing k] :
    phiSymmetry k (MvPolynomial.X 1) = -MvPolynomial.X 1 := by
  simp [phiSymmetry, phiAlgHom]

/-- On `X 2`, `phiSymmetry` evaluates to `X 2`. -/
@[simp, grind =]
theorem phiSymmetry_X_two (k : Type*) [CommRing k] :
    phiSymmetry k (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  simp [phiSymmetry, phiAlgHom]

/-- The automorphism `phiSymmetry` is an involution. -/
theorem phiSymmetry_involutive (k : Type*) [CommRing k] :
    Function.Involutive (phiSymmetry k) := by
  intro f; change ((phiAlgHom k).comp (phiAlgHom k)) f = f; rw [phiAlgHom_comp_self]; rfl

/-- The automorphism `phiSymmetry` maps `shiftedPowerIdeal k N` onto itself. -/
theorem map_phiSymmetry_shiftedPowerIdeal (k : Type*) [CommRing k] (N : ℕ) :
    Ideal.map (phiSymmetry k).toAlgHom (shiftedPowerIdeal k N) = shiftedPowerIdeal k N := by
  have hmem : ∀ g ∈ shiftedPowerIdeal k N, phiSymmetry k g ∈ shiftedPowerIdeal k N := by
    have hle : shiftedPowerIdeal k N ≤
        (shiftedPowerIdeal k N).comap (phiSymmetry k).toAlgHom.toRingHom := by
      rw [shiftedPowerIdeal_def, Ideal.span_le]
      rintro p (rfl | rfl | rfl | rfl) <;> change phiSymmetry k _ ∈ shiftedPowerIdeal k N
      · simp [add_X_one_pow_mem_shiftedPowerIdeal]
      · simp [X_zero_pow_mem_shiftedPowerIdeal]
      · simp [add_X_one_add_X_two_pow_mem_shiftedPowerIdeal]
      · simp [add_X_two_pow_mem_shiftedPowerIdeal]
    exact fun g hg ↦ hle hg
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; exact hmem
  · intro g hg
    rw [← phiSymmetry_involutive k g]
    exact Ideal.mem_map_of_mem _ (hmem g hg)

/-! ### Part B: Contracted Monomials via Anti-Diagonal Sylvester Equations -/

/-! #### Matrix Right-Hand Side for Odd Monomial Exponents -/

private def rhsBinomialMatrix (k : Type*) [CommRing k] (N i j : ℕ) : Matrix (Fin N) (Fin N) k :=
  Matrix.of fun β κ ↦
    if (β.val : ℤ) - (κ.val : ℤ) = (j : ℤ) - (i : ℤ) then
      (-1 : k) ^ (2 * i + 1 - κ.val) * (Nat.choose (2 * i + 1) κ.val : k)
    else 0

private theorem rhsBinomialMatrix_antiDiag_zero {k : Type*} [CommRing k] {N i j : ℕ}
    (hij : i + j + 2 = N) (β : Fin N) :
    rhsBinomialMatrix k N i j β β.rev = 0 := by
  simp only [rhsBinomialMatrix, Matrix.of_apply, Fin.val_rev]
  have hβ : β.val < N := β.isLt
  split_ifs with heq
  · omega
  · rfl

private theorem neg_one_pow_eq_neg_of_odd_sum {k : Type*} [Ring k] {u v i : ℕ}
    (huv : u + v = 2 * i + 1) :
    (-1 : k) ^ u = -((-1 : k) ^ v) := by
  have hprod : (-1 : k) ^ u * (-1 : k) ^ v = -1 := by
    rw [← pow_add, huv, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have hsq : (-1 : k) ^ u * (-1 : k) ^ u = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : k) ^ u = (-1 : k) ^ u * -((-1 : k) ^ u * (-1 : k) ^ v) := by rw [hprod, neg_neg, mul_one]
    _ = -(((-1 : k) ^ u * (-1 : k) ^ u) * (-1 : k) ^ v) := by rw [mul_neg, mul_assoc]
    _ = -((-1 : k) ^ v) := by rw [hsq, one_mul]

private theorem antiTranspose_rhsBinomialMatrix {k : Type*} [CommRing k] {N i j : ℕ}
    (hij : i + j + 2 = N) :
    antiTranspose (rhsBinomialMatrix k N i j) = -rhsBinomialMatrix k N i j := by
  ext β κ
  simp only [antiTranspose_apply, Matrix.neg_apply, rhsBinomialMatrix, Matrix.of_apply]
  have hβ : β.val < N := β.isLt
  have hκ : κ.val < N := κ.isLt
  have hdiff : ((κ.rev.val : ℤ) - (β.rev.val : ℤ)) = (β.val : ℤ) - (κ.val : ℤ) := by
    simp only [Fin.val_rev]; omega
  rw [hdiff]
  split_ifs with hcond
  · have hκ_le : κ.val ≤ 2 * i + 1 := by omega
    have hβ_rev : β.rev.val = 2 * i + 1 - κ.val := by simp only [Fin.val_rev]; omega
    have hsub : 2 * i + 1 - (2 * i + 1 - κ.val) = κ.val := by omega
    rw [hβ_rev, Nat.choose_symm hκ_le, hsub,
      neg_one_pow_eq_neg_of_odd_sum (by omega : κ.val + (2 * i + 1 - κ.val) = 2 * i + 1), neg_mul]
  · simp

/-! #### Bivariate Monomial Indexing and Polynomial Coefficient Identities -/

private noncomputable def biExp (p q : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q

private theorem biExp_zero (p q : ℕ) : biExp p q 0 = p := by simp [biExp]
private theorem biExp_one (p q : ℕ) : biExp p q 1 = q := by simp [biExp]

private theorem biExp_eq_self (e : Fin 2 →₀ ℕ) : biExp (e 0) (e 1) = e := by
  ext i; fin_cases i <;> simp [biExp]

private theorem biExp_inj {p₁ q₁ p₂ q₂ : ℕ} :
    biExp p₁ q₁ = biExp p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    exact ⟨by simpa [biExp_zero] using DFunLike.congr_fun h 0,
      by simpa [biExp_one] using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem biExp_add (p₁ q₁ p₂ q₂ : ℕ) :
    biExp (p₁ + p₂) (q₁ + q₂) = biExp p₁ q₁ + biExp p₂ q₂ := by
  ext i; fin_cases i <;> simp [biExp]

private theorem finsupp_sum_fin2 (e : Fin 2 →₀ ℕ) :
    (e.sum fun _ n ↦ n) = e 0 + e 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private theorem finsupp_sum_id_biExp (p q : ℕ) :
    ((biExp p q).sum fun _ ↦ id) = p + q := by
  change ((biExp p q).sum fun _ n ↦ n) = p + q
  rw [finsupp_sum_fin2, biExp_zero, biExp_one]

private theorem monomial_biExp {k : Type*} [CommSemiring k] (p q : ℕ) (r : k) :
    MvPolynomial.monomial (biExp p q) r =
      MvPolynomial.C r * (MvPolynomial.X 0) ^ p * (MvPolynomial.X 1) ^ q := by
  rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
    mul_one]
  rfl

private theorem monomial_eq_C_mul_X {k : Type*} [CommSemiring k] (e : Fin 2 →₀ ℕ) (r : k) :
    MvPolynomial.monomial e r =
      MvPolynomial.C r * (MvPolynomial.X 0) ^ e 0 * (MvPolynomial.X 1) ^ e 1 := by
  conv_lhs => rw [← biExp_eq_self e]
  exact monomial_biExp (e 0) (e 1) r

private theorem mvPoly2_ext {k : Type*} [CommSemiring k] {P Q : MvPolynomial (Fin 2) k}
    (h : ∀ p q : ℕ, P.coeff (biExp p q) = Q.coeff (biExp p q)) :
    P = Q := by
  ext e; rw [← biExp_eq_self e]; exact h (e 0) (e 1)

private theorem coeff_biExp_eq_zero_of_totalDegree_lt {k : Type*} [CommSemiring k]
    {P : MvPolynomial (Fin 2) k} {p q : ℕ} (h : P.totalDegree < p + q) :
    P.coeff (biExp p q) = 0 := by
  by_contra hne
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [finsupp_sum_fin2, biExp_zero, biExp_one] at hle
  omega

private theorem one_add_X_one_pow_eq_sum {k : Type*} [CommSemiring k] (N : ℕ) :
    ((1 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N =
      ∑ m ∈ Finset.range (N + 1), MvPolynomial.monomial (biExp 0 m) (Nat.choose N m : k) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, mul_one, monomial_biExp, pow_zero, mul_one, ← MvPolynomial.C_eq_natCast, mul_comm]

private theorem X_zero_add_X_one_pow_eq_sum {k : Type*} [CommSemiring k] (N : ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N =
      ∑ m ∈ Finset.range (N + 1),
        MvPolynomial.monomial (biExp m (N - m)) (Nat.choose N m : k) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [monomial_biExp, ← MvPolynomial.C_eq_natCast]; ring

private theorem sub_one_pow_mul_X_one_pow_eq_sum {k : Type*} [CommRing k] (a b : ℕ) :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) - 1) ^ a * (MvPolynomial.X 1) ^ b =
      ∑ m ∈ Finset.range (a + 1),
        MvPolynomial.monomial (biExp m b) ((-1 : k) ^ (a - m) * (Nat.choose a m : k)) := by
  rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [monomial_biExp, map_mul, ← MvPolynomial.C_eq_natCast, map_pow, map_neg, map_one]; ring

private theorem coeff_sub_one_pow_mul_X_one_pow {k : Type*} [CommRing k] (a b p q : ℕ) :
    (((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) - 1) ^ a * (MvPolynomial.X 1) ^ b).coeff
        (biExp p q) =
      if q = b then (-1 : k) ^ (a - p) * (Nat.choose a p : k) else 0 := by
  classical
  rw [sub_one_pow_mul_X_one_pow_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, biExp_inj]
  split_ifs with hqb
  · subst hqb
    by_cases hpa : p ≤ a
    · rw [Finset.sum_eq_single p]
      · simp
      · intro m _ hmp; simp [hmp]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < p), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hne : m ≠ p := by omega
      simp [hne]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp [Ne.symm hqb]

private theorem coeff_mul_X_zero_pow {k : Type*} [CommSemiring k] (P : MvPolynomial (Fin 2) k)
    (N p q : ℕ) :
    (P * (MvPolynomial.X 0) ^ N).coeff (biExp p q) =
      if N ≤ p then P.coeff (biExp (p - N) q) else 0 := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one,
    Finsupp.single_le_iff, biExp_zero]
  split_ifs with hNp
  · congr 1; ext i; fin_cases i <;> simp [biExp]
  · rfl

private theorem coeff_monomial_mul_one_add_X_one_pow {k : Type*} [CommSemiring k]
    (u v N p q : ℕ) (r : k) :
    (MvPolynomial.monomial (biExp u v) r *
        ((1 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N).coeff (biExp p q) =
      if u = p ∧ v ≤ q then r * (Nat.choose N (q - v) : k) else 0 := by
  classical
  rw [one_add_X_one_pow_eq_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ m : ℕ,
      (MvPolynomial.monomial (biExp u v) r *
          MvPolynomial.monomial (biExp 0 m) (Nat.choose N m : k)).coeff (biExp p q) =
        if u = p ∧ v + m = q then r * (Nat.choose N m : k) else 0 := by
    intro m
    simp only [MvPolynomial.monomial_mul_monomial, ← biExp_add, add_zero,
      MvPolynomial.coeff_monomial, biExp_inj]
  simp_rw [hterm]
  split_ifs with huv
  · rcases huv with ⟨rfl, hvq⟩
    by_cases hqv : q - v ≤ N
    · rw [Finset.sum_eq_single (q - v)]
      · have h1 : v + (q - v) = q := by omega
        simp [h1]
      · intro m _ hm
        have hne : v + m ≠ q := by omega
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < q - v), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hne : v + m ≠ q := by omega
      simp [hne]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with hcond
    · exfalso; apply huv; omega
    · rfl

private theorem coeff_monomial_mul_X_zero_add_X_one_pow {k : Type*} [CommSemiring k]
    (u v N p q : ℕ) (r : k) :
    (MvPolynomial.monomial (biExp u v) r *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N).coeff (biExp p q) =
      if u ≤ p ∧ u + v + N = p + q then r * (Nat.choose N (p - u) : k) else 0 := by
  classical
  rw [X_zero_add_X_one_pow_eq_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ m : ℕ,
      (MvPolynomial.monomial (biExp u v) r *
          MvPolynomial.monomial (biExp m (N - m)) (Nat.choose N m : k)).coeff (biExp p q) =
        if u + m = p ∧ v + (N - m) = q then r * (Nat.choose N m : k) else 0 := by
    intro m
    simp only [MvPolynomial.monomial_mul_monomial, ← biExp_add, MvPolynomial.coeff_monomial,
      biExp_inj]
  simp_rw [hterm]
  split_ifs with huv
  · rcases huv with ⟨hup, hsum⟩
    by_cases hpu : p - u ≤ N
    · rw [Finset.sum_eq_single (p - u)]
      · have hp_eq : u + (p - u) = p := by omega
        have hq_eq : v + (N - (p - u)) = q := by omega
        simp [hp_eq, hq_eq]
      · intro m _ hm
        have hne : u + m ≠ p := by omega
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < p - u), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hne : u + m ≠ p := by omega
      simp [hne]
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    split_ifs with hcond
    · exfalso; apply huv; omega
    · rfl

private noncomputable def polyOfStrictlyLower {k : Type*} [CommRing k] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) k) : MvPolynomial (Fin 2) k :=
  ∑ γ : Fin N, ∑ u : Fin N,
    if u < γ then MvPolynomial.monomial (biExp u.val (γ.val - 1 - u.val)) (M γ u) else 0

private theorem totalDegree_polyOfStrictlyLower_le {k : Type*} [CommRing k] {N : ℕ} (hN : 2 ≤ N)
    (M : Matrix (Fin N) (Fin N) k) :
    (polyOfStrictlyLower M).totalDegree ≤ N - 2 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun γ _ ↦
    MvPolynomial.totalDegree_finsetSum_le fun u _ ↦ ?_
  split_ifs with huγ
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [finsupp_sum_id_biExp]
    have huγ_val : u.val < γ.val := huγ
    have hγN : γ.val < N := γ.isLt
    omega
  · simp

private theorem coeff_polyOfStrictlyLower_mul_one_add_X_one_pow_of_ge {k : Type*} [CommRing k]
    {N : ℕ} (M : Matrix (Fin N) (Fin N) k) {p : ℕ} (hp : N ≤ p) (q : ℕ) :
    (polyOfStrictlyLower M *
        ((1 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N).coeff (biExp p q) = 0 := by
  simp only [polyOfStrictlyLower, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
  split_ifs with hu_lt
  · rw [coeff_monomial_mul_one_add_X_one_pow]
    have hu : u.val < N := u.isLt
    have hne : u.val ≠ p := by omega
    simp [hne]
  · simp

private theorem coeff_polyOfStrictlyLower_mul_one_add_X_one_pow_sylvester {k : Type*} [CommRing k]
    {N : ℕ} {C : Matrix (Fin N) (Fin N) k} (hC : IsStrictlyLowerTriangular C) (β κ : Fin N) :
    (polyOfStrictlyLower C *
        ((1 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N).coeff
        (biExp κ.val (N - 1 - κ.val + β.val)) =
      ((binomialLowerMatrix k N).transpose * C) β κ := by
  rw [Matrix.mul_apply]
  simp only [polyOfStrictlyLower, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single κ]
  · split_ifs with hκγ
    · rw [coeff_monomial_mul_one_add_X_one_pow]
      have hκγ_val : κ.val < γ.val := hκγ
      have hγN : γ.val < N := γ.isLt
      have hβN : β.val < N := β.isLt
      have hv_le : γ.val - 1 - κ.val ≤ N - 1 - κ.val + β.val := by omega
      simp only [true_and, hv_le, ↓reduceIte, Matrix.transpose_apply, binomialLowerMatrix_apply]
      split_ifs with hβγ
      · have hβγ_val : β.val ≤ γ.val := hβγ
        have hsub : N - 1 - κ.val + β.val - (γ.val - 1 - κ.val) = N - (γ.val - β.val) := by omega
        have hleN : γ.val - β.val ≤ N := by omega
        rw [hsub, Nat.choose_symm hleN, mul_comm]
      · have hβγ_val : γ.val < β.val := not_le.mp hβγ
        have hgt : N < N - 1 - κ.val + β.val - (γ.val - 1 - κ.val) := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
    · have hγκ : γ ≤ κ := not_lt.mp hκγ
      simp [(isStrictlyLowerTriangular_iff C).mp hC γ κ hγκ]
  · intro u _ huκ
    split_ifs with huγ
    · rw [coeff_monomial_mul_one_add_X_one_pow]
      have hne : u.val ≠ κ.val := fun hv ↦ huκ (Fin.ext hv)
      simp [hne]
    · simp
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem coeff_polyOfStrictlyLower_mul_X_zero_add_X_one_pow_sylvester {k : Type*}
    [CommRing k] {N : ℕ} {D : Matrix (Fin N) (Fin N) k} (hD : IsStrictlyLowerTriangular D)
    (β κ : Fin N) :
    (polyOfStrictlyLower D *
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) + MvPolynomial.X 1) ^ N).coeff
        (biExp κ.val (N - 1 - κ.val + β.val)) =
      (D * (binomialLowerMatrix k N).transpose) β κ := by
  rw [Matrix.mul_apply]
  simp only [polyOfStrictlyLower, Finset.sum_mul, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single β]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with huβ
    · rw [coeff_monomial_mul_X_zero_add_X_one_pow]
      have huβ_val : u.val < β.val := huβ
      have hκN : κ.val < N := κ.isLt
      have hsum : u.val + (β.val - 1 - u.val) + N = κ.val + (N - 1 - κ.val + β.val) := by omega
      simp only [hsum, and_true, Matrix.transpose_apply, binomialLowerMatrix_apply,
        Fin.le_iff_val_le_val]
      split_ifs <;> simp
    · have hβu : β ≤ u := not_lt.mp huβ
      simp [(isStrictlyLowerTriangular_iff D).mp hD β u hβu]
  · intro γ _ hγβ
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with huγ
    · rw [coeff_monomial_mul_X_zero_add_X_one_pow]
      have huγ_val : u.val < γ.val := huγ
      have hκN : κ.val < N := κ.isLt
      have hγβ_val : γ.val ≠ β.val := fun hv ↦ hγβ (Fin.ext hv)
      have hne_sum : u.val + (γ.val - 1 - u.val) + N ≠ κ.val + (N - 1 - κ.val + β.val) := by omega
      simp [hne_sum]
    · simp
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem totalDegree_X_le_one {k : Type*} [CommSemiring k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private noncomputable def truncBox {k : Type*} [CommSemiring k] (M : ℕ)
    (f : ℕ → ℕ → k) : MvPolynomial (Fin 2) k :=
  ∑ p ∈ Finset.range (M + 1), ∑ q ∈ Finset.range (M + 1 - p),
    MvPolynomial.monomial (biExp p q) (f p q)

private theorem coeff_truncBox {k : Type*} [CommSemiring k] (M : ℕ) (f : ℕ → ℕ → k) (p q : ℕ) :
    (truncBox M f).coeff (biExp p q) =
      if p + q ≤ M then f p q else 0 := by
  classical
  simp only [truncBox, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, biExp_inj]
  split_ifs with hpq
  · rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; simp [hq']
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · intro p' _ hp'; refine Finset.sum_eq_zero fun q' _ ↦ ?_; simp [hp']
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun p' hp' ↦ Finset.sum_eq_zero fun q' hq' ↦ ?_
    rw [Finset.mem_range] at hp' hq'
    have hnot_eq : ¬(p' = p ∧ q' = q) := by omega
    simp [hnot_eq]

private theorem totalDegree_truncBox_le {k : Type*} [CommSemiring k] (M : ℕ) (f : ℕ → ℕ → k) :
    (truncBox M f).totalDegree ≤ M := by
  refine MvPolynomial.totalDegree_finsetSum_le fun p hp ↦
    MvPolynomial.totalDegree_finsetSum_le fun q hq ↦ ?_
  rw [Finset.mem_range] at hp hq
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [finsupp_sum_id_biExp]; omega

private theorem exists_bivariate_cofactors {k : Type*} [CommRing k] {N i j : ℕ}
    (hij : i + j + 2 = N) (hle : i ≤ j)
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ N),
      IsUnit (binomialLowerLeftSubmatrix k N m hm).det) :
    ∃ a b c d : MvPolynomial (Fin 2) k,
      a.totalDegree ≤ N - 2 ∧ b.totalDegree ≤ N - 2 ∧
      c.totalDegree ≤ N - 2 ∧ d.totalDegree ≤ N - 2 ∧
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) - 1) ^ (2 * i + 1) *
          (MvPolynomial.X 1) ^ (2 * j + 1) =
        a + b * (MvPolynomial.X 0) ^ N + c * (1 + MvPolynomial.X 1) ^ N +
          d * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ N := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨C, hC, hSyl⟩ := exists_strictlyLowerTriangular_binomial_sylvester hA
    (rhsBinomialMatrix_antiDiag_zero hij) (antiTranspose_rhsBinomialMatrix hij)
  let D : Matrix (Fin N) (Fin N) k := -antiTranspose C
  have hD : IsStrictlyLowerTriangular D := hC.antiTranspose.neg
  let s : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let t : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  let c : MvPolynomial (Fin 2) k := polyOfStrictlyLower C
  let d : MvPolynomial (Fin 2) k := polyOfStrictlyLower D
  have hc_deg : c.totalDegree ≤ N - 2 := totalDegree_polyOfStrictlyLower_le hN2 C
  have hd_deg : d.totalDegree ≤ N - 2 := totalDegree_polyOfStrictlyLower_le hN2 D
  have hs_deg : (s ^ N).totalDegree ≤ N := by
    refine (MvPolynomial.totalDegree_pow s N).trans ?_
    simpa using Nat.mul_le_mul_left N (totalDegree_X_le_one (k := k) 0)
  have h1t_deg : ((1 + t) ^ N).totalDegree ≤ N := by
    refine (MvPolynomial.totalDegree_pow (1 + t) N).trans ?_
    have h1 := (MvPolynomial.totalDegree_add 1 t).trans
      (max_le (by simp) (totalDegree_X_le_one (k := k) 1))
    simpa using Nat.mul_le_mul_left N h1
  have hst_deg : ((s + t) ^ N).totalDegree ≤ N := by
    refine (MvPolynomial.totalDegree_pow (s + t) N).trans ?_
    have h1 := (MvPolynomial.totalDegree_add s t).trans
      (max_le (totalDegree_X_le_one (k := k) 0) (totalDegree_X_le_one (k := k) 1))
    simpa using Nat.mul_le_mul_left N h1
  have hd_mul_deg : (d * (s + t) ^ N).totalDegree ≤ 2 * N - 2 :=
    (MvPolynomial.totalDegree_mul d ((s + t) ^ N)).trans
      ((Nat.add_le_add hd_deg hst_deg).trans_eq (by omega))
  let b : MvPolynomial (Fin 2) k :=
    truncBox (N - 2) fun u v ↦ -((d * (s + t) ^ N).coeff (biExp (N + u) v))
  have hb_deg : b.totalDegree ≤ N - 2 := totalDegree_truncBox_le (N - 2) _
  have hb_mul_deg : (b * s ^ N).totalDegree ≤ 2 * N - 2 :=
    (MvPolynomial.totalDegree_mul b (s ^ N)).trans
      ((Nat.add_le_add hb_deg hs_deg).trans_eq (by omega))
  have hc_mul_deg : (c * (1 + t) ^ N).totalDegree ≤ 2 * N - 2 :=
    (MvPolynomial.totalDegree_mul c ((1 + t) ^ N)).trans
      ((Nat.add_le_add hc_deg h1t_deg).trans_eq (by omega))
  have hbd_cancel : ∀ p q : ℕ, N ≤ p →
      (b * s ^ N).coeff (biExp p q) + (d * (s + t) ^ N).coeff (biExp p q) = 0 := by
    intro p q hNp
    dsimp only [s, b]
    rw [coeff_mul_X_zero_pow, ite_eq_left hNp, coeff_truncBox]
    split_ifs with hpq
    · rw [show N + (p - N) = p by omega, neg_add_cancel]
    · rw [zero_add]
      exact coeff_biExp_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hd_mul_deg (by omega))
  let lhs : MvPolynomial (Fin 2) k := (s - 1) ^ (2 * i + 1) * t ^ (2 * j + 1)
  let tail : MvPolynomial (Fin 2) k := b * s ^ N + c * (1 + t) ^ N + d * (s + t) ^ N
  let a : MvPolynomial (Fin 2) k := truncBox (N - 2) fun p q ↦ (lhs - tail).coeff (biExp p q)
  have ha_deg : a.totalDegree ≤ N - 2 := totalDegree_truncBox_le (N - 2) _
  refine ⟨a, b, c, d, ha_deg, hb_deg, hc_deg, hd_deg, ?_⟩
  suffices hdiff : lhs - tail = a by
    calc
      lhs = (lhs - tail) + tail := (sub_add_cancel lhs tail).symm
      _ = a + tail := by rw [hdiff]
      _ = a + b * s ^ N + c * (1 + t) ^ N + d * (s + t) ^ N := by dsimp only [tail]; ring
  apply mvPoly2_ext
  intro p q
  dsimp only [a]
  rw [coeff_truncBox]
  split_ifs with hpq_low
  · rfl
  · rw [show (lhs - tail).coeff (biExp p q) = lhs.coeff (biExp p q) - tail.coeff (biExp p q) by
      simp, sub_eq_zero]
    by_cases hpq_high : 2 * N - 2 < p + q
    · have hlhs0 : lhs.coeff (biExp p q) = 0 := by
        dsimp only [lhs, s, t]
        rw [coeff_sub_one_pow_mul_X_one_pow]
        split_ifs with hq
        · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i + 1 < p), Nat.cast_zero, mul_zero]
        · rfl
      have htail_deg : tail.totalDegree ≤ 2 * N - 2 := by
        dsimp only [tail]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hd_mul_deg)
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le hb_mul_deg hc_mul_deg)
      rw [hlhs0, coeff_biExp_eq_zero_of_totalDegree_lt (lt_of_le_of_lt htail_deg hpq_high)]
    · by_cases hpN : N ≤ p
      · have hlhs0 : lhs.coeff (biExp p q) = 0 := by
          dsimp only [lhs, s, t]
          rw [coeff_sub_one_pow_mul_X_one_pow]
          split_ifs with hq
          · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * i + 1 < p), Nat.cast_zero, mul_zero]
          · rfl
        have hc0 := coeff_polyOfStrictlyLower_mul_one_add_X_one_pow_of_ge C hpN q
        have htail0 : tail.coeff (biExp p q) = 0 := by
          have ht : tail.coeff (biExp p q) =
              (b * s ^ N).coeff (biExp p q) + (c * (1 + t) ^ N).coeff (biExp p q) +
                (d * (s + t) ^ N).coeff (biExp p q) := by dsimp only [tail]; simp
          rw [ht, hc0, add_zero]
          exact hbd_cancel p q hpN
        rw [hlhs0, htail0]
      · let κ : Fin N := ⟨p, by omega⟩
        let β : Fin N := ⟨p + q - (N - 1), by omega⟩
        have hq_eq : q = N - 1 - κ.val + β.val := by dsimp only [κ, β]; omega
        have hb0 : (b * s ^ N).coeff (biExp p q) = 0 := by
          dsimp only [s]; rw [coeff_mul_X_zero_pow, ite_eq_right hpN]
        have hc_eq : (c * (1 + t) ^ N).coeff (biExp p q) =
            ((binomialLowerMatrix k N).transpose * C) β κ := by
          change (c * (1 + t) ^ N).coeff (biExp κ.val q) = _
          rw [hq_eq]; exact coeff_polyOfStrictlyLower_mul_one_add_X_one_pow_sylvester hC β κ
        have hd_eq : (d * (s + t) ^ N).coeff (biExp p q) =
            (D * (binomialLowerMatrix k N).transpose) β κ := by
          change (d * (s + t) ^ N).coeff (biExp κ.val q) = _
          rw [hq_eq]; exact coeff_polyOfStrictlyLower_mul_X_zero_add_X_one_pow_sylvester hD β κ
        have hlhs_eq : lhs.coeff (biExp p q) = rhsBinomialMatrix k N i j β κ := by
          dsimp only [lhs, s, t]
          rw [coeff_sub_one_pow_mul_X_one_pow]
          simp only [rhsBinomialMatrix, Matrix.of_apply]
          have hiff : (q = 2 * j + 1) ↔ ((β.val : ℤ) - (κ.val : ℤ) = (j : ℤ) - (i : ℤ)) := by
            dsimp only [κ, β]; omega
          by_cases hq : q = 2 * j + 1
          · rw [ite_eq_left hq, ite_eq_left (hiff.mp hq)]
          · rw [ite_eq_right hq, ite_eq_right (mt hiff.mpr hq)]
        have ht : tail.coeff (biExp p q) =
            (b * s ^ N).coeff (biExp p q) + (c * (1 + t) ^ N).coeff (biExp p q) +
              (d * (s + t) ^ N).coeff (biExp p q) := by dsimp only [tail]; simp
        rw [ht, hb0, zero_add, hc_eq, hd_eq, hlhs_eq, ← Matrix.add_apply, hSyl]

/-! #### Localization-Free Injective Homogenization into Three Variables -/

private noncomputable def triExp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private theorem triExp_eq_self (e : Fin 3 →₀ ℕ) : triExp (e 0) (e 1) (e 2) = e := by
  ext i; fin_cases i <;> simp [triExp]

private theorem triExp_inj {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} :
    triExp a₁ b₁ c₁ = triExp a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    exact ⟨by simpa [triExp] using DFunLike.congr_fun h 0,
      by simpa [triExp] using DFunLike.congr_fun h 1,
      by simpa [triExp] using DFunLike.congr_fun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem monomial_triExp {k : Type*} [CommSemiring k] (a b c : ℕ) (r : k) :
    MvPolynomial.monomial (triExp a b c) r =
      MvPolynomial.C r * (MvPolynomial.X 0) ^ a * (MvPolynomial.X 1) ^ b *
        (MvPolynomial.X 2) ^ c := by
  rw [MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
    mul_one, mul_one]
  rfl

private noncomputable def blowupAlgHom (k : Type*) [CommRing k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval (fin3Vec (MvPolynomial.X 0) (MvPolynomial.X 0 * (MvPolynomial.X 1 - 1))
    (MvPolynomial.X 0 * MvPolynomial.X 2))

private theorem blowupAlgHom_injective (k : Type*) [CommRing k] :
    Function.Injective (blowupAlgHom k) := by
  let γ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fin3Vec (MvPolynomial.X 0) (MvPolynomial.X 0 * MvPolynomial.X 1)
      (MvPolynomial.X 0 * MvPolynomial.X 2))
  let β : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fin3Vec (MvPolynomial.X 0) (MvPolynomial.X 1 - 1) (MvPolynomial.X 2))
  let β_inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval (fin3Vec (MvPolynomial.X 0) (MvPolynomial.X 1 + 1) (MvPolynomial.X 2))
  have hcomp : β.comp γ = blowupAlgHom k := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [β, γ, blowupAlgHom]
  have hβ_left : Function.LeftInverse β_inv β := by
    intro P; change (β_inv.comp β) P = P
    have hid : β_inv.comp β = AlgHom.id k (MvPolynomial (Fin 3) k) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [β, β_inv]
    rw [hid]; rfl
  have hγ_inj : Function.Injective γ := by
    let sh : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun e ↦ triExp (e 0 + e 1 + e 2) (e 1) (e 2)
    have hsh_inj : Function.Injective sh := by
      intro e₁ e₂ h; dsimp only [sh] at h; rw [triExp_inj] at h
      rw [← triExp_eq_self e₁, ← triExp_eq_self e₂, triExp_inj]; omega
    have hγ_mon : ∀ (e : Fin 3 →₀ ℕ) (r : k),
        γ (MvPolynomial.monomial e r) = MvPolynomial.monomial (sh e) r := by
      intro e r
      have hm : MvPolynomial.monomial e r =
          MvPolynomial.C r * (MvPolynomial.X 0) ^ e 0 * (MvPolynomial.X 1) ^ e 1 *
            (MvPolynomial.X 2) ^ e 2 := by
        conv_lhs => rw [← triExp_eq_self e]
        exact monomial_triExp (e 0) (e 1) (e 2) r
      rw [hm]
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, γ,
        MvPolynomial.aeval_X, fin3Vec_zero, fin3Vec_one, fin3Vec_two]
      dsimp only [sh]
      rw [monomial_triExp, mul_pow, mul_pow, pow_add, pow_add]; ring
    have hcoeff : ∀ (P : MvPolynomial (Fin 3) k) (e : Fin 3 →₀ ℕ),
        (γ P).coeff (sh e) = P.coeff e := by
      classical
      intro P e
      conv_lhs => rw [P.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      simp_rw [hγ_mon, MvPolynomial.coeff_monomial, hsh_inj.eq_iff]
      by_cases he : e ∈ P.support
      · rw [Finset.sum_eq_single e]
        · simp
        · intro d _ hde; simp [hde]
        · intro hnot; exact False.elim (hnot he)
      · rw [MvPolynomial.notMem_support_iff.mp he]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        simp [show d ≠ e from fun h ↦ he (h ▸ hd)]
    intro P Q hPQ; ext e; rw [← hcoeff P e, ← hcoeff Q e, hPQ]
  rw [← hcomp]; exact hβ_left.injective.comp hγ_inj

private noncomputable def homogenizeShifted {k : Type*} [CommRing k] (M : ℕ)
    (P : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 3) k :=
  ∑ e ∈ P.support,
    MvPolynomial.C (P.coeff e) * (MvPolynomial.X 0) ^ (M - (e 0 + e 1)) *
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (e 0) * (MvPolynomial.X 2) ^ (e 1)

private theorem blowupAlgHom_homogenizeShifted {k : Type*} [CommRing k] {M : ℕ}
    {P : MvPolynomial (Fin 2) k} (hdeg : P.totalDegree ≤ M) :
    blowupAlgHom k (homogenizeShifted M P) =
      (MvPolynomial.X 0) ^ M * MvPolynomial.rename Fin.succ P := by
  classical
  rw [homogenizeShifted, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_le : e 0 + e 1 ≤ M := by
    have hsup := MvPolynomial.le_totalDegree he
    rw [finsupp_sum_fin2] at hsup; exact hsup.trans hdeg
  have hexp : (M - (e 0 + e 1)) + e 0 + e 1 = M := by omega
  rw [monomial_eq_C_mul_X]
  simp only [blowupAlgHom, map_mul, map_pow, map_add, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, MvPolynomial.rename_C,
    MvPolynomial.rename_X, fin3Vec_zero, fin3Vec_one, fin3Vec_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  have hadd : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) +
      MvPolynomial.X 0 * (MvPolynomial.X 1 - 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by ring
  rw [hadd, mul_pow, mul_pow]
  conv_rhs => rw [← hexp, pow_add, pow_add]
  ring

private theorem mem_contractedShiftedIdeal_of_isUnit_minors_le {k : Type*} [CommRing k]
    {N i j : ℕ} (hij : i + j + 2 = N) (hle : i ≤ j)
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ N),
      IsUnit (binomialLowerLeftSubmatrix k N m hm).det) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (2 * i + 1) *
        (MvPolynomial.X 1) ^ (2 * j + 1) ∈ contractedShiftedIdeal k N := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hpoly⟩ := exists_bivariate_cofactors hij hle hA
  rw [mem_contractedShiftedIdeal_iff]
  simp only [map_mul, map_pow, MvPolynomial.rename_X, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  let rhs : MvPolynomial (Fin 3) k :=
    homogenizeShifted (N - 2) a * (MvPolynomial.X 0) ^ N +
      homogenizeShifted (N - 2) b * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ N +
      homogenizeShifted (N - 2) c * (MvPolynomial.X 0 + MvPolynomial.X 2) ^ N +
      homogenizeShifted (N - 2) d * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ N
  have hrhs_mem : rhs ∈ shiftedPowerIdeal k N :=
    Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (X_zero_pow_mem_shiftedPowerIdeal k N))
      (Ideal.mul_mem_left _ _ (add_X_one_pow_mem_shiftedPowerIdeal k N)))
      (Ideal.mul_mem_left _ _ (add_X_two_pow_mem_shiftedPowerIdeal k N)))
      (Ideal.mul_mem_left _ _ (add_X_one_add_X_two_pow_mem_shiftedPowerIdeal k N))
  suffices heq : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ (2 * i + 1) *
      (MvPolynomial.X 2) ^ (2 * j + 1) = rhs by rwa [heq]
  apply blowupAlgHom_injective k
  have hMN : (N - 2) + N = 2 * N - 2 := by omega
  have hij_sum : (2 * i + 1) + (2 * j + 1) = 2 * N - 2 := by omega
  have hlhs_map :
      blowupAlgHom k ((MvPolynomial.X 1 : MvPolynomial (Fin 3) k) ^ (2 * i + 1) *
          (MvPolynomial.X 2) ^ (2 * j + 1)) =
        (MvPolynomial.X 0) ^ (2 * N - 2) *
          MvPolynomial.rename Fin.succ
            (((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) - 1) ^ (2 * i + 1) *
              (MvPolynomial.X 1) ^ (2 * j + 1)) := by
    simp only [blowupAlgHom, map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, fin3Vec_one, fin3Vec_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [mul_pow, mul_pow, ← hij_sum, pow_add]; ring
  have hrhs_map :
      blowupAlgHom k rhs =
        (MvPolynomial.X 0) ^ (2 * N - 2) *
          MvPolynomial.rename Fin.succ
            (a + b * (MvPolynomial.X 0) ^ N + c * (1 + MvPolynomial.X 1) ^ N +
              d * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ N) := by
    dsimp only [rhs]
    simp only [map_add, map_mul, blowupAlgHom_homogenizeShifted ha,
      blowupAlgHom_homogenizeShifted hb, blowupAlgHom_homogenizeShifted hc,
      blowupAlgHom_homogenizeShifted hd]
    have hg0 : blowupAlgHom k ((MvPolynomial.X 0) ^ N) = (MvPolynomial.X 0) ^ N := by
      simp [blowupAlgHom]
    have hg1 : blowupAlgHom k ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ N) =
        (MvPolynomial.X 0) ^ N * (MvPolynomial.X 1) ^ N := by
      simp only [blowupAlgHom, map_pow, map_add, MvPolynomial.aeval_X, fin3Vec_zero, fin3Vec_one]
      have h : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) +
          MvPolynomial.X 0 * (MvPolynomial.X 1 - 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by ring
      rw [h, mul_pow]
    have hg2 : blowupAlgHom k ((MvPolynomial.X 0 + MvPolynomial.X 2) ^ N) =
        (MvPolynomial.X 0) ^ N * (1 + MvPolynomial.X 2) ^ N := by
      simp only [blowupAlgHom, map_pow, map_add, MvPolynomial.aeval_X, fin3Vec_zero, fin3Vec_two]
      have h : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) + MvPolynomial.X 0 * MvPolynomial.X 2 =
          MvPolynomial.X 0 * (1 + MvPolynomial.X 2) := by ring
      rw [h, mul_pow]
    have hg3 : blowupAlgHom k ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ N) =
        (MvPolynomial.X 0) ^ N * (MvPolynomial.X 1 + MvPolynomial.X 2) ^ N := by
      simp only [blowupAlgHom, map_pow, map_add, MvPolynomial.aeval_X, fin3Vec_zero, fin3Vec_one,
        fin3Vec_two]
      have h : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) +
          MvPolynomial.X 0 * (MvPolynomial.X 1 - 1) + MvPolynomial.X 0 * MvPolynomial.X 2 =
          MvPolynomial.X 0 * (MvPolynomial.X 1 + MvPolynomial.X 2) := by ring
      rw [h, mul_pow]
    rw [hg0, hg1, hg2, hg3]
    simp only [map_add, map_pow, map_one, MvPolynomial.rename_X, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    rw [← hMN, pow_add]; ring
  rw [hlhs_map, hrhs_map, hpoly]

/-- Over any commutative ring `k` in which every `m × m` lower-left minor (`1 ≤ m ≤ N`) of
`binomialLowerMatrix k N` is a unit, the odd-exponent monomial `x^{2i + 1} y^{2j + 1}` belongs to
`contractedShiftedIdeal k N` whenever `i + j + 2 = N`. -/
theorem mem_contractedShiftedIdeal_of_isUnit_minors (k : Type*) [CommRing k]
    {N i j : ℕ} (hij : i + j + 2 = N)
    (hA : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ N),
      IsUnit (binomialLowerLeftSubmatrix k N m hm).det) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (2 * i + 1) *
      (MvPolynomial.X 1) ^ (2 * j + 1) ∈ contractedShiftedIdeal k N := by
  rcases le_total i j with hle | hle
  · exact mem_contractedShiftedIdeal_of_isUnit_minors_le hij hle hA
  · have hji : j + i + 2 = N := by omega
    have hmem := mem_contractedShiftedIdeal_of_isUnit_minors_le hji hle hA
    rw [← rename_swap_mem_contractedShiftedIdeal_iff] at hmem
    have hswap : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (2 * j + 1) *
          (MvPolynomial.X 1) ^ (2 * i + 1)) =
        (MvPolynomial.X 0) ^ (2 * i + 1) * (MvPolynomial.X 1) ^ (2 * j + 1) := by
      simp only [map_mul, map_pow, MvPolynomial.rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right, mul_comm]
    rwa [hswap] at hmem

/-- Over any commutative ring `k` and `1 ≤ N`, the pure power `X 0 ^ (2 * N - 1)` belongs to
`contractedShiftedIdeal k N`. -/
theorem X_zero_pow_two_mul_sub_one_mem_contractedShiftedIdeal (k : Type*) [CommRing k]
    {N : ℕ} (hN : 1 ≤ N) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (2 * N - 1) ∈ contractedShiftedIdeal k N := by
  rw [mem_contractedShiftedIdeal_iff, map_pow, MvPolynomial.rename_X, Fin.succ_zero_eq_one]
  have hdiff : (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) - MvPolynomial.X 0 := by ring
  rw [hdiff]
  refine Ideal.span_le.mpr ?_
    (sub_pow_two_mul_sub_one_mem_span_pow (MvPolynomial.X 0)
      (MvPolynomial.X 0 + MvPolynomial.X 1) hN)
  rintro _ (rfl | rfl)
  · exact X_zero_pow_mem_shiftedPowerIdeal k N
  · exact add_X_one_pow_mem_shiftedPowerIdeal k N

/-- Over any commutative ring `k` and `1 ≤ N`, the pure power `X 1 ^ (2 * N - 1)` belongs to
`contractedShiftedIdeal k N`. -/
theorem X_one_pow_two_mul_sub_one_mem_contractedShiftedIdeal (k : Type*) [CommRing k]
    {N : ℕ} (hN : 1 ≤ N) :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (2 * N - 1) ∈ contractedShiftedIdeal k N := by
  have h0 := X_zero_pow_two_mul_sub_one_mem_contractedShiftedIdeal k hN
  rw [← rename_swap_mem_contractedShiftedIdeal_iff] at h0
  simpa using h0

/-- Over any characteristic-zero field `k` and `1 ≤ N`, the contracted ideal
`contractedShiftedIdeal k N` contains the monomial ideal generated by `x^{2N - 1}`, `y^{2N - 1}`,
and all `x^{2i + 1} y^{2j + 1}` with `i + j + 2 = N`. -/
theorem monomialIdeal_le_contractedShiftedIdeal (k : Type*) [Field k] [CharZero k]
    {N : ℕ} (hN : 1 ≤ N) :
    Ideal.span ({(MvPolynomial.X 0) ^ (2 * N - 1), (MvPolynomial.X 1) ^ (2 * N - 1)} ∪
      {(MvPolynomial.X 0) ^ (2 * i + 1) * (MvPolynomial.X 1) ^ (2 * j + 1) |
        (i : ℕ) (j : ℕ) (_ : i + j + 2 = N)}) ≤
      contractedShiftedIdeal k N := by
  rw [Ideal.span_le]
  rintro p ((rfl | rfl) | ⟨i, j, hij, rfl⟩)
  · exact X_zero_pow_two_mul_sub_one_mem_contractedShiftedIdeal k hN
  · exact X_one_pow_two_mul_sub_one_mem_contractedShiftedIdeal k hN
  · exact mem_contractedShiftedIdeal_of_isUnit_minors k hij fun _ _ hm ↦
      (det_binomialLowerLeftSubmatrix_ne_zero k hm).isUnit

/-- Over any characteristic-zero field `k` and `1 ≤ n`, the monomial power `(x y)^{2n - 1}` belongs
to the shifted power ideal `shiftedPowerIdeal k (2 * n)`. -/
theorem xy_pow_mem_shiftedPowerIdeal (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (hn : 1 ≤ n) :
    (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (2 * n - 1) ∈ shiftedPowerIdeal k (2 * n) := by
  have hmem := mem_contractedShiftedIdeal_of_isUnit_minors k
    (i := n - 1) (j := n - 1) (N := 2 * n) (by omega)
    (fun _ _ hm ↦ (det_binomialLowerLeftSubmatrix_ne_zero k hm).isUnit)
  rw [mem_contractedShiftedIdeal_iff] at hmem
  have hexp : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  rw [hexp, ← mul_pow, map_pow, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hmem
  exact hmem

/-- Over any characteristic-zero field `K` and `1 ≤ n`, the `r = 2` instance
`(t_1 t_2)^{2n - 1} ∈ I_2^{(2n)}` of the multi-variable subset-sum power conjecture holds. -/
theorem moreVariablesConjectureAt_two (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    MoreVariablesConjectureAt K 2 n := by
  rw [moreVariablesConjectureAt_iff, Fin.prod_univ_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, mul_comm n 2, subsetPowerIdeal_two_eq_shiftedPowerIdeal]
  exact xy_pow_mem_shiftedPowerIdeal K hn

/-! ### Part C: Explicit Degree-4 Cofactors and Contracted-Ideal Conjecture -/

/-- First explicit homogeneous degree-`2` cofactor `a(δ, x, y)` in the decomposition of `(x y)^3`
in `shiftedPowerIdeal k 4`. -/
noncomputable def exampleA (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.C (1 / 5) * (MvPolynomial.X 0) ^ 2 +
    MvPolynomial.C (3 / 5) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (3 / 5) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (3 / 2) * MvPolynomial.X 1 * MvPolynomial.X 2

/-- Second explicit homogeneous degree-`2` cofactor `b(δ, x, y)` in the decomposition of `(x y)^3`
in `shiftedPowerIdeal k 4`. -/
noncomputable def exampleB (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  -MvPolynomial.C (1 / 5) * (MvPolynomial.X 0) ^ 2 +
    MvPolynomial.C (1 / 5) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (2 / 5) * (MvPolynomial.X 1) ^ 2 -
    MvPolynomial.C (3 / 5) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (9 / 10) * MvPolynomial.X 1 * MvPolynomial.X 2

/-- Third explicit homogeneous degree-`2` cofactor `c(δ, x, y)` in the decomposition of `(x y)^3`
in `shiftedPowerIdeal k 4`. -/
noncomputable def exampleC (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  -MvPolynomial.C (1 / 5) * (MvPolynomial.X 0) ^ 2 -
    MvPolynomial.C (3 / 5) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (1 / 5) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (9 / 10) * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C (2 / 5) * (MvPolynomial.X 2) ^ 2

/-- Fourth explicit homogeneous degree-`2` cofactor `d(δ, x, y)` in the decomposition of `(x y)^3`
in `shiftedPowerIdeal k 4`. -/
noncomputable def exampleD (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  MvPolynomial.C (1 / 5) * (MvPolynomial.X 0) ^ 2 -
    MvPolynomial.C (1 / 5) * MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.C (2 / 5) * (MvPolynomial.X 1) ^ 2 -
    MvPolynomial.C (1 / 5) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (7 / 10) * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.C (2 / 5) * (MvPolynomial.X 2) ^ 2

/-- Over any characteristic-zero field `k`, the explicit degree-`2` cofactors `exampleA k`,
`exampleB k`, `exampleC k`, and `exampleD k` satisfy
`a δ^4 + b (δ + x)^4 + c (δ + y)^4 + d (δ + x + y)^4 = (x y)^3`. -/
theorem example_four_identity (k : Type*) [Field k] [CharZero k] :
    exampleA k * (MvPolynomial.X 0) ^ 4 +
      exampleB k * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 4 +
      exampleC k * (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 4 +
      exampleD k * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) ^ 4 =
      (MvPolynomial.X 1 * MvPolynomial.X 2) ^ 3 := by
  have h10_inj : Function.Injective
      (fun P : MvPolynomial (Fin 3) k ↦ MvPolynomial.C (10 : k) * P) := by
    intro P Q hPQ
    have hinv := congr_arg (MvPolynomial.C (1 / 10 : k) * ·) hPQ
    have hcancel : ∀ R : MvPolynomial (Fin 3) k,
        MvPolynomial.C (1 / 10 : k) * (MvPolynomial.C (10 : k) * R) = R := fun R ↦ by
      rw [← mul_assoc, ← map_mul, show (1 / 10 : k) * 10 = 1 by norm_num, map_one, one_mul]
    rwa [hcancel P, hcancel Q] at hinv
  apply h10_inj
  dsimp only [exampleA, exampleB, exampleC, exampleD]
  have hc15 : (MvPolynomial.C (10 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (1 / 5) = 2 := by
    rw [← map_mul, show (10 : k) * (1 / 5) = 2 by norm_num]; exact map_ofNat MvPolynomial.C 2
  have hc35 : (MvPolynomial.C (10 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (3 / 5) = 6 := by
    rw [← map_mul, show (10 : k) * (3 / 5) = 6 by norm_num]; exact map_ofNat MvPolynomial.C 6
  have hc25 : (MvPolynomial.C (10 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (2 / 5) = 4 := by
    rw [← map_mul, show (10 : k) * (2 / 5) = 4 by norm_num]; exact map_ofNat MvPolynomial.C 4
  have hc32 :
      (MvPolynomial.C (10 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (3 / 2) = 15 := by
    rw [← map_mul, show (10 : k) * (3 / 2) = 15 by norm_num]; exact map_ofNat MvPolynomial.C 15
  have hc910 :
      (MvPolynomial.C (10 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (9 / 10) = 9 := by
    rw [← map_mul, show (10 : k) * (9 / 10) = 9 by norm_num]; exact map_ofNat MvPolynomial.C 9
  have hc710 :
      (MvPolynomial.C (10 : k) : MvPolynomial (Fin 3) k) * MvPolynomial.C (7 / 10) = 7 := by
    rw [← map_mul, show (10 : k) * (7 / 10) = 7 by norm_num]; exact map_ofNat MvPolynomial.C 7
  simp only [mul_add, mul_sub, mul_neg, neg_mul, ← mul_assoc, hc15, hc35, hc25, hc32, hc910,
    hc710]
  rw [map_ofNat MvPolynomial.C 10]
  ring

/-- The expected monomial ideal
`⟨x^{2N - 1}, y^{2N - 1}, x^{2i + 1} y^{2j + 1} | i + j + 2 = N⟩` inside `MvPolynomial (Fin 2) k`.
-/
noncomputable def expectedContractedIdeal (k : Type*) [CommSemiring k] (N : ℕ) :
    Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span ({(MvPolynomial.X 0) ^ (2 * N - 1), (MvPolynomial.X 1) ^ (2 * N - 1)} ∪
    {(MvPolynomial.X 0) ^ (2 * i + 1) * (MvPolynomial.X 1) ^ (2 * j + 1) |
      (i : ℕ) (j : ℕ) (_ : i + j + 2 = N)})

/-- Definitional unfolding of `expectedContractedIdeal`. -/
theorem expectedContractedIdeal_def (k : Type*) [CommSemiring k] (N : ℕ) :
    expectedContractedIdeal k N =
      Ideal.span ({(MvPolynomial.X 0) ^ (2 * N - 1), (MvPolynomial.X 1) ^ (2 * N - 1)} ∪
        {(MvPolynomial.X 0) ^ (2 * i + 1) * (MvPolynomial.X 1) ^ (2 * j + 1) |
          (i : ℕ) (j : ℕ) (_ : i + j + 2 = N)}) := by
  rfl

/-- Instance at fixed `N` of the contracted-ideal monomial conjecture
`contractedShiftedIdeal k N = expectedContractedIdeal k N`. -/
def ContractedIdealConjectureAt (k : Type*) [CommSemiring k] (N : ℕ) : Prop :=
  contractedShiftedIdeal k N = expectedContractedIdeal k N

/-- Definitional formula for `ContractedIdealConjectureAt`. -/
theorem contractedIdealConjectureAt_def (k : Type*) [CommSemiring k] (N : ℕ) :
    ContractedIdealConjectureAt k N =
      (contractedShiftedIdeal k N = expectedContractedIdeal k N) := by
  rfl

/-- Unfolding equivalence for `ContractedIdealConjectureAt`. -/
@[grind =]
theorem contractedIdealConjectureAt_iff (k : Type*) [CommSemiring k] (N : ℕ) :
    ContractedIdealConjectureAt k N ↔
      contractedShiftedIdeal k N = expectedContractedIdeal k N := by
  rfl

/-- Open conjecture that for every `N ≥ 1`, the contracted ideal `𝔙(N) = J(N) ∩ k[x, y]` equals
the monomial ideal `expectedContractedIdeal k N`. -/
def ContractedIdealConjecture (k : Type*) [CommSemiring k] : Prop :=
  ∀ N : ℕ, 1 ≤ N → ContractedIdealConjectureAt k N

/-- Definitional formula for `ContractedIdealConjecture`. -/
theorem contractedIdealConjecture_def (k : Type*) [CommSemiring k] :
    ContractedIdealConjecture k = ∀ N : ℕ, 1 ≤ N → ContractedIdealConjectureAt k N := by
  rfl

/-- Unfolding equivalence for `ContractedIdealConjecture`. -/
@[grind =]
theorem contractedIdealConjecture_iff (k : Type*) [CommSemiring k] :
    ContractedIdealConjecture k ↔ ∀ N : ℕ, 1 ≤ N → ContractedIdealConjectureAt k N := by
  rfl

/-- Over any commutative ring `k`, the `N = 1` case `contractedShiftedIdeal k 1 =
expectedContractedIdeal k 1 = ⟨x, y⟩` holds unconditionally. -/
theorem contractedIdealConjectureAt_one (k : Type*) [CommRing k] :
    ContractedIdealConjectureAt k 1 := by
  classical
  rw [contractedIdealConjectureAt_iff]
  apply le_antisymm
  · intro f hf
    rw [mem_contractedShiftedIdeal_iff] at hf
    have hker : shiftedPowerIdeal k 1 ≤ RingHom.ker MvPolynomial.constantCoeff := by
      rw [shiftedPowerIdeal_def, Ideal.span_le]
      rintro p (rfl | rfl | rfl | rfl) <;> simp [RingHom.mem_ker]
    have hc0 : MvPolynomial.constantCoeff f = 0 := by
      have hren : MvPolynomial.constantCoeff (MvPolynomial.rename Fin.succ f) = 0 := hker hf
      rwa [MvPolynomial.constantCoeff_rename] at hren
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    rw [monomial_eq_C_mul_X]
    by_cases he0 : e 0 = 0
    · by_cases he1 : e 1 = 0
      · exfalso
        have he_zero : e = 0 := by
          rw [← biExp_eq_self e, he0, he1]; ext i; fin_cases i <;> simp [biExp]
        subst he_zero
        exact MvPolynomial.mem_support_iff.mp he hc0
      · obtain ⟨q, hq⟩ := pow_dvd_pow (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
          (by omega : 1 ≤ e 1)
        rw [hq, pow_one, mul_comm (MvPolynomial.X 1), ← mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (by simp)))
    · obtain ⟨q, hq⟩ := pow_dvd_pow (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
        (by omega : 1 ≤ e 0)
      have hfac : (MvPolynomial.C (f.coeff e) : MvPolynomial (Fin 2) k) *
            (MvPolynomial.X 0) ^ e 0 * (MvPolynomial.X 1) ^ e 1 =
          (MvPolynomial.C (f.coeff e) * q * (MvPolynomial.X 1) ^ e 1) * MvPolynomial.X 0 := by
        rw [hq, pow_one]; ring
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (by simp)))
  · rw [expectedContractedIdeal_def, Ideal.span_le]
    rintro p ((rfl | rfl) | ⟨i, j, hij, _⟩)
    · simpa using X_zero_pow_two_mul_sub_one_mem_contractedShiftedIdeal k (le_refl 1)
    · simpa using X_one_pow_two_mul_sub_one_mem_contractedShiftedIdeal k (le_refl 1)
    · omega

private theorem constantCoeff_eq_zero_of_mem_shiftedPowerIdeal_two {k : Type*} [CommRing k]
    {P : MvPolynomial (Fin 3) k} (hP : P ∈ shiftedPowerIdeal k 2) :
    MvPolynomial.constantCoeff P = 0 := by
  have hle : shiftedPowerIdeal k 2 ≤ RingHom.ker MvPolynomial.constantCoeff := by
    rw [shiftedPowerIdeal_def, Ideal.span_le]
    rintro p (rfl | rfl | rfl | rfl) <;> simp [RingHom.mem_ker]
  exact hle hP

private theorem constantCoeff_pderiv_eq_zero_of_mem_shiftedPowerIdeal_two {k : Type*} [CommRing k]
    (i : Fin 3) {P : MvPolynomial (Fin 3) k} (hP : P ∈ shiftedPowerIdeal k 2) :
    MvPolynomial.constantCoeff (MvPolynomial.pderiv i P) = 0 := by
  rw [shiftedPowerIdeal_def] at hP
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro p (rfl | rfl | rfl | rfl) <;> (rw [MvPolynomial.pderiv_pow]; simp)
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro a x hx ih
    have hx0 := constantCoeff_eq_zero_of_mem_shiftedPowerIdeal_two hx
    rw [smul_eq_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hx0, ih, mul_zero,
      mul_zero, add_zero]

private theorem second_pderiv_diff_eq_zero_of_mem_shiftedPowerIdeal_two {k : Type*} [CommRing k]
    (i : Fin 3) (hi : i = 1 ∨ i = 2) {P : MvPolynomial (Fin 3) k}
    (hP : P ∈ shiftedPowerIdeal k 2) :
    MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) -
      MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (MvPolynomial.pderiv i P)) = 0 := by
  rw [shiftedPowerIdeal_def] at hP
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rcases hi with rfl | rfl
    · rintro p (rfl | rfl | rfl | rfl) <;> simp [sq]
    · rintro p (rfl | rfl | rfl | rfl) <;> simp [sq]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add]
    calc
      (MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv i x)) +
          MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv i y))) -
        (MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (MvPolynomial.pderiv i x)) +
          MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (MvPolynomial.pderiv i y))) =
        (MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv i x)) -
          MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (MvPolynomial.pderiv i x))) +
        (MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv i y)) -
          MvPolynomial.constantCoeff (MvPolynomial.pderiv 0 (MvPolynomial.pderiv i y))) := by ring
      _ = 0 := by rw [hx, hy, add_zero]
  · intro a x hx ih
    have hx0 := constantCoeff_eq_zero_of_mem_shiftedPowerIdeal_two hx
    have hxi := constantCoeff_pderiv_eq_zero_of_mem_shiftedPowerIdeal_two i hx
    have hx0' := constantCoeff_pderiv_eq_zero_of_mem_shiftedPowerIdeal_two 0 hx
    simp only [smul_eq_mul, MvPolynomial.pderiv_mul, map_add, map_mul, hx0, hxi, hx0', mul_zero,
      add_zero, zero_add]
    rw [← mul_sub, ih, mul_zero]

/-- Over any characteristic-zero field `k`, the `N = 2` case
`contractedShiftedIdeal k 2 = expectedContractedIdeal k 2 = ⟨x^3, y^3, x y⟩` holds
unconditionally. -/
theorem contractedIdealConjectureAt_two (k : Type*) [Field k] [CharZero k] :
    ContractedIdealConjectureAt k 2 := by
  classical
  rw [contractedIdealConjectureAt_iff]
  have hle_right : expectedContractedIdeal k 2 ≤ contractedShiftedIdeal k 2 :=
    monomialIdeal_le_contractedShiftedIdeal k (by omega : 1 ≤ 2)
  refine le_antisymm ?_ hle_right
  intro f hf
  have hx3 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 3 ∈ expectedContractedIdeal k 2 :=
    Ideal.subset_span (Or.inl (by simp))
  have hy3 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 3 ∈ expectedContractedIdeal k 2 :=
    Ideal.subset_span (Or.inl (by simp))
  have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈
      expectedContractedIdeal k 2 :=
    Ideal.subset_span (Or.inr ⟨0, 0, rfl, by simp⟩)
  let c₀ : k := f.coeff (biExp 0 0)
  let c₁ : k := f.coeff (biExp 1 0)
  let c₂ : k := f.coeff (biExp 0 1)
  let c₃ : k := f.coeff (biExp 2 0)
  let c₄ : k := f.coeff (biExp 0 2)
  let r : MvPolynomial (Fin 2) k :=
    MvPolynomial.monomial (biExp 0 0) c₀ + MvPolynomial.monomial (biExp 1 0) c₁ +
      MvPolynomial.monomial (biExp 0 1) c₂ + MvPolynomial.monomial (biExp 2 0) c₃ +
      MvPolynomial.monomial (biExp 0 2) c₄
  let q_rem : MvPolynomial (Fin 2) k := f - r
  have hsub_mem : q_rem ∈ expectedContractedIdeal k 2 := by
    have hq00 : q_rem.coeff (biExp 0 0) = 0 := by simp [q_rem, r, c₀, biExp_inj]
    have hq10 : q_rem.coeff (biExp 1 0) = 0 := by simp [q_rem, r, c₁, biExp_inj]
    have hq01 : q_rem.coeff (biExp 0 1) = 0 := by simp [q_rem, r, c₂, biExp_inj]
    have hq20 : q_rem.coeff (biExp 2 0) = 0 := by simp [q_rem, r, c₃, biExp_inj]
    have hq02 : q_rem.coeff (biExp 0 2) = 0 := by simp [q_rem, r, c₄, biExp_inj]
    rw [q_rem.as_sum]
    refine Ideal.sum_mem _ fun e he ↦ ?_
    rw [monomial_eq_C_mul_X]
    by_cases h11 : 1 ≤ e 0 ∧ 1 ≤ e 1
    · obtain ⟨qx, hqx⟩ := pow_dvd_pow (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) h11.1
      obtain ⟨qy, hqy⟩ := pow_dvd_pow (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) h11.2
      have hfac : (MvPolynomial.C (q_rem.coeff e) : MvPolynomial (Fin 2) k) *
            (MvPolynomial.X 0) ^ e 0 * (MvPolynomial.X 1) ^ e 1 =
          (MvPolynomial.C (q_rem.coeff e) * qx * qy) *
            (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [hqx, hqy, pow_one, pow_one]; ring
      rw [hfac]; exact Ideal.mul_mem_left _ _ hxy
    · by_cases hx_ge : 3 ≤ e 0
      · obtain ⟨qx, hqx⟩ := pow_dvd_pow (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) hx_ge
        have hfac : (MvPolynomial.C (q_rem.coeff e) : MvPolynomial (Fin 2) k) *
              (MvPolynomial.X 0) ^ e 0 * (MvPolynomial.X 1) ^ e 1 =
            (MvPolynomial.C (q_rem.coeff e) * qx * (MvPolynomial.X 1) ^ e 1) *
              (MvPolynomial.X 0) ^ 3 := by
          rw [hqx]; ring
        rw [hfac]; exact Ideal.mul_mem_left _ _ hx3
      · by_cases hy_ge : 3 ≤ e 1
        · obtain ⟨qy, hqy⟩ := pow_dvd_pow (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) hy_ge
          have hfac : (MvPolynomial.C (q_rem.coeff e) : MvPolynomial (Fin 2) k) *
                (MvPolynomial.X 0) ^ e 0 * (MvPolynomial.X 1) ^ e 1 =
              (MvPolynomial.C (q_rem.coeff e) * (MvPolynomial.X 0) ^ e 0 * qy) *
                (MvPolynomial.X 1) ^ 3 := by
            rw [hqy]; ring
          rw [hfac]; exact Ideal.mul_mem_left _ _ hy3
        · exfalso
          have hne := MvPolynomial.mem_support_iff.mp he
          rw [← biExp_eq_self e] at hne
          have hcases : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) ∨
              (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 2) := by omega
          rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            rw [h0, h1] at hne
          · exact hne hq00
          · exact hne hq10
          · exact hne hq01
          · exact hne hq20
          · exact hne hq02
  have hr_mem : r ∈ contractedShiftedIdeal k 2 := by
    have hsub_c : q_rem ∈ contractedShiftedIdeal k 2 := hle_right hsub_mem
    have hr_eq' : r = f - q_rem := by dsimp only [q_rem]; ring
    rw [hr_eq']; exact Ideal.sub_mem _ hf hsub_c
  rw [mem_contractedShiftedIdeal_iff] at hr_mem
  let g : MvPolynomial (Fin 3) k := MvPolynomial.rename Fin.succ r
  have hg_mem : g ∈ shiftedPowerIdeal k 2 := hr_mem
  have hg_def : g =
      MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 1 +
        MvPolynomial.C c₂ * MvPolynomial.X 2 +
        MvPolynomial.C c₃ * (MvPolynomial.X 1) ^ 2 +
        MvPolynomial.C c₄ * (MvPolynomial.X 2) ^ 2 := by
    dsimp only [g, r]
    simp [monomial_biExp, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hc₀ : c₀ = 0 := by
    have h0 := constantCoeff_eq_zero_of_mem_shiftedPowerIdeal_two hg_mem
    rw [hg_def] at h0; simpa using h0
  have hc₁ : c₁ = 0 := by
    have h1 := constantCoeff_pderiv_eq_zero_of_mem_shiftedPowerIdeal_two 1 hg_mem
    rw [hg_def] at h1
    simpa [sq, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
      Pi.single_apply] using h1
  have hc₂ : c₂ = 0 := by
    have h2 := constantCoeff_pderiv_eq_zero_of_mem_shiftedPowerIdeal_two 2 hg_mem
    rw [hg_def] at h2
    simpa [sq, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
      Pi.single_apply] using h2
  have h2_ne : MvPolynomial.constantCoeff (2 : MvPolynomial (Fin 3) k) ≠ 0 := by
    rw [map_ofNat]; norm_num
  have hc₃ : c₃ = 0 := by
    have h3 := second_pderiv_diff_eq_zero_of_mem_shiftedPowerIdeal_two 1 (Or.inl rfl) hg_mem
    rw [hg_def] at h3
    simp only [sq, map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, Pi.single_apply] at h3
    have hdisj : c₃ = 0 ∨ MvPolynomial.constantCoeff (2 : MvPolynomial (Fin 3) k) = 0 := by
      simpa [MvPolynomial.pderiv_one, one_add_one_eq_two] using h3
    exact hdisj.resolve_right h2_ne
  have hc₄ : c₄ = 0 := by
    have h4 := second_pderiv_diff_eq_zero_of_mem_shiftedPowerIdeal_two 2 (Or.inr rfl) hg_mem
    rw [hg_def] at h4
    simp only [sq, map_add, MvPolynomial.pderiv_C, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, Pi.single_apply] at h4
    have hdisj : c₄ = 0 ∨ MvPolynomial.constantCoeff (2 : MvPolynomial (Fin 3) k) = 0 := by
      simpa [MvPolynomial.pderiv_one, one_add_one_eq_two] using h4
    exact hdisj.resolve_right h2_ne
  have hr_zero : r = 0 := by dsimp only [r]; simp [hc₀, hc₁, hc₂, hc₃, hc₄]
  have hf_eq : f = q_rem + r := by dsimp only [q_rem]; ring
  rw [hf_eq, hr_zero, add_zero]
  exact hsub_mem

end Papers.arxiv_2112_10207

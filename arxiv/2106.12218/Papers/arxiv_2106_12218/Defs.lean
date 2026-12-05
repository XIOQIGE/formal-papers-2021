module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhul, Arne Winterhof, "Normality of
   the Thue-Morse function for finite fields along polynomial values", arXiv:2106.12218,
   https://arxiv.org/abs/2106.12218, DOI: https://doi.org/10.1007/s40993-022-00335-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.WeilRationalBound

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Trace.Basic

/-!
# Foundations for the Finite-Field Thue–Morse Function and Character-Sum Reduction

This module formalizes the foundational objects and Section 3 character-sum reduction from
Mehdi Makhul and Arne Winterhof, *"Normality of the Thue-Morse function for finite fields along
polynomial values"* (`arXiv:2106.12218`).

## Main declarations

- `dualBasis`: the trace-dual basis $(\delta_1, \dots, \delta_r)$ of an ordered
  $\mathbb{F}_p$-basis $\mathcal{B} = (\beta_1, \dots, \beta_r)$ of $\mathbb{F}_q$.
- `dualBasisSum`: the nonzero trace element $\delta = \sum_{i=1}^r \delta_i \in \mathbb{F}_q$.
- `thueMorse`: the Thue–Morse (sum-of-digits) function $T(\xi) = \sum_{i=1}^r x_i \in \mathbb{F}_p$
  with `thueMorse_eq_trace_dualBasisSum` showing $T(\xi) = \mathrm{Tr}(\delta \xi)$.
- `patternSetFun`, `patternSet`: the pattern-occurrence sets $\mathcal{T}(\underline{c},
  \mathcal{A}, \varphi)$ and $\mathcal{T}(\underline{c}, \mathcal{A}, f)$.
- `linCombPoly`: the polynomial $F_{a_1, \dots, a_s}(X) = \delta \sum_{i=1}^s a_i f(X + \alpha_i)$.
- `abs_card_patternSetFun_sub_le`, `abs_card_patternSet_sub_le`, `abs_card_patternSet_sub_le_weil`:
  the Section 3 exponential-sum reductions `\eqref{redchar}` and `\eqref{main}`.
- `exists_patternSetFun_eq_empty_of_sum_mul_thueMorse_eq_const`,
  `exists_patternSet_eq_empty_of_sum_mul_thueMorse_eq_const`: hyperplane emptiness criteria.

## Source correspondence

`main.tex` (`arXiv:2106.12218`):
- Section 1.2 (lines 90–109): `thueMorse`, `patternSet`.
- Section 3 (lines 318–367): `dualBasis`, `dualBasisSum`, `dualBasisSum_ne_zero`,
  `thueMorse_eq_trace_dualBasisSum`, `linCombPoly` (`\eqref{Fdef}`),
  `abs_card_patternSet_sub_le` (`\eqref{redchar}`), `abs_card_patternSet_sub_le_weil`
  (`\eqref{main}`).

## Formalization Notes

None in the definitions and Section 3 reduction covered here.
-/

public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2106_12218

section FiniteFieldHelpers

private lemma algebra_zmod_eq {p : ℕ} {R : Type*} [CommSemiring R]
    (h₁ h₂ : Algebra (ZMod p) R) : h₁ = h₂ :=
  Algebra.algebra_ext h₁ h₂ fun r ↦
    DFunLike.congr_fun
      (Subsingleton.elim (@algebraMap (ZMod p) R _ _ h₁) (@algebraMap (ZMod p) R _ _ h₂)) r

/-- Cardinality of a finite field `Fq` with a `Fin r`-basis over `ZMod p` equals `p ^ r`. -/
lemma card_fq_eq_pow {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) :
    Fintype.card Fq = p ^ r := by
  have _ : FiniteDimensional (ZMod p) Fq := B.finiteDimensional_of_finite
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := Fq),
    Nat.card_zmod, Module.finrank_eq_card_basis B, Fintype.card_fin]

/-- Dimension `r` of a finite field `Fq` over `ZMod p` satisfies `1 ≤ r`. -/
lemma one_le_finrank_of_basis {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) :
    1 ≤ r := by
  by_contra! hr
  have hr0 : r = 0 := by omega
  subst hr0
  have h1 : (1 : Fq) = 0 := by
    conv_lhs => rw [← B.sum_repr 1]
    simp
  exact one_ne_zero h1

end FiniteFieldHelpers

section DualBasisAndThueMorse

/-- The trace-dual basis $(\delta_1, \dots, \delta_r)$ of an ordered $\mathbb{F}_p$-basis
$\mathcal{B} = (\beta_1, \dots, \beta_r)$ of $\mathbb{F}_q$. -/
@[expose] noncomputable def dualBasis {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) :
    Module.Basis (Fin r) (ZMod p) Fq :=
  have _ : FiniteDimensional (ZMod p) Fq := B.finiteDimensional_of_finite
  have _ : PerfectField (ZMod p) := PerfectField.ofFinite
  B.traceDual

@[simp]
lemma trace_dualBasis_mul {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (i j : Fin r) :
    Algebra.trace (ZMod p) Fq (dualBasis B i * B j) = if j = i then 1 else 0 := by
  have _ : FiniteDimensional (ZMod p) Fq := B.finiteDimensional_of_finite
  have _ : PerfectField (ZMod p) := PerfectField.ofFinite
  exact B.trace_traceDual_mul i j

@[simp]
lemma trace_mul_dualBasis {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (i j : Fin r) :
    Algebra.trace (ZMod p) Fq (B i * dualBasis B j) = if i = j then 1 else 0 := by
  have _ : FiniteDimensional (ZMod p) Fq := B.finiteDimensional_of_finite
  have _ : PerfectField (ZMod p) := PerfectField.ofFinite
  exact B.trace_mul_traceDual i j

@[simp]
lemma dualBasis_repr_apply {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ : Fq) (i : Fin r) :
    (dualBasis B).repr ξ i = Algebra.trace (ZMod p) Fq (ξ * B i) := by
  have _ : FiniteDimensional (ZMod p) Fq := B.finiteDimensional_of_finite
  have _ : PerfectField (ZMod p) := PerfectField.ofFinite
  exact B.traceDual_repr_apply ξ i

/-- For $\xi = \sum_{j} x_j \beta_j$, the dual-basis trace pairing recovers each coordinate
$\mathrm{Tr}(\delta_i \xi) = x_i$. -/
lemma trace_dualBasis_mul_eq_repr {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (i : Fin r) (ξ : Fq) :
    Algebra.trace (ZMod p) Fq (dualBasis B i * ξ) = B.repr ξ i := by
  conv_lhs => rhs; rhs; rw [← B.sum_repr ξ]
  rw [Finset.mul_sum, map_sum]
  simp only [Algebra.mul_smul_comm, LinearMap.map_smul, smul_eq_mul, trace_dualBasis_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The element $\delta = \sum_{i=1}^r \delta_i \in \mathbb{F}_q$ representing the Thue–Morse
function via trace. -/
@[expose] noncomputable def dualBasisSum {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) : Fq :=
  ∑ i : Fin r, dualBasis B i

/-- Definitional unfolding of `dualBasisSum`. -/
lemma dualBasisSum_def {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) :
    dualBasisSum B = ∑ i : Fin r, dualBasis B i :=
  rfl

/-- The dual-basis sum $\delta = \sum_{i=1}^r \delta_i$ is nonzero. -/
theorem dualBasisSum_ne_zero {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) :
    dualBasisSum B ≠ 0 := by
  have hr : 0 < r := one_le_finrank_of_basis B
  let i₀ : Fin r := ⟨0, hr⟩
  intro h0
  have htr : Algebra.trace (ZMod p) Fq (dualBasisSum B * B i₀) = 0 := by
    rw [h0, zero_mul, map_zero]
  have h1 : Algebra.trace (ZMod p) Fq (dualBasisSum B * B i₀) = 1 := by
    rw [dualBasisSum_def, Finset.sum_mul, map_sum]
    simp only [trace_dualBasis_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr] at h1
  exact zero_ne_one h1

/-- The finite-field Thue–Morse (sum-of-digits) function $T(\xi) = \sum_{i=1}^r x_i$ with respect
to the ordered $\mathbb{F}_p$-basis $\mathcal{B}$. -/
@[expose] noncomputable def thueMorse {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ : Fq) : ZMod p :=
  ∑ i : Fin r, B.repr ξ i

/-- Definitional unfolding of `thueMorse`. -/
lemma thueMorse_def {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ : Fq) :
    thueMorse B ξ = ∑ i : Fin r, B.repr ξ i :=
  rfl

@[simp]
lemma thueMorse_zero {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) :
    thueMorse B 0 = 0 := by
  simp [thueMorse_def]

@[simp]
lemma thueMorse_add {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ η : Fq) :
    thueMorse B (ξ + η) = thueMorse B ξ + thueMorse B η := by
  simp [thueMorse_def, Finset.sum_add_distrib]

@[simp]
lemma thueMorse_neg {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ : Fq) :
    thueMorse B (-ξ) = -thueMorse B ξ := by
  simp [thueMorse_def, Finset.sum_neg_distrib]

@[simp]
lemma thueMorse_sub {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ η : Fq) :
    thueMorse B (ξ - η) = thueMorse B ξ - thueMorse B η := by
  simp [thueMorse_def, Finset.sum_sub_distrib]

@[simp]
lemma thueMorse_smul {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (a : ZMod p) (ξ : Fq) :
    thueMorse B (a • ξ) = a * thueMorse B ξ := by
  simp [thueMorse_def, Finset.mul_sum]

@[simp]
lemma thueMorse_sum {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) {ι : Type*}
    (s : Finset ι) (g : ι → Fq) :
    thueMorse B (∑ i ∈ s, g i) = ∑ i ∈ s, thueMorse B (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp]
lemma thueMorse_basis {p r : ℕ} {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (i : Fin r) :
    thueMorse B (B i) = 1 := by
  simp [thueMorse_def]

/-- Trace representation $T(\xi) = \mathrm{Tr}(\delta \xi)$ of the Thue–Morse function. -/
theorem thueMorse_eq_trace_dualBasisSum {p r : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (ξ : Fq) :
    thueMorse B ξ = Algebra.trace (ZMod p) Fq (dualBasisSum B * ξ) := by
  rw [dualBasisSum_def, Finset.sum_mul, map_sum, thueMorse_def]
  exact Finset.sum_congr rfl fun i _ ↦ (trace_dualBasis_mul_eq_repr B i ξ).symm

end DualBasisAndThueMorse

section PatternSetsAndLinCombPoly

/-- Pattern set $\mathcal{T}(\underline{c}, \mathcal{A}, \varphi) = \{\xi \in \mathbb{F}_q :
T(\varphi(\xi + \alpha_i)) = c_i \text{ for all } i\}$ for a general map $\varphi :
\mathbb{F}_q \to \mathbb{F}_q$. -/
@[expose] noncomputable def patternSetFun {p r s : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (φ : Fq → Fq)
    (α : Fin s → Fq) (c : Fin s → ZMod p) : Finset Fq :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun ξ : Fq ↦ ∀ i : Fin s, thueMorse B (φ (ξ + α i)) = c i

@[simp]
lemma mem_patternSetFun {p r s : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (φ : Fq → Fq)
    (α : Fin s → Fq) (c : Fin s → ZMod p) (ξ : Fq) :
    ξ ∈ patternSetFun B φ α c ↔ ∀ i : Fin s, thueMorse B (φ (ξ + α i)) = c i := by
  classical
  simp [patternSetFun]

/-- Pattern set $\mathcal{T}(\underline{c}, \mathcal{A}, f) = \{\xi \in \mathbb{F}_q :
T(f(\xi + \alpha_i)) = c_i \text{ for all } i\}$ for a polynomial $f \in \mathbb{F}_q[X]$. -/
@[expose] noncomputable def patternSet {p r s : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (c : Fin s → ZMod p) : Finset Fq :=
  patternSetFun B (fun x ↦ f.eval x) α c

/-- Unfolding of `patternSet` as `patternSetFun` applied to `f.eval`. -/
lemma patternSet_def {p r s : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (c : Fin s → ZMod p) :
    patternSet B f α c = patternSetFun B (fun x ↦ f.eval x) α c :=
  rfl

@[simp]
lemma mem_patternSet {p r s : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (c : Fin s → ZMod p) (ξ : Fq) :
    ξ ∈ patternSet B f α c ↔ ∀ i : Fin s, thueMorse B (f.eval (ξ + α i)) = c i := by
  simp [patternSet_def]

/-- The polynomial $F_{a_1, \dots, a_s}(X) = \delta \sum_{i=1}^s a_i f(X + \alpha_i)$. -/
@[expose] noncomputable def linCombPoly {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (a : Fin s → ZMod p) : Fq[X] :=
  C (dualBasisSum B) * ∑ i : Fin s, C (algebraMap (ZMod p) Fq (a i)) * f.comp (X + C (α i))

/-- Definitional unfolding of `linCombPoly`. -/
lemma linCombPoly_def {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (a : Fin s → ZMod p) :
    linCombPoly B f α a =
      C (dualBasisSum B) * ∑ i : Fin s, C (algebraMap (ZMod p) Fq (a i)) * f.comp (X + C (α i)) :=
  rfl

@[simp]
lemma linCombPoly_eval {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (a : Fin s → ZMod p) (ξ : Fq) :
    (linCombPoly B f α a).eval ξ =
      dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * f.eval (ξ + α i) := by
  simp [linCombPoly_def, Polynomial.eval_finsetSum]

/-- Degree bound $\deg F_{a_1, \dots, a_s} \le \deg f$. -/
lemma linCombPoly_natDegree_le {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X])
    (α : Fin s → Fq) (a : Fin s → ZMod p) :
    (linCombPoly B f α a).natDegree ≤ f.natDegree := by
  rw [linCombPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

end PatternSetsAndLinCombPoly

section CharacterSumReduction

private lemma addChar_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (g : ι → A) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

private lemma sum_stdAddChar_mul_eq_ite {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ∑ a : ZMod p, (ZMod.stdAddChar (a * x) : ℂ) = if x = 0 then (p : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hmul : ∀ a : ZMod p, (ZMod.stdAddChar (a * x) : ℂ) =
        (ZMod.stdAddChar.mulShift x) a := fun a ↦ by
      simp [AddChar.mulShift_apply, mul_comm]
    simp_rw [hmul]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hx)

private lemma card_patternSetFun_eq_sum_traceAddChar {p r s : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (φ : Fq → Fq) (α : Fin s → Fq)
    (c : Fin s → ZMod p) :
    ((patternSetFun B φ α c).card : ℂ) =
      (p : ℂ) ^ (-(s : ℤ)) * ∑ a : Fin s → ZMod p,
        (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) *
          ∑ ξ : Fq, (FiniteField.traceAddChar p Fq
            (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) : ℂ) := by
  classical
  have halg : ZMod.algebra Fq p = ‹Algebra (ZMod p) Fq› := algebra_zmod_eq _ _
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hprod : ∀ ξ : Fq, (∏ i : Fin s, ∑ a : ZMod p,
        (ZMod.stdAddChar (a * (thueMorse B (φ (ξ + α i)) - c i)) : ℂ)) =
      if ξ ∈ patternSetFun B φ α c then (p : ℂ) ^ s else 0 := by
    intro ξ
    split_ifs with hmem
    · have hterm : ∀ i : Fin s, ∑ a : ZMod p,
            (ZMod.stdAddChar (a * (thueMorse B (φ (ξ + α i)) - c i)) : ℂ) = p := fun i ↦ by
        have hi := (mem_patternSetFun B φ α c ξ).mp hmem i
        rw [sum_stdAddChar_mul_eq_ite]
        simp [sub_eq_zero.mpr hi]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · rw [mem_patternSetFun] at hmem
      push Not at hmem
      obtain ⟨i₀, hi₀⟩ := hmem
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [sum_stdAddChar_mul_eq_ite]
      simp [sub_ne_zero.mpr hi₀]
  have hcard_eq : (p : ℂ) ^ s * ((patternSetFun B φ α c).card : ℂ) =
      ∑ ξ : Fq, ∏ i : Fin s, ∑ a : ZMod p,
        (ZMod.stdAddChar (a * (thueMorse B (φ (ξ + α i)) - c i)) : ℂ) := by
    rw [Finset.sum_congr rfl fun ξ _ ↦ hprod ξ, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hswap : (∑ ξ : Fq, ∏ i : Fin s, ∑ a : ZMod p,
        (ZMod.stdAddChar (a * (thueMorse B (φ (ξ + α i)) - c i)) : ℂ)) =
      ∑ a : Fin s → ZMod p,
        (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) *
          ∑ ξ : Fq, (FiniteField.traceAddChar p Fq
            (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) : ℂ) := by
    have hpi : ∀ ξ : Fq, (∏ i : Fin s, ∑ a : ZMod p,
          (ZMod.stdAddChar (a * (thueMorse B (φ (ξ + α i)) - c i)) : ℂ)) =
        ∑ a : Fin s → ZMod p,
          (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) *
            (FiniteField.traceAddChar p Fq
              (dualBasisSum B * ∑ i : Fin s,
                algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) : ℂ) := by
      intro ξ
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hterm : ∀ i : Fin s,
          (ZMod.stdAddChar (a i * (thueMorse B (φ (ξ + α i)) - c i)) : ℂ) =
          (ZMod.stdAddChar (-(a i * c i)) : ℂ) *
            (ZMod.stdAddChar (a i * thueMorse B (φ (ξ + α i))) : ℂ) := fun i ↦ by
        rw [mul_sub, sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib]
      have h1 : (∏ i : Fin s, (ZMod.stdAddChar (-(a i * c i)) : ℂ)) =
          (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) := by
        rw [← Finset.sum_neg_distrib, addChar_sum_eq_prod]
      have h2 : (∏ i : Fin s, (ZMod.stdAddChar (a i * thueMorse B (φ (ξ + α i))) : ℂ)) =
          (FiniteField.traceAddChar p Fq
            (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) : ℂ) := by
        have hsum_eq : (∑ i : Fin s, a i * thueMorse B (φ (ξ + α i))) =
            @Algebra.trace (ZMod p) Fq _ _ (ZMod.algebra Fq p)
              (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) := by
          rw [halg, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
            thueMorse_eq_trace_dualBasisSum]
        rw [FiniteField.traceAddChar_apply, ← hsum_eq, addChar_sum_eq_prod]
      rw [h1, h2]
    rw [Finset.sum_congr rfl fun ξ _ ↦ hpi ξ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [← hswap, ← hcard_eq, zpow_neg, zpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero s hp0), one_mul]

/-- Character-sum reduction for a general map $\varphi : \mathbb{F}_q \to \mathbb{F}_q$:
$$
  \bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, \varphi)| - p^{r - s} \bigr|
  \le \max_{\underline{a} \neq \underline{0}}
    \left\| \sum_{\xi \in \mathbb{F}_q} \psi_0\!\left(\delta \sum_{i=1}^s a_i \varphi(\xi +
      \alpha_i)\right) \right\|.
$$ -/
theorem abs_card_patternSetFun_sub_le {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [CharP Fq p] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hs : 1 ≤ s) (φ : Fq → Fq) (α : Fin s → Fq) (c : Fin s → ZMod p) :
    |(patternSetFun B φ α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      Finset.sup' (Finset.univ.erase (0 : Fin s → ZMod p))
        (by
          let a₀ : Fin s → ZMod p := fun _ ↦ 1
          have ha₀ : a₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hs⟩)
          exact ⟨a₀, Finset.mem_erase.mpr ⟨ha₀, Finset.mem_univ _⟩⟩)
        (fun a ↦ ‖∑ ξ : Fq, (FiniteField.traceAddChar p Fq
          (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) : ℂ)‖) := by
  classical
  let nz := Finset.univ.erase (0 : Fin s → ZMod p)
  have hne : nz.Nonempty := by
    let a₀ : Fin s → ZMod p := fun _ ↦ 1
    have ha₀ : a₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hs⟩)
    exact ⟨a₀, Finset.mem_erase.mpr ⟨ha₀, Finset.mem_univ _⟩⟩
  let charSum : (Fin s → ZMod p) → ℂ := fun a ↦
    ∑ ξ : Fq, (FiniteField.traceAddChar p Fq
      (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * φ (ξ + α i)) : ℂ)
  let term : (Fin s → ZMod p) → ℝ := fun a ↦ ‖charSum a‖
  change |(patternSetFun B φ α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤ nz.sup' hne term
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcard_c : ((patternSetFun B φ α c).card : ℂ) - ((p : ℂ) ^ ((r : ℤ) - (s : ℤ))) =
      (p : ℂ) ^ (-(s : ℤ)) * ∑ a ∈ nz,
        (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) * charSum a := by
    rw [card_patternSetFun_eq_sum_traceAddChar B φ α c,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin s → ZMod p)), mul_add]
    have hzero_term : (p : ℂ) ^ (-(s : ℤ)) *
        ((ZMod.stdAddChar (-∑ i : Fin s, (0 : Fin s → ZMod p) i * c i) : ℂ) *
          charSum (0 : Fin s → ZMod p)) =
        (p : ℂ) ^ ((r : ℤ) - (s : ℤ)) := by
      simp only [charSum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, map_zero,
        AddChar.map_zero_eq_one, mul_zero, one_mul, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card_fq_eq_pow B]
      push_cast
      rw [zpow_sub₀ hp_ne, zpow_natCast, zpow_natCast, mul_one, mul_comm, div_eq_mul_inv,
        zpow_neg, zpow_natCast]
    rw [hzero_term, add_sub_cancel_left]
  have hnorm_eq : |(patternSetFun B φ α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| =
      ‖((patternSetFun B φ α c).card : ℂ) - (p : ℂ) ^ ((r : ℤ) - (s : ℤ))‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_zpow]
  rw [hnorm_eq, hcard_c, norm_mul, norm_zpow, Complex.norm_natCast]
  set M : ℝ := nz.sup' hne term
  have hsum_le : ‖∑ a ∈ nz, (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) * charSum a‖ ≤
      (nz.card : ℝ) * M := by
    calc ‖∑ a ∈ nz, (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) * charSum a‖
        ≤ ∑ a ∈ nz, ‖(ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) * charSum a‖ :=
          norm_sum_le _ _
      _ = ∑ a ∈ nz, term a :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
      _ ≤ ∑ _ ∈ nz, M := Finset.sum_le_sum fun a ha ↦ Finset.le_sup' term ha
      _ = (nz.card : ℝ) * M := by simp
  have hnz_le : (nz.card : ℝ) ≤ (p : ℝ) ^ s := by
    have hcard : nz.card ≤ Fintype.card (Fin s → ZMod p) := Finset.card_le_univ nz
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
    exact_mod_cast hcard
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg _).trans (Finset.le_sup' term hne.choose_spec)
  calc (p : ℝ) ^ (-(s : ℤ)) *
        ‖∑ a ∈ nz, (ZMod.stdAddChar (-∑ i : Fin s, a i * c i) : ℂ) * charSum a‖
      ≤ (p : ℝ) ^ (-(s : ℤ)) * ((nz.card : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (p : ℝ) ^ (-(s : ℤ)) * ((p : ℝ) ^ s * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnz_le hM_nonneg) (by positivity)
    _ = M := by
        rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero s hp_pos.ne'),
          one_mul]

/-- Character-sum reduction for a polynomial $f \in \mathbb{F}_q[X]$:
$$
  \bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, f)| - p^{r - s} \bigr|
  \le \max_{\underline{a} \neq \underline{0}}
    \left\| \sum_{\xi \in \mathbb{F}_q} \psi_0\bigl(F_{\underline{a}}(\xi)\bigr) \right\|.
$$ -/
theorem abs_card_patternSet_sub_le {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [CharP Fq p] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hs : 1 ≤ s) (f : Fq[X]) (α : Fin s → Fq) (c : Fin s → ZMod p) :
    |(patternSet B f α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      Finset.sup' (Finset.univ.erase (0 : Fin s → ZMod p))
        (by
          let a₀ : Fin s → ZMod p := fun _ ↦ 1
          have ha₀ : a₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hs⟩)
          exact ⟨a₀, Finset.mem_erase.mpr ⟨ha₀, Finset.mem_univ _⟩⟩)
        (fun a ↦ ‖∑ ξ : Fq, (FiniteField.traceAddChar p Fq
          ((linCombPoly B f α a).eval ξ) : ℂ)‖) := by
  rw [patternSet_def]
  refine (abs_card_patternSetFun_sub_le B hs (fun x ↦ f.eval x) α c).trans_eq ?_
  congr 1
  ext a
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [linCombPoly_eval]

/-- Weil-bound criterion for pattern counts: if $F_{\underline{a}}(X)$ is not of the
Artin–Schreier form $g(X)^p - g(X) + c_0$ over $\mathbb{F}_q$ for any nonzero
$\underline{a} \in \mathbb{F}_p^s \setminus \{\underline{0}\}$, then
$$
  \bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, f)| - p^{r - s} \bigr|
  \le (\deg f - 1) q^{1/2}.
$$ -/
theorem abs_card_patternSet_sub_le_weil {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hs : 1 ≤ s) (f : Fq[X]) (α : Fin s → Fq) (c : Fin s → ZMod p)
    (hnot : ∀ a : Fin s → ZMod p, a ≠ 0 →
      ¬ ∃ (g : Fq[X]) (c₀ : Fq), linCombPoly B f α a = g ^ p - g + C c₀) :
    |(patternSet B f α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card Fq) := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  refine (abs_card_patternSet_sub_le B hs f α c).trans ?_
  refine Finset.sup'_le _ _ fun a ha ↦ ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hna := hnot a ha0
  have hdeg_pos : 1 ≤ (linCombPoly B f α a).natDegree := by
    by_contra! hle
    have h0 : (linCombPoly B f α a).natDegree = 0 := by omega
    exact hna ⟨0, (linCombPoly B f α a).coeff 0, by
      rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, zero_add]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  have hweil := Polynomial.norm_expSum_le_sub_one_mul_sqrt p Fq hdeg_pos hna
  rw [Polynomial.expSum_def] at hweil
  refine hweil.trans ?_
  have hdeg_le : ((linCombPoly B f α a).natDegree : ℝ) - 1 ≤ (f.natDegree : ℝ) - 1 := by
    have : ((linCombPoly B f α a).natDegree : ℝ) ≤ f.natDegree := by
      exact_mod_cast linCombPoly_natDegree_le B f α a
    linarith
  exact mul_le_mul_of_nonneg_right hdeg_le (Real.sqrt_nonneg _)

/-- Hyperplane emptiness criterion: if a nontrivial $\mathbb{F}_p$-linear combination
$\sum_{i=1}^s a_i T(\varphi(\xi + \alpha_i))$ is constant in $\xi \in \mathbb{F}_q$, then some
pattern $\underline{c} \in \mathbb{F}_p^s$ does not occur. -/
theorem exists_patternSetFun_eq_empty_of_sum_mul_thueMorse_eq_const {p r s : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (φ : Fq → Fq) (α : Fin s → Fq)
    (a : Fin s → ZMod p) (ha : a ≠ 0) (constVal : ZMod p)
    (hconst : ∀ ξ : Fq, ∑ i : Fin s, a i * thueMorse B (φ (ξ + α i)) = constVal) :
    ∃ c : Fin s → ZMod p, patternSetFun B φ α c = ∅ := by
  classical
  have hex : ∃ i₀ : Fin s, a i₀ ≠ 0 := by
    by_contra! h0
    exact ha (funext h0)
  obtain ⟨i₀, hi₀⟩ := hex
  let c : Fin s → ZMod p := fun i ↦ if i = i₀ then (constVal + 1) * (a i₀)⁻¹ else 0
  refine ⟨c, Finset.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦ ?_⟩
  have hval := (mem_patternSetFun B φ α c ξ).mp hξ
  have hsum_eq : ∑ i : Fin s, a i * thueMorse B (φ (ξ + α i)) = constVal + 1 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hval i]]
    simp only [c, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_left_comm, mul_inv_cancel₀ hi₀, mul_one]
  rw [hconst ξ] at hsum_eq
  exact zero_ne_one (α := ZMod p) (by simpa using congrArg (· - constVal) hsum_eq)

/-- Polynomial specialization of `exists_patternSetFun_eq_empty_of_sum_mul_thueMorse_eq_const`. -/
theorem exists_patternSet_eq_empty_of_sum_mul_thueMorse_eq_const {p r s : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) (f : Fq[X]) (α : Fin s → Fq)
    (a : Fin s → ZMod p) (ha : a ≠ 0) (constVal : ZMod p)
    (hconst : ∀ ξ : Fq, ∑ i : Fin s, a i * thueMorse B (f.eval (ξ + α i)) = constVal) :
    ∃ c : Fin s → ZMod p, patternSet B f α c = ∅ :=
  exists_patternSetFun_eq_empty_of_sum_mul_thueMorse_eq_const B (fun x ↦ f.eval x) α a ha
    constVal hconst

end CharacterSumReduction

end Papers.arxiv_2106_12218

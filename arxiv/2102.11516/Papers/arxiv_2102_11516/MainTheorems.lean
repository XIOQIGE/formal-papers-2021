module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg, "Hilbert series of generic
   ideals in products of projective spaces", arXiv:2102.11516, https://arxiv.org/abs/2102.11516,
   DOI: https://doi.org/10.1080/10586458.2021.1925999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11516.Defs

import all Papers.arxiv_2102_11516.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Core Theorems, Erratum Counterexamples, and Open Questions for `P^1 × P^1`

This module formalizes the general results of Sections 1 and 2 of Ralf Fröberg, *Hilbert series of
generic ideals in products of projective spaces* (`arXiv:2102.11516`), under standard Lean axioms:

1. **Section 1 background**: singly-graded positive-prefix truncation
   `singlyGradedPosPrefix_coeff`, Fröberg's 1985 conjecture (`conjecture_one_def`), and its
   complete-intersection base case `r ≤ n` (`conjecture_one_of_le`).
2. **Theorem 2 (finiteness, generic constancy, and minimality)**: `theorem_two_finite` and
   `theorem_two_open_nonempty_min` on `WeightedFormTuple k p1p1Weights d`.
3. **Lemmas 3 and 4**: rank-nullity single-relator bound `lemma_three_rank_ineq`, upward vanishing
   `lemma_three_vanishing_persist`, termwise single-relator lower bound `lemma_three`, and
   positive-prefix absorption `lemma_four`.
4. **Theorem 5 erratum and sharp repairs**: explicit counterexamples
   `erratum_theorem_five_powerSeries_counterexample` and
   `erratum_theorem_five_bigraded_counterexample` refuting the monotonicity deduction from
   Lemmas 3 and 4, together with the unconditional minimal-discrepancy lower bound
   `theorem_five_minDiscrepancy_repair` and conditional termwise lower bounds
   `theorem_five_of_generic_eq` and `theorem_five_of_conjecture_six`.
5. **Single-example criterion, Conjecture 6, and Open Question 3**: `single_witness_criterion`,
   `conjecture_six_def`, `question_three_powerLinearFormTuple_le_two`, and
   `conjecture_six_of_le_two`.

## Main declarations

* `Papers.arxiv_2102_11516.singlyGradedPosPrefix_coeff`,
  `Papers.arxiv_2102_11516.conjecture_one_of_le`,
  `Papers.arxiv_2102_11516.conjecture_one_def`: Section 1 singly-graded background.
* `Papers.arxiv_2102_11516.theorem_two_finite`,
  `Papers.arxiv_2102_11516.theorem_two_open_nonempty_min`: Theorem 2 on `P^1 × P^1`.
* `Papers.arxiv_2102_11516.lemma_three_rank_ineq`,
  `Papers.arxiv_2102_11516.lemma_three_vanishing_persist`,
  `Papers.arxiv_2102_11516.lemma_three`, `Papers.arxiv_2102_11516.lemma_four`: Lemmas 3 and 4.
* `Papers.arxiv_2102_11516.erratum_theorem_five_powerSeries_counterexample`,
  `Papers.arxiv_2102_11516.erratum_theorem_five_bigraded_counterexample`,
  `Papers.arxiv_2102_11516.theorem_five_minDiscrepancy_repair`,
  `Papers.arxiv_2102_11516.theorem_five_of_generic_eq`: Theorem 5 erratum and sharp repairs.
* `Papers.arxiv_2102_11516.single_witness_criterion`,
  `Papers.arxiv_2102_11516.question_three_powerLinearFormTuple_le_two`: single-example
  criterion, Conjecture 6, and Question 3 for `r ≤ 2`.

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Section 1 (`lines 52–76`) and
  Section 2 (`lines 80–141`, `lines 183–185`).

## Formalization notes

See `Papers/arxiv_2102_11516/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2102_11516

open GradedAlgebra MvPolynomial MvPowerSeries TauCeti.GradedAlgebra

/-! ### 1. Section 1 background: singly-graded truncation and Fröberg's conjecture -/

section SectionOneBackground

/-- Coefficient formula for singly-graded positive-prefix truncation on `PowerSeries ℤ`:
`coeff i [P]_+ = coeff i P` if `0 < coeff j P` for all `j ≤ i`, and `0` otherwise. -/
theorem singlyGradedPosPrefix_coeff (P : PowerSeries ℤ) (i : ℕ) :
    PowerSeries.coeff i (MvPowerSeries.posPrefix P) =
      if ∀ j ≤ i, 0 < PowerSeries.coeff j P then PowerSeries.coeff i P else 0 := by
  have hmem : (Finsupp.single () i) ∈ posPrefixSupport P ↔
      ∀ j ≤ i, 0 < PowerSeries.coeff j P := by
    rw [mem_posPrefixSupport_iff]
    constructor
    · intro h j hj
      have hle : Finsupp.single () j ≤ Finsupp.single () i := fun u ↦ by
        cases u; simpa using hj
      exact h _ hle
    · intro h β hβ
      have hβeq : β = Finsupp.single () (β ()) := Finsupp.ext fun u ↦ by cases u; simp
      have hle : β () ≤ i := by simpa using hβ ()
      rw [hβeq]
      exact h (β ()) hle
  change MvPowerSeries.coeff (Finsupp.single () i) (posPrefix P) = _
  split_ifs with h
  · exact coeff_posPrefix_of_mem (hmem.2 h)
  · exact coeff_posPrefix_of_notMem (fun hm ↦ h (hmem.1 hm))

/-- Base case `r ≤ n` of Fröberg's 1985 singly-graded conjecture: `r` generic forms in
`k[x₁, …, x_n]` form a complete intersection and attain the singly-graded Fröberg series. -/
theorem conjecture_one_of_le {k : Type*} [Field k] [Infinite k] {n r : ℕ} (hrn : r ≤ n)
    (d : Fin r → ℕ) :
    genericHilbertSeries k (fun _ : Fin n ↦ Finsupp.single () 1)
        (fun l ↦ Finsupp.single () (d l))
        (fun _ ↦ Finsupp.single_ne_zero.2 Nat.one_ne_zero) =
      frobergSeries k (fun _ : Fin n ↦ Finsupp.single () 1)
        (fun l ↦ Finsupp.single () (d l)) :=
  frobergConjecture_of_le hrn d

/-- Unfolding equivalence for Fröberg's 1985 singly-graded conjecture (`Conjecture 1`). -/
theorem conjecture_one_def.{u} :
    FrobergConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [Infinite k] (n r : ℕ) (d : Fin r → ℕ),
        genericHilbertSeries k (fun _ : Fin n ↦ Finsupp.single () 1)
            (fun l ↦ Finsupp.single () (d l))
            (fun _ ↦ Finsupp.single_ne_zero.2 Nat.one_ne_zero) =
          frobergSeries k (fun _ : Fin n ↦ Finsupp.single () 1)
            (fun l ↦ Finsupp.single () (d l)) :=
  frobergConjecture_def

end SectionOneBackground

/-! ### 2. Bigraded Hilbert series of `k[x₀, x₁, y₀, y₁]` and Theorem 2 -/

section AmbientAndTheoremTwo

/-- Explicit equivalence between monomial exponents of bidegree `(a, b)` in
`k[x₀, x₁, y₀, y₁]` and `Fin (a + 1) × Fin (b + 1)`. -/
private noncomputable def p1p1WeightEquiv (a b : ℕ) :
    {e : (Fin 2 ⊕ Fin 2) →₀ ℕ // Finsupp.weight p1p1Weights e = bideg a b} ≃
      Fin (a + 1) × Fin (b + 1) where
  toFun e :=
    (⟨e.1 (Sum.inl 0), by
      obtain ⟨i, hi, _, _, he⟩ := eq_p1p1Exp_of_weight e.2
      rw [he, p1p1Exp_def]
      simp [Nat.lt_succ_of_le hi]⟩,
     ⟨e.1 (Sum.inr 0), by
      obtain ⟨_, _, j, hj, he⟩ := eq_p1p1Exp_of_weight e.2
      rw [he, p1p1Exp_def]
      simp [Nat.lt_succ_of_le hj]⟩)
  invFun ij :=
    ⟨p1p1Exp ij.1.1 (a - ij.1.1) ij.2.1 (b - ij.2.1), by
      rw [p1p1Exp_weight, add_tsub_cancel_of_le (Nat.le_of_lt_succ ij.1.2),
        add_tsub_cancel_of_le (Nat.le_of_lt_succ ij.2.2)]⟩
  left_inv e := by
    apply Subtype.ext
    dsimp only
    obtain ⟨i, _, j, _, he⟩ := eq_p1p1Exp_of_weight e.2
    have h0 : e.1 (Sum.inl 0) = i := by
      rw [he, p1p1Exp_def]; simp
    have h1 : e.1 (Sum.inr 0) = j := by
      rw [he, p1p1Exp_def]; simp
    rw [h0, h1, ← he]
  right_inv ij := by
    ext <;> simp [p1p1Exp_def]

/-- Dimension of the bidegree-`(a, b)` piece of `k[x₀, x₁, y₀, y₁]` is `(a + 1) * (b + 1)`. -/
theorem finrank_p1p1_weightedHomogeneousSubmodule (k : Type*) [Field k] (a b : ℕ) :
    Module.finrank k (weightedHomogeneousSubmodule k p1p1Weights (bideg a b)) =
      (a + 1) * (b + 1) := by
  rw [finrank_weightedHomogeneousSubmodule, Nat.card_congr (p1p1WeightEquiv a b),
    Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- The `(a, b)`-coefficient of the bigraded Hilbert series of `k[x₀, x₁, y₀, y₁]` is
`(a + 1) * (b + 1)`. -/
theorem coeff_multiHilbertSeries_p1p1 (k : Type*) [Field k] (a b : ℕ) :
    MvPowerSeries.coeff (bideg a b)
        (multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights)) =
      ((a + 1 : ℤ) * (b + 1)) := by
  rw [coeff_multiHilbertSeries, finrank_p1p1_weightedHomogeneousSubmodule]
  push_cast
  ring

/-- **Theorem 2 (finiteness)**: over any field `k`, only finitely many bigraded Hilbert series
occur among ideals generated by `r` bihomogeneous forms of fixed bidegrees `d` in
`k[x₀, x₁, y₀, y₁]`. -/
theorem theorem_two_finite (k : Type*) [Field k] {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ)) :
    Set.Finite (Set.range (hilbertSeriesOfTuple k p1p1Weights d)) :=
  finite_range_hilbertSeriesOfTuple p1p1Weights_ne_zero

/-- **Theorem 2 (generic open locus and minimality)**: over an infinite field `k`, the locus of
tuples attaining `p1p1GenericHilbertSeries k d` is nonempty and Zariski-open, and
`p1p1GenericHilbertSeries k d` is termwise smallest among all tuples of bidegrees `d`. -/
theorem theorem_two_open_nonempty_min (k : Type*) [Field k] [Infinite k]
    {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ)) :
    have _ : FiniteDimensional k (WeightedFormTuple k p1p1Weights d) :=
      moduleFinite_weightedFormTuple p1p1Weights_ne_zero
    (genericHilbertLocus k p1p1Weights d p1p1Weights_ne_zero).Nonempty ∧
    @IsOpen (WeightedFormTuple k p1p1Weights d)
      (Module.zariskiTopology k (WeightedFormTuple k p1p1Weights d))
      (genericHilbertLocus k p1p1Weights d p1p1Weights_ne_zero) ∧
    (∀ f ∈ genericHilbertLocus k p1p1Weights d p1p1Weights_ne_zero,
      hilbertSeriesOfTuple k p1p1Weights d f = p1p1GenericHilbertSeries k d) ∧
    (∀ f : WeightedFormTuple k p1p1Weights d,
      TermwiseLE (p1p1GenericHilbertSeries k d) (hilbertSeriesOfTuple k p1p1Weights d f)) :=
  ⟨nonempty_genericHilbertLocus p1p1Weights_ne_zero,
   isOpen_zariski_genericHilbertLocus p1p1Weights_ne_zero,
   fun _ hf ↦ (mem_genericHilbertLocus_iff k p1p1Weights d p1p1Weights_ne_zero _).1 hf,
   fun f ↦ genericHilbertSeries_termwiseLE p1p1Weights_ne_zero f⟩

end AmbientAndTheoremTwo

/-! ### 3. Bigraded positive-prefix truncation, Lemma 3, and Lemma 4 -/

section LemmasThreeAndFour

/-- Coefficient formula for bigraded positive-prefix truncation `[P]_+`: the `(i, j)`-coefficient
equals `coeff (bideg i j) P` when `0 < coeff (bideg k l) P` for all `k ≤ i` and `l ≤ j`, and `0`
otherwise. -/
theorem p1p1_posPrefix_coeff_eq (P : MvPowerSeries (Fin 2) ℤ) (i j : ℕ) :
    MvPowerSeries.coeff (bideg i j) (posPrefix P) =
      if ∀ k ≤ i, ∀ l ≤ j, 0 < MvPowerSeries.coeff (bideg k l) P then
        MvPowerSeries.coeff (bideg i j) P
      else 0 := by
  have hmem : bideg i j ∈ posPrefixSupport P ↔
      ∀ k ≤ i, ∀ l ≤ j, 0 < MvPowerSeries.coeff (bideg k l) P := by
    rw [mem_posPrefixSupport_iff]
    constructor
    · intro h k hk l hl
      exact h (bideg k l) ((bideg_le_iff k l i j).2 ⟨hk, hl⟩)
    · intro h β hβ
      rw [eq_bideg β] at hβ ⊢
      obtain ⟨hk, hl⟩ := (bideg_le_iff (β 0) (β 1) i j).1 hβ
      exact h (β 0) hk (β 1) hl
  split_ifs with h
  · exact coeff_posPrefix_of_mem (hmem.2 h)
  · exact coeff_posPrefix_of_notMem (fun hm ↦ h (hmem.1 hm))

/-- **Lemma 3 (rank-nullity inequality)**: for a bihomogeneous ideal `I` of
`k[x₀, x₁, y₀, y₁]`, `R = S ⧸ I`, and `f ∈ R_{i,j}`, the `(d, e)`-coefficient of
`(1 - u^i v^j) R(u, v)` is at most `dim_k (R / (f))_{d, e}`. -/
theorem lemma_three_rank_ineq {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k)}
    (hI : let _ : GradedAlgebra (weightedHomogeneousSubmodule k p1p1Weights) :=
        MvPolynomial.weightedGradedAlgebra k p1p1Weights
      I.IsHomogeneous (weightedHomogeneousSubmodule k p1p1Weights))
    {i j d e : ℕ} {f : MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I}
    (hf : f ∈ quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I (bideg i j)) :
    MvPowerSeries.coeff (bideg d e)
        ((1 - MvPowerSeries.monomial (bideg i j) (1 : ℤ)) *
          multiHilbertSeries k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I)) ≤
      MvPowerSeries.coeff (bideg d e)
        (multiHilbertSeries k
          (quotientPiece (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I)
            (Ideal.span {f}))) := by
  classical
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k p1p1Weights) :=
    MvPolynomial.weightedGradedAlgebra k p1p1Weights
  let 𝒜 := quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I
  let _ : GradedAlgebra 𝒜 := gradedAlgebraQuotientPiece _ I hI
  have _ : ∀ α, Module.Finite k (weightedHomogeneousSubmodule k p1p1Weights α) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero p1p1Weights_ne_zero
  exact coeff_one_sub_monomial_mul_le_quotientPiece 𝒜 hf (bideg d e)

/-- **Lemma 3 (upward vanishing)**: if `(R / (f))_{d, e} = 0`, then `(R / (f))_{d + a, e + b} = 0`
for all `a, b : ℕ`. -/
theorem lemma_three_vanishing_persist {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k))
    (f : MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I) {d e : ℕ}
    (hbot : quotientPiece (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I)
      (Ideal.span {f}) (bideg d e) = ⊥) :
    ∀ a b : ℕ,
      quotientPiece (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I)
        (Ideal.span {f}) (bideg (d + a) (e + b)) = ⊥ := by
  intro a b
  obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hspan : Ideal.span {Ideal.Quotient.mk I f₀} =
      (Ideal.span {f₀}).map (Ideal.Quotient.mkₐ k I) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let eqv := (DoubleQuot.quotQuotEquivQuotSupₐ k I (Ideal.span {f₀})).toLinearEquiv
  rw [hspan] at hbot
  have hmap_bot : quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      (I ⊔ Ideal.span {f₀}) (bideg d e) = ⊥ := by
    rw [← map_quotientPiece_quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
      I (Ideal.span {f₀}) (bideg d e), hbot, Submodule.map_bot]
  have hup := quotientPiece_eq_bot_of_le_of_weights_single (k := k) p1p1Weights_single
    hmap_bot ((bideg_le_iff d e (d + a) (e + b)).2 ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩)
  rw [← map_quotientPiece_quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
    I (Ideal.span {f₀}) (bideg (d + a) (e + b))] at hup
  rw [hspan]
  rw [Submodule.eq_bot_iff]
  intro z hz
  apply eqv.injective
  rw [map_zero, ← Submodule.mem_bot k, ← hup]
  exact Submodule.mem_map_of_mem hz

/-- **Lemma 3 (single-relator termwise lower bound)**: for a bihomogeneous ideal `I` of
`k[x₀, x₁, y₀, y₁]`, `R = S ⧸ I`, and `f ∈ R_{i,j}`,
`[(1 - u^i v^j) R(u, v)]_+ ≤_term (R / (f))(u, v)`. -/
theorem lemma_three {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k)}
    (hI : let _ : GradedAlgebra (weightedHomogeneousSubmodule k p1p1Weights) :=
        MvPolynomial.weightedGradedAlgebra k p1p1Weights
      I.IsHomogeneous (weightedHomogeneousSubmodule k p1p1Weights))
    {i j : ℕ} {f : MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I}
    (hf : f ∈ quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I (bideg i j)) :
    TermwiseLE
        (posPrefix ((1 - MvPowerSeries.monomial (bideg i j) (1 : ℤ)) *
          multiHilbertSeries k (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I)))
        (multiHilbertSeries k
          (quotientPiece (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I)
            (Ideal.span {f}))) := by
  classical
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k p1p1Weights) :=
    MvPolynomial.weightedGradedAlgebra k p1p1Weights
  let 𝒜 := quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I
  let _ : GradedAlgebra 𝒜 := gradedAlgebraQuotientPiece _ I hI
  have _ : ∀ α, Module.Finite k (weightedHomogeneousSubmodule k p1p1Weights α) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero p1p1Weights_ne_zero
  exact termwiseLE_posPrefix_quotient_span_singleton 𝒜 hf

/-- **Lemma 4 (positive-prefix absorption)**:
`[(1 - u^i v^j) [P]_+]_+ = [(1 - u^i v^j) P]_+`. -/
theorem lemma_four (i j : ℕ) (P : MvPowerSeries (Fin 2) ℤ) :
    posPrefix ((1 - MvPowerSeries.monomial (bideg i j) (1 : ℤ)) * posPrefix P) =
      posPrefix ((1 - MvPowerSeries.monomial (bideg i j) (1 : ℤ)) * P) :=
  posPrefix_one_sub_monomial_mul_posPrefix (bideg i j) P

end LemmasThreeAndFour

/-! ### 4. Theorem 5 erratum, counterexamples, and sharp repairs -/

section TheoremFiveErratumAndRepairs

/-- The five monomial exponents of bidegree `(2, 2)` in `k[x₀, x₁, y₀, y₁]` not divisible by
`x₀ * y₀`. -/
private noncomputable def survExpsTwoTwo : Fin 5 → (Fin 2 ⊕ Fin 2) →₀ ℕ
  | 0 => p1p1Exp 0 2 0 2
  | 1 => p1p1Exp 0 2 1 1
  | 2 => p1p1Exp 0 2 2 0
  | 3 => p1p1Exp 1 1 0 2
  | 4 => p1p1Exp 2 0 0 2

private theorem survExpsTwoTwo_weight (t : Fin 5) :
    Finsupp.weight p1p1Weights (survExpsTwoTwo t) = bideg 2 2 := by
  fin_cases t <;> simp [survExpsTwoTwo]

private theorem survExpsTwoTwo_inj : Function.Injective survExpsTwoTwo := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    exfalso
    have h0 := congrArg (fun f : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inl 0)) hab
    have h1 := congrArg (fun f : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inr 0)) hab
    simp [survExpsTwoTwo, p1p1Exp_def] at h0 h1

private theorem not_x0y0_le_survExpsTwoTwo (t : Fin 5) :
    ¬ p1p1Exp 1 0 1 0 ≤ survExpsTwoTwo t := by
  intro hle
  have h0 := hle (Sum.inl 0)
  have h1 := hle (Sum.inr 0)
  fin_cases t <;> simp [survExpsTwoTwo, p1p1Exp_def] at h0 h1

private theorem mem_ideal_span_x0y0_iff {k : Type*} [Field k]
    (p : MvPolynomial (Fin 2 ⊕ Fin 2) k) :
    p ∈ Ideal.span {MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)} ↔
      ∀ m ∈ p.support, p1p1Exp 1 0 1 0 ≤ m := by
  have hx0y0 : (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) :
      MvPolynomial (Fin 2 ⊕ Fin 2) k) = MvPolynomial.monomial (p1p1Exp 1 0 1 0) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 2
    ext v
    rcases v with i | j
    · fin_cases i <;> simp [p1p1Exp_def]
    · fin_cases j <;> simp [p1p1Exp_def]
  have hset : Ideal.span {(MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) :
      MvPolynomial (Fin 2 ⊕ Fin 2) k)} =
      Ideal.span ((fun s ↦ MvPolynomial.monomial s (1 : k)) '' {p1p1Exp 1 0 1 0}) := by
    rw [hx0y0, Set.image_singleton]
  rw [hset, MvPolynomial.mem_ideal_span_monomial_image]
  simp

/-- Explicit computation `dim_k (k[x₀, x₁, y₀, y₁] / (x₀ y₀))_{2, 2} = 5` over any field `k`. -/
theorem finrank_p1p1_quotient_x0y0_two_two (k : Type*) [Field k] :
    Module.finrank k
        (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
          (Ideal.span {MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)})
          (bideg 2 2)) = 5 := by
  let I : Ideal (MvPolynomial (Fin 2 ⊕ Fin 2) k) :=
    Ideal.span {MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)}
  let V := quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) I (bideg 2 2)
  let evalSurv : MvPolynomial (Fin 2 ⊕ Fin 2) k →ₗ[k] (Fin 5 → k) :=
    { toFun := fun p t ↦ p.coeff (survExpsTwoTwo t)
      map_add' := fun p q ↦ by ext t; simp
      map_smul' := fun c p ↦ by ext t; simp }
  have hker : I.restrictScalars k ≤ LinearMap.ker evalSurv := by
    intro p hp
    rw [LinearMap.mem_ker]
    ext t
    change p.coeff (survExpsTwoTwo t) = 0
    by_contra hne
    have hmem := (mem_ideal_span_x0y0_iff p).1 hp _ (MvPolynomial.mem_support_iff.2 hne)
    exact not_x0y0_le_survExpsTwoTwo t hmem
  let qEval : (MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I) →ₗ[k] (Fin 5 → k) :=
    Submodule.liftQ (I.restrictScalars k) evalSurv hker
  let φ : V →ₗ[k] (Fin 5 → k) := qEval.comp V.subtype
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      rw [← sub_eq_zero]
      have hsub : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨p, hp, hpxy⟩ := (mem_quotientPiece_iff _ _).1 (x - y).2
      have hqzero : qEval (Ideal.Quotient.mk I p) = 0 := by
        rw [hpxy]
        exact hsub
      have hpI : p ∈ I := by
        rw [mem_ideal_span_x0y0_iff]
        intro m hm
        have hwm : Finsupp.weight p1p1Weights m = bideg 2 2 :=
          hp (MvPolynomial.mem_support_iff.1 hm)
        obtain ⟨i, hi, j, hj, rfl⟩ := eq_p1p1Exp_of_weight hwm
        have hev : evalSurv p = 0 :=
          (Submodule.liftQ_apply (I.restrictScalars k) evalSurv p).symm.trans hqzero
        have hzero : ∀ t : Fin 5, p.coeff (survExpsTwoTwo t) = 0 := fun t ↦
          congrFun hev t
        have hmem_m : p.coeff (p1p1Exp i (2 - i) j (2 - j)) ≠ 0 :=
          MvPolynomial.mem_support_iff.1 hm
        have hge : 1 ≤ i ∧ 1 ≤ j := by
          by_contra hnot
          have hcase : i = 0 ∨ j = 0 := by omega
          rcases hcase with rfl | rfl
          · interval_cases j
            · exact hmem_m (hzero 0)
            · exact hmem_m (hzero 1)
            · exact hmem_m (hzero 2)
          · interval_cases i
            · exact hmem_m (hzero 0)
            · exact hmem_m (hzero 3)
            · exact hmem_m (hzero 4)
        intro v
        rcases v with a | b
        · fin_cases a
          · simp [p1p1Exp_def]; omega
          · simp [p1p1Exp_def]
        · fin_cases b
          · simp [p1p1Exp_def]; omega
          · simp [p1p1Exp_def]
      apply Subtype.ext
      change ((x - y : V) : MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I) = 0
      rw [← hpxy]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hpI
    · intro v
      let p : MvPolynomial (Fin 2 ⊕ Fin 2) k :=
        ∑ t : Fin 5, MvPolynomial.monomial (survExpsTwoTwo t) (v t)
      have hp : p ∈ weightedHomogeneousSubmodule k p1p1Weights (bideg 2 2) :=
        Submodule.sum_mem _ fun t _ ↦
          MvPolynomial.isWeightedHomogeneous_monomial p1p1Weights _ _ (survExpsTwoTwo_weight t)
      refine ⟨⟨Ideal.Quotient.mk I p, mk_mem_quotientPiece _ I hp⟩, ?_⟩
      ext t
      change evalSurv p t = v t
      simp only [evalSurv, LinearMap.coe_mk, AddHom.coe_mk, p, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        simp [survExpsTwoTwo_inj.ne hst]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hfin := (LinearEquiv.ofBijective φ hbij).finrank_eq
  simpa [Module.finrank_fin_fun] using hfin

theorem erratum_theorem_five_powerSeries_counterexample :
    let u : MvPowerSeries (Fin 2) ℤ := MvPowerSeries.monomial (bideg 1 0) 1
    let Q : MvPowerSeries (Fin 2) ℤ := 1 + 2 * u + 4 * u ^ 2
    let P : MvPowerSeries (Fin 2) ℤ := 1 + 4 * u + 4 * u ^ 2
    posPrefix Q = Q ∧
    TermwiseLE (posPrefix Q) P ∧
    posPrefix ((1 - u) * posPrefix Q) = posPrefix ((1 - u) * Q) ∧
    ¬ TermwiseLE (posPrefix ((1 - u) * posPrefix Q)) (posPrefix ((1 - u) * P)) := by
  intro u Q P
  have hu2 : u ^ 2 = MvPowerSeries.monomial (bideg 2 0) (1 : ℤ) := by
    rw [sq, MvPowerSeries.monomial_mul_monomial]
    simp
  have hcm (c : ℤ) (δ α : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff α (MvPowerSeries.C c * MvPowerSeries.monomial δ (1 : ℤ)) =
        if α = δ then c else 0 := by
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, eq_comm]
    split_ifs <;> simp
  have hbz (a b : ℕ) : (bideg a b = 0) ↔ a = 0 ∧ b = 0 := by
    rw [← bideg_zero_zero, bideg_eq_iff]
  have hzb (a b : ℕ) : (0 = bideg a b) ↔ a = 0 ∧ b = 0 :=
    eq_comm.trans (hbz a b)
  have hQ_coeff (α : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff α Q =
        if α = bideg 0 0 then 1
        else if α = bideg 1 0 then 2
        else if α = bideg 2 0 then 4
        else 0 := by
    dsimp [Q]
    rw [hu2]
    simp only [map_add, MvPowerSeries.coeff_one]
    change (if α = 0 then (1 : ℤ) else 0) +
        MvPowerSeries.coeff α (MvPowerSeries.C 2 * MvPowerSeries.monomial (bideg 1 0) 1) +
        MvPowerSeries.coeff α (MvPowerSeries.C 4 * MvPowerSeries.monomial (bideg 2 0) 1) = _
    rw [hcm 2 (bideg 1 0), hcm 4 (bideg 2 0)]
    by_cases h0 : α = bideg 0 0
    · subst h0; simp [hzb]
    · by_cases h1 : α = bideg 1 0
      · subst h1; simp [hbz]
      · by_cases h2' : α = bideg 2 0
        · subst h2'; simp [hbz]
        · have h0' : α ≠ 0 := fun h ↦ h0 (h.trans bideg_zero_zero.symm)
          simp [h0', h1, h2']
  have hP_coeff (α : Fin 2 →₀ ℕ) :
      MvPowerSeries.coeff α P =
        if α = bideg 0 0 then 1
        else if α = bideg 1 0 then 4
        else if α = bideg 2 0 then 4
        else 0 := by
    dsimp [P]
    rw [hu2]
    simp only [map_add, MvPowerSeries.coeff_one]
    change (if α = 0 then (1 : ℤ) else 0) +
        MvPowerSeries.coeff α (MvPowerSeries.C 4 * MvPowerSeries.monomial (bideg 1 0) 1) +
        MvPowerSeries.coeff α (MvPowerSeries.C 4 * MvPowerSeries.monomial (bideg 2 0) 1) = _
    rw [hcm 4 (bideg 1 0), hcm 4 (bideg 2 0)]
    by_cases h0 : α = bideg 0 0
    · subst h0; simp [hzb]
    · by_cases h1 : α = bideg 1 0
      · subst h1; simp [hbz]
      · by_cases h2' : α = bideg 2 0
        · subst h2'; simp [hbz]
        · have h0' : α ≠ 0 := fun h ↦ h0 (h.trans bideg_zero_zero.symm)
          simp [h0', h1, h2']
  have hposQ : posPrefix Q = Q := by
    rw [posPrefix_eq_self_iff]
    refine ⟨fun α ↦ ?_, fun α β hβα hβ ↦ ?_⟩
    · rw [hQ_coeff]; split_ifs <;> decide
    · rw [hQ_coeff] at hβ ⊢
      have hαeq : α = bideg (α 0) (α 1) := eq_bideg α
      have hβeq : β = bideg (β 0) (β 1) := eq_bideg β
      rw [hβeq] at hβ
      rw [hαeq]
      have hle0 : β 0 ≤ α 0 := hβα 0
      have hle1 : β 1 ≤ α 1 := hβα 1
      split_ifs at hβ with h0 h1 h2
      · simp at hβ
      · simp at hβ
      · simp at hβ
      · have hb0' : ¬ (β 0 = 0 ∧ β 1 = 0) := fun ⟨ha, hb⟩ ↦ h0 (by simp [ha, hb])
        have hb1' : ¬ (β 0 = 1 ∧ β 1 = 0) := fun ⟨ha, hb⟩ ↦ h1 (by simp [ha, hb])
        have hb2' : ¬ (β 0 = 2 ∧ β 1 = 0) := fun ⟨ha, hb⟩ ↦ h2 (by simp [ha, hb])
        split_ifs with ha0 ha1 ha2
        · exfalso; rw [bideg_eq_iff] at ha0; omega
        · exfalso; rw [bideg_eq_iff] at ha1; omega
        · exfalso; rw [bideg_eq_iff] at ha2; omega
        · rfl
  refine ⟨hposQ, ?_, posPrefix_one_sub_monomial_mul_posPrefix (bideg 1 0) Q, ?_⟩
  · rw [hposQ, termwiseLE_iff]
    intro α
    rw [hQ_coeff, hP_coeff]
    split_ifs <;> decide
  · intro hle
    rw [hposQ, termwiseLE_iff] at hle
    have h20 := hle (bideg 2 0)
    have hQ20 : MvPowerSeries.coeff (bideg 2 0) (posPrefix ((1 - u) * Q)) = 2 := by
      have hsupp : bideg 2 0 ∈ posPrefixSupport ((1 - u) * Q) := by
        rw [mem_posPrefixSupport_iff]
        intro β hβ
        rw [eq_bideg β] at hβ ⊢
        obtain ⟨h0, h1⟩ := (bideg_le_iff (β 0) (β 1) 2 0).1 hβ
        have hβ1 : β 1 = 0 := Nat.eq_zero_of_le_zero h1
        rw [hβ1, sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul]
        interval_cases hβ0 : β 0
        · simp [hQ_coeff, hbz]
        · have hle1 : bideg 1 0 ≤ bideg 1 0 := le_rfl
          simp [hQ_coeff, hbz]
        · have hle2 : bideg 1 0 ≤ bideg 2 0 := (bideg_le_iff 1 0 2 0).2 (by decide)
          simp [hle2, hQ_coeff, hbz]
      rw [coeff_posPrefix_of_mem hsupp, sub_mul, one_mul, map_sub,
        MvPowerSeries.coeff_monomial_mul]
      have hle2 : bideg 1 0 ≤ bideg 2 0 := (bideg_le_iff 1 0 2 0).2 (by decide)
      simp [hle2, hQ_coeff, hbz]
    have hP20 : MvPowerSeries.coeff (bideg 2 0) (posPrefix ((1 - u) * P)) = 0 := by
      apply coeff_posPrefix_of_notMem
      intro hmem
      rw [mem_posPrefixSupport_iff] at hmem
      have h2 := hmem (bideg 2 0) le_rfl
      rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul] at h2
      have hle2 : bideg 1 0 ≤ bideg 2 0 := (bideg_le_iff 1 0 2 0).2 (by decide)
      simp [hle2, hP_coeff, hbz] at h2
    rw [hQ20, hP20] at h20
    omega

/-- **Theorem 5 erratum (bigraded coordinate-ring counterexample)**: over ANY field `k`, taking
`f = x₀ y₀ ∈ k[x₀, x₁, y₀, y₁]_{1, 1}` and `Q(a, b) = if a = 1 ∧ b = 1 then 2 else (a+1)(b+1)`,
we have `[Q]_+ = Q ≤_term H_{k[x₀,x₁,y₀,y₁]}`, yet `[(1 - uv) Q]_+` exceeds `H_{S/(f)}` at
bidegree `(2, 2)` (`7 > 5`). -/
theorem erratum_theorem_five_bigraded_counterexample (k : Type*) [Field k] :
    let f : MvPolynomial (Fin 2 ⊕ Fin 2) k :=
      MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0)
    let Q : MvPowerSeries (Fin 2) ℤ := fun α ↦
      if α 0 = 1 ∧ α 1 = 1 then 2 else ((α 0 + 1 : ℤ) * (α 1 + 1))
    posPrefix Q = Q ∧
    TermwiseLE (posPrefix Q)
      (multiHilbertSeries k (weightedHomogeneousSubmodule k p1p1Weights)) ∧
    ¬ TermwiseLE (posPrefix ((1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) * Q))
      (multiHilbertSeries k
        (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) (Ideal.span {f}))) := by
  intro f Q
  have hQ_coeff (α : Fin 2 →₀ ℕ) : MvPowerSeries.coeff α Q =
      if α 0 = 1 ∧ α 1 = 1 then 2 else ((α 0 + 1 : ℤ) * (α 1 + 1)) :=
    MvPowerSeries.coeff_apply Q α
  have hQ_pos (α : Fin 2 →₀ ℕ) : 0 < MvPowerSeries.coeff α Q := by
    rw [hQ_coeff]
    split_ifs <;> positivity
  have hposQ : posPrefix Q = Q := by
    ext α
    exact coeff_posPrefix_of_mem ((mem_posPrefixSupport_iff _ _).2 fun β _ ↦ hQ_pos β)
  refine ⟨hposQ, ?_, ?_⟩
  · rw [hposQ, termwiseLE_iff]
    intro α
    rw [eq_bideg α, coeff_multiHilbertSeries_p1p1, hQ_coeff]
    simp only [bideg_apply_zero, bideg_apply_one]
    split_ifs with h
    · rw [h.1, h.2]; decide
    · exact le_rfl
  · intro hle
    rw [termwiseLE_iff] at hle
    have h22 := hle (bideg 2 2)
    have hsupp : bideg 2 2 ∈
        posPrefixSupport ((1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) * Q) := by
      rw [mem_posPrefixSupport_iff]
      intro β hβ
      rw [eq_bideg β] at hβ ⊢
      obtain ⟨h0, h1⟩ := (bideg_le_iff (β 0) (β 1) 2 2).1 hβ
      rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul]
      split_ifs with h11
      · obtain ⟨ha, hb⟩ := (bideg_le_iff 1 1 (β 0) (β 1)).1 h11
        interval_cases hβ0 : β 0 <;> interval_cases hβ1 : β 1 <;>
          try omega
        · simp [hQ_coeff, ← bideg_zero_zero]
        · simp [hQ_coeff]
        · simp [hQ_coeff]
        · simp [hQ_coeff]
      · simp only [sub_zero]
        exact hQ_pos (bideg (β 0) (β 1))
    have hLHS : MvPowerSeries.coeff (bideg 2 2)
        (posPrefix ((1 - MvPowerSeries.monomial (bideg 1 1) (1 : ℤ)) * Q)) = 7 := by
      rw [coeff_posPrefix_of_mem hsupp, sub_mul, one_mul, map_sub,
        MvPowerSeries.coeff_monomial_mul]
      have h11 : bideg 1 1 ≤ bideg 2 2 := (bideg_le_iff 1 1 2 2).2 (by decide)
      simp [h11, hQ_coeff]
    have hRHS : MvPowerSeries.coeff (bideg 2 2)
        (multiHilbertSeries k
          (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) (Ideal.span {f}))) = 5 := by
      rw [coeff_multiHilbertSeries, finrank_p1p1_quotient_x0y0_two_two]
      rfl
    rw [hLHS, hRHS] at h22
    omega

/-- **Theorem 5 (unconditional minimal-discrepancy repair)**: for EVERY tuple `f` of bihomogeneous
forms of bidegrees `d`, the Fröberg series satisfies `p1p1FrobergSeries k d ⪯_min H_{S / (f)}`,
i.e. at any minimal bidegree of disagreement, `p1p1FrobergSeries` is strictly smaller. -/
theorem theorem_five_minDiscrepancy_repair (k : Type*) [Field k] {r : ℕ}
    (d : Fin r → (Fin 2 →₀ ℕ)) (f : WeightedFormTuple k p1p1Weights d) :
    MinDiscrepancyLE (p1p1FrobergSeries k d) (hilbertSeriesOfTuple k p1p1Weights d f) := by
  classical
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k p1p1Weights) :=
    MvPolynomial.weightedGradedAlgebra k p1p1Weights
  have _ : ∀ α, Module.Finite k (weightedHomogeneousSubmodule k p1p1Weights α) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero p1p1Weights_ne_zero
  change MinDiscrepancyLE (frobergSeries k p1p1Weights d) (hilbertSeriesOfTuple k p1p1Weights d f)
  rw [hilbertSeriesOfTuple_def, idealOfTuple_def, frobergSeries_def]
  exact minDiscrepancyLE_posPrefix_quotient_span_range
    (weightedHomogeneousSubmodule k p1p1Weights) fun l ↦ (f l).2

/-- **Theorem 5 (conditional termwise lower bound)**: whenever the generic Hilbert series equals
`p1p1FrobergSeries k d`, every tuple `f` of bidegrees `d` satisfies
`p1p1FrobergSeries k d ≤_term hilbertSeriesOfTuple k p1p1Weights d f`. -/
theorem theorem_five_of_generic_eq (k : Type*) [Field k] [Infinite k] {r : ℕ}
    (d : Fin r → (Fin 2 →₀ ℕ)) (heq : p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d)
    (f : WeightedFormTuple k p1p1Weights d) :
    TermwiseLE (p1p1FrobergSeries k d) (hilbertSeriesOfTuple k p1p1Weights d f) :=
  frobergSeries_termwiseLE_of_genericHilbertSeries_eq p1p1Weights_ne_zero heq f

/-- **Theorem 5 under Conjecture 6**: assuming `P1P1FrobergConjecture`, every tuple `f` of
bidegrees `d` satisfies `p1p1FrobergSeries k d ≤_term hilbertSeriesOfTuple k p1p1Weights d f`. -/
theorem theorem_five_of_conjecture_six.{u} (hconj : P1P1FrobergConjecture.{u})
    (k : Type u) [Field k] [Infinite k] {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ))
    (f : WeightedFormTuple k p1p1Weights d) :
    TermwiseLE (p1p1FrobergSeries k d) (hilbertSeriesOfTuple k p1p1Weights d f) := by
  rw [p1p1FrobergConjecture_def] at hconj
  exact theorem_five_of_generic_eq k d (hconj k r d) f

end TheoremFiveErratumAndRepairs

/-! ### 5. Single-example criterion, Conjecture 6, and Open Question 3 -/

section SingleWitnessAndQuestionThree

/-- **Single-example criterion**: to verify Conjecture 6 for fixed bidegrees `d`, it suffices to
exhibit a single tuple `f₀` whose Hilbert series is termwise bounded above by
`p1p1FrobergSeries k d`; this forces generic equality and the termwise lower bound for all
tuples. -/
theorem single_witness_criterion (k : Type*) [Field k] [Infinite k] {r : ℕ}
    (d : Fin r → (Fin 2 →₀ ℕ)) (f₀ : WeightedFormTuple k p1p1Weights d)
    (hf₀ : TermwiseLE (hilbertSeriesOfTuple k p1p1Weights d f₀) (p1p1FrobergSeries k d)) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d ∧
    ∀ f : WeightedFormTuple k p1p1Weights d,
      TermwiseLE (p1p1FrobergSeries k d) (hilbertSeriesOfTuple k p1p1Weights d f) := by
  have heq := genericHilbertSeries_eq_frobergSeries_of_exists_termwiseLE
    p1p1Weights_ne_zero f₀ hf₀
  exact ⟨heq, fun f ↦ frobergSeries_termwiseLE_of_genericHilbertSeries_eq
    p1p1Weights_ne_zero heq f⟩

/-- Unfolding equivalence for **Conjecture 6** on $\mathbb{P}^1 \times \mathbb{P}^1$. -/
theorem conjecture_six_def.{u} :
    P1P1FrobergConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [Infinite k] (r : ℕ) (d : Fin r → (Fin 2 →₀ ℕ)),
        p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d :=
  p1p1FrobergConjecture_def

private theorem isWeaklyRegular_powerLinear_le_two {k : Type*} [Field k] {r : ℕ}
    (hr : r ≤ 2) (d e : Fin r → ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k)
      (List.ofFn fun l : Fin r ↦
        (MvPolynomial.X (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩) :
          MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ d l *
        (MvPolynomial.X (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩) :
          MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ e l) := by
  classical
  constructor
  intro j hj
  have hj' : j < r := by simpa using hj
  rw [Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_ofFn]
  let seq : Fin r → MvPolynomial (Fin 2 ⊕ Fin 2) k := fun l ↦
    MvPolynomial.X (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩) ^ d l *
      MvPolynomial.X (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩) ^ e l
  set I := Ideal.ofList ((List.ofFn seq).take j)
  let xj : Fin 2 ⊕ Fin 2 := Sum.inl ⟨j, lt_of_lt_of_le hj' hr⟩
  let yj : Fin 2 ⊕ Fin 2 := Sum.inr ⟨j, lt_of_lt_of_le hj' hr⟩
  have hI_mon : ∀ q : MvPolynomial (Fin 2 ⊕ Fin 2) k, q ∈ I ↔
      ∀ m ∈ q.support, ∃ i : Fin r, i.1 < j ∧
        d i ≤ m (Sum.inl ⟨i.1, lt_of_lt_of_le i.2 hr⟩) ∧
        e i ≤ m (Sum.inr ⟨i.1, lt_of_lt_of_le i.2 hr⟩) := by
    let expOf (l : Fin r) : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
      Finsupp.single (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩) (d l) +
        Finsupp.single (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩) (e l)
    have hseq_eq (l : Fin r) : seq l = MvPolynomial.monomial (expOf l) (1 : k) := by
      simp only [seq, expOf, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one]
    let S : Set ((Fin 2 ⊕ Fin 2) →₀ ℕ) := {s | ∃ i : Fin r, i.1 < j ∧ s = expOf i}
    have hset : I = Ideal.span ((fun s ↦ MvPolynomial.monomial s (1 : k)) '' S) := by
      rw [show I = Ideal.span {x | x ∈ (List.ofFn seq).take j} from rfl]
      congr 1
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_image, S]
      constructor
      · intro hq
        rw [List.mem_iff_getElem] at hq
        obtain ⟨idx, hidx, rfl⟩ := hq
        have hidx_j : idx < j := lt_of_lt_of_le hidx (by simp)
        have hidx_r : idx < r := lt_trans hidx_j hj'
        refine ⟨expOf ⟨idx, hidx_r⟩, ⟨⟨idx, hidx_r⟩, hidx_j, rfl⟩, ?_⟩
        rw [List.getElem_take, List.getElem_ofFn, hseq_eq]
      · rintro ⟨_, ⟨i, hij, rfl⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨i.1, by simp [hij, i.2], ?_⟩
        rw [List.getElem_take, List.getElem_ofFn, hseq_eq]
    intro q
    rw [hset, MvPolynomial.mem_ideal_span_monomial_image]
    constructor
    · intro hq m hm
      obtain ⟨_, ⟨i, hij, rfl⟩, hle⟩ := hq m hm
      refine ⟨i, hij, ?_, ?_⟩
      · simpa [expOf] using hle (Sum.inl ⟨i.1, lt_of_lt_of_le i.2 hr⟩)
      · simpa [expOf] using hle (Sum.inr ⟨i.1, lt_of_lt_of_le i.2 hr⟩)
    · intro hq m hm
      obtain ⟨i, hij, hle1, hle2⟩ := hq m hm
      refine ⟨expOf i, ⟨i, hij, rfl⟩, fun v ↦ ?_⟩
      by_cases hv1 : v = Sum.inl ⟨i.1, lt_of_lt_of_le i.2 hr⟩
      · subst hv1; simpa [expOf] using hle1
      · by_cases hv2 : v = Sum.inr ⟨i.1, lt_of_lt_of_le i.2 hr⟩
        · subst hv2; simpa [expOf] using hle2
        · simp only [expOf, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hv1,
            Finsupp.single_eq_of_ne hv2, add_zero]
          exact Nat.zero_le _
  have hvar (z : Fin 2 ⊕ Fin 2)
      (hz : ∀ i : Fin r, i.1 < j →
        Sum.inl ⟨i.1, lt_of_lt_of_le i.2 hr⟩ ≠ z ∧
        Sum.inr ⟨i.1, lt_of_lt_of_le i.2 hr⟩ ≠ z) :
      IsSMulRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I)
        (MvPolynomial.X z : MvPolynomial (Fin 2 ⊕ Fin 2) k) := by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro p hp
    rw [hI_mon] at hp ⊢
    intro m hm
    have hmul_mem : m + Finsupp.single z 1 ∈
        ((MvPolynomial.X z : MvPolynomial (Fin 2 ⊕ Fin 2) k) • p).support := by
      rw [smul_eq_mul, MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X']
      have hne0 : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      have hcond : z ∈ (m + Finsupp.single z 1).support := by
        simp [Finsupp.mem_support_iff]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), add_tsub_cancel_right]
      exact hne0
    obtain ⟨i, hij, hle1, hle2⟩ := hp _ hmul_mem
    obtain ⟨hne1, hne2⟩ := hz i hij
    refine ⟨i, hij, ?_, ?_⟩
    · simpa [Finsupp.single_eq_of_ne hne1] using hle1
    · simpa [Finsupp.single_eq_of_ne hne2] using hle2
  have hX : IsSMulRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I)
      (MvPolynomial.X xj : MvPolynomial (Fin 2 ⊕ Fin 2) k) := by
    refine hvar xj fun i hij ↦ ⟨?_, ?_⟩
    · intro h
      have hval : i.1 = j := congrArg (fun x : Fin 2 ↦ x.1) (Sum.inl.inj h)
      omega
    · exact Sum.inr_ne_inl
  have hY : IsSMulRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k ⧸ I)
      (MvPolynomial.X yj : MvPolynomial (Fin 2 ⊕ Fin 2) k) := by
    refine hvar yj fun i hij ↦ ⟨?_, ?_⟩
    · exact Sum.inl_ne_inr
    · intro h
      have hval : i.1 = j := congrArg (fun x : Fin 2 ↦ x.1) (Sum.inr.inj h)
      omega
  exact (hX.pow (d ⟨j, hj'⟩)).mul (hY.pow (e ⟨j, hj'⟩))

/-- **Open Question 3 (partial positive case `r ≤ 2`)**: for `r ≤ 2` and any exponents `d, e`,
over ANY field `k` there exists a pair of linear-form tuples `(f, g)` such that
`k[x₀, x₁, y₀, y₁] ⧸ (f₀^{d₀} g₀^{e₀}, …, f_{r-1}^{d_{r-1}} g_{r-1}^{e_{r-1}})` has the
Fröberg Hilbert series. -/
theorem question_three_powerLinearFormTuple_le_two (k : Type*) [Field k] {r : ℕ}
    (hr : r ≤ 2) (d e : Fin r → ℕ) :
    ∃ fg : WeightedFormTuple k p1p1Weights (fun (_ : Fin r) ↦ bideg 1 0) ×
        WeightedFormTuple k p1p1Weights (fun (_ : Fin r) ↦ bideg 0 1),
      hilbertSeriesOfTuple k p1p1Weights (fun l ↦ bideg (d l) (e l))
          (powerLinearFormTuple d e fg) =
        p1p1FrobergSeries k (fun l ↦ bideg (d l) (e l)) := by
  classical
  let f1 : WeightedFormTuple k p1p1Weights (fun (_ : Fin r) ↦ bideg 1 0) := fun l ↦
    ⟨MvPolynomial.X (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩), by
      rw [show bideg 1 0 = p1p1Weights (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩) by
        simp [bideg_def]]
      exact isWeightedHomogeneous_X k p1p1Weights _⟩
  let g1 : WeightedFormTuple k p1p1Weights (fun (_ : Fin r) ↦ bideg 0 1) := fun l ↦
    ⟨MvPolynomial.X (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩), by
      rw [show bideg 0 1 = p1p1Weights (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩) by
        simp [bideg_def]]
      exact isWeightedHomogeneous_X k p1p1Weights _⟩
  refine ⟨(f1, g1), ?_⟩
  let f₀ := powerLinearFormTuple d e (f1, g1)
  let d' : Fin r → (Fin 2 →₀ ℕ) := fun l ↦ bideg (d l) (e l)
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k p1p1Weights) :=
    MvPolynomial.weightedGradedAlgebra k p1p1Weights
  have _ : ∀ α, Module.Finite k (weightedHomogeneousSubmodule k p1p1Weights α) :=
    moduleFinite_weightedHomogeneousSubmodule_of_ne_zero p1p1Weights_ne_zero
  let fs : List (MvPolynomial (Fin 2 ⊕ Fin 2) k × (Fin 2 →₀ ℕ)) :=
    List.ofFn fun l ↦ ((f₀ l : MvPolynomial (Fin 2 ⊕ Fin 2) k), d' l)
  have hfst : fs.map Prod.fst = List.ofFn fun l ↦ (f₀ l : MvPolynomial (Fin 2 ⊕ Fin 2) k) := by
    rw [List.map_ofFn]; rfl
  have hf₀_val : (fun l : Fin r ↦ (f₀ l : MvPolynomial (Fin 2 ⊕ Fin 2) k)) =
      fun l ↦ (MvPolynomial.X (Sum.inl ⟨l.1, lt_of_lt_of_le l.2 hr⟩) :
          MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ d l *
        (MvPolynomial.X (Sum.inr ⟨l.1, lt_of_lt_of_le l.2 hr⟩) :
          MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ e l :=
    rfl
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2 ⊕ Fin 2) k)
      (fs.map Prod.fst) := by
    rw [hfst, hf₀_val]
    exact isWeaklyRegular_powerLinear_le_two hr d e
  have hI : Ideal.ofList (fs.map Prod.fst) = idealOfTuple f₀ := by
    rw [Ideal.ofList, idealOfTuple_def]
    congr 1; ext p; simp [fs, Set.mem_range]
  have hprod :
      (fs.map fun p ↦ (1 - MvPowerSeries.monomial p.2 (1 : ℤ) : MvPowerSeries (Fin 2) ℤ)).prod =
      ∏ l : Fin r, (1 - MvPowerSeries.monomial (d' l) (1 : ℤ) : MvPowerSeries (Fin 2) ℤ) := by
    rw [List.map_ofFn, Function.comp_def, Fin.prod_ofFn]
  have hser := multiHilbertSeries_quotient_of_isWeaklyRegular
    (weightedHomogeneousSubmodule k p1p1Weights) fs
    (fun p hp ↦ by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp; exact (f₀ l).2) hreg
  rw [hI, hprod] at hser
  have hup : posPrefix (hilbertSeriesOfTuple k p1p1Weights d' f₀) =
      hilbertSeriesOfTuple k p1p1Weights d' f₀ := by
    rw [posPrefix_eq_self_iff]
    refine ⟨fun α ↦ ?_, fun α β hβα hβ ↦ ?_⟩
    · rw [hilbertSeriesOfTuple_def]
      exact coeff_multiHilbertSeries_nonneg k _ α
    · rw [hilbertSeriesOfTuple_def, coeff_multiHilbertSeries] at hβ ⊢
      have hfinβ : Module.Finite k
          (quotientPiece (weightedHomogeneousSubmodule k p1p1Weights) (idealOfTuple f₀) β) :=
        inferInstance
      have hbotβ : quotientPiece (weightedHomogeneousSubmodule k p1p1Weights)
          (idealOfTuple f₀) β = ⊥ :=
        Submodule.finrank_eq_zero.1 (Int.ofNat_eq_zero.1 hβ)
      have hbotα := quotientPiece_eq_bot_of_le_of_weights_single p1p1Weights_single hbotβ hβα
      rw [hbotα, finrank_bot]
      rfl
  change hilbertSeriesOfTuple k p1p1Weights d' f₀ = frobergSeries k p1p1Weights d'
  rw [frobergSeries_def, ← hser, ← hilbertSeriesOfTuple_def, hup]

/-- **Conjecture 6 for `r ≤ 2`**: over any infinite field `k`, at most two generic forms of any
bidegrees `d` on $\mathbb{P}^1 \times \mathbb{P}^1$ realize the Fröberg Hilbert series. -/
theorem conjecture_six_of_le_two (k : Type*) [Field k] [Infinite k] {r : ℕ} (hr : r ≤ 2)
    (d : Fin r → (Fin 2 →₀ ℕ)) :
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := by
  obtain ⟨fg, hfg⟩ :=
    question_three_powerLinearFormTuple_le_two k hr (fun l ↦ d l 0) (fun l ↦ d l 1)
  have hd : (fun l ↦ bideg (d l 0) (d l 1)) = d := funext fun l ↦ (eq_bideg (d l)).symm
  let f₀ : WeightedFormTuple k p1p1Weights d := fun l ↦
    ⟨(powerLinearFormTuple (fun l ↦ d l 0) (fun l ↦ d l 1) fg l : MvPolynomial (Fin 2 ⊕ Fin 2) k),
      by
        rw [eq_bideg (d l)]
        exact (powerLinearFormTuple (fun l ↦ d l 0) (fun l ↦ d l 1) fg l).2⟩
  have hser : hilbertSeriesOfTuple k p1p1Weights d f₀ = p1p1FrobergSeries k d := by
    have hideal : idealOfTuple f₀ =
        idealOfTuple (powerLinearFormTuple (fun l ↦ d l 0) (fun l ↦ d l 1) fg) := by
      rw [idealOfTuple_def, idealOfTuple_def]
    have h1 : hilbertSeriesOfTuple k p1p1Weights d f₀ =
        hilbertSeriesOfTuple k p1p1Weights (fun l ↦ bideg (d l 0) (d l 1))
          (powerLinearFormTuple (fun l ↦ d l 0) (fun l ↦ d l 1) fg) := by
      rw [hilbertSeriesOfTuple_def, hilbertSeriesOfTuple_def, hideal]
    rw [h1, hfg, hd]
  exact genericHilbertSeries_eq_frobergSeries_of_exists_termwiseLE p1p1Weights_ne_zero f₀
    (hser ▸ TermwiseLE.refl _)

end SingleWitnessAndQuestionThree

end Papers.arxiv_2102_11516

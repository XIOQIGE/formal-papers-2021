module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren,
   "Additive and multiplicative Sidon sets", arXiv:2103.13066 (v1),
   https://arxiv.org/abs/2103.13066. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Finset.Powerset

import PaperLib.Combinatorics.Additive.SidonDensityPillar
import Mathlib.Algebra.Order.Chebyshev

/-!
# Probabilistic Sidon Subset Bounds and Non-Trivial Energy Decomposition

This module formalizes the Komlós–Sulyok–Szemerédi recalls (`\eqref{KSS}`, `\eqref{KSS*}`),
Lemma 3.1, its zero-free and unrestricted multiplicative analogues, and
the additive and multiplicative `\eqref{combo}` bounds in Section 3.1 of Oliver Roche-Newton and
Audie Warren, *"Additive and multiplicative Sidon sets"* (`arXiv:2103.13066v1`), together with the
Bernoulli `p`-random subset moment/variance API and non-trivial quadruple decompositions reused
in Section 3.2. All energy-to-Sidon bounds hold under standard Lean axioms; the KSS recalls and
combined bounds use `Real.komlos_sulyok_szemeredi_addSidon` (and its multiplicative corollary
`Real.exists_const_mul_rpow_half_le_maxMulSidonCard`).

## Main declarations

* `Papers.arxiv_2103_13066.bernoulliWeight`,
  `Papers.arxiv_2103_13066.sum_powerset_bernoulliWeight_ite_subset`,
  `Papers.arxiv_2103_13066.sum_powerset_card_mul_bernoulliWeight`,
  `Papers.arxiv_2103_13066.sum_powerset_sq_sub_mean_mul_bernoulliWeight`: Bernoulli `p`-random
  subset weights, survival probabilities, first moment, and variance.
* `Papers.arxiv_2103_13066.quadSupport`,
  `Papers.arxiv_2103_13066.nonTrivialAddQuadruples`,
  `Papers.arxiv_2103_13066.nonTrivialMulQuadruples`,
  `Papers.arxiv_2103_13066.nonTrivialAddQuadruples_witness`,
  `Papers.arxiv_2103_13066.nonTrivialMulQuadruples_witness`,
  `addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples`,
  `mulEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialMulQuadruples`:
  non-trivial ordered quadruples, concrete witnesses, and exact `2 * #A ^ 2 - #A` energy
  decompositions.
* `Papers.arxiv_2103_13066.maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy`,
  `Papers.arxiv_2103_13066.rpow_four_thirds_le_maxAddSidonCard_mul_addEnergy_rpow`,
  `Papers.arxiv_2103_13066.maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy_of_notMem_zero`,
  `Papers.arxiv_2103_13066.maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy`: probabilistic
  additive and multiplicative Sidon lower bounds via energy.
* `Papers.arxiv_2103_13066.komlos_sulyok_szemeredi_addSidon`,
  `Papers.arxiv_2103_13066.exists_const_mul_rpow_half_le_maxMulSidonCard`,
  `Papers.arxiv_2103_13066.exists_const_max_rpow_energy_rpow_half_le_maxAddSidonCard`,
  `Papers.arxiv_2103_13066.rpow_half_le_rpow_four_thirds_div_addEnergy_iff`,
  `Papers.arxiv_2103_13066.exists_const_max_rpow_mulEnergy_rpow_half_le_maxMulSidonCard`,
  `Papers.arxiv_2103_13066.rpow_half_le_rpow_four_thirds_div_mulEnergy_iff`:
  Komlós–Sulyok–Szemerédi Sidon density recalls (`\eqref{KSS}`, `\eqref{KSS*}`), additive and
  multiplicative combined Sidon lower bounds (`\eqref{combo}`), and `|A|^{5/2}` crossover
  equivalences.

## Source correspondence

* Section 1, Komlós–Sulyok–Szemerédi Sidon density bounds (`\eqref{KSS}`, `\eqref{KSS*}`,
  lines 286, 296): `komlos_sulyok_szemeredi_addSidon`,
  `exists_const_mul_rpow_half_le_maxMulSidonCard`.
* Section 3.1, Lemma 3.1 (`\label{lem:random}`, lines 387–391):
  `maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy`,
  `rpow_four_thirds_le_maxAddSidonCard_mul_addEnergy_rpow`.
* Section 3.1, multiplicative analogue (line 393):
  `maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy_of_notMem_zero`,
  `rpow_four_thirds_le_maxMulSidonCard_mul_mulEnergy_rpow`,
  `maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy`.
* Section 3.1, `\eqref{combo}`, multiplicative analogue, and `|A|^{5/2}` crossover (lines 393–396):
  `exists_const_max_rpow_energy_rpow_half_le_maxAddSidonCard`,
  `rpow_half_le_rpow_four_thirds_div_addEnergy_iff`,
  `exists_const_max_rpow_mulEnergy_rpow_half_le_maxMulSidonCard`,
  `rpow_half_le_rpow_four_thirds_div_mulEnergy_iff`.
* Section 3.2, non-trivial quadruple count `E_+^0`, `E_*^0` (lines 481–488):
  `nonTrivialAddQuadruples`, `nonTrivialMulQuadruples`,
  `nonTrivialAddQuadruples_witness`, `nonTrivialMulQuadruples_witness`,
  `addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples`,
  `mulEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialMulQuadruples`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2) regarding the exact trivial-quadruple count
`2 * #A ^ 2 - #A` established by
`addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples`.
-/

public section

namespace Papers.arxiv_2103_13066

open Finset
open scoped Pointwise Combinatorics.Additive

variable {α : Type*}

/-! ### 1. Finite Bernoulli `p`-Random Subset API on `A.powerset` -/

/-- Bernoulli `p`-random subset weight `p ^ #B * (1 - p) ^ #(A \ B)` on `B ⊆ A`. -/
def bernoulliWeight [DecidableEq α] (A B : Finset α) (p : ℝ) : ℝ := p ^ #B * (1 - p) ^ #(A \ B)

/-- Unapplied definitional equality for `bernoulliWeight`. -/
theorem bernoulliWeight_def [DecidableEq α] :
    bernoulliWeight (α := α) = fun A B p ↦ p ^ #B * (1 - p) ^ #(A \ B) := by rfl

/-- Applied evaluation rule for `bernoulliWeight`. -/
@[simp] theorem bernoulliWeight_apply [DecidableEq α] (A B : Finset α) (p : ℝ) :
    bernoulliWeight A B p = p ^ #B * (1 - p) ^ #(A \ B) := by rfl

/-- Nonnegativity of `bernoulliWeight A B p` when `0 ≤ p ≤ 1`. -/
theorem bernoulliWeight_nonneg [DecidableEq α] {A B : Finset α} {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) : 0 ≤ bernoulliWeight A B p :=
  mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

/-- Survival probability of a fixed subset `S ⊆ A` in a `p`-random subset of `A`. -/
theorem sum_powerset_bernoulliWeight_ite_subset [DecidableEq α] {A S : Finset α} (hSA : S ⊆ A)
    (p : ℝ) : ∑ B ∈ A.powerset, (if S ⊆ B then bernoulliWeight A B p else 0) = p ^ #S := by
  have hlhs : ∏ i ∈ A, (p + if i ∈ S then (0 : ℝ) else 1 - p) = p ^ #S := by
    rw [prod_congr rfl fun i _ ↦ (by split_ifs <;> ring : _ = if i ∈ S then p else 1),
      ← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hSA, prod_const]
  rw [← hlhs, prod_add (fun _ ↦ p) (fun i ↦ if i ∈ S then (0 : ℝ) else 1 - p) A]
  refine sum_congr rfl fun B _ ↦ ?_; rw [prod_const]; split_ifs with hSB
  · rw [bernoulliWeight_apply, prod_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun hjS ↦ ((mem_sdiff.mp hj).2 (hSB hjS)).elim, prod_const]
  · obtain ⟨x, hxS, hxB⟩ := not_subset.mp hSB
    have hz : ∏ j ∈ A \ B, (if j ∈ S then (0 : ℝ) else 1 - p) = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨hSA hxS, hxB⟩) (ite_eq_left_iff.mpr fun h ↦ (h hxS).elim)
    rw [hz, mul_zero]

/-- Total probability identity: `bernoulliWeight A B p` sums to `1` over `B ∈ A.powerset`. -/
theorem sum_powerset_bernoulliWeight [DecidableEq α] (A : Finset α) (p : ℝ) :
    ∑ B ∈ A.powerset, bernoulliWeight A B p = 1 := by
  simpa using sum_powerset_bernoulliWeight_ite_subset (empty_subset A) p

private lemma card_eq_sum_mem_of_mem_powerset [DecidableEq α] {A B : Finset α}
    (hB : B ∈ A.powerset) : (#B : ℝ) = ∑ x ∈ A, (if x ∈ B then (1 : ℝ) else 0) := by
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hB)]

/-- First moment `∑ B ∈ A.powerset, #B * bernoulliWeight A B p = p * #A`. -/
theorem sum_powerset_card_mul_bernoulliWeight [DecidableEq α] (A : Finset α) (p : ℝ) :
    ∑ B ∈ A.powerset, (#B : ℝ) * bernoulliWeight A B p = p * (#A : ℝ) := by
  calc
    _ = ∑ B ∈ A.powerset, ∑ x ∈ A, (if {x} ⊆ B then bernoulliWeight A B p else 0) :=
      sum_congr rfl fun B hB ↦ by
        rw [card_eq_sum_mem_of_mem_powerset hB, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by simp only [singleton_subset_iff]; split_ifs <;> ring
    _ = ∑ x ∈ A, p ^ #({x} : Finset α) := sum_comm.trans (sum_congr rfl fun x hx ↦
        sum_powerset_bernoulliWeight_ite_subset (singleton_subset_iff.mpr hx) p)
    _ = p * (#A : ℝ) := by simp [mul_comm]

/-- Variance `∑ B ∈ A.powerset, (#B - p * #A) ^ 2 * bernoulliWeight A B p = p * (1 - p) * #A`. -/
theorem sum_powerset_sq_sub_mean_mul_bernoulliWeight [DecidableEq α] (A : Finset α) (p : ℝ) :
    ∑ B ∈ A.powerset, ((#B : ℝ) - p * (#A : ℝ)) ^ 2 * bernoulliWeight A B p =
      p * (1 - p) * (#A : ℝ) := by
  have hsq : ∑ B ∈ A.powerset, (#B : ℝ) ^ 2 * bernoulliWeight A B p =
      p * (#A : ℝ) + p ^ 2 * (#A : ℝ) * ((#A : ℝ) - 1) := by
    have hterm : ∀ B ∈ A.powerset, (#B : ℝ) ^ 2 * bernoulliWeight A B p =
        ∑ x ∈ A, ∑ y ∈ A, (if {x, y} ⊆ B then bernoulliWeight A B p else 0) := fun B hB ↦ by
      rw [sq, card_eq_sum_mem_of_mem_powerset hB, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ ↦ (sum_mul _ _ _).trans (sum_congr rfl fun y _ ↦ ?_)
      simp only [insert_subset_iff, singleton_subset_iff]
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy]
    calc
      _ = ∑ x ∈ A, ∑ y ∈ A, p ^ #({x, y} : Finset α) :=
        (sum_congr rfl hterm).trans (sum_comm.trans (sum_congr rfl fun x hx ↦
          sum_comm.trans (sum_congr rfl fun y hy ↦ sum_powerset_bernoulliWeight_ite_subset
            (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩) p)))
      _ = ∑ _x ∈ A, (p + ((#A : ℝ) - 1) * p ^ 2) := sum_congr rfl fun x hx ↦ by
        rw [← add_sum_erase _ _ hx]
        have h1 : (#(A.erase x) : ℝ) + 1 = (#A : ℝ) := by exact_mod_cast card_erase_add_one hx
        have hoff : ∑ y ∈ A.erase x, p ^ #({x, y} : Finset α) = ((#A : ℝ) - 1) * p ^ 2 := by
          rw [sum_congr rfl fun y hy ↦ by rw [card_pair (ne_of_mem_erase hy).symm], sum_const,
            nsmul_eq_mul]; linear_combination p ^ 2 * h1
        simp [hoff]
      _ = p * (#A : ℝ) + p ^ 2 * (#A : ℝ) * ((#A : ℝ) - 1) := by
        rw [sum_const, nsmul_eq_mul]; ring
  simp_rw [show ∀ B : Finset α, ((#B : ℝ) - p * (#A : ℝ)) ^ 2 * bernoulliWeight A B p =
    (#B : ℝ) ^ 2 * bernoulliWeight A B p - 2 * p * (#A : ℝ) * ((#B : ℝ) * bernoulliWeight A B p) +
      (p * (#A : ℝ)) ^ 2 * bernoulliWeight A B p from fun _ ↦ by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsq,
    sum_powerset_card_mul_bernoulliWeight, sum_powerset_bernoulliWeight]; ring

/-- Expected count of hyperedges from `H` contained in a `p`-random subset of `A`. -/
theorem sum_powerset_filter_subset_mul_bernoulliWeight [DecidableEq α] (A : Finset α)
    (H : Finset (Finset α)) (hHA : ∀ S ∈ H, S ⊆ A) (p : ℝ) :
    ∑ B ∈ A.powerset, (#(H.filter (· ⊆ B)) : ℝ) * bernoulliWeight A B p = ∑ S ∈ H, p ^ #S := by
  refine (sum_congr rfl fun B _ ↦ ?_).trans (sum_comm.trans
    (sum_congr rfl fun S hS ↦ sum_powerset_bernoulliWeight_ite_subset (hHA S hS) p))
  rw [card_filter, Nat.cast_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-! ### 2. Non-Trivial Additive and Multiplicative Quadruples -/

/-- Support `{q.1.1, q.1.2, q.2.1, q.2.2}` of an ordered quadruple `q : (α × α) × (α × α)`. -/
def quadSupport [DecidableEq α] (q : (α × α) × (α × α)) : Finset α := {q.1.1, q.1.2, q.2.1, q.2.2}

/-- Unapplied definitional equality for `quadSupport`. -/
theorem quadSupport_def [DecidableEq α] :
    quadSupport (α := α) = fun q ↦ {q.1.1, q.1.2, q.2.1, q.2.2} := by rfl

/-- Applied evaluation rule for `quadSupport`. -/
@[simp] theorem quadSupport_apply [DecidableEq α] (q : (α × α) × (α × α)) :
    quadSupport q = {q.1.1, q.1.2, q.2.1, q.2.2} := by rfl

/-- Every ordered quadruple has support cardinality at most `4`. -/
theorem card_quadSupport_le_four [DecidableEq α] (q : (α × α) × (α × α)) :
    #(quadSupport q) ≤ 4 := by
  rw [quadSupport_apply]; have h1 := card_insert_le q.1.1 {q.1.2, q.2.1, q.2.2}
  have h2 := card_insert_le q.1.2 {q.2.1, q.2.2}; have h3 := card_insert_le q.2.1 {q.2.2}
  rw [card_singleton] at h3; omega

/-- Subset characterization for `quadSupport q ⊆ B`. -/
theorem quadSupport_subset_iff [DecidableEq α] {q : (α × α) × (α × α)} {B : Finset α} :
    quadSupport q ⊆ B ↔ q.1.1 ∈ B ∧ q.1.2 ∈ B ∧ q.2.1 ∈ B ∧ q.2.2 ∈ B := by
  simp [insert_subset_iff]

private noncomputable def quadSet (op : ℝ → ℝ → ℝ) (B : Finset ℝ) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun q ↦ op q.1.1 q.1.2 = op q.2.1 q.2.2 ∧
    ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1))

/-- Non-trivial ordered additive quadruples `((a, b), (c, d))` in `A` with `a + b = c + d`. -/
noncomputable def nonTrivialAddQuadruples (A : Finset ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  quadSet (· + ·) A

/-- Definitional equality for `nonTrivialAddQuadruples`. -/
theorem nonTrivialAddQuadruples_def (A : Finset ℝ) :
    nonTrivialAddQuadruples A = ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
      q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
        ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)) := by rfl

/-- Membership characterization for `nonTrivialAddQuadruples A`. -/
@[simp] theorem mem_nonTrivialAddQuadruples {A : Finset ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)} :
    q ∈ nonTrivialAddQuadruples A ↔
      q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
        ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)) := by
  simp only [nonTrivialAddQuadruples_def, mem_filter, mem_product]; tauto

/-- Non-trivial ordered multiplicative quadruples in `A` satisfying `a * b = c * d`. -/
noncomputable def nonTrivialMulQuadruples (A : Finset ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  quadSet (· * ·) A

/-- Definitional equality for `nonTrivialMulQuadruples`. -/
theorem nonTrivialMulQuadruples_def (A : Finset ℝ) :
    nonTrivialMulQuadruples A = ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
      q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
        ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)) := by rfl

/-- Membership characterization for `nonTrivialMulQuadruples A`. -/
@[simp] theorem mem_nonTrivialMulQuadruples {A : Finset ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)} :
    q ∈ nonTrivialMulQuadruples A ↔
      q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ q.1.1 * q.1.2 = q.2.1 * q.2.2 ∧
        ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)) := by
  simp only [nonTrivialMulQuadruples_def, mem_filter, mem_product]; tauto

/-- Non-degeneracy witness showing `((1, 4), (2, 3))` is a non-trivial additive quadruple. -/
theorem nonTrivialAddQuadruples_witness :
    ((1, 4), (2, 3)) ∈ nonTrivialAddQuadruples ({1, 2, 3, 4} : Finset ℝ) := by
  simp only [mem_nonTrivialAddQuadruples, mem_insert, mem_singleton]; norm_num

/-- Non-degeneracy witness showing `((1, 6), (2, 3))` is a non-trivial multiplicative quadruple. -/
theorem nonTrivialMulQuadruples_witness :
    ((1, 6), (2, 3)) ∈ nonTrivialMulQuadruples ({1, 2, 3, 6} : Finset ℝ) := by
  simp only [mem_nonTrivialMulQuadruples, mem_insert, mem_singleton]; norm_num

private lemma energy_quad_decomp (op : ℝ → ℝ → ℝ) (hop : ∀ a b, op a b = op b a) (A : Finset ℝ) :
    #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | op q.1.1 q.1.2 = op q.2.1 q.2.2} + #A =
      2 * #A ^ 2 + #(quadSet op A) := by
  have htriv : #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
      (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)} + #A = 2 * #A ^ 2 := by
    have hsum1 : #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) |
        (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)} =
          ∑ p ∈ A ×ˢ A, #({p, p.swap} : Finset (ℝ × ℝ)) := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun p hp ↦ (card_filter _ _).symm.trans (congrArg card ?_)
      ext r; obtain ⟨ha, hb⟩ := mem_product.mp hp
      simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.ext_iff, Prod.swap]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ ha, h2 ▸ hb⟩, Or.inl ⟨h1.symm, h2.symm⟩⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ hb, h2 ▸ ha⟩, Or.inr ⟨h2.symm, h1.symm⟩⟩)⟩
    have hdiag : #A = ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then 1 else 0) := by
      rw [sum_product, sum_congr rfl fun a ha ↦ (by simp [ha] : ∑ b ∈ A, _ = 1),
        sum_const, smul_eq_mul, mul_one]
    calc
      _ = ∑ p ∈ A ×ˢ A, (#({p, p.swap} : Finset (ℝ × ℝ)) + (if p.1 = p.2 then 1 else 0)) := by
        rw [hsum1, hdiag, ← sum_add_distrib]
      _ = ∑ _p ∈ A ×ˢ A, 2 := sum_congr rfl fun ⟨a, b⟩ _ ↦ by
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, card_pair (fun h ↦ hab (Prod.mk.inj h).1 : ((a, b) : ℝ × ℝ) ≠ (b, a))]
      _ = 2 * #A ^ 2 := by rw [sum_const, card_product, smul_eq_mul]; ring
  let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦ op q.1.1 q.1.2 = op q.2.1 q.2.2
  have hsplit := card_filter_add_card_filter_not (s := Q) fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
    (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)
  have hQ_triv : (Q.filter fun q ↦
      (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1)) =
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
        (q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1) := by
    ext q; simp only [Q, mem_filter]; exact ⟨fun ⟨⟨hq, _⟩, hp⟩ ↦ ⟨hq, hp⟩,
      fun ⟨hq, hp⟩ ↦ ⟨⟨hq, hp.elim (fun ⟨h1, h2⟩ ↦ by rw [h1, h2])
        (fun ⟨h1, h2⟩ ↦ by rw [h1, h2, hop])⟩, hp⟩⟩
  have hQ_nt : (Q.filter fun q ↦
      ¬ ((q.1.1 = q.2.1 ∧ q.1.2 = q.2.2) ∨ (q.1.1 = q.2.2 ∧ q.1.2 = q.2.1))) = quadSet op A := by
    ext q; simp only [Q, quadSet, mem_filter, and_assoc]
  rw [hQ_triv, hQ_nt] at hsplit; dsimp only [Q] at hsplit; omega

/-- Subtraction-free decomposition `E[A] + #A = 2 * #A ^ 2 + #(nonTrivialAddQuadruples A)`. -/
theorem addEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialAddQuadruples (A : Finset ℝ) :
    E[A] + #A = 2 * #A ^ 2 + #(nonTrivialAddQuadruples A) := by
  rw [Finset.addEnergy_eq_card_filter A A]; exact energy_quad_decomp (· + ·) add_comm A

/-- Subtraction-free decomposition `Eₘ[A] + #A = 2 * #A ^ 2 + #(nonTrivialMulQuadruples A)`. -/
theorem mulEnergy_add_card_eq_two_mul_card_sq_add_card_nonTrivialMulQuadruples (A : Finset ℝ) :
    Eₘ[A] + #A = 2 * #A ^ 2 + #(nonTrivialMulQuadruples A) := by
  rw [Finset.mulEnergy_eq_card_filter A A]; exact energy_quad_decomp (· * ·) mul_comm A

private lemma sum_powerset_quad_sum_bernoulliWeight (A : Finset ℝ) (p : ℝ)
    (R : ((ℝ × ℝ) × (ℝ × ℝ)) → Prop) [DecidablePred R] (g : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    ∑ B ∈ A.powerset, (∑ q ∈ ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter R, g q) * bernoulliWeight A B p =
      ∑ q ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter R, g q * p ^ #(quadSupport q) := by
  have hsub : ∀ B ∈ A.powerset, ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter R =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter R).filter (quadSupport · ⊆ B) := fun B hB ↦ by
    have hBA := mem_powerset.mp hB; ext q
    simp only [mem_filter, mem_product, quadSupport_subset_iff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hr⟩ ↦ ⟨⟨⟨⟨hBA h1, hBA h2⟩, ⟨hBA h3, hBA h4⟩⟩, hr⟩,
        h1, h2, h3, h4⟩, fun ⟨⟨_, hr⟩, h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hr⟩⟩
  calc
    _ = ∑ B ∈ A.powerset, ∑ q ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter R,
          (if quadSupport q ⊆ B then g q * bernoulliWeight A B p else 0) :=
      sum_congr rfl fun B hB ↦ by
        rw [hsub B hB, sum_filter, sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ q ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter R, g q * ∑ B ∈ A.powerset,
          (if quadSupport q ⊆ B then bernoulliWeight A B p else 0) :=
      sum_comm.trans (sum_congr rfl fun _ _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    _ = _ := sum_congr rfl fun q hq ↦ by
      simp only [mem_filter, mem_product] at hq
      rw [sum_powerset_bernoulliWeight_ite_subset
        (quadSupport_subset_iff.mpr ⟨hq.1.1.1, hq.1.1.2, hq.1.2.1, hq.1.2.2⟩) p]

/-- Exact Bernoulli expectation of `#(nonTrivialAddQuadruples B)` for a `p`-random subset `B`. -/
theorem sum_powerset_card_nonTrivialAddQuadruples_mul_bernoulliWeight (A : Finset ℝ) (p : ℝ) :
    ∑ B ∈ A.powerset, (#(nonTrivialAddQuadruples B) : ℝ) * bernoulliWeight A B p =
      ∑ q ∈ nonTrivialAddQuadruples A, p ^ #(quadSupport q) := by
  simpa [nonTrivialAddQuadruples_def] using
    sum_powerset_quad_sum_bernoulliWeight A p _ fun _ ↦ (1 : ℝ)

/-- Exact Bernoulli expectation of `#(nonTrivialMulQuadruples B)` for a `p`-random subset `B`. -/
theorem sum_powerset_card_nonTrivialMulQuadruples_mul_bernoulliWeight (A : Finset ℝ) (p : ℝ) :
    ∑ B ∈ A.powerset, (#(nonTrivialMulQuadruples B) : ℝ) * bernoulliWeight A B p =
      ∑ q ∈ nonTrivialMulQuadruples A, p ^ #(quadSupport q) := by
  simpa [nonTrivialMulQuadruples_def] using
    sum_powerset_quad_sum_bernoulliWeight A p _ fun _ ↦ (1 : ℝ)

private lemma card_quad_eq_add_of_disj {a b c d : ℝ}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    #({a, b, c, d} : Finset ℝ) = #({a, b} : Finset ℝ) + #({c, d} : Finset ℝ) := by
  have hdisj : Disjoint ({a, b} : Finset ℝ) ({c, d} : Finset ℝ) := disjoint_left.mpr
    fun x hx₁ hx₂ ↦ by
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> contradiction
  rw [show ({a, b, c, d} : Finset ℝ) = {a, b} ∪ {c, d} by
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto, card_union_of_disjoint hdisj]

private lemma card_pair_real_eq (u v : ℝ) : #({u, v} : Finset ℝ) = if u = v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, card_pair huv]

/-- Every non-trivial additive quadruple in `ℝ` has support cardinality at least `3`. -/
theorem three_le_card_support_of_nonTrivialAddQuadruple {a b c d : ℝ} (habcd : a + b = c + d)
    (hnt : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    3 ≤ #({a, b, c, d} : Finset ℝ) := by
  rw [card_quad_eq_add_of_disj (fun h ↦ hnt (Or.inl ⟨h, by linarith⟩))
    (fun h ↦ hnt (Or.inr ⟨h, by linarith⟩)) (fun h ↦ hnt (Or.inr ⟨by linarith, h⟩))
    (fun h ↦ hnt (Or.inl ⟨by linarith, h⟩)), card_pair_real_eq, card_pair_real_eq]
  by_cases hab : a = b <;> by_cases hcd : c = d
  · exact (hnt (Or.inl ⟨by linarith, by linarith⟩)).elim
  all_goals simp [hab, hcd]

/-! ### 3. Probabilistic Sidon Subset Lower Bounds via Additive and Multiplicative Energy -/

private noncomputable def quadWeight (k : ℕ) : ℝ :=
  if k = 2 then 1 / 2 else if k = 3 then 1 / 4 else if k = 4 then 1 / 8 else 0

private noncomputable def symPair (u v : ℝ) : Finset (ℝ × ℝ) := {(u, v), (v, u)}

private lemma mem_symPair_prod (op : ℝ → ℝ → ℝ) (hop : ∀ x y, op x y = op y x) {B : Finset ℝ}
    {a b c d : ℝ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (habcd : op a b = op c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {r : (ℝ × ℝ) × (ℝ × ℝ)}
    (hr : r ∈ symPair a b ×ˢ symPair c d) :
    r ∈ quadSet op B ∧ quadSupport r = {a, b, c, d} := by
  rcases r with ⟨p₁, p₂⟩
  have h₁ : p₁ = (a, b) ∨ p₁ = (b, a) := by simpa [symPair] using (mem_product.mp hr).1
  have h₂ : p₂ = (c, d) ∨ p₂ = (d, c) := by simpa [symPair] using (mem_product.mp hr).2
  have hop1 := (hop b a).trans habcd; have hop2 := habcd.trans (hop c d)
  have hop3 := (hop b a).trans hop2
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      exact mem_filter.mpr ⟨by simp [ha, hb, hc, hd], by assumption, by simp [hac, had, hbc, hbd]⟩
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [insert_subset_iff]
  · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [insert_subset_iff]

private lemma exp_sidon_quad_bound (op : ℝ → ℝ → ℝ) (hop : ∀ x y, op x y = op y x) {A : Finset ℝ}
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, op a b = op c d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    {M : ℕ} (hM : ∀ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, op a b = op c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) → #B ≤ M) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p * (#A : ℝ) - ∑ q ∈ quadSet op A, quadWeight #(quadSupport q) * p ^ #(quadSupport q) ≤
      (M : ℝ) := by
  have hdel : ∀ n : ℕ, ∀ B : Finset ℝ, #B = n → B ⊆ A →
      (#B : ℝ) - ∑ q ∈ quadSet op B, quadWeight #(quadSupport q) ≤ (M : ℝ) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B hBn hBA
      by_cases hsid : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, op a b = op c d →
          (a = c ∧ b = d) ∨ (a = d ∧ b = c)
      · have hemp : quadSet op B = ∅ := filter_eq_empty_iff.mpr fun q hq h ↦
          h.2 (hsid _ (mem_product.mp (mem_product.mp hq).1).1 _
            (mem_product.mp (mem_product.mp hq).1).2 _ (mem_product.mp (mem_product.mp hq).2).1 _
            (mem_product.mp (mem_product.mp hq).2).2 h.1)
        rw [hemp, sum_empty, sub_zero]; exact_mod_cast hM B hBA hsid
      · push Not at hsid; obtain ⟨a, haB, b, hbB, c, hcB, d, hdB, habcd, hnt⟩ := hsid
        obtain ⟨hac, had, hbc, hbd⟩ := hdisj a (hBA haB) b (hBA hbB) c (hBA hcB) d (hBA hdB)
          habcd fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hnt.1 h1 h2) (fun ⟨h1, h2⟩ ↦ hnt.2 h1 h2)
        have hB'_ih := ih #(B.erase a) (by have := card_erase_add_one haB; omega) (B.erase a) rfl
          ((erase_subset a B).trans hBA)
        let S := (symPair a b ×ˢ symPair c d) ∪ (symPair c d ×ˢ symPair a b)
        have hP_disj : Disjoint (symPair a b) (symPair c d) :=
          disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            have h1 : x.1 = a ∨ x.1 = b := (mem_insert.mp hx₁).imp (congrArg Prod.fst)
              fun h ↦ congrArg Prod.fst (mem_singleton.mp h)
            have h2 : x.1 = c ∨ x.1 = d := (mem_insert.mp hx₂).imp (congrArg Prod.fst)
              fun h ↦ congrArg Prod.fst (mem_singleton.mp h)
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
              exact absurd (h1.symm.trans h2) (by assumption)
        have hcsym : ∀ u v : ℝ, #(symPair u v) = #({u, v} : Finset ℝ) := fun u v ↦ by
          rw [card_pair_real_eq]; by_cases h : u = v
          · subst h; simp [symPair]
          · simp [symPair, h, card_pair (fun e ↦ h (Prod.mk.inj e).1 : (u, v) ≠ (v, u))]
        have hS_card : #S = 2 * (#({a, b} : Finset ℝ) * #({c, d} : Finset ℝ)) := by
          have hdisjS : Disjoint (symPair a b ×ˢ symPair c d) (symPair c d ×ˢ symPair a b) :=
            disjoint_left.mpr fun q h1 h2 ↦
              disjoint_left.mp hP_disj (mem_product.mp h1).1 (mem_product.mp h2).1
          rw [card_union_of_disjoint hdisjS, card_product, card_product, hcsym, hcsym]; ring
        have hS_ok : ∀ r ∈ S, r ∈ quadSet op B ∧ quadSupport r = {a, b, c, d} := fun r hr ↦ by
          rcases mem_union.mp hr with hr1 | hr2
          · exact mem_symPair_prod op hop haB hbB hcB hdB habcd hac had hbc hbd hr1
          · obtain ⟨hm, hs⟩ := mem_symPair_prod op hop hcB hdB haB hbB habcd.symm
              hac.symm hbc.symm had.symm hbd.symm hr2
            exact ⟨hm, hs.trans (by ext w; simp only [mem_insert, mem_singleton]; tauto)⟩
        have hS_sub : S ⊆ quadSet op B \ quadSet op (B.erase a) := fun r hr ↦
          mem_sdiff.mpr ⟨(hS_ok r hr).1, fun hrB' ↦ by
            have hp := (mem_filter.mp hrB').1
            have hsubB' := quadSupport_subset_iff.mpr ⟨(mem_product.mp (mem_product.mp hp).1).1,
              (mem_product.mp (mem_product.mp hp).1).2, (mem_product.mp (mem_product.mp hp).2).1,
              (mem_product.mp (mem_product.mp hp).2).2⟩
            exact notMem_erase a B (hsubB' ((hS_ok r hr).2 ▸ mem_insert_self a _))⟩
        have h12 : ∀ u v : ℝ, #({u, v} : Finset ℝ) = 1 ∨ #({u, v} : Finset ℝ) = 2 := fun u v ↦ by
          rw [card_pair_real_eq]; split_ifs <;> simp
        have hS_sum : ∑ r ∈ S, quadWeight #(quadSupport r) = 1 := by
          rw [sum_congr rfl fun r hr ↦ by rw [(hS_ok r hr).2], sum_const, nsmul_eq_mul, hS_card,
            card_quad_eq_add_of_disj hac had hbc hbd]
          rcases h12 a b with h1 | h1 <;> rcases h12 c d with h2 | h2 <;>
            norm_num [h1, h2, quadWeight]
        have hsub_q : quadSet op (B.erase a) ⊆ quadSet op B := filter_subset_filter _
          (product_subset_product (product_subset_product (erase_subset a B) (erase_subset a B))
            (product_subset_product (erase_subset a B) (erase_subset a B)))
        have hsum_gap : ∑ r ∈ S, quadWeight #(quadSupport r) +
            ∑ r ∈ quadSet op (B.erase a), quadWeight #(quadSupport r) ≤
            ∑ r ∈ quadSet op B, quadWeight #(quadSupport r) := by
          rw [← sum_sdiff hsub_q]
          exact add_le_add (sum_le_sum_of_subset_of_nonneg hS_sub
            fun _ _ _ ↦ by dsimp only [quadWeight]; split_ifs <;> norm_num) le_rfl
        have hB_card : (#B : ℝ) = (#(B.erase a) : ℝ) + 1 := by
          exact_mod_cast (card_erase_add_one haB).symm
        linarith only [hB'_ih, hS_sum, hsum_gap, hB_card]
  have hsum_le := sum_le_sum (s := A.powerset) fun B hB ↦ mul_le_mul_of_nonneg_right
    (hdel #B B rfl (mem_powerset.mp hB)) (bernoulliWeight_nonneg (A := A) (B := B) hp₀ hp₁)
  have hlhs : ∑ B ∈ A.powerset,
      ((#B : ℝ) - ∑ q ∈ quadSet op B, quadWeight #(quadSupport q)) * bernoulliWeight A B p =
      p * (#A : ℝ) - ∑ q ∈ quadSet op A, quadWeight #(quadSupport q) * p ^ #(quadSupport q) := by
    simp_rw [sub_mul, quadSet]; rw [sum_sub_distrib, sum_powerset_card_mul_bernoulliWeight,
      sum_powerset_quad_sum_bernoulliWeight]
  have hrhs : ∑ B ∈ A.powerset, (M : ℝ) * bernoulliWeight A B p = (M : ℝ) := by
    rw [← mul_sum, sum_powerset_bernoulliWeight, mul_one]
  linarith only [hsum_le, hlhs, hrhs]

private lemma card_quadSet_three_sq_le_eight_mul (op : ℝ → ℝ → ℝ) {A : Finset ℝ}
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, op a b = op c d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (hsq_fib : ∀ x ∈ A, ∀ y ∈ A, op y y = op x x → y = x ∨ y = -x) :
    (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) : ℝ) ^ 2 ≤ 8 * (#A : ℝ) *
      (#{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | op q.1.1 q.1.2 = op q.2.1 q.2.2} : ℝ) := by
  let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦ op q.1.1 q.1.2 = op q.2.1 q.2.2
  let QL := Q.filter fun q ↦ q.1.1 = q.1.2
  let QR := Q.filter fun q ↦ q.2.1 = q.2.2
  let T : Finset (ℝ × (ℝ × ℝ)) := (A ×ˢ (A ×ˢ A)).filter fun t ↦ op t.2.1 t.2.2 = op t.1 t.1
  have hsub : ((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) ⊆ QL ∪ QR := by
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
    obtain ⟨hqS, hcard3⟩ := mem_filter.mp hq; obtain ⟨hprod, habcd, hnt⟩ := mem_filter.mp hqS
    obtain ⟨hac, had, hbc, hbd⟩ := hdisj a (mem_product.mp (mem_product.mp hprod).1).1
      b (mem_product.mp (mem_product.mp hprod).1).2 c (mem_product.mp (mem_product.mp hprod).2).1
      d (mem_product.mp (mem_product.mp hprod).2).2 habcd hnt
    rw [quadSupport_apply, card_quad_eq_add_of_disj hac had hbc hbd, card_pair_real_eq,
      card_pair_real_eq] at hcard3
    by_cases hab : a = b
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hprod, habcd⟩, hab⟩))
    · refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hprod, habcd⟩, ?_⟩))
      by_contra hcd; simp [hab, hcd] at hcard3
  have hQR_QL : #QR ≤ #QL := card_le_card_of_injOn Prod.swap
    (fun q hq ↦ by
      obtain ⟨hqQ, heq⟩ := mem_filter.mp (mem_coe.mp hq); obtain ⟨hp, hopq⟩ := mem_filter.mp hqQ
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp hp).2, (mem_product.mp hp).1⟩, hopq.symm⟩, heq⟩))
    Prod.swap_injective.injOn
  have hQL_le : #QL ≤ #T := card_le_card_of_injOn (fun q ↦ (q.1.1, q.2))
    (fun q hq ↦ by
      obtain ⟨hqQ, heq⟩ := mem_filter.mp (mem_coe.mp hq); obtain ⟨hp, hopq⟩ := mem_filter.mp hqQ
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp (mem_product.mp hp).1).1, (mem_product.mp hp).2⟩, by rw [← hopq, heq]⟩))
    (fun q₁ hq₁ q₂ hq₂ hEq ↦ Prod.ext (Prod.ext (Prod.mk.inj hEq).1
      ((mem_filter.mp (mem_coe.mp hq₁)).2.symm.trans
        ((Prod.mk.inj hEq).1.trans (mem_filter.mp (mem_coe.mp hq₂)).2))) (Prod.mk.inj hEq).2)
  have hT_eq : #T = ∑ y ∈ A, #{xz ∈ A ×ˢ A | op xz.1 xz.2 = op y y} :=
    (card_filter _ _).trans ((sum_product _ _ _).trans
      (sum_congr rfl fun _ _ ↦ (card_filter _ _).symm))
  have hle_2T : (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) : ℝ) ≤ 2 * (#T : ℝ) := by
    have := (card_le_card hsub).trans (card_union_le QL QR)
    exact_mod_cast (show _ ≤ 2 * #T by omega)
  have hcs : (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) : ℝ) ^ 2 ≤
      4 * (#A : ℝ) * ∑ y ∈ A, (#{xz ∈ A ×ˢ A | op xz.1 xz.2 = op y y} : ℝ) ^ 2 := by
    have hsq : (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) : ℝ) ^ 2 ≤
        4 * (#T : ℝ) ^ 2 := by linarith [pow_le_pow_left₀ (by positivity) hle_2T 2]
    rw [hT_eq, Nat.cast_sum] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (by norm_num)).trans_eq
      (by ring))
  let P := A ×ˢ A
  let f : ℝ × ℝ → ℝ := fun xz ↦ op xz.1 xz.2
  let sqOp : ℝ → ℝ := fun y ↦ op y y
  let r : ℝ → ℕ := fun s ↦ #{xz ∈ P | f xz = s}
  have hfib : ∀ s ∈ A.image sqOp,
      ∑ y ∈ A with sqOp y = s, (r (sqOp y) : ℝ) ^ 2 ≤ 2 * (r s : ℝ) ^ 2 := by
    intro s hs; obtain ⟨x, hxA, rfl⟩ := mem_image.mp hs
    have hsubf : (A.filter fun y ↦ sqOp y = sqOp x) ⊆ ({x, -x} : Finset ℝ) := fun y hy ↦ by
      rcases hsq_fib x hxA y (mem_filter.mp hy).1 (mem_filter.mp hy).2 with rfl | rfl <;> simp
    have hc : #(A.filter fun y ↦ sqOp y = sqOp x) ≤ 2 :=
      (card_le_card hsubf).trans ((card_insert_le _ _).trans (by simp))
    calc
      ∑ y ∈ A with sqOp y = sqOp x, (r (sqOp y) : ℝ) ^ 2
          = (#(A.filter fun y ↦ sqOp y = sqOp x) : ℝ) * (r (sqOp x) : ℝ) ^ 2 :=
        (sum_congr rfl fun y hy ↦ by rw [(mem_filter.mp hy).2]).trans (by simp)
      _ ≤ 2 * (r (sqOp x) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  have hsub_im : A.image sqOp ⊆ P.image f := fun s hs ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨(y, y), mem_product.mpr ⟨hy, hy⟩, rfl⟩
  have hP_sum : ∑ s ∈ P.image f, r s ^ 2 = #Q := by
    have h1 : ∀ s ∈ P.image f, r s ^ 2 = ∑ x ∈ P with f x = s, r (f x) := fun s _ ↦
      (sq (r s)).trans ((by rw [sum_const, smul_eq_mul] :
        r s * r s = ∑ _x ∈ P with f _x = s, r s).trans
        (sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]))
    rw [sum_congr rfl h1, sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem f)]
    symm; dsimp only [Q]; rw [card_filter, sum_product (s := P) (t := P)]
    exact sum_congr rfl fun x _ ↦ (sum_congr rfl fun y _ ↦ if_congr eq_comm rfl rfl).trans
      (card_filter _ _).symm
  have hrep : ∑ y ∈ A, (r (sqOp y) : ℝ) ^ 2 ≤ 2 * (#Q : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem sqOp)
      (fun y ↦ (r (sqOp y) : ℝ) ^ 2)]
    refine (sum_le_sum hfib).trans ?_
    rw [← mul_sum, ← hP_sum, Nat.cast_sum]; simp only [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub_im fun _ _ _ ↦ sq_nonneg _) (by norm_num)
  exact (hcs.trans (mul_le_mul_of_nonneg_left hrep (by positivity))).trans_eq (by ring)

private lemma op_sidon_ge_three_eighths (op : ℝ → ℝ → ℝ) (hop : ∀ x y, op x y = op y x)
    {A : Finset ℝ} (hA : A.Nonempty)
    (hdisj : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, op a b = op c d →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (hsq_fib : ∀ x ∈ A, ∀ y ∈ A, op y y = op x x → y = x ∨ y = -x)
    {e M : ℕ} (he_sq : #A ^ 2 ≤ e)
    (he_eq : #{q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | op q.1.1 q.1.2 = op q.2.1 q.2.2} = e)
    (hM : ∀ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, op a b = op c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) → #B ≤ M) :
    (3 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) / (e : ℝ) ^ ((1 : ℝ) / 3) ≤ (M : ℝ) := by
  have hN3_raw := card_quadSet_three_sq_le_eight_mul op hdisj hsq_fib; rw [he_eq] at hN3_raw
  generalize hu_def : (#A : ℝ) ^ ((1 : ℝ) / 3) = u
  generalize hv_def : (e : ℝ) ^ ((1 : ℝ) / 3) = v
  have hn : 1 ≤ #A := card_pos.mpr hA
  have hu_pos : 0 < u := hu_def ▸ Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hv_pos : 0 < v :=
    hv_def ▸ Real.rpow_pos_of_pos (by exact_mod_cast (by nlinarith : 1 ≤ e)) _
  have hrp : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → (x ^ ((1 : ℝ) / 3)) ^ k = x ^ ((k : ℝ) / 3) :=
    fun x k hx ↦ by rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_eq_div]
  have hu3 : u ^ 3 = (#A : ℝ) := by
    rw [← hu_def, hrp _ 3 (Nat.cast_nonneg _)]; norm_num
  have hv3 : v ^ 3 = (e : ℝ) := by
    rw [← hv_def, hrp _ 3 (Nat.cast_nonneg _)]; norm_num
  have huv_sq : u ^ 2 ≤ v := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hv_pos.le
    (by rw [show (u ^ 2) ^ 3 = (u ^ 3) ^ 2 by ring, hu3, hv3]; exact_mod_cast he_sq)
  rw [show (3 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) / v = (3 / 8 : ℝ) * (u ^ 4 / v) by
    rw [← hu_def, hrp _ 4 (Nat.cast_nonneg _)]; norm_num; ring]
  have hX_le_u2 : u ^ 4 / v ≤ u ^ 2 := by rw [div_le_iff₀ hv_pos]; nlinarith [sq_nonneg u]
  have hu2_le_of : ∀ (m : ℕ) (w : ℝ), #A ≤ m → 0 ≤ w → (m : ℝ) ^ 2 ≤ w ^ 3 → u ^ 2 ≤ w := by
    intro m w hm hw0 hmw; have hu3_le : u ^ 3 ≤ m := by rw [hu3]; exact_mod_cast hm
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hw0
      (by rw [show (u ^ 2) ^ 3 = (u ^ 3) ^ 2 by ring]; nlinarith [hu_pos])
  by_cases hA4 : #A ≤ 4
  · obtain ⟨x, hxA⟩ := hA
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (card_singleton x ▸ hM {x} (singleton_subset_iff.mpr hxA) fun a ha b hb c hc
        d hd _ ↦ Or.inl ⟨(mem_singleton.mp ha).trans (mem_singleton.mp hc).symm,
          (mem_singleton.mp hb).trans (mem_singleton.mp hd).symm⟩)
    linarith only [hX_le_u2, hu2_le_of 4 (8 / 3) hA4 (by norm_num) (by norm_num), h1]
  · by_cases hA7 : #A ≤ 7
    · push Not at hA4; obtain ⟨x, hxA⟩ := hA
      have hP_le : #({x, -x} : Finset ℝ) ≤ 2 := (card_insert_le _ _).trans (by simp)
      have hB_le := card_le_card_sdiff_add_card (s := A) (t := {x, -x})
      obtain ⟨y, hy_mem⟩ := card_pos.mp (show 0 < #(A \ {x, -x}) by omega)
      obtain ⟨hyA, hyP⟩ := mem_sdiff.mp hy_mem
      have hyx : y ≠ x := fun h ↦ hyP (by simp [h])
      have hynx : y ≠ -x := fun h ↦ hyP (by simp [h])
      have hsub2 : ({x, y} : Finset ℝ) ⊆ A :=
        insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by
        refine Nat.cast_le.mpr ((card_pair hyx.symm).symm.trans_le (hM {x, y} hsub2 ?_))
        intro a ha b hb c hc d hd habcd; by_contra hnt
        obtain ⟨hac, had, hbc, hbd⟩ := hdisj a (hsub2 ha) b (hsub2 hb) c (hsub2 hc) d (hsub2 hd)
          habcd hnt
        have hle2 := card_le_card (show ({a, b, c, d} : Finset ℝ) ⊆ {x, y} by
          simp [insert_subset_iff, ha, hb, hc, hd])
        rw [card_pair hyx.symm, card_quad_eq_add_of_disj hac had hbc hbd, card_pair_real_eq,
          card_pair_real_eq] at hle2
        have hab : a = b := by by_contra h; by_cases hcd : c = d <;> simp [h, hcd] at hle2
        have hcd : c = d := by by_contra h; simp [hab, h] at hle2
        subst hab; subst hcd
        rcases (by simpa using ha : a = x ∨ a = y) with hax | hay <;>
          rcases (by simpa using hc : c = x ∨ c = y) with hcx | hcy
        · exact hac (hax.trans hcx.symm)
        · rw [hax, hcy] at habcd; exact (hsq_fib x hxA y hyA habcd.symm).elim hyx hynx
        · rw [hay, hcx] at habcd; exact (hsq_fib x hxA y hyA habcd).elim hyx hynx
        · exact hac (hay.trans hcy.symm)
      linarith only [hX_le_u2, hu2_le_of 7 (16 / 3) hA7 (by norm_num) (by norm_num), h2]
    · push Not at hA7
      have hu_ge_two : 2 ≤ u := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hu_pos.le
        (by rw [hu3]; exact_mod_cast (show 8 ≤ #A by omega))
      have huv_half : u / v ≤ 1 / 2 := by rw [div_le_iff₀ hv_pos]; nlinarith
      have hexp := exp_sidon_quad_bound op hop hdisj hM
        (show 0 ≤ (2 / 3 : ℝ) * (u / v) by positivity) (by linarith only [huv_half])
      have hpen_eq : ∀ p : ℝ,
          ∑ q ∈ quadSet op A, quadWeight #(quadSupport q) * p ^ #(quadSupport q) =
          (1 / 2 : ℝ) * (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 2) : ℝ) * p ^ 2 +
            (1 / 4 : ℝ) * (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) : ℝ) * p ^ 3 +
            (1 / 8 : ℝ) * (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 4) : ℝ) *
              p ^ 4 := fun p ↦ by
        have hpt : ∀ q ∈ quadSet op A, quadWeight #(quadSupport q) * p ^ #(quadSupport q) =
            (if #(quadSupport q) = 2 then (1 / 2 : ℝ) * p ^ 2 else 0) +
              (if #(quadSupport q) = 3 then (1 / 4 : ℝ) * p ^ 3 else 0) +
              (if #(quadSupport q) = 4 then (1 / 8 : ℝ) * p ^ 4 else 0) := fun q hq ↦ by
          obtain ⟨hpq, habcd, hnt⟩ := mem_filter.mp hq
          have hp1 := (mem_product.mp hpq).1; have hp2 := (mem_product.mp hpq).2
          have hac := (hdisj _ (mem_product.mp hp1).1 _ (mem_product.mp hp1).2 _
            (mem_product.mp hp2).1 _ (mem_product.mp hp2).2 habcd hnt).1
          have hge2 : 2 ≤ #(quadSupport q) := (card_pair hac).symm.trans_le (card_le_card
            fun x hx ↦ by simp only [quadSupport_apply, mem_insert, mem_singleton] at hx ⊢; tauto)
          have hle4 := card_quadSupport_le_four q
          rcases (show #(quadSupport q) = 2 ∨ #(quadSupport q) = 3 ∨ #(quadSupport q) = 4
              by omega) with h | h | h <;> { rw [h]; norm_num [quadWeight] }
        rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib]
        simp only [← sum_filter, sum_const, nsmul_eq_mul]; ring
      rw [hpen_eq] at hexp
      have hN2_le : #((quadSet op A).filter fun q ↦ #(quadSupport q) = 2) ≤ #A := by
        have hform : ∀ q ∈ (quadSet op A).filter fun q ↦ #(quadSupport q) = 2,
            q = ((q.1.1, q.1.1), (-q.1.1, -q.1.1)) := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq ↦ by
          obtain ⟨hqS, hc2⟩ := mem_filter.mp hq; obtain ⟨hprod, habcd, hnt⟩ := mem_filter.mp hqS
          have haA := (mem_product.mp (mem_product.mp hprod).1).1
          have hcA := (mem_product.mp (mem_product.mp hprod).2).1
          obtain ⟨hac, had, hbc, hbd⟩ := hdisj a haA b (mem_product.mp (mem_product.mp hprod).1).2
            c hcA d (mem_product.mp (mem_product.mp hprod).2).2 habcd hnt
          rw [quadSupport_apply, card_quad_eq_add_of_disj hac had hbc hbd, card_pair_real_eq,
            card_pair_real_eq] at hc2
          have hab : a = b := by by_contra h; by_cases hcd : c = d <;> simp [h, hcd] at hc2
          have hcd : c = d := by by_contra h; simp [hab, h] at hc2
          subst hab; subst hcd
          exact (hsq_fib a haA c hcA habcd.symm).elim (fun h ↦ (hac h.symm).elim)
            fun h ↦ by subst h; rfl
        exact card_le_card_of_injOn (fun q ↦ q.1.1)
          (fun q hq ↦ (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp
            (mem_coe.mp hq)).1).1).1).1)
          (fun q₁ hq₁ q₂ hq₂ hEq ↦ by
            dsimp only at hEq; rw [hform q₁ (mem_coe.mp hq₁), hform q₂ (mem_coe.mp hq₂), hEq])
      have hN3_sq : (#((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) : ℝ) ^ 2 ≤
          8 * u ^ 3 * v ^ 3 := by rw [hu3, hv3]; exact hN3_raw
      have hN4_le : #((quadSet op A).filter fun q ↦ #(quadSupport q) = 4) ≤ e :=
        (card_filter_le _ _).trans ((card_le_card fun q hq ↦
          mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩).trans he_eq.le)
      generalize #((quadSet op A).filter fun q ↦ #(quadSupport q) = 2) = k2 at hexp hN2_le
      generalize #((quadSet op A).filter fun q ↦ #(quadSupport q) = 3) = k3 at hexp hN3_sq
      generalize #((quadSet op A).filter fun q ↦ #(quadSupport q) = 4) = k4 at hexp hN4_le
      have hk2_u : (k2 : ℝ) ≤ u ^ 3 := by rw [hu3]; exact_mod_cast hN2_le
      have hk4_v : (k4 : ℝ) ≤ v ^ 3 := by rw [hv3]; exact_mod_cast hN4_le
      have hpA : ((2 / 3 : ℝ) * (u / v)) * (#A : ℝ) = (2 / 3 : ℝ) * (u ^ 4 / v) := by
        rw [← hu3]; field_simp
      have hX_nn : 0 ≤ u ^ 4 / v := by positivity
      have hN2_term : (1 / 2 : ℝ) * (k2 : ℝ) * ((2 / 3 : ℝ) * (u / v)) ^ 2 ≤
          (1 / 9 : ℝ) * (u ^ 4 / v) := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv_half
          (by norm_num : (0 : ℝ) ≤ 2 / 9)) hX_nn
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_u (by norm_num))
          (sq_nonneg _)).trans ((by field_simp; ring : _ = (2 / 9 : ℝ) * (u / v) *
            (u ^ 4 / v)).trans_le (by linarith only [h1]))
      have hN3_term : (1 / 4 : ℝ) * (k3 : ℝ) * ((2 / 3 : ℝ) * (u / v)) ^ 3 ≤
          (4 / 27 : ℝ) * (u ^ 4 / v) :=
        le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) <| by
          calc
            _ = (k3 : ℝ) ^ 2 * (((2 / 3 : ℝ) * (u / v)) ^ 3 / 4) ^ 2 := by ring
            _ ≤ (8 * u ^ 3 * v ^ 3) * (((2 / 3 : ℝ) * (u / v)) ^ 3 / 4) ^ 2 :=
              mul_le_mul_of_nonneg_right hN3_sq (sq_nonneg _)
            _ = (32 / 729 : ℝ) * (u / v) * (u ^ 4 / v) ^ 2 := by field_simp; ring
            _ ≤ ((4 / 27 : ℝ) * (u ^ 4 / v)) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huv_half
                (by norm_num : (0 : ℝ) ≤ 32 / 729)) (sq_nonneg (u ^ 4 / v))
              have h2 : ((4 / 27 : ℝ) * (u ^ 4 / v)) ^ 2 = (16 / 729 : ℝ) * (u ^ 4 / v) ^ 2 :=
                by ring
              linarith only [h1, h2]
      have hN4_term : (1 / 8 : ℝ) * (k4 : ℝ) * ((2 / 3 : ℝ) * (u / v)) ^ 4 ≤
          (2 / 81 : ℝ) * (u ^ 4 / v) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk4_v (by norm_num))
          (by positivity)).trans_eq (by field_simp; ring)
      linarith only [hexp, hpA, hN2_term, hN3_term, hN4_term, hX_nn]

/-- Probabilistic Sidon lower bound via additive energy for nonempty finite `A ⊆ ℝ`. -/
theorem maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy {A : Finset ℝ} (hA : A.Nonempty) :
    (3 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) / (E[A] : ℝ) ^ ((1 : ℝ) / 3) ≤
      (A.maxAddSidonCard : ℝ) :=
  op_sidon_ge_three_eighths (· + ·) add_comm hA
    (fun _ _ _ _ _ _ _ _ habcd hnt ↦ ⟨fun h ↦ hnt (Or.inl ⟨h, by linarith⟩),
      fun h ↦ hnt (Or.inr ⟨h, by linarith⟩), fun h ↦ hnt (Or.inr ⟨by linarith, h⟩),
      fun h ↦ hnt (Or.inl ⟨by linarith, h⟩)⟩)
    (fun _ _ _ _ h ↦ Or.inl (by linarith)) Finset.le_addEnergy_self
    (Finset.addEnergy_eq_card_filter A A).symm
    (fun B hBA hsid ↦ Finset.card_le_maxAddSidonCard hBA fun a ha b hb c hc d hd ↦
      hsid a (mem_coe.mp ha) b (mem_coe.mp hb) c (mem_coe.mp hc) d (mem_coe.mp hd))

/-- Division-free additive energy Sidon lower bound valid for every finite set `A ⊆ ℝ`. -/
theorem rpow_four_thirds_le_maxAddSidonCard_mul_addEnergy_rpow (A : Finset ℝ) :
    (3 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) ≤
      (A.maxAddSidonCard : ℝ) * (E[A] : ℝ) ^ ((1 : ℝ) / 3) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)]
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast Finset.addEnergy_self_pos hA)
      _)).mp (maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy hA)

/-- Zero-free multiplicative Sidon lower bound for nonempty finite `A ⊆ ℝ` with `(0 : ℝ) ∉ A`. -/
theorem maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy_of_notMem_zero {A : Finset ℝ}
    (hA : A.Nonempty) (h0 : (0 : ℝ) ∉ A) :
    (3 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) / (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) ≤
      (A.maxMulSidonCard : ℝ) := by
  refine op_sidon_ge_three_eighths (· * ·) mul_comm hA ?_ ?_ Finset.le_mulEnergy_self
    (Finset.mulEnergy_eq_card_filter A A).symm
    (fun B hBA hsid ↦ Finset.card_le_maxMulSidonCard hBA fun a ha b hb c hc d hd ↦
      hsid a (mem_coe.mp ha) b (mem_coe.mp hb) c (mem_coe.mp hc) d (mem_coe.mp hd))
  · intro a ha b hb _ _ _ _ habcd hnt
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha); have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hb)
    exact ⟨fun h ↦ hnt (Or.inl ⟨h, mul_left_cancel₀ ha0 (h ▸ habcd)⟩),
      fun h ↦ hnt (Or.inr ⟨h, mul_right_cancel₀ ha0 (by simpa [mul_comm, ← h] using habcd)⟩),
      fun h ↦ hnt (Or.inr ⟨mul_right_cancel₀ hb0 (by simpa [mul_comm, h] using habcd), h⟩),
      fun h ↦ hnt (Or.inl ⟨mul_right_cancel₀ hb0 (h ▸ habcd), h⟩)⟩
  · exact fun x _ y _ h ↦ (mul_eq_zero.mp (show (y - x) * (y + x) = 0 by linarith)).imp
      (fun h1 ↦ by linarith) fun h2 ↦ by linarith

/-- Division-free multiplicative energy Sidon lower bound valid for every finite set `A ⊆ ℝ`. -/
theorem rpow_four_thirds_le_maxMulSidonCard_mul_mulEnergy_rpow (A : Finset ℝ) :
    (1 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) ≤
      (A.maxMulSidonCard : ℝ) * (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0)]
  · have hA_ge1 : 1 ≤ #A := card_pos.mpr hA
    by_cases hA1 : #A = 1
    · have hE_ge1 : 1 ≤ Eₘ[A] := by have := Finset.le_mulEnergy_self (s := A); nlinarith
      have hEr_ge1 : (1 : ℝ) ≤ (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hE_ge1) (by norm_num)
      have hM_ge1 : (1 : ℝ) ≤ (A.maxMulSidonCard : ℝ) := by
        exact_mod_cast Finset.one_le_maxMulSidonCard hA
      simp only [hA1, Nat.cast_one, Real.one_rpow, mul_one]; nlinarith
    · let B : Finset ℝ := A.erase 0
      have hB_le : #A ≤ #B + 1 := (card_le_card fun x hx ↦ by
        by_cases hx0 : x = 0 <;> simp [B, hx, hx0]).trans (card_insert_le 0 B)
      have hB_ne : B.Nonempty := card_pos.mp (by omega)
      have hBA : B ⊆ A := erase_subset 0 A
      have hA_le_2B : (#A : ℝ) ≤ 2 * (#B : ℝ) := by exact_mod_cast (show #A ≤ 2 * #B by omega)
      have h2_rpow : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 3 := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
        (by norm_num) (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
      have hEB_pos : 0 < (Eₘ[B] : ℝ) ^ ((1 : ℝ) / 3) := by
        have := card_pos.mpr hB_ne; have := Finset.le_mulEnergy_self (s := B)
        exact Real.rpow_pos_of_pos (by exact_mod_cast (show 1 ≤ Eₘ[B] by nlinarith)) _
      have hB_bound := (div_le_iff₀ hEB_pos).mp
        (maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy_of_notMem_zero hB_ne
          (notMem_erase 0 A))
      have hEB_le_EA : Eₘ[B] ≤ Eₘ[A] := by
        rw [Finset.mulEnergy_eq_card_filter, Finset.mulEnergy_eq_card_filter]
        exact card_le_card (filter_subset_filter _
          (product_subset_product (product_subset_product hBA hBA)
            (product_subset_product hBA hBA)))
      calc
        (1 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3)
            ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ ((4 : ℝ) / 3) * (#B : ℝ) ^ ((4 : ℝ) / 3) := by
          rw [mul_assoc, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg #B)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg #A) hA_le_2B (by norm_num)) (by norm_num)
        _ ≤ (3 / 8 : ℝ) * (#B : ℝ) ^ ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (by linarith only [h2_rpow]) (by positivity)
        _ ≤ (B.maxMulSidonCard : ℝ) * (Eₘ[B] : ℝ) ^ ((1 : ℝ) / 3) := hB_bound
        _ ≤ (A.maxMulSidonCard : ℝ) * (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul (by exact_mod_cast Finset.maxMulSidonCard_mono hBA)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hEB_le_EA) (by norm_num))
            hEB_pos.le (Nat.cast_nonneg _)

/-- Unrestricted multiplicative Sidon lower bound for any nonempty finite set `A ⊆ ℝ`. -/
theorem maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy {A : Finset ℝ} (hA : A.Nonempty) :
    (1 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) / (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) ≤
      (A.maxMulSidonCard : ℝ) := by
  have := card_pos.mpr hA; have := Finset.le_mulEnergy_self (s := A)
  have hE_pos : 0 < (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 1 ≤ Eₘ[A] by nlinarith)) _
  exact (div_le_iff₀ hE_pos).mpr (rpow_four_thirds_le_maxMulSidonCard_mul_mulEnergy_rpow A)

/-! ### 4. Combined Lower Bound and Energy Crossover -/

/-- Komlós–Sulyok–Szemerédi additive Sidon subset density bound. -/
theorem komlos_sulyok_szemeredi_addSidon :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxAddSidonCard : ℝ) :=
  Real.komlos_sulyok_szemeredi_addSidon

/-- Komlós–Sulyok–Szemerédi multiplicative Sidon subset density bound. -/
theorem exists_const_mul_rpow_half_le_maxMulSidonCard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxMulSidonCard : ℝ) :=
  Real.exists_const_mul_rpow_half_le_maxMulSidonCard

/-- Combined Sidon lower bound pairing the energy bound with the square-root density bound. -/
theorem exists_const_max_rpow_energy_rpow_half_le_maxAddSidonCard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
      c * max ((#A : ℝ) ^ ((4 : ℝ) / 3) / (E[A] : ℝ) ^ ((1 : ℝ) / 3))
          ((#A : ℝ) ^ ((1 : ℝ) / 2)) ≤ (A.maxAddSidonCard : ℝ) := by
  obtain ⟨c₀, hc₀, hKSS⟩ := Real.komlos_sulyok_szemeredi_addSidon
  let c : ℝ := min (3 / 8) c₀
  have hc_pos : 0 < c := lt_min (by norm_num) hc₀
  refine ⟨c, hc_pos, fun A hA ↦ ?_⟩
  rw [mul_max_of_nonneg _ _ hc_pos.le]
  refine max_le ?_
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hKSS A))
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left (3 / 8 : ℝ) c₀)
    (by positivity)) (by positivity)).trans (maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy hA)

/-- Crossover `(#A) ^ (1 / 2) ≤ (#A) ^ (4 / 3) / E[A] ^ (1 / 3) ↔ E[A] ≤ (#A) ^ (5 / 2)`. -/
theorem rpow_half_le_rpow_four_thirds_div_addEnergy_iff {A : Finset ℝ} (hA : A.Nonempty) :
    (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (#A : ℝ) ^ ((4 : ℝ) / 3) / (E[A] : ℝ) ^ ((1 : ℝ) / 3) ↔
      (E[A] : ℝ) ≤ (#A : ℝ) ^ ((5 : ℝ) / 2) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hE_pos : (0 : ℝ) < (E[A] : ℝ) := by exact_mod_cast Finset.addEnergy_self_pos hA
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hE_pos _), ← le_div_iff₀' (Real.rpow_pos_of_pos hA_pos _),
    ← Real.rpow_sub hA_pos]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpow := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 3 by norm_num)
    rw [← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hA_pos.le] at hpow
    norm_num at hpow; exact hpow
  · have hpow := Real.rpow_le_rpow hE_pos.le h (show (0 : ℝ) ≤ (1 : ℝ) / 3 by norm_num)
    rw [← Real.rpow_mul hA_pos.le] at hpow; norm_num at hpow; exact hpow

/-- Combined multiplicative Sidon lower bound pairing the energy and square-root bounds. -/
theorem exists_const_max_rpow_mulEnergy_rpow_half_le_maxMulSidonCard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, A.Nonempty →
      c * max ((#A : ℝ) ^ ((4 : ℝ) / 3) / (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3))
          ((#A : ℝ) ^ ((1 : ℝ) / 2)) ≤ (A.maxMulSidonCard : ℝ) := by
  obtain ⟨c₀, hc₀, hKSS⟩ := Real.exists_const_mul_rpow_half_le_maxMulSidonCard
  let c : ℝ := min (1 / 8) c₀
  have hc_pos : 0 < c := lt_min (by norm_num) hc₀
  refine ⟨c, hc_pos, fun A hA ↦ ?_⟩
  rw [mul_max_of_nonneg _ _ hc_pos.le]
  refine max_le ?_
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hKSS A))
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left (1 / 8 : ℝ) c₀)
    (by positivity)) (by positivity)).trans (maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy hA)

/-- Crossover `(#A) ^ (1 / 2) ≤ (#A) ^ (4 / 3) / Eₘ[A] ^ (1 / 3) ↔ Eₘ[A] ≤ (#A) ^ (5 / 2)`. -/
theorem rpow_half_le_rpow_four_thirds_div_mulEnergy_iff {A : Finset ℝ} (hA : A.Nonempty) :
    (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (#A : ℝ) ^ ((4 : ℝ) / 3) / (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) ↔
      (Eₘ[A] : ℝ) ≤ (#A : ℝ) ^ ((5 : ℝ) / 2) := by
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast card_pos.mpr hA
  have := card_pos.mpr hA
  have := Finset.le_mulEnergy_self (s := A)
  have hE_pos : (0 : ℝ) < (Eₘ[A] : ℝ) := by exact_mod_cast (show 1 ≤ Eₘ[A] by nlinarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hE_pos _), ← le_div_iff₀' (Real.rpow_pos_of_pos hA_pos _),
    ← Real.rpow_sub hA_pos]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpow := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 3 by norm_num)
    rw [← Real.rpow_mul hE_pos.le, ← Real.rpow_mul hA_pos.le] at hpow
    norm_num at hpow; exact hpow
  · have hpow := Real.rpow_le_rpow hE_pos.le h (show (0 : ℝ) ≤ (1 : ℝ) / 3 by norm_num)
    rw [← Real.rpow_mul hA_pos.le] at hpow; norm_num at hpow; exact hpow

end Papers.arxiv_2103_13066

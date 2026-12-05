module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel B. Branco, Isabel Colaço, Ignacio
   Ojeda, "The Frobenius Problem for Generalized Repunit Numerical Semigroups",
   arXiv:2112.01106, https://arxiv.org/abs/2112.01106, DOI:
   https://doi.org/10.1007/s00009-022-02233-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2112_01106.Defs
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# Defining Matrix, Relation Lattice, and Toric Ideal of Generalized Repunit Semigroups

This module formalizes the presentation, relation matrix `A`, relation lattice `ℒ ⊆ ℤ^n`,
maximal minors, quotient group `ℤ^n / ℒ`, monoid congruence, and toric ideal results at the end
of Section 2 (`\label{Sect2}`, following `\label{lema10}` through `\label{cor11}`) of Branco,
Colaço, and Ojeda, *The Frobenius problem for generalized repunit numerical semigroups*
(`arXiv:2112.01106`).

## Main declarations

- `Papers.arxiv_2112_01106.relationMatrix`, `Papers.arxiv_2112_01106.relationSubmodule`,
  `Papers.arxiv_2112_01106.relationLattice`, `Papers.arxiv_2112_01106.latticeAddCon`: the
  `(n - 1) × n` integer relation matrix `A`, the submodule and subgroup `ℒ ≤ ℤ^n` spanned by its
  rows, and the associated additive congruence on `Fin n → ℕ`.
- `Papers.arxiv_2112_01106.relationMatrix_mulVec_gen`,
  `Papers.arxiv_2112_01106.dotProduct_gen_eq_zero_of_mem_relationLattice`,
  `Papers.arxiv_2112_01106.lemma10_relation_mem_relationLattice`: kernel and syzygy membership
  properties.
- `Papers.arxiv_2112_01106.det_relationMatrix_submatrix`: closed formula
  `(-1)^(n - 1 - k) * a_{k+1}` for every maximal minor of `A`.
- `Papers.arxiv_2112_01106.erratum_maximalMinor_two_three_one`: witness `(b, n, a) = (2, 3, 1)`
  showing the maximal minors are `+7, -8, +10` rather than `-a_1, a_2, -a_3`.
- `Papers.arxiv_2112_01106.relationQuotientAddEquiv`,
  `Papers.arxiv_2112_01106.isAddTorsionFree_relationQuotient_iff`,
  `Papers.arxiv_2112_01106.finrank_relationSubmodule`,
  `Papers.arxiv_2112_01106.finrank_relationQuotient`: explicit decomposition
  `(Fin n → ℤ) ⧸ ℒ ≃+ ℤ × ZMod (gcd(r_b(n), a))`, torsion-freeness criterion, `rank(ℒ) = n - 1`,
  and `rank(ℤ^n / ℒ) = 1`.
- `Papers.arxiv_2112_01106.erratum_quotient_rank_two_three_one`: witness `(b, n, a) = (2, 3, 1)`
  showing `rank(ℤ^n / ℒ) = 1 ≠ n - 1`.
- `Papers.arxiv_2112_01106.grepunitSemigroupEquivAddConQuotient`,
  `Papers.arxiv_2112_01106.toricIdeal_grepunitGen_eq_span`: monoid isomorphism
  `S_a(b, n) ≃+ ℕ^n / ℒ` and binomial presentation of the toric ideal `I_ℒ` (`cor11`).
- `Papers.arxiv_2112_01106.erratum_nonhomogeneous_not_involving_x1`,
  `Papers.arxiv_2112_01106.eq_zero_of_latticeAddCon_not_zero`: counterexample
  `(b, n, a) = (2, 3, 1)` refuting homogeneity of `I_ℒ`-binomials avoiding `x_1` for `n ≥ 3`, and
  proof for `n = 2`.

## Source correspondence

- `arXiv:2112.01106`, Section 2 (`\label{Sect2}` after `\label{lema10}`):
  - Relation matrix `A` and lattice `ℒ`: `Papers.arxiv_2112_01106.relationMatrix`,
    `Papers.arxiv_2112_01106.relationSubmodule`, `Papers.arxiv_2112_01106.relationLattice`,
    `Papers.arxiv_2112_01106.relationMatrix_mulVec_gen`,
    `Papers.arxiv_2112_01106.vecMul_relationMatrix_mulVec_gen`,
    `Papers.arxiv_2112_01106.lemma10_relation_mem_relationLattice`.
  - Maximal minors of `A`: `Papers.arxiv_2112_01106.det_relationMatrix_submatrix`.
  - Structure, rank, and torsion-freeness of `ℤ^n / ℒ`:
    `Papers.arxiv_2112_01106.relationQuotientAddEquiv`,
    `Papers.arxiv_2112_01106.isAddTorsionFree_relationQuotient_iff`,
    `Papers.arxiv_2112_01106.finrank_relationSubmodule`,
    `Papers.arxiv_2112_01106.finrank_relationQuotient`.
  - Congruence monoid isomorphism: `Papers.arxiv_2112_01106.latticeAddCon`,
    `Papers.arxiv_2112_01106.grepunitSemigroupEquivAddConQuotient`.
  - `\label{cor11}` (`\label{ecu1}`): `Papers.arxiv_2112_01106.toricIdeal_grepunitGen_eq_span`.

## Formalization notes

Three statement discrepancies in Section 2 (`arXiv:2112.01106`, lines 195 and 205) are documented
with counterexamples on parameters `(b, n, a) = (2, 3, 1)`:
- `erratum_maximalMinor_two_three_one`: maximal minors of `A` have signs
  `(-1)^(n - 1 - k) * a_{k+1}` rather than `(-1)^(k + 1) * a_{k+1}`
  (`7, -8, 10` at `(2, 3, 1)`).
- `erratum_quotient_rank_two_three_one`: `ℤ^n / ℒ` has rank `1` (while `ℒ` has rank `n - 1`),
  rather than `rank(ℤ^n / ℒ) = n - 1`.
- `erratum_nonhomogeneous_not_involving_x1`: binomials in `I_ℒ` avoiding `x_1` need not be
  homogeneous when `n ≥ 3` (`x_2^5 - x_3^4 ∈ I_ℒ` for `(2, 3, 1)`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2112_01106

section MatrixAndLattice

/-- The `(n - 1) × n` integer relation matrix `A` encoding the consecutive generator syzygies
of `S_a(b, n)`. -/
def relationMatrix (b n a : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℤ :=
  Matrix.of fun r c ↦
    (if c.1 = 0 ∧ r.1 = n - 2 then (a : ℤ) + 1 else 0) +
      (if c.1 = r.1 then (b : ℤ) else 0) +
      (if c.1 = r.1 + 1 then -((b : ℤ) + 1) else 0) +
      (if c.1 = r.1 + 2 then (1 : ℤ) else 0)

/-- Definitional unfolding of `relationMatrix`. -/
theorem relationMatrix_def (b n a : ℕ) :
    relationMatrix b n a =
      Matrix.of fun r c ↦
        (if c.1 = 0 ∧ r.1 = n - 2 then (a : ℤ) + 1 else 0) +
          (if c.1 = r.1 then (b : ℤ) else 0) +
          (if c.1 = r.1 + 1 then -((b : ℤ) + 1) else 0) +
          (if c.1 = r.1 + 2 then (1 : ℤ) else 0) :=
  rfl

/-- Entry evaluation of `relationMatrix`. -/
@[simp, grind =]
theorem relationMatrix_apply (b n a : ℕ) (r : Fin (n - 1)) (c : Fin n) :
    relationMatrix b n a r c =
      (if c.1 = 0 ∧ r.1 = n - 2 then (a : ℤ) + 1 else 0) +
        (if c.1 = r.1 then (b : ℤ) else 0) +
        (if c.1 = r.1 + 1 then -((b : ℤ) + 1) else 0) +
        (if c.1 = r.1 + 2 then (1 : ℤ) else 0) :=
  rfl

/-- The integer submodule `ℒ ≤ ℤ^n` spanned by the rows of `relationMatrix b n a`. -/
def relationSubmodule (b n a : ℕ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range (relationMatrix b n a).row)

/-- Definitional unfolding of `relationSubmodule`. -/
theorem relationSubmodule_def (b n a : ℕ) :
    relationSubmodule b n a = Submodule.span ℤ (Set.range (relationMatrix b n a).row) :=
  rfl

/-- The relation lattice `ℒ ≤ ℤ^n` as an additive subgroup, spanned by the rows of
`relationMatrix b n a`. -/
def relationLattice (b n a : ℕ) : AddSubgroup (Fin n → ℤ) :=
  (relationSubmodule b n a).toAddSubgroup

/-- Definitional unfolding of `relationLattice`. -/
theorem relationLattice_def (b n a : ℕ) :
    relationLattice b n a = (relationSubmodule b n a).toAddSubgroup :=
  rfl

/-- Membership equivalence between `relationLattice` and `relationSubmodule`. -/
@[simp, grind =]
theorem mem_relationLattice_iff {b n a : ℕ} {x : Fin n → ℤ} :
    x ∈ relationLattice b n a ↔ x ∈ relationSubmodule b n a :=
  Iff.rfl

/-- Every row of `relationMatrix b n a` belongs to `relationLattice b n a`. -/
theorem relationMatrix_row_mem_relationLattice (b n a : ℕ) (r : Fin (n - 1)) :
    (relationMatrix b n a).row r ∈ relationLattice b n a :=
  Submodule.subset_span ⟨r, rfl⟩

/-- The additive congruence relation on `Fin n → ℕ` induced by the relation lattice `ℒ ≤ ℤ^n`:
`u ~ v` if and only if `u - v ∈ ℒ`. -/
def latticeAddCon (b n a : ℕ) : AddCon (Fin n → ℕ) where
  r u v := (fun k ↦ (u k : ℤ) - (v k : ℤ)) ∈ relationLattice b n a
  iseqv :=
    { refl := fun u ↦ by
        have h0 : (fun k : Fin n ↦ (u k : ℤ) - (u k : ℤ)) = 0 := by ext; simp
        exact h0 ▸ (relationLattice b n a).zero_mem
      symm := fun {u v} h ↦ by
        have hneg : (fun k : Fin n ↦ (v k : ℤ) - (u k : ℤ)) =
            -(fun k : Fin n ↦ (u k : ℤ) - (v k : ℤ)) := by ext; simp [neg_sub]
        exact hneg ▸ (relationLattice b n a).neg_mem h
      trans := fun {u v w} huv hvw ↦ by
        have hadd : (fun k : Fin n ↦ (u k : ℤ) - (w k : ℤ)) =
            (fun k ↦ (u k : ℤ) - (v k : ℤ)) + (fun k ↦ (v k : ℤ) - (w k : ℤ)) := by
          ext; simp
        exact hadd ▸ (relationLattice b n a).add_mem huv hvw }
  add' := fun {u₁ v₁ u₂ v₂} h₁ h₂ ↦ by
    have hadd : (fun k : Fin n ↦ ((u₁ + u₂) k : ℤ) - ((v₁ + v₂) k : ℤ)) =
        (fun k ↦ (u₁ k : ℤ) - (v₁ k : ℤ)) + (fun k ↦ (u₂ k : ℤ) - (v₂ k : ℤ)) := by
      ext; simp; ring
    exact hadd ▸ (relationLattice b n a).add_mem h₁ h₂

/-- Definitional unfolding of `latticeAddCon`. -/
theorem latticeAddCon_def (b n a : ℕ) (u v : Fin n → ℕ) :
    latticeAddCon b n a u v ↔ (fun k ↦ (u k : ℤ) - (v k : ℤ)) ∈ relationLattice b n a :=
  Iff.rfl

/-- Congruence test for `latticeAddCon`. -/
@[simp, grind =]
theorem latticeAddCon_apply {b n a : ℕ} {u v : Fin n → ℕ} :
    latticeAddCon b n a u v ↔ (fun k ↦ (u k : ℤ) - (v k : ℤ)) ∈ relationLattice b n a :=
  Iff.rfl

/-- Every row of `relationMatrix b n a` annihilates the generator vector `(a_1, …, a_n)` when
`1 < n`. -/
theorem relationMatrix_mulVec_gen {b n a : ℕ} (hn : 1 < n) :
    relationMatrix b n a *ᵥ (fun c : Fin n ↦ (grepunitGen b n a (c.1 + 1) : ℤ)) = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, relationMatrix_apply]
  have hsum_add : ∀ f₁ f₂ f₃ f₄ : Fin n → ℤ,
      ∑ c : Fin n, (f₁ c + f₂ c + f₃ c + f₄ c) * (grepunitGen b n a (c.1 + 1) : ℤ) =
        ∑ c : Fin n, f₁ c * (grepunitGen b n a (c.1 + 1) : ℤ) +
          ∑ c : Fin n, f₂ c * (grepunitGen b n a (c.1 + 1) : ℤ) +
          ∑ c : Fin n, f₃ c * (grepunitGen b n a (c.1 + 1) : ℤ) +
          ∑ c : Fin n, f₄ c * (grepunitGen b n a (c.1 + 1) : ℤ) := by
    intro f₁ f₂ f₃ f₄
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsum_add]
  have h1 : (∑ c : Fin n, (if c.1 = 0 ∧ r.1 = n - 2 then (a : ℤ) + 1 else 0) *
        (grepunitGen b n a (c.1 + 1) : ℤ)) =
      if r.1 = n - 2 then ((a : ℤ) + 1) * (grepunitGen b n a 1 : ℤ) else 0 := by
    by_cases hr : r.1 = n - 2
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [hr]
      · intro c _ hc
        have hc0 : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h)
        simp [hc0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hr]
  have h2 : (∑ c : Fin n, (if c.1 = r.1 then (b : ℤ) else 0) *
        (grepunitGen b n a (c.1 + 1) : ℤ)) =
      (b : ℤ) * (grepunitGen b n a (r.1 + 1) : ℤ) := by
    rw [Finset.sum_eq_single ⟨r.1, by omega⟩]
    · simp
    · intro c _ hc
      have hcr : c.1 ≠ r.1 := fun h ↦ hc (Fin.ext h)
      simp [hcr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ c : Fin n, (if c.1 = r.1 + 1 then -((b : ℤ) + 1) else 0) *
        (grepunitGen b n a (c.1 + 1) : ℤ)) =
      -((b : ℤ) + 1) * (grepunitGen b n a (r.1 + 2) : ℤ) := by
    rw [Finset.sum_eq_single ⟨r.1 + 1, by omega⟩]
    · simp
    · intro c _ hc
      have hcr : c.1 ≠ r.1 + 1 := fun h ↦ hc (Fin.ext h)
      simp [hcr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ c : Fin n, (if c.1 = r.1 + 2 then (1 : ℤ) else 0) *
        (grepunitGen b n a (c.1 + 1) : ℤ)) =
      if r.1 < n - 2 then (grepunitGen b n a (r.1 + 3) : ℤ) else 0 := by
    by_cases hr : r.1 < n - 2
    · rw [Finset.sum_eq_single ⟨r.1 + 2, by omega⟩]
      · simp [hr]
      · intro c _ hc
        have hcr : c.1 ≠ r.1 + 2 := fun h ↦ hc (Fin.ext h)
        simp [hcr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ c : Fin n, c.1 ≠ r.1 + 2 := fun c ↦ by omega
      simp [hr, hzero]
  rw [h1, h2, h3, h4]
  by_cases hr : r.1 = n - 2
  · have hs1 : grepunitGen b n a (r.1 + 1) = grepunitGen b n a (n - 1) := by
      congr 1; omega
    have hs2 : grepunitGen b n a (r.1 + 2) = grepunitGen b n a n := by
      congr 1; omega
    rw [hs1, hs2]
    simp only [hr, ↓reduceIte, lt_self_iff_false, add_zero]
    have hadd_np1 : ((a : ℤ) + 1) * (grepunitGen b n a 1 : ℤ) =
        (grepunitGen b n a (n + 1) : ℤ) := by
      have hg := grepunitGen_add_left (i := 1) le_rfl b n a
      simp only [Nat.sub_self, pow_zero, mul_one] at hg
      have hgz : (grepunitGen b n a (n + 1) : ℤ) =
          (grepunitGen b n a 1 : ℤ) + (a : ℤ) * (grepunitGen b n a 1 : ℤ) := by
        exact_mod_cast hg
      linear_combination -hgz
    have hsyz := base_mul_grepunitGen_add (i := n - 1) (j := 2) (by omega) (by decide) b n a
    rw [show n - 1 + 2 = n + 1 by omega, show n + 1 - 1 = n by omega,
      show n - 1 + 1 = n by omega] at hsyz
    have hz : (b : ℤ) * (grepunitGen b n a (n - 1) : ℤ) + (grepunitGen b n a (n + 1) : ℤ) =
        (b : ℤ) * (grepunitGen b n a n : ℤ) + (grepunitGen b n a n : ℤ) := by
      exact_mod_cast hsyz
    linear_combination hadd_np1 + hz
  · have hrlt : r.1 < n - 2 := by omega
    simp only [hr, hrlt, ↓reduceIte, zero_add]
    have hsyz := base_mul_grepunitGen_add (i := r.1 + 1) (j := 2) (by omega) (by decide) b n a
    rw [show r.1 + 1 + 2 = r.1 + 3 by omega, show r.1 + 3 - 1 = r.1 + 2 by omega,
      show r.1 + 1 + 1 = r.1 + 2 by omega] at hsyz
    have hz : (b : ℤ) * (grepunitGen b n a (r.1 + 1) : ℤ) + (grepunitGen b n a (r.1 + 3) : ℤ) =
        (b : ℤ) * (grepunitGen b n a (r.1 + 2) : ℤ) + (grepunitGen b n a (r.1 + 2) : ℤ) := by
      exact_mod_cast hsyz
    linear_combination hz

/-- Every left multiplier `v : Fin (n - 1) → ℤ` gives `v ⬝ᵥ (A *ᵥ a_vec) = 0`. -/
theorem vecMul_relationMatrix_mulVec_gen {b n a : ℕ} (hn : 1 < n) (v : Fin (n - 1) → ℤ) :
    dotProduct v
      (relationMatrix b n a *ᵥ fun c : Fin n ↦ (grepunitGen b n a (c.1 + 1) : ℤ)) = 0 := by
  rw [relationMatrix_mulVec_gen hn, dotProduct_zero]

/-- Every vector in `relationLattice b n a` is orthogonal to `(a_1, …, a_n)` whenever
`1 < n`. -/
theorem dotProduct_gen_eq_zero_of_mem_relationLattice {b n a : ℕ} (hn : 1 < n)
    {x : Fin n → ℤ} (hx : x ∈ relationLattice b n a) :
    dotProduct x (fun c : Fin n ↦ (grepunitGen b n a (c.1 + 1) : ℤ)) = 0 := by
  rw [mem_relationLattice_iff, relationSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩
    exact congrFun (relationMatrix_mulVec_gen (b := b) (a := a) hn) r
  | zero => simp [zero_dotProduct]
  | add x y _ _ ihx ihy => rw [add_dotProduct, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [smul_dotProduct, ihx, smul_zero]

end MatrixAndLattice

section MaximalMinors

/-- Column-deletion embedding `Fin (n - 1) ↪ Fin n` skipping index `k : Fin n` (`1 ≤ n`). -/
def delColEmb {n : ℕ} (hn : 1 ≤ n) (k : Fin n) : Fin (n - 1) ↪ Fin n where
  toFun i := if h : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
  inj' i j hij := by
    ext
    dsimp only at hij
    split_ifs at hij with hi hj hj <;> simp only [Fin.ext_iff] at hij <;> omega

/-- Definitional unfolding of `delColEmb`. -/
theorem delColEmb_def {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (i : Fin (n - 1)) :
    delColEmb hn k i = if h : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩ :=
  rfl

/-- Evaluation of `delColEmb`. -/
@[simp, grind =]
theorem delColEmb_apply {n : ℕ} (hn : 1 ≤ n) (k : Fin n) (i : Fin (n - 1)) :
    (delColEmb hn k i).1 = if i.1 < k.1 then i.1 else i.1 + 1 := by
  rw [delColEmb_def]
  split_ifs <;> rfl

private theorem delColEmb_cast_eq_succAbove {m : ℕ} (k : Fin (m + 2)) (s : Fin (m + 1)) :
    delColEmb (by omega) k (Fin.cast (by omega : m + 1 = m + 2 - 1) s) = k.succAbove s := by
  ext
  simp only [delColEmb_apply, Fin.val_cast, Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.mpr h1) h2
  · exact absurd (Fin.lt_def.mp h2) h1
  · rfl

private def relationMatrixSucc (b m a : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 2)) ℤ :=
  (relationMatrix b (m + 2) a).submatrix (Fin.cast (by omega)) id

private def rowReduceMatrix (b m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun r c ↦
    if r = Fin.last m then (Nat.baseRepunit b (m + 1 - c.1) : ℤ)
    else if r = c then 1 else 0

private theorem rowReduceMatrix_isLowerTriangular (b m : ℕ) :
    (rowReduceMatrix b m).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := hij
  have hlast : i ≠ Fin.last m := fun h ↦ by
    subst h
    exact not_lt_of_ge (Fin.le_last j) hlt
  simp [rowReduceMatrix, hlast, hlt.ne]

private theorem det_rowReduceMatrix (b m : ℕ) : (rowReduceMatrix b m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (rowReduceMatrix_isLowerTriangular b m)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  by_cases hlast : i = Fin.last m
  · subst hlast
    simp [rowReduceMatrix]
  · simp [rowReduceMatrix, hlast]

private theorem rowReduceMatrix_mul_relationMatrix_of_lt {b m a : ℕ}
    {r : Fin (m + 1)} (hr : r ≠ Fin.last m) (c : Fin (m + 2)) :
    (rowReduceMatrix b m * relationMatrixSucc b m a) r c = relationMatrixSucc b m a r c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · simp [rowReduceMatrix, hr]
  · intro k _ hkr
    simp [rowReduceMatrix, hr, hkr.symm]
  · intro h; exact absurd (Finset.mem_univ r) h

private theorem rowReduce_sum_zero_last (b m a : ℕ) (c : Fin (m + 2)) :
    (∑ k : Fin (m + 1), if c.1 = 0 ∧ k.1 = m then
      (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * ((a : ℤ) + 1) else 0) =
      if c.1 = 0 then (a : ℤ) + 1 else 0 := by
  by_cases hc : c.1 = 0
  · rw [Finset.sum_eq_single (Fin.last m)]
    · simp [hc]
    · intro k _ hk
      have hkm : k.1 ≠ m := fun h ↦ hk (Fin.ext h)
      simp [hkm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hc]

private theorem rowReduce_sum_eq (b m : ℕ) (c : Fin (m + 2)) :
    (∑ k : Fin (m + 1), if c.1 = k.1 then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * (b : ℤ) else 0) =
      if c.1 < m + 1 then (Nat.baseRepunit b (m + 1 - c.1) : ℤ) * (b : ℤ) else 0 := by
  by_cases hc : c.1 < m + 1
  · rw [Finset.sum_eq_single ⟨c.1, hc⟩]
    · simp [hc]
    · intro k _ hk
      have hne : c.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hzero : ∀ k : Fin (m + 1), c.1 ≠ k.1 := fun k ↦ by have := k.isLt; omega
    simp [hc, hzero]

private theorem rowReduce_sum_succ (b m : ℕ) (c : Fin (m + 2)) :
    (∑ k : Fin (m + 1),
      if c.1 = k.1 + 1 then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * -((b : ℤ) + 1) else 0) =
      if c.1 = 0 then 0 else (Nat.baseRepunit b (m + 2 - c.1) : ℤ) * -((b : ℤ) + 1) := by
  by_cases hc : c.1 = 0
  · simp [hc]
  · have hlt : c.1 - 1 < m + 1 := by have := c.isLt; omega
    rw [Finset.sum_eq_single ⟨c.1 - 1, hlt⟩]
    · have h1 : c.1 = c.1 - 1 + 1 := by omega
      have h2 : m + 1 - (c.1 - 1) = m + 2 - c.1 := by omega
      simp [hc, ← h1, h2]
    · intro k _ hk
      have hne : c.1 ≠ k.1 + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem rowReduce_sum_succ2 (b m : ℕ) (c : Fin (m + 2)) :
    (∑ k : Fin (m + 1), if c.1 = k.1 + 2 then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * 1 else 0) =
      if c.1 ≤ 1 then 0 else (Nat.baseRepunit b (m + 3 - c.1) : ℤ) := by
  by_cases hc : c.1 ≤ 1
  · have hzero : ∀ k : Fin (m + 1), c.1 ≠ k.1 + 2 := fun k ↦ by omega
    simp [hc, hzero]
  · have hlt : c.1 - 2 < m + 1 := by have := c.isLt; omega
    rw [Finset.sum_eq_single ⟨c.1 - 2, hlt⟩]
    · have h1 : c.1 = c.1 - 2 + 2 := by omega
      have h2 : m + 1 - (c.1 - 2) = m + 3 - c.1 := by omega
      simp [hc, ← h1, h2]
    · intro k _ hk
      have hne : c.1 ≠ k.1 + 2 := fun h ↦ hk (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem rowReduceMatrix_mul_relationMatrix_last (b m a : ℕ) (c : Fin (m + 2)) :
    (rowReduceMatrix b m * relationMatrixSucc b m a) (Fin.last m) c =
      if c.1 = 0 then (grepunitGen b (m + 2) a 2 : ℤ)
      else if c.1 = 1 then -(grepunitGen b (m + 2) a 1 : ℤ)
      else 0 := by
  rw [Matrix.mul_apply]
  have hrep_step : ∀ l : ℕ,
      (Nat.baseRepunit b (l + 1) : ℤ) = 1 + (b : ℤ) * (Nat.baseRepunit b l : ℤ) := fun l ↦ by
    push_cast [Nat.baseRepunit_succ]; ring
  simp only [rowReduceMatrix, Matrix.of_apply, ↓reduceIte, relationMatrixSucc,
    Matrix.submatrix_apply, id_eq, relationMatrix_apply, Fin.val_cast, Nat.add_sub_cancel]
  have hsplit : ∀ k : Fin (m + 1),
      (Nat.baseRepunit b (m + 1 - k.1) : ℤ) *
          ((if c.1 = 0 ∧ k.1 = m then (a : ℤ) + 1 else 0) +
            (if c.1 = k.1 then (b : ℤ) else 0) +
            (if c.1 = k.1 + 1 then -((b : ℤ) + 1) else 0) +
            (if c.1 = k.1 + 2 then (1 : ℤ) else 0)) =
        (if c.1 = 0 ∧ k.1 = m then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * ((a : ℤ) + 1)
          else 0) +
        (if c.1 = k.1 then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * (b : ℤ) else 0) +
        (if c.1 = k.1 + 1 then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * -((b : ℤ) + 1) else 0) +
        (if c.1 = k.1 + 2 then (Nat.baseRepunit b (m + 1 - k.1) : ℤ) * 1 else 0) := by
    intro k; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [rowReduce_sum_zero_last, rowReduce_sum_eq, rowReduce_sum_succ, rowReduce_sum_succ2]
  rcases Nat.lt_trichotomy c.1 1 with hc0 | hc1 | hc2
  · have hc0' : c.1 = 0 := by omega
    rw [hc0']
    simp only [Nat.zero_lt_succ, Nat.sub_zero, Nat.zero_le, ↓reduceIte, add_zero]
    have hrec := hrep_step (m + 1)
    have ha2 : (grepunitGen b (m + 2) a 2 : ℤ) = (Nat.baseRepunit b (m + 2) : ℤ) + (a : ℤ) := by
      simp [grepunitGen_def]
    rw [ha2]
    linear_combination -hrec
  · rw [hc1]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · norm_num [grepunitGen_one, Nat.baseRepunit_succ]
      ring
    · have hlt : (1 : ℕ) < m + 1 := by omega
      simp only [one_ne_zero, ↓reduceIte, hlt, Nat.le_refl, zero_add, add_zero, grepunitGen_one]
      have hrec1 := hrep_step m
      have hrec2 := hrep_step (m + 1)
      rw [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
      linear_combination hrec2 - hrec1
  · have hc0' : c.1 ≠ 0 := by omega
    have hc1' : c.1 ≠ 1 := by omega
    have hnot : ¬ c.1 ≤ 1 := by omega
    simp only [hc0', hc1', hnot, ↓reduceIte, zero_add]
    rcases eq_or_lt_of_le (by have := c.isLt; omega : c.1 ≤ m + 1) with hcm | hcm
    · have hnotlt : ¬ c.1 < m + 1 := by omega
      simp only [hnotlt, ↓reduceIte, zero_add]
      rw [hcm, show m + 2 - (m + 1) = 1 by omega, show m + 3 - (m + 1) = 2 by omega]
      simp [Nat.baseRepunit_succ]
      ring
    · simp only [hcm, ↓reduceIte]
      have hrec1 := hrep_step (m + 1 - c.1)
      have hrec2 := hrep_step ((m + 1 - c.1) + 1)
      rw [show m + 2 - c.1 = (m + 1 - c.1) + 1 by omega,
        show m + 3 - c.1 = (m + 1 - c.1) + 2 by omega]
      linear_combination hrec2 - hrec1

private theorem det_relationMatrix_submatrix_zero (b m a : ℕ) :
    ((relationMatrixSucc b m a).submatrix id (0 : Fin (m + 2)).succAbove).det =
      (-1 : ℤ) ^ (m + 1) * (grepunitGen b (m + 2) a 1 : ℤ) := by
  let U := rowReduceMatrix b m
  let M₀ := (U * relationMatrixSucc b m a).submatrix id (0 : Fin (m + 2)).succAbove
  have hmul : M₀.det = ((relationMatrixSucc b m a).submatrix id
      (0 : Fin (m + 2)).succAbove).det := by
    have hsub : M₀ = U * (relationMatrixSucc b m a).submatrix id (0 : Fin (m + 2)).succAbove := by
      ext r s
      simp [M₀, Matrix.mul_apply]
    rw [hsub, Matrix.det_mul, det_rowReduceMatrix b m, one_mul]
  rw [← hmul, Matrix.det_succ_row M₀ (Fin.last m)]
  have hsingle : ∀ j : Fin (m + 1), j ≠ 0 →
      (-1 : ℤ) ^ ((Fin.last m : ℕ) + (j : ℕ)) * M₀ (Fin.last m) j *
        (M₀.submatrix (Fin.last m).succAbove j.succAbove).det = 0 := by
    intro j hj
    have hjc : ((0 : Fin (m + 2)).succAbove j).1 ≠ 0 ∧
        ((0 : Fin (m + 2)).succAbove j).1 ≠ 1 := by
      rw [Fin.succAbove_zero]
      have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      simp only [Fin.val_succ]
      omega
    have hzero : M₀ (Fin.last m) j = 0 := by
      simp only [M₀, U, Matrix.submatrix_apply, id_eq, rowReduceMatrix_mul_relationMatrix_last,
        hjc.1, hjc.2, ↓reduceIte]
    simp [hzero]
  rw [Finset.sum_eq_single 0 (fun j _ hj ↦ hsingle j hj)
    (fun h ↦ absurd (Finset.mem_univ 0) h)]
  have hlast0 : M₀ (Fin.last m) 0 = -(grepunitGen b (m + 2) a 1 : ℤ) := by
    simp [M₀, U, Matrix.submatrix_apply, Fin.succAbove_zero,
      rowReduceMatrix_mul_relationMatrix_last]
  let N := M₀.submatrix (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove
  have hN_tri : N.IsLowerTriangular := by
    intro i j hij
    have hi_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
    simp only [N, M₀, U, Matrix.submatrix_apply, id_eq, Fin.succAbove_last, Fin.succAbove_zero]
    rw [rowReduceMatrix_mul_relationMatrix_of_lt hi_last]
    have hij' : i.1 < j.1 := hij
    simp only [relationMatrixSucc, Matrix.submatrix_apply, id_eq, relationMatrix_apply,
      Fin.val_cast, Fin.val_castSucc, Fin.val_succ]
    have hj2 : j.1 + 1 + 1 ≠ i.1 := by omega
    have hj1 : j.1 + 1 ≠ i.1 := by omega
    have hj0 : j.1 ≠ i.1 := by omega
    simp [hj2, hj1, hj0]
  have hN_det : N.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular N hN_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hi_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
    simp only [N, M₀, U, Matrix.submatrix_apply, id_eq, Fin.succAbove_last, Fin.succAbove_zero]
    rw [rowReduceMatrix_mul_relationMatrix_of_lt hi_last]
    simp only [relationMatrixSucc, Matrix.submatrix_apply, id_eq, relationMatrix_apply,
      Fin.val_cast, Fin.val_castSucc, Fin.val_succ]
    have hi2 : i.1 + 1 + 1 ≠ i.1 := by omega
    simp [hi2]
  change (-1 : ℤ) ^ ((Fin.last m : ℕ) + ((0 : Fin (m + 1)) : ℕ)) *
      M₀ (Fin.last m) 0 * N.det = _
  rw [hlast0, hN_det, mul_one, Fin.val_last, Fin.val_zero, add_zero, pow_succ']
  ring

private theorem det_relationMatrixSucc_submatrix (b m a : ℕ) (k : Fin (m + 2)) :
    ((relationMatrixSucc b m a).submatrix id k.succAbove).det =
      (-1 : ℤ) ^ (m + 1 - k.1) * (grepunitGen b (m + 2) a (k.1 + 1) : ℤ) := by
  let v : Fin (m + 2) → ℤ := fun c ↦ (grepunitGen b (m + 2) a (c.1 + 1) : ℤ)
  let M : Matrix (Fin (m + 1)) (Fin (m + 2)) ℤ := relationMatrixSucc b m a * Matrix.diagonal v
  have hM_sum : ∀ i : Fin (m + 1), ∑ j : Fin (m + 2), M i j = 0 := by
    intro i
    have hi : i.1 < m + 2 - 1 := by have := i.isLt; omega
    have hm := congrFun (relationMatrix_mulVec_gen (b := b) (a := a) (by omega)) ⟨i.1, hi⟩
    simpa [M, relationMatrixSucc, Matrix.mul_diagonal, Matrix.mulVec, dotProduct] using hm
  have hdet_sub : ∀ j : Fin (m + 2),
      (M.submatrix id j.succAbove).det =
        ((relationMatrixSucc b m a).submatrix id j.succAbove).det *
          ∏ i : Fin (m + 1), v (j.succAbove i) := by
    intro j
    have hmat : M.submatrix id j.succAbove =
        (relationMatrixSucc b m a).submatrix id j.succAbove *
          Matrix.diagonal (v ∘ j.succAbove) := by
      ext r s
      simp [M, Matrix.mul_diagonal]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    rfl
  have hrel :=
    Matrix.submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det' M hM_sum k 0
  rw [hdet_sub k, hdet_sub 0] at hrel
  have hmul_prod :
      (v k * v 0) * (((relationMatrixSucc b m a).submatrix id k.succAbove).det *
          ∏ i : Fin (m + 1), v (k.succAbove i)) =
        (v k * v 0) * ((Int.negOnePow ((k : ℤ) - (0 : Fin (m + 2))) : ℤˣ) •
          (((relationMatrixSucc b m a).submatrix id (0 : Fin (m + 2)).succAbove).det *
            ∏ i : Fin (m + 1), v ((0 : Fin (m + 2)).succAbove i))) := by
    rw [hrel]
  have hprod_k : v k * ∏ i : Fin (m + 1), v (k.succAbove i) = ∏ c : Fin (m + 2), v c :=
    (Fin.prod_univ_succAbove v k).symm
  have hprod_0 : v 0 * ∏ i : Fin (m + 1), v ((0 : Fin (m + 2)).succAbove i) =
      ∏ c : Fin (m + 2), v c :=
    (Fin.prod_univ_succAbove v 0).symm
  have hP_ne : ∏ c : Fin (m + 2), v c ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro c _
    have hc : 0 < grepunitGen b (m + 2) a (c.1 + 1) := grepunitGen_pos (by omega) b a (c.1 + 1)
    exact Nat.cast_ne_zero.mpr hc.ne'
  have hv0_ne : v 0 ≠ 0 := by
    have h0 : 0 < grepunitGen b (m + 2) a 1 := grepunitGen_pos (by omega) b a 1
    exact Nat.cast_ne_zero.mpr h0.ne'
  have hlhs :
      (v k * v 0) * (((relationMatrixSucc b m a).submatrix id k.succAbove).det *
          ∏ i : Fin (m + 1), v (k.succAbove i)) =
        (∏ c : Fin (m + 2), v c) *
          (v 0 * ((relationMatrixSucc b m a).submatrix id k.succAbove).det) := by
    calc (v k * v 0) * (((relationMatrixSucc b m a).submatrix id k.succAbove).det *
            ∏ i : Fin (m + 1), v (k.succAbove i))
        = (v k * ∏ i : Fin (m + 1), v (k.succAbove i)) *
            (v 0 * ((relationMatrixSucc b m a).submatrix id k.succAbove).det) := by ring
      _ = (∏ c : Fin (m + 2), v c) *
            (v 0 * ((relationMatrixSucc b m a).submatrix id k.succAbove).det) := by
          rw [hprod_k]
  have hrhs :
      (v k * v 0) * ((Int.negOnePow ((k : ℤ) - (0 : Fin (m + 2))) : ℤˣ) •
          (((relationMatrixSucc b m a).submatrix id (0 : Fin (m + 2)).succAbove).det *
            ∏ i : Fin (m + 1), v ((0 : Fin (m + 2)).succAbove i))) =
        (∏ c : Fin (m + 2), v c) *
          (v 0 * ((-1 : ℤ) ^ (m + 1 - k.1) * v k)) := by
    have hsign : (Int.negOnePow ((k : ℤ) - ((0 : Fin (m + 2)) : ℤ)) : ℤ) = (-1 : ℤ) ^ k.1 := by
      simp [Int.coe_negOnePow_natCast]
    have hz := det_relationMatrix_submatrix_zero b m a
    have hsign_mul : (-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ (m + 1 - k.1) := by
      have hk_le : k.1 ≤ m + 1 := by omega
      have hsq : (-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ k.1 = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ (m + 1)
          = (-1 : ℤ) ^ k.1 * ((-1 : ℤ) ^ (m + 1 - k.1 + k.1)) := by congr 2; omega
        _ = (-1 : ℤ) ^ k.1 * ((-1 : ℤ) ^ (m + 1 - k.1) * (-1 : ℤ) ^ k.1) := by rw [pow_add]
        _ = (-1 : ℤ) ^ (m + 1 - k.1) * ((-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ k.1) := by ring
        _ = (-1 : ℤ) ^ (m + 1 - k.1) := by rw [hsq, mul_one]
    rw [Units.smul_def, hsign, hz]
    calc (v k * v 0) * ((-1 : ℤ) ^ k.1 *
            ((-1 : ℤ) ^ (m + 1) * (grepunitGen b (m + 2) a 1 : ℤ) *
              ∏ i : Fin (m + 1), v ((0 : Fin (m + 2)).succAbove i)))
        = (v 0 * ∏ i : Fin (m + 1), v ((0 : Fin (m + 2)).succAbove i)) *
            ((grepunitGen b (m + 2) a 1 : ℤ) *
              (((-1 : ℤ) ^ k.1 * (-1 : ℤ) ^ (m + 1)) * v k)) := by ring
      _ = (∏ c : Fin (m + 2), v c) * (v 0 * ((-1 : ℤ) ^ (m + 1 - k.1) * v k)) := by
          rw [hprod_0, hsign_mul]; rfl
  rw [hlhs, hrhs] at hmul_prod
  exact mul_left_cancel₀ hv0_ne (mul_left_cancel₀ hP_ne hmul_prod)

/-- Every maximal minor of `relationMatrix b n a` (`1 < n`) obtained by deleting column `k : Fin n`
equals `(-1)^(n - 1 - k.1) * a_{k+1}`. -/
theorem det_relationMatrix_submatrix {b n a : ℕ} (hn : 1 < n) (k : Fin n) :
    ((relationMatrix b n a).submatrix id (delColEmb (by omega) k)).det =
      (-1 : ℤ) ^ (n - 1 - k.1) * (grepunitGen b n a (k.1 + 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let e : Fin (m + 1) ≃ Fin (m + 2 - 1) := finCongr (by omega : m + 1 = m + 2 - 1)
  have hsub : ((relationMatrix b (m + 2) a).submatrix id (delColEmb (by omega) k)).submatrix e e =
      (relationMatrixSucc b m a).submatrix id k.succAbove := by
    ext r s
    simp only [Matrix.submatrix_apply, id_eq, relationMatrixSucc, e, finCongr_apply,
      delColEmb_cast_eq_succAbove]
  have hdet := Matrix.det_submatrix_equiv_self e
    ((relationMatrix b (m + 2) a).submatrix id (delColEmb (by omega) k))
  rw [hsub, det_relationMatrixSucc_submatrix] at hdet
  have hexp : m + 2 - 1 - k.1 = m + 1 - k.1 := by omega
  rw [hexp, ← hdet]

/-- Maximal minor of `relationMatrix b (m + 2) a` deleting column `k : Fin (m + 2)` via
`Fin.succAbove`. -/
theorem det_relationMatrix_submatrix_succAbove (b m a : ℕ) (k : Fin (m + 2)) :
    ((relationMatrix b (m + 2) a).submatrix (Fin.cast (by omega)) k.succAbove).det =
      (-1 : ℤ) ^ (m + 1 - k.1) * (grepunitGen b (m + 2) a (k.1 + 1) : ℤ) := by
  change ((relationMatrixSucc b m a).submatrix id k.succAbove).det = _
  exact det_relationMatrixSucc_submatrix b m a k

/-- Counterexample showing that the maximal minors of `relationMatrix b n a` do not in general
have signs `(-1)^(k + 1)`: for `(b, n, a) = (2, 3, 1)` (satisfying `1 < 2`, `1 < 3`, `0 < 1`,
and `gcd(r_2(3), 1) = 1`), deleting column `k ∈ {0, 1, 2}` yields `[7, -8, 10]` rather than
`[-7, 8, -10]`, and in particular the `k = 0` minor disagrees with
`(-1)^(0 + 1) * grepunitGen 2 3 1 1`. -/
theorem erratum_maximalMinor_two_three_one :
    1 < 2 ∧ 1 < 3 ∧ 0 < 1 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 1 ∧
      ([0, 1, 2] : List (Fin 3)).map
          (fun k ↦ ((relationMatrix 2 3 1).submatrix id (delColEmb (by decide) k)).det) =
        [7, -8, 10] ∧
      ([0, 1, 2] : List (Fin 3)).map
          (fun k ↦ (-1 : ℤ) ^ (k.1 + 1) * (grepunitGen 2 3 1 (k.1 + 1) : ℤ)) =
        [-7, 8, -10] ∧
      ((relationMatrix 2 3 1).submatrix id (delColEmb (by decide) (0 : Fin 3))).det ≠
        (-1 : ℤ) ^ (0 + 1) * (grepunitGen 2 3 1 (0 + 1) : ℤ) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · decide
  · simp [grepunitGen_def]
  · decide

end MaximalMinors

section QuotientRankAndTorsionFree

/-- Canonical projection `Fin n → ℤ → ℤ × ℤ` extracting coefficients along `(e_0, e_1)` modulo
the first `n - 2` rows of `relationMatrix b n a`. -/
def reduceCoord (b n : ℕ) : (Fin n → ℤ) →+ ℤ × ℤ where
  toFun x :=
    (∑ k : Fin n, (1 - (Nat.baseRepunit b k.1 : ℤ)) * x k,
      ∑ k : Fin n, (Nat.baseRepunit b k.1 : ℤ) * x k)
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp [mul_add, Finset.sum_add_distrib]

/-- Definitional unfolding of `reduceCoord`. -/
theorem reduceCoord_def (b n : ℕ) (x : Fin n → ℤ) :
    reduceCoord b n x =
      (∑ k : Fin n, (1 - (Nat.baseRepunit b k.1 : ℤ)) * x k,
        ∑ k : Fin n, (Nat.baseRepunit b k.1 : ℤ) * x k) :=
  rfl

/-- Evaluation of `reduceCoord` on a single standard basis vector `Pi.single k 1`. -/
@[simp, grind =]
theorem reduceCoord_single (b n : ℕ) (k : Fin n) :
    reduceCoord b n (Pi.single k (1 : ℤ)) =
      (1 - (Nat.baseRepunit b k.1 : ℤ), (Nat.baseRepunit b k.1 : ℤ)) := by
  ext <;> simp [reduceCoord_def, Pi.single_apply]

private theorem relationMatrix_row_lt_eq {b n a : ℕ} {r : Fin (n - 1)} (hr : r.1 < n - 2) :
    (relationMatrix b n a).row r =
      (b : ℤ) • Pi.single (⟨r.1, by omega⟩ : Fin n) (1 : ℤ) -
        ((b : ℤ) + 1) • Pi.single (⟨r.1 + 1, by omega⟩ : Fin n) (1 : ℤ) +
        Pi.single (⟨r.1 + 2, by omega⟩ : Fin n) (1 : ℤ) := by
  ext c
  simp only [Matrix.row_apply, relationMatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Fin.ext_iff]
  have hne : r.1 ≠ n - 2 := by omega
  simp only [hne, and_false, ↓reduceIte, zero_add]
  split_ifs <;> omega

/-- Every vector `x : Fin n → ℤ` reduces modulo `relationLattice b n a` to
`(reduceCoord b n x).1 • e_0 + (reduceCoord b n x).2 • e_1` when `1 < n`. -/
theorem sub_reduceCoord_mem_relationLattice {b n a : ℕ} (hn : 1 < n) (x : Fin n → ℤ) :
    x - (reduceCoord b n x).1 • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
        (reduceCoord b n x).2 • Pi.single (⟨1, hn⟩ : Fin n) 1 ∈
      relationLattice b n a := by
  let e₀ : Fin n → ℤ := Pi.single (⟨0, by omega⟩ : Fin n) 1
  let e₁ : Fin n → ℤ := Pi.single (⟨1, hn⟩ : Fin n) 1
  have hsingle : ∀ k : ℕ, ∀ hk : k < n,
      ((Pi.single (⟨k, hk⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) -
          (1 - (Nat.baseRepunit b k : ℤ)) • e₀ -
          (Nat.baseRepunit b k : ℤ) • e₁) ∈ relationLattice b n a := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases lt_trichotomy k 1 with hk0 | hk1 | hk2
      · have hk_eq : k = 0 := by omega
        subst hk_eq
        simp [e₀, (relationLattice b n a).zero_mem]
      · subst hk1
        simp [e₁, (relationLattice b n a).zero_mem]
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        have hr0 := ih r (by omega) (by omega)
        have hr1 := ih (r + 1) (by omega) (by omega)
        have hr_lt1 : r < n - 1 := by omega
        have hr_lt2 : r < n - 2 := by omega
        have hrow : (relationMatrix b n a).row ⟨r, hr_lt1⟩ ∈ relationLattice b n a :=
          relationMatrix_row_mem_relationLattice b n a ⟨r, hr_lt1⟩
        rw [relationMatrix_row_lt_eq (b := b) (a := a) (r := ⟨r, hr_lt1⟩) hr_lt2] at hrow
        have hcomb := (relationLattice b n a).sub_mem hrow
          ((relationLattice b n a).sub_mem
            (by rw [mem_relationLattice_iff]; exact Submodule.smul_mem _ (b : ℤ) hr0)
            (by rw [mem_relationLattice_iff]; exact Submodule.smul_mem _ ((b : ℤ) + 1) hr1))
        have hrep1 : (Nat.baseRepunit b (r + 1) : ℤ) =
            1 + (b : ℤ) * (Nat.baseRepunit b r : ℤ) := by
          push_cast [Nat.baseRepunit_succ]; ring
        have hrep2 : (Nat.baseRepunit b (r + 2) : ℤ) =
            1 + (b : ℤ) * (Nat.baseRepunit b (r + 1) : ℤ) := by
          push_cast [Nat.baseRepunit_succ]; ring
        have heq_vec :
            ((b : ℤ) • (Pi.single (⟨r, by omega⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) -
                ((b : ℤ) + 1) • (Pi.single (⟨r + 1, by omega⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) +
                (Pi.single (⟨r + 2, hk⟩ : Fin n) (1 : ℤ) : Fin n → ℤ)) -
              ((b : ℤ) • ((Pi.single (⟨r, by omega⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) -
                  (1 - (Nat.baseRepunit b r : ℤ)) • e₀ -
                  (Nat.baseRepunit b r : ℤ) • e₁) -
                ((b : ℤ) + 1) • ((Pi.single (⟨r + 1, by omega⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) -
                  (1 - (Nat.baseRepunit b (r + 1) : ℤ)) • e₀ -
                  (Nat.baseRepunit b (r + 1) : ℤ) • e₁)) =
              (Pi.single (⟨r + 2, hk⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) -
                (1 - (Nat.baseRepunit b (r + 2) : ℤ)) • e₀ -
                (Nat.baseRepunit b (r + 2) : ℤ) • e₁ := by
          ext c
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            e₀, e₁]
          rw [hrep2, hrep1]
          ring
        rwa [← heq_vec]
  have hsum_mem :
      (∑ k : Fin n, x k • ((Pi.single k (1 : ℤ) : Fin n → ℤ) -
          (1 - (Nat.baseRepunit b k.1 : ℤ)) • e₀ -
          (Nat.baseRepunit b k.1 : ℤ) • e₁)) ∈
        relationLattice b n a := by
    refine (relationLattice b n a).sum_mem fun k _ ↦ ?_
    rw [mem_relationLattice_iff]
    exact Submodule.smul_mem _ (x k) (hsingle k.1 k.2)
  have h_id :
      (∑ k : Fin n, x k • ((Pi.single k (1 : ℤ) : Fin n → ℤ) -
          (1 - (Nat.baseRepunit b k.1 : ℤ)) • e₀ -
          (Nat.baseRepunit b k.1 : ℤ) • e₁)) =
        x - (reduceCoord b n x).1 • e₀ - (reduceCoord b n x).2 • e₁ := by
    ext c
    have hsum_single : (∑ k : Fin n, x k * (Pi.single k (1 : ℤ) : Fin n → ℤ) c) = x c := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc
        simp [hkc]
      · intro h; exact absurd (Finset.mem_univ c) h
    have h1 : (∑ k : Fin n, x k * ((1 - (Nat.baseRepunit b k.1 : ℤ)) * e₀ c)) =
        (∑ k : Fin n, (1 - (Nat.baseRepunit b k.1 : ℤ)) * x k) * e₀ c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k : Fin n, x k * ((Nat.baseRepunit b k.1 : ℤ) * e₁ c)) =
        (∑ k : Fin n, (Nat.baseRepunit b k.1 : ℤ) * x k) * e₁ c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, reduceCoord_def,
      mul_sub, Finset.sum_sub_distrib, hsum_single, h1, h2]
  rwa [← h_id]

/-- `reduceCoord` maps rows `r < n - 2` of `relationMatrix b n a` to `(0, 0)`. -/
theorem reduceCoord_relationMatrix_row_lt (b n a : ℕ) {r : Fin (n - 1)} (hr : r.1 < n - 2) :
    reduceCoord b n ((relationMatrix b n a).row r) = 0 := by
  have hrep1 : (Nat.baseRepunit b (r.1 + 1) : ℤ) =
      1 + (b : ℤ) * (Nat.baseRepunit b r.1 : ℤ) := by
    push_cast [Nat.baseRepunit_succ]; ring
  have hrep2 : (Nat.baseRepunit b (r.1 + 2) : ℤ) =
      1 + (b : ℤ) * (Nat.baseRepunit b (r.1 + 1) : ℤ) := by
    push_cast [Nat.baseRepunit_succ]; ring
  have hsmul : ∀ (c : ℤ) (v : Fin n → ℤ), reduceCoord b n (c • v) = c • reduceCoord b n v := by
    intro c v
    ext <;> simp only [reduceCoord_def, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [relationMatrix_row_lt_eq hr, map_add, map_sub, hsmul, hsmul,
    reduceCoord_single, reduceCoord_single, reduceCoord_single]
  ext <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  · linear_combination hrep1 - hrep2
  · linear_combination -hrep1 + hrep2

/-- `reduceCoord` maps the last row `r = n - 2` of `relationMatrix b n a` to `(a_2, -a_1)`. -/
theorem reduceCoord_relationMatrix_lastRow {b n a : ℕ} (hn : 1 < n) :
    reduceCoord b n ((relationMatrix b n a).row ⟨n - 2, by omega⟩) =
      ((grepunitGen b n a 2 : ℤ), -(grepunitGen b n a 1 : ℤ)) := by
  have hsplit : ∀ k : Fin n,
      (relationMatrix b n a).row ⟨n - 2, by omega⟩ k =
        (if k.1 = 0 then (a : ℤ) + 1 else 0) +
          (if k.1 = n - 2 then (b : ℤ) else 0) +
          (if k.1 = n - 1 then -((b : ℤ) + 1) else 0) := by
    intro k
    simp only [Matrix.row_apply, relationMatrix_apply]
    have h1 : n - 2 + 1 = n - 1 := by omega
    have h2 : ¬ k.1 = n - 2 + 2 := by omega
    simp [h1, h2]
  have hrep_n1 : (Nat.baseRepunit b (n - 1) : ℤ) =
      1 + (b : ℤ) * (Nat.baseRepunit b (n - 2) : ℤ) := by
    have heq : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [heq, Nat.baseRepunit_succ]
    push_cast; ring
  have hrep_n : (Nat.baseRepunit b n : ℤ) =
      1 + (b : ℤ) * (Nat.baseRepunit b (n - 1) : ℤ) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.baseRepunit_succ]
    push_cast; ring
  have ha1 : (grepunitGen b n a 1 : ℤ) = (Nat.baseRepunit b n : ℤ) := by
    simp [grepunitGen_one]
  have ha2 : (grepunitGen b n a 2 : ℤ) = (Nat.baseRepunit b n : ℤ) + (a : ℤ) := by
    simp [grepunitGen_def]
  ext
  · simp only [reduceCoord_def, hsplit]
    have hmul : ∀ k : Fin n,
        (1 - (Nat.baseRepunit b k.1 : ℤ)) *
            ((if k.1 = 0 then (a : ℤ) + 1 else 0) +
              (if k.1 = n - 2 then (b : ℤ) else 0) +
              (if k.1 = n - 1 then -((b : ℤ) + 1) else 0)) =
          (if k.1 = 0 then (1 - (Nat.baseRepunit b k.1 : ℤ)) * ((a : ℤ) + 1) else 0) +
          (if k.1 = n - 2 then (1 - (Nat.baseRepunit b k.1 : ℤ)) * (b : ℤ) else 0) +
          (if k.1 = n - 1 then (1 - (Nat.baseRepunit b k.1 : ℤ)) * -((b : ℤ) + 1) else 0) := by
      intro k; split_ifs <;> ring
    simp_rw [hmul, Finset.sum_add_distrib]
    have hs0 : (∑ k : Fin n, if k.1 = 0 then
        (1 - (Nat.baseRepunit b k.1 : ℤ)) * ((a : ℤ) + 1) else 0) = (a : ℤ) + 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp +contextual [Fin.ext_iff]
    have hs1 : (∑ k : Fin n, if k.1 = n - 2 then
        (1 - (Nat.baseRepunit b k.1 : ℤ)) * (b : ℤ) else 0) =
        (1 - (Nat.baseRepunit b (n - 2) : ℤ)) * (b : ℤ) := by
      rw [Finset.sum_eq_single ⟨n - 2, by omega⟩] <;> simp +contextual [Fin.ext_iff]
    have hs2 : (∑ k : Fin n, if k.1 = n - 1 then
        (1 - (Nat.baseRepunit b k.1 : ℤ)) * -((b : ℤ) + 1) else 0) =
        (1 - (Nat.baseRepunit b (n - 1) : ℤ)) * -((b : ℤ) + 1) := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] <;> simp +contextual [Fin.ext_iff]
    rw [hs0, hs1, hs2, ha2]
    linear_combination hrep_n1 - hrep_n
  · simp only [reduceCoord_def, hsplit]
    have hmul : ∀ k : Fin n,
        (Nat.baseRepunit b k.1 : ℤ) *
            ((if k.1 = 0 then (a : ℤ) + 1 else 0) +
              (if k.1 = n - 2 then (b : ℤ) else 0) +
              (if k.1 = n - 1 then -((b : ℤ) + 1) else 0)) =
          (if k.1 = 0 then (Nat.baseRepunit b k.1 : ℤ) * ((a : ℤ) + 1) else 0) +
          (if k.1 = n - 2 then (Nat.baseRepunit b k.1 : ℤ) * (b : ℤ) else 0) +
          (if k.1 = n - 1 then (Nat.baseRepunit b k.1 : ℤ) * -((b : ℤ) + 1) else 0) := by
      intro k; split_ifs <;> ring
    simp_rw [hmul, Finset.sum_add_distrib]
    have hs0 : (∑ k : Fin n, if k.1 = 0 then
        (Nat.baseRepunit b k.1 : ℤ) * ((a : ℤ) + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by split_ifs with h <;> simp [h]
    have hs1 : (∑ k : Fin n, if k.1 = n - 2 then
        (Nat.baseRepunit b k.1 : ℤ) * (b : ℤ) else 0) =
        (Nat.baseRepunit b (n - 2) : ℤ) * (b : ℤ) := by
      rw [Finset.sum_eq_single ⟨n - 2, by omega⟩] <;> simp +contextual [Fin.ext_iff]
    have hs2 : (∑ k : Fin n, if k.1 = n - 1 then
        (Nat.baseRepunit b k.1 : ℤ) * -((b : ℤ) + 1) else 0) =
        (Nat.baseRepunit b (n - 1) : ℤ) * -((b : ℤ) + 1) := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] <;> simp +contextual [Fin.ext_iff]
    rw [hs0, zero_add, hs1, hs2, ha1]
    linear_combination -hrep_n1 + hrep_n

/-- Homomorphism `(Fin n → ℤ) →+ ℤ × ZMod (gcd(r_b(n), a))` whose kernel is exactly
`relationLattice b n a`. -/
noncomputable def latticeQuotientMap (b n a : ℕ) :
    (Fin n → ℤ) →+ ℤ × ZMod (Nat.gcd (Nat.baseRepunit b n) a) :=
  let a₁ := grepunitGen b n a 1
  let a₂ := grepunitGen b n a 2
  let d := Nat.gcd (Nat.baseRepunit b n) a
  let p : ℤ := ((a₁ / d : ℕ) : ℤ)
  let q : ℤ := ((a₂ / d : ℕ) : ℤ)
  let α : ℤ := Nat.gcdA a₁ a₂
  let β : ℤ := Nat.gcdB a₁ a₂
  { toFun := fun x ↦
      let c := reduceCoord b n x
      (p * c.1 + q * c.2, ((-β * c.1 + α * c.2 : ℤ) : ZMod d))
    map_zero' := by simp
    map_add' := fun x y ↦ by
      ext
      · simp [map_add]; ring
      · simp [map_add]; ring }

/-- Definitional unfolding of `latticeQuotientMap`. -/
theorem latticeQuotientMap_def (b n a : ℕ) (x : Fin n → ℤ) :
    latticeQuotientMap b n a x =
      (((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) * (reduceCoord b n x).1 +
          ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
            (reduceCoord b n x).2,
        ((-Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) * (reduceCoord b n x).1 +
            Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) * (reduceCoord b n x).2 : ℤ) :
          ZMod (Nat.gcd (Nat.baseRepunit b n) a))) :=
  rfl

/-- Coordinate evaluation of `latticeQuotientMap`. -/
@[simp, grind =]
theorem latticeQuotientMap_apply (b n a : ℕ) (x : Fin n → ℤ) :
    latticeQuotientMap b n a x =
      (((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) * (reduceCoord b n x).1 +
          ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
            (reduceCoord b n x).2,
        ((-Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) * (reduceCoord b n x).1 +
            Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) * (reduceCoord b n x).2 : ℤ) :
          ZMod (Nat.gcd (Nat.baseRepunit b n) a))) :=
  rfl

private theorem latticeQuotient_bezout {b n a : ℕ} (hn : 0 < n) :
    let a₁ := grepunitGen b n a 1
    let a₂ := grepunitGen b n a 2
    let d := Nat.gcd (Nat.baseRepunit b n) a
    (d : ℤ) * ((a₁ / d : ℕ) : ℤ) = (a₁ : ℤ) ∧
      (d : ℤ) * ((a₂ / d : ℕ) : ℤ) = (a₂ : ℤ) ∧
      0 < d ∧
      ((a₁ / d : ℕ) : ℤ) * Nat.gcdA a₁ a₂ + ((a₂ / d : ℕ) : ℤ) * Nat.gcdB a₁ a₂ = 1 := by
  dsimp only
  have hd_pos : 0 < Nat.gcd (Nat.baseRepunit b n) a :=
    Nat.gcd_pos_of_pos_left a (baseRepunit_pos hn b)
  have hgcd12 : Nat.gcd (grepunitGen b n a 1) (grepunitGen b n a 2) =
      Nat.gcd (Nat.baseRepunit b n) a := by
    rw [grepunitGen_one, grepunitGen_def]
    simp
  have hdvd1 : Nat.gcd (Nat.baseRepunit b n) a ∣ grepunitGen b n a 1 :=
    hgcd12 ▸ Nat.gcd_dvd_left _ _
  have hdvd2 : Nat.gcd (Nat.baseRepunit b n) a ∣ grepunitGen b n a 2 :=
    hgcd12 ▸ Nat.gcd_dvd_right _ _
  have hp_eq : (Nat.gcd (Nat.baseRepunit b n) a : ℤ) *
      ((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) =
      (grepunitGen b n a 1 : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd1
  have hq_eq : (Nat.gcd (Nat.baseRepunit b n) a : ℤ) *
      ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) =
      (grepunitGen b n a 2 : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd2
  have hbez : ((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
        Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) +
      ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
        Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab (grepunitGen b n a 1) (grepunitGen b n a 2)
    rw [hgcd12] at hg
    have hd_ne : (Nat.gcd (Nat.baseRepunit b n) a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    apply mul_left_cancel₀ hd_ne
    calc (Nat.gcd (Nat.baseRepunit b n) a : ℤ) *
          (((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
              Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) +
            ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
              Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2))
        = ((Nat.gcd (Nat.baseRepunit b n) a : ℤ) *
              ((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ)) *
              Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) +
            ((Nat.gcd (Nat.baseRepunit b n) a : ℤ) *
              ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ)) *
              Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) := by ring
      _ = (grepunitGen b n a 1 : ℤ) * Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) +
            (grepunitGen b n a 2 : ℤ) * Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) := by
          rw [hp_eq, hq_eq]
      _ = (Nat.gcd (Nat.baseRepunit b n) a : ℤ) := hg.symm
      _ = (Nat.gcd (Nat.baseRepunit b n) a : ℤ) * 1 := (mul_one _).symm
  exact ⟨hp_eq, hq_eq, hd_pos, hbez⟩

/-- The kernel of `latticeQuotientMap b n a` equals `relationLattice b n a` whenever `1 < n`. -/
theorem latticeQuotientMap_ker_eq {b n a : ℕ} (hn : 1 < n) :
    (latticeQuotientMap b n a).ker = relationLattice b n a := by
  let a₁ := grepunitGen b n a 1
  let a₂ := grepunitGen b n a 2
  let d := Nat.gcd (Nat.baseRepunit b n) a
  let p : ℤ := ((a₁ / d : ℕ) : ℤ)
  let q : ℤ := ((a₂ / d : ℕ) : ℤ)
  let α : ℤ := Nat.gcdA a₁ a₂
  let β : ℤ := Nat.gcdB a₁ a₂
  obtain ⟨hp_eq, hq_eq, _hd_pos, hbez⟩ :=
    latticeQuotient_bezout (b := b) (a := a) (by omega : 0 < n)
  have hle_ker : relationLattice b n a ≤ (latticeQuotientMap b n a).ker := by
    intro x hx
    rw [mem_relationLattice_iff, relationSubmodule_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, rfl⟩
      rw [AddMonoidHom.mem_ker]
      by_cases hr : r.1 < n - 2
      · simp [reduceCoord_relationMatrix_row_lt b n a hr]
      · have hr_lt : r.1 < n - 1 := r.isLt
        have hr_eq : r = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq]
        ext
        · simp only [latticeQuotientMap_apply,
            reduceCoord_relationMatrix_lastRow hn, Prod.fst_zero]
          calc p * (a₂ : ℤ) + q * -(a₁ : ℤ)
              = p * ((d : ℤ) * q) - q * ((d : ℤ) * p) := by rw [hq_eq, hp_eq]; ring
            _ = 0 := by ring
        · simp only [latticeQuotientMap_apply,
            reduceCoord_relationMatrix_lastRow hn, Prod.snd_zero]
          have heq : -β * (a₂ : ℤ) + α * -(a₁ : ℤ) = -(d : ℤ) := by
            calc -β * (a₂ : ℤ) + α * -(a₁ : ℤ)
                = -β * ((d : ℤ) * q) + α * -((d : ℤ) * p) := by rw [hq_eq, hp_eq]
              _ = -(d : ℤ) * (p * α + q * β) := by ring
              _ = -(d : ℤ) := by rw [hbez, mul_one]
          rw [heq]
          simp
    | zero => exact (latticeQuotientMap b n a).ker.zero_mem
    | add _ _ _ _ ihx ihy => exact (latticeQuotientMap b n a).ker.add_mem ihx ihy
    | smul c x _ ihx => exact (latticeQuotientMap b n a).ker.zsmul_mem ihx c
  refine le_antisymm ?_ hle_ker
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  have hx1 : p * (reduceCoord b n x).1 + q * (reduceCoord b n x).2 = 0 := congrArg Prod.fst hx
  have hx2 : ((-β * (reduceCoord b n x).1 + α * (reduceCoord b n x).2 : ℤ) : ZMod d) = 0 :=
    congrArg Prod.snd hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx2
  obtain ⟨k, hk⟩ := hx2
  have hc0 : (reduceCoord b n x).1 = (-k) * (a₂ : ℤ) := by
    calc (reduceCoord b n x).1
        = (p * α + q * β) * (reduceCoord b n x).1 := by rw [hbez, one_mul]
      _ = α * (p * (reduceCoord b n x).1 + q * (reduceCoord b n x).2) -
            q * (-β * (reduceCoord b n x).1 + α * (reduceCoord b n x).2) := by ring
      _ = α * 0 - q * ((d : ℤ) * k) := by rw [hx1, hk]
      _ = (-k) * ((d : ℤ) * q) := by ring
      _ = (-k) * (a₂ : ℤ) := by rw [hq_eq]
  have hc1 : (reduceCoord b n x).2 = (-k) * (-(a₁ : ℤ)) := by
    calc (reduceCoord b n x).2
        = (p * α + q * β) * (reduceCoord b n x).2 := by rw [hbez, one_mul]
      _ = β * (p * (reduceCoord b n x).1 + q * (reduceCoord b n x).2) +
            p * (-β * (reduceCoord b n x).1 + α * (reduceCoord b n x).2) := by ring
      _ = β * 0 + p * ((d : ℤ) * k) := by rw [hx1, hk]
      _ = (-k) * (-((d : ℤ) * p)) := by ring
      _ = (-k) * (-(a₁ : ℤ)) := by rw [hp_eq]
  have hred_mem : x - (reduceCoord b n x).1 • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
      (reduceCoord b n x).2 • Pi.single (⟨1, hn⟩ : Fin n) 1 ∈ relationLattice b n a :=
    sub_reduceCoord_mem_relationLattice hn x
  let lastRow := (relationMatrix b n a).row ⟨n - 2, by omega⟩
  have hlast_mem : (-k) • lastRow ∈ relationLattice b n a :=
    (relationLattice b n a).zsmul_mem (relationMatrix_row_mem_relationLattice b n a _) (-k)
  have hlast_red : lastRow - (a₂ : ℤ) • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
      (-(a₁ : ℤ)) • Pi.single (⟨1, hn⟩ : Fin n) 1 ∈ relationLattice b n a := by
    have hmem := sub_reduceCoord_mem_relationLattice (b := b) (a := a) hn lastRow
    rwa [reduceCoord_relationMatrix_lastRow hn] at hmem
  have hsmul_last : (-k) • (lastRow - (a₂ : ℤ) • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
      (-(a₁ : ℤ)) • Pi.single (⟨1, hn⟩ : Fin n) 1) ∈ relationLattice b n a :=
    (relationLattice b n a).zsmul_mem hlast_red (-k)
  have hcomb : (x - (reduceCoord b n x).1 • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
        (reduceCoord b n x).2 • Pi.single (⟨1, hn⟩ : Fin n) 1) +
      ((-k) • lastRow - (-k) • (lastRow - (a₂ : ℤ) • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
        (-(a₁ : ℤ)) • Pi.single (⟨1, hn⟩ : Fin n) 1)) ∈ relationLattice b n a :=
    (relationLattice b n a).add_mem hred_mem
      ((relationLattice b n a).sub_mem hlast_mem hsmul_last)
  have hsimp : (x - (reduceCoord b n x).1 • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
        (reduceCoord b n x).2 • Pi.single (⟨1, hn⟩ : Fin n) 1) +
      ((-k) • lastRow - (-k) • (lastRow - (a₂ : ℤ) • Pi.single (⟨0, by omega⟩ : Fin n) 1 -
        (-(a₁ : ℤ)) • Pi.single (⟨1, hn⟩ : Fin n) 1)) = x := by
    ext c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc0, hc1]
    ring
  rwa [← hsimp]

private theorem latticeQuotientMap_bezoutLift {b n a : ℕ} (hn : 1 < n)
    (p : ℤ × ZMod (Nat.gcd (Nat.baseRepunit b n) a)) :
    latticeQuotientMap b n a
        ((Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) * p.1 -
            ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
              (p.2.val : ℤ)) • Pi.single (⟨0, by omega⟩ : Fin n) 1 +
          (Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) * p.1 +
            ((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
              (p.2.val : ℤ)) • Pi.single (⟨1, hn⟩ : Fin n) 1) =
      p := by
  let a₁ := grepunitGen b n a 1
  let a₂ := grepunitGen b n a 2
  let d := Nat.gcd (Nat.baseRepunit b n) a
  let p₁ : ℤ := ((a₁ / d : ℕ) : ℤ)
  let q₁ : ℤ := ((a₂ / d : ℕ) : ℤ)
  let α : ℤ := Nat.gcdA a₁ a₂
  let β : ℤ := Nat.gcdB a₁ a₂
  obtain ⟨_, _, hd_pos, hbez⟩ := latticeQuotient_bezout (b := b) (a := a) (by omega : 0 < n)
  let t : ℤ := (p.2.val : ℤ)
  let x : Fin n → ℤ := (α * p.1 - q₁ * t) • Pi.single (⟨0, by omega⟩ : Fin n) 1 +
    (β * p.1 + p₁ * t) • Pi.single (⟨1, hn⟩ : Fin n) 1
  change latticeQuotientMap b n a x = p
  have hred : reduceCoord b n x = (α * p.1 - q₁ * t, β * p.1 + p₁ * t) := by
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
    ext
    · simp only [x, reduceCoord_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] <;> simp +contextual [hne]
    · simp only [x, reduceCoord_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single (⟨1, hn⟩ : Fin n)] <;> simp +contextual [hne.symm]
  ext
  · simp only [latticeQuotientMap_apply, hred]
    linear_combination p.1 * hbez
  · simp only [latticeQuotientMap_apply, hred]
    have hcoeff : -β * (α * p.1 - q₁ * t) + α * (β * p.1 + p₁ * t) = t := by
      linear_combination t * hbez
    rw [hcoeff]
    have : NeZero d := ⟨hd_pos.ne'⟩
    simp [t]

/-- Surjectivity of `latticeQuotientMap b n a` whenever `1 < n`. -/
theorem latticeQuotientMap_surjective {b n a : ℕ} (hn : 1 < n) :
    Function.Surjective (latticeQuotientMap b n a) :=
  fun p ↦ ⟨_, latticeQuotientMap_bezoutLift hn p⟩

/-- Explicit additive isomorphism `(Fin n → ℤ) ⧸ ℒ ≃+ ℤ × ZMod (gcd(r_b(n), a))` for
`1 < n`. -/
noncomputable def relationQuotientAddEquiv {b n a : ℕ} (hn : 1 < n) :
    ((Fin n → ℤ) ⧸ relationLattice b n a) ≃+
      ℤ × ZMod (Nat.gcd (Nat.baseRepunit b n) a) :=
  (QuotientAddGroup.quotientAddEquivOfEq (latticeQuotientMap_ker_eq hn).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (latticeQuotientMap b n a)
      (latticeQuotientMap_surjective hn))

/-- Forward evaluation of `relationQuotientAddEquiv` on a quotient class `(x : ℤ^n ⧸ ℒ)`. -/
@[simp]
theorem relationQuotientAddEquiv_mk {b n a : ℕ} (hn : 1 < n) (x : Fin n → ℤ) :
    relationQuotientAddEquiv hn (x : (Fin n → ℤ) ⧸ relationLattice b n a) =
      latticeQuotientMap b n a x :=
  rfl

/-- Inverse evaluation of `relationQuotientAddEquiv` on `p : ℤ × ZMod (gcd(r_b(n), a))` via
its explicit Bézout lift. -/
@[simp]
theorem relationQuotientAddEquiv_symm_apply {b n a : ℕ} (hn : 1 < n)
    (p : ℤ × ZMod (Nat.gcd (Nat.baseRepunit b n) a)) :
    (relationQuotientAddEquiv (b := b) (a := a) hn).symm p =
      (((Nat.gcdA (grepunitGen b n a 1) (grepunitGen b n a 2) * p.1 -
            ((grepunitGen b n a 2 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
              (p.2.val : ℤ)) • Pi.single (⟨0, by omega⟩ : Fin n) 1 +
          (Nat.gcdB (grepunitGen b n a 1) (grepunitGen b n a 2) * p.1 +
            ((grepunitGen b n a 1 / Nat.gcd (Nat.baseRepunit b n) a : ℕ) : ℤ) *
              (p.2.val : ℤ)) • Pi.single (⟨1, hn⟩ : Fin n) 1 : Fin n → ℤ) :
        (Fin n → ℤ) ⧸ relationLattice b n a) := by
  apply (relationQuotientAddEquiv (b := b) (a := a) hn).injective
  rw [AddEquiv.apply_symm_apply, relationQuotientAddEquiv_mk, latticeQuotientMap_bezoutLift]

/-- Torsion-freeness of `(Fin n → ℤ) ⧸ ℒ`: `IsAddTorsionFree ((Fin n → ℤ) ⧸ ℒ)` holds if and
only if `gcd(r_b(n), a) = 1` (for `1 < n`). -/
theorem isAddTorsionFree_relationQuotient_iff {b n a : ℕ} (hn : 1 < n) :
    IsAddTorsionFree ((Fin n → ℤ) ⧸ relationLattice b n a) ↔
      Nat.Coprime (Nat.baseRepunit b n) a := by
  let d := Nat.gcd (Nat.baseRepunit b n) a
  have htor : IsAddTorsionFree ((Fin n → ℤ) ⧸ relationLattice b n a) ↔
      IsAddTorsionFree (ℤ × ZMod d) := by
    let e := relationQuotientAddEquiv (b := b) (a := a) hn
    rw [isAddTorsionFree_iff, isAddTorsionFree_iff]
    constructor
    · intro h k hk x y _ hxy
      apply e.symm.injective
      have hxy' : k • e.symm x = k • e.symm y := by
        rw [← map_nsmul, ← map_nsmul, hxy]
      exact h hk (AddCommute.all _ _) hxy'
    · intro h k hk x y _ hxy
      apply e.injective
      have hxy' : k • e x = k • e y := by
        rw [← map_nsmul, ← map_nsmul, hxy]
      exact h hk (AddCommute.all _ _) hxy'
  rw [htor, Nat.coprime_iff_gcd_eq_one]
  change IsAddTorsionFree (ℤ × ZMod d) ↔ d = 1
  constructor
  · intro h
    by_contra hd
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a (baseRepunit_pos (by omega) b)
    have hns : d • ((0 : ℤ), (1 : ZMod d)) = d • ((0 : ℤ), (0 : ZMod d)) := by
      ext <;> simp
    have heq := h.eq_of_nsmul_eq_nsmul_of_addCommute hd_pos.ne' (AddCommute.all _ _) hns
    have h10 : (1 : ZMod d) = 0 := congrArg Prod.snd heq
    have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero h10
  · intro hd
    rw [hd]
    refine ⟨fun k hk x y _ hxy ↦ ?_⟩
    have h1 : k • x.1 = k • y.1 := congrArg Prod.fst hxy
    have hfst : x.1 = y.1 := by
      simp only [nsmul_eq_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk) h1
    ext
    · exact hfst
    · exact Subsingleton.elim _ _

/-- Torsion-freeness of `ℤ^n / ℒ` is equivalent to `S_a(b, n)` being a numerical semigroup
(`1 < n`). -/
theorem isAddTorsionFree_relationQuotient_iff_isNumericalSemigroup {b n a : ℕ} (hn : 1 < n) :
    IsAddTorsionFree ((Fin n → ℤ) ⧸ relationLattice b n a) ↔
      (grepunitSemigroup b n a).IsNumericalSemigroup :=
  (isAddTorsionFree_relationQuotient_iff hn).trans
    (isNumericalSemigroup_grepunitSemigroup_iff b n a).symm

/-- Torsion-freeness of `ℤ^n / ℒ` is equivalent to `gcd(a_1, …, a_n) = 1` (`1 < n`). -/
theorem isAddTorsionFree_relationQuotient_iff_setGcd {b n a : ℕ} (hn : 1 < n) :
    IsAddTorsionFree ((Fin n → ℤ) ⧸ relationLattice b n a) ↔
      Nat.setGcd (Set.range fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) = 1 := by
  rw [isAddTorsionFree_relationQuotient_iff_isNumericalSemigroup hn,
    grepunitSemigroup_eq_closure_range (by omega), AddSubmonoid.isNumericalSemigroup_closure_iff]

/-- The relation submodule `ℒ ≤ ℤ^n` has rank `n - 1` whenever `1 < n`. -/
theorem finrank_relationSubmodule {b n a : ℕ} (hn : 1 < n) :
    Module.finrank ℤ (relationSubmodule b n a) = n - 1 := by
  have hli : LinearIndependent ℤ (relationMatrix b n a).row := by
    rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
    refine ⟨delColEmb (by omega) ⟨0, by omega⟩, ?_⟩
    rw [det_relationMatrix_submatrix hn ⟨0, by omega⟩]
    have h0 : 0 < grepunitGen b n a 1 := grepunitGen_pos (by omega) b a 1
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (Nat.cast_ne_zero.mpr h0.ne')
  rw [relationSubmodule_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- The quotient group `(Fin n → ℤ) ⧸ ℒ` has rank `1` whenever `1 < n`. -/
theorem finrank_relationQuotient {b n a : ℕ} (hn : 1 < n) :
    Module.finrank ℤ ((Fin n → ℤ) ⧸ relationSubmodule b n a) = 1 := by
  have hsum := (relationSubmodule b n a).finrank_quotient_add_finrank
  have htop : Module.finrank ℤ (Fin n → ℤ) = n := by simp
  have hsub := finrank_relationSubmodule (b := b) (a := a) hn
  omega

/-- Counterexample showing that the quotient `(Fin n → ℤ) ⧸ relationSubmodule b n a` need not
have rank `n - 1`: for `(b, n, a) = (2, 3, 1)` (satisfying `1 < 2`, `1 < 3`, `0 < 1`, and
`gcd(r_2(3), 1) = 1`), `Module.finrank ℤ ((Fin 3 → ℤ) ⧸ relationSubmodule 2 3 1) = 1 ≠ 3 - 1`. -/
theorem erratum_quotient_rank_two_three_one :
    1 < 2 ∧ 1 < 3 ∧ 0 < 1 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 1 ∧
      Module.finrank ℤ ((Fin 3 → ℤ) ⧸ relationSubmodule 2 3 1) = 1 ∧
      Module.finrank ℤ ((Fin 3 → ℤ) ⧸ relationSubmodule 2 3 1) ≠ 3 - 1 :=
  ⟨by decide, by decide, by decide, by decide, finrank_relationQuotient (by decide), by
    rw [finrank_relationQuotient (by decide)]; decide⟩

end QuotientRankAndTorsionFree

section MonoidIsoAndToricIdeal

/-- When `1 < n` and `gcd(r_b(n), a) = 1`, membership `x ∈ relationLattice b n a` holds if and
only if `∑ k, x k * a_{k+1} = 0`. -/
theorem mem_relationLattice_iff_dotProduct_gen {b n a : ℕ} (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) (x : Fin n → ℤ) :
    x ∈ relationLattice b n a ↔
      dotProduct x (fun c : Fin n ↦ (grepunitGen b n a (c.1 + 1) : ℤ)) = 0 := by
  constructor
  · exact dotProduct_gen_eq_zero_of_mem_relationLattice hn
  · intro hdot
    rw [← latticeQuotientMap_ker_eq hn, AddMonoidHom.mem_ker]
    have hd1 : Nat.gcd (Nat.baseRepunit b n) a = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    have ha1 : (grepunitGen b n a 1 : ℤ) = (Nat.baseRepunit b n : ℤ) := by
      simp [grepunitGen_one]
    have ha2 : (grepunitGen b n a 2 : ℤ) = (Nat.baseRepunit b n : ℤ) + (a : ℤ) := by
      simp [grepunitGen_def]
    have hdot_expand :
        dotProduct x (fun c : Fin n ↦ (grepunitGen b n a (c.1 + 1) : ℤ)) =
          (grepunitGen b n a 1 : ℤ) * (reduceCoord b n x).1 +
            (grepunitGen b n a 2 : ℤ) * (reduceCoord b n x).2 := by
      rw [ha1, ha2]
      simp only [dotProduct, reduceCoord_def, grepunitGen_def, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.cast_add, Nat.cast_mul, Nat.add_sub_cancel]
      ring
    ext
    · simp only [latticeQuotientMap_apply, hd1, Nat.div_one, Prod.fst_zero]
      have hdvd1 : ((grepunitGen b n a 1 : ℕ) : ℤ) * (reduceCoord b n x).1 +
          ((grepunitGen b n a 2 : ℕ) : ℤ) * (reduceCoord b n x).2 = 0 := by
        rw [← hdot_expand]
        exact hdot
      exact hdvd1
    · have : Subsingleton (ZMod (Nat.gcd (Nat.baseRepunit b n) a)) := by
        rw [hd1]; infer_instance
      exact Subsingleton.elim _ _

/-- When `1 < n` and `gcd(r_b(n), a) = 1`, the congruence `u ~ v` holds iff
`∑ k, u k * a_{k+1} = ∑ k, v k * a_{k+1}`. -/
theorem latticeAddCon_iff_sum_eq {b n a : ℕ} (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) (u v : Fin n → ℕ) :
    latticeAddCon b n a u v ↔
      ∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1) =
        ∑ k : Fin n, v k * grepunitGen b n a (k.1 + 1) := by
  rw [latticeAddCon_apply, mem_relationLattice_iff_dotProduct_gen hn hcop]
  simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- For `1 < n`, `1 ≤ i`, `1 ≤ j`, and `i + j ≤ n`, the syzygy vector (with `Fin n` indices)
`b • Pi.single (i - 1) 1 + Pi.single (i + j - 1) 1 - b • Pi.single (i + j - 2) 1 - Pi.single i 1`
belongs to `relationLattice b n a`. -/
theorem lemma10_relation_mem_relationLattice {b n a i j : ℕ} (hn : 1 < n) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hij : i + j ≤ n) :
    ((b : ℤ) • Pi.single (⟨i - 1, by omega⟩ : Fin n) 1 +
      Pi.single (⟨i + j - 1, by omega⟩ : Fin n) 1 -
      (b : ℤ) • Pi.single (⟨i + j - 2, by omega⟩ : Fin n) 1 -
      Pi.single (⟨i, by omega⟩ : Fin n) 1) ∈ relationLattice b n a := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h1 : (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext rfl
    have h2 : (⟨i + 1 - 2, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]
    convert (relationLattice b n a).zero_mem using 1
    abel
  | succ j hj ih =>
    have hrow : (relationMatrix b n a).row ⟨i + j - 2, by omega⟩ ∈ relationLattice b n a :=
      relationMatrix_row_mem_relationLattice b n a ⟨i + j - 2, by omega⟩
    rw [relationMatrix_row_lt_eq (r := ⟨i + j - 2, by omega⟩) (by dsimp; omega)] at hrow
    dsimp only at hrow
    have h1 : (⟨i + j - 2 + 1, by omega⟩ : Fin n) = ⟨i + j - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨i + j - 2 + 2, by omega⟩ : Fin n) = ⟨i + (j + 1) - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h3 : (⟨i + (j + 1) - 2, by omega⟩ : Fin n) = ⟨i + j - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2] at hrow
    rw [h3]
    convert (relationLattice b n a).add_mem (ih (by omega)) hrow using 1
    ext c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Monoid isomorphism `S_a(b, n) ≃+ (Fin n → ℕ) ⧸ ℒ` when `1 < n` and `gcd(r_b(n), a) = 1`. -/
noncomputable def grepunitSemigroupEquivAddConQuotient {b n a : ℕ} (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    grepunitSemigroup b n a ≃+ (latticeAddCon b n a).Quotient :=
  let φ : (Fin n → ℕ) →+ grepunitSemigroup b n a :=
    { toFun := fun u ↦
        ⟨∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1),
          (mem_grepunitSemigroup_iff_exists (by omega) b a _).mpr ⟨u, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun u v ↦ by
        ext
        simp only [AddSubmonoid.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  let ψ : (latticeAddCon b n a).Quotient →+ grepunitSemigroup b n a :=
    (latticeAddCon b n a).lift φ fun {u v} huv ↦ by
      rw [AddCon.ker_rel, Subtype.ext_iff]
      exact (latticeAddCon_iff_sum_eq hn hcop u v).mp huv
  have hbij : Function.Bijective ψ := by
    refine ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
    · induction x using AddCon.induction_on with | _ u
      induction y using AddCon.induction_on with | _ v
      exact Quotient.sound ((latticeAddCon_iff_sum_eq hn hcop u v).mpr (Subtype.ext_iff.mp hxy))
    · obtain ⟨u, hu⟩ := (mem_grepunitSemigroup_iff_exists (by omega) b a s.1).mp s.2
      exact ⟨u, Subtype.ext hu⟩
  (AddEquiv.ofBijective ψ hbij).symm

/-- Inverse evaluation of `grepunitSemigroupEquivAddConQuotient` on congruence classes `⟦u⟧`:
it recovers `∑ k, u k * a_{k+1}` in `S_a(b, n)`. -/
@[simp]
theorem grepunitSemigroupEquivAddConQuotient_symm_mk {b n a : ℕ} (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) (u : Fin n → ℕ) :
    ((grepunitSemigroupEquivAddConQuotient hn hcop).symm
      (u : (latticeAddCon b n a).Quotient) : ℕ) =
      ∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1) :=
  rfl

/-- Forward evaluation of `grepunitSemigroupEquivAddConQuotient` on `s = ∑ k, u k * a_{k+1}`:
it maps `s` to the congruence class of `u` modulo `ℒ`. -/
@[simp]
theorem grepunitSemigroupEquivAddConQuotient_apply {b n a : ℕ} (hn : 1 < n)
    (hcop : Nat.Coprime (Nat.baseRepunit b n) a) (u : Fin n → ℕ)
    (hs : ∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1) ∈ grepunitSemigroup b n a) :
    grepunitSemigroupEquivAddConQuotient hn hcop
        ⟨∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1), hs⟩ =
      (u : (latticeAddCon b n a).Quotient) := by
  apply (grepunitSemigroupEquivAddConQuotient hn hcop).symm.injective
  ext
  simp

/-- Binomial presentation of the toric ideal associated to `S_a(b, n)`: over any commutative
ring `R`, `toricIdeal R (fun k ↦ a_{k+1})` equals the ideal `I_ℒ` generated by
`x^u - x^v` for `u - v ∈ ℒ` whenever `1 < n` and `gcd(r_b(n), a) = 1`. -/
theorem toricIdeal_grepunitGen_eq_span (R : Type*) [CommRing R] {b n a : ℕ}
    (hn : 1 < n) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    TauCeti.toricIdeal R (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) =
      Ideal.span {p : MvPolynomial (Fin n) R | ∃ u v : Fin n →₀ ℕ,
        (fun k ↦ (u k : ℤ) - (v k : ℤ)) ∈ relationLattice b n a ∧
          p = MvPolynomial.monomial u 1 - MvPolynomial.monomial v 1} := by
  rw [TauCeti.toricIdeal_eq_span]
  congr 1
  ext p
  refine exists₂_congr fun u v ↦ and_congr_left fun _ ↦ ?_
  have hsum :
      Finsupp.linearCombination ℕ (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) u =
          Finsupp.linearCombination ℕ (fun k : Fin n ↦ grepunitGen b n a (k.1 + 1)) v ↔
        ∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1) =
          ∑ k : Fin n, v k * grepunitGen b n a (k.1 + 1) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, smul_eq_mul]
  rw [hsum, ← latticeAddCon_iff_sum_eq hn hcop u v, latticeAddCon_apply]

/-- Counterexample showing that binomials in the toric ideal avoiding the first variable `X 0`
need not be homogeneous when `n ≥ 3`: for `(b, n, a) = (2, 3, 1)` (satisfying `1 < 2`, `1 < 3`,
`0 < 1`, and `gcd(r_2(3), 1) = 1`) and any nontrivial commutative ring `R`, the binomial
`X 1 ^ 5 - X 2 ^ 4` arises from `(0, 5, 0) - (0, 0, 4) ∈ relationLattice 2 3 1`, belongs to the
toric ideal, omits variable `0`, and is not homogeneous (`5 ≠ 4`). -/
theorem erratum_nonhomogeneous_not_involving_x1 (R : Type*) [CommRing R] [Nontrivial R] :
    1 < 2 ∧ 1 < 3 ∧ 0 < 1 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 1 ∧
      let u : Fin 3 →₀ ℕ := Finsupp.single 1 5
      let v : Fin 3 →₀ ℕ := Finsupp.single 2 4
      let p : MvPolynomial (Fin 3) R := MvPolynomial.X 1 ^ 5 - MvPolynomial.X 2 ^ 4
      (fun k ↦ (u k : ℤ) - (v k : ℤ)) ∈ relationLattice 2 3 1 ∧
        p ∈ TauCeti.toricIdeal R (fun k : Fin 3 ↦ grepunitGen 2 3 1 (k.1 + 1)) ∧
        (0 : Fin 3) ∉ p.vars ∧ ¬ ∃ d : ℕ, p.IsHomogeneous d := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  dsimp only
  let u : Fin 3 →₀ ℕ := Finsupp.single 1 5
  let v : Fin 3 →₀ ℕ := Finsupp.single 2 4
  have hlat : (fun k : Fin 3 ↦ (u k : ℤ) - (v k : ℤ)) ∈ relationLattice 2 3 1 := by
    rw [mem_relationLattice_iff_dotProduct_gen (by decide) (by decide)]
    norm_num [dotProduct, Fin.sum_univ_three, grepunitGen_def, u, v]
  have hu : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ^ 5 = MvPolynomial.monomial u 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hv : (MvPolynomial.X 2 : MvPolynomial (Fin 3) R) ^ 4 = MvPolynomial.monomial v 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have huv : u ≠ v := fun h ↦ by
    have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    simp [u, v] at this
  have hmem : (MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ^ 5 - MvPolynomial.X 2 ^ 4 ∈
      TauCeti.toricIdeal R (fun k : Fin 3 ↦ grepunitGen 2 3 1 (k.1 + 1)) := by
    rw [hu, hv, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    norm_num [grepunitGen_def]
  have hvars : (0 : Fin 3) ∉
      ((MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ^ 5 - MvPolynomial.X 2 ^ 4).vars := by
    intro h0
    rw [hu, hv, MvPolynomial.mem_vars_iff_mem_support] at h0
    rcases h0 with ⟨m, hm_supp, hm0⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial] at hm_supp
    by_cases hmu : u = m
    · subst hmu
      have : (0 : Fin 3) ∈ u.support := hm0
      simp [u] at this
    · by_cases hmv : v = m
      · subst hmv
        have : (0 : Fin 3) ∈ v.support := hm0
        simp [v] at this
      · simp [hmu, hmv] at hm_supp
  have hnot_hom : ¬ ∃ d : ℕ,
      ((MvPolynomial.X 1 : MvPolynomial (Fin 3) R) ^ 5 - MvPolynomial.X 2 ^ 4).IsHomogeneous d := by
    rintro ⟨d, hd⟩
    rw [hu, hv] at hd
    have hc1 : (MvPolynomial.monomial u (1 : R) - MvPolynomial.monomial v 1).coeff u = 1 := by
      simp [huv.symm]
    have hc2 : (MvPolynomial.monomial u (1 : R) - MvPolynomial.monomial v 1).coeff v = -1 := by
      simp [huv]
    have hd1 := hd (hc1 ▸ one_ne_zero)
    have hd2 := hd (hc2 ▸ neg_ne_zero.mpr one_ne_zero)
    have hdu : Finsupp.weight 1 u = 5 := by simp [u, Finsupp.weight_single]
    have hdv : Finsupp.weight 1 v = 4 := by simp [v, Finsupp.weight_single]
    omega
  exact ⟨hlat, hmem, hvars, hnot_hom⟩

/-- When `n = 2`, any binomial `u - v ∈ ℒ` avoiding coordinate `0` (`x_1`) satisfies `u = v`,
so `x^u - x^v = 0` is trivially homogeneous. -/
theorem eq_zero_of_latticeAddCon_not_zero {b a : ℕ} {u v : Fin 2 → ℕ}
    (hcop : Nat.Coprime (Nat.baseRepunit b 2) a) (hrel : latticeAddCon b 2 a u v)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) : u = v := by
  rw [latticeAddCon_iff_sum_eq (by decide) hcop, Fin.sum_univ_two, Fin.sum_univ_two, hu0, hv0]
    at hrel
  simp only [zero_mul, zero_add] at hrel
  have ha2_pos : 0 < grepunitGen b 2 a 2 := grepunitGen_pos (by decide) b a 2
  have huv1 : u 1 = v 1 := Nat.mul_right_cancel ha2_pos hrel
  ext k
  fin_cases k <;> simp [hu0, hv0, huv1]

end MonoidIsoAndToricIdeal

end Papers.arxiv_2112_01106

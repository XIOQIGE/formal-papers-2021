module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-Squares Moment Matrices and Independent Set Relaxations

Section 1.1 and Section 2.1 (`introduction.tex`, `technical-preliminaries.tex`) of
`arXiv:2111.09250`:

- `indepSetConstraints`: the Boolean (`x_v^2 - x_v = 0`) and edge (`x_u x_v = 0`) polynomial
  constraints for Maximum Independent Set on a finite simple graph `G`.
- `momentMatrix`, `momentMatrix_posSemidef`, and `pseudoExpectationOfMomentMatrix`: two-way
  equivalence between `Cslib.Logic.PL.SOS.PseudoExpectation` (`def:pseudoexpectation`) and positive
  semidefinite SoS-symmetric moment matrices (`technical-preliminaries.tex:25-37`).
- `pseudoExpectationOfIndepSet`, `exists_indepSet_caro_wei`, `exists_indepSet_turan`: evaluation
  pseudoexpectations from actual independent sets and the Caro–Wei / Turán independent set bound.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Matrix Real
open scoped BigOperators

/-- Canonical list of polynomial constraints encoding independent sets of a graph `G` on `Fin n`:
Booleanity `x_v^2 - x_v = 0` for all vertices `v` and edge constraints `x_u * x_v = 0` for all
adjacent pairs `(u, v)`. -/
noncomputable def indepSetConstraints {n : ℕ} (G : SimpleGraph (Fin n)) :
    List (MvPolynomial (Fin n) ℝ) :=
  (List.finRange n).map (fun v ↦ MvPolynomial.X v ^ 2 - MvPolynomial.X v) ++
    (((List.finRange n).product (List.finRange n)).filter
      (fun p ↦ @decide (G.Adj p.1 p.2) (Classical.propDecidable _))).map
      (fun p ↦ MvPolynomial.X p.1 * MvPolynomial.X p.2)

/-- The linear objective polynomial `∑ v, x_v` for Maximum Independent Set on `Fin n`. -/
noncomputable def indepSetObjective (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ v : Fin n, MvPolynomial.X v

/-- Characterization of membership in `indepSetConstraints G`. -/
theorem mem_indepSetConstraints_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (f : MvPolynomial (Fin n) ℝ) :
    f ∈ indepSetConstraints G ↔
      (∃ v : Fin n, f = MvPolynomial.X v ^ 2 - MvPolynomial.X v) ∨
        (∃ u v : Fin n, G.Adj u v ∧ f = MvPolynomial.X u * MvPolynomial.X v) := by
  classical
  simp only [indepSetConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro (⟨v, rfl⟩ | ⟨u, v, ⟨_, hadj⟩, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨u, v, hadj, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩)
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨u, v, ⟨List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange v⟩, hadj⟩,
        rfl⟩

/-- Subsets of `Fin n` of cardinality at most `d`, indexing the rows and columns of a degree-`2d`
moment matrix (`technical-preliminaries.tex:25-32`). -/
abbrev SubsetsLe (n d : ℕ) := { S : Finset (Fin n) // S.card ≤ d }

/-- Square-free monomial `∏ v ∈ S, x_v` associated with a vertex subset `S`. -/
noncomputable def subsetMonomial {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∏ v ∈ S, MvPolynomial.X v

/-- The total degree of `subsetMonomial S` is at most `S.card`. -/
theorem totalDegree_subsetMonomial_le {n : ℕ} (S : Finset (Fin n)) :
    (subsetMonomial S).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetMonomial]
  | insert v s hv ih =>
    rw [subsetMonomial, Finset.prod_insert hv, Finset.card_insert_of_notMem hv]
    calc (MvPolynomial.X v * ∏ u ∈ s, (MvPolynomial.X u : MvPolynomial (Fin n) ℝ)).totalDegree
        ≤ (MvPolynomial.X v : MvPolynomial (Fin n) ℝ).totalDegree +
            (subsetMonomial s).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = 1 + (subsetMonomial s).totalDegree := by rw [MvPolynomial.totalDegree_X]
      _ ≤ s.card + 1 := by omega

/-- The moment matrix `Λ(Ẽ)` of a degree-`2d` pseudoexpectation (`technical-preliminaries.tex:25`).
Its `(I, J)` entry is `Ẽ[x^I · x^J]`. -/
noncomputable def momentMatrix {n d : ℕ} {G : SimpleGraph (Fin n)}
    (E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) (2 * d)) :
    Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  Matrix.of fun I J ↦ E.toLinearMap (subsetMonomial I.1 * subsetMonomial J.1)

/-- Forward direction of the Fact in `technical-preliminaries.tex:35-37`: the moment matrix of any
degree-`2d` pseudoexpectation is positive semidefinite. -/
theorem momentMatrix_posSemidef {n d : ℕ} {G : SimpleGraph (Fin n)}
    (E : Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) (2 * d)) :
    (momentMatrix E).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext I J
    simp [momentMatrix, mul_comm]
  · let f : MvPolynomial (Fin n) ℝ :=
      ∑ I : SubsetsLe n d, MvPolynomial.C (x I) * subsetMonomial I.1
    have hfdeg : 2 * f.totalDegree ≤ 2 * d := by
      apply Nat.mul_le_mul_left 2
      refine MvPolynomial.totalDegree_finsetSum_le fun I _ ↦ ?_
      calc (MvPolynomial.C (x I) * subsetMonomial I.1).totalDegree
          ≤ (MvPolynomial.C (x I)).totalDegree + (subsetMonomial I.1).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = (subsetMonomial I.1).totalDegree := by simp
        _ ≤ I.1.card := totalDegree_subsetMonomial_le I.1
        _ ≤ d := I.2
    have hsq : star x ⬝ᵥ (momentMatrix E *ᵥ x) = E.toLinearMap (f ^ 2) := by
      have hf2 : f ^ 2 = ∑ I : SubsetsLe n d, ∑ J : SubsetsLe n d,
          MvPolynomial.C (x I * x J) * (subsetMonomial I.1 * subsetMonomial J.1) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [map_mul]
        ring
      rw [hf2, map_sum]
      simp_rw [map_sum, MvPolynomial.C_mul', map_smul, smul_eq_mul]
      simp only [dotProduct, mulVec, star_trivial, momentMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
      ring
    rw [hsq]
    exact E.map_sq_nonneg f hfdeg

/-- A matrix on `SubsetsLe n d` is SoS-symmetric if `Λ[I, J]` depends only on `I ∪ J`. -/
def IsSoSSymmetric {n d : ℕ} (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ) : Prop :=
  ∀ I J I' J' : SubsetsLe n d, I.1 ∪ J.1 = I'.1 ∪ J'.1 → Λ I J = Λ I' J'

/-- Characterization of `IsSoSSymmetric`. -/
theorem isSoSSymmetric_iff {n d : ℕ} {Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ} :
    IsSoSSymmetric Λ ↔ ∀ I J I' J' : SubsetsLe n d, I.1 ∪ J.1 = I'.1 ∪ J'.1 → Λ I J = Λ I' J' :=
  Iff.rfl

private lemma exists_union_split_le {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ 2 * d) :
    ∃ I J : SubsetsLe n d, I.1 ∪ J.1 = S := by
  classical
  by_cases hle : S.card ≤ d
  · exact ⟨⟨S, hle⟩, ⟨∅, Nat.zero_le d⟩, by simp⟩
  · have hdl : d ≤ S.card := by omega
    obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq hdl
    have hJcard : (S \ I).card ≤ d := by
      rw [Finset.card_sdiff_of_subset hIS]
      omega
    exact ⟨⟨I, hIcard.le⟩, ⟨S \ I, hJcard⟩, Finset.union_sdiff_of_subset hIS⟩

private noncomputable def multilinearVal {n d : ℕ}
    (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ) (S : Finset (Fin n)) : ℝ :=
  if h : S.card ≤ 2 * d then
    let p := Classical.choose (exists_union_split_le h)
    let q := Classical.choose (Classical.choose_spec (exists_union_split_le h))
    Λ p q
  else 0

private lemma multilinearVal_eq {n d : ℕ} {Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ}
    (hSym : IsSoSSymmetric Λ) (I J : SubsetsLe n d) :
    multilinearVal Λ (I.1 ∪ J.1) = Λ I J := by
  classical
  have hcard : (I.1 ∪ J.1).card ≤ 2 * d :=
    (Finset.card_union_le I.1 J.1).trans (by have := I.2; have := J.2; omega)
  simp only [multilinearVal, dite_eq_left hcard]
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_union_split_le hcard))
  exact hSym _ _ I J hspec

private noncomputable def momentLinearMap {n d : ℕ}
    (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m ∈ p.support, p.coeff m * multilinearVal Λ m.support
  map_add' p q := by
    classical
    have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hsub3 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hsub3 (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm,
      zero_mul]),
      Finset.sum_subset hsub1 (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm,
        zero_mul]),
      Finset.sum_subset hsub2 (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm,
        zero_mul]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by
      simp [AddMonoidAlgebra.coeff_add]
    rw [hadd, add_mul]
  map_smul' c p := by
    classical
    have hsub : (c • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm,
      zero_mul]),
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma momentLinearMap_monomial {n d : ℕ}
    (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ) (m : Fin n →₀ ℕ) (c : ℝ) :
    momentLinearMap Λ (MvPolynomial.monomial m c) = c * multilinearVal Λ m.support := by
  classical
  change ∑ k ∈ (MvPolynomial.monomial m c).support,
    (MvPolynomial.monomial m c).coeff k * multilinearVal Λ k.support = _
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

private lemma card_support_le_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    m.support.card ≤ m.sum fun _ k ↦ k := by
  rw [Finsupp.sum]
  calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
    _ ≤ ∑ v ∈ m.support, m v := Finset.sum_le_sum fun v hv ↦
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

private lemma card_support_le_totalDegree {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {m : Fin n →₀ ℕ} (hm : m ∈ p.support) : m.support.card ≤ p.totalDegree :=
  (card_support_le_sum m).trans (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ k ↦ k) hm)

private lemma support_add_finsupp {n : ℕ} (m₁ m₂ : Fin n →₀ ℕ) :
    (m₁ + m₂).support = m₁.support ∪ m₂.support := by
  ext v
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union, ne_eq,
    Nat.add_eq_zero_iff, not_and_or]

/-- Reverse direction of the Fact in `technical-preliminaries.tex:35-37`: a positive semidefinite,
SoS-symmetric, normalized, independent-set-feasible moment matrix `Λ` on `SubsetsLe n d` induces a
genuine degree-`D` pseudoexpectation (`D ≤ 2 * d`) for `indepSetConstraints G`. -/
noncomputable def pseudoExpectationOfMomentMatrix {n d D : ℕ} {G : SimpleGraph (Fin n)}
    (hD : D ≤ 2 * d)
    (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hPSD : Λ.PosSemidef)
    (hSym : IsSoSSymmetric Λ)
    (hOne : Λ ⟨∅, Nat.zero_le d⟩ ⟨∅, Nat.zero_le d⟩ = 1)
    (hFeas : ∀ I J : SubsetsLe n d, ¬ G.IsIndepSet (I.1 ∪ J.1 : Set (Fin n)) → Λ I J = 0) :
    Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D where
  toLinearMap := momentLinearMap Λ
  map_one := by
    have h1 : (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, momentLinearMap_monomial, Finsupp.support_zero, one_mul]
    simpa using (multilinearVal_eq hSym ⟨∅, Nat.zero_le d⟩ ⟨∅, Nat.zero_le d⟩).trans hOne
  map_sq_nonneg := by
    intro s hs
    have hsdeg : s.totalDegree ≤ d := by omega
    let x : SubsetsLe n d → ℝ := fun I ↦
      ∑ m ∈ s.support.filter (fun m ↦ m.support = I.1), s.coeff m
    let toIdx : (Fin n →₀ ℕ) → SubsetsLe n d := fun m ↦
      if h : m.support.card ≤ d then ⟨m.support, h⟩ else ⟨∅, Nat.zero_le d⟩
    have hmem : ∀ m ∈ s.support, m.support.card ≤ d := fun m hm ↦
      (card_support_le_totalDegree hm).trans hsdeg
    have hval : momentLinearMap Λ (s ^ 2) = star x ⬝ᵥ (Λ *ᵥ x) := by
      have hs_eq : s = ∑ m ∈ s.support, MvPolynomial.monomial m (s.coeff m) :=
        MvPolynomial.as_sum s
      have hsq : s ^ 2 = ∑ m₁ ∈ s.support, ∑ m₂ ∈ s.support,
          MvPolynomial.monomial (m₁ + m₂) (s.coeff m₁ * s.coeff m₂) := by
        conv_lhs => rw [sq, hs_eq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [MvPolynomial.monomial_mul_monomial]
      rw [hsq, map_sum]
      simp_rw [map_sum, momentLinearMap_monomial, support_add_finsupp]
      have hLHS : ∑ m₁ ∈ s.support, ∑ m₂ ∈ s.support,
          (s.coeff m₁ * s.coeff m₂) * multilinearVal Λ (m₁.support ∪ m₂.support) =
          ∑ m₁ ∈ s.support, ∑ m₂ ∈ s.support,
            (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂) := by
        refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
        simp only [toIdx, dite_eq_left (hmem m₁ hm₁), dite_eq_left (hmem m₂ hm₂)]
        rw [multilinearVal_eq hSym ⟨m₁.support, hmem m₁ hm₁⟩ ⟨m₂.support, hmem m₂ hm₂⟩]
      rw [hLHS]
      have hfilt : ∀ I : SubsetsLe n d,
          s.support.filter (fun m ↦ m.support = I.1) = s.support.filter (fun m ↦ toIdx m = I) := by
        intro I; ext m; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hm, hEq⟩
          exact ⟨hm, Subtype.ext (by simp [toIdx, dite_eq_left (hmem m hm), hEq])⟩
        · rintro ⟨hm, hEq⟩
          simp only [toIdx, dite_eq_left (hmem m hm)] at hEq
          exact ⟨hm, congrArg Subtype.val hEq⟩
      symm
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, x, Finset.sum_mul]
      have h1 : ∑ I : SubsetsLe n d, ∑ J : SubsetsLe n d,
          ∑ m₂ ∈ s.support.filter (fun m ↦ m.support = J.1),
          ∑ m₁ ∈ s.support.filter (fun m ↦ m.support = I.1),
            s.coeff m₁ * (Λ I J * s.coeff m₂) =
          ∑ I : SubsetsLe n d, ∑ m₁ ∈ s.support.filter (fun m ↦ toIdx m = I),
          ∑ J : SubsetsLe n d, ∑ m₂ ∈ s.support.filter (fun m ↦ toIdx m = J),
            (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂) := by
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        have hswap : ∑ J : SubsetsLe n d,
            ∑ m₂ ∈ s.support.filter (fun m ↦ m.support = J.1),
            ∑ m₁ ∈ s.support.filter (fun m ↦ m.support = I.1),
              s.coeff m₁ * (Λ I J * s.coeff m₂) =
            ∑ J : SubsetsLe n d,
            ∑ m₁ ∈ s.support.filter (fun m ↦ m.support = I.1),
            ∑ m₂ ∈ s.support.filter (fun m ↦ m.support = J.1),
              s.coeff m₁ * (Λ I J * s.coeff m₂) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr (hfilt I) fun m₁ hm₁ ↦ ?_
        have hm₁I : toIdx m₁ = I := (Finset.mem_filter.mp hm₁).2
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        refine Finset.sum_congr (hfilt J) fun m₂ hm₂ ↦ ?_
        have hm₂J : toIdx m₂ = J := (Finset.mem_filter.mp hm₂).2
        rw [hm₁I, hm₂J]; ring
      rw [h1]
      have hinner : ∀ I : SubsetsLe n d, ∀ m₁ ∈ s.support.filter (fun m ↦ toIdx m = I),
          ∑ J : SubsetsLe n d, ∑ m₂ ∈ s.support.filter (fun m ↦ toIdx m = J),
            (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂) =
          ∑ m₂ ∈ s.support,
            (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂) :=
        fun _ m₁ _ ↦ Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      calc ∑ I : SubsetsLe n d, ∑ m₁ ∈ s.support.filter (fun m ↦ toIdx m = I),
            ∑ J : SubsetsLe n d, ∑ m₂ ∈ s.support.filter (fun m ↦ toIdx m = J),
              (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂)
          = ∑ I : SubsetsLe n d, ∑ m₁ ∈ s.support.filter (fun m ↦ toIdx m = I),
              ∑ m₂ ∈ s.support,
                (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂) :=
            Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl (hinner I)
        _ = ∑ m₁ ∈ s.support, ∑ m₂ ∈ s.support,
              (s.coeff m₁ * s.coeff m₂) * Λ (toIdx m₁) (toIdx m₂) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hval]
    exact hPSD.dotProduct_mulVec_nonneg x
  map_mul_eq_zero := by
    intro f hf q _
    rw [mem_indepSetConstraints_iff] at hf
    rcases hf with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
    · have hq : q = ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m) :=
        MvPolynomial.as_sum q
      rw [hq, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hx2 : (MvPolynomial.X v : MvPolynomial (Fin n) ℝ) ^ 2 =
          MvPolynomial.monomial (Finsupp.single v 2) 1 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
      rw [mul_sub, hx2, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, map_sub,
        momentLinearMap_monomial, momentLinearMap_monomial]
      have hsupp : (m + Finsupp.single v 2).support = (m + Finsupp.single v 1).support := by
        rw [support_add_finsupp, support_add_finsupp]
        congr 1
        ext w; by_cases h : w = v <;> simp [h]
      rw [hsupp, sub_self]
    · have hq : q = ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m) :=
        MvPolynomial.as_sum q
      rw [hq, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hxu : MvPolynomial.X u * MvPolynomial.X v =
          (MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 :
            MvPolynomial (Fin n) ℝ) := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hxu, MvPolynomial.monomial_mul_monomial, mul_one, momentLinearMap_monomial]
      have hsub : {u, v} ⊆ (m + (Finsupp.single u 1 + Finsupp.single v 1)).support := by
        intro w hw
        rw [support_add_finsupp, support_add_finsupp]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp))
      have hnotind : ¬ G.IsIndepSet
          ((m + (Finsupp.single u 1 + Finsupp.single v 1)).support : Set (Fin n)) := by
        intro hind
        exact hind (hsub (by simp)) (hsub (by simp)) hadj.ne hadj
      by_cases hcard : (m + (Finsupp.single u 1 + Finsupp.single v 1)).support.card ≤ 2 * d
      · obtain ⟨I, J, hIJ⟩ := exists_union_split_le hcard
        rw [← hIJ, multilinearVal_eq hSym I J]
        have : ¬ G.IsIndepSet (I.1 ∪ J.1 : Set (Fin n)) := by
          rw [← Finset.coe_union, hIJ]
          exact hnotind
        rw [hFeas I J this, mul_zero]
      · simp [multilinearVal, dite_eq_right hcard]

/-- Evaluation of `pseudoExpectationOfMomentMatrix` on a single variable `X v` (for `1 ≤ d`). -/
theorem pseudoExpectationOfMomentMatrix_apply_X {n d D : ℕ} {G : SimpleGraph (Fin n)}
    (hD : D ≤ 2 * d) (hd : 1 ≤ d)
    (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hPSD : Λ.PosSemidef) (hSym : IsSoSSymmetric Λ)
    (hOne : Λ ⟨∅, Nat.zero_le d⟩ ⟨∅, Nat.zero_le d⟩ = 1)
    (hFeas : ∀ I J : SubsetsLe n d, ¬ G.IsIndepSet (I.1 ∪ J.1 : Set (Fin n)) → Λ I J = 0)
    (v : Fin n) :
    (pseudoExpectationOfMomentMatrix hD Λ hPSD hSym hOne hFeas).toLinearMap (MvPolynomial.X v) =
      Λ ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩ := by
  change momentLinearMap Λ (MvPolynomial.monomial (Finsupp.single v 1) 1) = _
  have hsupp : (Finsupp.single v (1 : ℕ)).support = {v} := by
    ext w; by_cases h : w = v <;> simp [h]
  rw [momentLinearMap_monomial, one_mul, hsupp]
  simpa using multilinearVal_eq hSym ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩

/-- Objective value of `pseudoExpectationOfMomentMatrix` on `∑ v, X v`. -/
theorem pseudoExpectationOfMomentMatrix_objective {n d D : ℕ} {G : SimpleGraph (Fin n)}
    (hD : D ≤ 2 * d) (hd : 1 ≤ d)
    (Λ : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ)
    (hPSD : Λ.PosSemidef) (hSym : IsSoSSymmetric Λ)
    (hOne : Λ ⟨∅, Nat.zero_le d⟩ ⟨∅, Nat.zero_le d⟩ = 1)
    (hFeas : ∀ I J : SubsetsLe n d, ¬ G.IsIndepSet (I.1 ∪ J.1 : Set (Fin n)) → Λ I J = 0) :
    (pseudoExpectationOfMomentMatrix hD Λ hPSD hSym hOne hFeas).toLinearMap
      (indepSetObjective n) =
        ∑ v : Fin n, Λ ⟨{v}, by simpa using hd⟩ ⟨∅, Nat.zero_le d⟩ := by
  rw [indepSetObjective, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦
    pseudoExpectationOfMomentMatrix_apply_X hD hd Λ hPSD hSym hOne hFeas v

/-- Every actual independent set `S` of `G` yields a degree-`D` pseudoexpectation (for any `D`)
whose objective value equals `S.card`. -/
noncomputable def pseudoExpectationOfIndepSet {n D : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n)) (hS : G.IsIndepSet (S : Set (Fin n))) :
    Cslib.Logic.PL.SOS.PseudoExpectation (indepSetConstraints G) D :=
  Cslib.Logic.PL.SOS.PseudoExpectation.ofEval (fun v ↦ if v ∈ S then (1 : ℝ) else 0) (by
    intro f hf
    rw [mem_indepSetConstraints_iff] at hf
    rcases hf with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
    · simp only [map_sub, map_pow, MvPolynomial.eval_X]
      split_ifs <;> ring
    · simp only [map_mul, MvPolynomial.eval_X]
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · exact False.elim (hS hu hv hadj.ne hadj)
        · simp [hu, hv]
      · simp [hu])

/-- The objective value of `pseudoExpectationOfIndepSet S hS` is `S.card`. -/
theorem pseudoExpectationOfIndepSet_objective {n D : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n)) (hS : G.IsIndepSet (S : Set (Fin n))) :
    (pseudoExpectationOfIndepSet (D := D) S hS).toLinearMap (indepSetObjective n) =
      (S.card : ℝ) := by
  rw [pseudoExpectationOfIndepSet, Cslib.Logic.PL.SOS.PseudoExpectation.ofEval_apply,
    indepSetObjective, map_sum]
  simp [MvPolynomial.eval_X]

/-- **Caro–Wei theorem**: every finite simple graph `G` has an independent set of size at least
`∑ v, 1 / (deg v + 1)`. -/
theorem exists_indepSet_caro_wei {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧
      ∑ v : V, ((G.degree v + 1 : ℕ) : ℝ)⁻¹ ≤ (S.card : ℝ) := by
  classical
  suffices h : ∀ k : ℕ, ∀ A : Finset V, A.card = k →
      ∃ S : Finset V, S ⊆ A ∧ G.IsIndepSet (S : Set V) ∧
        ∑ v ∈ A, (((A.filter (G.Adj v)).card + 1 : ℕ) : ℝ)⁻¹ ≤ (S.card : ℝ) by
    obtain ⟨S, _, hS, hbound⟩ := h (Fintype.card V) Finset.univ Finset.card_univ
    refine ⟨S, hS, ?_⟩
    convert hbound using 2 with v
    have hdeg : (Finset.univ.filter (G.Adj v)).card = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨v, hvA, hvmin⟩ :=
        A.exists_min_image (fun u ↦ (A.filter (G.Adj u)).card) hne
      let N : Finset V := insert v (A.filter (G.Adj v))
      let A' : Finset V := A \ N
      have hNA : N ⊆ A := by
        intro u hu
        simp only [N, Finset.mem_insert, Finset.mem_filter] at hu
        rcases hu with rfl | ⟨huA, _⟩ <;> assumption
      have hvNotAdj : v ∉ A.filter (G.Adj v) := by simp
      have hNcard : N.card = (A.filter (G.Adj v)).card + 1 := by
        rw [Finset.card_insert_of_notMem hvNotAdj]
      have hA'lt : A'.card < k := by
        have hpos : 0 < N.card := by rw [hNcard]; omega
        have hNle : N.card ≤ A.card := Finset.card_le_card hNA
        rw [Finset.card_sdiff_of_subset hNA, hA]
        omega
      obtain ⟨S', hS'A', hS'ind, hS'bound⟩ := ih A'.card hA'lt A' rfl
      have hvNotS' : v ∉ S' := fun hvS' ↦ by
        have := hS'A' hvS'
        simp [A', N] at this
      refine ⟨insert v S', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hvA (hS'A'.trans Finset.sdiff_subset)
      · intro x hx y hy hxy hadj
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy rfl
        · have hyA' := hS'A' hy
          simp only [A', N, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at hyA'
          exact hyA'.2 (Or.inr ⟨hyA'.1, hadj⟩)
        · have hxA' := hS'A' hx
          simp only [A', N, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter] at hxA'
          exact hxA'.2 (Or.inr ⟨hxA'.1, hadj.symm⟩)
        · exact hS'ind hx hy hxy hadj
      · rw [Finset.card_insert_of_notMem hvNotS', Nat.cast_add, Nat.cast_one]
        have hsplit : ∑ u ∈ A, (((A.filter (G.Adj u)).card + 1 : ℕ) : ℝ)⁻¹ =
            ∑ u ∈ N, (((A.filter (G.Adj u)).card + 1 : ℕ) : ℝ)⁻¹ +
              ∑ u ∈ A', (((A.filter (G.Adj u)).card + 1 : ℕ) : ℝ)⁻¹ := by
          have hdisj : Disjoint N A' := Finset.disjoint_sdiff
          rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset hNA]
        rw [hsplit]
        have hNle : ∑ u ∈ N, (((A.filter (G.Adj u)).card + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
          have hpos : (0 : ℝ) < ((A.filter (G.Adj v)).card + 1 : ℕ) := by positivity
          calc ∑ u ∈ N, (((A.filter (G.Adj u)).card + 1 : ℕ) : ℝ)⁻¹
              ≤ ∑ _u ∈ N, (((A.filter (G.Adj v)).card + 1 : ℕ) : ℝ)⁻¹ := by
                refine Finset.sum_le_sum fun u hu ↦ ?_
                have hmin := hvmin u (hNA hu)
                gcongr
            _ = (N.card : ℝ) * (((A.filter (G.Adj v)).card + 1 : ℕ) : ℝ)⁻¹ := by simp
            _ = 1 := by rw [hNcard]; exact mul_inv_cancel₀ hpos.ne'
        have hA'le : ∑ u ∈ A', (((A.filter (G.Adj u)).card + 1 : ℕ) : ℝ)⁻¹ ≤ (S'.card : ℝ) := by
          refine (Finset.sum_le_sum fun u _ ↦ ?_).trans hS'bound
          have hsub : A'.filter (G.Adj u) ⊆ A.filter (G.Adj u) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          have hle := Finset.card_le_card hsub
          gcongr
        linarith

/-- **Turán independent set lower bound**: every graph `G` on `Fin n` has an independent set of
size at least `n^2 / (2 |E(G)| + n)`. -/
theorem exists_indepSet_turan {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) ∧
      ((n : ℝ) ^ 2) / (2 * (G.edgeFinset.card : ℝ) + n) ≤ (S.card : ℝ) := by
  classical
  obtain ⟨S, hS, hcw⟩ := exists_indepSet_caro_wei G
  refine ⟨S, hS, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hden : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) + n := by positivity
    rw [div_le_iff₀ hden]
    have hhand : ∑ v : Fin n, ((G.degree v + 1 : ℕ) : ℝ) =
        2 * (G.edgeFinset.card : ℝ) + n := by
      have h1 : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges G
      push_cast
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Nat.cast_sum, h1, Nat.cast_mul, Nat.cast_ofNat]
    have hcs : ((n : ℝ) ^ 2) ≤
        (∑ v : Fin n, ((G.degree v + 1 : ℕ) : ℝ)⁻¹) *
          (∑ v : Fin n, ((G.degree v + 1 : ℕ) : ℝ)) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun v ↦ Real.sqrt (((G.degree v + 1 : ℕ) : ℝ)⁻¹))
        (fun v ↦ Real.sqrt ((G.degree v + 1 : ℕ) : ℝ))
      have h1 : ∑ v : Fin n, Real.sqrt (((G.degree v + 1 : ℕ) : ℝ)⁻¹) *
          Real.sqrt ((G.degree v + 1 : ℕ) : ℝ) = n := by
        calc ∑ v : Fin n, Real.sqrt (((G.degree v + 1 : ℕ) : ℝ)⁻¹) *
              Real.sqrt ((G.degree v + 1 : ℕ) : ℝ)
            = ∑ _v : Fin n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.sqrt_one]
          _ = n := by simp
      rw [h1] at hsq
      refine hsq.trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (by positivity)
      · exact Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (by positivity)
    rw [hhand] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hcw hden.le)

end Papers.arxiv_2111_09250

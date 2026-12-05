module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Extended
   double covers of non-symmetric association schemes of class $2$", arXiv:2109.14810v2,
   https://arxiv.org/abs/2109.14810v2. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Delsarte
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2109_14810.MainResults

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cocktail-Party Fission and Non-Self-Duality of Extended Double Covers

Section 1 (`\label{intro}`, lines 162--179) of Ikuta and Munemasa, *Extended double covers of
non-symmetric association schemes of class $2$*, `arXiv:2109.14810v2` (manuscript dated
February 18, 2022).

## Main declarations

* `Papers.«arxiv-2109.14810».edcSymmetrization`: the symmetrization $\{C_0, C_1 + C_2, C_3\}$
  of the extended double cover `{C₀, C₁, C₂, C₃}`.
* `Papers.«arxiv-2109.14810».isSymmAssociationScheme_edcSymmetrization`: `{C₀, C₁ + C₂, C₃}`
  is a symmetric association scheme of class $2$.
* `Papers.«arxiv-2109.14810».edcSymmetrizationIsoCocktailParty`: the nontrivial relation
  $C_1 + C_2$ defines a graph isomorphic to `SimpleGraph.cocktailPartyGraph (Fintype.card X + 1)`,
  establishing that `{C₀, C₁, C₂, C₃}` is a non-symmetric fission of a cocktail party graph.
* `Papers.«arxiv-2109.14810».not_isFormallySelfDual_edcIdempotent` and
  `Papers.«arxiv-2109.14810».not_exists_perm_valency_eq_multiplicity_edcAdj`: disproofs of the
  Section 1 claim ("and self-dual") for `edcIdempotent` and across every ordering of every
  primitive idempotent basis of `edcAdj A`.

## Source correspondence

* Section 1 `\label{intro}` ("is a non-symmetric fission of a cocktail party graph, and
  self-dual"):
  * Fission of cocktail party graph: `edcSymmetrization`,
    `isSymmAssociationScheme_edcSymmetrization`, `edcSymmetrizationIsoCocktailParty`.
  * Refutation of self-duality: `not_isFormallySelfDual_edcIdempotent`,
    `not_exists_perm_valency_eq_multiplicity_edcAdj`,
    `not_exists_perm_firstEigenmatrix_eq_secondEigenmatrix_edcAdj`.
-/

public section

namespace Papers.arxiv_2109_14810

open scoped Matrix
open AssociationScheme

/-! ### Symmetrization and Cocktail-Party Fission -/

section CocktailPartyFission

/-- The symmetrization $\{C_0, C_1 + C_2, C_3\}$ of the extended double cover adjacency matrices
`edcAdj A`. -/
@[expose] noncomputable def edcSymmetrization {X : Type*} [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) (i : Fin 3) : Matrix (EDCVertex X) (EDCVertex X) ℂ :=
  match i with
  | 0 => edcAdj A 0
  | 1 => edcAdj A 1 + edcAdj A 2
  | 2 => edcAdj A 3

/-- Definitional unfolding of `edcSymmetrization`. -/
lemma edcSymmetrization_def {X : Type*} [DecidableEq X] (A : Fin 3 → Matrix X X ℂ)
    (i : Fin 3) :
    edcSymmetrization A i =
      match i with
      | 0 => edcAdj A 0
      | 1 => edcAdj A 1 + edcAdj A 2
      | 2 => edcAdj A 3 := rfl

@[simp, grind =] lemma edcSymmetrization_zero {X : Type*} [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) : edcSymmetrization A 0 = edcAdj A 0 := rfl

@[simp, grind =] lemma edcSymmetrization_one {X : Type*} [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) : edcSymmetrization A 1 = edcAdj A 1 + edcAdj A 2 := rfl

@[simp, grind =] lemma edcSymmetrization_two {X : Type*} [DecidableEq X]
    (A : Fin 3 → Matrix X X ℂ) : edcSymmetrization A 2 = edcAdj A 3 := rfl

private lemma fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma edcSymm_isZeroOne {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 3) :
    IsZeroOneMatrix (edcSymmetrization A i) := by
  have hAs := isAssociationScheme_edcAdj hA hns
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact hAs.isZeroOneMatrix 0
  · intro u v
    rcases hAs.isZeroOneMatrix 1 u v with h10 | h11
    · rcases hAs.isZeroOneMatrix 2 u v with h20 | h21
      · left; simp [h10, h20]
      · right; simp [h10, h21]
    · have h20 := apply_eq_zero_of_ne_of_sum_allOnes hAs.isZeroOneMatrix hAs.sum_eq_allOnes
        h11 (by decide : (2 : Fin 4) ≠ 1)
      right; simp [h11, h20]
  · exact hAs.isZeroOneMatrix 3

private lemma edcSymm_ne_zero {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 3) :
    edcSymmetrization A i ≠ 0 := by
  have hAs := isAssociationScheme_edcAdj hA hns
  rcases fin_three_cases i with rfl | rfl | rfl
  · exact hAs.ne_zero 0
  · obtain ⟨x⟩ := hA.nonempty_vertex
    intro h0
    have hev := congr_fun (congr_fun h0 (.inl (.inl ()))) (.inl (.inr x))
    have h1 : edcAdj A 1 (.inl (.inl ())) (.inl (.inr x)) = 1 := by
      rw [edcAdj_one, fromBlocks4_def]; simp
    have h2 := apply_eq_zero_of_ne_of_sum_allOnes hAs.isZeroOneMatrix hAs.sum_eq_allOnes
      h1 (by decide : (2 : Fin 4) ≠ 1)
    simp only [edcSymmetrization_one, Matrix.add_apply, Matrix.zero_apply, h1, h2, add_zero] at hev
    exact one_ne_zero hev
  · exact hAs.ne_zero 3

private noncomputable def symmCoeff (m : ℂ) (i j k : Fin 3) : ℂ :=
  match i, j, k with
  | 0, j, k => if k = j then 1 else 0
  | i, 0, k => if k = i then 1 else 0
  | 1, 1, 0 => 2 * m
  | 1, 1, 1 => 2 * (m - 1)
  | 1, 1, 2 => 2 * m
  | 1, 2, 1 => 1
  | 2, 1, 1 => 1
  | 2, 2, 0 => 1
  | _, _, _ => 0

private lemma edcSymm_mul_eq_sum {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i j : Fin 3) :
    edcSymmetrization A i * edcSymmetrization A j =
      ∑ k : Fin 3, symmCoeff (Fintype.card X : ℂ) i j k • edcSymmetrization A k := by
  have h0 : edcAdj A 0 = 1 := edcAdj_zero A
  have h11 := edcAdj_one_sq hA hns
  have h22 := edcAdj_two_sq hA hns
  have h12 := edcAdj_one_mul_two hA hns
  have h21 := edcAdj_two_mul_one hA hns
  have h13 := edcAdj_one_mul_three hA hns
  have h31 := edcAdj_three_mul_one hA hns
  have h23 := edcAdj_two_mul_three hA hns
  have h32 := edcAdj_three_mul_two hA hns
  have h33 := edcAdj_three_sq hA hns
  rw [Fin.sum_univ_three]
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl
  · simp [symmCoeff, h0]
  · simp [symmCoeff, h0]
  · simp [symmCoeff, h0]
  · simp [symmCoeff, h0]
  · simp only [edcSymmetrization_zero, edcSymmetrization_one, edcSymmetrization_two,
      Matrix.add_mul, Matrix.mul_add, h11, h12, h21, h22, symmCoeff, h0]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [edcSymmetrization_one, edcSymmetrization_two,
      Matrix.add_mul, h13, h23, symmCoeff, zero_smul, zero_add, add_zero, one_smul]
    rw [add_comm]
  · simp [symmCoeff, h0]
  · simp only [edcSymmetrization_two, edcSymmetrization_one,
      Matrix.mul_add, h31, h32, symmCoeff, zero_smul, zero_add, add_zero, one_smul]
    rw [add_comm]
  · simp [symmCoeff, h33]

/-- The symmetrization `{C₀, C₁ + C₂, C₃}` of the extended double cover is a symmetric class-2
association scheme on `EDCVertex X`. -/
theorem isSymmAssociationScheme_edcSymmetrization {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    IsSymmAssociationScheme (0 : Fin 3) (edcSymmetrization A) := by
  have hsym : ∀ i : Fin 3, (edcSymmetrization A i).IsSymm := fun i ↦ by
    rcases fin_three_cases i with rfl | rfl | rfl
    · rw [Matrix.IsSymm, edcSymmetrization_zero, edcAdj_zero, Matrix.transpose_one]
    · rw [Matrix.IsSymm, edcSymmetrization_one, Matrix.transpose_add,
        edcAdj_one_transpose, edcAdj_two_transpose, add_comm]
    · rw [Matrix.IsSymm, edcSymmetrization_two, edcAdj_three_transpose]
  refine ⟨⟨edcSymm_isZeroOne hA hns, edcSymm_ne_zero hA hns, edcAdj_zero A, ?_,
    fun i ↦ ⟨i, (hsym i).eq⟩, fun i j ↦ ⟨_, edcSymm_mul_eq_sum hA hns i j⟩⟩, hsym⟩
  rw [Fin.sum_univ_three]
  simpa [Fin.sum_univ_four, add_assoc] using sum_edcAdj A

/-- Each matrix `edcSymmetrization A i` lies in the Bose--Mesner algebra of `edcAdj A`, showing
that `edcAdj A` is a fission of `edcSymmetrization A`. -/
theorem edcSymmetrization_mem_boseMesner {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (i : Fin 3) :
    edcSymmetrization A i ∈ (isAssociationScheme_edcAdj hA hns).boseMesnerSubalgebra := by
  have hAs := isAssociationScheme_edcAdj hA hns
  fin_cases i
  · exact hAs.apply_mem_boseMesnerSubmodule 0
  · exact hAs.boseMesnerSubalgebra.add_mem
      (hAs.apply_mem_boseMesnerSubmodule 1) (hAs.apply_mem_boseMesnerSubmodule 2)
  · exact hAs.apply_mem_boseMesnerSubmodule 3

private def edcCocktailEquiv {X : Type*} {m : ℕ} (eX : X ≃ Fin m) :
    EDCVertex X ≃ Fin (m + 1) × Bool where
  toFun
    | .inl (.inl ()) => (0, false)
    | .inr (.inr ()) => (0, true)
    | .inl (.inr x) => ((eX x).succ, false)
    | .inr (.inl x) => ((eX x).succ, true)
  invFun p :=
    Fin.cases
      (if p.2 then .inr (.inr ()) else .inl (.inl ()))
      (fun k ↦ if p.2 then .inr (.inl (eX.symm k)) else .inl (.inr (eX.symm k)))
      p.1
  left_inv x := by rcases x with ((⟨⟩ | x) | (x | ⟨⟩)) <;> simp
  right_inv p := by
    rcases p with ⟨i, b⟩
    refine Fin.cases ?_ ?_ i <;> (cases b <;> simp)

private lemma edcAdj_three_apply_eq_one_iff {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) (u v : EDCVertex X) :
    edcAdj A 3 u v = 1 ↔
      (u = .inl (.inl ()) ∧ v = .inr (.inr ())) ∨
      (u = .inr (.inr ()) ∧ v = .inl (.inl ())) ∨
      (∃ x : X, u = .inl (.inr x) ∧ v = .inr (.inl x)) ∨
      (∃ x : X, u = .inr (.inl x) ∧ v = .inl (.inr x)) := by
  rw [edcAdj_three_eq hA hns, fromBlocks4_def]
  rcases u with (⟨⟩ | x) | (x | ⟨⟩) <;> rcases v with (⟨⟩ | y) | (y | ⟨⟩) <;>
    simp [Matrix.one_apply, eq_comm]

private lemma edcCocktailEquiv_fst_eq_iff {X : Type*} {m : ℕ} (eX : X ≃ Fin m)
    {A : Fin 3 → Matrix X X ℂ} [Fintype X] [DecidableEq X]
    (hA : IsAssociationScheme (0 : Fin 3) A) (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A)
    (u v : EDCVertex X) :
    (edcCocktailEquiv eX u).1 = (edcCocktailEquiv eX v).1 ↔ u = v ∨ edcAdj A 3 u v = 1 := by
  have hfst : ∀ w : EDCVertex X, (edcCocktailEquiv eX w).1 =
      match w with
      | .inl (.inl ()) => 0
      | .inr (.inr ()) => 0
      | .inl (.inr x) => (eX x).succ
      | .inr (.inl x) => (eX x).succ := fun w ↦ by
    rcases w with (⟨⟩ | x) | (x | ⟨⟩) <;> rfl
  rw [hfst u, hfst v, edcAdj_three_apply_eq_one_iff hA hns]
  rcases u with (⟨⟩ | x) | (x | ⟨⟩) <;> rcases v with (⟨⟩ | y) | (y | ⟨⟩) <;>
    first
    | (simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), Fin.succ_inj, eX.injective.eq_iff]
       done)
    | simp [Fin.succ_inj, eX.injective.eq_iff, eq_comm (a := x) (b := y)]

/-- The non-diagonal relation $C_1 + C_2$ of `edcSymmetrization A` defines a simple graph
isomorphic to `SimpleGraph.cocktailPartyGraph (Fintype.card X + 1)`, confirming that
`edcAdj A` is a non-symmetric fission of a cocktail party graph (`main.tex:162-165`). -/
noncomputable def edcSymmetrizationIsoCocktailParty {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    (isSymmAssociationScheme_edcSymmetrization hA hns).1.toSimpleGraph (i := 1) (by decide)
        ((isSymmAssociationScheme_edcSymmetrization hA hns).isSymm 1) ≃g
      SimpleGraph.cocktailPartyGraph (Fintype.card X + 1) where
  toEquiv := edcCocktailEquiv (Fintype.equivFin X)
  map_rel_iff' {u v} := by
    have hAs := isAssociationScheme_edcAdj hA hns
    change (edcCocktailEquiv (Fintype.equivFin X) u).1 ≠
        (edcCocktailEquiv (Fintype.equivFin X) v).1 ↔
      edcSymmetrization A 1 u v = 1
    rw [ne_eq, edcCocktailEquiv_fst_eq_iff (Fintype.equivFin X) hA hns u v, not_or]
    have h01 : u = v ↔ edcAdj A 0 u v = 1 := by
      rw [edcAdj_zero]; by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    rw [h01, edcSymmetrization_one]
    constructor
    · rintro ⟨h0ne, h3ne⟩
      obtain ⟨k, hk, _⟩ := hAs.existsUnique_apply_eq_one u v
      have hk12 : k = 1 ∨ k = 2 := by
        fin_cases k
        · exact absurd hk h0ne
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hk h3ne
      rcases hk12 with rfl | rfl
      · have h20 := apply_eq_zero_of_ne_of_sum_allOnes hAs.isZeroOneMatrix hAs.sum_eq_allOnes
          hk (by decide : (2 : Fin 4) ≠ 1)
        simp [hk, h20]
      · have h10 := apply_eq_zero_of_ne_of_sum_allOnes hAs.isZeroOneMatrix hAs.sum_eq_allOnes
          hk (by decide : (1 : Fin 4) ≠ 2)
        simp [hk, h10]
    · intro hsum
      have h12 : edcAdj A 1 u v = 1 ∨ edcAdj A 2 u v = 1 := by
        rcases hAs.isZeroOneMatrix 1 u v with h1 | h1
        · rcases hAs.isZeroOneMatrix 2 u v with h2 | h2
          · simp only [Matrix.add_apply, h1, h2, add_zero] at hsum
            exact absurd hsum zero_ne_one
          · exact Or.inr h2
        · exact Or.inl h1
      rcases h12 with h1 | h2
      · exact ⟨fun h0 ↦ one_ne_zero (h0.symm.trans (apply_eq_zero_of_ne_of_sum_allOnes
          hAs.isZeroOneMatrix hAs.sum_eq_allOnes h1 (by decide : (0 : Fin 4) ≠ 1))),
          fun h3 ↦ one_ne_zero (h3.symm.trans (apply_eq_zero_of_ne_of_sum_allOnes
          hAs.isZeroOneMatrix hAs.sum_eq_allOnes h1 (by decide : (3 : Fin 4) ≠ 1)))⟩
      · exact ⟨fun h0 ↦ one_ne_zero (h0.symm.trans (apply_eq_zero_of_ne_of_sum_allOnes
          hAs.isZeroOneMatrix hAs.sum_eq_allOnes h2 (by decide : (0 : Fin 4) ≠ 2))),
          fun h3 ↦ one_ne_zero (h3.symm.trans (apply_eq_zero_of_ne_of_sum_allOnes
          hAs.isZeroOneMatrix hAs.sum_eq_allOnes h2 (by decide : (3 : Fin 4) ≠ 2)))⟩

end CocktailPartyFission

/-! ### Refutation of Self-Duality (Section 1) -/

section NonSelfDuality

/-- **Refutation of Section 1 ("and self-dual")**: the repaired primitive idempotent basis
`edcIdempotent A` of the extended double cover is NOT formally self-dual for any non-symmetric
class-2 association scheme (`P ≠ Q`), because $m_1 = (m+1)/2 \ne m = k_1$ for $m \ge 3$. -/
theorem not_isFormallySelfDual_edcIdempotent {X : Type*} [Fintype X] [DecidableEq X]
    {A : Fin 3 → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin 3) A)
    (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A) :
    ¬ (isPrimitiveIdempotentBasis_edcIdempotent hA hns).IsFormallySelfDual := by
  intro hsd
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  have heq := hsd.multiplicity_eq_valency 1
  have hm1 := (multiplicity_edcIdempotent hA hns).2.1
  have hk1 := valency_edcAdj_one hA hns
  rw [hm1, hk1] at heq
  omega

/-- Strong basis-independent refutation: for *every* primitive idempotent basis `(E' j)_{j ∈ J}`
of `edcAdj A` and *every* bijection `σ : Fin 4 ≃ J`, the multiplicity `multiplicity (E' (σ 1))`
cannot match the valency `valency (edcAdj A) 1` (indeed, `1` and `2` cannot map to any relation
with matching valency, as $(m+1)/2 \notin \{1, m\}$ for $m \ge 3$). -/
theorem not_exists_perm_valency_eq_multiplicity_edcAdj {X J : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] {A : Fin 3 → Matrix X X ℂ}
    (hA : IsAssociationScheme (0 : Fin 3) A) (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A)
    {j₀ : J} {E' : J → Matrix (EDCVertex X) (EDCVertex X) ℂ}
    (hE' : (isAssociationScheme_edcAdj hA hns).IsPrimitiveIdempotentBasis j₀ E') :
    ¬ ∃ σ : Fin 4 ≃ J, ∀ i : Fin 4,
      valency (edcAdj A) i = AssociationScheme.multiplicity (E' (σ i)) := by
  rintro ⟨σ, hmatch⟩
  have hm3 : 3 ≤ Fintype.card X := three_le_card_of_not_isSymm hA hns
  obtain ⟨τ, ⟨hτ, _⟩, _⟩ :=
    (isPrimitiveIdempotentBasis_edcIdempotent hA hns).existsUnique_equiv hE'
  have hmulti := multiplicity_edcIdempotent hA hns
  have hm_eq : AssociationScheme.multiplicity (edcIdempotent A 1) =
      valency (edcAdj A) (σ.symm (τ 1)) := by
    rw [hτ 1, hmatch (σ.symm (τ 1)), σ.apply_symm_apply]
  have hk_cases : ∀ i : Fin 4,
      valency (edcAdj A) i = 1 ∨ valency (edcAdj A) i = Fintype.card X := fun i ↦ by
    fin_cases i
    · exact Or.inl (valency_edcAdj_zero hA hns)
    · exact Or.inr (valency_edcAdj_one hA hns)
    · exact Or.inr (valency_edcAdj_two hA hns)
    · exact Or.inl (valency_edcAdj_three hA hns)
  rw [hmulti.2.1] at hm_eq
  rcases hk_cases (σ.symm (τ 1)) with h1 | hm
  · rw [← hm_eq] at h1; omega
  · rw [← hm_eq] at hm; omega

/-- Complete eigenmatrix refutation of Section 1 ("and self-dual"): for *every* primitive
idempotent basis `E' : Fin 4 → Matrix (EDCVertex X) (EDCVertex X) ℂ` of `edcAdj A` and *every*
permutation `σ : Fin 4 ≃ Fin 4` of the idempotents (fixing `0` or arbitrary), the reindexed first
eigenmatrix `P` cannot equal the second eigenmatrix `Q` (nor its entrywise conjugate). -/
theorem not_exists_perm_firstEigenmatrix_eq_secondEigenmatrix_edcAdj {X : Type*} [Fintype X]
    [DecidableEq X] {A : Fin 3 → Matrix X X ℂ}
    (hA : IsAssociationScheme (0 : Fin 3) A) (hns : ¬ IsSymmAssociationScheme (0 : Fin 3) A)
    {j₀ : Fin 4} {E' : Fin 4 → Matrix (EDCVertex X) (EDCVertex X) ℂ}
    (hE' : (isAssociationScheme_edcAdj hA hns).IsPrimitiveIdempotentBasis j₀ E') :
    (∀ σ : Fin 4 ≃ Fin 4,
      firstEigenmatrix (edcAdj A) (E' ∘ σ) ≠ secondEigenmatrix (edcAdj A) (E' ∘ σ)) ∧
    (∀ σ : Fin 4 ≃ Fin 4,
      firstEigenmatrix (edcAdj A) (E' ∘ σ) ≠ (secondEigenmatrix (edcAdj A) (E' ∘ σ)).map star) := by
  have hfail : ∀ σ : Fin 4 ≃ Fin 4, ∃ i : Fin 4,
      firstEigenmatrix (edcAdj A) (E' ∘ σ) 0 i ≠ secondEigenmatrix (edcAdj A) (E' ∘ σ) 0 i ∧
      firstEigenmatrix (edcAdj A) (E' ∘ σ) 0 i ≠
        star (secondEigenmatrix (edcAdj A) (E' ∘ σ) 0 i) := by
    intro σ
    let k₀ : Fin 4 := σ.symm j₀
    have hEσ : (isAssociationScheme_edcAdj hA hns).IsPrimitiveIdempotentBasis k₀ (E' ∘ σ) :=
      hE'.reindex σ (by simp [k₀])
    obtain ⟨τ, ⟨hτ, _⟩, _⟩ :=
      hEσ.existsUnique_equiv (isPrimitiveIdempotentBasis_edcIdempotent hA hns)
    have hP0 : ∀ i : Fin 4,
        firstEigenmatrix (edcAdj A) (E' ∘ σ) 0 i = edcEigenmatrix (Fintype.card X) (τ 0) i := by
      intro i
      rw [← firstEigenmatrix_edcAdj hA hns, firstEigenmatrix_apply, firstEigenmatrix_apply, hτ 0]
    have hQ0 : ∀ i : Fin 4,
        secondEigenmatrix (edcAdj A) (E' ∘ σ) 0 i =
          (AssociationScheme.multiplicity ((E' ∘ σ) i) : ℂ) :=
      fun i ↦ hEσ.secondEigenmatrix_i₀ i
    have hQ0_star : ∀ i : Fin 4,
        star (secondEigenmatrix (edcAdj A) (E' ∘ σ) 0 i) =
          (AssociationScheme.multiplicity ((E' ∘ σ) i) : ℂ) := by
      intro i; rw [hQ0 i, Complex.star_def, Complex.conj_natCast]
    have hnot_neg_one : ∀ i : Fin 4,
        (-1 : ℂ) ≠ (AssociationScheme.multiplicity ((E' ∘ σ) i) : ℂ) := by
      intro i heq
      have hre := congr_arg Complex.re heq
      simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
      have hn : (0 : ℝ) ≤ (AssociationScheme.multiplicity ((E' ∘ σ) i) : ℝ) := Nat.cast_nonneg _
      linarith
    have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases hfin4 (τ 0) with h0 | h1 | h2 | h3
    · by_contra! hall
      apply not_exists_perm_valency_eq_multiplicity_edcAdj hA hns hE'
      refine ⟨σ, fun i ↦ ?_⟩
      have hi : firstEigenmatrix (edcAdj A) (E' ∘ σ) 0 i =
          secondEigenmatrix (edcAdj A) (E' ∘ σ) 0 i := by
        by_contra hne
        have hhall := hall i hne
        rw [hQ0_star i, ← hQ0 i] at hhall
        exact hne hhall
      rw [hP0 i, h0, hQ0 i] at hi
      have hval : edcEigenmatrix (Fintype.card X) 0 i = (valency (edcAdj A) i : ℂ) := by
        rw [← firstEigenmatrix_edcAdj hA hns]
        exact (isPrimitiveIdempotentBasis_edcIdempotent hA hns).firstEigenmatrix_j₀ i
      rw [hval] at hi
      exact Nat.cast_injective hi
    · refine ⟨3, ?_⟩
      rw [hP0 3, h1, hQ0_star 3, hQ0 3]
      simp only [edcEigenmatrix_apply, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte]
      exact ⟨hnot_neg_one 3, hnot_neg_one 3⟩
    · refine ⟨3, ?_⟩
      rw [hP0 3, h2, hQ0_star 3, hQ0 3]
      simp only [edcEigenmatrix_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact ⟨hnot_neg_one 3, hnot_neg_one 3⟩
    · refine ⟨1, ?_⟩
      rw [hP0 1, h3, hQ0_star 1, hQ0 1]
      simp only [edcEigenmatrix_apply, Fin.isValue, Fin.reduceEq, one_ne_zero, or_self,
        ↓reduceIte]
      exact ⟨hnot_neg_one 1, hnot_neg_one 1⟩
  constructor
  · intro σ hPQ
    obtain ⟨i, hi, _⟩ := hfail σ
    exact hi (congr_fun (congr_fun hPQ 0) i)
  · intro σ hPQ
    obtain ⟨i, _, hi⟩ := hfail σ
    have h0i := congr_fun (congr_fun hPQ 0) i
    rw [Matrix.map_apply] at h0i
    exact hi h0i

end NonSelfDuality

end Papers.arxiv_2109_14810

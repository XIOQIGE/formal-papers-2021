module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2111_03526.Contraction

/-!
# Proper and Type-`P` Solution Counting in `[n]`

Formalizes the integer interval `[n] = {1, ..., n}` counting helpers and Section 2 counting
lemmas of `solutions-systems-draft_06.tex`: finite solution sets
in `[n]`, general upper bounds and positive-matrix lower bounds for proper solutions, and upper
bounds for solutions intersecting a set `Z` in at least one or two coordinates.

## Main declarations

* `intInterval`, `intInterval_def`, `mem_intInterval`, `card_intInterval`,
  `pos_of_mem_intInterval`: the finite integer interval `{1, ..., n}`.
* `solFinset`, `properSolFinset`, `typeSolFinset`, `card_properSolFinset_le_card_solFinset`,
  `ncard_solSet_inter_intInterval`, `ncard_properSolSet_inter_intInterval`,
  `ncard_typeSolSet_inter_intInterval`, `card_typeSolFinset_singleton_eq`,
  `card_typeSolFinset_eq_sum`, `card_typeSolFinset_validPartSet`: finite solution sets in `[n]^m`,
  their `Set.ncard` identifications, and their partition sum decomposition.
* `card_solFinset_le`, `card_properSolFinset_le`, `exists_pos_mul_pow_le_card_properSolFinset`,
  `proper_sols_count`: counting bounds `|S₀(A, b) ∩ [n]^m| ≤ |S(A, b) ∩ [n]^m| ≤ n^(m - rk(A))`
  and the matching `Ω(n^(m - rk(A)))` lower bound for positive matrices.
* `card_filter_typeSolFinset_compl_le`, `card_filter_typeSolFinset_singleton_inter_nonempty_le`,
  `exists_card_filter_typeSolFinset_inter_nonempty_le`, `card_filter_typeSolFinset_ne_bot_le`,
  `exists_card_filter_typeSolFinset_ne_bot_inter_nonempty_le`,
  `exists_card_filter_typeSolFinset_inter_two_le`, `sols_with_fixed_elts_one`,
  `sols_with_fixed_elts_two`: upper bounds (both uniform over `#Z ≤ K` and asymptotic for fixed
  `Z`) on type-`P` solutions meeting `Z` in at least one or two coordinates.
* `threeAPMatrix_proper_sols_count`: joint non-vacuity and concrete counting witness on the 3-AP
  matrix `threeAPMatrix`.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`:
* `\label{lemma:proper_sols_count}`: `card_solFinset_le`, `card_properSolFinset_le`,
  `exists_pos_mul_pow_le_card_properSolFinset`, `proper_sols_count`.
* `\label{lemma:sols_with_fixed_elts}`: `exists_card_filter_typeSolFinset_inter_nonempty_le`,
  `exists_card_filter_typeSolFinset_inter_two_le`, `sols_with_fixed_elts_one`,
  `sols_with_fixed_elts_two`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Matrix
open scoped Matrix Finset Asymptotics

/-! ### 1. The integer interval `[n]` and solution finsets -/

section IntInterval

/-- The finite integer interval `[n] = {1, ..., n}` inside `ℤ`. -/
def intInterval (n : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) (n : ℤ)

theorem intInterval_def (n : ℕ) : intInterval n = Finset.Icc (1 : ℤ) (n : ℤ) := rfl

@[simp, grind =]
theorem mem_intInterval {n : ℕ} {z : ℤ} : z ∈ intInterval n ↔ 1 ≤ z ∧ z ≤ (n : ℤ) := by
  simp [intInterval_def]

@[simp]
theorem intInterval_zero : intInterval 0 = ∅ := by
  ext z; simp; omega

/-- Cardinality of `intInterval n` equals `n`. -/
theorem card_intInterval (n : ℕ) : #(intInterval n) = n := by
  rw [intInterval_def, Int.card_Icc]; omega

/-- Every element of `intInterval n` is strictly positive. -/
theorem pos_of_mem_intInterval {n : ℕ} {z : ℤ} (hz : z ∈ intInterval n) : 0 < z := by
  simp only [mem_intInterval] at hz; omega

end IntInterval

section SolutionFinsets

/-- Finite set of solutions `x ∈ S(A, b)` with all coordinates in `[n]`. -/
noncomputable def solFinset {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) : Finset (col → ℤ) :=
  @Finset.filter _ (fun x ↦ x ∈ solSet A b) (Classical.decPred _)
    (Fintype.piFinset fun _ ↦ intInterval n)

theorem solFinset_def {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    solFinset A b n = @Finset.filter _ (fun x ↦ x ∈ solSet A b) (Classical.decPred _)
      (Fintype.piFinset fun _ ↦ intInterval n) := rfl

@[simp, grind =]
theorem mem_solFinset {row col : Type*} [Fintype col] [DecidableEq col]
    {A : Matrix row col ℤ} {b : row → ℤ} {n : ℕ} {x : col → ℤ} :
    x ∈ solFinset A b n ↔ A *ᵥ x = b ∧ ∀ j, 1 ≤ x j ∧ x j ≤ (n : ℤ) := by
  rw [solFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]
  simp only [mem_solSet, mem_intInterval]
  exact and_comm

theorem coe_solFinset {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    (solFinset A b n : Set (col → ℤ)) = {x ∈ solSet A b | ∀ j, x j ∈ intInterval n} := by
  ext x
  rw [Finset.mem_coe, solFinset_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Fintype.mem_piFinset, Set.mem_sep_iff, and_comm]

/-- Finite set of proper solutions `x ∈ S₀(A, b)` with all coordinates in `[n]`. -/
noncomputable def properSolFinset {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) : Finset (col → ℤ) :=
  @Finset.filter _ (fun x ↦ x ∈ properSolSet A b) (Classical.decPred _)
    (Fintype.piFinset fun _ ↦ intInterval n)

theorem properSolFinset_def {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    properSolFinset A b n = @Finset.filter _ (fun x ↦ x ∈ properSolSet A b) (Classical.decPred _)
      (Fintype.piFinset fun _ ↦ intInterval n) := rfl

@[simp, grind =]
theorem mem_properSolFinset {row col : Type*} [Fintype col] [DecidableEq col]
    {A : Matrix row col ℤ} {b : row → ℤ} {n : ℕ} {x : col → ℤ} :
    x ∈ properSolFinset A b n ↔
      A *ᵥ x = b ∧ Function.Injective x ∧ ∀ j, 1 ≤ x j ∧ x j ≤ (n : ℤ) := by
  rw [properSolFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]
  simp only [mem_properSolSet, mem_intInterval]
  tauto

theorem coe_properSolFinset {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    (properSolFinset A b n : Set (col → ℤ)) =
      {x ∈ properSolSet A b | ∀ j, x j ∈ intInterval n} := by
  ext x
  rw [Finset.mem_coe, properSolFinset_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Fintype.mem_piFinset, Set.mem_sep_iff, and_comm]

theorem properSolFinset_subset_solFinset {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    properSolFinset A b n ⊆ solFinset A b n := by
  intro x hx; simp only [mem_properSolFinset] at hx; simp [hx.1, hx.2.2]

/-- Bound `#(properSolFinset A b n) ≤ #(solFinset A b n)`. -/
theorem card_properSolFinset_le_card_solFinset {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    #(properSolFinset A b n) ≤ #(solFinset A b n) :=
  Finset.card_le_card (properSolFinset_subset_solFinset A b n)

/-- Finite set of type-`P` solutions `x ∈ S_Pset(A, b)` with all coordinates in `[n]`. -/
noncomputable def typeSolFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    Finset (Fin m → ℤ) :=
  @Finset.filter _ (fun x ↦ x ∈ typeSolSet A Pset b) (Classical.decPred _)
    (Fintype.piFinset fun _ ↦ intInterval n)

theorem typeSolFinset_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    typeSolFinset A Pset b n = @Finset.filter _ (fun x ↦ x ∈ typeSolSet A Pset b)
      (Classical.decPred _) (Fintype.piFinset fun _ ↦ intInterval n) := rfl

@[simp, grind =]
theorem mem_typeSolFinset {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ} {n : ℕ}
    {x : Fin m → ℤ} :
    x ∈ typeSolFinset A Pset b n ↔
      A *ᵥ x = b ∧ solFinpartition x ∈ Pset ∧ ∀ j, 1 ≤ x j ∧ x j ≤ (n : ℤ) := by
  rw [typeSolFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), Fintype.mem_piFinset]
  simp only [mem_typeSolSet, mem_intInterval]
  tauto

theorem coe_typeSolFinset {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    (typeSolFinset A Pset b n : Set (Fin m → ℤ)) =
      {x ∈ typeSolSet A Pset b | ∀ j, x j ∈ intInterval n} := by
  ext x
  rw [Finset.mem_coe, typeSolFinset_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Fintype.mem_piFinset, Set.mem_sep_iff, and_comm]

theorem typeSolFinset_singleton_bot {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℤ)
    (n : ℕ) : typeSolFinset A {⊥} b n = properSolFinset A b n := by
  ext x; simp [solFinpartition_eq_bot_iff_injective]

/-- Identification of `{x ∈ solSet A b | ∀ j, x j ∈ intInterval n}.ncard` with
`#(solFinset A b n)`. -/
theorem ncard_solSet_inter_intInterval {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    {x ∈ solSet A b | ∀ j, x j ∈ intInterval n}.ncard = #(solFinset A b n) := by
  rw [← coe_solFinset, Set.ncard_coe_finset]

/-- Identification of `{x ∈ properSolSet A b | ∀ j, x j ∈ intInterval n}.ncard` with
`#(properSolFinset A b n)`. -/
theorem ncard_properSolSet_inter_intInterval {row col : Type*} [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    {x ∈ properSolSet A b | ∀ j, x j ∈ intInterval n}.ncard = #(properSolFinset A b n) := by
  rw [← coe_properSolFinset, Set.ncard_coe_finset]

/-- Identification of `{x ∈ typeSolSet A Pset b | ∀ j, x j ∈ intInterval n}.ncard` with
`#(typeSolFinset A Pset b n)`. -/
theorem ncard_typeSolSet_inter_intInterval {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    {x ∈ typeSolSet A Pset b | ∀ j, x j ∈ intInterval n}.ncard = #(typeSolFinset A Pset b n) := by
  rw [← coe_typeSolFinset, Set.ncard_coe_finset]

/-- Cardinality of singleton-type solutions in `[n]` reduces to proper solutions of the
contracted matrix `contractedMatrix A P`. -/
theorem card_typeSolFinset_singleton_eq {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (n : ℕ) :
    #(typeSolFinset A {P} b n) = #(properSolFinset (contractedMatrix A P) b n) := by
  rw [typeSolFinset_def, properSolFinset_def]
  exact card_filter_typeSolSet_singleton_eq A P b (intInterval n)

/-- Partition sum decomposition of `#(typeSolFinset A Pset b n)` over `P ∈ Pset`. -/
theorem card_typeSolFinset_eq_sum {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ) (n : ℕ) :
    #(typeSolFinset A Pset b n) = ∑ P ∈ Pset, #(typeSolFinset A {P} b n) := by
  have hbi : typeSolFinset A Pset b n = Pset.biUnion fun P ↦ typeSolFinset A {P} b n := by
    ext x
    simp only [mem_typeSolFinset, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨fun ⟨hx0, hxP, hxI⟩ ↦ ⟨solFinpartition x, hxP, hx0, rfl, hxI⟩,
      fun ⟨P, hP, hx0, hxP, hxI⟩ ↦ ⟨hx0, hxP ▸ hP, hxI⟩⟩
  rw [hbi, Finset.card_biUnion]
  intro P₁ _ P₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_typeSolFinset, Finset.mem_singleton] at hx₁ hx₂
  exact hne (hx₁.2.1.symm.trans hx₂.2.1)

/-- Expansion of `#(typeSolFinset A (validPartSet A) b n)` as a sum of contracted proper solution
counts over `P ∈ validPartSet A`. -/
theorem card_typeSolFinset_validPartSet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℤ)
    (n : ℕ) :
    #(typeSolFinset A (validPartSet A) b n) =
      ∑ P ∈ validPartSet A, #(properSolFinset (contractedMatrix A P) b n) := by
  rw [card_typeSolFinset_eq_sum]
  exact Finset.sum_congr rfl fun P _ ↦ card_typeSolFinset_singleton_eq A P b n

end SolutionFinsets

/-! ### 2. Counting proper and all solutions in `[n]` (`lemma:proper_sols_count`) -/

section ProperSolsCount

private lemma exists_pos_nat_mul_eq_intCast {s : Type*} [Finite s] (v : s → ℚ) :
    ∃ (d : ℕ) (x : s → ℤ), 0 < d ∧ ∀ j, (x j : ℚ) = (d : ℚ) * v j := by
  have := Fintype.ofFinite s
  let d : ℕ := ∏ j : s, (v j).den
  have hd : 0 < d := Finset.prod_pos fun j _ ↦ Rat.den_pos (v j)
  refine ⟨d, fun j ↦ (v j).num * ↑(d / (v j).den), hd, fun j ↦ ?_⟩
  have hdvd : (v j).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hj_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (v j))
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hj_ne, ← Rat.mul_den_eq_num]
  field_simp

private lemma real_div_two_mul_le (n D : ℕ) (hD : 0 < D) (hn : 2 * D ≤ n) :
    (1 / (2 * (D : ℝ))) * (n : ℝ) ≤ ((n / D : ℕ) : ℝ) := by
  have hlt : n < D * (n / D + 1) := Nat.lt_mul_div_succ n hD
  have hlt_r : (n : ℝ) < (D : ℝ) * ((n / D : ℕ) + 1) := by exact_mod_cast hlt
  have hn_r : (2 : ℝ) * (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have h1 : (n : ℝ) ≤ 2 * (D : ℝ) * ((n / D : ℕ) : ℝ) := by nlinarith
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Upper bound `#(solFinset A b n) ≤ n ^ (Fintype.card col - intRank A)` for any finite
integer matrix `A` and right-hand side `b`. -/
theorem card_solFinset_le {row col : Type*} [Finite row] [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    #(solFinset A b n) ≤ n ^ (Fintype.card col - intRank A) := by
  classical
  let Aℚ : Matrix row col ℚ := A.map ((↑) : ℤ → ℚ)
  obtain ⟨S, T, hdet⟩ := Matrix.exists_row_col_basis_submatrix Aℚ
  let Q : Finset col := Finset.univ.image T
  have hQcard : #Q = intRank A := by
    rw [Finset.card_image_of_injective _ T.injective, Finset.card_univ, Fintype.card_fin,
      intRank_def]
  let φ : (col → ℤ) → (↥Qᶜ → ℤ) := fun x j ↦ x j.1
  have hmaps : Set.MapsTo φ (solFinset A b n)
      (Fintype.piFinset fun (_ : ↥Qᶜ) ↦ intInterval n) := by
    intro x hx
    simp only [Finset.mem_coe, mem_solFinset] at hx
    simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_intInterval, φ]
    intro j
    exact hx.2 j.1
  have hinj : Set.InjOn φ (solFinset A b n) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, mem_solFinset] at hx hy
    have hagree : ∀ j ∉ Q, x j = y j := fun j hj ↦
      congrFun hxy ⟨j, Finset.mem_compl.mpr hj⟩
    let z : col → ℚ := fun j ↦ (x j : ℚ) - (y j : ℚ)
    have hz_off : ∀ j ∉ Q, z j = 0 := fun j hj ↦ by
      simp [z, hagree j hj]
    have hmul_z : Aℚ *ᵥ z = 0 := by
      ext a
      have hx_a : (A *ᵥ x) a = b a := congrFun hx.1 a
      have hy_a : (A *ᵥ y) a = b a := congrFun hy.1 a
      simp only [mulVec, dotProduct, Aℚ, map_apply, z, mul_sub, Finset.sum_sub_distrib,
        Pi.zero_apply]
      have hcast (w : col → ℤ) :
          (∑ j : col, (A a j : ℚ) * (w j : ℚ)) = ((∑ j : col, A a j * w j : ℤ) : ℚ) := by
        push_cast; rfl
      rw [hcast x, hcast y]
      change (((A *ᵥ x) a : ℚ) - ((A *ᵥ y) a : ℚ)) = 0
      rw [hx_a, hy_a, sub_self]
    have hsub_mul : (Aℚ.submatrix S T) *ᵥ (fun k ↦ z (T k)) = 0 := by
      ext i
      simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
      have hsum_img : (∑ k : Fin Aℚ.rank, Aℚ (S i) (T k) * z (T k)) =
          ∑ j ∈ Q, Aℚ (S i) j * z j :=
        (Finset.sum_image (f := fun j ↦ Aℚ (S i) j * z j)
          (fun k₁ _ k₂ _ hk ↦ T.injective hk)).symm
      rw [hsum_img, Finset.sum_subset (Finset.subset_univ Q) (fun j _ hj ↦ by
        rw [hz_off j hj, mul_zero])]
      simpa [mulVec, dotProduct] using congrFun hmul_z (S i)
    have hM_inj : Function.Injective (Aℚ.submatrix S T).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
    have hz_T : (fun k ↦ z (T k)) = 0 := hM_inj (hsub_mul.trans (Matrix.mulVec_zero _).symm)
    ext j
    by_cases hj : j ∈ Q
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      have hk0 : z (T k) = 0 := congrFun hz_T k
      exact Int.cast_injective (α := ℚ) (sub_eq_zero.mp hk0)
    · exact hagree j hj
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, card_intInterval, Finset.card_univ,
    Fintype.card_coe, Finset.card_compl, hQcard] at hcard
  exact hcard

/-- Upper bound `#(properSolFinset A b n) ≤ n ^ (Fintype.card col - intRank A)`. -/
theorem card_properSolFinset_le {row col : Type*} [Finite row] [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) (n : ℕ) :
    #(properSolFinset A b n) ≤ n ^ (Fintype.card col - intRank A) :=
  (card_properSolFinset_le_card_solFinset A b n).trans (card_solFinset_le A b n)

/-- Lower bound for positive integer matrices: if `IsPositive A` and `(solSet A b).Nonempty`, then
there exist `c > 0` and `N₀` such that `c * n ^ (|col| - intRank A) ≤ #(properSolFinset A b n)`
for all `n ≥ N₀`. -/
theorem exists_pos_mul_pow_le_card_properSolFinset {row col : Type*} [Fintype col] [DecidableEq col]
    {A : Matrix row col ℤ} {b : row → ℤ} (hA : IsPositive A) (hne : (solSet A b).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (Fintype.card col - intRank A) ≤ (#(properSolFinset A b n) : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hcol : IsEmpty col
  · have hrank0 : intRank A = 0 := intRank_eq_zero_of_isEmpty_cols A
    have hcard0 : Fintype.card col = 0 := Fintype.card_eq_zero
    refine ⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩
    rw [hcard0, hrank0, Nat.sub_zero, pow_zero, mul_one]
    have hx₀_mem : x₀ ∈ properSolFinset A b n := by
      simp only [mem_properSolFinset]
      exact ⟨mem_solSet.mp hx₀, fun j₁ ↦ isEmptyElim j₁, fun j ↦ isEmptyElim j⟩
    have hpos : 1 ≤ #(properSolFinset A b n) := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
    exact_mod_cast hpos
  · rw [not_isEmpty_iff] at hcol
    let Aℚ : Matrix row col ℚ := A.map ((↑) : ℤ → ℚ)
    let K := LinearMap.ker Aℚ.mulVecLin
    let d : ℕ := Fintype.card col - intRank A
    have hrank_add : intRank A + Module.finrank ℚ K = Fintype.card col := by
      have h := LinearMap.finrank_range_add_finrank_ker Aℚ.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at h
      simpa [intRank_def, Matrix.rank, Aℚ, K] using h
    have hfin_K : Module.finrank ℚ K = d := by
      have hle := intRank_le_card_cols A
      omega
    let Bℚ : Module.Basis (Fin d) ℚ K :=
      (Module.finBasis ℚ K).reindex (finCongr hfin_K)
    have he_all : ∀ k : Fin d, ∃ (den : ℕ) (ek : col → ℤ),
        0 < den ∧ ∀ j, (ek j : ℚ) = (den : ℚ) * (Bℚ k : col → ℚ) j :=
      fun k ↦ exists_pos_nat_mul_eq_intCast (Bℚ k : col → ℚ)
    let den : Fin d → ℕ := fun k ↦ (he_all k).choose
    let e : Fin d → col → ℤ := fun k ↦ (he_all k).choose_spec.choose
    have hden_pos : ∀ k, 0 < den k := fun k ↦ (he_all k).choose_spec.choose_spec.1
    have he_cast : ∀ k j, (e k j : ℚ) = (den k : ℚ) * (Bℚ k : col → ℚ) j :=
      fun k ↦ (he_all k).choose_spec.choose_spec.2
    have he_sol : ∀ k, A *ᵥ (e k) = 0 := by
      intro k
      have hker : Aℚ *ᵥ (Bℚ k : col → ℚ) = 0 := LinearMap.mem_ker.mp (Bℚ k).2
      ext a
      have hq : (Aℚ *ᵥ fun j ↦ (e k j : ℚ)) a = (den k : ℚ) * (Aℚ *ᵥ (Bℚ k : col → ℚ)) a := by
        simp only [mulVec, dotProduct, Aℚ, map_apply, he_cast, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hker, Pi.zero_apply, mul_zero] at hq
      have hq' : ((A *ᵥ e k) a : ℚ) = (Aℚ *ᵥ fun j ↦ (e k j : ℚ)) a := by
        simp only [mulVec, dotProduct, Aℚ, map_apply, Int.cast_sum, Int.cast_mul]
      exact Int.cast_injective (α := ℚ) (hq'.trans hq)
    obtain ⟨u, ⟨hu0, huinj⟩, hupos⟩ := hA.exists_proper_pos_sol
    let X₀ : ℕ := Finset.univ.sup fun j : col ↦ (x₀ j).natAbs
    let Mu : ℕ := Finset.univ.sup fun j : col ↦ (u j).natAbs
    let eBound : Fin d → ℕ := fun k ↦ Finset.univ.sup fun j : col ↦ (e k j).natAbs
    let Me : ℕ := ∑ k : Fin d, eBound k
    have hx₀_le (j : col) : |x₀ j| ≤ (X₀ : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr (Finset.le_sup (f := fun i : col ↦ (x₀ i).natAbs) (Finset.mem_univ j))
    have hu_le (j : col) : u j ≤ (Mu : ℤ) := by
      have h1 : |u j| ≤ (Mu : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact Int.ofNat_le.mpr (Finset.le_sup (f := fun i : col ↦ (u i).natAbs) (Finset.mem_univ j))
      exact (le_abs_self (u j)).trans h1
    have hMu_pos : 1 ≤ Mu := by
      obtain ⟨j₀⟩ := hcol
      have h1 : 1 ≤ (u j₀).natAbs := by
        have := hupos j₀
        omega
      have h2 : (u j₀).natAbs ≤ Mu := Finset.le_sup (f := fun j : col ↦ (u j).natAbs)
        (Finset.mem_univ j₀)
      exact h1.trans h2
    have he_le (k : Fin d) (j : col) : |e k j| ≤ (eBound k : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr
        (Finset.le_sup (f := fun i : col ↦ (e k i).natAbs) (Finset.mem_univ j))
    let D : ℕ := 8 * Mu * (Me + 1)
    have hD_pos : 0 < D := by positivity
    let N₀ : ℕ := 16 * Mu * (X₀ + Me + 2)
    let c : ℝ := (1 / (2 * (D : ℝ))) ^ d
    have hc_pos : 0 < c := by positivity
    refine ⟨c, hc_pos, N₀, fun n hn ↦ ?_⟩
    let B : ℕ := n / (2 * Mu)
    let L : ℕ := n / D
    have hB_upper : 2 * Mu * B ≤ n := Nat.mul_div_le n (2 * Mu)
    have hB_lower : n + 1 ≤ 2 * Mu * (B + 1) := by
      have hlt : n < 2 * Mu * (n / (2 * Mu) + 1) := Nat.lt_mul_div_succ n (by omega)
      exact hlt
    have hL_upper : D * L ≤ n := Nat.mul_div_le n D
    have hL_Me : 8 * Mu * L * Me ≤ n := by
      calc 8 * Mu * L * Me = (8 * Mu * Me) * L := by ring
        _ ≤ (8 * Mu * (Me + 1)) * L := by gcongr; omega
        _ = D * L := by rfl
        _ ≤ n := hL_upper
    have hN₀_Mu : 16 * Mu * (X₀ + 2) ≤ n := by
      calc 16 * Mu * (X₀ + 2) ≤ 16 * Mu * (X₀ + Me + 2) := by gcongr; omega
        _ = N₀ := rfl
        _ ≤ n := hn
    have hX₀_n : 8 * X₀ ≤ n := by
      have h1 : 8 * X₀ ≤ 16 * Mu * (X₀ + 2) := by nlinarith [hMu_pos]
      exact h1.trans hN₀_Mu
    have hsep : 2 * X₀ + 2 * L * Me + 1 ≤ B := by
      have hmul : 4 * Mu * (2 * X₀ + 2 * L * Me + 1) + 4 * Mu < 4 * Mu * B + 4 * Mu := by
        have h1 : 8 * Mu * (X₀ + 1) ≤ n := by
          have h2 : 8 * Mu * (X₀ + 1) ≤ 16 * Mu * (X₀ + 2) := by nlinarith
          exact h2.trans hN₀_Mu
        have h2 : 4 * Mu * (2 * X₀ + 2 * L * Me + 1) + 4 * Mu =
            8 * Mu * (X₀ + 1) + 8 * Mu * L * Me := by ring
        have h3 : 2 * n + 2 ≤ 4 * Mu * B + 4 * Mu := by linarith
        linarith
      nlinarith
    have hsepℤ : 2 * (X₀ : ℤ) + 2 * (L : ℤ) * (Me : ℤ) + 1 ≤ (B : ℤ) := by
      exact_mod_cast hsep
    let y : (Fin d → Fin L) → (col → ℤ) := fun t j ↦
      x₀ j + (B : ℤ) * u j + ∑ k : Fin d, (t k : ℤ) * e k j
    have hy_sum_bound (t : Fin d → Fin L) (j : col) :
        |∑ k : Fin d, (t k : ℤ) * e k j| ≤ (L : ℤ) * (Me : ℤ) := by
      calc |∑ k : Fin d, (t k : ℤ) * e k j|
          ≤ ∑ k : Fin d, |(t k : ℤ) * e k j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin d, ((t k : ℕ) : ℤ) * |e k j| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        _ ≤ ∑ k : Fin d, (L : ℤ) * (eBound k : ℤ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have htk : ((t k : ℕ) : ℤ) ≤ (L : ℤ) := Int.ofNat_le.mpr (t k).isLt.le
            exact mul_le_mul htk (he_le k j) (abs_nonneg _) (Int.natCast_nonneg _)
        _ = (L : ℤ) * (Me : ℤ) := by
            rw [← Finset.mul_sum]; simp [Me]
    have hy_mem (t : Fin d → Fin L) : y t ∈ properSolFinset A b n := by
      simp only [mem_properSolFinset]
      refine ⟨?_, ?_, ?_⟩
      · ext a
        have hx₀a : (A *ᵥ x₀) a = b a := congrFun (mem_solSet.mp hx₀) a
        have hua : (A *ᵥ u) a = 0 := congrFun hu0 a
        have hea (k : Fin d) : (A *ᵥ e k) a = 0 := congrFun (he_sol k) a
        simp only [mulVec, dotProduct] at hx₀a hua hea ⊢
        have hlin : (∑ j : col, A a j * y t j) =
            (∑ j : col, A a j * x₀ j) + (B : ℤ) * (∑ j : col, A a j * u j) +
              ∑ k : Fin d, (t k : ℤ) * (∑ j : col, A a j * e k j) := by
          calc ∑ j : col, A a j * y t j
              = ∑ j : col, (A a j * x₀ j + (B : ℤ) * (A a j * u j) +
                  ∑ k : Fin d, (t k : ℤ) * (A a j * e k j)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [y, mul_add, Finset.mul_sum]
                congr 1
                · ring
                · refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = (∑ j : col, A a j * x₀ j) + (B : ℤ) * (∑ j : col, A a j * u j) +
                  ∑ k : Fin d, (t k : ℤ) * (∑ j : col, A a j * e k j) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum]
        rw [hlin, hx₀a, hua, mul_zero, add_zero]
        simp [hea]
      · intro i j hij
        by_contra hne_ij
        have hui : 1 ≤ |u i - u j| := Int.one_le_abs (sub_ne_zero.mpr (huinj.ne hne_ij))
        have hB_nn : (0 : ℤ) ≤ (B : ℤ) := Int.natCast_nonneg B
        have hx₀_dif : |x₀ i - x₀ j| ≤ 2 * (X₀ : ℤ) := by
          have := hx₀_le i; have := hx₀_le j
          exact (abs_sub (x₀ i) (x₀ j)).trans (by omega)
        have he_dif : |∑ k : Fin d, (t k : ℤ) * e k i - ∑ k : Fin d, (t k : ℤ) * e k j| ≤
            2 * (L : ℤ) * (Me : ℤ) := by
          have hi := hy_sum_bound t i; have hj := hy_sum_bound t j
          exact (abs_sub _ _).trans (by linarith)
        have hd0 : (y t i - y t j) = (B : ℤ) * (u i - u j) +
            ((x₀ i - x₀ j) + (∑ k : Fin d, (t k : ℤ) * e k i -
              ∑ k : Fin d, (t k : ℤ) * e k j)) := by
          simp only [y]; ring
        rw [hij, sub_self] at hd0
        have hBu : (B : ℤ) ≤ |(B : ℤ) * (u i - u j)| := by
          rw [abs_mul, abs_of_nonneg hB_nn]
          exact le_mul_of_one_le_right hB_nn hui
        have heq_neg : (B : ℤ) * (u i - u j) = -((x₀ i - x₀ j) +
            (∑ k : Fin d, (t k : ℤ) * e k i - ∑ k : Fin d, (t k : ℤ) * e k j)) :=
          eq_neg_of_add_eq_zero_left hd0.symm
        have hbound : (B : ℤ) ≤ 2 * (X₀ : ℤ) + 2 * (L : ℤ) * (Me : ℤ) := by
          calc (B : ℤ) ≤ |(B : ℤ) * (u i - u j)| := hBu
            _ = |(x₀ i - x₀ j) +
                  (∑ k : Fin d, (t k : ℤ) * e k i - ∑ k : Fin d, (t k : ℤ) * e k j)| := by
                rw [heq_neg, abs_neg]
            _ ≤ |x₀ i - x₀ j| +
                  |∑ k : Fin d, (t k : ℤ) * e k i - ∑ k : Fin d, (t k : ℤ) * e k j| :=
                abs_add_le _ _
            _ ≤ 2 * (X₀ : ℤ) + 2 * (L : ℤ) * (Me : ℤ) := by linarith
        omega
      · intro j
        have hx_abs := abs_le.mp (hx₀_le j)
        have he_abs := abs_le.mp (hy_sum_bound t j)
        have hBu_lo : (B : ℤ) ≤ (B : ℤ) * u j :=
          le_mul_of_one_le_right (Int.natCast_nonneg B) (hupos j)
        have hBu_hi : (B : ℤ) * u j ≤ (B : ℤ) * (Mu : ℤ) :=
          mul_le_mul_of_nonneg_left (hu_le j) (Int.natCast_nonneg B)
        have hL_Me' : 8 * L * Me ≤ n := by
          calc 8 * L * Me = 8 * 1 * L * Me := by ring
            _ ≤ 8 * Mu * L * Me := by gcongr
            _ ≤ n := hL_Me
        have hsum_hiℤ : 8 * ((X₀ : ℤ) + (B : ℤ) * (Mu : ℤ) + (L : ℤ) * (Me : ℤ)) ≤
            8 * (n : ℤ) := by
          have hsum : 8 * (X₀ + B * Mu + L * Me) ≤ 8 * n := by
            nlinarith [hX₀_n, hB_upper, hL_Me']
          exact_mod_cast hsum
        have hX₀_nn : (0 : ℤ) ≤ (X₀ : ℤ) := Int.natCast_nonneg X₀
        have hLM_nn : (0 : ℤ) ≤ (L : ℤ) * (Me : ℤ) := by positivity
        constructor
        · change 1 ≤ x₀ j + (B : ℤ) * u j + ∑ k : Fin d, (t k : ℤ) * e k j
          linarith
        · change x₀ j + (B : ℤ) * u j + ∑ k : Fin d, (t k : ℤ) * e k j ≤ (n : ℤ)
          linarith
    have hy_inj : Function.Injective y := by
      intro t₁ t₂ h
      have hsum_eq : ∑ k : Fin d, ((t₁ k : ℚ) - (t₂ k : ℚ)) • (fun j ↦ (e k j : ℚ)) = 0 := by
        ext j
        have hj := congrFun h j
        simp only [y] at hj
        have hdiff : (∑ k : Fin d, (t₁ k : ℤ) * e k j) -
            (∑ k : Fin d, (t₂ k : ℤ) * e k j) = 0 := by linarith
        have hq := congrArg ((↑) : ℤ → ℚ) hdiff
        push_cast at hq
        simpa [sub_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
          using hq
      have hsum_K : ∑ k : Fin d, (((t₁ k : ℚ) - (t₂ k : ℚ)) * (den k : ℚ)) • Bℚ k = 0 := by
        apply Subtype.ext
        ext j
        have hj := congrFun hsum_eq j
        simpa [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, he_cast, mul_assoc] using hj
      have hcoeff := Fintype.linearIndependent_iff.mp Bℚ.linearIndependent
        (fun k ↦ ((t₁ k : ℚ) - (t₂ k : ℚ)) * (den k : ℚ)) hsum_K
      ext k
      have hk0 : ((t₁ k : ℚ) - (t₂ k : ℚ)) * (den k : ℚ) = 0 := hcoeff k
      have hden_ne : (den k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hden_pos k).ne'
      have hnat_q : ((t₁ k : ℕ) : ℚ) = ((t₂ k : ℕ) : ℚ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right hden_ne)
      exact Nat.cast_injective hnat_q
    have hcard_le : L ^ d ≤ #(properSolFinset A b n) := by
      have hsub : (Finset.univ : Finset (Fin d → Fin L)).image y ⊆ properSolFinset A b n :=
        Finset.image_subset_iff.mpr fun t _ ↦ hy_mem t
      have himg := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin] at himg
      exact himg
    have hL_real : (1 / (2 * (D : ℝ))) * (n : ℝ) ≤ (L : ℝ) := by
      have hn_2D : 2 * D ≤ n := by
        have h2D : 2 * D ≤ N₀ := by dsimp [D, N₀]; nlinarith
        exact h2D.trans hn
      exact real_div_two_mul_le n D hD_pos hn_2D
    have hpow_real : c * (n : ℝ) ^ d ≤ (L : ℝ) ^ d := by
      calc c * (n : ℝ) ^ d
          = ((1 / (2 * (D : ℝ))) * (n : ℝ)) ^ d := by simp [c, mul_pow]
        _ ≤ (L : ℝ) ^ d := by
            refine pow_le_pow_left₀ ?_ hL_real d
            positivity
    have hcard_real : ((L : ℝ) ^ d) ≤ (#(properSolFinset A b n) : ℝ) := by
      exact_mod_cast hcard_le
    exact hpow_real.trans hcard_real

/-- Combined counting theorem (`\label{lemma:proper_sols_count}`): for any `A` and `b`,
`#(properSolFinset A b n) ≤ #(solFinset A b n) ≤ n ^ (|col| - intRank A)`; and if `IsPositive A`
and `(solSet A b).Nonempty`, then `n ^ (|col| - intRank A) =O[atTop] #(properSolFinset A b n)`. -/
theorem proper_sols_count {row col : Type*} [Finite row] [Fintype col] [DecidableEq col]
    (A : Matrix row col ℤ) (b : row → ℤ) :
    (∀ n : ℕ, #(properSolFinset A b n) ≤ #(solFinset A b n) ∧
      #(solFinset A b n) ≤ n ^ (Fintype.card col - intRank A)) ∧
    (IsPositive A → (solSet A b).Nonempty →
      (fun n : ℕ ↦ (n : ℝ) ^ (Fintype.card col - intRank A)) =O[Filter.atTop]
        fun n : ℕ ↦ (#(properSolFinset A b n) : ℝ)) := by
  refine ⟨fun n ↦ ⟨card_properSolFinset_le_card_solFinset A b n, card_solFinset_le A b n⟩,
    fun hA hne ↦ ?_⟩
  obtain ⟨c, hc, N₀, hbound⟩ := exists_pos_mul_pow_le_card_properSolFinset hA hne
  rw [Asymptotics.isBigO_iff'']
  refine ⟨c, hc, Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hbound n hn

end ProperSolsCount

/-! ### 3. Counting solutions with fixed elements (`lemma:sols_with_fixed_elts`) -/

section FixedElements

private lemma typeSolFinset_filter_exists_eq_proper {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) (b : Fin r → ℤ) (n : ℕ) (Z : Finset ℤ) :
    #(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A {P} b n)) =
      #(Finset.filter (fun y ↦ ∃ l, y l ∈ Z) (properSolFinset (contractedMatrix A P) b n)) := by
  classical
  let e := contractedSolEquiv A P b (intInterval n : Set ℤ)
  refine Finset.card_bij (fun x _ k ↦ x (partRepsEmb P k)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, mem_typeSolFinset, Finset.mem_singleton] at hx
    obtain ⟨⟨hx0, hxP, hxI⟩, ⟨j, hjZ⟩⟩ := hx
    have hxI' : ∀ a, x a ∈ (intInterval n : Set ℤ) := fun a ↦ mem_intInterval.mpr (hxI a)
    have hy := (e ⟨x, hx0, hxP, hxI'⟩).2
    have hxj : x j = x (partRepsEmb P (indexOf P j)) := by
      have hmem : j ∈ P.part (partRepsEmb P (indexOf P j)) := by
        rw [← partByIndex_def P]; exact mem_partByIndex_indexOf P j
      exact ((mem_part_iff_of_solFinpartition_eq hxP).mp hmem).symm
    refine Finset.mem_filter.mpr ⟨?_, indexOf P j, by simpa [hxj] using hjZ⟩
    simp only [mem_properSolFinset]
    exact ⟨hy.1.1, hy.1.2, fun k ↦ mem_intInterval.mp (hy.2 k)⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, mem_typeSolFinset, Finset.mem_singleton] at hx₁ hx₂
    have heq := congrArg e.symm (Subtype.ext h :
      e ⟨x₁, hx₁.1.1, hx₁.1.2.1, fun a ↦ mem_intInterval.mpr (hx₁.1.2.2 a)⟩ =
      e ⟨x₂, hx₂.1.1, hx₂.1.2.1, fun a ↦ mem_intInterval.mpr (hx₂.1.2.2 a)⟩)
    simpa using congrArg Subtype.val heq
  · intro y hy
    simp only [Finset.mem_filter, mem_properSolFinset] at hy
    obtain ⟨⟨hy0, hyinj, hyI⟩, ⟨l, hlZ⟩⟩ := hy
    have hyI' : ∀ k, y k ∈ (intInterval n : Set ℤ) := fun k ↦ mem_intInterval.mpr (hyI k)
    let x := e.symm ⟨y, ⟨hy0, hyinj⟩, hyI'⟩
    refine ⟨x.1, Finset.mem_filter.mpr ⟨?_, partRepsEmb P l, ?_⟩, ?_⟩
    · simp only [mem_typeSolFinset, Finset.mem_singleton]
      exact ⟨x.2.1, x.2.2.1, fun a ↦ mem_intInterval.mp (x.2.2.2 a)⟩
    · dsimp [x]; rw [contractedSolEquiv_symm_apply A]; simpa using hlZ
    · exact congrArg Subtype.val (e.right_inv ⟨y, ⟨hy0, hyinj⟩, hyI'⟩)

private lemma exists_pair_mem_of_two_le_card_image_inter {m : ℕ} {x : Fin m → ℤ} {Z : Finset ℤ}
    (h2 : 2 ≤ #(Finset.univ.image x ∩ Z)) :
    ∃ i j : Fin m, i ≠ j ∧ x i ∈ Z ∧ x j ∈ Z := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2)
  rw [Finset.mem_inter, Finset.mem_image] at ha hb
  obtain ⟨⟨i, -, rfl⟩, haZ⟩ := ha
  obtain ⟨⟨j, -, rfl⟩, hbZ⟩ := hb
  exact ⟨i, j, fun hij ↦ hab (hij ▸ rfl), haZ, hbZ⟩

/-- Fixing coordinates `y q = z q` for `q ∈ Q` restricts `y ∈ solFinset A b n` to at most
`n ^ (k - #Q - intRank (colSubmatrix A Qᶜ))` solutions. -/
theorem card_filter_typeSolFinset_compl_le {row : Type*} [Finite row] {k : ℕ}
    (A : Matrix row (Fin k) ℤ) (b : row → ℤ) (n : ℕ) (Q : Finset (Fin k)) (z : Q → ℤ) :
    #(Finset.filter (fun y ↦ ∀ q : Q, y q.1 = z q) (solFinset A b n)) ≤
      n ^ (k - #Q - intRank (colSubmatrix A Qᶜ)) := by
  let A' : Matrix row (↥Qᶜ) ℤ := colSubmatrix A Qᶜ
  let b' : row → ℤ := fun a ↦ b a - ∑ q : Q, A a q.1 * z q
  let φ : (Fin k → ℤ) → (↥Qᶜ → ℤ) := fun y j ↦ y j.1
  have hmaps : Set.MapsTo φ
      (Finset.filter (fun y ↦ ∀ q : Q, y q.1 = z q) (solFinset A b n)) (solFinset A' b' n) := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_solFinset] at hy ⊢
    refine ⟨?_, fun j ↦ hy.1.2 j.1⟩
    ext a
    have ha := congrFun hy.1.1 a
    simp only [mulVec, dotProduct, colSubmatrix_apply, A', b'] at ha ⊢
    have hsplit : (∑ j ∈ Qᶜ, A a j * y j) + ∑ j ∈ Q, A a j * y j = b a := by
      simpa [mulVec, dotProduct] using (Finset.sum_compl_add_sum Q (fun j ↦ A a j * y j)).trans ha
    have hc1 : (∑ j : ↥Qᶜ, A a j.1 * φ y j) = ∑ j ∈ Qᶜ, A a j * y j :=
      Finset.sum_coe_sort Qᶜ (fun j ↦ A a j * y j)
    have hc2 : (∑ q : Q, A a q.1 * z q) = ∑ j ∈ Q, A a j * y j := by
      rw [← Finset.sum_coe_sort Q (fun j ↦ A a j * y j)]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hy.2 q]
    rw [hc1, hc2]
    omega
  have hinj : Set.InjOn φ (Finset.filter (fun y ↦ ∀ q : Q, y q.1 = z q) (solFinset A b n)) := by
    intro y₁ hy₁ y₂ hy₂ h
    simp only [Finset.mem_coe, Finset.mem_filter] at hy₁ hy₂
    ext j
    by_cases hj : j ∈ Q
    · exact (hy₁.2 ⟨j, hj⟩).trans (hy₂.2 ⟨j, hj⟩).symm
    · exact congrFun h ⟨j, Finset.mem_compl.mpr hj⟩
  have hcard := (Finset.card_le_card_of_injOn φ hmaps hinj).trans (card_solFinset_le A' b' n)
  simpa [Fintype.card_coe, Finset.card_compl, Fintype.card_fin] using hcard

/-- For a positive partition `P ∈ posPartSet A`, the number of type-`P` solutions in `[n]`
meeting `Z` in at least one coordinate is at most
`#P.parts * #Z * n ^ (#P.parts - intRank A - 1)`. -/
theorem card_filter_typeSolFinset_singleton_inter_nonempty_le {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {P : Finpartition (Finset.univ : Finset (Fin m))}
    (hP : P ∈ posPartSet A) (b : Fin r → ℤ) (n : ℕ) (Z : Finset ℤ) :
    #(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A {P} b n)) ≤
      #P.parts * #Z * n ^ (#P.parts - intRank A - 1) := by
  classical
  rw [typeSolFinset_filter_exists_eq_proper]
  obtain ⟨hval, hpos⟩ := mem_posPartSet.mp hP
  have hrk : intRank (contractedMatrix A P) = intRank A := mem_validPartSet.mp hval
  let B := contractedMatrix A P
  let S : Fin #P.parts → Finset ℤ → Finset (Fin #P.parts → ℤ) := fun l zSet ↦
    zSet.biUnion fun z ↦
      Finset.filter (fun y ↦ ∀ q : ({l} : Finset (Fin #P.parts)), y q.1 = z) (solFinset B b n)
  have hsub : Finset.filter (fun y ↦ ∃ l, y l ∈ Z) (properSolFinset B b n) ⊆
      Finset.univ.biUnion fun l ↦ S l Z := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, S] at hy ⊢
    obtain ⟨hyprop, l, hlZ⟩ := hy
    refine ⟨l, y l, hlZ, properSolFinset_subset_solFinset B b n hyprop, fun q ↦ ?_⟩
    have hq : q.1 = l := Finset.mem_singleton.mp q.2
    rw [hq]
  have hcard1 := Finset.card_le_card hsub
  have hcard2 : #(Finset.univ.biUnion fun l ↦ S l Z) ≤
      ∑ l : Fin #P.parts, ∑ _z ∈ Z, n ^ (#P.parts - intRank A - 1) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    have hle := card_filter_typeSolFinset_compl_le B b n {l} (fun _ ↦ z)
    have hcompl : ({l} : Finset (Fin #P.parts))ᶜ = Finset.univ.erase l := by
      ext a; simp
    have hrk_erase : intRank (colSubmatrix B ({l}ᶜ)) = intRank A := by
      rw [hcompl, hpos.intRank_erase_eq l, hrk]
    rw [Finset.card_singleton, hrk_erase, Nat.sub_right_comm] at hle
    exact hle
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc] using
    hcard1.trans hcard2

private lemma exists_card_filter_typeSolFinset_inter_nonempty_le_of {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (K d : ℕ)
    (hd : ∀ P ∈ Pset, #P.parts - intRank A - 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ Z : Finset ℤ, #Z ≤ K →
      (#(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n)) : ℝ) ≤
        C * (n : ℝ) ^ d := by
  refine ⟨(#Pset : ℝ) * (m : ℝ) * (K : ℝ), by positivity, fun n Z hZK ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter, mem_typeSolFinset] at hx
      obtain ⟨⟨_, _, hx0⟩, j, _⟩ := hx
      have := hx0 j
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hnat : #(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n)) ≤
        #Pset * m * K * n ^ d := by
      have hsub : Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n) ⊆
          Pset.biUnion fun P ↦
            Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A {P} b n) := by
        intro x hx
        simp only [Finset.mem_filter, mem_typeSolFinset, Finset.mem_biUnion, Finset.mem_singleton]
          at hx ⊢
        exact ⟨solFinpartition x, hx.1.2.1, ⟨hx.1.1, rfl, hx.1.2.2⟩, hx.2⟩
      calc #(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n))
          ≤ ∑ P ∈ Pset,
              #(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A {P} b n)) :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ Pset, m * K * n ^ d := by
            refine Finset.sum_le_sum fun P hPin ↦ ?_
            have hle := card_filter_typeSolFinset_singleton_inter_nonempty_le (hP hPin) b n Z
            have hPm : #P.parts ≤ m := by
              rw [← card_partReps P]
              exact (Finset.card_le_univ _).trans_eq (Finset.card_fin m)
            have hpow : n ^ (#P.parts - intRank A - 1) ≤ n ^ d :=
              Nat.pow_le_pow_right hn (hd P hPin)
            calc #(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A {P} b n))
                ≤ #P.parts * #Z * n ^ (#P.parts - intRank A - 1) := hle
              _ ≤ m * K * n ^ d := by gcongr
        _ = #Pset * m * K * n ^ d := by rw [Finset.sum_const, smul_eq_mul]; ring
    exact_mod_cast hnat

/-- Uniform bound over `#Z ≤ K`: if `Pset ⊆ posPartSet A`, then there exists `C ≥ 0` such that
`#{x ∈ typeSolFinset A Pset b n | ∃ j, x j ∈ Z} ≤ C * n ^ (m - intRank A - 1)` for all `n` and
all `Z` with `#Z ≤ K`. -/
theorem exists_card_filter_typeSolFinset_inter_nonempty_le {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ Z : Finset ℤ, #Z ≤ K →
      (#(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n)) : ℝ) ≤
        C * (n : ℝ) ^ (m - intRank A - 1) := by
  refine exists_card_filter_typeSolFinset_inter_nonempty_le_of hP b K (m - intRank A - 1)
    fun P _ ↦ ?_
  have hPm : #P.parts ≤ m := by
    rw [← card_partReps P]
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin m)
  omega

/-- For non-proper partitions (`∀ P ∈ Pset, P ≠ ⊥`) in `validPartSet A`, the total count
satisfies `#(typeSolFinset A Pset b n) ≤ #Pset * n ^ (m - intRank A - 1)`. -/
theorem card_filter_typeSolFinset_ne_bot_le {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hne : ∀ P ∈ Pset, P ≠ ⊥) (hP : Pset ⊆ validPartSet A) (b : Fin r → ℤ) (n : ℕ) :
    #(typeSolFinset A Pset b n) ≤ #Pset * n ^ (m - intRank A - 1) := by
  rw [card_typeSolFinset_eq_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ P ∈ Pset, #(typeSolFinset A {P} b 0) = 0 := by
      intro P hPin
      have hlt : #P.parts < m := card_parts_lt_of_ne_bot P (hne P hPin)
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_typeSolFinset] at hx
      have := hx.2.2 ⟨0, hm⟩
      omega
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le _
  · calc ∑ P ∈ Pset, #(typeSolFinset A {P} b n)
        = ∑ P ∈ Pset, #(properSolFinset (contractedMatrix A P) b n) :=
          Finset.sum_congr rfl fun P _ ↦ card_typeSolFinset_singleton_eq A P b n
      _ ≤ ∑ _P ∈ Pset, n ^ (m - intRank A - 1) := by
          refine Finset.sum_le_sum fun P hPin ↦ ?_
          have hle := card_properSolFinset_le (contractedMatrix A P) b n
          have hrk : intRank (contractedMatrix A P) = intRank A :=
            mem_validPartSet.mp (hP hPin)
          have hlt : #P.parts < m := card_parts_lt_of_ne_bot P (hne P hPin)
          rw [Fintype.card_fin, hrk] at hle
          exact hle.trans (Nat.pow_le_pow_right hn (by omega))
      _ = #Pset * n ^ (m - intRank A - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Uniform bound over `#Z ≤ K` for non-proper partitions (`∀ P ∈ Pset, P ≠ ⊥`) in `posPartSet A`:
`#{x ∈ typeSolFinset A Pset b n | ∃ j, x j ∈ Z} ≤ C * n ^ (m - intRank A - 2)`. -/
theorem exists_card_filter_typeSolFinset_ne_bot_inter_nonempty_le {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hne : ∀ P ∈ Pset, P ≠ ⊥) (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ Z : Finset ℤ, #Z ≤ K →
      (#(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n)) : ℝ) ≤
        C * (n : ℝ) ^ (m - intRank A - 2) := by
  refine exists_card_filter_typeSolFinset_inter_nonempty_le_of hP b K (m - intRank A - 2)
    fun P hPin ↦ ?_
  have hlt : #P.parts < m := card_parts_lt_of_ne_bot P (hne P hPin)
  omega

/-- Uniform bound over `#Z ≤ K` for abundant matrices: if `IsAbundant A` and `Pset ⊆ posPartSet A`,
then there exists `C ≥ 0` such that
`#{x ∈ typeSolFinset A Pset b n | 2 ≤ #(Finset.univ.image x ∩ Z)} ≤ C * n ^ (m - intRank A - 2)`
for all `n` and all `Z` with `#Z ≤ K`. -/
theorem exists_card_filter_typeSolFinset_inter_two_le {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    (hAb : IsAbundant A) (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ Z : Finset ℤ, #Z ≤ K →
      (#(Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z)) (typeSolFinset A Pset b n)) : ℝ) ≤
        C * (n : ℝ) ^ (m - intRank A - 2) := by
  classical
  have hm3 : 3 ≤ m := hAb.three_le_cols
  let Pset' := Pset.erase ⊥
  have hne' : ∀ P ∈ Pset', P ≠ ⊥ := fun P hPin ↦ (Finset.mem_erase.mp hPin).1
  have hP' : Pset' ⊆ posPartSet A := (Finset.erase_subset ⊥ Pset).trans hP
  obtain ⟨C', hC'0, hbound'⟩ :=
    exists_card_filter_typeSolFinset_ne_bot_inter_nonempty_le hne' hP' b K
  let C_bot : ℝ := (m : ℝ) * (m : ℝ) * (K : ℝ) * (K : ℝ)
  refine ⟨C_bot + C', by positivity, fun n Z hZK ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z))
        (typeSolFinset A Pset b 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter, mem_typeSolFinset] at hx
      have := hx.1.2.2 ⟨0, by omega⟩
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · let S := Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z)) (typeSolFinset A Pset b n)
    let S_bot := Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z))
      (typeSolFinset A {⊥} b n)
    let S_ne := Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset' b n)
    have hsplit : S ⊆ S_bot ∪ S_ne := by
      intro x hx
      simp only [Finset.mem_filter, mem_typeSolFinset, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_erase, S, S_bot, S_ne, Pset'] at hx ⊢
      by_cases hbot : solFinpartition x = ⊥
      · left; exact ⟨⟨hx.1.1, hbot, hx.1.2.2⟩, hx.2⟩
      · right
        obtain ⟨i, _, _, hiZ, _⟩ := exists_pair_mem_of_two_le_card_image_inter hx.2
        exact ⟨⟨hx.1.1, ⟨hbot, hx.1.2.1⟩, hx.1.2.2⟩, i, hiZ⟩
    have hbot_nat : #S_bot ≤ m * m * K * K * n ^ (m - intRank A - 2) := by
      let pairs : Finset (Fin m × Fin m) :=
        Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2
      let fPair : (Fin m × Fin m) → (ℤ × ℤ) → Finset (Fin m → ℤ) := fun p zz ↦
        Finset.filter (fun x ↦ ∀ q : ({p.1, p.2} : Finset (Fin m)),
          x q.1 = if q.1 = p.1 then zz.1 else zz.2) (solFinset A b n)
      have hsub_bot : S_bot ⊆ pairs.biUnion fun p ↦ (Z ×ˢ Z).biUnion (fPair p) := by
        intro x hx
        simp only [Finset.mem_filter, mem_typeSolFinset, Finset.mem_biUnion, Finset.mem_product,
          Finset.mem_univ, true_and, S_bot, pairs, fPair] at hx ⊢
        obtain ⟨⟨hx0, _, hxI⟩, h2⟩ := hx
        obtain ⟨i, j, hij, hiZ, hjZ⟩ := exists_pair_mem_of_two_le_card_image_inter h2
        refine ⟨(i, j), hij, (x i, x j), ⟨hiZ, hjZ⟩, ?_, ?_⟩
        · simp [hx0, hxI]
        · intro q
          rcases Finset.mem_insert.mp q.2 with hqi | hqj
          · simp [hqi]
          · have hqj' : q.1 = j := Finset.mem_singleton.mp hqj
            simp [hqj', hij.symm]
      have hcard_p : #pairs ≤ m * m := by
        calc #pairs ≤ #(Finset.univ : Finset (Fin m × Fin m)) :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = m * m := by simp
      have hcard_zz : #(Z ×ˢ Z) ≤ K * K := by
        rw [Finset.card_product]; exact Nat.mul_le_mul hZK hZK
      calc #S_bot
          ≤ #(pairs.biUnion fun p ↦ (Z ×ˢ Z).biUnion (fPair p)) := Finset.card_le_card hsub_bot
        _ ≤ ∑ p ∈ pairs, ∑ zz ∈ (Z ×ˢ Z), #(fPair p zz) :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ Finset.card_biUnion_le)
        _ ≤ ∑ _p ∈ pairs, ∑ _zz ∈ (Z ×ˢ Z), n ^ (m - intRank A - 2) := by
            refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun zz _ ↦ ?_
            have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            have hQ2 : #({p.1, p.2} : Finset (Fin m)) = 2 := Finset.card_pair hp_ne
            have hrk : intRank A ≤ intRank (colSubmatrix A ({p.1, p.2}ᶜ)) := by
              have h := hAb.intRank_le_compl_add_sub_two (Q := {p.1, p.2}) (by omega)
              rw [hQ2, Nat.sub_self, add_zero] at h
              exact h
            have hle := card_filter_typeSolFinset_compl_le A b n {p.1, p.2}
              (fun q ↦ if q.1 = p.1 then zz.1 else zz.2)
            rw [hQ2] at hle
            exact hle.trans (Nat.pow_le_pow_right hn (by omega))
        _ = #pairs * #(Z ×ˢ Z) * n ^ (m - intRank A - 2) := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
        _ ≤ m * m * K * K * n ^ (m - intRank A - 2) := by
            have hmul : #pairs * #(Z ×ˢ Z) ≤ m * m * (K * K) := Nat.mul_le_mul hcard_p hcard_zz
            calc #pairs * #(Z ×ˢ Z) * n ^ (m - intRank A - 2)
                ≤ m * m * (K * K) * n ^ (m - intRank A - 2) := Nat.mul_le_mul_right _ hmul
              _ = m * m * K * K * n ^ (m - intRank A - 2) := by ring
    have hbot_real : (#S_bot : ℝ) ≤ C_bot * (n : ℝ) ^ (m - intRank A - 2) := by
      have hcast : (#S_bot : ℝ) ≤ ((m * m * K * K * n ^ (m - intRank A - 2) : ℕ) : ℝ) := by
        exact_mod_cast hbot_nat
      push_cast at hcast
      simpa [C_bot, mul_assoc] using hcast
    have hS_le : (#S : ℝ) ≤ (#S_bot : ℝ) + (#S_ne : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    calc (#S : ℝ) ≤ (#S_bot : ℝ) + (#S_ne : ℝ) := hS_le
      _ ≤ C_bot * (n : ℝ) ^ (m - intRank A - 2) + C' * (n : ℝ) ^ (m - intRank A - 2) :=
          add_le_add hbot_real (hbound' n Z hZK)
      _ = (C_bot + C') * (n : ℝ) ^ (m - intRank A - 2) := by ring

/-- Fixed-`Z` asymptotic form of `\label{lemma:sols_with_fixed_elts}` (first part):
`#{y ∈ S_Pset(A, b) ∩ [n]^m : {y} ∩ Z ≠ ∅} = O(n^(m - rk(A) - 1))`. -/
theorem sols_with_fixed_elts_one {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} (hP : Pset ⊆ posPartSet A)
    (b : Fin r → ℤ) (Z : Finset ℤ) :
    (fun n : ℕ ↦ (#(Finset.filter (fun x ↦ ∃ j, x j ∈ Z) (typeSolFinset A Pset b n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (m - intRank A - 1) := by
  obtain ⟨C, _, hbound⟩ := exists_card_filter_typeSolFinset_inter_nonempty_le hP b #Z
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)]
  exact hbound n Z le_rfl

/-- Fixed-`Z` asymptotic form of `\label{lemma:sols_with_fixed_elts}` (second part):
if `IsAbundant A`, `#{y ∈ S_Pset(A, b) ∩ [n]^m : |{y} ∩ Z| ≥ 2} = O(n^(m - rk(A) - 2))`. -/
theorem sols_with_fixed_elts_two {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} (hAb : IsAbundant A)
    (hP : Pset ⊆ posPartSet A) (b : Fin r → ℤ) (Z : Finset ℤ) :
    (fun n : ℕ ↦ (#(Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z))
      (typeSolFinset A Pset b n)) : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (m - intRank A - 2) := by
  obtain ⟨C, _, hbound⟩ := exists_card_filter_typeSolFinset_inter_two_le hAb hP b #Z
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)]
  exact hbound n Z le_rfl

end FixedElements

/-! ### 4. Joint non-vacuity and concrete counting witness on `threeAPMatrix` -/

section Witness

/-- Joint non-vacuity witness on `threeAPMatrix = [[1, -2, 1]]`: all hypotheses of
`proper_sols_count`, `sols_with_fixed_elts_one`, and `sols_with_fixed_elts_two` hold
simultaneously, yielding quadratic proper solution growth and linear fixed-element bounds. -/
theorem threeAPMatrix_proper_sols_count (Z : Finset ℤ) :
    (∀ n : ℕ, #(properSolFinset threeAPMatrix 0 n) ≤ #(solFinset threeAPMatrix 0 n) ∧
      #(solFinset threeAPMatrix 0 n) ≤ n ^ 2) ∧
    ((fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop]
      fun n : ℕ ↦ (#(properSolFinset threeAPMatrix 0 n) : ℝ)) ∧
    ((fun n : ℕ ↦ (#(Finset.filter (fun x ↦ ∃ j, x j ∈ Z)
      (typeSolFinset threeAPMatrix {⊥} 0 n)) : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ((fun n : ℕ ↦ (#(Finset.filter (fun x ↦ 2 ≤ #(Finset.univ.image x ∩ Z))
      (typeSolFinset threeAPMatrix {⊥} 0 n)) : ℝ)) =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ)) := by
  have hne : (solSet threeAPMatrix 0).Nonempty := ⟨0, by simp [mem_solSet]⟩
  have hsub : ({⊥} : Finset (Finpartition (Finset.univ : Finset (Fin 3)))) ⊆
      posPartSet threeAPMatrix := by
    intro P hP
    rw [Finset.mem_singleton] at hP
    subst hP
    exact bot_mem_posPartSet isPositive_threeAPMatrix
  have hpc := proper_sols_count threeAPMatrix 0
  have h1 := sols_with_fixed_elts_one hsub 0 Z
  have h2 := sols_with_fixed_elts_two isAbundant_threeAPMatrix hsub 0 Z
  have hrank : Fintype.card (Fin 3) - intRank threeAPMatrix = 2 := by
    rw [Fintype.card_fin, intRank_threeAPMatrix]
  have hrank1 : 3 - intRank threeAPMatrix - 1 = 1 := by rw [intRank_threeAPMatrix]
  have hrank2 : 3 - intRank threeAPMatrix - 2 = 0 := by rw [intRank_threeAPMatrix]
  rw [hrank] at hpc
  rw [hrank1] at h1
  rw [hrank2] at h2
  simp only [pow_one, pow_zero] at h1 h2
  exact ⟨hpc.1, hpc.2 isPositive_threeAPMatrix hne, h1, h2⟩

end Witness

end Papers.arxiv_2111_03526

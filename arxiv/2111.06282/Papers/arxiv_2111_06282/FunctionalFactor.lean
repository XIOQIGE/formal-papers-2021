module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Compositions and decompositions of binary relations",
arXiv:2111.06282 (v1), https://arxiv.org/abs/2111.06282. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2111_06282.IncidenceSemiring

/-!
# Functional Left Factors, Solvability Obstructions, and Invertible Incidence Matrices

This module formalizes the relational equation `R ○ X = S` when the left factor `R` is the graph of
a self-map, the worked `3`-element cycle example, sufficient matrix-row obstructions to
solvability, the reflexive-transitive decomposition `R ○ (Δ ∪ (S \ R)) = S`, and the
characterization of Boolean-invertible incidence matrices from Ivan Chajda and Helmut Länger,
*Compositions and decompositions of binary relations* (`arXiv:2111.06282v1`).

All results for general relations and `{0, 1}`-matrices are formulated over an arbitrary index type
`I` (finite or infinite) without `DecidableEq` or `Fintype` assumptions, including the
bijective-permutation characterization of Boolean-invertible matrices `A ⊙ B = B ⊙ A = E`.

## Main declarations

* `Matrix.permBoolMatrix`: the `{0, 1}` permutation matrix `[δ_{j, e(i)}]` of a bijection
  `e : I ≃ I`, with left-multiplication and inverse laws `Matrix.boolMul_permBoolMatrix_apply`,
  `Matrix.boolMul_permBoolMatrix_symm`, and `Matrix.boolMul_symm_permBoolMatrix`.
* `Matrix.boolMul_inv_unique`: uniqueness of inverses under Boolean matrix multiplication `⊙`.
* `Matrix.exists_boolMul_inv_iff_bijective`, `Matrix.exists_boolMul_inv_fin_iff_bijective`:
  a `{0, 1}`-matrix has a two-sided `⊙`-inverse if and only if it is induced by a bijection via
  `A_{ij} = δ_{j, f(i)}` (over any index type `I`, and specialized to `Fin n`).
* `SetRel.incidenceMatrix_eq_kroneckerDelta_iff`: `M_R = [δ_{j, f(i)}]` iff `R = Function.graph f`.
* `SetRel.comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta`,
  `SetRel.exists_comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta`: characterization of solutions
  and solvability of `R ○ X = S` when `M_R = [δ_{j, f(i)}]`.
* `SetRel.comp_eq_iff_incidenceMatrix_eq_of_bijective`,
  `SetRel.existsUnique_comp_eq_of_bijective`: unique solution `M_X = [b_{f⁻¹(i), j}]` when `f` is
  bijective, together with the inverse-matrix reformulation
  `SetRel.boolMul_incidenceMatrix_permBoolMatrix_symm_of_bijective`,
  `SetRel.comp_eq_iff_incidenceMatrix_eq_boolMul_permBoolMatrix_symm`, and
  `SetRel.boolMul_permBoolMatrix_symm_incidenceMatrix_apply`.
* `SetRel.cycleExampleR`, `SetRel.cycleExampleS`, `SetRel.cycleExampleF`,
  `SetRel.cycleExampleSol`, `SetRel.existsUnique_cycleExampleR_kroneckerDelta`,
  `SetRel.bijective_cycleExampleF`, `SetRel.cycleExampleR_comp_eq_iff`: worked `3`-cycle example on
  `Fin 3`.
* `SetRel.not_exists_comp_eq_of_row_zero`, `SetRel.not_exists_comp_eq_of_row_eq`,
  `SetRel.not_exists_comp_eq_of_row_kroneckerDelta`, `SetRel.not_exists_comp_eq_of_obstruction`:
  sufficient incidence-matrix obstructions to the solvability of `R ○ X = S`.
* `SetRel.comp_id_union_sdiff_eq`, `SetRel.exists_comp_eq_of_subset`: explicit solution
  `X = Δ ∪ (S \ R)` of `R ○ X = S` when `R ⊆ S`, `R` is reflexive, and `S` is transitive.

## Source correspondence

* Theorem 7 (`main.tex`, lines 288–319):
  `SetRel.incidenceMatrix_eq_kroneckerDelta_iff`,
  `SetRel.exists_comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta`,
  `SetRel.comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta`,
  `SetRel.comp_eq_iff_incidenceMatrix_eq_of_bijective`,
  `SetRel.existsUnique_comp_eq_of_bijective`.
* Example 8 (`main.tex`, lines 323–354): `SetRel.cycleExampleR`, `SetRel.cycleExampleS`,
  `SetRel.cycleExampleF`, `SetRel.cycleExampleSol`, `SetRel.incidenceMatrix_cycleExampleR`,
  `SetRel.existsUnique_cycleExampleR_kroneckerDelta`, `SetRel.bijective_cycleExampleF`,
  `SetRel.symm_cycleExampleF_eq`, `SetRel.cycleExampleR_comp_eq_iff`.
* Lemma 9 (`main.tex`, lines 358–379): `SetRel.not_exists_comp_eq_of_row_zero`,
  `SetRel.not_exists_comp_eq_of_row_eq`, `SetRel.not_exists_comp_eq_of_row_kroneckerDelta`,
  `SetRel.not_exists_comp_eq_of_obstruction`.
* Proposition 10 (`main.tex`, lines 383–389): `SetRel.comp_id_union_sdiff_eq`,
  `SetRel.exists_comp_eq_of_subset`.
* Inverse uniqueness note & Proposition 12 (`main.tex`, lines 446–469):
  `Matrix.boolMul_inv_unique`, `Matrix.exists_boolMul_inv_iff_bijective`,
  `Matrix.exists_boolMul_inv_fin_iff_bijective`,
  `Matrix.exists_bijective_kroneckerDelta_iff_forall_existsUnique`.
* Remark 13 (`main.tex`, lines 471–479): `Matrix.permBoolMatrix`,
  `Matrix.boolMul_permBoolMatrix_apply`, `Matrix.boolMul_permBoolMatrix_symm`,
  `Matrix.boolMul_symm_permBoolMatrix`,
  `SetRel.boolMul_incidenceMatrix_permBoolMatrix_symm_of_bijective`,
  `SetRel.comp_eq_iff_incidenceMatrix_eq_boolMul_permBoolMatrix_symm`,
  `SetRel.boolMul_permBoolMatrix_symm_incidenceMatrix_apply`.
-/

public section

open scoped SetRel

namespace Papers.arxiv_2111_06282

namespace Matrix

private lemma fin2_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin2_eq_iff {a b : Fin 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

private lemma boolMul_kroneckerDelta_left_apply {I : Type*} (f : I → I)
    (B : Matrix I I (Fin 2)) (i j : I) :
    boolMul (Matrix.of fun r s ↦ kroneckerDelta s (f r)) B i j = B (f i) j := by
  refine fin2_eq_iff.mpr ?_
  rw [boolMul_apply_eq_one_iff]
  simp only [Matrix.of_apply, kroneckerDelta_eq_one_iff, exists_eq_left]

/-- The `{0, 1}` permutation matrix `[δ_{j, e(i)}]` associated to a bijection `e : I ≃ I`. -/
noncomputable def permBoolMatrix {I : Type*} (e : I ≃ I) : Matrix I I (Fin 2) :=
  Matrix.of fun i j ↦ kroneckerDelta j (e i)

/-- Definitional unfolding of `Matrix.permBoolMatrix`. -/
theorem permBoolMatrix_def {I : Type*} (e : I ≃ I) :
    permBoolMatrix e = Matrix.of fun i j ↦ kroneckerDelta j (e i) := by
  rfl

/-- Entry `(i, j)` of `Matrix.permBoolMatrix e` is `Matrix.kroneckerDelta j (e i)`. -/
@[simp, grind =]
theorem permBoolMatrix_apply {I : Type*} (e : I ≃ I) (i j : I) :
    permBoolMatrix e i j = kroneckerDelta j (e i) := by
  rfl

/-- Left Boolean multiplication by `Matrix.permBoolMatrix e` permutes rows via `e`:
`(permBoolMatrix e ⊙ B)_{ij} = B_{e(i), j}`. -/
@[grind =]
theorem boolMul_permBoolMatrix_apply {I : Type*} (e : I ≃ I) (B : Matrix I I (Fin 2)) (i j : I) :
    boolMul (permBoolMatrix e) B i j = B (e i) j :=
  boolMul_kroneckerDelta_left_apply e B i j

/-- Right-inverse law for Boolean permutation matrices:
`permBoolMatrix e ⊙ permBoolMatrix e.symm = boolOne I`. -/
@[simp]
theorem boolMul_permBoolMatrix_symm {I : Type*} (e : I ≃ I) :
    boolMul (permBoolMatrix e) (permBoolMatrix e.symm) = boolOne I := by
  ext i j
  rw [boolMul_permBoolMatrix_apply, permBoolMatrix_apply, Equiv.symm_apply_apply, boolOne_apply,
    kroneckerDelta_comm]

/-- Left-inverse law for Boolean permutation matrices:
`permBoolMatrix e.symm ⊙ permBoolMatrix e = boolOne I`. -/
@[simp]
theorem boolMul_symm_permBoolMatrix {I : Type*} (e : I ≃ I) :
    boolMul (permBoolMatrix e.symm) (permBoolMatrix e) = boolOne I := by
  ext i j
  rw [boolMul_permBoolMatrix_apply, permBoolMatrix_apply, Equiv.apply_symm_apply, boolOne_apply,
    kroneckerDelta_comm]

/-- By associativity of `Matrix.boolMul`, any left `⊙`-inverse and right `⊙`-inverse of a
`{0, 1}`-matrix `A` coincide; in particular, a two-sided `⊙`-inverse is unique when it exists. -/
theorem boolMul_inv_unique {I : Type*} {A B₁ B₂ : Matrix I I (Fin 2)}
    (h₁ : boolMul B₁ A = boolOne I) (h₂ : boolMul A B₂ = boolOne I) : B₁ = B₂ :=
  calc
    B₁ = boolMul B₁ (boolOne I) := (boolMul_boolOne B₁).symm
    _ = boolMul B₁ (boolMul A B₂) := by rw [h₂]
    _ = boolMul (boolMul B₁ A) B₂ := (boolMul_assoc B₁ A B₂).symm
    _ = boolMul (boolOne I) B₂ := by rw [h₁]
    _ = B₂ := boolOne_boolMul B₂

/-- Over an arbitrary index type `I` (finite or infinite), a `{0, 1}`-matrix
`A : Matrix I I (Fin 2)` has a two-sided inverse under `Matrix.boolMul` if and only if there exists
a bijection `f : I → I` such that `A i j = Matrix.kroneckerDelta j (f i)` for all `i, j : I`. -/
theorem exists_boolMul_inv_iff_bijective {I : Type*} (A : Matrix I I (Fin 2)) :
    (∃ B : Matrix I I (Fin 2), boolMul A B = boolOne I ∧ boolMul B A = boolOne I) ↔
      ∃ f : I → I, Function.Bijective f ∧ ∀ i j : I, A i j = kroneckerDelta j (f i) := by
  constructor
  · rintro ⟨B, hAB, hBA⟩
    have hrowA : ∀ i : I, ∃ y : I, A i y = 1 ∧ B y i = 1 := fun i ↦ by
      have hii : boolMul A B i i = 1 := by
        rw [hAB, boolOne_apply, kroneckerDelta_self]
      exact (boolMul_apply_eq_one_iff A B i i).mp hii
    have hrowB : ∀ j : I, ∃ x : I, B j x = 1 ∧ A x j = 1 := fun j ↦ by
      have hjj : boolMul B A j j = 1 := by
        rw [hBA, boolOne_apply, kroneckerDelta_self]
      exact (boolMul_apply_eq_one_iff B A j j).mp hjj
    let f : I → I := fun i ↦ (hrowA i).choose
    let g : I → I := fun j ↦ (hrowB j).choose
    have hfA : ∀ i : I, A i (f i) = 1 := fun i ↦ (hrowA i).choose_spec.1
    have hfB : ∀ i : I, B (f i) i = 1 := fun i ↦ (hrowA i).choose_spec.2
    have hgB : ∀ j : I, B j (g j) = 1 := fun j ↦ (hrowB j).choose_spec.1
    have hgA : ∀ j : I, A (g j) j = 1 := fun j ↦ (hrowB j).choose_spec.2
    have hgf : Function.LeftInverse g f := fun i ↦ by
      have h1 : boolMul A B (g (f i)) i = 1 :=
        (boolMul_apply_eq_one_iff A B (g (f i)) i).mpr ⟨f i, hgA (f i), hfB i⟩
      rw [hAB, boolOne_apply, kroneckerDelta_eq_one_iff] at h1
      exact h1
    have hfg : Function.RightInverse g f := fun j ↦ by
      have h1 : boolMul B A j (f (g j)) = 1 :=
        (boolMul_apply_eq_one_iff B A j (f (g j))).mpr ⟨g j, hgB j, hfA (g j)⟩
      rw [hBA, boolOne_apply, kroneckerDelta_eq_one_iff] at h1
      exact h1.symm
    refine ⟨f, ⟨hgf.injective, hfg.surjective⟩, fun i j ↦ fin2_eq_iff.mpr ?_⟩
    rw [kroneckerDelta_eq_one_iff]
    constructor
    · intro hAij
      have h1 : boolMul B A (f i) j = 1 :=
        (boolMul_apply_eq_one_iff B A (f i) j).mpr ⟨i, hfB i, hAij⟩
      rw [hBA, boolOne_apply, kroneckerDelta_eq_one_iff] at h1
      exact h1.symm
    · rintro rfl
      exact hfA i
  · rintro ⟨f, hf, hA⟩
    let e : I ≃ I := Equiv.ofBijective f hf
    have hAe : A = permBoolMatrix e := by
      ext i j
      rw [hA i j, permBoolMatrix_apply, Equiv.ofBijective_apply]
    refine ⟨permBoolMatrix e.symm, ?_, ?_⟩
    · rw [hAe, boolMul_permBoolMatrix_symm]
    · rw [hAe, boolMul_symm_permBoolMatrix]

/-- An `n × n` `{0, 1}`-matrix `A : Matrix (Fin n) (Fin n) (Fin 2)` has a two-sided inverse under
`Matrix.boolMul` if and only if there exists a bijection `f : Fin n → Fin n` such that
`A i j = Matrix.kroneckerDelta j (f i)` for all `i, j : Fin n`. -/
theorem exists_boolMul_inv_fin_iff_bijective (n : ℕ) (A : Matrix (Fin n) (Fin n) (Fin 2)) :
    (∃ B : Matrix (Fin n) (Fin n) (Fin 2),
        boolMul A B = boolOne (Fin n) ∧ boolMul B A = boolOne (Fin n)) ↔
      ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ i j : Fin n, A i j = kroneckerDelta j (f i) :=
  exists_boolMul_inv_iff_bijective A

/-- A `{0, 1}`-matrix `A : Matrix I I (Fin 2)` has the form `A i j = Matrix.kroneckerDelta j (f i)`
for some bijection `f : I → I` if and only if every row and every column of `A` contains a unique
entry equal to `1`. -/
theorem exists_bijective_kroneckerDelta_iff_forall_existsUnique {I : Type*}
    (A : Matrix I I (Fin 2)) :
    (∃ f : I → I, Function.Bijective f ∧ ∀ i j : I, A i j = kroneckerDelta j (f i)) ↔
      (∀ i : I, ∃! j : I, A i j = 1) ∧ (∀ j : I, ∃! i : I, A i j = 1) := by
  constructor
  · rintro ⟨f, hf, hA⟩
    refine ⟨fun i ↦ ⟨f i, ?_, fun j hj ↦ ?_⟩, fun j ↦ ?_⟩
    · dsimp only
      rw [hA i (f i), kroneckerDelta_self]
    · dsimp only at hj
      rwa [hA i j, kroneckerDelta_eq_one_iff] at hj
    · rcases hf.2 j with ⟨i, rfl⟩
      refine ⟨i, ?_, fun i' hi' ↦ ?_⟩
      · dsimp only
        rw [hA i (f i), kroneckerDelta_self]
      · dsimp only at hi'
        rw [hA i' (f i), kroneckerDelta_eq_one_iff] at hi'
        exact hf.1 hi'.symm
  · rintro ⟨hrow, hcol⟩
    let f : I → I := fun i ↦ (hrow i).choose
    have hf1 : ∀ i : I, A i (f i) = 1 := fun i ↦ (hrow i).choose_spec.1
    have hf_uniq : ∀ (i j : I), A i j = 1 → j = f i := fun i j hj ↦ (hrow i).choose_spec.2 j hj
    refine ⟨f, ⟨fun i₁ i₂ h ↦ ?_, fun j ↦ ?_⟩, fun i j ↦ fin2_eq_iff.mpr ?_⟩
    · have h2 : A i₂ (f i₁) = 1 := h ▸ hf1 i₂
      exact (hcol (f i₁)).unique (hf1 i₁) h2
    · rcases hcol j with ⟨i, hij, _⟩
      exact ⟨i, (hf_uniq i j hij).symm⟩
    · rw [kroneckerDelta_eq_one_iff]
      exact ⟨hf_uniq i j, fun h ↦ h ▸ hf1 i⟩

end Matrix

namespace SetRel

private lemma fin2_eq_zero_or_eq_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma fin2_eq_iff {a b : Fin 2} : a = b ↔ (a = 1 ↔ b = 1) := by
  rcases fin2_eq_zero_or_eq_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_eq_one b with rfl | rfl <;> decide

/-- The incidence matrix of `Function.graph f` has `(i, j)`-entry `Matrix.kroneckerDelta j (f i)`.
-/
@[simp]
theorem incidenceMatrix_graph {I : Type*} (f : I → I) :
    incidenceMatrix (Function.graph f) = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i) :=
  Matrix.ext fun i j ↦ fin2_eq_iff.mpr (by
    rw [incidenceMatrix_apply_eq_one_iff, Function.mem_graph, Matrix.of_apply,
      Matrix.kroneckerDelta_eq_one_iff, eq_comm])

/-- The incidence matrix of `R : SetRel I I` equals `[δ_{j, f(i)}]` if and only if `R` is the
graph `Function.graph f` of `f : I → I`. -/
theorem incidenceMatrix_eq_kroneckerDelta_iff {I : Type*} {R : SetRel I I} {f : I → I} :
    (incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i)) ↔
      R = Function.graph f := by
  rw [← incidenceMatrix_graph f, incidenceMatrix_inj]

/-- When `incidenceMatrix R` has `(i, j)`-entry `Matrix.kroneckerDelta j (f i)`, a relation `X`
solves `R ○ X = S` if and only if `incidenceMatrix X (f i) j = incidenceMatrix S i j` for all
`i, j : I`. -/
theorem comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta {I : Type*} {R S X : SetRel I I}
    {f : I → I} (hR : incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i)) :
    R ○ X = S ↔ ∀ i j : I, incidenceMatrix X (f i) j = incidenceMatrix S i j := by
  rw [← incidenceMatrix_inj, incidenceMatrix_comp, hR, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have hmul :
      Matrix.boolMul (Matrix.of fun r s ↦ Matrix.kroneckerDelta s (f r)) (incidenceMatrix X) i j =
        incidenceMatrix X (f i) j := by
    refine fin2_eq_iff.mpr ?_
    rw [Matrix.boolMul_apply_eq_one_iff]
    simp only [Matrix.of_apply, Matrix.kroneckerDelta_eq_one_iff, exists_eq_left]
  rw [hmul]

/-- When `incidenceMatrix R` has `(i, j)`-entry `Matrix.kroneckerDelta j (f i)`, the equation
`R ○ X = S` admits a solution `X : SetRel I I` if and only if `incidenceMatrix S` is constant on
the fibers of `f` in its row index, i.e., `f k = f l` implies
`incidenceMatrix S k j = incidenceMatrix S l j` for all `j, k, l : I`. -/
theorem exists_comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta {I : Type*} {R S : SetRel I I}
    {f : I → I} (hR : incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i)) :
    (∃ X : SetRel I I, R ○ X = S) ↔
      ∀ j k l : I, f k = f l → incidenceMatrix S k j = incidenceMatrix S l j := by
  constructor
  · rintro ⟨X, hX⟩ j k l hkl
    have hsol := (comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta hR).mp hX
    rw [← hsol k j, ← hsol l j, hkl]
  · intro h
    refine ⟨{(y, j) : I × I | ∃ k : I, f k = y ∧ incidenceMatrix S k j = 1}, ?_⟩
    rw [comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta hR]
    intro i j
    refine fin2_eq_iff.mpr ?_
    rw [incidenceMatrix_apply_eq_one_iff]
    change (∃ k : I, f k = f i ∧ incidenceMatrix S k j = 1) ↔ incidenceMatrix S i j = 1
    constructor
    · rintro ⟨k, hki, hSk⟩
      rwa [← h j k i hki]
    · intro hSi
      exact ⟨i, rfl, hSi⟩

/-- When `incidenceMatrix R` has `(i, j)`-entry `Matrix.kroneckerDelta j (f i)` for a bijection
`f : I → I`, a relation `X` solves `R ○ X = S` if and only if `incidenceMatrix X` has `(i, j)`-entry
`incidenceMatrix S ((Equiv.ofBijective f hf).symm i) j`. -/
theorem comp_eq_iff_incidenceMatrix_eq_of_bijective {I : Type*} {R S X : SetRel I I} {f : I → I}
    (hR : incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i))
    (hf : Function.Bijective f) :
    R ○ X = S ↔
      incidenceMatrix X =
        Matrix.of fun i j ↦ incidenceMatrix S ((Equiv.ofBijective f hf).symm i) j := by
  rw [comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta hR, ← Matrix.ext_iff]
  let e : I ≃ I := Equiv.ofBijective f hf
  constructor
  · intro h i j
    have hi := h (e.symm i) j
    have he : f (e.symm i) = i := by
      change e (e.symm i) = i
      exact e.apply_symm_apply i
    rw [he] at hi
    simpa only [Matrix.of_apply] using hi
  · intro h i j
    have hi := h (f i) j
    have he : e.symm (f i) = i := by
      change e.symm (e i) = i
      exact e.symm_apply_apply i
    simp only [Matrix.of_apply] at hi
    rwa [he] at hi

/-- When `incidenceMatrix R` has `(i, j)`-entry `Matrix.kroneckerDelta j (f i)` for a bijection
`f : I → I`, the relational equation `R ○ X = S` has a unique solution `X : SetRel I I`. -/
theorem existsUnique_comp_eq_of_bijective {I : Type*} {R S : SetRel I I} {f : I → I}
    (hR : incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i))
    (hf : Function.Bijective f) :
    ∃! X : SetRel I I, R ○ X = S := by
  let M : Matrix I I (Fin 2) :=
    Matrix.of fun i j ↦ incidenceMatrix S ((Equiv.ofBijective f hf).symm i) j
  refine ⟨ofIncidenceMatrix M, ?_, fun X hX ↦ ?_⟩
  · dsimp only
    rw [comp_eq_iff_incidenceMatrix_eq_of_bijective hR hf, incidenceMatrix_ofIncidenceMatrix]
  · dsimp only at hX
    rw [comp_eq_iff_incidenceMatrix_eq_of_bijective hR hf] at hX
    rw [← incidenceMatrix_inj, hX, incidenceMatrix_ofIncidenceMatrix]

/-- When `incidenceMatrix R` is induced by a bijection `f : I → I` via
`M_R = [δ_{j, f(i)}]`, its two-sided Boolean inverse `M_R⁻¹` is
`Matrix.permBoolMatrix (Equiv.ofBijective f hf).symm`. -/
theorem boolMul_incidenceMatrix_permBoolMatrix_symm_of_bijective {I : Type*} {R : SetRel I I}
    {f : I → I} (hR : incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i))
    (hf : Function.Bijective f) :
    Matrix.boolMul (incidenceMatrix R)
        (Matrix.permBoolMatrix (Equiv.ofBijective f hf).symm) = Matrix.boolOne I ∧
      Matrix.boolMul (Matrix.permBoolMatrix (Equiv.ofBijective f hf).symm)
        (incidenceMatrix R) = Matrix.boolOne I := by
  have hRe : incidenceMatrix R = Matrix.permBoolMatrix (Equiv.ofBijective f hf) := by
    rw [hR]
    rfl
  rw [hRe]
  exact ⟨Matrix.boolMul_permBoolMatrix_symm _, Matrix.boolMul_symm_permBoolMatrix _⟩

/-- Matrix-inverse solution formula via associativity of `⊙`: when `incidenceMatrix R` is induced
by a bijection `f : I → I`, `R ○ X = S` holds if and only if
`incidenceMatrix X = Matrix.boolMul (Matrix.permBoolMatrix (Equiv.ofBijective f hf).symm)
(incidenceMatrix S)`. -/
theorem comp_eq_iff_incidenceMatrix_eq_boolMul_permBoolMatrix_symm {I : Type*}
    {R S X : SetRel I I} {f : I → I}
    (hR : incidenceMatrix R = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i))
    (hf : Function.Bijective f) :
    R ○ X = S ↔
      incidenceMatrix X =
        Matrix.boolMul (Matrix.permBoolMatrix (Equiv.ofBijective f hf).symm)
          (incidenceMatrix S) := by
  let e : I ≃ I := Equiv.ofBijective f hf
  have hRe : incidenceMatrix R = Matrix.permBoolMatrix e := by
    rw [hR]
    rfl
  rw [← incidenceMatrix_inj, incidenceMatrix_comp, hRe]
  constructor
  · intro h
    calc
      incidenceMatrix X = Matrix.boolMul (Matrix.boolOne I) (incidenceMatrix X) :=
        (Matrix.boolOne_boolMul _).symm
      _ = Matrix.boolMul (Matrix.boolMul (Matrix.permBoolMatrix e.symm) (Matrix.permBoolMatrix e))
            (incidenceMatrix X) := by
        rw [Matrix.boolMul_symm_permBoolMatrix]
      _ = Matrix.boolMul (Matrix.permBoolMatrix e.symm)
            (Matrix.boolMul (Matrix.permBoolMatrix e) (incidenceMatrix X)) :=
        Matrix.boolMul_assoc _ _ _
      _ = Matrix.boolMul (Matrix.permBoolMatrix e.symm) (incidenceMatrix S) := by
        rw [h]
  · intro h
    calc
      Matrix.boolMul (Matrix.permBoolMatrix e) (incidenceMatrix X) =
          Matrix.boolMul (Matrix.permBoolMatrix e)
            (Matrix.boolMul (Matrix.permBoolMatrix e.symm) (incidenceMatrix S)) := by
        rw [h]
      _ = Matrix.boolMul (Matrix.boolMul (Matrix.permBoolMatrix e) (Matrix.permBoolMatrix e.symm))
            (incidenceMatrix S) :=
        (Matrix.boolMul_assoc _ _ _).symm
      _ = Matrix.boolMul (Matrix.boolOne I) (incidenceMatrix S) := by
        rw [Matrix.boolMul_permBoolMatrix_symm]
      _ = incidenceMatrix S := Matrix.boolOne_boolMul _

/-- Entrywise evaluation of `M_R⁻¹ ⊙ M_S` for a bijective left factor:
`(permBoolMatrix (Equiv.ofBijective f hf).symm ⊙ incidenceMatrix S)_{ij} =
incidenceMatrix S ((Equiv.ofBijective f hf).symm i) j`. -/
theorem boolMul_permBoolMatrix_symm_incidenceMatrix_apply {I : Type*} (S : SetRel I I)
    {f : I → I} (hf : Function.Bijective f) (i j : I) :
    Matrix.boolMul (Matrix.permBoolMatrix (Equiv.ofBijective f hf).symm)
        (incidenceMatrix S) i j =
      incidenceMatrix S ((Equiv.ofBijective f hf).symm i) j :=
  Matrix.boolMul_permBoolMatrix_apply (Equiv.ofBijective f hf).symm (incidenceMatrix S) i j

/-! ### Worked `3`-Cycle Example on `Fin 3` -/

/-- The `3`-cycle relation `R = {(0, 1), (1, 2), (2, 0)}` on `Fin 3` (indexing `{1, 2, 3}` as
`{0, 1, 2}`). -/
def cycleExampleR : SetRel (Fin 3) (Fin 3) :=
  {(0, 1), (1, 2), (2, 0)}

/-- Definitional unfolding of `SetRel.cycleExampleR`. -/
theorem cycleExampleR_def :
    cycleExampleR = ({(0, 1), (1, 2), (2, 0)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- The target relation `S = {(0, 0), (0, 1), (1, 2), (2, 2)}` on `Fin 3` in the worked `3`-cycle
example. -/
def cycleExampleS : SetRel (Fin 3) (Fin 3) :=
  {(0, 0), (0, 1), (1, 2), (2, 2)}

/-- Definitional unfolding of `SetRel.cycleExampleS`. -/
theorem cycleExampleS_def :
    cycleExampleS = ({(0, 0), (0, 1), (1, 2), (2, 2)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

/-- The cyclic permutation `f = ![1, 2, 0] : Fin 3 → Fin 3` whose graph is `SetRel.cycleExampleR`.
-/
def cycleExampleF : Fin 3 → Fin 3 :=
  ![1, 2, 0]

/-- Definitional unfolding of `SetRel.cycleExampleF`. -/
theorem cycleExampleF_def : cycleExampleF = ![1, 2, 0] := by
  rfl

@[simp, grind =]
theorem cycleExampleF_zero : cycleExampleF 0 = 1 := by
  rfl

@[simp, grind =]
theorem cycleExampleF_one : cycleExampleF 1 = 2 := by
  rfl

@[simp, grind =]
theorem cycleExampleF_two : cycleExampleF 2 = 0 := by
  rfl

/-- The unique solution `X = {(0, 2), (1, 0), (1, 1), (2, 2)}` to
`cycleExampleR ○ X = cycleExampleS` on `Fin 3`. -/
def cycleExampleSol : SetRel (Fin 3) (Fin 3) :=
  {(0, 2), (1, 0), (1, 1), (2, 2)}

/-- Definitional unfolding of `SetRel.cycleExampleSol`. -/
theorem cycleExampleSol_def :
    cycleExampleSol = ({(0, 2), (1, 0), (1, 1), (2, 2)} : SetRel (Fin 3) (Fin 3)) := by
  rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- `SetRel.cycleExampleR` is the graph of `SetRel.cycleExampleF`. -/
theorem cycleExampleR_eq_graph : cycleExampleR = Function.graph cycleExampleF := by
  ext ⟨i, j⟩
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [cycleExampleR, Function.mem_graph, cycleExampleF_zero, cycleExampleF_one,
      cycleExampleF_two, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;>
    decide

/-- The incidence matrix of `SetRel.cycleExampleR` equals
`Matrix.of fun i j ↦ Matrix.kroneckerDelta j (cycleExampleF i)`. -/
theorem incidenceMatrix_cycleExampleR :
    incidenceMatrix cycleExampleR =
      Matrix.of fun i j ↦ Matrix.kroneckerDelta j (cycleExampleF i) :=
  incidenceMatrix_eq_kroneckerDelta_iff.mpr cycleExampleR_eq_graph

/-- A self-map `f : Fin 3 → Fin 3` represents `incidenceMatrix cycleExampleR` as `[δ_{j, f(i)}]` if
and only if `f = cycleExampleF`. -/
theorem incidenceMatrix_cycleExampleR_eq_kroneckerDelta_iff (f : Fin 3 → Fin 3) :
    (incidenceMatrix cycleExampleR = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i)) ↔
      f = cycleExampleF := by
  rw [incidenceMatrix_eq_kroneckerDelta_iff, cycleExampleR_eq_graph, Function.graph_inj, eq_comm]

/-- `SetRel.cycleExampleF` is the unique map `f : Fin 3 → Fin 3` satisfying
`incidenceMatrix cycleExampleR = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i)`. -/
theorem existsUnique_cycleExampleR_kroneckerDelta :
    ∃! f : Fin 3 → Fin 3,
      incidenceMatrix cycleExampleR = Matrix.of fun i j ↦ Matrix.kroneckerDelta j (f i) :=
  ⟨cycleExampleF, incidenceMatrix_cycleExampleR, fun f hf ↦
    (incidenceMatrix_cycleExampleR_eq_kroneckerDelta_iff f).mp hf⟩

/-- The `3`-cycle map `SetRel.cycleExampleF` on `Fin 3` is bijective. -/
theorem bijective_cycleExampleF : Function.Bijective cycleExampleF := by
  constructor
  · intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl
    all_goals
      simp only [cycleExampleF_zero, cycleExampleF_one, cycleExampleF_two] at hij
      first | rfl | exact absurd hij (by decide)
  · intro j
    rcases fin3_cases j with rfl | rfl | rfl
    · exact ⟨2, cycleExampleF_two⟩
    · exact ⟨0, cycleExampleF_zero⟩
    · exact ⟨1, cycleExampleF_one⟩

/-- The inverse bijection of `SetRel.cycleExampleF` is `![2, 0, 1] : Fin 3 → Fin 3` (corresponding
to `(f⁻¹(1), f⁻¹(2), f⁻¹(3)) = (3, 1, 2)` on `{1, 2, 3}`). -/
theorem symm_cycleExampleF_eq :
    ⇑(Equiv.ofBijective cycleExampleF bijective_cycleExampleF).symm = ![2, 0, 1] := by
  funext i
  apply (Equiv.ofBijective cycleExampleF bijective_cycleExampleF).injective
  rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply]
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

/-- Direct verification that `SetRel.cycleExampleSol` solves
`cycleExampleR ○ cycleExampleSol = cycleExampleS`. -/
theorem cycleExampleR_comp_cycleExampleSol :
    cycleExampleR ○ cycleExampleSol = cycleExampleS := by
  ext ⟨i, j⟩
  rw [_root_.SetRel.mem_comp]
  have hexists :
      (∃ b : Fin 3, (i, b) ∈ cycleExampleR ∧ (b, j) ∈ cycleExampleSol) ↔
        ((i, 0) ∈ cycleExampleR ∧ (0, j) ∈ cycleExampleSol) ∨
          ((i, 1) ∈ cycleExampleR ∧ (1, j) ∈ cycleExampleSol) ∨
          ((i, 2) ∈ cycleExampleR ∧ (2, j) ∈ cycleExampleSol) := by
    constructor
    · rintro ⟨b, hb⟩
      rcases fin3_cases b with rfl | rfl | rfl
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hb)
    · rintro (h0 | h1 | h2)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  rw [hexists]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [cycleExampleR, cycleExampleSol, cycleExampleS, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] <;>
    decide

/-- For any binary relation `X` on `Fin 3`, `cycleExampleR ○ X = cycleExampleS` holds if and only if
`X = cycleExampleSol`. -/
theorem cycleExampleR_comp_eq_iff (X : SetRel (Fin 3) (Fin 3)) :
    cycleExampleR ○ X = cycleExampleS ↔ X = cycleExampleSol := by
  constructor
  · intro hX
    have huniq :=
      existsUnique_comp_eq_of_bijective (S := cycleExampleS) incidenceMatrix_cycleExampleR
        bijective_cycleExampleF
    exact huniq.unique hX cycleExampleR_comp_cycleExampleSol
  · rintro rfl
    exact cycleExampleR_comp_cycleExampleSol

/-! ### Sufficient Obstructions to Solvability of `R ○ X = S` -/

/-- Zero-row obstruction: if row `k` of `incidenceMatrix R` vanishes everywhere while row `k` of
`incidenceMatrix S` has a nonzero entry, then `R ○ X = S` has no solution `X`. -/
theorem not_exists_comp_eq_of_row_zero {I : Type*} {R S : SetRel I I} {k : I}
    (ha : ∀ j : I, incidenceMatrix R k j = 0)
    (hb : ∃ p : I, incidenceMatrix S k p ≠ 0) :
    ¬ ∃ X : SetRel I I, R ○ X = S := by
  rintro ⟨X, hX⟩
  rcases hb with ⟨p, hp⟩
  have hzero : Matrix.boolMul (incidenceMatrix R) (incidenceMatrix X) k p = 0 :=
    (Matrix.boolMul_apply_eq_zero_iff (incidenceMatrix R) (incidenceMatrix X) k p).mpr
      fun r ↦ Or.inl (ha r)
  rw [← incidenceMatrix_comp, hX] at hzero
  exact hp hzero

/-- Equal-row obstruction: if rows `k` and `l` of `incidenceMatrix R` are identical while rows `k`
and `l` of `incidenceMatrix S` differ at some column `p`, then `R ○ X = S` has no solution `X`. -/
theorem not_exists_comp_eq_of_row_eq {I : Type*} {R S : SetRel I I} {k l : I}
    (ha : ∀ j : I, incidenceMatrix R k j = incidenceMatrix R l j)
    (hb : ∃ p : I, incidenceMatrix S k p ≠ incidenceMatrix S l p) :
    ¬ ∃ X : SetRel I I, R ○ X = S := by
  rintro ⟨X, hX⟩
  rcases hb with ⟨p, hp⟩
  have heq :
      Matrix.boolMul (incidenceMatrix R) (incidenceMatrix X) k p =
        Matrix.boolMul (incidenceMatrix R) (incidenceMatrix X) l p := by
    simp only [Matrix.boolMul_apply, ha]
  rw [← incidenceMatrix_comp, hX] at heq
  exact hp heq

/-- Singleton-row domination obstruction: if row `k` of `incidenceMatrix R` is the Kronecker delta
`j ↦ δ_{j, l}`, while `a_{nl} = 1`, `b_{km} = 1`, and `b_{nm} = 0`, then `R ○ X = S` has no
solution `X`. -/
theorem not_exists_comp_eq_of_row_kroneckerDelta {I : Type*} {R S : SetRel I I} {k l m n : I}
    (ha : ∀ j : I, incidenceMatrix R k j = Matrix.kroneckerDelta j l)
    (hnl : incidenceMatrix R n l = 1)
    (hkm : incidenceMatrix S k m = 1)
    (hnm : incidenceMatrix S n m = 0) :
    ¬ ∃ X : SetRel I I, R ○ X = S := by
  rintro ⟨X, hX⟩
  have hkm' : Matrix.boolMul (incidenceMatrix R) (incidenceMatrix X) k m = 1 := by
    rw [← incidenceMatrix_comp, hX, hkm]
  rcases (Matrix.boolMul_apply_eq_one_iff (incidenceMatrix R) (incidenceMatrix X) k m).mp hkm' with
    ⟨j, hRkj, hXjm⟩
  rw [ha j, Matrix.kroneckerDelta_eq_one_iff] at hRkj
  subst hRkj
  have hnm' : Matrix.boolMul (incidenceMatrix R) (incidenceMatrix X) n m = 1 :=
    (Matrix.boolMul_apply_eq_one_iff (incidenceMatrix R) (incidenceMatrix X) n m).mpr
      ⟨j, hnl, hXjm⟩
  rw [← incidenceMatrix_comp, hX, hnm] at hnm'
  exact absurd hnm' (by decide)

/-- Combined three-case unsolvability criterion for `R ○ X = S`: if for indices `k, l, m, n : I`
either row `k` of `M_R` is zero while row `k` of `M_S` is nonzero, or rows `k` and `l` of `M_R`
agree while rows `k` and `l` of `M_S` differ, or row `k` of `M_R` equals `j ↦ δ_{j, l}` with
`(M_R)_{nl} = (M_S)_{km} = 1` and `(M_S)_{nm} = 0`, then `R ○ X = S` has no solution `X`. -/
theorem not_exists_comp_eq_of_obstruction {I : Type*} {R S : SetRel I I} (k l m n : I)
    (h :
      ((∀ j : I, incidenceMatrix R k j = 0) ∧ ∃ p : I, incidenceMatrix S k p ≠ 0) ∨
        ((∀ j : I, incidenceMatrix R k j = incidenceMatrix R l j) ∧
          ∃ p : I, incidenceMatrix S k p ≠ incidenceMatrix S l p) ∨
        ((∀ j : I, incidenceMatrix R k j = Matrix.kroneckerDelta j l) ∧
          incidenceMatrix R n l = 1 ∧
          incidenceMatrix S k m = 1 ∧
          incidenceMatrix S n m = 0)) :
    ¬ ∃ X : SetRel I I, R ○ X = S := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hnl, hkm, hnm⟩
  · exact not_exists_comp_eq_of_row_zero ha hb
  · exact not_exists_comp_eq_of_row_eq ha hb
  · exact not_exists_comp_eq_of_row_kroneckerDelta ha hnl hkm hnm

/-! ### Reflexive-Transitive Decomposition -/

/-- If `R ⊆ S` with `R` reflexive and `S` transitive, then `X = SetRel.id ∪ (S \ R)` satisfies
`R ○ (SetRel.id ∪ (S \ R)) = S`. -/
theorem comp_id_union_sdiff_eq {I : Type*} {R S : SetRel I I} (hRS : R ⊆ S) [R.IsRefl]
    [S.IsTrans] :
    R ○ (SetRel.id ∪ (S \ R)) = S := by
  ext ⟨a, b⟩
  rw [_root_.SetRel.mem_comp]
  constructor
  · rintro ⟨c, hac, hcb⟩
    rcases hcb with hId | ⟨hcbS, _⟩
    · rw [_root_.SetRel.mem_id] at hId
      subst hId
      exact hRS hac
    · exact S.trans (hRS hac) hcbS
  · intro habS
    classical
    by_cases habR : (a, b) ∈ R
    · exact ⟨b, habR, Or.inl rfl⟩
    · exact ⟨a, R.refl a, Or.inr ⟨habS, habR⟩⟩

/-- If `R ⊆ S` with `R` reflexive and `S` transitive, then the equation `R ○ X = S` admits a
solution `X : SetRel I I`. -/
theorem exists_comp_eq_of_subset {I : Type*} {R S : SetRel I I} (hRS : R ⊆ S) [R.IsRefl]
    [S.IsTrans] :
    ∃ X : SetRel I I, R ○ X = S :=
  ⟨SetRel.id ∪ (S \ R), comp_id_union_sdiff_eq hRS⟩

end SetRel

end Papers.arxiv_2111_06282

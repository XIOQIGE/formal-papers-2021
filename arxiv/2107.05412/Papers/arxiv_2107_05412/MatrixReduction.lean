module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián Burella Pérez, Sydney Hauke, Umberto
   Lupo, Matteo Caorsi, Alberto Dassatti, "giotto-ph: A Python Library for High-Performance
   Computation of Persistent Homology of Vietoris-Rips Filtrations", arXiv:2107.05412,
   https://arxiv.org/abs/2107.05412. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Out-of-Order Left-to-Right Column Reduction, Pairing Uniqueness, and Apparent Pairs
(`arXiv:2107.05412`)

This module formalizes the persistent-homology matrix reduction foundations cited and exploited by
`giotto-ph`'s parallel backend in Section 1.1 (`main.tex:122, 124`), Section 2.1 (`main.tex:185`),
and Section 3.1 (`main.tex:316`) of `arXiv:2107.05412`:

1. **Left-to-Right Column Operations (`leftToRightMatrix`, `LeftToRightSeq`, `main.tex:124`):**
   Any sequence of elementary left-to-right column additions `C_j ← C_j + c · C_k` (`k < j`),
   performed in any sequential or out-of-order parallel schedule, multiplies the boundary or
   coboundary matrix `D` on the right by an invertible upper-triangular matrix `V`.
2. **Pairing Uniqueness Lemma (`pairing_uniqueness`, `main.tex:124`):** Over any field `F`
   (including all finite prime fields `𝔽_p`, `main.tex:134, 242`), right-multiplication by any
   invertible upper-triangular matrix preserves the lower-left submatrix rank function
   `lowerLeftRank D i j`. Consequently, every reduced matrix `R = D * V` has the exact same
   lowest-nonzero pivot pairing `colLow R`, uniquely determined by `lowerLeftRank D`.
3. **Apparent Pairs Theorem (`isApparentPair_colLow_eq`, `main.tex:122, 185, 316`):** Any entry
   `(i, j)` that is simultaneously the lowest nonzero entry in column `j` and the leftmost nonzero
   entry in row `i` is guaranteed to appear as a pivot pair `colLow R j = some i` in every
   reduced matrix `R = D * V`—justifying identifying apparent pairs locally without reducing
   column `j` and without storing or sorting apparent pairs (`main.tex:316`).
4. **Simplicial Boundary and Coboundary Apparent Pairs (`simplicialBoundaryMatrix`,
   `simplicialApparentPair_isApparentPair`, `simplicialCoboundaryApparentPair_isApparentPair`):**
   Connects the matrix apparent-pair criterion directly to `TauCeti`'s ordered simplicial boundary
   operator `TauCeti.OrderedSimplicialChain.boundaryCell`.

## Main definitions

* `Papers.arxiv_2107_05412.colLow`: lowest (maximum-index) nonzero row of a matrix column.
* `Papers.arxiv_2107_05412.IsReduced`: distinct lowest nonzero rows across all nonzero columns.
* `Papers.arxiv_2107_05412.lowerLeftSubmatrix`, `Papers.arxiv_2107_05412.lowerLeftRank`:
  lower-left submatrix `D_{[i..m), [0..j)}` and its rank.
* `Papers.arxiv_2107_05412.IsInvertibleUpperTriangular`: invertible upper-triangular matrix.
* `Papers.arxiv_2107_05412.leftToRightMatrix`: elementary left-to-right column addition matrix.
* `Papers.arxiv_2107_05412.LeftToRightSeq`: arbitrary sequence of left-to-right column
  additions.
* `Papers.arxiv_2107_05412.IsApparentPair`: lowest nonzero in column `j` and leftmost nonzero
  in row `i`.
* `Papers.arxiv_2107_05412.simplicialBoundaryMatrix`: simplicial boundary matrix from
  `TauCeti.OrderedSimplicialChain.boundaryCell`.
* `Papers.arxiv_2107_05412.coboundaryMatrix`: anti-transposed coboundary matrix in reverse
  filtration order (`main.tex:122`).

## Main results

* `Papers.arxiv_2107_05412.lowerLeftRank_mul_of_isInvertibleUpperTriangular`: right-multiplying
  by an invertible upper-triangular matrix preserves all lower-left ranks.
* `Papers.arxiv_2107_05412.colLow_iff_lowerLeftRank_of_isReduced`: exact inclusion–exclusion
  rank characterization of pivots in a reduced matrix.
* `Papers.arxiv_2107_05412.pairing_uniqueness`: uniqueness of the persistence pairing across
  all reduced forms `R = D * V` with invertible upper-triangular `V`.
* `Papers.arxiv_2107_05412.pairing_uniqueness_leftToRightSeq`: out-of-order left-to-right
  column reduction invariance (`main.tex:124`).
* `Papers.arxiv_2107_05412.isApparentPair_colLow_eq`: every apparent pair is a pivot in every
  reduced matrix (`main.tex:122, 185, 316`).
* `Papers.arxiv_2107_05412.simplicialApparentPair_isApparentPair`: simplicial facet/cofacet
  characterization of apparent pairs in boundary matrices.
* `Papers.arxiv_2107_05412.simplicialCoboundaryApparentPair_isApparentPair`: dual
  characterization in anti-transposed coboundary matrices (`Ripser`/`giotto-ph`).
-/

public section

noncomputable section

namespace Papers.arxiv_2107_05412

section MatrixReduction

variable {F : Type*} [Field F] {m n : ℕ}

/-- The lowest (largest-index) nonzero row in column `j` of a matrix `A`, or `none` if column `j`
is identically zero. -/
def colLow (A : Matrix (Fin m) (Fin n) F) (j : Fin n) : Option (Fin m) := by
  classical
  let s := Finset.univ.filter fun i : Fin m => A i j ≠ 0
  exact if h : s.Nonempty then some (s.max' h) else none

theorem colLow_eq_none_iff (A : Matrix (Fin m) (Fin n) F) (j : Fin n) :
    colLow A j = none ↔ ∀ i : Fin m, A i j = 0 := by
  classical
  simp only [colLow]
  split_ifs with h
  · simp only [false_iff, not_forall]
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · simp only [true_iff]
    intro i
    by_contra hne
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩

theorem colLow_eq_some_iff (A : Matrix (Fin m) (Fin n) F) (j : Fin n) (i : Fin m) :
    colLow A j = some i ↔ A i j ≠ 0 ∧ ∀ i' : Fin m, i < i' → A i' j = 0 := by
  classical
  simp only [colLow]
  constructor
  · intro h
    split_ifs at h with hne
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ hne)).2, fun i' hi' => ?_⟩
    by_contra hne'
    have hle : i' ≤ Finset.max' _ hne :=
      Finset.le_max' _ i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hne'⟩)
    exact not_lt.mpr hle hi'
  · rintro ⟨hAi, hzero⟩
    have hi_mem : i ∈ Finset.univ.filter fun r : Fin m => A r j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hAi⟩
    have hne : (Finset.univ.filter fun r : Fin m => A r j ≠ 0).Nonempty := ⟨i, hi_mem⟩
    rw [dite_eq_left hne]
    congr 1
    refine le_antisymm ?_ (Finset.le_max' _ i hi_mem)
    refine Finset.max'_le _ hne i fun r hr => ?_
    by_contra hlt
    exact (Finset.mem_filter.mp hr).2 (hzero r (lt_of_not_ge hlt))

/-- A matrix `R` is **reduced** if no two distinct columns share the same lowest nonzero row
index (`main.tex:124`). -/
def IsReduced (R : Matrix (Fin m) (Fin n) F) : Prop :=
  ∀ j₁ j₂ : Fin n, ∀ i : Fin m,
    colLow R j₁ = some i → colLow R j₂ = some i → j₁ = j₂

theorem isReduced_iff (R : Matrix (Fin m) (Fin n) F) :
    IsReduced R ↔
      ∀ j₁ j₂ : Fin n, ∀ i : Fin m,
        colLow R j₁ = some i → colLow R j₂ = some i → j₁ = j₂ := by
  rfl

/-- The lower-left submatrix `A_{[i..m), [0..j)}` of rows `r ≥ i` and columns `c < j`. -/
def lowerLeftSubmatrix (A : Matrix (Fin m) (Fin n) F) (i j : ℕ) :
    Matrix {r : Fin m // i ≤ r.val} {c : Fin n // c.val < j} F :=
  fun r c => A r.1 c.1

/-- The lower-left rank function `r_A(i, j) = rank(A_{[i..m), [0..j)})` of Cohen–Steiner et al.
[2006] (`main.tex:124`). -/
def lowerLeftRank (A : Matrix (Fin m) (Fin n) F) (i j : ℕ) : ℕ :=
  (lowerLeftSubmatrix A i j).rank

/-- Leading principal `j × j` submatrix `V_{[0..j), [0..j)}`. -/
def leadingSubmatrix (V : Matrix (Fin n) (Fin n) F) (j : ℕ) :
    Matrix {c : Fin n // c.val < j} {c : Fin n // c.val < j} F :=
  fun a b => V a.1 b.1

/-- An invertible upper-triangular matrix `V` (representing the cumulative column-change matrix of
left-to-right column reductions). -/
def IsInvertibleUpperTriangular (V : Matrix (Fin n) (Fin n) F) : Prop :=
  V.IsUpperTriangular ∧ IsUnit V

theorem isInvertibleUpperTriangular_iff (V : Matrix (Fin n) (Fin n) F) :
    IsInvertibleUpperTriangular V ↔ V.IsUpperTriangular ∧ IsUnit V := by
  rfl

theorem IsInvertibleUpperTriangular.one :
    IsInvertibleUpperTriangular (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨Matrix.blockTriangular_one, isUnit_one⟩

theorem IsInvertibleUpperTriangular.mul {V₁ V₂ : Matrix (Fin n) (Fin n) F}
    (h₁ : IsInvertibleUpperTriangular V₁) (h₂ : IsInvertibleUpperTriangular V₂) :
    IsInvertibleUpperTriangular (V₁ * V₂) :=
  ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩

/-- Elementary left-to-right column addition matrix `I + c · E_{k, j}` (`k < j`): right
multiplication `A * leftToRightMatrix k j h c` adds `c` times column `k` to column `j`
(`main.tex:124`). -/
def leftToRightMatrix (k j : Fin n) (_h : k < j) (c : F) : Matrix (Fin n) (Fin n) F :=
  1 + Matrix.single k j c

theorem mul_leftToRightMatrix (A : Matrix (Fin m) (Fin n) F) {k j : Fin n} (h : k < j) (c : F)
    (r : Fin m) (l : Fin n) :
    (A * leftToRightMatrix k j h c) r l = if l = j then A r j + c * A r k else A r l := by
  classical
  rw [leftToRightMatrix, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  by_cases hlj : l = j
  · subst hlj
    rw [ite_eq_left rfl]
    have hsum :
        (∑ x : Fin n, A r x * Matrix.single k l c x l) = c * A r k := by
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro b _ hbk
        simp [Ne.symm hbk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hsum]
  · rw [ite_eq_right hlj]
    have hsum : (∑ x : Fin n, A r x * Matrix.single k j c x l) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [Ne.symm hlj]
    rw [hsum, add_zero]

theorem leftToRightMatrix_isInvertibleUpperTriangular {k j : Fin n} (h : k < j) (c : F) :
    IsInvertibleUpperTriangular (leftToRightMatrix k j h c) := by
  have hut : (leftToRightMatrix k j h c).IsUpperTriangular :=
    Matrix.blockTriangular_one.add (Matrix.blockTriangular_single h.le c)
  refine ⟨hut, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hut]
  have hdiag : ∀ i : Fin n, leftToRightMatrix k j h c i i = 1 := by
    intro i
    simp only [leftToRightMatrix, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    have hne : ¬(k = i ∧ j = i) := fun ⟨h1, h2⟩ => h.ne (h1.trans h2.symm)
    simp [hne]
  simp [hdiag]

/-- An arbitrary (possibly out-of-order / parallel) sequence of left-to-right column additions
applied to a matrix `A` (`main.tex:124`). -/
inductive LeftToRightSeq : Matrix (Fin m) (Fin n) F → Matrix (Fin m) (Fin n) F → Prop
  | refl (A : Matrix (Fin m) (Fin n) F) : LeftToRightSeq A A
  | step {A B C : Matrix (Fin m) (Fin n) F} {k j : Fin n} (h : k < j) (c : F) :
      B = A * leftToRightMatrix k j h c → LeftToRightSeq B C → LeftToRightSeq A C

/-- Every out-of-order sequence of left-to-right column additions equals right-multiplication by an
invertible upper-triangular matrix `V` (`main.tex:124`). -/
theorem LeftToRightSeq.exists_isInvertibleUpperTriangular {A R : Matrix (Fin m) (Fin n) F}
    (hseq : LeftToRightSeq A R) :
    ∃ V : Matrix (Fin n) (Fin n) F, IsInvertibleUpperTriangular V ∧ R = A * V := by
  induction hseq with
  | refl A =>
    exact ⟨1, IsInvertibleUpperTriangular.one, (Matrix.mul_one A).symm⟩
  | step h c hB _ ih =>
    obtain ⟨V, hV, hR⟩ := ih
    refine ⟨leftToRightMatrix _ _ h c * V,
      (leftToRightMatrix_isInvertibleUpperTriangular h c).mul hV, ?_⟩
    rw [hR, hB, Matrix.mul_assoc]

private theorem leadingSubmatrix_isUnit {V : Matrix (Fin n) (Fin n) F}
    (hV : IsInvertibleUpperTriangular V) (j : ℕ) :
    IsUnit (leadingSubmatrix V j) := by
  have hdetV : V.det ≠ 0 := isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp hV.2)
  rw [Matrix.det_of_isUpperTriangular hV.1] at hdetV
  have hdiag : ∀ k : Fin n, V k k ≠ 0 := fun k =>
    (Finset.prod_ne_zero_iff.mp hdetV) k (Finset.mem_univ k)
  have hut : (leadingSubmatrix V j).IsUpperTriangular := fun a b hab =>
    hV.1 (Subtype.mk_lt_mk.mp hab)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hut, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun c _ => hdiag c.1

private theorem lowerLeftSubmatrix_mul_eq (A : Matrix (Fin m) (Fin n) F)
    {V : Matrix (Fin n) (Fin n) F} (hV : V.IsUpperTriangular) (i j : ℕ) :
    lowerLeftSubmatrix (A * V) i j = lowerLeftSubmatrix A i j * leadingSubmatrix V j := by
  ext r c
  change ∑ k : Fin n, A r.1 k * V k c.1 =
    ∑ k : {k : Fin n // k.val < j}, A r.1 k.1 * V k.1 c.1
  have hsub :
      (∑ k : {k : Fin n // k.val < j}, A r.1 k.1 * V k.1 c.1) =
        ∑ k ∈ Finset.univ.filter fun k : Fin n => k.val < j, A r.1 k * V k c.1 :=
    (Finset.sum_subtype (Finset.univ.filter fun k : Fin n => k.val < j)
      (fun _ => by simp) (fun k => A r.1 k * V k c.1)).symm
  rw [hsub]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  have hge : j ≤ k.val := not_lt.mp (by simpa using hk)
  have hlt : c.1 < k := Fin.lt_def.mpr (lt_of_lt_of_le c.2 hge)
  rw [hV hlt, mul_zero]

/-- **Rank Invariance under Left-to-Right Operations (`main.tex:124`):** Right-multiplying `A` by
any invertible upper-triangular matrix `V` preserves every lower-left rank `lowerLeftRank A i j`. -/
theorem lowerLeftRank_mul_of_isInvertibleUpperTriangular (A : Matrix (Fin m) (Fin n) F)
    {V : Matrix (Fin n) (Fin n) F} (hV : IsInvertibleUpperTriangular V) (i j : ℕ) :
    lowerLeftRank (A * V) i j = lowerLeftRank A i j := by
  simp only [lowerLeftRank]
  rw [lowerLeftSubmatrix_mul_eq A hV.1 i j]
  obtain ⟨u, hu⟩ := leadingSubmatrix_isUnit hV j
  have hle₁ : (lowerLeftSubmatrix A i j * leadingSubmatrix V j).rank ≤
      (lowerLeftSubmatrix A i j).rank :=
    Matrix.rank_mul_le_left _ _
  have hle₂ : (lowerLeftSubmatrix A i j).rank ≤
      (lowerLeftSubmatrix A i j * leadingSubmatrix V j).rank := by
    let uInv : Matrix {c : Fin n // c.val < j} {c : Fin n // c.val < j} F := ↑(u⁻¹)
    calc
      (lowerLeftSubmatrix A i j).rank =
          (lowerLeftSubmatrix A i j * leadingSubmatrix V j * uInv).rank := by
        rw [Matrix.mul_assoc, ← hu]
        have hmul : (u : Matrix _ _ F) * uInv = 1 := Units.mul_inv u
        rw [hmul, Matrix.mul_one]
      _ ≤ (lowerLeftSubmatrix A i j * leadingSubmatrix V j).rank :=
        Matrix.rank_mul_le_left _ _
  exact le_antisymm hle₁ hle₂

private theorem linearIndependent_of_distinct_max_nonzero {ι : Type*} [Finite ι]
    {f : ι → Fin m → F} {p : ι → Fin m} (hp_inj : Function.Injective p)
    (hp_ne : ∀ c, f c (p c) ≠ 0) (hp_zero : ∀ c r, p c < r → f c r = 0) :
    LinearIndependent F f := by
  classical
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hnot
  push Not at hnot
  let S : Finset ι := Finset.univ.filter fun c => g c ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨c, hc⟩ := hnot
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  obtain ⟨c₀, hc₀S, hmax⟩ := Finset.exists_max_image S p hS
  have hc₀_ne : g c₀ ≠ 0 := (Finset.mem_filter.mp hc₀S).2
  have heval : (∑ c : ι, g c * f c (p c₀)) = 0 := by
    have h0 := congrFun hsum (p c₀)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hcoll : (∑ c : ι, g c * f c (p c₀)) = g c₀ * f c₀ (p c₀) := by
    refine Finset.sum_eq_single c₀ (fun c _ hne => ?_)
      (fun hc => absurd (Finset.mem_univ c₀) hc)
    by_cases hgc : g c = 0
    · simp [hgc]
    · have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hgc⟩
      have hle : p c ≤ p c₀ := hmax c hcS
      have hlt : p c < p c₀ := lt_of_le_of_ne hle fun heq => hne (hp_inj heq)
      simp [hp_zero c (p c₀) hlt]
  rw [hcoll] at heval
  exact mul_ne_zero hc₀_ne (hp_ne c₀) heval

/-- The number of pivot columns strictly before `j` whose lowest nonzero row is at least `i`. -/
def pivotCount (R : Matrix (Fin m) (Fin n) F) (i j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin n =>
    c.val < j ∧ ∃ r : Fin m, colLow R c = some r ∧ i ≤ r.val).card

/-- For a reduced matrix `R`, the lower-left rank `lowerLeftRank R i j` equals the number of
columns `< j` with pivot row `≥ i`. -/
theorem lowerLeftRank_of_isReduced {R : Matrix (Fin m) (Fin n) F} (hR : IsReduced R) (i j : ℕ) :
    lowerLeftRank R i j = pivotCount R i j := by
  classical
  let P : Set {c : Fin n // c.val < j} :=
    {c | ∃ r : Fin m, colLow R c.1 = some r ∧ i ≤ r.val}
  have hcol_zero : ∀ c : {c : Fin n // c.val < j}, c ∉ P →
      (lowerLeftSubmatrix R i j).col c = 0 := by
    intro c hc
    ext r
    simp only [Matrix.col_apply, lowerLeftSubmatrix, Pi.zero_apply]
    cases hlow : colLow R c.1 with
    | none =>
      exact (colLow_eq_none_iff R c.1).mp hlow r.1
    | some p =>
      have hp_lt : p.val < i := by
        by_contra hge
        exact hc ⟨p, hlow, not_lt.mp hge⟩
      have hlt : p < r.1 := Fin.lt_def.mpr (lt_of_lt_of_le hp_lt r.2)
      exact ((colLow_eq_some_iff R c.1 p).mp hlow).2 r.1 hlt
  have hspan :
      Submodule.span F (Set.range (lowerLeftSubmatrix R i j).col) =
        Submodule.span F (Set.range fun c : P => (lowerLeftSubmatrix R i j).col c.1) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro v ⟨c, rfl⟩
      by_cases hc : c ∈ P
      · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
      · rw [hcol_zero c hc]
        exact Submodule.zero_mem _
    · refine Submodule.span_mono ?_
      rintro v ⟨c, rfl⟩
      exact ⟨c.1, rfl⟩
  let pad : ({r : Fin m // i ≤ r.val} → F) →ₗ[F] (Fin m → F) :=
    { toFun := fun v r => if hr : i ≤ r.val then v ⟨r, hr⟩ else 0
      map_add' := fun u v => by
        ext r
        by_cases hr : i ≤ r.val <;> simp [hr]
      map_smul' := fun a v => by
        ext r
        by_cases hr : i ≤ r.val <;> simp [hr] }
  let p : P → Fin m := fun c => Classical.choose c.2
  have hp_spec : ∀ c : P, colLow R c.1.1 = some (p c) ∧ i ≤ (p c).val :=
    fun c => Classical.choose_spec c.2
  have hp_inj : Function.Injective p := by
    intro c₁ c₂ heq
    have h1 := (hp_spec c₁).1
    have h2 := (hp_spec c₂).1
    rw [heq] at h1
    have hc : c₁.1.1 = c₂.1.1 := hR c₁.1.1 c₂.1.1 (p c₂) h1 h2
    exact Subtype.ext (Subtype.ext hc)
  have hli_pad : LinearIndependent F (fun c : P => pad ((lowerLeftSubmatrix R i j).col c.1)) := by
    refine linearIndependent_of_distinct_max_nonzero hp_inj (fun c => ?_) (fun c r hr => ?_)
    · have hi := (hp_spec c).2
      have hne := ((colLow_eq_some_iff R c.1.1 (p c)).mp (hp_spec c).1).1
      simpa [pad, lowerLeftSubmatrix, dite_eq_left hi] using hne
    · simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, lowerLeftSubmatrix]
      split_ifs with hri
      · exact ((colLow_eq_some_iff R c.1.1 (p c)).mp (hp_spec c).1).2 r hr
      · rfl
  have hli : LinearIndependent F (fun c : P => (lowerLeftSubmatrix R i j).col c.1) :=
    LinearIndependent.of_comp pad hli_pad
  have hrank : lowerLeftRank R i j = Fintype.card P := by
    rw [lowerLeftRank, Matrix.rank_eq_finrank_span_cols, hspan, finrank_span_eq_card hli]
  rw [hrank, pivotCount, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun c : P =>
    ⟨c.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ c.1.1, c.1.2, c.2⟩⟩) ⟨?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
  · rintro ⟨c, hc⟩
    have hparts := (Finset.mem_filter.mp hc).2
    exact ⟨⟨⟨c, hparts.1⟩, hparts.2⟩, rfl⟩

/-- Exact inclusion–exclusion characterization of the pivot in column `j` of a reduced matrix `R`
in terms of `lowerLeftRank R`. -/
theorem colLow_iff_lowerLeftRank_of_isReduced {R : Matrix (Fin m) (Fin n) F} (hR : IsReduced R)
    (i : Fin m) (j : Fin n) :
    colLow R j = some i ↔
      lowerLeftRank R i.val (j.val + 1) + lowerLeftRank R (i.val + 1) j.val =
        lowerLeftRank R (i.val + 1) (j.val + 1) + lowerLeftRank R i.val j.val + 1 := by
  classical
  rw [lowerLeftRank_of_isReduced hR, lowerLeftRank_of_isReduced hR,
    lowerLeftRank_of_isReduced hR, lowerLeftRank_of_isReduced hR]
  have hstep : ∀ k : ℕ,
      pivotCount R k (j.val + 1) =
        pivotCount R k j.val +
          if ∃ r : Fin m, colLow R j = some r ∧ k ≤ r.val then 1 else 0 := by
    intro k
    simp only [pivotCount]
    have hsplit :
        (Finset.univ.filter fun c : Fin n =>
          c.val < j.val + 1 ∧ ∃ r : Fin m, colLow R c = some r ∧ k ≤ r.val) =
        (Finset.univ.filter fun c : Fin n =>
          c.val < j.val ∧ ∃ r : Fin m, colLow R c = some r ∧ k ≤ r.val) ∪
        (if ∃ r : Fin m, colLow R j = some r ∧ k ≤ r.val then {j} else ∅) := by
      ext c
      split_ifs with hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hlt, hex⟩
          by_cases hcj : c.val < j.val
          · exact Or.inl ⟨hcj, hex⟩
          · exact Or.inr (Fin.ext (by omega))
        · rintro (⟨hlt, hex⟩ | rfl)
          · exact ⟨by omega, hex⟩
          · exact ⟨Nat.lt_succ_self _, hj⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
        constructor
        · rintro ⟨hlt, hex⟩
          refine ⟨?_, hex⟩
          by_contra hge
          have hcj : c = j := Fin.ext (by omega)
          exact hj (hcj ▸ hex)
        · rintro ⟨hlt, hex⟩
          exact ⟨by omega, hex⟩
    rw [hsplit, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs
      · rw [Finset.disjoint_singleton_right]
        simp
      · exact Finset.disjoint_empty_right _
  rw [hstep i.val, hstep (i.val + 1)]
  cases hlow : colLow R j with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, ite_false, false_iff]
    omega
  | some r =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases h1 : i.val ≤ r.val <;> by_cases h2 : i.val + 1 ≤ r.val
    · simp only [h1, h2, ite_true]
      constructor
      · intro hr
        exact absurd (congrArg Fin.val hr) (by omega)
      · intro heq
        omega
    · simp only [h1, h2, ite_true, ite_false]
      have hEq : r = i := Fin.ext (by omega)
      simp only [hEq, true_iff]
      omega
    · omega
    · simp only [h1, h2, ite_false]
      constructor
      · intro hr
        exact absurd (congrArg Fin.val hr) (by omega)
      · intro heq
        omega

/-- **Pairing Uniqueness Lemma (`main.tex:124`, Cohen–Steiner et al. [2006]):** If `V₁, V₂`
are invertible upper-triangular matrices reducing `D` to reduced matrices `R₁ = D * V₁` and
`R₂ = D * V₂`, then they have the same persistence pairing `colLow R₁ = colLow R₂`. -/
theorem pairing_uniqueness (D : Matrix (Fin m) (Fin n) F)
    {V₁ V₂ : Matrix (Fin n) (Fin n) F}
    (hV₁ : IsInvertibleUpperTriangular V₁) (hV₂ : IsInvertibleUpperTriangular V₂)
    (hR₁ : IsReduced (D * V₁)) (hR₂ : IsReduced (D * V₂)) :
    colLow (D * V₁) = colLow (D * V₂) := by
  funext j
  have hiff : ∀ i : Fin m, colLow (D * V₁) j = some i ↔ colLow (D * V₂) j = some i := by
    intro i
    rw [colLow_iff_lowerLeftRank_of_isReduced hR₁, colLow_iff_lowerLeftRank_of_isReduced hR₂,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₁,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₁,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₁,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₁,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₂,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₂,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₂,
      lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV₂]
  cases h1 : colLow (D * V₁) j with
  | none =>
    cases h2 : colLow (D * V₂) j with
    | none => rfl
    | some i => exact absurd ((hiff i).mpr h2) (by rw [h1]; simp)
  | some i =>
    exact ((hiff i).mp h1).symm

/-- **Out-of-Order Left-to-Right Reduction Invariance (`main.tex:124`, Morozov–Nigmetov [2020]):**
Any two sequences of left-to-right column additions (regardless of reduction order) reducing `D`
to reduced matrices `R₁` and `R₂` produce the exact same persistence pairing. -/
theorem pairing_uniqueness_leftToRightSeq (D : Matrix (Fin m) (Fin n) F)
    {R₁ R₂ : Matrix (Fin m) (Fin n) F}
    (hseq₁ : LeftToRightSeq D R₁) (hseq₂ : LeftToRightSeq D R₂)
    (hR₁ : IsReduced R₁) (hR₂ : IsReduced R₂) :
    colLow R₁ = colLow R₂ := by
  obtain ⟨V₁, hV₁, rfl⟩ := hseq₁.exists_isInvertibleUpperTriangular
  obtain ⟨V₂, hV₂, rfl⟩ := hseq₂.exists_isInvertibleUpperTriangular
  exact pairing_uniqueness D hV₁ hV₂ hR₁ hR₂

/-- A matrix position `(i, j)` is an **apparent pair** of `D` if `D i j ≠ 0`, `i` is the lowest
nonzero entry in column `j`, and `j` is the leftmost nonzero entry in row `i`
(`main.tex:122, 185, 316`). -/
def IsApparentPair (D : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) : Prop :=
  D i j ≠ 0 ∧ (∀ i' : Fin m, i < i' → D i' j = 0) ∧ (∀ k : Fin n, k < j → D i k = 0)

theorem isApparentPair_iff (D : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) :
    IsApparentPair D i j ↔
      D i j ≠ 0 ∧ (∀ i' : Fin m, i < i' → D i' j = 0) ∧
        (∀ k : Fin n, k < j → D i k = 0) := by
  rfl

/-- **Apparent Pairs Theorem (`main.tex:122, 185, 316`):** Every apparent pair `(i, j)` of `D` is
guaranteed to be a pivot pair `colLow R j = some i` in **every** reduced matrix `R = D * V`
obtained by invertible upper-triangular column reduction—justifying identifying apparent pairs
locally without reducing column `j` and without storing or sorting them. -/
theorem isApparentPair_colLow_eq (D : Matrix (Fin m) (Fin n) F) {i : Fin m} {j : Fin n}
    (happ : IsApparentPair D i j) {V : Matrix (Fin n) (Fin n) F}
    (hV : IsInvertibleUpperTriangular V) (hR : IsReduced (D * V)) :
    colLow (D * V) j = some i := by
  obtain ⟨hDij, hcol_below, hrow_left⟩ := happ
  rw [colLow_iff_lowerLeftRank_of_isReduced hR,
    lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV,
    lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV,
    lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV,
    lowerLeftRank_mul_of_isInvertibleUpperTriangular D hV]
  -- 1. Dropping row `i` from `D_{[i..m), [0..j)}` leaves rank unchanged since row `i` is zero.
  have h1 : lowerLeftRank D i.val j.val = lowerLeftRank D (i.val + 1) j.val := by
    let S₁ := Submodule.span F (Set.range (lowerLeftSubmatrix D i.val j.val).col)
    let S₂ := Submodule.span F (Set.range (lowerLeftSubmatrix D (i.val + 1) j.val).col)
    let restr :
        ({r : Fin m // i.val ≤ r.val} → F) →ₗ[F]
          ({r : Fin m // i.val + 1 ≤ r.val} → F) :=
      { toFun := fun v r => v ⟨r.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hzero_i : ∀ v ∈ S₁, v ⟨i, le_rfl⟩ = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
        (fun a _ _ hx => by simp [hx]) hv
      rintro _ ⟨c, rfl⟩
      exact hrow_left c.1 (Fin.lt_def.mpr c.2)
    have hmap : S₁.map restr = S₂ := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hker : LinearMap.ker (restr.domRestrict S₁) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ hkv
      refine Subtype.ext (funext fun r => ?_)
      by_cases hri : r.1 = i
      · have hr_eq : r = ⟨i, le_rfl⟩ := Subtype.ext hri
        rw [hr_eq]
        exact hzero_i v hv
      · have hgt : i.val + 1 ≤ r.1.val := by
          have : i.val ≠ r.1.val := fun h => hri (Fin.ext h.symm)
          omega
        exact congrFun hkv ⟨r.1, hgt⟩
    have hrange : LinearMap.range (restr.domRestrict S₁) = S₂ := by
      rw [← hmap]
      ext w
      simp [Submodule.mem_map]
    have hequiv : S₁ ≃ₗ[F] S₂ :=
      (LinearEquiv.ofInjective (restr.domRestrict S₁)
        (LinearMap.ker_eq_bot.mp hker)).trans (LinearEquiv.ofEq _ _ hrange)
    rw [lowerLeftRank, lowerLeftRank, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    exact hequiv.finrank_eq
  -- 2. Adding column `j` to `D_{[i+1..m), [0..j)}` leaves rank unchanged since col `j` is zero.
  have h2 : lowerLeftRank D (i.val + 1) (j.val + 1) = lowerLeftRank D (i.val + 1) j.val := by
    rw [lowerLeftRank, lowerLeftRank, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    have hsp :
        Submodule.span F (Set.range (lowerLeftSubmatrix D (i.val + 1) (j.val + 1)).col) =
          Submodule.span F (Set.range (lowerLeftSubmatrix D (i.val + 1) j.val).col) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        by_cases hcj : c.1.val < j.val
        · exact Submodule.subset_span ⟨⟨c.1, hcj⟩, rfl⟩
        · have hceq : c.1 = j := Fin.ext (by have := c.2; omega)
          have hcol0 : (lowerLeftSubmatrix D (i.val + 1) (j.val + 1)).col c = 0 := by
            ext r
            simp only [Matrix.col_apply, lowerLeftSubmatrix, hceq, Pi.zero_apply]
            exact hcol_below r.1 (Fin.lt_def.mpr (by have := r.2; omega))
          rw [hcol0]
          exact Submodule.zero_mem _
      · refine Submodule.span_mono ?_
        rintro _ ⟨c, rfl⟩
        exact ⟨⟨c.1, by have := c.2; omega⟩, rfl⟩
    rw [hsp]
  -- 3. Adding column `j` to `D_{[i..m), [0..j)}` increases rank by `1` since `D i j ≠ 0`.
  have h3 : lowerLeftRank D i.val (j.val + 1) = lowerLeftRank D i.val j.val + 1 := by
    let S₀ := Submodule.span F (Set.range (lowerLeftSubmatrix D i.val j.val).col)
    let S₁ := Submodule.span F (Set.range (lowerLeftSubmatrix D i.val (j.val + 1)).col)
    let v_j : {r : Fin m // i.val ≤ r.val} → F :=
      (lowerLeftSubmatrix D i.val (j.val + 1)).col ⟨j, Nat.lt_succ_self _⟩
    have hvj_ne : v_j ≠ 0 := fun h => hDij (congrFun h ⟨i, le_rfl⟩)
    have hvj_not_mem : v_j ∉ S₀ := by
      intro hmem
      have hzero_i : ∀ v ∈ S₀, v ⟨i, le_rfl⟩ = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
          (fun a _ _ hx => by simp [hx]) hv
        rintro _ ⟨c, rfl⟩
        exact hrow_left c.1 (Fin.lt_def.mpr c.2)
      exact hDij (hzero_i v_j hmem)
    have hsup : S₁ = S₀ ⊔ Submodule.span F {v_j} := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        by_cases hcj : c.1.val < j.val
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨c.1, hcj⟩, rfl⟩)
        · have hcj_eq : c.1 = j := Fin.ext (by have := c.2; omega)
          have hceq : c = ⟨j, Nat.lt_succ_self _⟩ := Subtype.ext hcj_eq
          rw [hceq]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      · refine sup_le ?_ ?_
        · refine Submodule.span_mono ?_
          rintro _ ⟨c, rfl⟩
          exact ⟨⟨c.1, Nat.lt_succ_of_lt c.2⟩, rfl⟩
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_self _⟩, rfl⟩
    have hinf : S₀ ⊓ Submodule.span F {v_j} = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hx₀, hxv⟩
      change x ∈ Submodule.span F {v_j} at hxv
      rw [Submodule.mem_span_singleton] at hxv
      obtain ⟨a, rfl⟩ := hxv
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        have hv : v_j ∈ S₀ := by
          have := S₀.smul_mem a⁻¹ hx₀
          simpa [smul_smul, inv_mul_cancel₀ ha] using this
        exact hvj_not_mem hv
    have hdim_vj : Module.finrank F (Submodule.span F {v_j}) = 1 :=
      finrank_span_singleton hvj_ne
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq S₀ (Submodule.span F {v_j})
    rw [hinf, finrank_bot, add_zero, hdim_vj] at hsum_dim
    rw [lowerLeftRank, lowerLeftRank, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    change Module.finrank F S₁ = Module.finrank F S₀ + 1
    rw [hsup, hsum_dim]
  omega

end MatrixReduction

section SimplicialMatrices

variable {V : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {F : Type*} [Field F] {k m n : ℕ}

/-- The simplicial boundary matrix `∂_{k+1}` of `K` over a field `F`, indexed by total orderings
`e_k : Fin m ≃ K.RealizationCell k` and `e_k1 : Fin n ≃ K.RealizationCell (k + 1)`, defined
directly from `TauCeti.OrderedSimplicialChain.boundaryCell`. -/
def simplicialBoundaryMatrix
    (e_k : Fin m ≃ AbstractSimplicialComplex.RealizationCell K k)
    (e_k1 : Fin n ≃ AbstractSimplicialComplex.RealizationCell K (k + 1)) :
    Matrix (Fin m) (Fin n) F :=
  fun i j => TauCeti.OrderedSimplicialChain.boundaryCell (K := K) F (e_k1 j) (e_k i)

theorem simplicialBoundaryMatrix_ne_zero_iff
    (e_k : Fin m ≃ AbstractSimplicialComplex.RealizationCell K k)
    (e_k1 : Fin n ≃ AbstractSimplicialComplex.RealizationCell K (k + 1))
    (i : Fin m) (j : Fin n) :
    simplicialBoundaryMatrix (F := F) e_k e_k1 i j ≠ 0 ↔
      (e_k i).1.1 ⊆ (e_k1 j).1.1 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff (K := K) (R := F) (e_k1 j) (e_k i)

/-- **Simplicial Boundary Apparent-Pair Characterization (`main.tex:122, 185`):** If `σ = e_k i`
is the last (greatest-index) facet of `τ = e_k1 j` and `τ` is the first (least-index) cofacet of
`σ`, then `(i, j)` is an apparent pair of `simplicialBoundaryMatrix`, hence a pivot in every
reduced boundary matrix. -/
theorem simplicialApparentPair_isApparentPair
    (e_k : Fin m ≃ AbstractSimplicialComplex.RealizationCell K k)
    (e_k1 : Fin n ≃ AbstractSimplicialComplex.RealizationCell K (k + 1))
    {i : Fin m} {j : Fin n}
    (hface : (e_k i).1.1 ⊆ (e_k1 j).1.1)
    (hmax_facet : ∀ i' : Fin m, (e_k i').1.1 ⊆ (e_k1 j).1.1 → i' ≤ i)
    (hmin_cofacet : ∀ j' : Fin n, (e_k i).1.1 ⊆ (e_k1 j').1.1 → j ≤ j') :
    IsApparentPair (simplicialBoundaryMatrix (F := F) e_k e_k1) i j := by
  refine ⟨(simplicialBoundaryMatrix_ne_zero_iff e_k e_k1 i j).mpr hface, fun i' hi' => ?_,
    fun j' hj' => ?_⟩
  · by_contra hne
    have hle := hmax_facet i' ((simplicialBoundaryMatrix_ne_zero_iff e_k e_k1 i' j).mp hne)
    exact not_lt.mpr hle hi'
  · by_contra hne
    have hle := hmin_cofacet j' ((simplicialBoundaryMatrix_ne_zero_iff e_k e_k1 i j').mp hne)
    exact not_lt.mpr hle hj'

/-- The anti-transposed **coboundary matrix** `δ_k = ∂_{k+1}^⊥` used by cohomology backends
(`Ripser`, `giotto-ph`, `main.tex:122, 185`), indexing rows and columns in reverse filtration
order via `Fin.rev`. -/
def coboundaryMatrix (D : Matrix (Fin m) (Fin n) F) : Matrix (Fin n) (Fin m) F :=
  fun r c => D c.rev r.rev

/-- **Duality of Apparent Pairs under Cohomology (`main.tex:122, 185`):** `(i, j)` is an apparent
pair of the boundary matrix `D` if and only if `(j.rev, i.rev)` is an apparent pair of the
anti-transposed coboundary matrix `coboundaryMatrix D`. -/
theorem isApparentPair_coboundaryMatrix_iff (D : Matrix (Fin m) (Fin n) F)
    (i : Fin m) (j : Fin n) :
    IsApparentPair (coboundaryMatrix D) j.rev i.rev ↔ IsApparentPair D i j := by
  simp only [IsApparentPair, coboundaryMatrix, Fin.rev_rev]
  constructor
  · rintro ⟨hne, hcol, hrow⟩
    refine ⟨hne, fun i' hi' => ?_, fun j' hj' => ?_⟩
    · have := hrow i'.rev (Fin.rev_lt_rev.mpr hi')
      simpa using this
    · have := hcol j'.rev (Fin.rev_lt_rev.mpr hj')
      simpa using this
  · rintro ⟨hne, hcol, hrow⟩
    refine ⟨hne, fun r hr => ?_, fun c hc => ?_⟩
    · have hlt : r.rev < j := by
        simpa using Fin.rev_lt_rev.mpr hr
      exact hrow r.rev hlt
    · have hlt : i < c.rev := by
        simpa using Fin.rev_lt_rev.mpr hc
      exact hcol c.rev hlt

/-- **Simplicial Coboundary Apparent-Pair Characterization (`Ripser` / `giotto-ph`,
`main.tex:122, 185, 316`):** If `σ = e_k i` is the maximal facet of `τ = e_k1 j` and `τ` is the
minimal cofacet of `σ`, then `(j.rev, i.rev)` is guaranteed to be a pivot pair in every reduced
coboundary matrix `coboundaryMatrix (simplicialBoundaryMatrix e_k e_k1) * V`. -/
theorem simplicialCoboundaryApparentPair_isPivot
    (e_k : Fin m ≃ AbstractSimplicialComplex.RealizationCell K k)
    (e_k1 : Fin n ≃ AbstractSimplicialComplex.RealizationCell K (k + 1))
    {i : Fin m} {j : Fin n}
    (hface : (e_k i).1.1 ⊆ (e_k1 j).1.1)
    (hmax_facet : ∀ i' : Fin m, (e_k i').1.1 ⊆ (e_k1 j).1.1 → i' ≤ i)
    (hmin_cofacet : ∀ j' : Fin n, (e_k i).1.1 ⊆ (e_k1 j').1.1 → j ≤ j')
    {V : Matrix (Fin m) (Fin m) F} (hV : IsInvertibleUpperTriangular V)
    (hR : IsReduced (coboundaryMatrix (simplicialBoundaryMatrix (F := F) e_k e_k1) * V)) :
    colLow (coboundaryMatrix (simplicialBoundaryMatrix (F := F) e_k e_k1) * V) i.rev =
      some j.rev := by
  have happ : IsApparentPair
      (coboundaryMatrix (simplicialBoundaryMatrix (F := F) e_k e_k1)) j.rev i.rev :=
    (isApparentPair_coboundaryMatrix_iff _ i j).mpr
      (simplicialApparentPair_isApparentPair e_k e_k1 hface hmax_facet hmin_cofacet)
  exact isApparentPair_colLow_eq _ happ hV hR

end SimplicialMatrices

end Papers.arxiv_2107_05412

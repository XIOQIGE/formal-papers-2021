module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Primoz Skraba, Katharine Turner, "Notes on
   an Elementary Proof for the Stability of Persistence Diagrams", arXiv:2103.10723,
   https://arxiv.org/abs/2103.10723. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.DiagDistance
public import PaperLib.AlgebraicTopology.PersistentHomology.MatrixReduction
public import Papers.arxiv_2103_10723.FiltrationOrder

/-!
# Algorithmic Persistence Diagrams, Pivot Pairs, and Invariance Facts

This module formalizes the algorithmic persistence diagram construction via left-to-right column
reduction of the ordered boundary matrix over $\mathbb{Z}/2\mathbb{Z}$, together with
Exercise 1.1 (fixed diagram cardinality for a fixed finite simplicial complex) and Facts (1)–(3)
from Sections 1 and 2 of Skraba and Turner, *Notes on an Elementary Proof for the Stability of
Persistence Diagrams* (`arXiv:2103.10723`, `v1`).

## Main declarations

- `Papers.arxiv_2103_10723.orderedBoundaryMatrix`,
  `Papers.arxiv_2103_10723.orderedBoundaryMatrix_strictlyUpperTriangular`,
  `Papers.arxiv_2103_10723.orderedBoundaryMatrix_sq`: ordered $\mathbb{Z}/2\mathbb{Z}$
  boundary matrix of a finite simplicial complex and verification of strict upper-triangularity
  and $\partial^2 = 0$.
- `Papers.arxiv_2103_10723.reducedBoundaryMatrix`, `Papers.arxiv_2103_10723.boundaryRank`:
  column-reduced boundary matrix and ordering-invariant boundary rank of $K$.
- `Papers.arxiv_2103_10723.FinitePivotPair`, `Papers.arxiv_2103_10723.EssentialPivot`,
  `Papers.arxiv_2103_10723.DiagramPoint`, `Papers.arxiv_2103_10723.pivBirth`,
  `Papers.arxiv_2103_10723.pivDeath`, `Papers.arxiv_2103_10723.finiteDiagram`,
  `Papers.arxiv_2103_10723.fullDiagram`: algorithmic pivot pairs, essential classes, pivot
  maps $\mathrm{piv}_b, \mathrm{piv}_d$, and persistence diagrams (Fact (1)).
- `Papers.arxiv_2103_10723.card_finitePivotPair_eq_boundaryRank`,
  `Papers.arxiv_2103_10723.card_essentialPivot_eq`,
  `Papers.arxiv_2103_10723.card_diagramPoint_eq`: invariance of diagram point counts across
  all filtration orderings of a fixed complex $K$ (Exercise 1.1).
- `Papers.arxiv_2103_10723.diagBottleneckDist_finiteDiagram_eq_zero_of_compatibleWith`:
  invariance of the persistence diagram under any tie-breaking extension of a partial order to a
  total order (Fact (3)).

## Source correspondence

- `notes.tex` Section 1 (Exercise 1.1):
  `Papers.arxiv_2103_10723.card_finitePivotPair_eq_boundaryRank`,
  `Papers.arxiv_2103_10723.card_essentialPivot_eq`,
  `Papers.arxiv_2103_10723.card_diagramPoint_eq`.
- `notes.tex` Section 1 (Facts (1)–(3)) & Section 2 ($\mathrm{piv}$,
  $\mathrm{piv}_b$, $\mathrm{piv}_d$):
  `Papers.arxiv_2103_10723.FinitePivotPair`, `Papers.arxiv_2103_10723.EssentialPivot`,
  `Papers.arxiv_2103_10723.DiagramPoint`, `Papers.arxiv_2103_10723.pivBirth`,
  `Papers.arxiv_2103_10723.pivDeath`, `Papers.arxiv_2103_10723.finiteDiagram`,
  `Papers.arxiv_2103_10723.fullDiagram`,
  `Papers.arxiv_2103_10723.diagBottleneckDist_finiteDiagram_eq_zero_of_compatibleWith`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10723

/-! ### Ordered boundary matrix over ZMod 2 and column reduction -/

section BoundaryMatrix

variable {V : Type*}

/-- The total boundary matrix over `ZMod 2` of a finite simplicial complex `(K, hK)` ordered by
`ord : SimplexOrdering K hK`. -/
noncomputable def orderedBoundaryMatrix {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Matrix (Fin (Nat.card K.faces)) (Fin (Nat.card K.faces)) (ZMod 2) :=
  Matrix.of fun i j ↦
    if h : (ord.toEquiv j).1.card = (ord.toEquiv i).1.card + 1 then
      let k := (ord.toEquiv i).1.card - 1
      have hki : (ord.toEquiv i).1.card = k + 1 :=
        (Nat.sub_add_cancel
          (Finset.card_pos.mpr (K.isRelLowerSet_faces (ord.toEquiv i).2).1)).symm
      have hkj : (ord.toEquiv j).1.card = (k + 1) + 1 := by omega
      K.zmodTwoBoundaryCell
        ⟨(ord.toEquiv j).1, (ord.toEquiv j).2, hkj⟩
        ⟨(ord.toEquiv i).1, (ord.toEquiv i).2, hki⟩
    else 0

/-- `orderedBoundaryMatrix ord` is strictly upper-triangular. -/
theorem orderedBoundaryMatrix_strictlyUpperTriangular {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK)
    (i j : Fin (Nat.card K.faces)) (hij : orderedBoundaryMatrix ord i j ≠ 0) :
    i < j := by
  rw [orderedBoundaryMatrix, Matrix.of_apply] at hij
  split_ifs at hij with hcard
  · have hsub : (ord.toEquiv i).1 ⊆ (ord.toEquiv j).1 := by
      by_contra hnot
      exact hij (K.zmodTwoBoundaryCell_apply_of_not_subset hnot)
    have hne : (ord.toEquiv i).1 ≠ (ord.toEquiv j).1 := by
      intro heq
      have : (ord.toEquiv i).1.card = (ord.toEquiv j).1.card := congrArg Finset.card heq
      omega
    exact ord.face_lt (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  · exact False.elim (hij rfl)

private lemma zmodTwoBoundaryCell_congr {K : PreAbstractSimplicialComplex V}
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (σ₁ : K.Simplex (k₁ + 1)) (σ₂ : K.Simplex (k₂ + 1))
    (τ₁ : K.Simplex k₁) (τ₂ : K.Simplex k₂)
    (hσ : σ₁.1 = σ₂.1) (hτ : τ₁.1 = τ₂.1) :
    K.zmodTwoBoundaryCell σ₁ τ₁ = K.zmodTwoBoundaryCell σ₂ τ₂ := by
  subst hk
  have hσ' : σ₁ = σ₂ := Subtype.ext hσ
  have hτ' : τ₁ = τ₂ := Subtype.ext hτ
  subst hσ' hτ'
  rfl

/-- `orderedBoundaryMatrix ord` satisfies `D * D = 0`. -/
theorem orderedBoundaryMatrix_sq {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    orderedBoundaryMatrix ord * orderedBoundaryMatrix ord = 0 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  set k : ℕ := (ord.toEquiv i).1.card - 1
  have hki : (ord.toEquiv i).1.card = k + 1 :=
    (Nat.sub_add_cancel
      (Finset.card_pos.mpr (K.isRelLowerSet_faces (ord.toEquiv i).2).1)).symm
  by_cases hj : (ord.toEquiv j).1.card = ((k + 1) + 1) + 1
  · let σ : K.Simplex ((k + 1) + 1) := ⟨(ord.toEquiv j).1, (ord.toEquiv j).2, hj⟩
    let ρ : K.Simplex k := ⟨(ord.toEquiv i).1, (ord.toEquiv i).2, hki⟩
    have hnil :
        ((K.zmodTwoBoundary k).comp (K.zmodTwoBoundary (k + 1))) (Finsupp.single σ 1) ρ = 0 := by
      rw [K.zmodTwoBoundary_comp_zmodTwoBoundary k]
      rfl
    have hexpand :
        ((K.zmodTwoBoundary k).comp (K.zmodTwoBoundary (k + 1))) (Finsupp.single σ 1) ρ =
          ∑ τ ∈ (K.zmodTwoBoundaryCell σ).support,
            K.zmodTwoBoundaryCell σ τ * K.zmodTwoBoundaryCell τ ρ := by
      simp only [LinearMap.coe_comp, Function.comp_apply,
        PreAbstractSimplicialComplex.zmodTwoBoundary_def, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      simp [Finsupp.support_single]
    rw [hexpand] at hnil
    have := K.finite_simplex_of_finite hK (k + 1)
    let _ : Fintype (K.Simplex (k + 1)) := Fintype.ofFinite _
    have hsum_all :
        ∑ τ : K.Simplex (k + 1), K.zmodTwoBoundaryCell σ τ * K.zmodTwoBoundaryCell τ ρ = 0 := by
      rw [← hnil]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
    rw [← hsum_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (Nat.card K.faces) ↦ (ord.toEquiv m).1.card = (k + 1) + 1)]
    have hzero_other :
        ∑ m ∈ Finset.univ.filter (fun m : Fin (Nat.card K.faces) ↦
          ¬ (ord.toEquiv m).1.card = (k + 1) + 1),
            orderedBoundaryMatrix ord i m * orderedBoundaryMatrix ord m j = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : ¬ (ord.toEquiv m).1.card = (k + 1) + 1 := (Finset.mem_filter.mp hm).2
      have hne' : ¬ (ord.toEquiv m).1.card = (ord.toEquiv i).1.card + 1 := by omega
      have him : orderedBoundaryMatrix ord i m = 0 := by
        rw [orderedBoundaryMatrix, Matrix.of_apply, dite_eq_right]
        exact hne'
      rw [him, zero_mul]
    rw [hzero_other, add_zero]
    refine Finset.sum_bij
      (fun (m : Fin (Nat.card K.faces))
        (hm : m ∈ Finset.univ.filter fun m ↦ (ord.toEquiv m).1.card = (k + 1) + 1) ↦
          (⟨(ord.toEquiv m).1, (ord.toEquiv m).2, (Finset.mem_filter.mp hm).2⟩ :
            K.Simplex (k + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m₁ _ m₂ _ heq ↦
        ord.toEquiv.injective (Subtype.ext (congrArg (Subtype.val : K.Simplex (k + 1) → _) heq)))
      (fun τ _ ↦ ⟨ord.toEquiv.symm ⟨τ.1, τ.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ord.toEquiv.apply_symm_apply]
          exact τ.2.2⟩,
        Subtype.ext (by
          dsimp only
          rw [ord.toEquiv.apply_symm_apply])⟩)
      (fun m hm ↦ ?_)
    have hmc : (ord.toEquiv m).1.card = (k + 1) + 1 := (Finset.mem_filter.mp hm).2
    have him_cond : (ord.toEquiv m).1.card = (ord.toEquiv i).1.card + 1 := by omega
    have h1 :
        orderedBoundaryMatrix ord i m =
          K.zmodTwoBoundaryCell ⟨(ord.toEquiv m).1, (ord.toEquiv m).2, hmc⟩ ρ := by
      rw [orderedBoundaryMatrix, Matrix.of_apply, dite_eq_left him_cond]
    have h2 :
        orderedBoundaryMatrix ord m j =
          K.zmodTwoBoundaryCell σ ⟨(ord.toEquiv m).1, (ord.toEquiv m).2, hmc⟩ := by
      have hj' : (ord.toEquiv j).1.card = (ord.toEquiv m).1.card + 1 := by omega
      rw [orderedBoundaryMatrix, Matrix.of_apply, dite_eq_left hj']
      exact zmodTwoBoundaryCell_congr (by omega) _ σ _ _ rfl rfl
    rw [h1, h2, mul_comm]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : (ord.toEquiv m).1.card = (k + 1) + 1
    · have hj' : ¬ (ord.toEquiv j).1.card = (ord.toEquiv m).1.card + 1 := by omega
      have hmj : orderedBoundaryMatrix ord m j = 0 := by
        rw [orderedBoundaryMatrix, Matrix.of_apply, dite_eq_right]
        exact hj'
      rw [hmj, mul_zero]
    · have hm' : ¬ (ord.toEquiv m).1.card = (ord.toEquiv i).1.card + 1 := by omega
      have him : orderedBoundaryMatrix ord i m = 0 := by
        rw [orderedBoundaryMatrix, Matrix.of_apply, dite_eq_right]
        exact hm'
      rw [him, zero_mul]

/-- Left-to-right column reduction `reduceMatrix (orderedBoundaryMatrix ord)`. -/
noncomputable def reducedBoundaryMatrix {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Matrix (Fin (Nat.card K.faces)) (Fin (Nat.card K.faces)) (ZMod 2) :=
  AlgebraicTopology.reduceMatrix (orderedBoundaryMatrix ord)

/-- The $\mathbb{Z}/2\mathbb{Z}$-rank of the boundary operator of `(K, hK)`, invariant under the
choice of simplex ordering. -/
noncomputable def boundaryRank (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) : ℕ :=
  (orderedBoundaryMatrix (canonicalOrdering K hK (fun _ ↦ 0) (K.isFaceMonotone_const 0))).rank

private lemma rank_submatrix_equiv {N : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin N) (Fin N) K) (e : Fin N ≃ Fin N) :
    (M.submatrix e e).rank = M.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let φ : (Fin N → K) ≃ₗ[K] (Fin N → K) :=
    { toFun := fun v i ↦ v (e i)
      invFun := fun v i ↦ v (e.symm i)
      left_inv := fun v ↦ funext fun i ↦ congrArg v (e.apply_symm_apply i)
      right_inv := fun v ↦ funext fun i ↦ congrArg v (e.symm_apply_apply i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hspan :
      Submodule.map φ.toLinearMap (Submodule.span K (Set.range M.col)) =
        Submodule.span K (Set.range (M.submatrix e e).col) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range, φ]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨e.symm j, funext fun i ↦ ?_⟩
      simp [Matrix.col_apply]
    · rintro ⟨j, rfl⟩
      refine ⟨M.col (e j), ⟨e j, rfl⟩, funext fun i ↦ ?_⟩
      simp [Matrix.col_apply]
  rw [← hspan, LinearEquiv.finrank_map_eq]

/-- Every `SimplexOrdering` of `(K, hK)` yields an ordered boundary matrix of rank
`boundaryRank K hK`. -/
theorem rank_orderedBoundaryMatrix_eq {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    (orderedBoundaryMatrix ord).rank = boundaryRank K hK := by
  let ord₀ := canonicalOrdering K hK (fun _ ↦ 0) (K.isFaceMonotone_const 0)
  let e : Fin (Nat.card K.faces) ≃ Fin (Nat.card K.faces) := ord.toEquiv.trans ord₀.toEquiv.symm
  have hi_val : ∀ i : Fin (Nat.card K.faces),
      (ord₀.toEquiv (e i)).1 = (ord.toEquiv i).1 := fun i ↦
    congrArg Subtype.val (ord₀.toEquiv.apply_symm_apply (ord.toEquiv i))
  have hsub : orderedBoundaryMatrix ord = (orderedBoundaryMatrix ord₀).submatrix e e := by
    ext i j
    simp only [orderedBoundaryMatrix, Matrix.submatrix_apply, Matrix.of_apply, hi_val]
    split_ifs with h
    · exact zmodTwoBoundaryCell_congr (by have := congrArg Finset.card (hi_val i); omega)
        _ _ _ _ rfl rfl
    · rfl
  rw [hsub, rank_submatrix_equiv]
  rfl

end BoundaryMatrix

/-! ### Algorithmic persistence diagrams, pivot maps, and invariance facts -/

section Diagrams

variable {V : Type*}

/-- Finite persistence pivot pairs `(i, j)` in the reduced boundary matrix of `ord`, where `i` is
the low pivot of nonzero column `j` (`Fact (1)`). -/
abbrev FinitePivotPair {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) : Type _ :=
  {p : Fin (Nat.card K.faces) × Fin (Nat.card K.faces) //
    AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix ord).col p.2) = some p.1}

/-- Essential (unpaired) persistence classes `j` in the reduced boundary matrix of `ord`: zero
columns that do not appear as the low pivot of any column. -/
abbrev EssentialPivot {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) : Type _ :=
  {j : Fin (Nat.card K.faces) //
    (reducedBoundaryMatrix ord).col j = 0 ∧
      ∀ k : Fin (Nat.card K.faces),
        AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix ord).col k) ≠ some j}

/-- Total set of points in the algorithmic persistence diagram of `ord`: finite pivot pairs
together with essential (infinite-death) classes. -/
abbrev DiagramPoint {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) : Type _ :=
  FinitePivotPair ord ⊕ EssentialPivot ord

/-- Birth simplex `piv_b(p)` of a finite pivot pair `p`. -/
def pivBirth {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord : SimplexOrdering K hK} (p : FinitePivotPair ord) : K.faces :=
  ord.toEquiv p.1.1

/-- Death simplex `piv_d(p)` of a finite pivot pair `p`. -/
def pivDeath {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord : SimplexOrdering K hK} (p : FinitePivotPair ord) : K.faces :=
  ord.toEquiv p.1.2

/-- Birth-death pair `(b(p), d(p)) = (f(piv_b(p)), f(piv_d(p))) ∈ ℝ × ℝ` of a finite pivot pair. -/
def finiteDiagram {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) (f : Finset V → ℝ) (p : FinitePivotPair ord) : ℝ × ℝ :=
  (f (pivBirth p).1, f (pivDeath p).1)

/-- Coordinate-pair formula for `finiteDiagram ord f p`. -/
theorem finiteDiagram_apply {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) (f : Finset V → ℝ) (p : FinitePivotPair ord) :
    finiteDiagram ord f p = (f (pivBirth p).1, f (pivDeath p).1) :=
  rfl

/-- Full persistence diagram point `(b(p), d(p)) ∈ ℝ × WithTop ℝ` including essential classes
`(f(σ_j), ⊤)`. -/
def fullDiagram {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    (ord : SimplexOrdering K hK) (f : Finset V → ℝ) : DiagramPoint ord → ℝ × WithTop ℝ
  | Sum.inl p => (f (pivBirth p).1, (f (pivDeath p).1 : WithTop ℝ))
  | Sum.inr j => (f (ord.toEquiv j.1).1, ⊤)

/-- Every finite pivot pair `p` satisfies `i < j`, hence `b(p) ≤ d(p)` whenever `ord` is
compatible with `f`. -/
theorem isBirthDeathPair_finiteDiagram {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hcomp : ord.CompatibleWith f) (p : FinitePivotPair ord) :
    AlgebraicTopology.IsBirthDeathPair (finiteDiagram ord f p) := by
  have hlt : p.1.1 < p.1.2 :=
    AlgebraicTopology.lowPivot?_col_lt (orderedBoundaryMatrix ord)
      (orderedBoundaryMatrix_strictlyUpperTriangular ord) p.2
  exact hcomp.monotone (le_of_lt hlt)

/-- Exercise 1.1 (finite pairs): the number of finite persistence pairs equals `boundaryRank K hK`,
independent of the filtration ordering. -/
theorem card_finitePivotPair_eq_boundaryRank {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Fintype.card (FinitePivotPair ord) = boundaryRank K hK := by
  classical
  let R := reducedBoundaryMatrix ord
  have hbij :
      Fintype.card (FinitePivotPair ord) =
        Fintype.card {j : Fin (Nat.card K.faces) // R.col j ≠ 0} := by
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨p.1.2, fun h0 ↦ by
          have hp : AlgebraicTopology.lowPivot? (R.col p.1.2) = some p.1.1 := p.2
          rw [h0, AlgebraicTopology.lowPivot?_zero] at hp
          cases hp⟩
        invFun := fun j ↦
          let ex := AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero j.2
          ⟨(Classical.choose ex, j.1), Classical.choose_spec ex⟩
        left_inv := fun p ↦ by
          apply Subtype.ext
          dsimp only
          have hp : AlgebraicTopology.lowPivot? (R.col p.1.2) = some p.1.1 := p.2
          have hne : R.col p.1.2 ≠ 0 := fun h0 ↦ by
            rw [h0, AlgebraicTopology.lowPivot?_zero] at hp
            cases hp
          have hc :=
            Classical.choose_spec (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hne)
          have hopt :
              some p.1.1 =
                some (Classical.choose
                  (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hne)) :=
            hp.symm.trans hc
          exact Prod.ext (Option.some.inj hopt).symm rfl
        right_inv := fun j ↦ Subtype.ext rfl }
  rw [hbij]
  exact (AlgebraicTopology.card_nonzero_cols_eq_rank (orderedBoundaryMatrix ord)).trans
    (rank_orderedBoundaryMatrix_eq ord)

/-- Exercise 1.1 (essential classes): the number of unpaired essential classes equals
`Nat.card K.faces - 2 * boundaryRank K hK`, independent of the filtration ordering. -/
theorem card_essentialPivot_eq {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Fintype.card (EssentialPivot ord) = Nat.card K.faces - 2 * boundaryRank K hK := by
  classical
  let N := Nat.card K.faces
  let R := reducedBoundaryMatrix ord
  let ZeroCols := {j : Fin N // R.col j = 0}
  let PairedZero := {j : Fin N // R.col j = 0 ∧
    ∃ k : Fin N, AlgebraicTopology.lowPivot? (R.col k) = some j}
  have hsplit : Fintype.card ZeroCols =
      Fintype.card (EssentialPivot ord) + Fintype.card PairedZero := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun j ↦
          if h : ∀ k : Fin N, AlgebraicTopology.lowPivot? (R.col k) ≠ some j.1 then
            Sum.inl ⟨j.1, j.2, h⟩
          else
            Sum.inr ⟨j.1, j.2, not_forall_not.mp h⟩
        invFun := Sum.elim (fun j ↦ ⟨j.1, j.2.1⟩) (fun j ↦ ⟨j.1, j.2.1⟩)
        left_inv := fun j ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨j, hj0, hj⟩ | ⟨j, hj0, hj⟩)
          · dsimp only [Sum.elim_inl]
            rw [dite_eq_left hj]
          · dsimp only [Sum.elim_inr]
            have hnot : ¬ ∀ k : Fin N, AlgebraicTopology.lowPivot? (R.col k) ≠ some j :=
              not_forall_not.mpr hj
            rw [dite_eq_right hnot] }
  have hpaired : Fintype.card PairedZero = Fintype.card (FinitePivotPair ord) := by
    refine Fintype.card_congr
      { toFun := fun j ↦ ⟨(j.1, Classical.choose j.2.2), Classical.choose_spec j.2.2⟩
        invFun := fun p ↦
          ⟨p.1.1,
            AlgebraicTopology.col_eq_zero_of_lowPivot?_eq_some (orderedBoundaryMatrix ord)
              (orderedBoundaryMatrix_strictlyUpperTriangular ord)
              (orderedBoundaryMatrix_sq ord) p.2,
            ⟨p.1.2, p.2⟩⟩
        left_inv := fun j ↦ Subtype.ext rfl
        right_inv := fun p ↦ by
          apply Subtype.ext
          dsimp only
          have hp : AlgebraicTopology.lowPivot? (R.col p.1.2) = some p.1.1 := p.2
          have hc := Classical.choose_spec (⟨p.1.2, hp⟩ :
            ∃ k : Fin N, AlgebraicTopology.lowPivot? (R.col k) = some p.1.1)
          exact Prod.ext rfl (AlgebraicTopology.reduceMatrix_pivots_injective
            (orderedBoundaryMatrix ord) hc hp) }
  have htotal :
      Fintype.card {j : Fin N // R.col j ≠ 0} + Fintype.card ZeroCols = N := by
    rw [← Fintype.card_sum]
    refine (Fintype.card_congr
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun j ↦ if h0 : R.col j = 0 then Sum.inr ⟨j, h0⟩ else Sum.inl ⟨j, h0⟩
        left_inv := by
          rintro (⟨j, hj⟩ | ⟨j, hj⟩)
          · dsimp only [Sum.elim_inl]
            rw [dite_eq_right hj]
          · dsimp only [Sum.elim_inr]
            rw [dite_eq_left hj]
        right_inv := fun j ↦ by dsimp only; split_ifs <;> rfl }).trans (Fintype.card_fin N)
  have hnz : Fintype.card {j : Fin N // R.col j ≠ 0} = boundaryRank K hK :=
    (AlgebraicTopology.card_nonzero_cols_eq_rank (orderedBoundaryMatrix ord)).trans
      (rank_orderedBoundaryMatrix_eq ord)
  rw [card_finitePivotPair_eq_boundaryRank] at hpaired
  omega

/-- Exercise 1.1 (total diagram points): the total number of points in the algorithmic
persistence diagram equals `Nat.card K.faces - boundaryRank K hK`, independent of the filtration
function. -/
theorem card_diagramPoint_eq {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Fintype.card (DiagramPoint ord) = Nat.card K.faces - boundaryRank K hK := by
  classical
  have hle : 2 * boundaryRank K hK ≤ Nat.card K.faces := by
    have h1 := card_finitePivotPair_eq_boundaryRank ord
    have h2 : Fintype.card (FinitePivotPair ord) ≤
        Fintype.card (Fin (Nat.card K.faces)) :=
      Fintype.card_le_of_injective (fun p ↦ p.1.2) fun p₁ p₂ h ↦ by
        apply Subtype.ext
        dsimp only at h
        have hp1 := p₁.2
        rw [h, p₂.2] at hp1
        exact Prod.ext (Option.some.inj hp1).symm h
    have h3 :
        Fintype.card (FinitePivotPair ord) +
          Fintype.card {j : Fin (Nat.card K.faces) // (reducedBoundaryMatrix ord).col j = 0} =
          Nat.card K.faces := by
      rw [← Fintype.card_sum]
      refine (Fintype.card_congr
        { toFun := Sum.elim (fun p ↦ p.1.2) Subtype.val
          invFun := fun j ↦
            if h0 : (reducedBoundaryMatrix ord).col j = 0 then Sum.inr ⟨j, h0⟩
            else
              let ex := AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero h0
              Sum.inl ⟨(Classical.choose ex, j), Classical.choose_spec ex⟩
          left_inv := by
            rintro (p | ⟨j, hj⟩)
            · have hp : AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix ord).col p.1.2) =
                  some p.1.1 := p.2
              have hne : (reducedBoundaryMatrix ord).col p.1.2 ≠ 0 := fun h0 ↦ by
                rw [h0, AlgebraicTopology.lowPivot?_zero] at hp
                cases hp
              dsimp only [Sum.elim_inl]
              rw [dite_eq_right hne]
              congr 1
              apply Subtype.ext
              dsimp only
              have hc := Classical.choose_spec
                (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hne)
              have hopt :
                  some p.1.1 =
                    some (Classical.choose
                      (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hne)) :=
                hp.symm.trans hc
              exact Prod.ext (Option.some.inj hopt).symm rfl
            · dsimp only [Sum.elim_inr]
              rw [dite_eq_left hj]
          right_inv := fun j ↦ by dsimp only; split_ifs <;> rfl }).trans (Fintype.card_fin _)
    have h4 :
        Fintype.card (FinitePivotPair ord) ≤
          Fintype.card {j : Fin (Nat.card K.faces) // (reducedBoundaryMatrix ord).col j = 0} :=
      Fintype.card_le_of_injective
        (fun p ↦ ⟨p.1.1,
          AlgebraicTopology.col_eq_zero_of_lowPivot?_eq_some (orderedBoundaryMatrix ord)
            (orderedBoundaryMatrix_strictlyUpperTriangular ord)
            (orderedBoundaryMatrix_sq ord) p.2⟩)
        (fun p₁ p₂ h ↦ by
          apply Subtype.ext
          have hi : p₁.1.1 = p₂.1.1 := congrArg Subtype.val h
          have hp1 := p₁.2
          rw [hi] at hp1
          exact Prod.ext hi (AlgebraicTopology.reduceMatrix_pivots_injective
            (orderedBoundaryMatrix ord) hp1 p₂.2))
    omega
  rw [Fintype.card_sum, card_finitePivotPair_eq_boundaryRank, card_essentialPivot_eq]
  omega

/-- Canonical index equivalence `Fin (boundaryRank K hK) ≃ FinitePivotPair ord` (Fact (1) +
Exercise 1.1). -/
noncomputable def finitePivotPairIndexEquiv {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Fin (boundaryRank K hK) ≃ FinitePivotPair ord := by
  classical
  exact (Fintype.equivFinOfCardEq (card_finitePivotPair_eq_boundaryRank ord)).symm

/-- Canonical index equivalence `Fin (Nat.card K.faces - boundaryRank K hK) ≃ DiagramPoint ord`. -/
noncomputable def diagramPointIndexEquiv {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Fin (Nat.card K.faces - boundaryRank K hK) ≃ DiagramPoint ord := by
  classical
  exact (Fintype.equivFinOfCardEq (card_diagramPoint_eq ord)).symm

end Diagrams

/-! ### Fact (3): invariance under tie-breaking extensions of a partial order -/

section PartialOrderInvariance

variable {V : Type*}

private noncomputable def prefixCount (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (f : Finset V → ℝ) (α : ℝ) : ℕ := by
  classical
  exact ((hK.toFinset).filter fun σ ↦ f σ ≤ α).card

private lemma le_iff_lt_prefixCount {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hcomp : ord.CompatibleWith f) (α : ℝ) (i : Fin (Nat.card K.faces)) :
    f (ord.toEquiv i).1 ≤ α ↔ i.1 < prefixCount K hK f α := by
  classical
  let S : Finset (Fin (Nat.card K.faces)) :=
    Finset.univ.filter fun j ↦ f (ord.toEquiv j).1 ≤ α
  have hS_card : S.card = prefixCount K hK f α := by
    rw [prefixCount]
    refine Finset.card_bij (fun j _ ↦ (ord.toEquiv j).1)
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨hK.mem_toFinset.mpr (ord.toEquiv j).2, (Finset.mem_filter.mp hj).2⟩)
      (fun j₁ _ j₂ _ heq ↦ ord.toEquiv.injective (Subtype.ext heq))
      (fun σ hσ ↦ ⟨ord.toEquiv.symm ⟨σ, hK.mem_toFinset.mp (Finset.mem_filter.mp hσ).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply]
          exact (Finset.mem_filter.mp hσ).2⟩,
        congrArg Subtype.val (ord.toEquiv.apply_symm_apply _)⟩)
  rw [← hS_card]
  have hdown : ∀ {a b : Fin (Nat.card K.faces)}, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ _, (hcomp.monotone hab).trans hb.2⟩
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := fun a ha ↦
      hdown (Finset.mem_Iic.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.Iio i := by
      intro a ha
      rw [Finset.mem_Iio]
      by_contra hia
      exact hnot ((hcomp.monotone (le_of_not_gt hia)).trans (Finset.mem_filter.mp ha).2)
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

private noncomputable def persistentBettiCount {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) (f : Finset V → ℝ) (α β : ℝ) : ℕ := by
  classical
  let N := Nat.card K.faces
  let R := reducedBoundaryMatrix ord
  exact
    Fintype.card {i : Fin N // f (ord.toEquiv i).1 ≤ α ∧ R.col i = 0 ∧
      ∀ j : Fin N, AlgebraicTopology.lowPivot? (R.col j) ≠ some i} +
    Fintype.card {j : Fin N // β < f (ord.toEquiv j).1 ∧
      ∃ i : Fin N, f (ord.toEquiv i).1 ≤ α ∧ AlgebraicTopology.lowPivot? (R.col j) = some i}

private lemma persistentBettiCount_eq_finrank_diff {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) {f : Finset V → ℝ}
    (hcomp : ord.CompatibleWith f) {α β : ℝ} (hαβ : α ≤ β) :
    persistentBettiCount ord f α β =
      Module.finrank (ZMod 2)
        ↥(LinearMap.ker (orderedBoundaryMatrix ord).mulVecLin ⊓
          AlgebraicTopology.prefixSpan (Nat.card K.faces) (ZMod 2) (prefixCount K hK f α)) -
      Module.finrank (ZMod 2)
        ↥(Submodule.span (ZMod 2)
            (Set.range fun j : {j : Fin (Nat.card K.faces) // j.1 < prefixCount K hK f β} ↦
              (orderedBoundaryMatrix ord).col j.1) ⊓
          AlgebraicTopology.prefixSpan (Nat.card K.faces) (ZMod 2) (prefixCount K hK f α)) := by
  classical
  let p := prefixCount K hK f α
  let q := prefixCount K hK f β
  have hpq : p ≤ q := by
    refine Finset.card_le_card fun σ hσ ↦ ?_
    simp only [Finset.mem_filter] at hσ ⊢
    exact ⟨hσ.1, hσ.2.trans hαβ⟩
  have hpf := AlgebraicTopology.pairing_formula_prefix (orderedBoundaryMatrix ord)
    (orderedBoundaryMatrix_strictlyUpperTriangular ord) (orderedBoundaryMatrix_sq ord) hpq
  rw [hpf, persistentBettiCount]
  congr 1
  · refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (le_iff_lt_prefixCount hcomp α x.1).mp x.2.1, x.2.2⟩
        invFun := fun x ↦ ⟨x.1, (le_iff_lt_prefixCount hcomp α x.1).mpr x.2.1, x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · refine Fintype.card_congr
      { toFun := fun y ↦
          ⟨y.1, by
            by_contra hlt
            exact not_lt_of_ge ((le_iff_lt_prefixCount hcomp β y.1).mpr (lt_of_not_ge hlt)) y.2.1,
            let ⟨i, hiα, hpiv⟩ := y.2.2
            ⟨i, (le_iff_lt_prefixCount hcomp α i).mp hiα, hpiv⟩⟩
        invFun := fun y ↦
          ⟨y.1, by
            by_contra hle
            exact not_lt_of_ge y.2.1 ((le_iff_lt_prefixCount hcomp β y.1).mp (le_of_not_gt hle)),
            let ⟨i, hip, hpiv⟩ := y.2.2
            ⟨i, (le_iff_lt_prefixCount hcomp α i).mpr hip, hpiv⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

private lemma persistentBettiCount_invariant {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) {α β : ℝ} (hαβ : α ≤ β) :
    persistentBettiCount ord₁ f α β = persistentBettiCount ord₂ f α β := by
  classical
  rw [persistentBettiCount_eq_finrank_diff ord₁ hc₁ hαβ,
    persistentBettiCount_eq_finrank_diff ord₂ hc₂ hαβ]
  let e : Fin (Nat.card K.faces) ≃ Fin (Nat.card K.faces) :=
    ord₁.toEquiv.trans ord₂.toEquiv.symm
  let φ : (Fin (Nat.card K.faces) → ZMod 2) ≃ₗ[ZMod 2] (Fin (Nat.card K.faces) → ZMod 2) :=
    { toFun := fun v i ↦ v (e.symm i)
      invFun := fun w i ↦ w (e i)
      left_inv := fun v ↦ funext fun i ↦ congrArg v (e.symm_apply_apply i)
      right_inv := fun w ↦ funext fun i ↦ congrArg w (e.apply_symm_apply i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he_val : ∀ i : Fin (Nat.card K.faces),
      (ord₂.toEquiv (e i)).1 = (ord₁.toEquiv i).1 := fun i ↦
    congrArg Subtype.val (ord₂.toEquiv.apply_symm_apply (ord₁.toEquiv i))
  have he_symm_val : ∀ j : Fin (Nat.card K.faces),
      (ord₁.toEquiv (e.symm j)).1 = (ord₂.toEquiv j).1 := fun j ↦
    congrArg Subtype.val (ord₁.toEquiv.apply_symm_apply (ord₂.toEquiv j))
  have hsub : orderedBoundaryMatrix ord₁ = (orderedBoundaryMatrix ord₂).submatrix e e := by
    ext i j
    simp only [orderedBoundaryMatrix, Matrix.submatrix_apply, Matrix.of_apply, he_val]
    split_ifs with h
    · exact zmodTwoBoundaryCell_congr (by have := congrArg Finset.card (he_val i); omega)
        _ _ _ _ rfl rfl
    · rfl
  have hpref :
      Submodule.map φ.toLinearMap
        (AlgebraicTopology.prefixSpan (Nat.card K.faces) (ZMod 2) (prefixCount K hK f α)) =
        AlgebraicTopology.prefixSpan (Nat.card K.faces) (ZMod 2) (prefixCount K hK f α) := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe,
      AlgebraicTopology.mem_prefixSpan_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ j hj
      have hnot_le : ¬ f (ord₂.toEquiv j).1 ≤ α := by
        rw [le_iff_lt_prefixCount hc₂ α j]
        omega
      have hnot_le₁ : ¬ f (ord₁.toEquiv (e.symm j)).1 ≤ α := by
        rwa [he_symm_val]
      have hge₁ : prefixCount K hK f α ≤ (e.symm j).1 := by
        by_contra hlt
        exact hnot_le₁ ((le_iff_lt_prefixCount hc₁ α (e.symm j)).mpr (lt_of_not_ge hlt))
      exact hv (e.symm j) hge₁
    · intro hw
      refine ⟨φ.symm w, fun i hi ↦ ?_, φ.apply_symm_apply w⟩
      have hnot_le₁ : ¬ f (ord₁.toEquiv i).1 ≤ α := by
        rw [le_iff_lt_prefixCount hc₁ α i]
        omega
      have hnot_le₂ : ¬ f (ord₂.toEquiv (e i)).1 ≤ α := by
        rwa [he_val]
      have hge₂ : prefixCount K hK f α ≤ (e i).1 := by
        by_contra hlt
        exact hnot_le₂ ((le_iff_lt_prefixCount hc₂ α (e i)).mpr (lt_of_not_ge hlt))
      exact hw (e i) hge₂
  have hker :
      Submodule.map φ.toLinearMap (LinearMap.ker (orderedBoundaryMatrix ord₁).mulVecLin) =
        LinearMap.ker (orderedBoundaryMatrix ord₂).mulVecLin := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, hv, rfl⟩
      ext r
      have h0 : ((orderedBoundaryMatrix ord₁).mulVecLin v) (e.symm r) = 0 := by rw [hv]; rfl
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hsub, Matrix.submatrix_apply,
        Equiv.apply_symm_apply] at h0
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
      simp only [Pi.zero_apply, φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply]
      exact h0
    · intro hw
      refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
      ext r
      have h0 : ((orderedBoundaryMatrix ord₂).mulVecLin w) (e r) = 0 := by rw [hw]; rfl
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h0
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hsub]
      simp only [Matrix.submatrix_apply, Pi.zero_apply]
      change ∑ i, orderedBoundaryMatrix ord₂ (e r) (e i) * w (e i) = 0
      rw [Equiv.sum_comp e (fun x ↦ orderedBoundaryMatrix ord₂ (e r) x * w x)]
      exact h0
  have hspan :
      Submodule.map φ.toLinearMap
        (Submodule.span (ZMod 2)
          (Set.range fun j : {j : Fin (Nat.card K.faces) // j.1 < prefixCount K hK f β} ↦
            (orderedBoundaryMatrix ord₁).col j.1)) =
        Submodule.span (ZMod 2)
          (Set.range fun j : {j : Fin (Nat.card K.faces) // j.1 < prefixCount K hK f β} ↦
            (orderedBoundaryMatrix ord₂).col j.1) := by
    rw [Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_range, Subtype.exists, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      have hjb : f (ord₂.toEquiv (e j)).1 ≤ β := by
        rw [he_val]
        exact (le_iff_lt_prefixCount hc₁ β j).mpr hj
      refine ⟨e j, (le_iff_lt_prefixCount hc₂ β (e j)).mp hjb, ?_⟩
      ext r
      change (orderedBoundaryMatrix ord₂).col (e j) r =
        (orderedBoundaryMatrix ord₁).col j (e.symm r)
      rw [hsub]
      simp only [Matrix.col_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    · rintro ⟨j, hj, rfl⟩
      have hjb : f (ord₁.toEquiv (e.symm j)).1 ≤ β := by
        rw [he_symm_val]
        exact (le_iff_lt_prefixCount hc₂ β j).mpr hj
      refine ⟨(orderedBoundaryMatrix ord₁).col (e.symm j),
        ⟨e.symm j, (le_iff_lt_prefixCount hc₁ β (e.symm j)).mp hjb, rfl⟩, ?_⟩
      ext r
      change (orderedBoundaryMatrix ord₁).col (e.symm j) (e.symm r) =
        (orderedBoundaryMatrix ord₂).col j r
      rw [hsub]
      simp only [Matrix.col_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  congr 1
  · conv_rhs => rw [← hker, ← hpref, ← Submodule.map_inf _ φ.injective, LinearEquiv.finrank_map_eq]
  · conv_rhs => rw [← hspan, ← hpref, ← Submodule.map_inf _ φ.injective, LinearEquiv.finrank_map_eq]

private noncomputable def finitePairLeGtCount {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) (f : Finset V → ℝ) (α β : ℝ) : ℕ := by
  classical
  exact Fintype.card {p : FinitePivotPair ord //
    f (pivBirth p).1 ≤ α ∧ β < f (pivDeath p).1}

private lemma finitePairLeGtCount_invariant {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) {α β : ℝ} (hαβ : α ≤ β) :
    finitePairLeGtCount ord₁ f α β = finitePairLeGtCount ord₂ f α β := by
  classical
  have heq_pair : ∀ (ord : SimplexOrdering K hK) (β' : ℝ),
      Fintype.card {j : Fin (Nat.card K.faces) // β' < f (ord.toEquiv j).1 ∧
        ∃ i : Fin (Nat.card K.faces), f (ord.toEquiv i).1 ≤ α ∧
          AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix ord).col j) = some i} =
        finitePairLeGtCount ord f α β' := by
    intro ord β'
    refine Fintype.card_congr
      { toFun := fun y ↦
          ⟨⟨(Classical.choose y.2.2, y.1), (Classical.choose_spec y.2.2).2⟩,
            (Classical.choose_spec y.2.2).1, y.2.1⟩
        invFun := fun p ↦ ⟨p.1.1.2, p.2.2, ⟨p.1.1.1, p.2.1, p.1.2⟩⟩
        left_inv := fun y ↦ Subtype.ext rfl
        right_inv := fun p ↦ by
          apply Subtype.ext
          apply Subtype.ext
          dsimp only
          have hp := p.1.2
          have hc := (Classical.choose_spec (⟨p.1.1.1, p.2.1, hp⟩ :
            ∃ i, f (ord.toEquiv i).1 ≤ α ∧
              AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix ord).col p.1.1.2) = some i)).2
          have hopt :
              some p.1.1.1 =
                some (Classical.choose (⟨p.1.1.1, p.2.1, hp⟩ :
                  ∃ i, f (ord.toEquiv i).1 ≤ α ∧
                    AlgebraicTopology.lowPivot?
                      ((reducedBoundaryMatrix ord).col p.1.1.2) = some i)) :=
            hp.symm.trans hc
          exact Prod.ext (Option.some.inj hopt).symm rfl }
  have h1 := persistentBettiCount_invariant hc₁ hc₂ hαβ
  rw [persistentBettiCount, persistentBettiCount, heq_pair ord₁ β, heq_pair ord₂ β] at h1
  let B : ℝ := (insert β (hK.toFinset.image f)).max' (Finset.insert_nonempty β _) + 1
  have hB_gt : ∀ i : Fin (Nat.card K.faces), f (ord₁.toEquiv i).1 ≤ B := by
    intro i
    have hm : f (ord₁.toEquiv i).1 ∈ insert β (hK.toFinset.image f) :=
      Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (hK.mem_toFinset.mpr (ord₁.toEquiv i).2))
    exact (Finset.le_max' _ _ hm).trans (by linarith)
  have hB_gt₂ : ∀ i : Fin (Nat.card K.faces), f (ord₂.toEquiv i).1 ≤ B := by
    intro i
    have hm : f (ord₂.toEquiv i).1 ∈ insert β (hK.toFinset.image f) :=
      Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (hK.mem_toFinset.mpr (ord₂.toEquiv i).2))
    exact (Finset.le_max' _ _ hm).trans (by linarith)
  have hαB : α ≤ B :=
    hαβ.trans ((Finset.le_max' _ _ (Finset.mem_insert_self β _)).trans (by linarith))
  have h2 := persistentBettiCount_invariant hc₁ hc₂ hαB
  rw [persistentBettiCount, persistentBettiCount, heq_pair ord₁ B, heq_pair ord₂ B] at h2
  have hz1 : finitePairLeGtCount ord₁ f α B = 0 := by
    rw [finitePairLeGtCount, Fintype.card_eq_zero_iff]
    refine ⟨fun p ↦ not_lt_of_ge (hB_gt p.1.1.2) p.2.2⟩
  have hz2 : finitePairLeGtCount ord₂ f α B = 0 := by
    rw [finitePairLeGtCount, Fintype.card_eq_zero_iff]
    refine ⟨fun p ↦ not_lt_of_ge (hB_gt₂ p.1.1.2) p.2.2⟩
  rw [hz1, hz2] at h2
  omega

private lemma exists_strict_lower_gap {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (b : ℝ) :
    ∃ b' < b, ∀ σ ∈ K, ¬ (b' < f σ ∧ f σ ≤ b ∧ f σ ≠ b) := by
  classical
  let vals : Finset ℝ := hK.toFinset.image f
  let belowB := vals.filter fun x ↦ x < b
  refine ⟨if hb : belowB.Nonempty then (belowB.max' hb + b) / 2 else b - 1, ?_, ?_⟩
  · split_ifs with hb
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem belowB hb)).2
      linarith
    · linarith
  · intro σ hσ ⟨hgt, hle, hne⟩
    have hlt : f σ < b := lt_of_le_of_ne hle hne
    have hmem : f σ ∈ belowB :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (hK.mem_toFinset.mpr hσ), hlt⟩
    have hne_set : belowB.Nonempty := ⟨f σ, hmem⟩
    have hmax := Finset.le_max' belowB (f σ) hmem
    rw [dite_eq_left hne_set] at hgt
    linarith

/-- Fact (3) (off-diagonal multiplicity invariance): for any `b < d`, the multiplicity of `(b, d)`
in `finiteDiagram ord f` is independent of which compatible total ordering `ord` extends `f`. -/
theorem offDiag_multiplicity_invariant {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) {b d : ℝ} (hbd : b < d) :
    Fintype.card {p : FinitePivotPair ord₁ // finiteDiagram ord₁ f p = (b, d)} =
      Fintype.card {p : FinitePivotPair ord₂ // finiteDiagram ord₂ f p = (b, d)} := by
  classical
  obtain ⟨b', hb'_lt, hno_b⟩ := exists_strict_lower_gap hK f b
  let vals : Finset ℝ := hK.toFinset.image f
  let belowD := vals.filter fun x ↦ x < d
  let d' : ℝ := if hd : belowD.Nonempty then max b ((belowD.max' hd + d) / 2) else max b (d - 1)
  have hb_le_d' : b ≤ d' := by
    dsimp only [d']
    split_ifs <;> exact le_max_left _ _
  have hd'_lt : d' < d := by
    dsimp only [d']
    split_ifs with hd
    · have hm := (Finset.mem_filter.mp (Finset.max'_mem belowD hd)).2
      exact max_lt hbd (by linarith)
    · exact max_lt hbd (by linarith)
  have hno_d : ∀ σ ∈ K, ¬ (d' < f σ ∧ f σ ≤ d ∧ f σ ≠ d) := by
    intro σ hσ ⟨hgt, hle, hne⟩
    have hlt : f σ < d := lt_of_le_of_ne hle hne
    have hmem : f σ ∈ belowD :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (hK.mem_toFinset.mpr hσ), hlt⟩
    have hne_set : belowD.Nonempty := ⟨f σ, hmem⟩
    have hmax := Finset.le_max' belowD (f σ) hmem
    dsimp only [d'] at hgt
    rw [dite_eq_left hne_set] at hgt
    have := (le_max_right _ _).trans_lt hgt
    linarith
  have hdecomp : ∀ (ord : SimplexOrdering K hK),
      finitePairLeGtCount ord f b d' + finitePairLeGtCount ord f b' d =
        finitePairLeGtCount ord f b' d' + finitePairLeGtCount ord f b d +
          Fintype.card {p : FinitePivotPair ord // finiteDiagram ord f p = (b, d)} := by
    intro ord
    rw [finitePairLeGtCount, finitePairLeGtCount, finitePairLeGtCount, finitePairLeGtCount]
    have h1 :
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b ∧ d' < f (pivDeath p).1} =
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ d' < f (pivDeath p).1} +
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 = b ∧ d' < f (pivDeath p).1} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hb_eq : f (pivBirth p.1).1 = b then Sum.inr ⟨p.1, hb_eq, p.2.2⟩
            else Sum.inl ⟨p.1, by
              by_contra hnot
              exact hno_b (pivBirth p.1).1 (pivBirth p.1).2
                ⟨lt_of_not_ge hnot, p.2.1, hb_eq⟩,
              p.2.2⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, p.2.1.trans (le_of_lt hb'_lt), p.2.2⟩)
            (fun p ↦ ⟨p.1, le_of_eq p.2.1, p.2.2⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp1, hp2⟩ | ⟨p, hp1, hp2⟩)
            · have hne : f (pivBirth p).1 ≠ b := ne_of_lt (lt_of_le_of_lt hp1 hb'_lt)
              simp [hne]
            · simp [hp1] }
    have h2 :
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 = b ∧ d' < f (pivDeath p).1} =
          Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 = b ∧ d < f (pivDeath p).1} +
            Fintype.card {p : FinitePivotPair ord // finiteDiagram ord f p = (b, d)} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hd_eq : f (pivDeath p.1).1 = d then
              Sum.inr ⟨p.1, Prod.ext p.2.1 hd_eq⟩
            else
              Sum.inl ⟨p.1, p.2.1, by
                by_contra hnot
                exact hno_d (pivDeath p.1).1 (pivDeath p.1).2 ⟨p.2.2, le_of_not_gt hnot, hd_eq⟩⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, p.2.1, hd'_lt.trans p.2.2⟩)
            (fun p ↦ ⟨p.1, congrArg Prod.fst p.2, by
              have hd_eq : f (pivDeath p.1).1 = d := congrArg Prod.snd p.2
              rw [hd_eq]
              exact hd'_lt⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp1, hp2⟩ | ⟨p, hp⟩)
            · have hne : f (pivDeath p).1 ≠ d := ne_of_gt hp2
              simp [hne]
            · have hd_eq : f (pivDeath p).1 = d := congrArg Prod.snd hp
              simp [hd_eq] }
    have h3 :
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b ∧ d < f (pivDeath p).1} =
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ d < f (pivDeath p).1} +
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 = b ∧ d < f (pivDeath p).1} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hb_eq : f (pivBirth p.1).1 = b then Sum.inr ⟨p.1, hb_eq, p.2.2⟩
            else Sum.inl ⟨p.1, by
              by_contra hnot
              exact hno_b (pivBirth p.1).1 (pivBirth p.1).2
                ⟨lt_of_not_ge hnot, p.2.1, hb_eq⟩,
              p.2.2⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, p.2.1.trans (le_of_lt hb'_lt), p.2.2⟩)
            (fun p ↦ ⟨p.1, le_of_eq p.2.1, p.2.2⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp1, hp2⟩ | ⟨p, hp1, hp2⟩)
            · have hne : f (pivBirth p).1 ≠ b := ne_of_lt (lt_of_le_of_lt hp1 hb'_lt)
              simp [hne]
            · simp [hp1] }
    omega
  have hc_bd' := finitePairLeGtCount_invariant hc₁ hc₂ hb_le_d'
  have hc_b'd := finitePairLeGtCount_invariant hc₁ hc₂ (hb'_lt.le.trans (hb_le_d'.trans hd'_lt.le))
  have hc_b'd' := finitePairLeGtCount_invariant hc₁ hc₂ (hb'_lt.le.trans hb_le_d')
  have hc_bd := finitePairLeGtCount_invariant hc₁ hc₂ hbd.le
  have hd1 := hdecomp ord₁
  have hd2 := hdecomp ord₂
  omega

/-- Fact (3) (essential class multiplicity invariance): for every birth value `b : ℝ`, the
number of essential persistence classes with birth `b` is independent of the compatible total
ordering `ord`. -/
theorem essentialDiagram_multiplicity_invariant {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) (b : ℝ) :
    Fintype.card {j : EssentialPivot ord₁ // f (ord₁.toEquiv j.1).1 = b} =
      Fintype.card {j : EssentialPivot ord₂ // f (ord₂.toEquiv j.1).1 = b} := by
  classical
  obtain ⟨b', hb'_lt, hno_b⟩ := exists_strict_lower_gap hK f b
  let vals : Finset ℝ := hK.toFinset.image f
  let B : ℝ := (insert b vals).max' (Finset.insert_nonempty b _) + 1
  have hb_le_B : b ≤ B :=
    (Finset.le_max' _ _ (Finset.mem_insert_self b _)).trans (by linarith)
  have hB_gt : ∀ σ ∈ K, f σ ≤ B := fun σ hσ ↦
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (hK.mem_toFinset.mpr hσ)))).trans (by linarith)
  have hess_count : ∀ (ord : SimplexOrdering K hK),
      persistentBettiCount ord f b B =
        persistentBettiCount ord f b' B +
          Fintype.card {j : EssentialPivot ord // f (ord.toEquiv j.1).1 = b} := by
    intro ord
    have hpb : ∀ α : ℝ, persistentBettiCount ord f α B =
        Fintype.card {j : EssentialPivot ord // f (ord.toEquiv j.1).1 ≤ α} := by
      intro α
      rw [persistentBettiCount]
      have hz :
          Fintype.card {j : Fin (Nat.card K.faces) // B < f (ord.toEquiv j).1 ∧
            ∃ i : Fin (Nat.card K.faces), f (ord.toEquiv i).1 ≤ α ∧
              AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix ord).col j) = some i} = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun y ↦ not_lt_of_ge (hB_gt _ (ord.toEquiv y.1).2) y.2.1⟩
      rw [hz, add_zero]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          invFun := fun j ↦ ⟨j.1.1, j.2, j.1.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [hpb b, hpb b', ← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun j ↦
          if hb_eq : f (ord.toEquiv j.1.1).1 = b then Sum.inr ⟨j.1, hb_eq⟩
          else Sum.inl ⟨j.1, by
            by_contra hnot
            exact hno_b (ord.toEquiv j.1.1).1 (ord.toEquiv j.1.1).2
              ⟨lt_of_not_ge hnot, j.2, hb_eq⟩⟩
        invFun := Sum.elim
          (fun j ↦ ⟨j.1, j.2.trans hb'_lt.le⟩)
          (fun j ↦ ⟨j.1, le_of_eq j.2⟩)
        left_inv := fun j ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨j, hj⟩ | ⟨j, hj⟩)
          · dsimp only [Sum.elim_inl]
            have hne : f (ord.toEquiv j.1).1 ≠ b := ne_of_lt (lt_of_le_of_lt hj hb'_lt)
            rw [dite_eq_right hne]
          · dsimp only [Sum.elim_inr]
            rw [dite_eq_left hj] }
  have hp1 := persistentBettiCount_invariant hc₁ hc₂ hb_le_B
  have hp2 := persistentBettiCount_invariant hc₁ hc₂ (hb'_lt.le.trans hb_le_B)
  have he1 := hess_count ord₁
  have he2 := hess_count ord₂
  omega

/-- Fact (3) (on-diagonal multiplicity invariance): for every `b : ℝ`, the number of zero-length
finite pivot pairs `(b, b)` is independent of the compatible total ordering `ord`. -/
theorem diag_multiplicity_invariant {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) (b : ℝ) :
    Fintype.card {p : FinitePivotPair ord₁ // finiteDiagram ord₁ f p = (b, b)} =
      Fintype.card {p : FinitePivotPair ord₂ // finiteDiagram ord₂ f p = (b, b)} := by
  classical
  obtain ⟨b', hb'_lt, hno_b⟩ := exists_strict_lower_gap hK f b
  have hlevel_split : ∀ (ord : SimplexOrdering K hK),
      Fintype.card {r : Fin (Nat.card K.faces) // f (ord.toEquiv r).1 = b} =
        Fintype.card {p : FinitePivotPair ord // f (pivDeath p).1 = b} +
          Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 = b} +
          Fintype.card {j : EssentialPivot ord // f (ord.toEquiv j.1).1 = b} := by
    intro ord
    let R := reducedBoundaryMatrix ord
    let N := Nat.card K.faces
    have h1 :
        Fintype.card {r : Fin N // f (ord.toEquiv r).1 = b} =
          Fintype.card {r : Fin N // f (ord.toEquiv r).1 = b ∧ R.col r ≠ 0} +
            Fintype.card {r : Fin N // f (ord.toEquiv r).1 = b ∧ R.col r = 0} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun r ↦
            if h0 : R.col r.1 = 0 then Sum.inr ⟨r.1, r.2, h0⟩ else Sum.inl ⟨r.1, r.2, h0⟩
          invFun := Sum.elim (fun r ↦ ⟨r.1, r.2.1⟩) (fun r ↦ ⟨r.1, r.2.1⟩)
          left_inv := fun r ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨r, hr, hne⟩ | ⟨r, hr, h0⟩)
            · dsimp only [Sum.elim_inl]
              rw [dite_eq_right hne]
            · dsimp only [Sum.elim_inr]
              rw [dite_eq_left h0] }
    have hdeath :
        Fintype.card {r : Fin N // f (ord.toEquiv r).1 = b ∧ R.col r ≠ 0} =
          Fintype.card {p : FinitePivotPair ord // f (pivDeath p).1 = b} := by
      refine Fintype.card_congr
        { toFun := fun r ↦
            let ex := AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero r.2.2
            ⟨⟨(Classical.choose ex, r.1), Classical.choose_spec ex⟩, r.2.1⟩
          invFun := fun p ↦ ⟨p.1.1.2, p.2, fun h0 ↦ by
            have hp : AlgebraicTopology.lowPivot? (R.col p.1.1.2) = some p.1.1.1 := p.1.2
            rw [h0, AlgebraicTopology.lowPivot?_zero] at hp
            cases hp⟩
          left_inv := fun r ↦ Subtype.ext rfl
          right_inv := fun p ↦ by
            apply Subtype.ext
            apply Subtype.ext
            dsimp only
            have hp : AlgebraicTopology.lowPivot? (R.col p.1.1.2) = some p.1.1.1 := p.1.2
            have hne : R.col p.1.1.2 ≠ 0 := fun h0 ↦ by
              rw [h0, AlgebraicTopology.lowPivot?_zero] at hp
              cases hp
            have hc :=
              Classical.choose_spec (AlgebraicTopology.exists_lowPivot?_eq_some_of_ne_zero hne)
            exact Prod.ext (Option.some.inj (hp.symm.trans hc)).symm rfl }
    have hzero_split :
        Fintype.card {r : Fin N // f (ord.toEquiv r).1 = b ∧ R.col r = 0} =
          Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 = b} +
            Fintype.card {j : EssentialPivot ord // f (ord.toEquiv j.1).1 = b} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun r ↦
            if h : ∀ k : Fin N, AlgebraicTopology.lowPivot? (R.col k) ≠ some r.1 then
              Sum.inr ⟨⟨r.1, r.2.2, h⟩, r.2.1⟩
            else
              let ex := not_forall_not.mp h
              Sum.inl ⟨⟨(r.1, Classical.choose ex), Classical.choose_spec ex⟩, r.2.1⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1.1.1, p.2,
              AlgebraicTopology.col_eq_zero_of_lowPivot?_eq_some (orderedBoundaryMatrix ord)
                (orderedBoundaryMatrix_strictlyUpperTriangular ord)
                (orderedBoundaryMatrix_sq ord) p.1.2⟩)
            (fun j ↦ ⟨j.1.1, j.2, j.1.2.1⟩)
          left_inv := fun r ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp_eq⟩ | ⟨j, hj_eq⟩)
            · dsimp only [Sum.elim_inl]
              have hex : ¬ ∀ k : Fin N, AlgebraicTopology.lowPivot? (R.col k) ≠ some p.1.1 :=
                not_forall_not.mpr ⟨p.1.2, p.2⟩
              rw [dite_eq_right hex]
              apply congrArg Sum.inl
              apply Subtype.ext
              apply Subtype.ext
              dsimp only
              have hc := Classical.choose_spec (not_forall_not.mp hex)
              exact Prod.ext rfl (AlgebraicTopology.reduceMatrix_pivots_injective
                (orderedBoundaryMatrix ord) hc p.2)
            · dsimp only [Sum.elim_inr]
              rw [dite_eq_left j.2.2] }
    dsimp only [N] at h1 hdeath hzero_split
    omega
  have hbirth_split : ∀ {ord : SimplexOrdering K hK}, ord.CompatibleWith f →
      finitePairLeGtCount ord f b b +
        Fintype.card {p : FinitePivotPair ord // finiteDiagram ord f p = (b, b)} =
      finitePairLeGtCount ord f b' b +
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 = b} := by
    intro ord hc
    rw [finitePairLeGtCount, finitePairLeGtCount]
    have hle_b :
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b ∧ b < f (pivDeath p).1} =
          Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ b < f (pivDeath p).1} +
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 = b ∧ b < f (pivDeath p).1} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hb_eq : f (pivBirth p.1).1 = b then Sum.inr ⟨p.1, hb_eq, p.2.2⟩
            else Sum.inl ⟨p.1, by
              by_contra hnot
              exact hno_b (pivBirth p.1).1 (pivBirth p.1).2
                ⟨lt_of_not_ge hnot, p.2.1, hb_eq⟩,
              p.2.2⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, p.2.1.trans hb'_lt.le, p.2.2⟩)
            (fun p ↦ ⟨p.1, le_of_eq p.2.1, p.2.2⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp1, hp2⟩ | ⟨p, hp1, hp2⟩)
            · have hne : f (pivBirth p).1 ≠ b := ne_of_lt (lt_of_le_of_lt hp1 hb'_lt)
              simp [hne]
            · simp [hp1] }
    have heq_b :
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 = b} =
          Fintype.card {p : FinitePivotPair ord // finiteDiagram ord f p = (b, b)} +
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 = b ∧ b < f (pivDeath p).1} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hd_eq : f (pivDeath p.1).1 = b then
              Sum.inl ⟨p.1, Prod.ext p.2 hd_eq⟩
            else
              Sum.inr ⟨p.1, p.2, lt_of_le_of_ne (by
                have hbd := isBirthDeathPair_finiteDiagram hc p.1
                rw [finiteDiagram_apply, p.2] at hbd
                exact hbd) (Ne.symm hd_eq)⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, congrArg Prod.fst p.2⟩)
            (fun p ↦ ⟨p.1, p.2.1⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp⟩ | ⟨p, hp1, hp2⟩)
            · have hd_eq : f (pivDeath p).1 = b := congrArg Prod.snd hp
              simp [hd_eq]
            · have hne : f (pivDeath p).1 ≠ b := ne_of_gt hp2
              simp [hne] }
    omega
  have hdeath_split : ∀ {ord : SimplexOrdering K hK}, ord.CompatibleWith f →
      finitePairLeGtCount ord f b' b' +
        Fintype.card {p : FinitePivotPair ord // finiteDiagram ord f p = (b, b)} =
      finitePairLeGtCount ord f b' b +
        Fintype.card {p : FinitePivotPair ord // f (pivDeath p).1 = b} := by
    intro ord hc
    rw [finitePairLeGtCount, finitePairLeGtCount]
    have hgt_b' :
        Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ b' < f (pivDeath p).1} =
          Fintype.card {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ b < f (pivDeath p).1} +
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ f (pivDeath p).1 = b} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hd_eq : f (pivDeath p.1).1 = b then Sum.inr ⟨p.1, p.2.1, hd_eq⟩
            else Sum.inl ⟨p.1, p.2.1, by
              by_contra hnot
              exact hno_b (pivDeath p.1).1 (pivDeath p.1).2 ⟨p.2.2, le_of_not_gt hnot, hd_eq⟩⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, p.2.1, hb'_lt.trans p.2.2⟩)
            (fun p ↦ ⟨p.1, p.2.1, p.2.2.symm ▸ hb'_lt⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp1, hp2⟩ | ⟨p, hp1, hp2⟩)
            · have hne : f (pivDeath p).1 ≠ b := ne_of_gt hp2
              simp [hne]
            · simp [hp2] }
    have heq_b :
        Fintype.card {p : FinitePivotPair ord // f (pivDeath p).1 = b} =
          Fintype.card {p : FinitePivotPair ord // finiteDiagram ord f p = (b, b)} +
          Fintype.card
            {p : FinitePivotPair ord // f (pivBirth p).1 ≤ b' ∧ f (pivDeath p).1 = b} := by
      rw [← Fintype.card_sum]
      refine Fintype.card_congr
        { toFun := fun p ↦
            if hb_eq : f (pivBirth p.1).1 = b then
              Sum.inl ⟨p.1, Prod.ext hb_eq p.2⟩
            else
              Sum.inr ⟨p.1, by
                by_contra hnot
                exact hno_b (pivBirth p.1).1 (pivBirth p.1).2
                  ⟨lt_of_not_ge hnot, by
                    have hbd := isBirthDeathPair_finiteDiagram hc p.1
                    rw [finiteDiagram_apply, p.2] at hbd
                    exact hbd, hb_eq⟩,
                p.2⟩
          invFun := Sum.elim
            (fun p ↦ ⟨p.1, congrArg Prod.snd p.2⟩)
            (fun p ↦ ⟨p.1, p.2.2⟩)
          left_inv := fun p ↦ by dsimp only; split_ifs <;> rfl
          right_inv := by
            rintro (⟨p, hp⟩ | ⟨p, hp1, hp2⟩)
            · have hb_eq : f (pivBirth p).1 = b := congrArg Prod.fst hp
              simp [hb_eq]
            · have hne : f (pivBirth p).1 ≠ b := ne_of_lt (lt_of_le_of_lt hp1 hb'_lt)
              simp [hne] }
    omega
  have hlevel_eq :
      Fintype.card {r : Fin (Nat.card K.faces) // f (ord₁.toEquiv r).1 = b} =
        Fintype.card {r : Fin (Nat.card K.faces) // f (ord₂.toEquiv r).1 = b} := by
    let e := ord₁.toEquiv.trans ord₂.toEquiv.symm
    refine Fintype.card_congr
      { toFun := fun r ↦ ⟨e r.1, by
          have hv : (ord₂.toEquiv (e r.1)).1 = (ord₁.toEquiv r.1).1 :=
            congrArg Subtype.val (ord₂.toEquiv.apply_symm_apply (ord₁.toEquiv r.1))
          rw [hv]; exact r.2⟩
        invFun := fun r ↦ ⟨e.symm r.1, by
          have hv : (ord₁.toEquiv (e.symm r.1)).1 = (ord₂.toEquiv r.1).1 :=
            congrArg Subtype.val (ord₁.toEquiv.apply_symm_apply (ord₂.toEquiv r.1))
          rw [hv]; exact r.2⟩
        left_inv := fun r ↦ Subtype.ext (e.symm_apply_apply r.1)
        right_inv := fun r ↦ Subtype.ext (e.apply_symm_apply r.1) }
  have hs1 := hlevel_split ord₁
  have hs2 := hlevel_split ord₂
  have hb1 := hbirth_split hc₁
  have hb2 := hbirth_split hc₂
  have hd1 := hdeath_split hc₁
  have hd2 := hdeath_split hc₂
  have hess := essentialDiagram_multiplicity_invariant hc₁ hc₂ b
  have hc_bb := finitePairLeGtCount_invariant hc₁ hc₂ (le_rfl : b ≤ b)
  have hc_b'b := finitePairLeGtCount_invariant hc₁ hc₂ hb'_lt.le
  have hc_b'b' := finitePairLeGtCount_invariant hc₁ hc₂ (le_rfl : b' ≤ b')
  omega

/-- Fact (3) (full finite-diagram multiplicity invariance): for EVERY point `x : ℝ × ℝ` (both
off-diagonal `b < d` and on-diagonal `b = d`), the multiplicity of `x` in `finiteDiagram ord f` is
independent of the filtration-compatible total ordering `ord`. -/
theorem finiteDiagram_multiplicity_invariant {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) (x : ℝ × ℝ) :
    Fintype.card {p : FinitePivotPair ord₁ // finiteDiagram ord₁ f p = x} =
      Fintype.card {p : FinitePivotPair ord₂ // finiteDiagram ord₂ f p = x} := by
  rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
  · exact offDiag_multiplicity_invariant hc₁ hc₂ hlt
  · have hx : x = (x.1, x.1) := Prod.ext rfl heq.symm
    rw [hx]
    exact diag_multiplicity_invariant hc₁ hc₂ x.1
  · have hz₁ : Fintype.card {p : FinitePivotPair ord₁ // finiteDiagram ord₁ f p = x} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun p ↦ not_lt_of_ge (p.2 ▸ isBirthDeathPair_finiteDiagram hc₁ p.1) hgt⟩
    have hz₂ : Fintype.card {p : FinitePivotPair ord₂ // finiteDiagram ord₂ f p = x} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun p ↦ not_lt_of_ge (p.2 ▸ isBirthDeathPair_finiteDiagram hc₂ p.1) hgt⟩
    rw [hz₁, hz₂]

/-- Fact (3) (point-preserving bijection on finite pivot pairs): any two filtration-compatible
total orderings `ord₁, ord₂` admit a bijection `e : FinitePivotPair ord₁ ≃ FinitePivotPair ord₂`
preserving every birth-death pair `(b(p), d(p))` identically. -/
theorem exists_finiteDiagram_equiv {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) :
    ∃ e : FinitePivotPair ord₁ ≃ FinitePivotPair ord₂,
      ∀ p : FinitePivotPair ord₁, finiteDiagram ord₂ f (e p) = finiteDiagram ord₁ f p := by
  classical
  let eFib (x : ℝ × ℝ) :
      {p : FinitePivotPair ord₁ // finiteDiagram ord₁ f p = x} ≃
        {q : FinitePivotPair ord₂ // finiteDiagram ord₂ f q = x} :=
    Fintype.equivOfCardEq (finiteDiagram_multiplicity_invariant hc₁ hc₂ x)
  refine ⟨(Equiv.sigmaFiberEquiv (finiteDiagram ord₁ f)).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv (finiteDiagram ord₂ f))), ?_⟩
  intro p
  exact (eFib (finiteDiagram ord₁ f p) ⟨p, rfl⟩).2

/-- Fact (3) (point-preserving bijection on essential persistence classes): any two
filtration-compatible total orderings `ord₁, ord₂` admit a bijection
`e : EssentialPivot ord₁ ≃ EssentialPivot ord₂` preserving every essential birth time `f(σ_j)`
identically. -/
theorem exists_essentialDiagram_equiv {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) :
    ∃ e : EssentialPivot ord₁ ≃ EssentialPivot ord₂,
      ∀ j : EssentialPivot ord₁,
        f (ord₂.toEquiv (e j).1).1 = f (ord₁.toEquiv j.1).1 := by
  classical
  let g₁ : EssentialPivot ord₁ → ℝ := fun j ↦ f (ord₁.toEquiv j.1).1
  let g₂ : EssentialPivot ord₂ → ℝ := fun j ↦ f (ord₂.toEquiv j.1).1
  let eFib (b : ℝ) :
      {j : EssentialPivot ord₁ // g₁ j = b} ≃ {j : EssentialPivot ord₂ // g₂ j = b} :=
    Fintype.equivOfCardEq (essentialDiagram_multiplicity_invariant hc₁ hc₂ b)
  refine ⟨(Equiv.sigmaFiberEquiv g₁).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv g₂)), ?_⟩
  intro j
  exact (eFib (g₁ j) ⟨j, rfl⟩).2

/-- Fact (3) (diagonal-padded diagram invariance): any two filtration-compatible total orderings
`ord₁, ord₂` extending the partial order of `f` produce diagrams at diagonal-padded bottleneck
distance `0` (they share the exact same off-diagonal persistence points and differ only by
points lying on the diagonal `b = d`). -/
theorem diagBottleneckDist_finiteDiagram_eq_zero_of_compatibleWith
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) :
    AlgebraicTopology.diagBottleneckDist (finiteDiagram ord₁ f) (finiteDiagram ord₂ f) = 0 := by
  classical
  apply le_antisymm _ (AlgebraicTopology.diagBottleneckDist_nonneg _ _)
  rw [AlgebraicTopology.diagBottleneckDist_le_iff_isDiagBottleneckMatched,
    AlgebraicTopology.isDiagBottleneckMatched_iff]
  let fiberEquiv (x : ℝ × ℝ) (hx : x.1 < x.2) :
      {p : FinitePivotPair ord₁ // finiteDiagram ord₁ f p = x} ≃
        {q : FinitePivotPair ord₂ // finiteDiagram ord₂ f q = x} :=
    Fintype.equivOfCardEq (offDiag_multiplicity_invariant hc₁ hc₂ hx)
  have fiberEquiv_symm_apply :
      ∀ {x y : ℝ × ℝ} (hx : x.1 < x.2) (hy : y.1 < y.2)
        (p : FinitePivotPair ord₁) (hp : finiteDiagram ord₁ f p = x) (hyx : y = x),
        ((fiberEquiv y hy).symm ⟨(fiberEquiv x hx ⟨p, hp⟩).1,
          (fiberEquiv x hx ⟨p, hp⟩).2.trans hyx.symm⟩).1 = p := by
    rintro x _ hx hy p hp rfl
    simp
  have fiberEquiv_apply_symm :
      ∀ {x y : ℝ × ℝ} (hx : x.1 < x.2) (hy : y.1 < y.2)
        (q : FinitePivotPair ord₂) (hq : finiteDiagram ord₂ f q = x) (hyx : y = x),
        (fiberEquiv y hy ⟨((fiberEquiv x hx).symm ⟨q, hq⟩).1,
          ((fiberEquiv x hx).symm ⟨q, hq⟩).2.trans hyx.symm⟩).1 = q := by
    rintro x _ hx hy q hq rfl
    simp
  let fwd : FinitePivotPair ord₁ → Option (FinitePivotPair ord₂) := fun p ↦
    if hx : (finiteDiagram ord₁ f p).1 < (finiteDiagram ord₁ f p).2 then
      some (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).1
    else none
  let bwd : FinitePivotPair ord₂ → Option (FinitePivotPair ord₁) := fun q ↦
    if hx : (finiteDiagram ord₂ f q).1 < (finiteDiagram ord₂ f q).2 then
      some ((fiberEquiv (finiteDiagram ord₂ f q) hx).symm ⟨q, rfl⟩).1
    else none
  let m : FinitePivotPair ord₁ ≃. FinitePivotPair ord₂ :=
    { toFun := fwd
      invFun := bwd
      inv := fun p q ↦ by
        constructor
        · intro hq
          dsimp only [bwd] at hq
          split_ifs at hq with hx
          have hp_def : p = ((fiberEquiv (finiteDiagram ord₂ f q) hx).symm ⟨q, rfl⟩).1 :=
            (Option.some.inj hq).symm
          subst hp_def
          have hp_eq :
              finiteDiagram ord₁ f ((fiberEquiv (finiteDiagram ord₂ f q) hx).symm ⟨q, rfl⟩).1 =
                finiteDiagram ord₂ f q :=
            ((fiberEquiv (finiteDiagram ord₂ f q) hx).symm ⟨q, rfl⟩).2
          have hxp : (finiteDiagram ord₁ f
              ((fiberEquiv (finiteDiagram ord₂ f q) hx).symm ⟨q, rfl⟩).1).1 <
              (finiteDiagram ord₁ f
              ((fiberEquiv (finiteDiagram ord₂ f q) hx).symm ⟨q, rfl⟩).1).2 := by
            rwa [hp_eq]
          dsimp only [fwd]
          rw [dite_eq_left hxp]
          exact congrArg some (fiberEquiv_apply_symm hx hxp q rfl hp_eq)
        · intro hp
          dsimp only [fwd] at hp
          split_ifs at hp with hx
          have hq_def : q = (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).1 :=
            (Option.some.inj hp).symm
          subst hq_def
          have hq_eq :
              finiteDiagram ord₂ f (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).1 =
                finiteDiagram ord₁ f p :=
            (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).2
          have hxq : (finiteDiagram ord₂ f
              (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).1).1 <
              (finiteDiagram ord₂ f
              (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).1).2 := by
            rwa [hq_eq]
          dsimp only [bwd]
          rw [dite_eq_left hxq]
          exact congrArg some (fiberEquiv_symm_apply hx hxq p rfl hq_eq) }
  refine ⟨le_rfl, m, fun p q hpq ↦ ?_, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · change fwd p = some q at hpq
    dsimp only [fwd] at hpq
    split_ifs at hpq with hx
    have hq_def : q = (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).1 :=
      (Option.some.inj hpq).symm
    subst hq_def
    have heq := (fiberEquiv (finiteDiagram ord₁ f p) hx ⟨p, rfl⟩).2
    rw [heq, dist_self]
  · change fwd p = none at hp
    dsimp only [fwd] at hp
    split_ifs at hp with hx
    have hbd := isBirthDeathPair_finiteDiagram hc₁ p
    have heq : (finiteDiagram ord₁ f p).1 = (finiteDiagram ord₁ f p).2 :=
      le_antisymm hbd (le_of_not_gt hx)
    rw [AlgebraicTopology.dist_diagonalProj, heq, sub_self, abs_zero, zero_div]
  · change bwd q = none at hq
    dsimp only [bwd] at hq
    split_ifs at hq with hx
    have hbd := isBirthDeathPair_finiteDiagram hc₂ q
    have heq : (finiteDiagram ord₂ f q).1 = (finiteDiagram ord₂ f q).2 :=
      le_antisymm hbd (le_of_not_gt hx)
    rw [AlgebraicTopology.dist_diagonalProj, heq, sub_self, abs_zero, zero_div]

end PartialOrderInvariance

end Papers.arxiv_2103_10723

end

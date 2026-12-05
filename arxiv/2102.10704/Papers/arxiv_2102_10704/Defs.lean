module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl and Janos Pach, "On
   well-connected sets of strings", arXiv:2102.10704 (v2), https://arxiv.org/abs/2102.10704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinChain

/-!
# Combinatorial Strings, Extremal Avoiding Complements, and Join Chains

Foundational definitions and recalls for string systems, coordinate neighbors, well-connected and
odd-well-connected sets, the extremal avoiding complement $T_0$, and the augmented $\mathrm{GF}(2)$
simplicial chain complex of the indexed join (`arXiv:2102.10704v2`).

## Main declarations

- `Papers.arxiv_2102_10704.coordNeighbors`, `Papers.arxiv_2102_10704.IsWellConnected`,
  `Papers.arxiv_2102_10704.IsOddWellConnected`: coordinate neighbors and well-connectedness
  (Section 1, ``).
- `Papers.arxiv_2102_10704.avoidingComplSet`, `Papers.arxiv_2102_10704.coordMatchCount`,
  `Papers.arxiv_2102_10704.ncard_avoidingComplSet`: extremal set $T_0$ (``).
- `Papers.arxiv_2102_10704.JoinSimplex`, `Papers.arxiv_2102_10704.stringEquivJoinSimplex`,
  `Papers.arxiv_2102_10704.eraseCoordSimplex`, `Papers.arxiv_2102_10704.JoinChain`,
  `Papers.arxiv_2102_10704.joinBasisVec`, `Papers.arxiv_2102_10704.JoinPrevChain`,
  `Papers.arxiv_2102_10704.joinBoundary`, `Papers.arxiv_2102_10704.finrank_joinChain_eq_sum`,
  `Papers.arxiv_2102_10704.joinBoundary_succ_basisVec`: join simplices $S_k$, chain spaces
  $V_k$, Eq. (1), and boundary maps $\partial_k$ (Section 2, ``, Definition 2).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10704

section CoordNeighbors

variable {ι : Type*} {X : ι → Type*}

/-- The set of strings in `W` that differ from `x` exclusively in coordinate `i`. -/
def coordNeighbors (W : Set ((i : ι) → X i)) (x : (i : ι) → X i) (i : ι) :
    Set ((i : ι) → X i) :=
  {x' ∈ W | ∀ j : ι, x' j ≠ x j ↔ j = i}

theorem coordNeighbors_def (W : Set ((i : ι) → X i)) (x : (i : ι) → X i) (i : ι) :
    coordNeighbors W x i = {x' ∈ W | ∀ j : ι, x' j ≠ x j ↔ j = i} := (rfl)

@[simp, grind =]
theorem mem_coordNeighbors_iff {W : Set ((i : ι) → X i)} {x x' : (i : ι) → X i} {i : ι} :
    x' ∈ coordNeighbors W x i ↔ x' ∈ W ∧ ∀ j : ι, x' j ≠ x j ↔ j = i := Iff.rfl

/-- No string belongs to its own coordinate neighbor set along coordinate `i`. -/
theorem notMem_coordNeighbors_self (W : Set ((i : ι) → X i)) (x : (i : ι) → X i) (i : ι) :
    x ∉ coordNeighbors W x i := fun hx ↦ (hx.2 i).mpr rfl rfl

/-- Coordinate neighbor sets vary monotonically with the ambient string set `W`. -/
theorem coordNeighbors_mono {W₁ W₂ : Set ((i : ι) → X i)} (h : W₁ ⊆ W₂)
    (x : (i : ι) → X i) (i : ι) : coordNeighbors W₁ x i ⊆ coordNeighbors W₂ x i :=
  fun _ hx ↦ ⟨h hx.1, hx.2⟩

@[simp]
theorem coordNeighbors_empty (x : (i : ι) → X i) (i : ι) :
    coordNeighbors (∅ : Set ((i : ι) → X i)) x i = ∅ := by ext; simp

/-- For `x ∈ W`, the strings in `W` agreeing with `x` outside coordinate `i` consist of `x`
together with `coordNeighbors W x i`. -/
theorem sameExcept_eq_insert_coordNeighbors {W : Set ((i : ι) → X i)} {x : (i : ι) → X i}
    (hx : x ∈ W) (i : ι) :
    {x' ∈ W | ∀ j : ι, j ≠ i → x' j = x j} = insert x (coordNeighbors W x i) := by
  classical
  ext x'
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, mem_coordNeighbors_iff]
  constructor
  · rintro ⟨hx'W, hsame⟩
    by_cases hxi : x' i = x i
    · exact Or.inl (funext fun j ↦ if hj : j = i then hj ▸ hxi else hsame j hj)
    · refine Or.inr ⟨hx'W, fun j ↦ ⟨fun hne ↦ ?_, fun hji ↦ hji ▸ hxi⟩⟩
      by_contra hji; exact hne (hsame j hji)
  · rintro (rfl | ⟨hx'W, hdiff⟩)
    · exact ⟨hx, fun _ _ ↦ rfl⟩
    · exact ⟨hx'W, fun j hj ↦ not_ne_iff.mp (mt (hdiff j).mp hj)⟩

/-- If `X i` is finite and `x ∈ W`, the number of strings in `W` agreeing with `x` outside
coordinate `i` equals `(coordNeighbors W x i).ncard + 1`. -/
theorem ncard_sameExcept_eq_ncard_coordNeighbors_add_one {W : Set ((i : ι) → X i)}
    {x : (i : ι) → X i} {i : ι} [Finite (X i)] (hx : x ∈ W) :
    {x' ∈ W | ∀ j : ι, j ≠ i → x' j = x j}.ncard = (coordNeighbors W x i).ncard + 1 := by
  have hfin_same : {x' ∈ W | ∀ j : ι, j ≠ i → x' j = x j}.Finite := by
    refine Finite.of_injective (fun z : {x' ∈ W | ∀ j : ι, j ≠ i → x' j = x j} ↦ z.1 i)
      fun z₁ z₂ hz ↦ Subtype.ext (funext fun j ↦ ?_)
    by_cases hj : j = i
    · exact hj ▸ hz
    · exact (z₁.2.2 j hj).trans (z₂.2.2 j hj).symm
  have hfin_nb : (coordNeighbors W x i).Finite :=
    hfin_same.subset (sameExcept_eq_insert_coordNeighbors hx i ▸ Set.subset_insert _ _)
  rw [sameExcept_eq_insert_coordNeighbors hx i,
    Set.ncard_insert_of_notMem (notMem_coordNeighbors_self W x i) hfin_nb]

/-- If `X i` is finite and `x ∈ W`, the number of strings in `W` agreeing with `x` outside
coordinate `i` is even if and only if `(coordNeighbors W x i).ncard` is odd. -/
theorem even_ncard_sameExcept_iff_odd_coordNeighbors {W : Set ((i : ι) → X i)}
    {x : (i : ι) → X i} {i : ι} [Finite (X i)] (hx : x ∈ W) :
    Even {x' ∈ W | ∀ j : ι, j ≠ i → x' j = x j}.ncard ↔ Odd (coordNeighbors W x i).ncard := by
  rw [ncard_sameExcept_eq_ncard_coordNeighbors_add_one hx, Nat.even_add_one, Nat.not_even_iff_odd]

/-- A set of strings `W` is well-connected if for every `x ∈ W` and every coordinate `i`, there is
an element `x' ∈ W` differing from `x` exclusively in coordinate `i`. -/
def IsWellConnected (W : Set ((i : ι) → X i)) : Prop :=
  ∀ x ∈ W, ∀ i : ι, (coordNeighbors W x i).Nonempty

theorem isWellConnected_def (W : Set ((i : ι) → X i)) :
    IsWellConnected W ↔ ∀ x ∈ W, ∀ i : ι, (coordNeighbors W x i).Nonempty := Iff.rfl

@[simp, grind =]
theorem isWellConnected_iff {W : Set ((i : ι) → X i)} :
    IsWellConnected W ↔ ∀ x ∈ W, ∀ i : ι, ∃ x' ∈ W, ∀ j : ι, x' j ≠ x j ↔ j = i := by
  simp only [IsWellConnected, Set.Nonempty, mem_coordNeighbors_iff]

/-- The empty set of strings is vacuously well-connected. -/
theorem isWellConnected_empty : IsWellConnected (∅ : Set ((i : ι) → X i)) := by simp

/-- A set of strings `W` is odd-well-connected if for every `x ∈ W` and every coordinate `i`, the
number of elements in `W` differing from `x` exclusively in coordinate `i` is odd. -/
def IsOddWellConnected (W : Set ((i : ι) → X i)) : Prop :=
  ∀ x ∈ W, ∀ i : ι, Odd (coordNeighbors W x i).ncard

theorem isOddWellConnected_def (W : Set ((i : ι) → X i)) :
    IsOddWellConnected W ↔ ∀ x ∈ W, ∀ i : ι, Odd (coordNeighbors W x i).ncard := Iff.rfl

@[simp, grind =]
theorem isOddWellConnected_iff {W : Set ((i : ι) → X i)} :
    IsOddWellConnected W ↔
      ∀ x ∈ W, ∀ i : ι, Odd {x' ∈ W | ∀ j : ι, x' j ≠ x j ↔ j = i}.ncard := Iff.rfl

/-- The empty set of strings is vacuously odd-well-connected. -/
theorem isOddWellConnected_empty : IsOddWellConnected (∅ : Set ((i : ι) → X i)) := by simp

/-- Every odd-well-connected set of strings is well-connected. -/
theorem IsOddWellConnected.isWellConnected {W : Set ((i : ι) → X i)}
    (hW : IsOddWellConnected W) : IsWellConnected W :=
  fun x hx i ↦ Set.nonempty_of_ncard_ne_zero (hW x hx i).pos.ne'

end CoordNeighbors

section AvoidingComplSet

variable {ι : Type*} {X : ι → Type*}

/-- The extremal set of strings avoiding the product of punctured factors `X i \ {y i}`, i.e., the
strings agreeing with `y` in at least one coordinate. -/
def avoidingComplSet (y : (i : ι) → X i) : Set ((i : ι) → X i) :=
  Set.univ \ Set.pi Set.univ (fun i ↦ Set.univ \ {y i})

theorem avoidingComplSet_def (y : (i : ι) → X i) :
    avoidingComplSet y = Set.univ \ Set.pi Set.univ (fun i ↦ Set.univ \ {y i}) := (rfl)

@[simp, grind =]
theorem mem_avoidingComplSet_iff {y x : (i : ι) → X i} :
    x ∈ avoidingComplSet y ↔ ∃ i : ι, x i = y i := by simp [avoidingComplSet]

theorem notMem_avoidingComplSet_iff {y x : (i : ι) → X i} :
    x ∉ avoidingComplSet y ↔ ∀ i : ι, x i ≠ y i := by simp

/-- Every string in `avoidingComplSet y` agrees with `y` in at least one coordinate. -/
theorem exists_eq_of_mem_avoidingComplSet {y x : (i : ι) → X i}
    (hx : x ∈ avoidingComplSet y) : ∃ i : ι, x i = y i := mem_avoidingComplSet_iff.mp hx

end AvoidingComplSet

section FiniteAvoidingComplSet

variable {n : ℕ} {X : Fin n → Type*}

/-- The number of coordinates in `Fin n` where `x` agrees with `y`. -/
noncomputable def coordMatchCount (y x : (i : Fin n) → X i) : ℕ :=
  {i : Fin n | x i = y i}.ncard

theorem coordMatchCount_def (y x : (i : Fin n) → X i) :
    coordMatchCount y x = {i : Fin n | x i = y i}.ncard := (rfl)

@[simp, grind =]
theorem coordMatchCount_pos_iff {y x : (i : Fin n) → X i} :
    0 < coordMatchCount y x ↔ x ∈ avoidingComplSet y := by
  rw [coordMatchCount, Set.ncard_pos, Set.Nonempty, mem_avoidingComplSet_iff]; rfl

@[simp]
theorem coordMatchCount_eq_zero_iff {y x : (i : Fin n) → X i} :
    coordMatchCount y x = 0 ↔ x ∉ avoidingComplSet y := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, coordMatchCount_pos_iff, not_not]

/-- Changing a string `x` only at a coordinate `k` where `x k = y k` to a value `x' k ≠ y k`
decreases `coordMatchCount y` by `1`. -/
theorem coordMatchCount_add_one_eq_of_coord_change {y x x' : (i : Fin n) → X i} {k : Fin n}
    (hxk : x k = y k) (hx'k : x' k ≠ y k) (hsame : ∀ j : Fin n, j ≠ k → x' j = x j) :
    coordMatchCount y x' + 1 = coordMatchCount y x := by
  have hset : {i : Fin n | x i = y i} = insert k {i : Fin n | x' i = y i} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    by_cases hik : i = k
    · subst hik; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hxk⟩
    · rw [hsame i hik]; exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hik⟩
  rw [coordMatchCount, coordMatchCount, hset, Set.ncard_insert_of_notMem hx'k, add_comm]

/-- If `x' ≠ x` agrees with `x` outside coordinate `k` and `x k = y k`, then `coordMatchCount y x'`
is one less than `coordMatchCount y x`. -/
theorem coordMatchCount_add_one_eq_of_ne_of_sameExcept {y x x' : (i : Fin n) → X i} {k : Fin n}
    (hxk : x k = y k) (hne : x' ≠ x) (hsame : ∀ j : Fin n, j ≠ k → x' j = x j) :
    coordMatchCount y x' + 1 = coordMatchCount y x := by
  refine coordMatchCount_add_one_eq_of_coord_change hxk (fun hx'k ↦ hne (funext fun j ↦ ?_)) hsame
  by_cases hjk : j = k
  · exact hjk ▸ hx'k.trans hxk.symm
  · exact hsame j hjk

/-- The cardinality of the extremal avoiding complement `avoidingComplSet y` equals
`∏ i, |X i| - ∏ i, (|X i| - 1)`. -/
theorem ncard_avoidingComplSet [∀ i, Fintype (X i)] (y : (i : Fin n) → X i) :
    (avoidingComplSet y).ncard =
      (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) := by
  classical
  let s : Finset ((i : Fin n) → X i) := Fintype.piFinset fun i ↦ Finset.univ.erase (y i)
  have hs_coe : (s : Set ((i : Fin n) → X i)) = Set.pi Set.univ fun i ↦ Set.univ \ {y i} := by
    ext x; simp [s]
  have hcompl : avoidingComplSet y =
      ((Finset.univ \ s : Finset ((i : Fin n) → X i)) : Set ((i : Fin n) → X i)) := by
    rw [Finset.coe_sdiff, Finset.coe_univ, hs_coe, avoidingComplSet_def]
  rw [hcompl, Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ s),
    Finset.card_univ, Fintype.card_pi]
  congr 1; rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ (y i)), Finset.card_univ]

end FiniteAvoidingComplSet

section JoinComplexRecall

open AlgebraicTopology

/-- The type `S_k` of `k`-element augmented simplices of the indexed join complex. -/
abbrev JoinSimplex {n : ℕ} (X : Fin n → Type*) (k : ℕ) : Type _ := IndexedJoinSimplex X k

/-- Canonical equivalence between strings `(i : Fin n) → X i` and `JoinSimplex X n`. -/
noncomputable abbrev stringEquivJoinSimplex {n : ℕ} (X : Fin n → Type*) :
    ((i : Fin n) → X i) ≃ JoinSimplex X n := piEquivIndexedJoinSimplex X

/-- The codimension-one join simplex obtained from `x` by deleting coordinate `i`. -/
abbrev eraseCoordSimplex {m : ℕ} {X : Fin (m + 1) → Type*}
    (x : (j : Fin (m + 1)) → X j) (i : Fin (m + 1)) : JoinSimplex X m :=
  eraseCoordIndexedJoinSimplex x i

/-- The $\mathrm{GF}(2)$ vector space $V_k$ of formal chains on `JoinSimplex X k`. -/
abbrev JoinChain {n : ℕ} (X : Fin n → Type*) (k : ℕ) : Type _ := IndexedJoinChain X k

/-- The standard basis vector $v_A$ in `JoinChain X k` associated with `A : JoinSimplex X k`. -/
noncomputable abbrev joinBasisVec {n : ℕ} {X : Fin n → Type*} {k : ℕ} (A : JoinSimplex X k) :
    JoinChain X k := indexedJoinBasisVec A

/-- Target chain space of $\partial_k$: zero at $k = 0$, and `JoinChain X m` at $k = m + 1$. -/
abbrev JoinPrevChain {n : ℕ} (X : Fin n → Type*) (k : ℕ) : Type _ := IndexedJoinPrevChain X k

/-- The $\mathrm{GF}(2)$ simplicial boundary homomorphism $\partial_k$. -/
noncomputable abbrev joinBoundary {n : ℕ} (X : Fin n → Type*) (k : ℕ) :
    JoinChain X k →ₗ[ZMod 2] JoinPrevChain X k := indexedJoinBoundary X k

/-- When every factor `X i` is finite, $\dim_{\mathrm{GF}(2)} V_k = |S_k|$. -/
theorem finrank_joinChain {n : ℕ} {X : Fin n → Type*} [∀ i, Finite (X i)] {k : ℕ} :
    Module.finrank (ZMod 2) (JoinChain X k) = Nat.card (JoinSimplex X k) :=
  finrank_indexedJoinChain

/-- Equation (1): $\dim_{\mathrm{GF}(2)} V_k = \sum_{|J|=k} \prod_{j \in J} |X_j|$. -/
theorem finrank_joinChain_eq_sum {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] (k : ℕ) :
    Module.finrank (ZMod 2) (JoinChain X k) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ J, Fintype.card (X j) :=
  finrank_indexedJoinChain_eq_sum k

/-- The $\mathrm{GF}(2)$-dimension of the top chain space $V_n$ equals $\prod_i |X_i|$. -/
theorem finrank_joinChain_top {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] :
    Module.finrank (ZMod 2) (JoinChain X n) = ∏ i : Fin n, Fintype.card (X i) :=
  finrank_indexedJoinChain_top

/-- Definition 2 ($k = 0$): the $0$-th simplicial boundary map vanishes. -/
theorem joinBoundary_zero {n : ℕ} {X : Fin n → Type*} :
    joinBoundary X 0 = 0 := indexedJoinBoundary_zero

/-- Definition 2 ($k = m + 1$): $\partial_{m+1}(v_A) = \sum_{B \subset A,\,|B|=m} v_B$. -/
theorem joinBoundary_succ_basisVec {n : ℕ} {X : Fin n → Type*} {m : ℕ}
    (A : JoinSimplex X (m + 1)) :
    joinBoundary X (m + 1) (joinBasisVec A) =
      ∑ᶠ B ∈ {B : JoinSimplex X m | B.1 ⊆ A.1}, joinBasisVec B :=
  indexedJoinBoundary_succ_basisVec A

end JoinComplexRecall

end Papers.arxiv_2102_10704

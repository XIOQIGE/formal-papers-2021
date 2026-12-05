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

public import Papers.arxiv_2102_10704.ChainSubspaces

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Direct $\mathrm{GF}(2)$ Basis Proof for Odd-Well-Connected String Subsets

Self-contained linear-algebraic proof that the boundary images $\{\partial_n v_x : x \in T_0\}$ of
the extremal avoiding complement $T_0$ form a $\mathrm{GF}(2)$-basis of $\mathrm{im}(\partial_n)$,
yielding the codimension $\dim_{\mathrm{GF}(2)} V_n - \dim_{\mathrm{GF}(2)} \ker(\partial_n)$,
linear dependence of boundary families beyond $|T_0|$, and the existence of nonempty
odd-well-connected string subsets without invoking exactness of the full simplicial chain complex
(`arXiv:2102.10704v2`).

## Main declarations

- `Papers.arxiv_2102_10704.binaryStringCube`: the binary subcube $T(z)$ of strings agreeing in
  each coordinate with one of two reference strings $y$ and $z$, together with
  `Papers.arxiv_2102_10704.binaryStringCube_subset_avoidingComplSet_union`,
  `Papers.arxiv_2102_10704.isOddWellConnected_binaryStringCube`, and
  `Papers.arxiv_2102_10704.joinBoundary_stringSetChain_binaryStringCube`.
- `Papers.arxiv_2102_10704.linearIndependent_joinBoundary_avoidingComplSet`,
  `Papers.arxiv_2102_10704.span_joinBoundary_avoidingComplSet_eq_range`, and
  `Papers.arxiv_2102_10704.avoidingComplRangeBasis`: $\mathrm{GF}(2)$-linear independence,
  spanning, and the resulting basis of $\mathrm{im}(\partial_n)$ indexed by
  `Papers.arxiv_2102_10704.avoidingComplSet`.
- `Papers.arxiv_2102_10704.finrank_range_joinBoundary_eq_ncard_avoidingComplSet` and
  `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker_direct`: direct evaluation of
  $\dim_{\mathrm{GF}(2)} \mathrm{im}(\partial_n) = |T_0|$ and
  $\dim_{\mathrm{GF}(2)} V_n - \dim_{\mathrm{GF}(2)} \ker(\partial_n) =
    \prod_i |X_i| - \prod_i (|X_i| - 1)$ without exactness of the chain complex.
- `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_avoidingComplSet_lt`
  and `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_gt`:
  $\mathrm{GF}(2)$-linear dependence of $(\partial_n v_x)_{x \in T}$ whenever $|T| > |T_0|$.
- `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_avoidingComplSet_lt` and
  `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt_direct`: direct proofs that
  every string set strictly larger than `Papers.arxiv_2102_10704.avoidingComplSet` contains a
  nonempty odd-well-connected subset.
- `Papers.arxiv_2102_10704.ternaryGridWitnessSet`,
  `Papers.arxiv_2102_10704.ternarySubgridWitness`, and
  `Papers.arxiv_2102_10704.ternaryGrid_joint_witness`: explicit intended-domain joint non-vacuity
  witness on the ternary grid $\{0, 1, 2\}^2$.

## Source correspondence

- `main.tex`, Section 3 (``):
  - Binary subcube $T(C)$ and relation $\sum_{A \in T(C)} \partial_n v_A = 0$:
    `Papers.arxiv_2102_10704.binaryStringCube`,
    `Papers.arxiv_2102_10704.binaryStringCube_subset_avoidingComplSet_union`,
    `Papers.arxiv_2102_10704.joinBoundary_stringSetChain_binaryStringCube`.
  - Basis property of $\{\partial_n v_A : A \in T_0\}$ for $\mathrm{im}(\partial_n)$:
    `Papers.arxiv_2102_10704.linearIndependent_joinBoundary_avoidingComplSet`,
    `Papers.arxiv_2102_10704.span_joinBoundary_avoidingComplSet_eq_range`,
    `Papers.arxiv_2102_10704.avoidingComplRangeBasis`.
  - Lemma 7:
    `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_avoidingComplSet_lt`,
    `Papers.arxiv_2102_10704.not_linearIndependent_joinBoundary_of_ncard_gt`.
  - Direct proof of Corollary 5 and Theorem 6 without Lemma 3:
    `Papers.arxiv_2102_10704.finrank_range_joinBoundary_eq_ncard_avoidingComplSet`,
    `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker_direct`,
    `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_avoidingComplSet_lt`,
    `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt_direct`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10704

open AlgebraicTopology

section BinaryStringCube

variable {ι : Type*} {X : ι → Type*}

/-- The binary subcube of strings in `(i : ι) → X i` whose every coordinate agrees with either `y`
or `z`. -/
def binaryStringCube (y z : (i : ι) → X i) : Set ((i : ι) → X i) :=
  {x | ∀ i : ι, x i = y i ∨ x i = z i}

theorem binaryStringCube_def (y z : (i : ι) → X i) :
    binaryStringCube y z = {x | ∀ i : ι, x i = y i ∨ x i = z i} := (rfl)

@[simp, grind =]
theorem mem_binaryStringCube_iff {y z x : (i : ι) → X i} :
    x ∈ binaryStringCube y z ↔ ∀ i : ι, x i = y i ∨ x i = z i := Iff.rfl

/-- The first reference string `y` belongs to `binaryStringCube y z`. -/
theorem mem_binaryStringCube_left (y z : (i : ι) → X i) : y ∈ binaryStringCube y z :=
  fun _ ↦ Or.inl rfl

/-- The second reference string `z` belongs to `binaryStringCube y z`. -/
theorem mem_binaryStringCube_right (y z : (i : ι) → X i) : z ∈ binaryStringCube y z :=
  fun _ ↦ Or.inr rfl

/-- Every string in `binaryStringCube y z` either belongs to `avoidingComplSet y` or equals `z`. -/
theorem binaryStringCube_subset_avoidingComplSet_union (y z : (i : ι) → X i) :
    binaryStringCube y z ⊆ avoidingComplSet y ∪ {z} := by
  intro x hx
  by_cases hxy : x ∈ avoidingComplSet y
  · exact Or.inl hxy
  · refine Or.inr (Set.mem_singleton_iff.mpr (funext fun i ↦ ?_))
    exact (mem_binaryStringCube_iff.mp hx i).resolve_left (notMem_avoidingComplSet_iff.mp hxy i)

/-- For strings `y` and `z` differing in every coordinate, `binaryStringCube y z` is
odd-well-connected. -/
theorem isOddWellConnected_binaryStringCube (y z : (i : ι) → X i) (hz : ∀ i : ι, z i ≠ y i) :
    IsOddWellConnected (binaryStringCube y z) := by
  classical
  rw [isOddWellConnected_def]
  intro x hx i
  let a : (j : ι) → X j := if x i = y i then z else y
  let x' : (j : ι) → X j := fun j ↦ if j = i then a j else x j
  have hx_i : x i = y i ∨ x i = z i := mem_binaryStringCube_iff.mp hx i
  have ha_mem : ∀ j : ι, a j = y j ∨ a j = z j := by
    intro j
    dsimp only [a]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have ha_ne : a i ≠ x i := by
    dsimp only [a]
    rcases hx_i with hxy | hxz
    · rw [ite_eq_left hxy, hxy]
      exact hz i
    · have hny : x i ≠ y i := hxz ▸ hz i
      rw [ite_eq_right hny, hxz]
      exact (hz i).symm
  have hnb : coordNeighbors (binaryStringCube y z) x i = {x'} := by
    ext u
    rw [mem_coordNeighbors_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu_cube, hu_diff⟩
      funext j
      dsimp only [x']
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl]
        have hux : u j ≠ x j := (hu_diff j).mpr rfl
        dsimp only [a]
        rcases hx_i with hxy | hxz
        · rw [ite_eq_left hxy]
          exact (mem_binaryStringCube_iff.mp hu_cube j).resolve_left (hxy ▸ hux)
        · have hny : x j ≠ y j := hxz ▸ hz j
          rw [ite_eq_right hny]
          exact (mem_binaryStringCube_iff.mp hu_cube j).resolve_right (hxz ▸ hux)
      · rw [ite_eq_right hj]
        exact not_ne_iff.mp (mt (hu_diff j).mp hj)
    · rintro rfl
      refine ⟨mem_binaryStringCube_iff.mpr fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [x']
        by_cases hj : j = i
        · rw [ite_eq_left hj]
          exact ha_mem j
        · rw [ite_eq_right hj]
          exact mem_binaryStringCube_iff.mp hx j
      · dsimp only [x']
        by_cases hj : j = i
        · subst hj
          rw [ite_eq_left rfl]
          exact ⟨fun _ ↦ rfl, fun _ ↦ ha_ne⟩
        · rw [ite_eq_right hj]
          exact ⟨fun hne ↦ absurd rfl hne, fun hji ↦ absurd hji hj⟩
  rw [hnb, Set.ncard_singleton]
  exact odd_one

end BinaryStringCube

section AvoidingComplBasis

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Finite (X i)]

private lemma eq_of_add_eq_zero_zmod2 {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {a b : M} (h : a + b = 0) : a = b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have haa : a + a = 0 := by
    calc a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by rw [one_smul]
      _ = ((1 : ZMod 2) + 1) • a := (add_smul 1 1 a).symm
      _ = 0 := by rw [h11, zero_smul]
  calc a = a + 0 := (add_zero a).symm
    _ = a + (a + b) := by rw [h]
    _ = (a + a) + b := (add_assoc a a b).symm
    _ = 0 + b := by rw [haa]
    _ = b := zero_add b

/-- When `z` differs from `y` in every coordinate, the indicator chain of `binaryStringCube y z`
lies in the kernel of `joinBoundary X n`. -/
theorem joinBoundary_stringSetChain_binaryStringCube (y z : (i : Fin n) → X i)
    (hz : ∀ i : Fin n, z i ≠ y i) :
    joinBoundary X n (stringSetChain (binaryStringCube y z)) = 0 :=
  (joinBoundary_stringSetChain_eq_zero_iff (binaryStringCube y z)).mpr
    (isOddWellConnected_binaryStringCube y z hz)

/-- For any reference string `y`, the boundary vectors `(∂_n v_x)_{x ∈ avoidingComplSet y}` are
linearly independent over `ZMod 2`. -/
theorem linearIndependent_joinBoundary_avoidingComplSet (y : (i : Fin n) → X i) :
    LinearIndependent (ZMod 2)
      (fun x : avoidingComplSet y ↦
        joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1))) := by
  refine (linearIndepOn_joinBoundary_iff (avoidingComplSet y)).mpr fun W hWT hzero ↦ ?_
  by_contra hW_ne
  have hW : W.Nonempty := Set.nonempty_iff_ne_empty.mpr hW_ne
  obtain ⟨_, ⟨x, hxW, rfl⟩, hmin⟩ :=
    Nat.lt_wfRel.wf.has_min (coordMatchCount y '' W) (hW.image (coordMatchCount y))
  obtain ⟨k, hxk⟩ := exists_eq_of_mem_avoidingComplSet (hWT hxW)
  have hwc : IsWellConnected W :=
    ((joinBoundary_stringSetChain_eq_zero_iff W).mp hzero).isWellConnected
  obtain ⟨x', hx'⟩ := isWellConnected_def W |>.mp hwc x hxW k
  obtain ⟨hx'W, hdiff⟩ := mem_coordNeighbors_iff.mp hx'
  have hx'k : x' k ≠ y k := hxk ▸ (hdiff k).mpr rfl
  have hsame : ∀ j : Fin n, j ≠ k → x' j = x j :=
    fun j hj ↦ not_ne_iff.mp (mt (hdiff j).mp hj)
  have hlt : coordMatchCount y x' < coordMatchCount y x := by
    have hstep := coordMatchCount_add_one_eq_of_coord_change hxk hx'k hsame
    omega
  exact hmin (coordMatchCount y x') ⟨x', hx'W, rfl⟩ hlt

/-- For any reference string `y`, the boundary vectors `(∂_n v_x)_{x ∈ avoidingComplSet y}` span
`LinearMap.range (joinBoundary X n)` over `ZMod 2`. -/
theorem span_joinBoundary_avoidingComplSet_eq_range (y : (i : Fin n) → X i) :
    Submodule.span (ZMod 2)
      (Set.range (fun x : avoidingComplSet y ↦
        joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1)))) =
      LinearMap.range (joinBoundary X n) := by
  classical
  let S : Set (JoinPrevChain X n) :=
    Set.range (fun x : avoidingComplSet y ↦
      joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1)))
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_range_self (joinBoundary X n) _
  · have hbasis_mem : ∀ z : (i : Fin n) → X i,
        joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X z)) ∈
          Submodule.span (ZMod 2) S := by
      intro z
      by_cases hz : z ∈ avoidingComplSet y
      · exact Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩
      · have hz_ne : ∀ i : Fin n, z i ≠ y i := notMem_avoidingComplSet_iff.mp hz
        let C : Set ((i : Fin n) → X i) := binaryStringCube y z
        have hzC : z ∈ (Set.toFinite C).toFinset :=
          (Set.Finite.mem_toFinset _).mpr (mem_binaryStringCube_right y z)
        have hsum_zero :
            joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X z)) +
              ∑ x ∈ (Set.toFinite C).toFinset.erase z,
                joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x)) = 0 := by
          rw [Finset.add_sum_erase (Set.toFinite C).toFinset
              (fun x ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x))) hzC,
            ← joinBoundary_stringSetChain_eq_sum C]
          exact joinBoundary_stringSetChain_binaryStringCube y z hz_ne
        rw [eq_of_add_eq_zero_zmod2 hsum_zero]
        refine sum_mem fun x hx ↦ ?_
        obtain ⟨hxz, hxC⟩ := Finset.mem_erase.mp hx
        have hx_avoid : x ∈ avoidingComplSet y :=
          (binaryStringCube_subset_avoidingComplSet_union y z
            ((Set.Finite.mem_toFinset _).mp hxC)).resolve_right hxz
        exact Submodule.subset_span ⟨⟨x, hx_avoid⟩, rfl⟩
    rintro _ ⟨v, rfl⟩
    rw [← sum_indexedJoinBasisVec v, Finsupp.sum, map_sum]
    refine sum_mem fun A _ ↦ ?_
    rw [map_smul, ← (stringEquivJoinSimplex X).apply_symm_apply A]
    exact Submodule.smul_mem _ (v _) (hbasis_mem ((stringEquivJoinSimplex X).symm A))

/-- Basis of `LinearMap.range (joinBoundary X n)` over `ZMod 2` indexed by `avoidingComplSet y`,
sending each `x ∈ avoidingComplSet y` to `∂_n v_x`. -/
noncomputable def avoidingComplRangeBasis (y : (i : Fin n) → X i) :
    Module.Basis (avoidingComplSet y) (ZMod 2) (LinearMap.range (joinBoundary X n)) :=
  let v : avoidingComplSet y → LinearMap.range (joinBoundary X n) :=
    fun x ↦ ⟨joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1)),
      LinearMap.mem_range_self (joinBoundary X n) _⟩
  Module.Basis.mk
    (LinearIndependent.of_comp (v := v) (LinearMap.range (joinBoundary X n)).subtype
      (linearIndependent_joinBoundary_avoidingComplSet y))
    (by
      intro u _
      have hmap :
          Submodule.map (LinearMap.range (joinBoundary X n)).subtype
            (Submodule.span (ZMod 2) (Set.range v)) = LinearMap.range (joinBoundary X n) := by
        rw [LinearMap.map_span, ← Set.range_comp]
        exact span_joinBoundary_avoidingComplSet_eq_range y
      have hu_mem : (u : JoinPrevChain X n) ∈
          Submodule.map (LinearMap.range (joinBoundary X n)).subtype
            (Submodule.span (ZMod 2) (Set.range v)) := hmap.symm ▸ u.2
      obtain ⟨u', hu', hu'_eq⟩ := Submodule.mem_map.mp hu_mem
      exact Subtype.ext hu'_eq ▸ hu')

@[simp]
theorem avoidingComplRangeBasis_apply (y : (i : Fin n) → X i) (x : avoidingComplSet y) :
    avoidingComplRangeBasis y x =
      ⟨joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1)),
        LinearMap.mem_range_self (joinBoundary X n) _⟩ := by
  rw [avoidingComplRangeBasis, Module.Basis.mk_apply]

/-- For any reference string `y`, the $\mathrm{GF}(2)$-dimension of
`LinearMap.range (joinBoundary X n)` equals `(avoidingComplSet y).ncard`. -/
theorem finrank_range_joinBoundary_eq_ncard_avoidingComplSet (y : (i : Fin n) → X i) :
    Module.finrank (ZMod 2) (LinearMap.range (joinBoundary X n)) = (avoidingComplSet y).ncard := by
  rw [Module.finrank_eq_nat_card_basis (avoidingComplRangeBasis y), Nat.card_coe_set_eq]

/-- For any reference string `y` and any string set `T` with `(avoidingComplSet y).ncard < T.ncard`,
the boundary vectors `(∂_n v_x)_{x ∈ T}` are linearly dependent over `ZMod 2`. -/
theorem not_linearIndependent_joinBoundary_of_ncard_avoidingComplSet_lt (y : (i : Fin n) → X i)
    {T : Set ((i : Fin n) → X i)} (hT : (avoidingComplSet y).ncard < T.ncard) :
    ¬ LinearIndependent (ZMod 2)
      (fun x : T ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1))) := by
  classical
  intro hlin
  let _ : Fintype T := Fintype.ofFinite T
  let f : T → LinearMap.range (joinBoundary X n) :=
    fun x ↦ ⟨joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1)),
      LinearMap.mem_range_self (joinBoundary X n) _⟩
  have hf : LinearIndependent (ZMod 2) f :=
    LinearIndependent.of_comp (v := f) (LinearMap.range (joinBoundary X n)).subtype hlin
  have hle : T.ncard ≤ (avoidingComplSet y).ncard := by
    calc T.ncard = Nat.card T := (Nat.card_coe_set_eq T).symm
      _ = Fintype.card T := Nat.card_eq_fintype_card
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range f)) :=
        (finrank_span_eq_card hf).symm
      _ ≤ Module.finrank (ZMod 2) (LinearMap.range (joinBoundary X n)) :=
        Submodule.finrank_le _
      _ = (avoidingComplSet y).ncard := finrank_range_joinBoundary_eq_ncard_avoidingComplSet y
  exact not_lt_of_ge hle hT

/-- For any reference string `y`, every string set `T` with `(avoidingComplSet y).ncard < T.ncard`
contains a nonempty odd-well-connected subset. -/
theorem exists_oddWellConnected_subset_of_ncard_avoidingComplSet_lt (y : (i : Fin n) → X i)
    {T : Set ((i : Fin n) → X i)} (hT : (avoidingComplSet y).ncard < T.ncard) :
    ∃ W ⊆ T, W.Nonempty ∧ IsOddWellConnected W := by
  have hdep : ¬ LinearIndepOn (ZMod 2)
      (fun x ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x))) T :=
    not_linearIndependent_joinBoundary_of_ncard_avoidingComplSet_lt y hT
  rw [linearIndepOn_joinBoundary_iff] at hdep
  push Not at hdep
  obtain ⟨W, hWT, hzero, hW_ne⟩ := hdep
  exact ⟨W, hWT, hW_ne, (joinBoundary_stringSetChain_eq_zero_iff W).mp hzero⟩

end AvoidingComplBasis

section DirectDimensionAndExistence

/-- Direct proof of Corollary 5: when all factor sets `X i` are finite and nonempty, the
codimension of $\ker(\partial_n)$ inside `JoinChain X n` equals
$\prod_i |X_i| - \prod_i (|X_i| - 1)$ without using exactness of the chain complex. -/
theorem finrank_joinChain_sub_finrank_ker_direct {n : ℕ} (X : Fin n → Type*)
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] :
    Module.finrank (ZMod 2) (JoinChain X n) -
        Module.finrank (ZMod 2) (LinearMap.ker (joinBoundary X n)) =
      (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) := by
  let y : (i : Fin n) → X i := fun i ↦ Classical.arbitrary (X i)
  have hrn :
      Module.finrank (ZMod 2) (LinearMap.range (joinBoundary X n)) +
        Module.finrank (ZMod 2) (LinearMap.ker (joinBoundary X n)) =
      Module.finrank (ZMod 2) (JoinChain X n) :=
    LinearMap.finrank_range_add_finrank_ker (joinBoundary X n)
  rw [← hrn, Nat.add_sub_cancel, finrank_range_joinBoundary_eq_ncard_avoidingComplSet y,
    ncard_avoidingComplSet y]

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)]

/-- Lemma 7: if every coordinate alphabet satisfies `1 < Fintype.card (X i)` and `T` contains more
than `∏ i, Fintype.card (X i) - ∏ i, (Fintype.card (X i) - 1)` strings, then the boundary vectors
`(∂_n v_x)_{x ∈ T}` are linearly dependent over `ZMod 2`. -/
theorem not_linearIndependent_joinBoundary_of_ncard_gt
    {T : Set ((i : Fin n) → X i)} (hX : ∀ i : Fin n, 1 < Fintype.card (X i))
    (hT : (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) < T.ncard) :
    ¬ LinearIndependent (ZMod 2)
      (fun x : T ↦ joinBoundary X n (joinBasisVec (stringEquivJoinSimplex X x.1))) := by
  let y : (i : Fin n) → X i :=
    fun i ↦ Classical.choice (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hX i)))
  rw [← ncard_avoidingComplSet y] at hT
  exact not_linearIndependent_joinBoundary_of_ncard_avoidingComplSet_lt y hT

/-- Direct proof of Theorem 6: every set `T` of strings in a finite product with `|X i| > 1`
and cardinality strictly exceeding `∏ i, |X i| - ∏ i, (|X i| - 1)` contains a nonempty
odd-well-connected subset. -/
theorem exists_oddWellConnected_subset_of_ncard_gt_direct
    {T : Set ((i : Fin n) → X i)} (hX : ∀ i : Fin n, 1 < Fintype.card (X i))
    (hT : (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) < T.ncard) :
    ∃ W ⊆ T, W.Nonempty ∧ IsOddWellConnected W := by
  let y : (i : Fin n) → X i :=
    fun i ↦ Classical.choice (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hX i)))
  rw [← ncard_avoidingComplSet y] at hT
  exact exists_oddWellConnected_subset_of_ncard_avoidingComplSet_lt y hT

end DirectDimensionAndExistence

section TernaryGridWitness

/-- Six-element proper subset of the ternary grid `Fin 2 → Fin 3` obtained by adjoining the
all-ones string to `avoidingComplSet (fun _ ↦ 0)`. -/
def ternaryGridWitnessSet : Set (Fin 2 → Fin 3) :=
  avoidingComplSet (fun _ : Fin 2 ↦ (0 : Fin 3)) ∪ {fun _ : Fin 2 ↦ (1 : Fin 3)}

theorem ternaryGridWitnessSet_def :
    ternaryGridWitnessSet =
      avoidingComplSet (fun _ : Fin 2 ↦ (0 : Fin 3)) ∪ {fun _ : Fin 2 ↦ (1 : Fin 3)} := (rfl)

@[simp, grind =]
theorem mem_ternaryGridWitnessSet_iff {x : Fin 2 → Fin 3} :
    x ∈ ternaryGridWitnessSet ↔
      (∃ i : Fin 2, x i = 0) ∨ x = fun _ : Fin 2 ↦ (1 : Fin 3) := by
  rw [ternaryGridWitnessSet_def, Set.mem_union, mem_avoidingComplSet_iff, Set.mem_singleton_iff]

/-- Four-element binary subcube `{0, 1}^2` inside the ternary grid `Fin 2 → Fin 3`. -/
def ternarySubgridWitness : Set (Fin 2 → Fin 3) :=
  binaryStringCube (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ : Fin 2 ↦ (1 : Fin 3))

theorem ternarySubgridWitness_def :
    ternarySubgridWitness =
      binaryStringCube (fun _ : Fin 2 ↦ (0 : Fin 3)) (fun _ : Fin 2 ↦ (1 : Fin 3)) := (rfl)

@[simp, grind =]
theorem mem_ternarySubgridWitness_iff {x : Fin 2 → Fin 3} :
    x ∈ ternarySubgridWitness ↔ ∀ i : Fin 2, x i = 0 ∨ x i = 1 := by
  rw [ternarySubgridWitness_def, mem_binaryStringCube_iff]

/-- The benchmark ternary grid subset `ternaryGridWitnessSet` has cardinality `6`. -/
theorem ncard_ternaryGridWitnessSet : ternaryGridWitnessSet.ncard = 6 := by
  let y₀ : Fin 2 → Fin 3 := fun _ ↦ 0
  let z₁ : Fin 2 → Fin 3 := fun _ ↦ 1
  have hz₁ : z₁ ∉ avoidingComplSet y₀ :=
    notMem_avoidingComplSet_iff.mpr fun _ ↦ by decide
  rw [ternaryGridWitnessSet_def, Set.union_singleton,
    Set.ncard_insert_of_notMem hz₁ (Set.toFinite _), ncard_avoidingComplSet y₀]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  norm_num

/-- Joint intended-domain non-vacuity witness on `Fin 2 → Fin 3`: each alphabet has cardinality
exceeding `1`, `ternaryGridWitnessSet` strictly exceeds the threshold `3^2 - 2^2 = 5` while
remaining a proper subset of the ambient grid, and `ternarySubgridWitness` is a nonempty
odd-well-connected subset inside `ternaryGridWitnessSet`. -/
theorem ternaryGrid_joint_witness :
    (∀ _ : Fin 2, 1 < Fintype.card (Fin 3)) ∧
    (∏ _ : Fin 2, Fintype.card (Fin 3)) - (∏ _ : Fin 2, (Fintype.card (Fin 3) - 1)) <
      ternaryGridWitnessSet.ncard ∧
    ternaryGridWitnessSet ≠ Set.univ ∧
    (ternarySubgridWitness ⊆ ternaryGridWitnessSet ∧
      ternarySubgridWitness.Nonempty ∧
      IsOddWellConnected ternarySubgridWitness) := by
  refine ⟨fun _ ↦ by rw [Fintype.card_fin]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncard_ternaryGridWitnessSet]
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    norm_num
  · intro huniv
    have hmem : (fun _ : Fin 2 ↦ (2 : Fin 3)) ∈ ternaryGridWitnessSet := by
      rw [huniv]
      exact Set.mem_univ _
    rcases mem_ternaryGridWitnessSet_iff.mp hmem with ⟨_, hi⟩ | heq
    · exact absurd hi (by decide)
    · have h21 : (2 : Fin 3) = 1 := congrFun heq 0
      exact absurd h21 (by decide)
  · rw [ternarySubgridWitness_def, ternaryGridWitnessSet_def]
    exact binaryStringCube_subset_avoidingComplSet_union _ _
  · exact ⟨fun _ ↦ 0, by rw [ternarySubgridWitness_def]; exact mem_binaryStringCube_left _ _⟩
  · rw [ternarySubgridWitness_def]
    exact isOddWellConnected_binaryStringCube _ _ fun _ ↦ by decide

/-- The benchmark binary subgrid `ternarySubgridWitness` has cardinality `4`. -/
theorem ncard_ternarySubgridWitness : ternarySubgridWitness.ncard = 4 := by
  let S : Finset (Fin 2 → Fin 3) :=
    Fintype.piFinset fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 3))
  have hS : ternarySubgridWitness = (S : Set (Fin 2 → Fin 3)) := by
    ext x
    simp only [mem_ternarySubgridWitness_iff, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton, S]
  rw [hS, Set.ncard_coe_finset, Fintype.card_piFinset]
  decide

end TernaryGridWitness

end Papers.arxiv_2102_10704

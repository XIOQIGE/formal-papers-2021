module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03703.Defs
public import PaperLib.LinearAlgebra.ExteriorAlgebra.LeftInteriorProduct
public import PaperLib.LinearAlgebra.Matrix.GenericOrthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases

/-!
# Colorful Exterior Algebra, Generic Orthonormal Bases, and Block Interior Products

This module formalizes Section 3.3 (`subsec:col`) of `arXiv:2109.03703` under standard Lean axioms:

1. **Ambient Euclidean space and standard basis**: `stdBasis n` and `euclidBilin n` on
   `LexPartiteVertex n → ℝ`, with symmetry, bijectivity, orthonormality, and positive definiteness
   of `(euclidBilin n).exteriorAlgebra`.
2. **Lexicographic block partition**: `blockSet n i`, pairwise disjointness, inter-block ordering,
   cardinality `n i`, and block-disjoint wedge products without crossing signs.
3. **Colorful and colorful-generic bases**: `IsColorfulBasis n f`, `IsColorfulGeneric n f`,
   `exists_colorful_orthonormal_generic_basis`, and block-minor nonvanishing
   `euclidBilin_exteriorAlgebra_ne_zero_of_isColorfulGeneric`.
4. **Colorful exterior powers**: `colorfulPower n i k`, inclusion in `⋀[ℝ]^k`, and membership of
   colorful basis elements `f.ExteriorAlgebra S` for `S ⊆ blockSet n i`.
5. **Block crossing signs and colorful left interior product**: `blockCrossCount`,
   `crossSign_block_union` (Lemma `l:signs`), `leftInteriorProduct_colorful_prod_exact` and
   `leftInteriorProduct_colorful_prod` (Proposition `p:lip_colorful`), and a concrete `d = 2`
   witness with nontrivial sign `-1`.

## Main declarations

- `Papers.arxiv_2109_03703.stdBasis`, `Papers.arxiv_2109_03703.euclidBilin`,
  `Papers.arxiv_2109_03703.isSymm_euclidBilin`,
  `Papers.arxiv_2109_03703.bijective_euclidBilin`,
  `Papers.arxiv_2109_03703.euclidBilin_stdBasis`,
  `Papers.arxiv_2109_03703.euclidBilin_exteriorAlgebra_self_pos`
- `Papers.arxiv_2109_03703.blockSet`, `Papers.arxiv_2109_03703.mem_blockSet_iff`,
  `Papers.arxiv_2109_03703.pairwise_disjoint_blockSet`, `Papers.arxiv_2109_03703.blockSet_lt`,
  `Papers.arxiv_2109_03703.card_blockSet`, `Papers.arxiv_2109_03703.biUnion_blockSet`
- `Papers.arxiv_2109_03703.IsColorfulBasis`, `Papers.arxiv_2109_03703.IsColorfulGeneric`,
  `Papers.arxiv_2109_03703.exists_colorful_orthonormal_generic_basis`,
  `Papers.arxiv_2109_03703.euclidBilin_exteriorAlgebra_ne_zero_of_isColorfulGeneric`
- `Papers.arxiv_2109_03703.colorfulPower`,
  `Papers.arxiv_2109_03703.colorfulPower_le_exteriorPower`,
  `Papers.arxiv_2109_03703.stdBasis_exteriorAlgebra_mem_colorfulPower`,
  `Papers.arxiv_2109_03703.exteriorAlgebra_mem_colorfulPower_of_isColorfulBasis`
- `Papers.arxiv_2109_03703.blockCrossCount`, `Papers.arxiv_2109_03703.crossSign_block_union`,
  `Papers.arxiv_2109_03703.leftInteriorProduct_colorful_prod_exact`,
  `Papers.arxiv_2109_03703.leftInteriorProduct_colorful_prod`,
  `Papers.arxiv_2109_03703.leftInteriorProduct_colorful_prod_witness`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Section 3.3, lines 656–761):
  - Colorful partition, colorful and colorful-generic bases (lines 657–679): `blockSet`,
    `IsColorfulBasis`, `IsColorfulGeneric`, `exists_colorful_orthonormal_generic_basis`.
  - Colorful exterior powers `⋀^k V_i` (lines 680–685): `colorfulPower`,
    `colorfulPower_le_exteriorPower`, `exteriorAlgebra_mem_colorfulPower_of_isColorfulBasis`.
  - Lemma `l:signs` (lines 689–718): `blockCrossCount`, `crossSign_block_union`.
  - Proposition `p:lip_colorful` (lines 720–761): `leftInteriorProduct_colorful_prod_exact`,
    `leftInteriorProduct_colorful_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2109_03703

open Finset
open scoped Matrix

/-! ### 1. Ambient Euclidean Space, Standard Basis, and Positive Definiteness -/

section EuclideanSpace

/-- Standard basis `(e_v)_{v ∈ N}` of the real vector space `LexPartiteVertex n → ℝ`. -/
noncomputable def stdBasis {d : ℕ} (n : Fin d → ℕ) :
    Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ) :=
  Pi.basisFun ℝ (LexPartiteVertex n)

/-- Definitional unfolding of `stdBasis`. -/
lemma stdBasis_def {d : ℕ} (n : Fin d → ℕ) :
    stdBasis n = Pi.basisFun ℝ (LexPartiteVertex n) := rfl

/-- Standard Euclidean bilinear form on `LexPartiteVertex n → ℝ`, given by the identity matrix. -/
noncomputable def euclidBilin {d : ℕ} (n : Fin d → ℕ) :
    LinearMap.BilinForm ℝ (LexPartiteVertex n → ℝ) :=
  Matrix.toBilin' (1 : Matrix (LexPartiteVertex n) (LexPartiteVertex n) ℝ)

/-- Definitional unfolding of `euclidBilin`. -/
lemma euclidBilin_def {d : ℕ} (n : Fin d → ℕ) :
    euclidBilin n = Matrix.toBilin' (1 : Matrix (LexPartiteVertex n) (LexPartiteVertex n) ℝ) :=
  rfl

/-- Coordinate formula for `euclidBilin n`. -/
theorem euclidBilin_apply {d : ℕ} (n : Fin d → ℕ) (x y : LexPartiteVertex n → ℝ) :
    euclidBilin n x y = ∑ v : LexPartiteVertex n, x v * y v := by
  simp [euclidBilin, Matrix.toBilin'_apply, Matrix.one_apply]

/-- `euclidBilin n` is symmetric. -/
theorem isSymm_euclidBilin {d : ℕ} (n : Fin d → ℕ) : LinearMap.IsSymm (euclidBilin n) :=
  ⟨fun x y ↦ by simp only [euclidBilin_apply, RingHom.id_apply, mul_comm]⟩

/-- `euclidBilin n` is bijective onto `Module.Dual ℝ (LexPartiteVertex n → ℝ)`. -/
theorem bijective_euclidBilin {d : ℕ} (n : Fin d → ℕ) : Function.Bijective (euclidBilin n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun φ v ↦ φ (Pi.single v 1),
    fun x ↦ by ext v; simp [euclidBilin_apply, Pi.single_apply],
    fun φ ↦ LinearMap.ext fun y ↦ ?_⟩
  conv_rhs => rw [← (stdBasis n).sum_repr y]
  simp only [euclidBilin_apply, stdBasis, Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul,
    smul_eq_mul, mul_comm]

/-- Orthonormality of `stdBasis n` with respect to `euclidBilin n`. -/
theorem euclidBilin_stdBasis {d : ℕ} (n : Fin d → ℕ) (u v : LexPartiteVertex n) :
    euclidBilin n (stdBasis n u) (stdBasis n v) = if u = v then 1 else 0 := by
  rw [euclidBilin_apply]
  simp only [stdBasis, Pi.basisFun_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single u (fun _ _ hwu ↦ by simp [hwu]) (fun h ↦ (h (mem_univ u)).elim)]
  simp

/-- Sum-of-squares expansion of `(euclidBilin n).exteriorAlgebra x x` in the standard exterior
basis. -/
theorem euclidBilin_exteriorAlgebra_self_eq_sum_sq {d : ℕ} (n : Fin d → ℕ)
    (x : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :
    (euclidBilin n).exteriorAlgebra x x =
      ∑ S : Finset (LexPartiteVertex n),
        ((euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra S) x) ^ 2 := by
  conv_lhs =>
    rw [(euclidBilin n).eq_sum_exteriorAlgebra_basis_of_orthonormal (stdBasis n)
      (euclidBilin_stdBasis n) x]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    (euclidBilin n).exteriorAlgebra_basis_of_orthonormal (stdBasis n) (euclidBilin_stdBasis n)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_eq_single S (fun _ _ hTS ↦ by simp [hTS]) (fun h ↦ (h (mem_univ S)).elim)]
  simp [sq]

/-- Positive definiteness of `(euclidBilin n).exteriorAlgebra`: every nonzero multivector `x` has
strictly positive squared norm `(euclidBilin n).exteriorAlgebra x x > 0`. -/
theorem euclidBilin_exteriorAlgebra_self_pos {d : ℕ} (n : Fin d → ℕ)
    {x : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)} (hx : x ≠ 0) :
    0 < (euclidBilin n).exteriorAlgebra x x := by
  rw [euclidBilin_exteriorAlgebra_self_eq_sum_sq]
  let c : Finset (LexPartiteVertex n) → ℝ :=
    fun S ↦ (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra S) x
  change 0 < ∑ S : Finset (LexPartiteVertex n), (c S) ^ 2
  have hex : ∃ S : Finset (LexPartiteVertex n), c S ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    rw [(euclidBilin n).eq_sum_exteriorAlgebra_basis_of_orthonormal (stdBasis n)
      (euclidBilin_stdBasis n) x]
    exact Finset.sum_eq_zero fun S _ ↦ by
      rw [show (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra S) x = 0 from hall S,
        zero_smul]
  obtain ⟨S₀, hS₀⟩ := hex
  have hle : (c S₀) ^ 2 ≤ ∑ S : Finset (LexPartiteVertex n), (c S) ^ 2 :=
    Finset.single_le_sum (f := fun S ↦ (c S) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ S₀)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hS₀) hle

/-- `(euclidBilin n).exteriorAlgebra x x = 0` if and only if `x = 0`. -/
theorem euclidBilin_exteriorAlgebra_self_eq_zero_iff {d : ℕ} (n : Fin d → ℕ)
    {x : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)} :
    (euclidBilin n).exteriorAlgebra x x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (ne_of_gt (euclidBilin_exteriorAlgebra_self_pos n hx)) h,
    fun h ↦ by simp [h]⟩

end EuclideanSpace

/-! ### 2. Block Subsets and Lexicographic Block Ordering -/

section BlockSets

/-- The `i`-th vertex part `N_i ⊆ LexPartiteVertex n`. -/
def blockSet {d : ℕ} (n : Fin d → ℕ) (i : Fin d) : Finset (LexPartiteVertex n) :=
  univ.filter fun v : LexPartiteVertex n ↦ (ofLex v).1 = i

/-- Definitional unfolding of `blockSet`. -/
lemma blockSet_def {d : ℕ} (n : Fin d → ℕ) (i : Fin d) :
    blockSet n i = univ.filter fun v : LexPartiteVertex n ↦ (ofLex v).1 = i := rfl

/-- Membership in `blockSet n i`. -/
@[simp, grind =]
lemma mem_blockSet_iff {d : ℕ} {n : Fin d → ℕ} {i : Fin d} {v : LexPartiteVertex n} :
    v ∈ blockSet n i ↔ (ofLex v).1 = i := by
  simp [blockSet]

/-- Order embedding of `Fin (n i)` as the `i`-th block `blockSet n i`. -/
def blockEmb {d : ℕ} (n : Fin d → ℕ) (i : Fin d) : Fin (n i) ↪o LexPartiteVertex n :=
  OrderEmbedding.ofStrictMono (fun a ↦ toLex (⟨i, a⟩ : PartiteVertex n)) fun _ _ hab ↦
    Sigma.Lex.right _ _ hab

/-- Evaluation of `blockEmb n i`. -/
@[simp]
lemma blockEmb_apply {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (a : Fin (n i)) :
    blockEmb n i a = toLex (⟨i, a⟩ : PartiteVertex n) := rfl

/-- `blockSet n i` is the image of `univ : Finset (Fin (n i))` under `blockEmb n i`. -/
lemma map_blockEmb_univ {d : ℕ} (n : Fin d → ℕ) (i : Fin d) :
    (univ : Finset (Fin (n i))).map (blockEmb n i).toEmbedding = blockSet n i := by
  ext v
  simp only [mem_map, mem_univ, true_and, mem_blockSet_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hv ↦ ?_⟩
  rcases v with ⟨k, a⟩
  change k = i at hv; subst hv; exact ⟨a, rfl⟩

/-- Distinct blocks `blockSet n i` and `blockSet n j` are disjoint. -/
theorem pairwise_disjoint_blockSet {d : ℕ} (n : Fin d → ℕ) :
    Pairwise (Function.onFun Disjoint (blockSet n)) := by
  intro i j hij
  change Disjoint (blockSet n i) (blockSet n j)
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((mem_blockSet_iff.mp hvi).symm.trans (mem_blockSet_iff.mp hvj))

/-- If `i < j`, then every vertex in `blockSet n i` strictly precedes every vertex in
`blockSet n j`. -/
theorem blockSet_lt {d : ℕ} {n : Fin d → ℕ} {i j : Fin d} (hij : i < j)
    {u v : LexPartiteVertex n} (hu : u ∈ blockSet n i) (hv : v ∈ blockSet n j) :
    u < v := by
  rcases u with ⟨i', a⟩; rcases v with ⟨j', b⟩
  have hi : i' = i := mem_blockSet_iff.mp hu
  have hj : j' = j := mem_blockSet_iff.mp hv
  subst hi hj; exact Sigma.Lex.left _ _ hij

/-- The `i`-th block `blockSet n i` has cardinality `n i`. -/
@[simp]
theorem card_blockSet {d : ℕ} (n : Fin d → ℕ) (i : Fin d) : #(blockSet n i) = n i := by
  rw [← map_blockEmb_univ, card_map, card_univ, Fintype.card_fin]

/-- The disjoint union of all blocks `blockSet n i` covers `univ`. -/
@[simp]
theorem biUnion_blockSet {d : ℕ} (n : Fin d → ℕ) :
    (univ : Finset (Fin d)).biUnion (blockSet n) = univ := by
  ext v; simp

/-- Every subset `U ⊆ LexPartiteVertex n` decomposes as the disjoint union of its block
intersections `U ∩ blockSet n i`. -/
theorem biUnion_inter_blockSet {d : ℕ} {n : Fin d → ℕ} (U : Finset (LexPartiteVertex n)) :
    (univ : Finset (Fin d)).biUnion (fun i ↦ U ∩ blockSet n i) = U := by
  ext v; simp

/-- Restricting a union of block-supported sets `S j ⊆ blockSet n j` to block `i` recovers `S i`. -/
theorem biUnion_inter_blockSet_of_subset {d : ℕ} {n : Fin d → ℕ}
    {S : Fin d → Finset (LexPartiteVertex n)} (hS : ∀ i, S i ⊆ blockSet n i) (i : Fin d) :
    (univ.biUnion S) ∩ blockSet n i = S i := by
  ext v
  simp only [mem_inter, mem_biUnion, mem_univ, true_and]
  refine ⟨fun ⟨⟨j, hvj⟩, hvi⟩ ↦ ?_, fun hv ↦ ⟨⟨i, hv⟩, hS i hv⟩⟩
  have hji : j = i := (mem_blockSet_iff.mp (hS j hvj)).symm.trans (mem_blockSet_iff.mp hvi)
  exact hji ▸ hvj

private lemma list_ofFn_foldr_union {α : Type*} [DecidableEq α] :
    ∀ {ℓ : ℕ} (S : Fin ℓ → Finset α),
      (List.ofFn S).foldr (· ∪ ·) ∅ = (univ : Finset (Fin ℓ)).biUnion S
  | 0, _ => by simp
  | ℓ + 1, S => by
    rw [List.ofFn_succ, List.foldr_cons, list_ofFn_foldr_union (fun j : Fin ℓ ↦ S j.succ)]
    ext x; simp [Fin.exists_fin_succ]

private lemma crossCount_eq_zero_of_lt {ι : Type*} [LinearOrder ι] {A B : Finset ι}
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : Finset.crossCount A B = 0 := by
  rw [Finset.crossCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  exact not_lt.mpr (le_of_lt (h p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2))

private lemma listCrossSign_ofFn_of_lt {ι : Type*} [LinearOrder ι] :
    ∀ {ℓ : ℕ} (S : Fin ℓ → Finset ι),
      (∀ i j : Fin ℓ, i < j → ∀ u ∈ S i, ∀ v ∈ S j, u < v) →
      Finset.listCrossSign (List.ofFn S) = 1
  | 0, _, _ => by simp
  | ℓ + 1, S, hlt => by
    rw [List.ofFn_succ, Finset.listCrossSign_cons,
      listCrossSign_ofFn_of_lt (fun j : Fin ℓ ↦ S j.succ)
        (fun i j hij ↦ hlt i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)),
      mul_one, Finset.crossSign_def, list_ofFn_foldr_union, crossCount_eq_zero_of_lt, pow_zero]
    intro u hu v hv
    obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hv
    exact hlt 0 j.succ (Fin.succ_pos j) u hu v hvj

/-- Ordered wedge product of exterior basis elements supported in distinct blocks `blockSet n i`:
since the blocks are ordered strictly by index `i : Fin d`, the iterated crossing sign is `+1`. -/
theorem prod_ofFn_exteriorAlgebra_of_subset_blockSet {d : ℕ} {n : Fin d → ℕ}
    (b : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    {S : Fin d → Finset (LexPartiteVertex n)} (hS : ∀ i, S i ⊆ blockSet n i) :
    (List.ofFn fun i : Fin d ↦ b.ExteriorAlgebra (S i)).prod =
      b.ExteriorAlgebra ((univ : Finset (Fin d)).biUnion S) := by
  have hmap : (List.ofFn fun i : Fin d ↦ b.ExteriorAlgebra (S i)) =
      (List.ofFn S).map b.ExteriorAlgebra := by rw [List.map_ofFn]; rfl
  have hpair : (List.ofFn S).Pairwise Disjoint :=
    List.pairwise_ofFn.mpr fun i j hij ↦ (pairwise_disjoint_blockSet n hij.ne).mono (hS i) (hS j)
  have hsign : Finset.listCrossSign (List.ofFn S) = 1 :=
    listCrossSign_ofFn_of_lt S fun i j hij u hu v hv ↦ blockSet_lt hij (hS i hu) (hS j hv)
  rw [hmap, b.prod_map_exteriorAlgebra_of_pairwise_disjoint (List.ofFn S) hpair, hsign,
    Units.val_one, one_smul]
  congr 1
  rw [list_ofFn_foldr_union]
  ext x; simp

end BlockSets

/-! ### 3. Colorful and Colorful-Generic Orthonormal Bases -/

section ColorfulBasis

/-- A basis `f` of `LexPartiteVertex n → ℝ` is **colorful** if its transition matrix from
`stdBasis n` is block-diagonal with respect to the partition into `blockSet n i`. -/
def IsColorfulBasis {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)) : Prop :=
  ∀ u v : LexPartiteVertex n, (ofLex u).1 ≠ (ofLex v).1 → (stdBasis n).repr (f u) v = 0

/-- Definitional unfolding of `IsColorfulBasis`. -/
lemma isColorfulBasis_def {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)) :
    IsColorfulBasis n f =
      ∀ u v : LexPartiteVertex n, (ofLex u).1 ≠ (ofLex v).1 → (stdBasis n).repr (f u) v = 0 :=
  rfl

/-- Characterization of `IsColorfulBasis`. -/
@[simp, grind =]
lemma isColorfulBasis_iff {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)} :
    IsColorfulBasis n f ↔
      ∀ u v : LexPartiteVertex n, (ofLex u).1 ≠ (ofLex v).1 → (stdBasis n).repr (f u) v = 0 :=
  Iff.rfl

/-- A basis `f` of `LexPartiteVertex n → ℝ` is **colorful generic** if for every part `i : Fin d`,
the `i`-th diagonal block of its transition matrix from `stdBasis n` has all minors nonzero. -/
def IsColorfulGeneric {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)) : Prop :=
  ∀ i : Fin d,
    PaperLib.Matrix.HasAllMinorsNeZero (Matrix.of fun a b : Fin (n i) ↦
      (stdBasis n).repr (f (toLex ⟨i, a⟩)) (toLex ⟨i, b⟩))

/-- Definitional unfolding of `IsColorfulGeneric`. -/
lemma isColorfulGeneric_def {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)) :
    IsColorfulGeneric n f =
      ∀ i : Fin d,
        PaperLib.Matrix.HasAllMinorsNeZero (Matrix.of fun a b : Fin (n i) ↦
          (stdBasis n).repr (f (toLex ⟨i, a⟩)) (toLex ⟨i, b⟩)) :=
  rfl

/-- Characterization of `IsColorfulGeneric`. -/
@[simp, grind =]
lemma isColorfulGeneric_iff {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)} :
    IsColorfulGeneric n f ↔
      ∀ i : Fin d,
        PaperLib.Matrix.HasAllMinorsNeZero (Matrix.of fun a b : Fin (n i) ↦
          (stdBasis n).repr (f (toLex ⟨i, a⟩)) (toLex ⟨i, b⟩)) :=
  Iff.rfl

/-- **Existence of a colorful orthonormal generic basis** (`arXiv:2109.03703`, Section 3.3):
for every `d` and part sizes `n : Fin d → ℕ`, there exists a basis `f` of `LexPartiteVertex n → ℝ`
that is simultaneously orthonormal with respect to `euclidBilin n`, colorful, and colorful
generic. -/
theorem exists_colorful_orthonormal_generic_basis {d : ℕ} (n : Fin d → ℕ) :
    ∃ f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ),
      (∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0) ∧
        IsColorfulBasis n f ∧ IsColorfulGeneric n f := by
  choose U hU_orth hU_gen using
    fun i : Fin d ↦ PaperLib.Matrix.exists_orthogonalGroup_hasAllMinorsNeZero (K := ℝ) (n i)
  let M : Matrix (LexPartiteVertex n) (LexPartiteVertex n) ℝ :=
    Matrix.of fun u v ↦
      if h : (ofLex u).1 = (ofLex v).1 then
        U (ofLex u).1 (ofLex u).2 (h ▸ (ofLex v).2)
      else 0
  have hM_mul : M * Mᵀ = 1 := by
    ext u w
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective w
    by_cases hij : i = j
    · subst hij
      have hsum :
          (∑ v : LexPartiteVertex n, M (toLex ⟨i, a⟩) v * Mᵀ v (toLex ⟨i, b⟩)) =
            ∑ c : Fin (n i), U i a c * (U i)ᵀ c b := by
        rw [← Finset.sum_subset (Finset.subset_univ (blockSet n i))]
        · rw [← map_blockEmb_univ, Finset.sum_map]
          exact Finset.sum_congr rfl fun c _ ↦ by simp [M]
        · intro v _ hv
          have hne : i ≠ (ofLex v).1 := fun h ↦ hv (mem_blockSet_iff.mpr h.symm)
          simp [M, hne]
      rw [hsum, ← Matrix.mul_apply]
      have hUi : U i * (U i)ᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp (hU_orth i))
      rw [hUi, Matrix.one_apply]
      have hiff : a = b ↔ (toLex (⟨i, a⟩ : PartiteVertex n)) = toLex (⟨i, b⟩ : PartiteVertex n) :=
        ⟨fun h ↦ h ▸ rfl, fun h ↦ by simpa using h⟩
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
      · simp only [hab, mt hiff.mpr hab, ↓reduceIte]
    · have hzero : (∑ v : LexPartiteVertex n, M (toLex ⟨i, a⟩) v * Mᵀ v (toLex ⟨j, b⟩)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          by_cases hvi : i = (ofLex v).1
          · simp [M, show j ≠ (ofLex v).1 from fun h ↦ hij (hvi.trans h.symm)]
          · simp [M, hvi]
      have hne : (toLex (⟨i, a⟩ : PartiteVertex n)) ≠ toLex (⟨j, b⟩ : PartiteVertex n) :=
        fun h ↦ hij (congrArg (fun x : LexPartiteVertex n ↦ (ofLex x).1) h)
      rw [hzero, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have hM_mul' : Mᵀ * M = 1 := by
    have hM_orth : M ∈ Matrix.unitaryGroup (LexPartiteVertex n) ℝ :=
      Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hM_mul)
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM_orth
  let e : (LexPartiteVertex n → ℝ) ≃ₗ[ℝ] (LexPartiteVertex n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Mᵀ) (Matrix.toLin' M)
      (by rw [← Matrix.toLin'_mul, hM_mul', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hM_mul, Matrix.toLin'_one])
  let f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ) := (stdBasis n).map e
  have hf_apply : ∀ u v : LexPartiteVertex n, f u v = M u v := fun u v ↦ by
    have hfe : f u = Matrix.toLin' Mᵀ (Pi.single u 1) := by
      simp [f, stdBasis, e]
    rw [hfe, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single u (fun _ _ hwu ↦ by simp [hwu])
        (fun h ↦ (h (mem_univ u)).elim)]
    simp
  have hf_repr : ∀ u v : LexPartiteVertex n, (stdBasis n).repr (f u) v = M u v :=
    fun u v ↦ by simpa [stdBasis] using hf_apply u v
  refine ⟨f, ?_, fun u v huv ↦ by simp [hf_repr, M, huv], fun i ↦ ?_⟩
  · intro u w
    rw [euclidBilin_apply]
    have hdot : (∑ v : LexPartiteVertex n, f u v * f w v) = (M * Mᵀ) u w := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hf_apply, hf_apply, Matrix.transpose_apply]
    rw [hdot, hM_mul, Matrix.one_apply]
  · have hblock :
        (Matrix.of fun a b : Fin (n i) ↦
          (stdBasis n).repr (f (toLex ⟨i, a⟩)) (toLex ⟨i, b⟩)) = U i := by
      ext a b; simp [hf_repr, M]
    rw [hblock]
    intro k row col
    exact hU_gen i row col

private lemma orderEmbOfFin_eq_blockEmb {d k : ℕ} {n : Fin d → ℕ} {i : Fin d}
    {S : Finset (LexPartiteVertex n)} (hS : S ⊆ blockSet n i) (hSk : #S = k) :
    ∃ S' : Finset (Fin (n i)), ∃ hS'k : #S' = k,
      S.orderEmbOfFin hSk = (S'.orderEmbOfFin hS'k).trans (blockEmb n i) := by
  let S' : Finset (Fin (n i)) := univ.filter fun a ↦ blockEmb n i a ∈ S
  have hmap : S'.map (blockEmb n i).toEmbedding = S := by
    ext v
    simp only [S', mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hv ↦ ?_⟩
    have hv' : v ∈ blockSet n i := hS hv
    rcases v with ⟨j, a⟩
    have hji : j = i := mem_blockSet_iff.mp hv'
    subst hji; exact ⟨a, hv, rfl⟩
  have hS'k : #S' = k := by rw [← hSk, ← hmap, card_map]
  refine ⟨S', hS'k, (Finset.orderEmbOfFin_unique' hSk fun j ↦ ?_).symm⟩
  have hj : ((S'.orderEmbOfFin hS'k).trans (blockEmb n i)) j ∈
      S'.map (blockEmb n i).toEmbedding :=
    mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem S' hS'k j, rfl⟩
  exact hmap ▸ hj

/-- **Block-minor nonvanishing**: if `f` is colorful generic and `S, T ⊆ blockSet n i` have the
same cardinality, then `(euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra S)
((stdBasis n).ExteriorAlgebra T) ≠ 0`. -/
theorem euclidBilin_exteriorAlgebra_ne_zero_of_isColorfulGeneric {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf : IsColorfulGeneric n f) {i : Fin d} {S T : Finset (LexPartiteVertex n)}
    (hS : S ⊆ blockSet n i) (hT : T ⊆ blockSet n i) (hST : #S = #T) :
    (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra S) ((stdBasis n).ExteriorAlgebra T) ≠ 0 := by
  rw [(euclidBilin n).exteriorAlgebra_basis_eq_det_submatrix (stdBasis n) f
    (euclidBilin_stdBasis n) hST]
  obtain ⟨S', hS'card, hS'emb⟩ := orderEmbOfFin_eq_blockEmb hS (rfl : #S = #S)
  obtain ⟨T', hT'card, hT'emb⟩ := orderEmbOfFin_eq_blockEmb hT hST.symm
  have hS'T' : #S' = #T' := hS'card.trans hT'card.symm
  let A : Matrix (Fin (n i)) (Fin (n i)) ℝ :=
    Matrix.of fun a b : Fin (n i) ↦ (stdBasis n).repr (f (toLex ⟨i, a⟩)) (toLex ⟨i, b⟩)
  let e : Fin #S ≃ Fin #S' := (Fin.castOrderIso hS'card.symm).toEquiv
  have hsub :
      (Matrix.of fun v w ↦ (stdBasis n).repr (f v) w).submatrix
          (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm) =
        (A.submatrix (S'.orderEmbOfFin rfl) (T'.orderEmbOfFin hS'T'.symm)).submatrix e e := by
    have hS'cast : S'.orderEmbOfFin hS'card =
        (Fin.castOrderIso hS'card.symm).toOrderEmbedding.trans (S'.orderEmbOfFin rfl) :=
      (Finset.orderEmbOfFin_unique' hS'card fun _ ↦ Finset.orderEmbOfFin_mem S' rfl _).symm
    have hT'cast : T'.orderEmbOfFin hT'card =
        (Fin.castOrderIso hS'card.symm).toOrderEmbedding.trans (T'.orderEmbOfFin hS'T'.symm) :=
      (Finset.orderEmbOfFin_unique' hT'card fun _ ↦
        Finset.orderEmbOfFin_mem T' hS'T'.symm _).symm
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, A, hS'emb, hT'emb, hS'cast, hT'cast,
      RelEmbedding.trans_apply, e]
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]
  exact PaperLib.Matrix.HasAllMinorsNeZero.det_submatrix_orderEmbOfFin_ne_zero (hf i) hS'T'

/-- If `f` is colorful, `T ⊆ blockSet n i`, and `S` is not contained in `blockSet n i`, then the
exterior pairing `(euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra S)
((stdBasis n).ExteriorAlgebra T)` vanishes. -/
theorem euclidBilin_exteriorAlgebra_eq_zero_of_not_subset_blockSet {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf : IsColorfulBasis n f) {i : Fin d} {S T : Finset (LexPartiteVertex n)}
    (hT : T ⊆ blockSet n i) (hS : ¬ S ⊆ blockSet n i) :
    (euclidBilin n).exteriorAlgebra (f.ExteriorAlgebra S) ((stdBasis n).ExteriorAlgebra T) = 0 := by
  by_cases hST : #S = #T
  · rw [(euclidBilin n).exteriorAlgebra_basis_eq_det_submatrix (stdBasis n) f
      (euclidBilin_stdBasis n) hST]
    obtain ⟨u, huS, hu_not⟩ := Finset.not_subset.mp hS
    let r₀ : Fin #S := (S.orderIsoOfFin rfl).symm ⟨u, huS⟩
    have hr₀ : S.orderEmbOfFin rfl r₀ = u :=
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨u, huS⟩)
    refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun c ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hr₀]
    have hvT : T.orderEmbOfFin hST.symm c ∈ blockSet n i :=
      hT (Finset.orderEmbOfFin_mem T hST.symm c)
    exact hf u _ fun heq ↦
      hu_not (mem_blockSet_iff.mpr (heq.trans (mem_blockSet_iff.mp hvT)))
  · exact (euclidBilin n).exteriorAlgebra_basis_basis_of_card_ne f (stdBasis n) hST

end ColorfulBasis

/-! ### 4. Colorful Exterior Powers -/

section ColorfulPower

/-- The `k`-th colorful exterior power `⋀^k V_i ⊆ ⋀ V`: the span of `(stdBasis n).ExteriorAlgebra S`
over `k`-element subsets `S ⊆ blockSet n i`. -/
noncomputable def colorfulPower {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    Submodule ℝ (_root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :=
  Submodule.span ℝ {x | ∃ S ⊆ blockSet n i, #S = k ∧ x = (stdBasis n).ExteriorAlgebra S}

/-- Definitional unfolding of `colorfulPower`. -/
lemma colorfulPower_def {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    colorfulPower n i k =
      Submodule.span ℝ {x | ∃ S ⊆ blockSet n i, #S = k ∧ x = (stdBasis n).ExteriorAlgebra S} :=
  rfl

/-- Every colorful exterior power `colorfulPower n i k` is contained in `⋀[ℝ]^k`. -/
theorem colorfulPower_le_exteriorPower {d : ℕ} (n : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    colorfulPower n i k ≤ ⋀[ℝ]^k (LexPartiteVertex n → ℝ) :=
  Submodule.span_le.mpr fun _ ⟨S, _, hSk, hx⟩ ↦
    hx ▸ hSk ▸ (stdBasis n).exteriorAlgebra_mem_exteriorPower S

/-- Every standard exterior basis element indexed by `S ⊆ blockSet n i` belongs to
`colorfulPower n i (#S)`. -/
theorem stdBasis_exteriorAlgebra_mem_colorfulPower {d : ℕ} {n : Fin d → ℕ} {i : Fin d}
    {S : Finset (LexPartiteVertex n)} (hS : S ⊆ blockSet n i) :
    (stdBasis n).ExteriorAlgebra S ∈ colorfulPower n i (#S) :=
  Submodule.subset_span ⟨S, hS, rfl, rfl⟩

/-- Every colorful exterior basis element `f.ExteriorAlgebra S` with `S ⊆ blockSet n i` belongs
to `colorfulPower n i (#S)`. -/
theorem exteriorAlgebra_mem_colorfulPower_of_isColorfulBasis {d : ℕ} {n : Fin d → ℕ} {i : Fin d}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf : IsColorfulBasis n f) {S : Finset (LexPartiteVertex n)} (hS : S ⊆ blockSet n i) :
    f.ExteriorAlgebra S ∈ colorfulPower n i (#S) := by
  rw [(stdBasis n).exteriorAlgebra_eq_sum_det_submatrix_powersetCard f S]
  refine Submodule.sum_mem _ fun T _ ↦ ?_
  by_cases hT : T.1 ⊆ blockSet n i
  · refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨T.1, hT, T.2, rfl⟩
  · obtain ⟨w, hwT, hw_not⟩ := Finset.not_subset.mp hT
    let c₀ : Fin #S := (T.1.orderIsoOfFin T.2).symm ⟨w, hwT⟩
    have hc₀ : T.1.orderEmbOfFin T.2 c₀ = w :=
      congrArg Subtype.val ((T.1.orderIsoOfFin T.2).apply_symm_apply ⟨w, hwT⟩)
    have hdet :
        ((Matrix.of fun v w' ↦ (stdBasis n).repr (f v) w').submatrix
          (S.orderEmbOfFin rfl) (T.1.orderEmbOfFin T.2)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero c₀ fun r ↦ ?_
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hc₀]
      have hvS : S.orderEmbOfFin rfl r ∈ blockSet n i := hS (Finset.orderEmbOfFin_mem S rfl r)
      exact hf _ w fun heq ↦
        hw_not (mem_blockSet_iff.mpr (heq.symm.trans (mem_blockSet_iff.mp hvS)))
    rw [hdet, zero_smul]
    exact Submodule.zero_mem _

end ColorfulPower

/-! ### 5. Block Crossing Signs (Lemma `l:signs`) and Colorful Left Interior Product
(Proposition `p:lip_colorful`) -/

section BlockSignsAndInteriorProduct

/-- Inter-block crossing count `∑_{i} ∑_{j < i} u_i t_j` depending only on the block sizes
`u, t : Fin d → ℕ`. -/
def blockCrossCount {d : ℕ} (u t : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, ∑ j ∈ univ.filter (· < i), u i * t j

/-- Definitional unfolding of `blockCrossCount`. -/
lemma blockCrossCount_def {d : ℕ} (u t : Fin d → ℕ) :
    blockCrossCount u t = ∑ i : Fin d, ∑ j ∈ univ.filter (· < i), u i * t j := rfl

private lemma crossCount_biUnion_left {ι α : Type*} [LinearOrder ι] [DecidableEq ι]
    (s : Finset α) (f : α → Finset ι) (hf : (s : Set α).PairwiseDisjoint f) (T : Finset ι) :
    Finset.crossCount (s.biUnion f) T = ∑ a ∈ s, Finset.crossCount (f a) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hf
    have hdisj : Disjoint (f a) (s.biUnion f) :=
      Finset.disjoint_left.mpr fun x hxa hxbi ↦ by
        rcases mem_biUnion.mp hxbi with ⟨b, hb, hxb⟩
        exact Finset.disjoint_left.mp (hf.2 b hb fun h ↦ ha (h ▸ hb)) hxa hxb
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← ih hf.1]
    convert Finset.crossCount_union_left (S₁ := f a) (S₂ := s.biUnion f) (T := T) hdisj

private lemma crossCount_biUnion_right {ι α : Type*} [LinearOrder ι] [DecidableEq ι]
    (S : Finset ι) (s : Finset α) (g : α → Finset ι) (hg : (s : Set α).PairwiseDisjoint g) :
    Finset.crossCount S (s.biUnion g) = ∑ a ∈ s, Finset.crossCount S (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hg
    have hdisj : Disjoint (g a) (s.biUnion g) :=
      Finset.disjoint_left.mpr fun x hxa hxbi ↦ by
        rcases mem_biUnion.mp hxbi with ⟨b, hb, hxb⟩
        exact Finset.disjoint_left.mp (hg.2 b hb fun h ↦ ha (h ▸ hb)) hxa hxb
    rw [Finset.biUnion_insert, Finset.sum_insert ha, ← ih hg.1]
    convert Finset.crossCount_union_right (S := S) (T₁ := g a) (T₂ := s.biUnion g) hdisj

private lemma crossCount_eq_card_mul_of_gt {ι : Type*} [LinearOrder ι] {A B : Finset ι}
    (h : ∀ a ∈ A, ∀ b ∈ B, b < a) : Finset.crossCount A B = #A * #B := by
  rw [Finset.crossCount_def, Finset.filter_eq_self.mpr fun p hp ↦
    h p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2, card_product]

/-- Additive block decomposition of `Finset.crossCount` on `LexPartiteVertex n`. -/
theorem crossCount_block_union {d : ℕ} {n : Fin d → ℕ}
    (U T : Finset (LexPartiteVertex n)) :
    Finset.crossCount U T =
      blockCrossCount (fun i ↦ #(U ∩ blockSet n i)) (fun i ↦ #(T ∩ blockSet n i)) +
        ∑ i : Fin d, Finset.crossCount (U ∩ blockSet n i) (T ∩ blockSet n i) := by
  have hU_disj : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
      (fun i ↦ U ∩ blockSet n i) := fun i _ j _ hij ↦
    (pairwise_disjoint_blockSet n hij).mono inter_subset_right inter_subset_right
  have hT_disj : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
      (fun i ↦ T ∩ blockSet n i) := fun i _ j _ hij ↦
    (pairwise_disjoint_blockSet n hij).mono inter_subset_right inter_subset_right
  conv_lhs => rw [← biUnion_inter_blockSet U, ← biUnion_inter_blockSet T]
  rw [crossCount_biUnion_left _ _ hU_disj]
  simp_rw [crossCount_biUnion_right _ _ _ hT_disj]
  rw [blockCrossCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (mem_univ i), add_comm]
  congr 1
  rw [← Finset.sum_subset (s₁ := univ.filter (· < i)) (s₂ := univ.erase i)]
  · exact Finset.sum_congr rfl fun j hj ↦ crossCount_eq_card_mul_of_gt fun _ ha _ hb ↦
      blockSet_lt (mem_filter.mp hj).2 (mem_inter.mp hb).2 (mem_inter.mp ha).2
  · exact fun j hj ↦ mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ j⟩
  · intro j hj hjnot
    have hlt : i < j := by
      have hge : i ≤ j := not_lt.mp fun h ↦ hjnot (Finset.mem_filter.mpr ⟨mem_univ j, h⟩)
      exact lt_of_le_of_ne hge (Finset.mem_erase.mp hj).1.symm
    exact crossCount_eq_zero_of_lt fun _ ha _ hb ↦
      blockSet_lt hlt (mem_inter.mp ha).2 (mem_inter.mp hb).2

/-- **Lemma `l:signs`** (`arXiv:2109.03703`, Section 3.3): the crossing sign `Finset.crossSign U T`
factors as `(-1)^c * ∏ i, Finset.crossSign (U ∩ blockSet n i) (T ∩ blockSet n i)`, where
`c = blockCrossCount (fun i ↦ #(U ∩ blockSet n i)) (fun i ↦ #(T ∩ blockSet n i))` depends only on
the block sizes (and holds unconditionally for all `U, T`, in particular for disjoint `U, T`). -/
theorem crossSign_block_union {d : ℕ} {n : Fin d → ℕ}
    (U T : Finset (LexPartiteVertex n)) :
    Finset.crossSign U T =
      (-1 : ℤˣ) ^ blockCrossCount (fun i ↦ #(U ∩ blockSet n i)) (fun i ↦ #(T ∩ blockSet n i)) *
        ∏ i : Fin d, Finset.crossSign (U ∩ blockSet n i) (T ∩ blockSet n i) := by
  rw [Finset.crossSign_def, crossCount_block_union, pow_add, ← Finset.prod_pow_eq_pow_sum]
  rfl

private lemma forall_mem_span_pi {d : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    (S : Fin d → Set A) (P : (Fin d → A) → Prop)
    (h0 : ∀ (x : Fin d → A) (i : Fin d), P (Function.update x i 0))
    (hadd : ∀ (x : Fin d → A) (i : Fin d) (a b : A),
      P (Function.update x i a) → P (Function.update x i b) → P (Function.update x i (a + b)))
    (hsmul : ∀ (x : Fin d → A) (i : Fin d) (c : ℝ) (a : A),
      P (Function.update x i a) → P (Function.update x i (c • a)))
    (hbase : ∀ x : Fin d → A, (∀ i, x i ∈ S i) → P x)
    (x : Fin d → A) (hx : ∀ i, x i ∈ Submodule.span ℝ (S i)) :
    P x := by
  have hstep : ∀ k ≤ d, ∀ y : Fin d → A,
      (∀ i : Fin d, i.1 < k → y i ∈ Submodule.span ℝ (S i)) →
      (∀ i : Fin d, k ≤ i.1 → y i ∈ S i) → P y := by
    intro k hk
    induction k with
    | zero => exact fun y _ hy ↦ hbase y fun i ↦ hy i (Nat.zero_le _)
    | succ k ih =>
      intro y hlo hhi
      let i₀ : Fin d := ⟨k, hk⟩
      have hupd : P (Function.update y i₀ (y i₀)) := by
        refine Submodule.span_induction (p := fun a _ ↦ P (Function.update y i₀ a))
          (fun a ha ↦ ?_) (h0 y i₀) (fun a b _ _ ha hb ↦ hadd y i₀ a b ha hb)
          (fun c a _ ha ↦ hsmul y i₀ c a ha) (hlo i₀ (Nat.lt_succ_self k))
        refine ih (Nat.le_of_succ_le hk) (Function.update y i₀ a) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · rw [Function.update_of_ne (fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h))]
          exact hlo i (Nat.lt_succ_of_lt hi)
        · by_cases heq : i = i₀
          · subst heq; simpa using ha
          · rw [Function.update_of_ne heq]
            exact hhi i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun h ↦ heq (Fin.ext h.symm)))
      rwa [Function.update_eq_self] at hupd
  exact hstep d le_rfl x (fun i _ ↦ hx i) (fun i hi ↦ (not_le.mpr i.isLt hi).elim)

private lemma update_succ_comp {ℓ : ℕ} {A : Type*} (x : Fin (ℓ + 1) → A) (j : Fin ℓ) (z : A) :
    (fun k : Fin ℓ ↦ Function.update x j.succ z k.succ) =
      Function.update (fun k : Fin ℓ ↦ x k.succ) j z := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, (Fin.succ_injective _).ne hkj]

private lemma list_ofFn_prod_update_zero {A : Type*} [Semiring A] :
    ∀ {ℓ : ℕ} (x : Fin ℓ → A) (i : Fin ℓ),
      (List.ofFn (Function.update x i 0)).prod = 0
  | 0, _, i => Fin.elim0 i
  | ℓ + 1, x, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [List.ofFn_succ, List.prod_cons, Function.update_self, zero_mul]
    · rw [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        update_succ_comp, list_ofFn_prod_update_zero, mul_zero]

private lemma list_ofFn_prod_update_add {A : Type*} [Semiring A] :
    ∀ {ℓ : ℕ} (x : Fin ℓ → A) (i : Fin ℓ) (a b : A),
      (List.ofFn (Function.update x i (a + b))).prod =
        (List.ofFn (Function.update x i a)).prod + (List.ofFn (Function.update x i b)).prod
  | 0, _, i, _, _ => Fin.elim0 i
  | ℓ + 1, x, i, a, b => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _), add_mul]
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        update_succ_comp, list_ofFn_prod_update_add, mul_add]

private lemma list_ofFn_prod_update_smul {A : Type*} [Semiring A] [Algebra ℝ A] :
    ∀ {ℓ : ℕ} (x : Fin ℓ → A) (i : Fin ℓ) (c : ℝ) (a : A),
      (List.ofFn (Function.update x i (c • a))).prod =
        c • (List.ofFn (Function.update x i a)).prod
  | 0, _, i, _, _ => Fin.elim0 i
  | ℓ + 1, x, i, c, a => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero _), smul_mul_assoc]
    · simp only [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        update_succ_comp, list_ofFn_prod_update_smul, mul_smul_comm]

private lemma list_ofFn_prod_zsmul {A : Type*} [Ring A] :
    ∀ {ℓ : ℕ} (c : Fin ℓ → ℤ) (x : Fin ℓ → A),
      (List.ofFn fun i ↦ c i • x i).prod = (∏ i : Fin ℓ, c i) • (List.ofFn x).prod
  | 0, _, _ => by simp
  | ℓ + 1, c, x => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_zsmul, Fin.prod_univ_succ,
      List.ofFn_succ, List.prod_cons, smul_mul_smul_comm]

private lemma leftInteriorProduct_colorful_prod_basis {d : ℕ} {n : Fin d → ℕ}
    (t s : Fin d → ℕ) (T S : Fin d → Finset (LexPartiteVertex n))
    (hT : ∀ i, T i ⊆ blockSet n i) (hTcard : ∀ i, #(T i) = t i)
    (hS : ∀ i, S i ⊆ blockSet n i) (hScard : ∀ i, #(S i) = s i) :
    (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
        (List.ofFn fun i ↦ (stdBasis n).ExteriorAlgebra (T i)).prod
        (List.ofFn fun i ↦ (stdBasis n).ExteriorAlgebra (S i)).prod =
      ((-1 : ℤˣ) ^ blockCrossCount (fun i ↦ s i - t i) t : ℤ) •
        (List.ofFn fun i ↦
          (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
            ((stdBasis n).ExteriorAlgebra (T i)) ((stdBasis n).ExteriorAlgebra (S i))).prod := by
  rw [prod_ofFn_exteriorAlgebra_of_subset_blockSet (stdBasis n) hT,
    prod_ofFn_exteriorAlgebra_of_subset_blockSet (stdBasis n) hS,
    (euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
      (isSymm_euclidBilin n) (stdBasis n) (euclidBilin_stdBasis n)]
  simp_rw [(euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
    (isSymm_euclidBilin n) (stdBasis n) (euclidBilin_stdBasis n)]
  by_cases hsub : ∀ i : Fin d, T i ⊆ S i
  · have hUsub : (univ : Finset (Fin d)).biUnion T ⊆ univ.biUnion S :=
      Finset.biUnion_mono fun i _ ↦ hsub i
    have hsdiff_eq :
        (univ : Finset (Fin d)).biUnion S \ univ.biUnion T = univ.biUnion fun i ↦ S i \ T i := by
      ext v; simp only [mem_sdiff, mem_biUnion, mem_univ, true_and]
      refine ⟨fun ⟨⟨i, hvi⟩, hvT⟩ ↦ ⟨i, hvi, fun h ↦ hvT ⟨i, h⟩⟩,
        fun ⟨i, hvS, hvT⟩ ↦ ⟨⟨i, hvS⟩, fun ⟨j, hvTj⟩ ↦ hvT ?_⟩⟩
      have hji : j = i :=
        (mem_blockSet_iff.mp (hT j hvTj)).symm.trans (mem_blockSet_iff.mp (hS i hvS))
      exact hji ▸ hvTj
    have hST_sub : ∀ i : Fin d, S i \ T i ⊆ blockSet n i := fun i ↦ sdiff_subset.trans (hS i)
    have hUinter : ∀ i : Fin d, (univ.biUnion S \ univ.biUnion T) ∩ blockSet n i = S i \ T i :=
      fun i ↦ by rw [hsdiff_eq]; exact biUnion_inter_blockSet_of_subset hST_sub i
    have hTinter : ∀ i : Fin d, (univ.biUnion T) ∩ blockSet n i = T i :=
      fun i ↦ biUnion_inter_blockSet_of_subset hT i
    simp only [hUsub, hsub, ↓reduceIte]
    have hprod_eq :
        (List.ofFn fun i : Fin d ↦ (stdBasis n).ExteriorAlgebra (S i \ T i)).prod =
          (stdBasis n).ExteriorAlgebra (univ.biUnion S \ univ.biUnion T) := by
      rw [hsdiff_eq]
      exact prod_ofFn_exteriorAlgebra_of_subset_blockSet (stdBasis n) hST_sub
    have hsign_eq :
        (Finset.crossSign (univ.biUnion S \ univ.biUnion T) (univ.biUnion T) : ℤ) =
          ((-1 : ℤˣ) ^ blockCrossCount (fun i ↦ s i - t i) t : ℤ) *
            ∏ i : Fin d, (Finset.crossSign (S i \ T i) (T i) : ℤ) := by
      rw [crossSign_block_union]
      simp_rw [hUinter, hTinter]
      have hbc :
          blockCrossCount (fun i ↦ #(S i \ T i)) (fun i ↦ #(T i)) =
            blockCrossCount (fun i ↦ s i - t i) t := by
        congr 1 <;> ext i
        · rw [card_sdiff_of_subset (hsub i), hScard i, hTcard i]
        · exact hTcard i
      rw [hbc, Units.val_mul]
      exact congrArg _ (map_prod (Units.coeHom ℤ) _ _)
    rw [list_ofFn_prod_zsmul, smul_smul]
    convert congrArg₂ (· • ·) hsign_eq hprod_eq.symm
  · push Not at hsub
    obtain ⟨i₀, hi₀⟩ := hsub
    have hnot : ¬ (univ : Finset (Fin d)).biUnion T ⊆ univ.biUnion S := by
      intro hall; apply hi₀; intro v hv
      obtain ⟨j, _, hvj⟩ := mem_biUnion.mp (hall (mem_biUnion.mpr ⟨i₀, mem_univ i₀, hv⟩))
      have hji : j = i₀ :=
        (mem_blockSet_iff.mp (hS j hvj)).symm.trans (mem_blockSet_iff.mp (hT i₀ hv))
      exact hji ▸ hvj
    simp only [hnot, ↓reduceIte]
    have hprod :
        (List.ofFn fun i : Fin d ↦
          if T i ⊆ S i then
            (Finset.crossSign (S i \ T i) (T i) : ℤ) • (stdBasis n).ExteriorAlgebra (S i \ T i)
          else 0).prod = 0 :=
      List.prod_eq_zero (List.mem_ofFn.mpr ⟨i₀, by simp [hi₀]⟩)
    convert (smul_zero _).symm using 2
    convert hprod

/-- **Proposition `p:lip_colorful` (exact sign form)** (`arXiv:2109.03703`, Section 3.3):
for `f_part i ∈ colorfulPower n i (t i)` and `h_part i ∈ colorfulPower n i (s i)`,
`(⋀_i f_i) ⨼ (⋀_i h_i) = (-1)^c • ⋀_i (f_i ⨼ h_i)` with
`c = blockCrossCount (fun i ↦ s i - t i) t` (valid for all `t, s : Fin d → ℕ`, including
`t i ≤ s i ≤ n i`). -/
theorem leftInteriorProduct_colorful_prod_exact {d : ℕ} {n : Fin d → ℕ}
    (t s : Fin d → ℕ)
    (f_part h_part : Fin d → _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ))
    (hf : ∀ i, f_part i ∈ colorfulPower n i (t i))
    (hh : ∀ i, h_part i ∈ colorfulPower n i (s i)) :
    (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
        (List.ofFn f_part).prod (List.ofFn h_part).prod =
      ((-1 : ℤˣ) ^ blockCrossCount (fun i ↦ s i - t i) t : ℤ) •
        (List.ofFn fun i ↦
          (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
            (f_part i) (h_part i)).prod := by
  let lip := (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
  let c : ℤ := ((-1 : ℤˣ) ^ blockCrossCount (fun i ↦ s i - t i) t : ℤ)
  let genT : Fin d → Set (_root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :=
    fun i ↦ {x | ∃ T ⊆ blockSet n i, #T = t i ∧ x = (stdBasis n).ExteriorAlgebra T}
  let genS : Fin d → Set (_root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :=
    fun i ↦ {x | ∃ S ⊆ blockSet n i, #S = s i ∧ x = (stdBasis n).ExteriorAlgebra S}
  have hupdL : ∀ (x : Fin d → _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) (i : Fin d)
      (a : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)),
      (fun j ↦ lip (Function.update x i a j) (h_part j)) =
        Function.update (fun j ↦ lip (x j) (h_part j)) i (lip a (h_part i)) := fun x i a ↦ by
    ext j; by_cases hji : j = i <;> simp [hji]
  refine forall_mem_span_pi genT (fun x ↦
      lip (List.ofFn x).prod (List.ofFn h_part).prod =
        c • (List.ofFn fun i ↦ lip (x i) (h_part i)).prod)
    (fun x i ↦ by
      rw [list_ofFn_prod_update_zero, map_zero, LinearMap.zero_apply, hupdL, map_zero,
        LinearMap.zero_apply, list_ofFn_prod_update_zero, smul_zero])
    (fun x i a b ha hb ↦ by
      rw [list_ofFn_prod_update_add, map_add, LinearMap.add_apply, ha, hb, hupdL x i a, hupdL x i b,
        hupdL x i (a + b), map_add, LinearMap.add_apply, list_ofFn_prod_update_add, smul_add])
    (fun x i r a ha ↦ by
      rw [list_ofFn_prod_update_smul, map_smul, LinearMap.smul_apply, ha, hupdL x i a,
        hupdL x i (r • a), map_smul, LinearMap.smul_apply, list_ofFn_prod_update_smul, smul_comm])
    (fun x hx ↦ ?_) f_part hf
  have hupdR : ∀ (y : Fin d → _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) (i : Fin d)
      (a : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)),
      (fun j ↦ lip (x j) (Function.update y i a j)) =
        Function.update (fun j ↦ lip (x j) (y j)) i (lip (x i) a) := fun y i a ↦ by
    ext j; by_cases hji : j = i <;> simp [hji]
  refine forall_mem_span_pi genS (fun y ↦
      lip (List.ofFn x).prod (List.ofFn y).prod =
        c • (List.ofFn fun i ↦ lip (x i) (y i)).prod)
    (fun y i ↦ by
      rw [list_ofFn_prod_update_zero, map_zero, hupdR, map_zero, list_ofFn_prod_update_zero,
        smul_zero])
    (fun y i a b ha hb ↦ by
      rw [list_ofFn_prod_update_add, map_add, ha, hb, hupdR y i a, hupdR y i b, hupdR y i (a + b),
        map_add, list_ofFn_prod_update_add, smul_add])
    (fun y i r a ha ↦ by
      rw [list_ofFn_prod_update_smul, map_smul, ha, hupdR y i a, hupdR y i (r • a), map_smul,
        list_ofFn_prod_update_smul, smul_comm])
    (fun y hy ↦ ?_) h_part hh
  choose T hT hTcard hTx using hx
  choose S hS hScard hSy using hy
  rw [funext hTx, funext hSy]
  exact leftInteriorProduct_colorful_prod_basis t s T S hT hTcard hS hScard

/-- **Proposition `p:lip_colorful`** (`arXiv:2109.03703`, Section 3.3): existential sign form
stating `(⋀_i f_i) ⨼ (⋀_i h_i) = ± ⋀_i (f_i ⨼ h_i)`. -/
theorem leftInteriorProduct_colorful_prod {d : ℕ} {n : Fin d → ℕ}
    (t s : Fin d → ℕ)
    (f_part h_part : Fin d → _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ))
    (hf : ∀ i, f_part i ∈ colorfulPower n i (t i))
    (hh : ∀ i, h_part i ∈ colorfulPower n i (s i)) :
    ∃ ε : ℤˣ,
      (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
          (List.ofFn f_part).prod (List.ofFn h_part).prod =
        (ε : ℤ) •
          (List.ofFn fun i ↦
            (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
              (f_part i) (h_part i)).prod :=
  ⟨(-1 : ℤˣ) ^ blockCrossCount (fun i ↦ s i - t i) t,
    leftInteriorProduct_colorful_prod_exact t s f_part h_part hf hh⟩

end BlockSignsAndInteriorProduct

/-! ### 6. Concrete `d = 2` Non-Vacuity Witness -/

section Witness

/-- Concrete `d = 2` witness on `n = ![2, 2]` with `t = ![1, 1]` and `s = ![2, 2]`: verifies
`leftInteriorProduct_colorful_prod_exact` with nontrivial sign `(-1)^1 = -1` and nonzero output
`-e_{v₀₀, v₁₀}`. -/
theorem leftInteriorProduct_colorful_prod_witness :
    let n : Fin 2 → ℕ := ![2, 2]
    let v₀₀ : LexPartiteVertex n := toLex ⟨0, ⟨0, by decide⟩⟩
    let v₀₁ : LexPartiteVertex n := toLex ⟨0, ⟨1, by decide⟩⟩
    let v₁₀ : LexPartiteVertex n := toLex ⟨1, ⟨0, by decide⟩⟩
    let v₁₁ : LexPartiteVertex n := toLex ⟨1, ⟨1, by decide⟩⟩
    let f_part : Fin 2 → _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ) :=
      ![(stdBasis n).ExteriorAlgebra {v₀₁}, (stdBasis n).ExteriorAlgebra {v₁₁}]
    let h_part : Fin 2 → _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ) :=
      ![(stdBasis n).ExteriorAlgebra {v₀₀, v₀₁}, (stdBasis n).ExteriorAlgebra {v₁₀, v₁₁}]
    let lip := (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
    (-1 : ℤˣ) ^ blockCrossCount (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - (![1, 1] : Fin 2 → ℕ) i)
        (![1, 1] : Fin 2 → ℕ) = -1 ∧
      lip (List.ofFn f_part).prod (List.ofFn h_part).prod =
        -(stdBasis n).ExteriorAlgebra {v₀₀, v₁₀} ∧
      -(stdBasis n).ExteriorAlgebra {v₀₀, v₁₀} ≠ 0 := by
  intro n v₀₀ v₀₁ v₁₀ v₁₁ f_part h_part lip
  have hbc :
      blockCrossCount (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - (![1, 1] : Fin 2 → ℕ) i)
        (![1, 1] : Fin 2 → ℕ) = 1 := by rw [blockCrossCount_def]; decide
  have hsign :
      (-1 : ℤˣ) ^ blockCrossCount (fun i ↦ (![2, 2] : Fin 2 → ℕ) i - (![1, 1] : Fin 2 → ℕ) i)
        (![1, 1] : Fin 2 → ℕ) = -1 := by rw [hbc]; rfl
  have hf : ∀ i : Fin 2, f_part i ∈ colorfulPower n i ((![1, 1] : Fin 2 → ℕ) i) := fun i ↦ by
    fin_cases i
    · exact Submodule.subset_span ⟨{v₀₁}, by decide, by decide, rfl⟩
    · exact Submodule.subset_span ⟨{v₁₁}, by decide, by decide, rfl⟩
  have hh : ∀ i : Fin 2, h_part i ∈ colorfulPower n i ((![2, 2] : Fin 2 → ℕ) i) := fun i ↦ by
    fin_cases i
    · exact Submodule.subset_span ⟨{v₀₀, v₀₁}, by decide, by decide, rfl⟩
    · exact Submodule.subset_span ⟨{v₁₀, v₁₁}, by decide, by decide, rfl⟩
  have hpair : ∀ (a b : LexPartiteVertex n), a < b →
      lip ((stdBasis n).ExteriorAlgebra {b}) ((stdBasis n).ExteriorAlgebra {a, b}) =
        (stdBasis n).ExteriorAlgebra {a} := fun a b hab ↦ by
    change (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
        ((stdBasis n).ExteriorAlgebra {b}) ((stdBasis n).ExteriorAlgebra {a, b}) = _
    rw [(euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
      (isSymm_euclidBilin n) (stdBasis n) (euclidBilin_stdBasis n)]
    have hsub : ({b} : Finset (LexPartiteVertex n)) ⊆ {a, b} := by simp
    simp only [hsub, ↓reduceIte]
    have hsdiff : ({a, b} : Finset (LexPartiteVertex n)) \ {b} = {a} := by
      ext x; simp [ne_of_lt hab]
    have hcs : Finset.crossSign ({a} : Finset (LexPartiteVertex n)) {b} = 1 := by
      rw [Finset.crossSign_def, crossCount_eq_zero_of_lt, pow_zero]
      intro u hu v hv; rw [mem_singleton.mp hu, mem_singleton.mp hv]; exact hab
    have hfun : ∀ X : Finset (LexPartiteVertex n), X = {a} →
        (Finset.crossSign X {b} : ℤ) • (stdBasis n).ExteriorAlgebra X =
          (stdBasis n).ExteriorAlgebra {a} := by
      rintro X rfl; rw [hcs, Units.val_one, one_smul]
    exact hfun _ (by convert hsdiff)
  have hmul :
      (stdBasis n).ExteriorAlgebra {v₀₀} * (stdBasis n).ExteriorAlgebra {v₁₀} =
        (stdBasis n).ExteriorAlgebra {v₀₀, v₁₀} := by
    have hdisj : Disjoint ({v₀₀} : Finset (LexPartiteVertex n)) {v₁₀} := by decide
    have hcs : Finset.crossSign ({v₀₀} : Finset (LexPartiteVertex n)) {v₁₀} = 1 := by decide
    rw [(stdBasis n).exteriorAlgebra_mul_exteriorAlgebra_of_disjoint hdisj, hcs, Units.val_one,
      one_smul]
    congr 1
  refine ⟨hsign, ?_, neg_ne_zero.mpr ((stdBasis n).ExteriorAlgebra.ne_zero {v₀₀, v₁₀})⟩
  have hexact := leftInteriorProduct_colorful_prod_exact ![1, 1] ![2, 2] f_part h_part hf hh
  change (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
      (List.ofFn f_part).prod (List.ofFn h_part).prod = _
  rw [hexact, hbc, pow_one, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one]
  change ((-1 : ℤˣ) : ℤ) • (lip (f_part 0) (h_part 0) * lip (f_part 1) (h_part 1)) = _
  rw [show f_part 0 = (stdBasis n).ExteriorAlgebra {v₀₁} from rfl,
    show h_part 0 = (stdBasis n).ExteriorAlgebra {v₀₀, v₀₁} from rfl,
    show f_part 1 = (stdBasis n).ExteriorAlgebra {v₁₁} from rfl,
    show h_part 1 = (stdBasis n).ExteriorAlgebra {v₁₀, v₁₁} from rfl,
    hpair v₀₀ v₀₁ (by decide), hpair v₁₀ v₁₁ (by decide), hmul]
  simp

end Witness

end Papers.arxiv_2109_03703

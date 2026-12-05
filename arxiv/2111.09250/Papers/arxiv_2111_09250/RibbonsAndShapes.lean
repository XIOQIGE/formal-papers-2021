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

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2111_09250.MomentMatrix
public import Papers.arxiv_2111_09250.PBiasedFourier

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ribbons, Shapes, Graph Matrices, Linearization, and Intersection Patterns

Sections 2.3 (`technical-preliminaries.tex:167-302`), 3.2 (`norm-bounds-and-factoring.tex:125-206`),
and Proposition `prop:linearization` (`psdness.tex:1475-1482`) of `arXiv:2111.09250`:

- `Ribbon n`, `Ribbon.matrix`, `Ribbon.Iso`, `Ribbon.comp`, `ribbonMatrix_comp`
  (`fact:factor-ribbons`), `Ribbon.transpose`, `ribbonMatrix_transpose`.
- `Ribbon.IsProper`, `Ribbon.IsLinearization`, `Ribbon.isolatedVerts`, `Ribbon.phantomEdges`,
  `pBiasedCharMultiset_eq_sum_linearizations` and `abs_linCoeff_le` (`prop:linearization`).
- `Shape`, `Shape.embed`, `Shape.graphMatrix`, `Shape.autGroup`,
  `Shape.graphMatrix_eq_card_aut_smul_sum_ribbons` (`lem:injective-graph-matrices`),
  `Shape.IsProper`, `Shape.IsTrivial`, `Shape.transpose`, `Shape.simpleGraph`,
  `Shape.IsConnectedToBoundary`, and the worked examples `exampleRibbon`, `exampleShape`.
- `Shape.comp`, `IntersectionPattern` (`def:intersection-pattern`), `intersectionShape`,
  and `prod_graphMatrix_eq_sum_intersectionShape` (`norm-bounds-and-factoring.tex:182-186`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Matrix Real
open scoped BigOperators

/-! ### Mapping non-diagonal edges along injections -/

/-- Map a non-diagonal unordered pair in `Fin v` along an injection `φ : Fin v ↪ Fin n`. -/
def mapNonDiagEdge {v n : ℕ} (φ : Fin v ↪ Fin n) (e : NonDiagEdge v) : NonDiagEdge n :=
  ⟨e.1.map φ, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      change ¬ s(φ a, φ b).IsDiag
      simp only [Sym2.mk_isDiag_iff] at he ⊢
      exact fun h ↦ he (φ.injective h)⟩

/-- `mapNonDiagEdge φ` is injective. -/
theorem mapNonDiagEdge_injective {v n : ℕ} (φ : Fin v ↪ Fin n) :
    Function.Injective (mapNonDiagEdge φ) := by
  intro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hEq
  apply Subtype.ext
  exact Sym2.map.injective φ.injective (congrArg Subtype.val hEq)

/-- `mapNonDiagEdge` on the identity embedding is the identity. -/
@[simp]
theorem mapNonDiagEdge_refl {v : ℕ} (e : NonDiagEdge v) :
    mapNonDiagEdge (Function.Embedding.refl (Fin v)) e = e := by
  rcases e with ⟨e, he⟩
  apply Subtype.ext
  simp [mapNonDiagEdge]

/-- `mapNonDiagEdge` respects composition of embeddings. -/
theorem mapNonDiagEdge_trans {v₁ v₂ v₃ : ℕ} (ψ : Fin v₁ ↪ Fin v₂) (φ : Fin v₂ ↪ Fin v₃)
    (e : NonDiagEdge v₁) :
    mapNonDiagEdge (ψ.trans φ) e = mapNonDiagEdge φ (mapNonDiagEdge ψ e) := by
  rcases e with ⟨e, he⟩
  apply Subtype.ext
  simp [mapNonDiagEdge, Sym2.map_map]

/-- Membership of vertices in `mapNonDiagEdge φ e`. -/
theorem mem_mapNonDiagEdge_iff {v n : ℕ} (φ : Fin v ↪ Fin n) (e : NonDiagEdge v) (w : Fin n) :
    w ∈ (mapNonDiagEdge φ e).1 ↔ ∃ u ∈ e.1, φ u = w := by
  rcases e with ⟨e, he⟩
  simp [mapNonDiagEdge, Sym2.mem_map]

/-! ### Ribbons and ribbon matrices -/

/-- **Definition (`def:ribbon`, `technical-preliminaries.tex:175-182`)**:
a ribbon on `[n]` is a loop-free undirected multigraph `(V, E)` with `V ⊆ [n]` and distinguished
left/right boundary subsets `A, B ⊆ V`. -/
@[ext]
structure Ribbon (n : ℕ) where
  /-- Vertex set `V(R) ⊆ [n]`. -/
  V : Finset (Fin n)
  /-- Multiset of non-loop undirected edges `E(R)` supported on `V(R)`. -/
  E : Multiset (NonDiagEdge n)
  /-- Left boundary `A_R ⊆ V(R)`. -/
  A : Finset (Fin n)
  /-- Right boundary `B_R ⊆ V(R)`. -/
  B : Finset (Fin n)
  /-- `A_R ⊆ V(R)`. -/
  hA : A ⊆ V
  /-- `B_R ⊆ V(R)`. -/
  hB : B ⊆ V
  /-- Every endpoint of every edge in `E(R)` lies in `V(R)`. -/
  hE : ∀ e ∈ E, ∀ v ∈ e.1, v ∈ V

namespace Ribbon

/-- Interior vertices `C_R = V(R) \ (A_R ∪ B_R)` (`technical-preliminaries.tex:181`). -/
def C {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  R.V \ (R.A ∪ R.B)

/-- A ribbon is proper iff it has no multi-edges (`technical-preliminaries.tex:271-274`). -/
def IsProper {n : ℕ} (R : Ribbon n) : Prop :=
  R.E.Nodup

/-- Characterization of `Ribbon.IsProper`. -/
@[simp]
theorem isProper_iff {n : ℕ} {R : Ribbon n} : R.IsProper ↔ R.E.Nodup :=
  Iff.rfl

/-- Edge multiplicity `mul_R(e)` (`technical-preliminaries.tex:273`). -/
def mul {n : ℕ} (R : Ribbon n) (e : NonDiagEdge n) : ℕ :=
  R.E.count e

/-- Set of distinct edges (without repetition) in `R`. -/
@[expose]
def edgeSupport {n : ℕ} (R : Ribbon n) : Finset (NonDiagEdge n) :=
  R.E.toFinset

/-- Equality characterizing `Ribbon.edgeSupport`. -/
theorem edgeSupport_eq {n : ℕ} (R : Ribbon n) : R.edgeSupport = R.E.toFinset := rfl

/-- Underlying simple graph of `R` on `Fin n`. -/
def simpleGraph {n : ℕ} (R : Ribbon n) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ R.E
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization of `Ribbon.simpleGraph`. -/
@[simp]
theorem simpleGraph_adj {n : ℕ} {R : Ribbon n} {u v : Fin n} :
    R.simpleGraph.Adj u v ↔ ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ R.E :=
  Iff.rfl

/-- Degree of vertex `v` in the multigraph of `R`. -/
def degree {n : ℕ} (R : Ribbon n) (v : Fin n) : ℕ :=
  (R.E.filter fun e ↦ v ∈ e.1).card

/-- Isolated vertices `I_R`: degree-0 vertices strictly in `C_R`
(`technical-preliminaries.tex:285-290`). -/
def isolatedVerts {n : ℕ} (R : Ribbon n) : Finset (Fin n) :=
  R.C.filter fun v ↦ R.degree v = 0

/-- Transpose ribbon swapping `A_R` and `B_R` (`technical-preliminaries.tex:299-302`). -/
@[expose, simps]
def transpose {n : ℕ} (R : Ribbon n) : Ribbon n where
  V := R.V
  E := R.E
  A := R.B
  B := R.A
  hA := R.hB
  hB := R.hA
  hE := R.hE

/-- Transpose is an involution. -/
@[simp]
theorem transpose_transpose {n : ℕ} (R : Ribbon n) : R.transpose.transpose = R := by
  ext <;> rfl

/-- **Definition (`technical-preliminaries.tex:184-193`)**:
matrix `M_R` indexed by all subsets of `Fin n`, with single nonzero entry `χ_{E(R)}(ω)` at
`(A_R, B_R)`. -/
noncomputable def matrix {n : ℕ} (p : ℝ) (R : Ribbon n) (ω : NonDiagEdge n → Bool) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  Matrix.of fun I J ↦ if I = R.A ∧ J = R.B then pBiasedCharMultiset p R.E ω else 0

/-- Entry formula for `Ribbon.matrix`. -/
theorem matrix_apply {n : ℕ} (p : ℝ) (R : Ribbon n) (ω : NonDiagEdge n → Bool)
    (I J : Finset (Fin n)) :
    R.matrix p ω I J = if I = R.A ∧ J = R.B then pBiasedCharMultiset p R.E ω else 0 := by
  simp [Ribbon.matrix]

/-- Transposing a ribbon transposes its matrix (`technical-preliminaries.tex:301`). -/
theorem matrix_transpose {n : ℕ} (p : ℝ) (R : Ribbon n) (ω : NonDiagEdge n → Bool) :
    R.transpose.matrix p ω = (R.matrix p ω)ᵀ := by
  ext I J
  by_cases hI : I = R.B <;> by_cases hJ : J = R.A <;>
    simp [Ribbon.matrix, Ribbon.transpose, hI, hJ]

/-- **Definition (`norm-bounds-and-factoring.tex:131-135`)**:
composition `R ∘ S` of composable ribbons (`R.B = S.A`). -/
@[expose, simps]
def comp {n : ℕ} (R S : Ribbon n) (_h : R.B = S.A) : Ribbon n where
  V := R.V ∪ S.V
  E := R.E + S.E
  A := R.A
  B := S.B
  hA := R.hA.trans Finset.subset_union_left
  hB := S.hB.trans Finset.subset_union_right
  hE := by
    intro e he v hv
    rw [Multiset.mem_add] at he
    rcases he with heR | heS
    · exact Finset.mem_union_left _ (R.hE e heR v hv)
    · exact Finset.mem_union_right _ (S.hE e heS v hv)

/-- **Fact (`fact:factor-ribbons`, `norm-bounds-and-factoring.tex:137-140`)**:
if `R.B = S.A`, then `M_{R ∘ S} = M_R * M_S`. -/
theorem matrix_comp {n : ℕ} (p : ℝ) (R S : Ribbon n) (h : R.B = S.A) (ω : NonDiagEdge n → Bool) :
    (R.comp S h).matrix p ω = R.matrix p ω * S.matrix p ω := by
  ext I J
  simp only [Ribbon.matrix, Matrix.of_apply, Matrix.mul_apply, comp]
  rw [Finset.sum_eq_single R.B]
  · simp only [h, and_true, true_and]
    by_cases hI : I = R.A
    · by_cases hJ : J = S.B
      · simp [hI, hJ, pBiasedCharMultiset_add]
      · simp [hI, hJ]
    · simp [hI]
  · intro K _ hKB
    have : ¬ (I = R.A ∧ K = R.B) := fun hc ↦ hKB hc.2
    simp [this]
  · intro hmem
    exact (hmem (Finset.mem_univ R.B)).elim

/-- Product of ribbon matrices vanishes when `R.B ≠ S.A`. -/
theorem matrix_mul_eq_zero_of_ne {n : ℕ} (p : ℝ) (R S : Ribbon n) (h : R.B ≠ S.A)
    (ω : NonDiagEdge n → Bool) :
    R.matrix p ω * S.matrix p ω = 0 := by
  ext I J
  simp only [Ribbon.matrix, Matrix.of_apply, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  by_cases hK : K = R.B
  · subst hK; simp [h]
  · simp [hK]

/-- **Definition (`technical-preliminaries.tex:194-199`)**:
ribbon isomorphism between two ribbons on `[n]`. -/
structure Iso {n : ℕ} (R S : Ribbon n) where
  /-- Vertex bijection `V(R) ≃ V(S)`. -/
  toEquiv : R.V ≃ S.V
  /-- Preserves `A`. -/
  map_A : ∀ v : R.V, (toEquiv v).1 ∈ S.A ↔ v.1 ∈ R.A
  /-- Preserves `B`. -/
  map_B : ∀ v : R.V, (toEquiv v).1 ∈ S.B ↔ v.1 ∈ R.B
  /-- Preserves edge multiplicities. -/
  map_mul : ∀ (u v : R.V) (h : u.1 ≠ v.1),
    S.mul ⟨s((toEquiv u).1, (toEquiv v).1),
      Sym2.mk_isDiag_iff.not.mpr (fun heq ↦ h (congrArg Subtype.val (toEquiv.injective
        (Subtype.ext heq))))⟩ =
      R.mul ⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- Linearization predicate on ribbons (`technical-preliminaries.tex:281-283`). -/
def IsLinearization {n : ℕ} (R R' : Ribbon n) : Prop :=
  R'.IsProper ∧ R'.V = R.V ∧ R'.A = R.A ∧ R'.B = R.B ∧ ∀ e, R'.mul e ≤ R.mul e

/-- Proper ribbon obtained by restricting the edge multiset of `R` to a simple edge subset
`S ⊆ R.edgeSupport`. -/
@[expose, simps]
def withEdges {n : ℕ} (R : Ribbon n) (S : Finset (NonDiagEdge n))
    (hS : S ⊆ R.edgeSupport) : Ribbon n where
  V := R.V
  E := S.val
  A := R.A
  B := R.B
  hA := R.hA
  hB := R.hB
  hE := fun e he v hv ↦
    R.hE e (Multiset.mem_toFinset.mp (hS (Finset.mem_def.mpr he))) v hv

/-- `R.withEdges S hS` is always a linearization of `R`. -/
theorem isLinearization_withEdges {n : ℕ} (R : Ribbon n) (S : Finset (NonDiagEdge n))
    (hS : S ⊆ R.edgeSupport) :
    R.IsLinearization (R.withEdges S hS) := by
  refine ⟨S.nodup, rfl, rfl, rfl, fun e ↦ ?_⟩
  simp only [withEdges, Ribbon.mul]
  by_cases he : e ∈ S
  · rw [Multiset.count_eq_one_of_mem S.nodup he]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hS he))
  · rw [Multiset.count_eq_zero.mpr he]
    exact Nat.zero_le _

/-- Phantom edges `E_phantom(R')` of a linearization `S ⊆ R.edgeSupport` (`psdness.tex:1489`). -/
def phantomEdges {n : ℕ} (R : Ribbon n) (S : Finset (NonDiagEdge n)) : Finset (NonDiagEdge n) :=
  R.edgeSupport \ S

end Ribbon

/-! ### Exact linearization of multiset Fourier characters (`prop:linearization`) -/

/-- Single-bit `k`-th moment `E[χ^k]` of the `p`-biased character. -/
noncomputable def pBiasedMoment (p : ℝ) (k : ℕ) : ℝ :=
  (1 - p) * (pBiasedChar p false) ^ k + p * (pBiasedChar p true) ^ k

/-- Linearization coefficient for expanding `χ_E` (multiset `E`) onto the proper subset
`S ⊆ E.toFinset` (`prop:linearization`, `psdness.tex:1475-1482`). -/
noncomputable def multisetLinCoeff {ι : Type*} [DecidableEq ι]
    (p : ℝ) (E : Multiset ι) (S : Finset ι) : ℝ :=
  ∏ e ∈ E.toFinset,
    if e ∈ S then pBiasedMoment p (E.count e + 1) else pBiasedMoment p (E.count e)

/-- Exact expansion of a multiset character `pBiasedCharMultiset p E ω` into proper characters
`pBiasedCharSet p S ω` over `S ⊆ E.toFinset`. -/
theorem pBiasedCharMultiset_eq_sum_linearizations {ι : Type*} [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Multiset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p E ω =
      ∑ S ∈ E.toFinset.powerset, multisetLinCoeff p E S * pBiasedCharSet p S ω := by
  have hprod_pow : pBiasedCharMultiset p E ω =
      ∏ e ∈ E.toFinset, (pBiasedChar p (ω e)) ^ (E.count e) := by
    induction E using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [pBiasedCharMultiset_cons, ih, Multiset.toFinset_cons]
      by_cases ha : a ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        rw [← Finset.mul_prod_erase _ _ ha]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ ha]
        rw [Multiset.count_cons_self, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : a ≠ e := (Finset.mem_erase.mp he).1.symm
        rw [Multiset.count_cons_of_ne hne.symm]
      · rw [Finset.prod_insert ha, Multiset.count_cons_self]
        have hc0 : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
        rw [hc0, pow_one]
        congr 1
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hne : e ≠ a := fun h ↦ ha (h ▸ he)
        rw [Multiset.count_cons_of_ne hne]
  rw [hprod_pow]
  have hlin : ∏ e ∈ E.toFinset, (pBiasedChar p (ω e)) ^ (E.count e) =
      ∏ e ∈ E.toFinset,
        (pBiasedMoment p (E.count e + 1) * pBiasedChar p (ω e) + pBiasedMoment p (E.count e)) :=
    Finset.prod_congr rfl fun e _ ↦ by
      rw [add_comm]
      exact pBiasedChar_pow_eq hp0 hp1 (E.count e) (ω e)
  rw [hlin, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hsub : S ⊆ E.toFinset := Finset.mem_powerset.mp hS
  rw [Finset.prod_mul_distrib, pBiasedCharSet_eq_prod]
  unfold multisetLinCoeff
  have hsplit : ∏ e ∈ E.toFinset,
      (if e ∈ S then pBiasedMoment p (E.count e + 1) else pBiasedMoment p (E.count e)) =
      (∏ e ∈ S, pBiasedMoment p (E.count e + 1)) *
        (∏ e ∈ E.toFinset \ S, pBiasedMoment p (E.count e)) := by
    have hdisj : Disjoint S (E.toFinset \ S) := Finset.disjoint_sdiff
    conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
    rw [Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun e he ↦ by simp [he]
    · exact Finset.prod_congr rfl fun e he ↦ by simp [(Finset.mem_sdiff.mp he).2]
  rw [hsplit]
  ring

/-- `multisetLinCoeff p E S = 0` if any edge of multiplicity `1` in `E` is omitted from `S`. -/
theorem multisetLinCoeff_eq_zero_of_count_one {ι : Type*} [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (E : Multiset ι) {S : Finset ι}
    {e : ι} (he : e ∈ E.toFinset) (hnot : e ∉ S) (hc : E.count e = 1) :
    multisetLinCoeff p E S = 0 := by
  unfold multisetLinCoeff
  refine Finset.prod_eq_zero he ?_
  simp only [hnot, ↓reduceIte, hc, pBiasedMoment, pow_one]
  exact pBiasedChar_expect_zero hp0 hp1

/-- **Proposition (`prop:linearization`, `psdness.tex:1475-1482`)**:
for `0 < p ≤ 1/2` and any subset `S ⊆ E.toFinset`, the linearization coefficient satisfies
`|multisetLinCoeff p E S| ≤ (√((1-p)/p))^(|E| - |S| - 2 |E_phantom|)` (with integer exponent when
every phantom edge has multiplicity `≥ 2`, and `0` otherwise). -/
theorem abs_multisetLinCoeff_le {ι : Type*} [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (E : Multiset ι)
    {S : Finset ι} (hS : S ⊆ E.toFinset) :
    |multisetLinCoeff p E S| ≤
      (Real.sqrt ((1 - p) / p)) ^
        ((E.card : ℤ) - (S.card : ℤ) - 2 * ((E.toFinset \ S).card : ℤ)) := by
  have hp1 : p < 1 := by linarith
  by_cases hph : ∀ e ∈ E.toFinset \ S, 2 ≤ E.count e
  · unfold multisetLinCoeff
    rw [Finset.abs_prod]
    have hcard_sum : E.card = ∑ e ∈ E.toFinset, E.count e :=
      (Multiset.toFinset_sum_count_eq E).symm
    have hle : ∏ e ∈ E.toFinset,
        |if e ∈ S then pBiasedMoment p (E.count e + 1) else pBiasedMoment p (E.count e)| ≤
        ∏ e ∈ E.toFinset,
          (Real.sqrt ((1 - p) / p)) ^
            (if e ∈ S then ((E.count e : ℤ) - 1) else ((E.count e : ℤ) - 2)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e he ↦ ?_
      have hpos : 1 ≤ E.count e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp he)
      by_cases heS : e ∈ S
      · simp only [heS, ↓reduceIte]
        have h1 := abs_expect_pBiasedChar_pow_le hp0 hp12 (k := E.count e + 1) (by omega)
        have hexp : ((E.count e + 1 : ℕ) : ℤ) - 2 = (E.count e : ℤ) - 1 := by omega
        simpa only [pBiasedMoment, hexp] using h1
      · simp only [heS, ↓reduceIte]
        exact abs_expect_pBiasedChar_pow_le hp0 hp12 (k := E.count e) hpos
    refine hle.trans_eq ?_
    have hbase : Real.sqrt ((1 - p) / p) ≠ 0 := by
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      exact (Real.sqrt_pos.mpr (div_pos h1p hp0)).ne'
    have hprod_zpow : ∀ (t : Finset ι) (f : ι → ℤ),
        ∏ e ∈ t, (Real.sqrt ((1 - p) / p)) ^ (f e) =
          (Real.sqrt ((1 - p) / p)) ^ (∑ e ∈ t, f e) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hbase]
    rw [hprod_zpow]
    congr 1
    have hdisj : Disjoint S (E.toFinset \ S) := Finset.disjoint_sdiff
    have hunion : S ∪ (E.toFinset \ S) = E.toFinset := Finset.union_sdiff_of_subset hS
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ e ∈ S, (if e ∈ S then (E.count e : ℤ) - 1 else (E.count e : ℤ) - 2) =
        (∑ e ∈ S, (E.count e : ℤ)) - (S.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun e he ↦ ite_eq_left he), Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ e ∈ E.toFinset \ S,
        (if e ∈ S then (E.count e : ℤ) - 1 else (E.count e : ℤ) - 2) =
        (∑ e ∈ E.toFinset \ S, (E.count e : ℤ)) - 2 * ((E.toFinset \ S).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun e he ↦ ite_eq_right (Finset.mem_sdiff.mp he).2),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2]
    have htot : (∑ e ∈ S, (E.count e : ℤ)) + ∑ e ∈ E.toFinset \ S, (E.count e : ℤ) =
        (E.card : ℤ) := by
      rw [← Finset.sum_union hdisj, hunion, hcard_sum]
      exact_mod_cast rfl
    linarith
  · push Not at hph
    obtain ⟨e, he, hlt⟩ := hph
    have heE : e ∈ E.toFinset := (Finset.mem_sdiff.mp he).1
    have henotS : e ∉ S := (Finset.mem_sdiff.mp he).2
    have hpos : 1 ≤ E.count e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp heE)
    have hc1 : E.count e = 1 := by omega
    rw [multisetLinCoeff_eq_zero_of_count_one hp0 hp1 E heE henotS hc1, abs_zero]
    positivity

/-- The number of subsets `S ⊆ E.toFinset` containing all multiplicity-1 edges (the only
linearizations with potentially nonzero coefficient) is at most `2^(|E| - |E.toFinset|)`
(`cor:epsilon-norm-bound` item 1, `psdness.tex:1497`). -/
theorem card_active_linearizations_le {ι : Type*} [DecidableEq ι] (E : Multiset ι) :
    (E.toFinset.powerset.filter fun S ↦ ∀ e ∈ E.toFinset, E.count e = 1 → e ∈ S).card ≤
      2 ^ (E.card - E.toFinset.card) := by
  let M := E.toFinset.filter fun e ↦ 2 ≤ E.count e
  let O := E.toFinset.filter fun e ↦ E.count e = 1
  have hcardM : M.card ≤ E.card - E.toFinset.card := by
    have hsum : E.card = ∑ e ∈ E.toFinset, E.count e :=
      (Multiset.toFinset_sum_count_eq E).symm
    have hge : E.toFinset.card + M.card ≤ ∑ e ∈ E.toFinset, E.count e := by
      have h1 : E.toFinset.card = ∑ _e ∈ E.toFinset, 1 := by simp
      have h2 : M.card = ∑ e ∈ E.toFinset, if 2 ≤ E.count e then 1 else 0 := by
        simp [M, Finset.sum_boole]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hpos : 1 ≤ E.count e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp he)
      split_ifs with h2e <;> omega
    omega
  have hbij : (E.toFinset.powerset.filter fun S ↦ ∀ e ∈ E.toFinset, E.count e = 1 → e ∈ S).card ≤
      M.powerset.card := by
    refine Finset.card_le_card_of_injOn (fun S ↦ S ∩ M) ?_ ?_
    · intro S _
      simp only [Finset.mem_coe, Finset.mem_powerset]
      exact Finset.inter_subset_right
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      ext e
      by_cases heE : e ∈ E.toFinset
      · have hpos : 1 ≤ E.count e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp heE)
        by_cases h2 : 2 ≤ E.count e
        · have heM : e ∈ M := Finset.mem_filter.mpr ⟨heE, h2⟩
          have := Finset.ext_iff.mp hEq e
          simpa [heM] using this
        · have hc1 : E.count e = 1 := by omega
          exact ⟨fun _ ↦ hS₂.2 e heE hc1, fun _ ↦ hS₁.2 e heE hc1⟩
      · exact ⟨fun h ↦ (heE (hS₁.1 h)).elim, fun h ↦ (heE (hS₂.1 h)).elim⟩
  calc (E.toFinset.powerset.filter fun S ↦ ∀ e ∈ E.toFinset, E.count e = 1 → e ∈ S).card
      ≤ M.powerset.card := hbij
    _ = 2 ^ M.card := Finset.card_powerset M
    _ ≤ 2 ^ (E.card - E.toFinset.card) := Nat.pow_le_pow_right (by norm_num) hcardM

/-! ### Shapes, embeddings, automorphisms, and graph matrices -/

/-- **Definition (`def:shape`, `technical-preliminaries.tex:204-210`)**:
canonical shape representative on vertex set `Fin v` with non-loop edge multiset `E` and
left/right boundaries `U, V ⊆ Fin v`. -/
@[ext]
structure Shape where
  /-- Number of vertices `|V(α)|`. -/
  v : ℕ
  /-- Multiset of non-loop undirected edges `E(α)`. -/
  E : Multiset (NonDiagEdge v)
  /-- Left boundary `U_α`. -/
  U : Finset (Fin v)
  /-- Right boundary `V_α`. -/
  V : Finset (Fin v)

namespace Shape

/-- Interior vertices `W_α = V(α) \ (U_α ∪ V_α)` (`technical-preliminaries.tex:209`). -/
def W (α : Shape) : Finset (Fin α.v) :=
  Finset.univ \ (α.U ∪ α.V)

/-- A shape is proper iff it has no multi-edges (`technical-preliminaries.tex:271-274`). -/
def IsProper (α : Shape) : Prop :=
  α.E.Nodup

/-- Characterization of `Shape.IsProper`. -/
@[simp]
theorem isProper_iff {α : Shape} : α.IsProper ↔ α.E.Nodup :=
  Iff.rfl

/-- Edge multiplicity `mul_α(e)`. -/
def mul (α : Shape) (e : NonDiagEdge α.v) : ℕ :=
  α.E.count e

/-- Set of distinct edges of `α`. -/
def edgeSupport (α : Shape) : Finset (NonDiagEdge α.v) :=
  α.E.toFinset

/-- Underlying simple graph `α^{simple}` on `Fin α.v`. -/
def simpleGraph (α : Shape) : SimpleGraph (Fin α.v) where
  Adj u v := ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ α.E
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization of `Shape.simpleGraph`. -/
@[simp]
theorem simpleGraph_adj {α : Shape} {u v : Fin α.v} :
    α.simpleGraph.Adj u v ↔ ∃ h : u ≠ v, ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ ∈ α.E :=
  Iff.rfl

/-- Degree of vertex `x` in the multigraph of `α`. -/
def degree (α : Shape) (x : Fin α.v) : ℕ :=
  (α.E.filter fun e ↦ x ∈ e.1).card

/-- Isolated vertices `I_α`: degree-0 vertices in `W_α` (`technical-preliminaries.tex:285-290`). -/
def isolatedVerts (α : Shape) : Finset (Fin α.v) :=
  α.W.filter fun x ↦ α.degree x = 0

/-- Trivial shape predicate: `U_α = V_α = V(α)` and `E(α) = ∅`
(`technical-preliminaries.tex:292-295`). -/
def IsTrivial (α : Shape) : Prop :=
  α.U = Finset.univ ∧ α.V = Finset.univ ∧ α.E = 0

/-- Canonical trivial shape on `k` vertices. -/
@[expose]
def trivial (k : ℕ) : Shape where
  v := k
  E := 0
  U := Finset.univ
  V := Finset.univ

/-- `Shape.trivial k` is trivial. -/
theorem isTrivial_trivial (k : ℕ) : (Shape.trivial k).IsTrivial :=
  ⟨rfl, rfl, rfl⟩

/-- Transpose shape swapping `U_α` and `V_α` (`technical-preliminaries.tex:299-302`). -/
@[expose, simps]
def transpose (α : Shape) : Shape where
  v := α.v
  E := α.E
  U := α.V
  V := α.U

/-- Transpose of a shape is an involution. -/
@[simp]
theorem transpose_transpose (α : Shape) : α.transpose.transpose = α := by
  ext <;> rfl

/-- Connected-truncation condition (`def:moment-matrix` (3), `pseudocalibration.tex:159`):
every vertex of `α` has a path in `α.simpleGraph` to `U_α ∪ V_α`. -/
def IsConnectedToBoundary (α : Shape) : Prop :=
  ∀ x : Fin α.v, ∃ u ∈ α.U ∪ α.V, α.simpleGraph.Reachable x u

/-- Characterization of `Shape.IsConnectedToBoundary`. -/
theorem isConnectedToBoundary_iff {α : Shape} :
    α.IsConnectedToBoundary ↔ ∀ x : Fin α.v, ∃ u ∈ α.U ∪ α.V, α.simpleGraph.Reachable x u :=
  Iff.rfl

/-- **Definition (`technical-preliminaries.tex:212-214`)**:
embedding a shape `α` via an injection `φ : Fin α.v ↪ Fin n` produces a ribbon `φ(α)`. -/
def embed (α : Shape) {n : ℕ} (φ : Fin α.v ↪ Fin n) : Ribbon n where
  V := Finset.univ.map φ
  E := α.E.map (mapNonDiagEdge φ)
  A := α.U.map φ
  B := α.V.map φ
  hA := Finset.map_subset_map.mpr (Finset.subset_univ _)
  hB := Finset.map_subset_map.mpr (Finset.subset_univ _)
  hE := by
    intro e he w hw
    rw [Multiset.mem_map] at he
    obtain ⟨e₀, _, rfl⟩ := he
    rw [mem_mapNonDiagEdge_iff] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩

/-- Embedding commutes with transpose. -/
theorem embed_transpose (α : Shape) {n : ℕ} (φ : Fin α.v ↪ Fin n) :
    α.transpose.embed φ = (α.embed φ).transpose := by
  ext <;> rfl

/-- **Definition (`technical-preliminaries.tex:216-219`)**:
the graph matrix `M_α = ∑_{φ : V(α) ↪ [n]} M_{φ(α)}`. -/
noncomputable def graphMatrix (p : ℝ) (α : Shape) (n : ℕ) (ω : NonDiagEdge n → Bool) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  ∑ φ : Fin α.v ↪ Fin n, (α.embed φ).matrix p ω

/-- Transposing a shape transposes its graph matrix. -/
theorem graphMatrix_transpose (p : ℝ) (α : Shape) (n : ℕ) (ω : NonDiagEdge n → Bool) :
    α.transpose.graphMatrix p n ω = (α.graphMatrix p n ω)ᵀ := by
  simp only [graphMatrix, Matrix.transpose_sum]
  change ∑ φ : Fin α.v ↪ Fin n, (α.transpose.embed φ).matrix p ω = _
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [embed_transpose, Ribbon.matrix_transpose]

/-- **Definition (`technical-preliminaries.tex:229-233`)**:
the automorphism group `Aut(α)` of bijections `σ : Fin α.v ≃ Fin α.v` fixing `U_α`, `V_α` as sets
and preserving the edge multiset `E(α)`. -/
def autGroup (α : Shape) : Subgroup (Equiv.Perm (Fin α.v)) where
  carrier := { σ | α.U.map σ.toEmbedding = α.U ∧ α.V.map σ.toEmbedding = α.V ∧
    α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E }
  mul_mem' := by
    rintro σ τ ⟨hσU, hσV, hσE⟩ ⟨hτU, hτV, hτE⟩
    have hcomp : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext x; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp, ← Finset.map_map, hτU, hσU]
    · rw [hcomp, ← Finset.map_map, hτV, hσV]
    · rw [hcomp]
      have : α.E.map (mapNonDiagEdge (τ.toEmbedding.trans σ.toEmbedding)) =
          (α.E.map (mapNonDiagEdge τ.toEmbedding)).map (mapNonDiagEdge σ.toEmbedding) := by
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun e _ ↦ mapNonDiagEdge_trans _ _ e
      rw [this, hτE, hσE]
  one_mem' := by
    have hone : (1 : Equiv.Perm (Fin α.v)).toEmbedding = Function.Embedding.refl _ := by ext x; rfl
    refine ⟨by simp [hone], by simp [hone], by simp [hone]⟩
  inv_mem' := by
    rintro σ ⟨hσU, hσV, hσE⟩
    have hcomp : σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl _ := by
      ext x; simp
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [← hσU]
      rw [Finset.map_map, hcomp, Finset.map_refl]
    · conv_lhs => rw [← hσV]
      rw [Finset.map_map, hcomp, Finset.map_refl]
    · conv_lhs => rw [← hσE]
      rw [Multiset.map_map]
      have hmap : ∀ e ∈ α.E,
          mapNonDiagEdge σ⁻¹.toEmbedding (mapNonDiagEdge σ.toEmbedding e) = e := fun e _ ↦ by
        rw [← mapNonDiagEdge_trans, hcomp, mapNonDiagEdge_refl]
      simpa using Multiset.map_congr rfl hmap

/-- Two embeddings produce the same ribbon iff they differ by precomposition with an element of
`α.autGroup`. -/
theorem embed_eq_embed_iff (α : Shape) {n : ℕ} (φ₁ φ₂ : Fin α.v ↪ Fin n) :
    α.embed φ₁ = α.embed φ₂ ↔
      ∃ σ : α.autGroup, φ₁ = σ.1.toEmbedding.trans φ₂ := by
  constructor
  · intro hEq
    have hV : Finset.univ.map φ₁ = Finset.univ.map φ₂ := congrArg Ribbon.V hEq
    have hA : α.U.map φ₁ = α.U.map φ₂ := congrArg Ribbon.A hEq
    have hB : α.V.map φ₁ = α.V.map φ₂ := congrArg Ribbon.B hEq
    have hE : α.E.map (mapNonDiagEdge φ₁) = α.E.map (mapNonDiagEdge φ₂) := congrArg Ribbon.E hEq
    have hsurj : ∀ u : Fin α.v, ∃ w : Fin α.v, φ₂ w = φ₁ u := fun u ↦ by
      have hmem : φ₁ u ∈ Finset.univ.map φ₂ := hV ▸ Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
      obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem
      exact ⟨w, hw⟩
    choose f hf using hsurj
    have hfinj : Function.Injective f := fun u₁ u₂ h ↦
      φ₁.injective (by rw [← hf u₁, ← hf u₂, h])
    let σ : Equiv.Perm (Fin α.v) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hφ : φ₁ = σ.toEmbedding.trans φ₂ := Function.Embedding.ext fun u ↦ (hf u).symm
    have hσU : α.U.map σ.toEmbedding = α.U := by
      have h1 : (α.U.map σ.toEmbedding).map φ₂ = α.U.map φ₂ := by
        rw [Finset.map_map, ← hφ, hA]
      ext x
      have := Finset.ext_iff.mp h1 (φ₂ x)
      simpa [φ₂.injective.eq_iff] using this
    have hσV : α.V.map σ.toEmbedding = α.V := by
      have h1 : (α.V.map σ.toEmbedding).map φ₂ = α.V.map φ₂ := by
        rw [Finset.map_map, ← hφ, hB]
      ext x
      have := Finset.ext_iff.mp h1 (φ₂ x)
      simpa [φ₂.injective.eq_iff] using this
    have hσE : α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E := by
      have h1 : (α.E.map (mapNonDiagEdge σ.toEmbedding)).map (mapNonDiagEdge φ₂) =
          α.E.map (mapNonDiagEdge φ₂) := by
        rw [Multiset.map_map]
        have : α.E.map (mapNonDiagEdge φ₂ ∘ mapNonDiagEdge σ.toEmbedding) =
            α.E.map (mapNonDiagEdge φ₁) := by
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          rw [Function.comp_apply, ← mapNonDiagEdge_trans, ← hφ]
        rw [this, hE]
      exact Multiset.map_injective (mapNonDiagEdge_injective φ₂) h1
    exact ⟨⟨σ, ⟨hσU, hσV, hσE⟩⟩, hφ⟩
  · rintro ⟨⟨σ, hσU, hσV, hσE⟩, rfl⟩
    ext1
    · change Finset.univ.map (σ.toEmbedding.trans φ₂) = Finset.univ.map φ₂
      rw [← Finset.map_map]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ⁻¹ x, by simp⟩
    · change α.E.map (mapNonDiagEdge (σ.toEmbedding.trans φ₂)) = α.E.map (mapNonDiagEdge φ₂)
      have h1 : α.E.map (mapNonDiagEdge (σ.toEmbedding.trans φ₂)) =
          (α.E.map (mapNonDiagEdge σ.toEmbedding)).map (mapNonDiagEdge φ₂) := by
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun e _ ↦ mapNonDiagEdge_trans _ _ e
      rw [h1, hσE]
    · change α.U.map (σ.toEmbedding.trans φ₂) = α.U.map φ₂
      rw [← Finset.map_map, hσU]
    · change α.V.map (σ.toEmbedding.trans φ₂) = α.V.map φ₂
      rw [← Finset.map_map, hσV]

/-- Set of distinct ribbons of shape `α` on `Fin n`. -/
noncomputable def ribbons (α : Shape) (n : ℕ) : Finset (Ribbon n) := by
  classical
  exact Finset.univ.image (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ)

/-- Finite-type instance on the automorphism group `α.autGroup` of a shape. -/
noncomputable instance instFintypeAutGroup (α : Shape) : Fintype α.autGroup := by
  classical exact inferInstance

/-- **Fact (`lem:injective-graph-matrices`, `technical-preliminaries.tex:234-237`)**:
`M_α = |Aut(α)| • ∑_{R ribbon of shape α} M_R`. -/
theorem graphMatrix_eq_card_aut_smul_sum_ribbons (p : ℝ) (α : Shape) (n : ℕ)
    (ω : NonDiagEdge n → Bool) :
    α.graphMatrix p n ω =
      (Fintype.card α.autGroup : ℝ) • ∑ R ∈ α.ribbons n, R.matrix p ω := by
  classical
  rw [graphMatrix, Finset.smul_sum]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin α.v ↪ Fin n)))
    (t := α.ribbons n) (g := fun φ ↦ α.embed φ)
    (fun φ _ ↦ by simp [ribbons]) (fun φ ↦ (α.embed φ).matrix p ω)
  rw [← hfib]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hcong : ∀ φ ∈ Finset.univ.filter (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ = R),
      (α.embed φ).matrix p ω = R.matrix p ω := fun φ hφ ↦ by
    rw [(Finset.mem_filter.mp hφ).2]
  rw [Finset.sum_congr rfl hcong, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  simp only [ribbons, Finset.mem_image, Finset.mem_univ, true_and] at hR
  obtain ⟨φ₀, rfl⟩ := hR
  have hcard : (Finset.univ.filter (fun φ : Fin α.v ↪ Fin n ↦ α.embed φ = α.embed φ₀)).card =
      Fintype.card α.autGroup := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun φ hφ ↦ Classical.choose
        ((α.embed_eq_embed_iff φ φ₀).mp (Finset.mem_filter.mp hφ).2)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro φ₁ hφ₁ φ₂ hφ₂ hEq
      have h1 :=
        Classical.choose_spec ((α.embed_eq_embed_iff φ₁ φ₀).mp (Finset.mem_filter.mp hφ₁).2)
      have h2 :=
        Classical.choose_spec ((α.embed_eq_embed_iff φ₂ φ₀).mp (Finset.mem_filter.mp hφ₂).2)
      rw [h1, h2, hEq]
    · intro σ _
      refine ⟨σ.1.toEmbedding.trans φ₀, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (α.embed_eq_embed_iff _ _).mpr ⟨σ, rfl⟩⟩
      · have hspec := Classical.choose_spec
          ((α.embed_eq_embed_iff (σ.1.toEmbedding.trans φ₀) φ₀).mp
            ((α.embed_eq_embed_iff _ _).mpr ⟨σ, rfl⟩))
        apply Subtype.ext
        apply Equiv.ext
        intro x
        exact φ₀.injective (congrArg (fun f : Fin α.v ↪ Fin n ↦ f x) hspec.symm)
  exact congrArg (Nat.cast (R := ℝ)) hcard

/-- Shape isomorphism between two shapes (`technical-preliminaries.tex:204-210`). -/
structure Iso (α β : Shape) where
  /-- Vertex bijection `Fin α.v ≃ Fin β.v`. -/
  toEquiv : Fin α.v ≃ Fin β.v
  /-- Preserves left boundary `U`. -/
  map_U : α.U.map toEquiv.toEmbedding = β.U
  /-- Preserves right boundary `V`. -/
  map_V : α.V.map toEquiv.toEmbedding = β.V
  /-- Preserves edge multiset `E`. -/
  map_E : α.E.map (mapNonDiagEdge toEquiv.toEmbedding) = β.E

/-- Isomorphic shapes have equal graph matrices. -/
theorem graphMatrix_eq_of_iso {α β : Shape} (e : α.Iso β) (p : ℝ) (n : ℕ)
    (ω : NonDiagEdge n → Bool) :
    α.graphMatrix p n ω = β.graphMatrix p n ω := by
  unfold graphMatrix
  refine Finset.sum_bij (fun φ _ ↦ e.toEquiv.symm.toEmbedding.trans φ)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro φ₁ _ φ₂ _ hEq
    refine Function.Embedding.ext fun x ↦ ?_
    have := congrArg (fun f : Fin β.v ↪ Fin n ↦ f (e.toEquiv x)) hEq
    simpa using this
  · intro ψ _
    refine ⟨e.toEquiv.toEmbedding.trans ψ, Finset.mem_univ _, ?_⟩
    ext x; simp
  · intro φ _
    congr 1
    ext1
    · change Finset.univ.map φ = Finset.univ.map (e.toEquiv.symm.toEmbedding.trans φ)
      rw [← Finset.map_map]
      congr 1; ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, true_iff]
      exact ⟨e.toEquiv x, by simp⟩
    · change α.E.map (mapNonDiagEdge φ) =
        β.E.map (mapNonDiagEdge (e.toEquiv.symm.toEmbedding.trans φ))
      rw [← e.map_E, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      simp only [Function.comp_apply, ← mapNonDiagEdge_trans]
      congr 1; ext x; simp
    · change α.U.map φ = β.U.map (e.toEquiv.symm.toEmbedding.trans φ)
      rw [← e.map_U, Finset.map_map]
      congr 1; ext x; simp
    · change α.V.map φ = β.V.map (e.toEquiv.symm.toEmbedding.trans φ)
      rw [← e.map_V, Finset.map_map]
      congr 1; ext x; simp

/-- `|Aut(trivial k)| = k!` and `M_{trivial k}` is `k!` times the degree-`k` block identity
(`technical-preliminaries.tex:297`). -/
theorem graphMatrix_trivial (p : ℝ) (k n : ℕ) (ω : NonDiagEdge n → Bool)
    (I J : Finset (Fin n)) :
    (Shape.trivial k).graphMatrix p n ω I J =
      if I = J ∧ I.card = k then (Nat.factorial k : ℝ) else 0 := by
  classical
  simp only [graphMatrix, Matrix.sum_apply, Ribbon.matrix, Matrix.of_apply, embed, trivial,
    Multiset.map_zero, pBiasedCharMultiset_zero]
  change ∑ φ : Fin k ↪ Fin n,
      (if I = Finset.univ.map φ ∧ J = Finset.univ.map φ then (1 : ℝ) else 0) = _
  by_cases hIJ : I = J ∧ I.card = k
  · rcases hIJ with ⟨rfl, hcard⟩
    simp only [and_self, hcard, ↓reduceIte]
    have hfilt : ∀ φ : Fin k ↪ Fin n,
        (if I = Finset.univ.map φ then (1 : ℝ) else 0) =
          if Finset.univ.map φ = I then 1 else 0 := fun φ ↦ by
      simp [eq_comm]
    rw [Finset.sum_congr rfl fun φ _ ↦ hfilt φ, Finset.sum_boole]
    have hcnt : (Finset.univ.filter fun φ : Fin k ↪ Fin n ↦ Finset.univ.map φ = I).card =
        Nat.factorial k := by
      have heq : (Finset.univ.filter fun φ : Fin k ↪ Fin n ↦ Finset.univ.map φ = I).card =
          Fintype.card (Fin k ≃ I) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun φ hφ ↦ Equiv.ofBijective
            (fun i ↦ ⟨φ i, by
              rw [← (Finset.mem_filter.mp hφ).2]
              exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
            ⟨fun i j h ↦ φ.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
              rw [← (Finset.mem_filter.mp hφ).2] at hy
              obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy
              exact ⟨i, Subtype.ext hi⟩⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro φ₁ _ φ₂ _ hEq
          exact Function.Embedding.ext fun i ↦ congrArg (fun f : Fin k ≃ I ↦ (f i).1) hEq
        · intro e _
          refine ⟨⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h)⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            ext y
            simp only [Finset.mem_map, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
              fun hy ↦ ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩
          · ext i; rfl
      rw [heq]
      have hequiv : (Fin k ≃ I) ≃ Equiv.Perm (Fin k) :=
        Equiv.equivCongr (Equiv.refl (Fin k)) (I.equivFin.trans (finCongr hcard))
      rw [Fintype.card_congr hequiv, Fintype.card_perm, Fintype.card_fin]
    rw [hcnt]
  · rw [ite_eq_right hIJ]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    split_ifs with h
    · exfalso
      apply hIJ
      refine ⟨h.1.trans h.2.symm, ?_⟩
      rw [h.1, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · rfl

end Shape

/-! ### Worked examples from `technical-preliminaries.tex:245-269` -/

/-- Worked example ribbon (`technical-preliminaries.tex:245-256`):
`V = {0, 1, 2}`, `A = {0, 1}`, `B = {2}`, `E = {{0, 2}, {1, 2}}` (0-indexed on `Fin 3`). -/
def exampleRibbon : Ribbon 3 where
  V := Finset.univ
  E := {⟨s((0 : Fin 3), 2), by decide⟩, ⟨s((1 : Fin 3), 2), by decide⟩}
  A := {0, 1}
  B := {2}
  hA := Finset.subset_univ _
  hB := Finset.subset_univ _
  hE := fun _ _ v _ ↦ Finset.mem_univ v

/-- Worked example shape (`technical-preliminaries.tex:258-269`):
`v = 3`, `U = {0, 1}`, `V = {2}`, `E = {{0, 2}, {1, 2}}`. -/
@[expose]
def exampleShape : Shape where
  v := 3
  E := {⟨s((0 : Fin 3), 2), by decide⟩, ⟨s((1 : Fin 3), 2), by decide⟩}
  U := {0, 1}
  V := {2}

/-- `exampleShape` embeds via the identity to `exampleRibbon`. -/
theorem exampleShape_embed_refl :
    exampleShape.embed (Function.Embedding.refl (Fin 3)) = exampleRibbon := by
  ext1
  · rfl
  · simp [exampleShape, exampleRibbon, Shape.embed]
  · simp [exampleShape, exampleRibbon, Shape.embed]
  · simp [exampleShape, exampleRibbon, Shape.embed]

/-! ### Shape composition and multi-shape intersection patterns -/

/-- Gluing two composable shapes `α, β` along a bijection `φ : α.V ≃ β.U`
(`norm-bounds-and-factoring.tex:148-153`). -/
noncomputable def Shape.comp (α β : Shape) (φ : α.V ≃ β.U) : Shape :=
  let S : Type := Fin α.v ⊕ { b : Fin β.v // b ∉ β.U }
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let fα : Fin α.v ↪ Fin (Fintype.card S) :=
    ⟨fun a ↦ eS (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (eS.injective h)⟩
  let fβ : Fin β.v ↪ Fin (Fintype.card S) :=
    ⟨fun b ↦ if hb : b ∈ β.U then eS (Sum.inl (φ.symm ⟨b, hb⟩).1) else eS (Sum.inr ⟨b, hb⟩),
      by
        intro b₁ b₂ h
        by_cases h₁ : b₁ ∈ β.U <;> by_cases h₂ : b₂ ∈ β.U
        · simp only [h₁, h₂, ↓reduceDIte] at h
          have := φ.symm.injective (Subtype.ext (Sum.inl.inj (eS.injective h)))
          exact congrArg Subtype.val this
        · simp only [h₁, h₂, ↓reduceDIte] at h
          exact nomatch (eS.injective h)
        · simp only [h₁, h₂, ↓reduceDIte] at h
          exact nomatch (eS.injective h)
        · simp only [h₁, h₂, ↓reduceDIte] at h
          exact congrArg Subtype.val (Sum.inr.inj (eS.injective h))⟩
  { v := Fintype.card S
    E := α.E.map (mapNonDiagEdge fα) + β.E.map (mapNonDiagEdge fβ)
    U := α.U.map fα
    V := β.V.map fβ }

/-- Vertex count of `Shape.comp α β φ` is `α.v + β.v - |β.U|`. -/
theorem Shape.comp_v (α β : Shape) (φ : α.V ≃ β.U) :
    (Shape.comp α β φ).v = α.v + β.v - β.U.card := by
  simp only [Shape.comp, Fintype.card_sum, Fintype.card_fin]
  have hcomp : Fintype.card { b : Fin β.v // b ∉ β.U } = β.v - β.U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hle : β.U.card ≤ β.v := by
    calc β.U.card ≤ (Finset.univ : Finset (Fin β.v)).card :=
      Finset.card_le_card (Finset.subset_univ _)
      _ = β.v := by simp
  omega

/-- Edge count of `Shape.comp α β φ` is `|E(α)| + |E(β)|`. -/
theorem Shape.comp_E_card (α β : Shape) (φ : α.V ≃ β.U) :
    (Shape.comp α β φ).E.card = α.E.card + β.E.card := by
  simp [Shape.comp]

/-- Boundary sizes of `Shape.comp α β φ`. -/
theorem Shape.comp_U_V_card (α β : Shape) (φ : α.V ≃ β.U) :
    (Shape.comp α β φ).U.card = α.U.card ∧ (Shape.comp α β φ).V.card = β.V.card := by
  simp [Shape.comp]

/-- Disjoint union of vertex sets of a tuple of `k + 1` shapes `α : Fin (k + 1) → Shape`. -/
abbrev VertSum {k : ℕ} (α : Fin (k + 1) → Shape) : Type :=
  Σ i : Fin (k + 1), Fin (α i).v

/-- **Definition (`def:intersection-pattern`, `norm-bounds-and-factoring.tex:160-169`)**:
an intersection pattern `P` for `k + 1` shapes `α_0, …, α_k` is a `Finpartition` of the disjoint
union of their vertex sets such that vertices within each `α_i` lie in distinct blocks, and each
adjacent boundary pair `(V_{α_i}, U_{α_{i+1}})` occupies the same set of blocks. -/
@[ext]
structure IntersectionPattern {k : ℕ} (α : Fin (k + 1) → Shape) where
  /-- Partition of `VertSum α` into super-vertices. -/
  part : Finpartition (Finset.univ : Finset (VertSum α))
  /-- Injectivity within every factor `α_i`. -/
  inj_within : ∀ (i : Fin (k + 1)) (u v : Fin (α i).v),
    part.part ⟨i, u⟩ = part.part ⟨i, v⟩ → u = v
  /-- Adjacent boundaries `V_{α_i}` and `U_{α_{i+1}}` glue onto the same set of blocks. -/
  boundary_eq : ∀ (i : Fin k),
    (α i.castSucc).V.image (fun v ↦ part.part ⟨i.castSucc, v⟩) =
      (α i.succ).U.image (fun u ↦ part.part ⟨i.succ, u⟩)

namespace IntersectionPattern

/-- `IntersectionPattern α` has decidable equality via `part`. -/
noncomputable instance instDecidableEq {k : ℕ} (α : Fin (k + 1) → Shape) :
    DecidableEq (IntersectionPattern α) := by
  classical
  exact inferInstance

/-- `IntersectionPattern α` is a finite type. -/
noncomputable instance instFintype {k : ℕ} (α : Fin (k + 1) → Shape) :
    Fintype (IntersectionPattern α) := by
  classical
  have hinj : Function.Injective (fun P : IntersectionPattern α ↦ P.part.parts) := fun P Q h ↦ by
    ext1; exact Finpartition.ext h
  exact Fintype.ofInjective _ hinj

/-- Set of intersecting super-vertices `Int(P)`: blocks of size at least 2
(`norm-bounds-and-factoring.tex:165`). -/
def intersectingBlocks {k : ℕ} {α : Fin (k + 1) → Shape} (P : IntersectionPattern α) :
    Finset (Finset (VertSum α)) :=
  P.part.parts.filter fun B ↦ 2 ≤ B.card

/-- Canonical numbering of the blocks of `P` by `Fin P.part.parts.card`. -/
noncomputable def blockEquiv {k : ℕ} {α : Fin (k + 1) → Shape} (P : IntersectionPattern α) :
    P.part.parts ≃ Fin P.part.parts.card :=
  P.part.parts.equivFin

/-- Canonical projection from `VertSum α` to the vertex set `Fin P.part.parts.card` of `α_P`. -/
noncomputable def proj {k : ℕ} {α : Fin (k + 1) → Shape} (P : IntersectionPattern α)
    (x : VertSum α) : Fin P.part.parts.card :=
  P.blockEquiv ⟨P.part.part x, P.part.part_mem.mpr (Finset.mem_univ x)⟩

/-- Embedding of factor `α_i` into `Fin P.part.parts.card`. -/
noncomputable def factorEmbed {k : ℕ} {α : Fin (k + 1) → Shape} (P : IntersectionPattern α)
    (i : Fin (k + 1)) : Fin (α i).v ↪ Fin P.part.parts.card :=
  ⟨fun u ↦ P.proj ⟨i, u⟩, fun u v h ↦
    P.inj_within i u v (congrArg Subtype.val (P.blockEquiv.injective h))⟩

/-- **Definition (`norm-bounds-and-factoring.tex:171-175`)**:
the intersection shape `α_P` obtained by contracting every block of `P` into a single super-vertex
and keeping all multiset edges. -/
@[expose]
noncomputable def toShape {k : ℕ} {α : Fin (k + 1) → Shape}
    (P : IntersectionPattern α) : Shape where
  v := P.part.parts.card
  E := ∑ i : Fin (k + 1), (α i).E.map (mapNonDiagEdge (P.factorEmbed i))
  U := (α 0).U.map (P.factorEmbed 0)
  V := (α (Fin.last k)).V.map (P.factorEmbed (Fin.last k))

/-- Product of `k + 1` matrices along `Fin (k + 1)`. -/
def finMatrixProd {ι : Type*} [Fintype ι] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Nat.rec (motive := fun m ↦ (Fin (m + 1) → Matrix ι ι ℝ) → Matrix ι ι ℝ)
    (fun f ↦ f 0)
    (fun m ih f ↦ ih (fun i ↦ f i.castSucc) * f (Fin.last (m + 1)))
    k M

/-- Inductive characterization of `finMatrixProd` on `k = 0`. -/
@[simp]
theorem finMatrixProd_zero {ι : Type*} [Fintype ι]
    (M : Fin 1 → Matrix ι ι ℝ) :
    finMatrixProd M = M 0 := by
  simp [finMatrixProd]

/-- Inductive characterization of `finMatrixProd` on `k + 1`. -/
theorem finMatrixProd_succ {ι : Type*} [Fintype ι] {k : ℕ}
    (M : Fin (k + 2) → Matrix ι ι ℝ) :
    finMatrixProd M =
      finMatrixProd (fun i : Fin (k + 1) ↦ M i.castSucc) * M (Fin.last (k + 1)) := by
  simp [finMatrixProd]

/-- Closed-form composition of a tuple of `k + 1` ribbons `R : Fin (k + 1) → Ribbon n`. -/
@[expose]
def ribbonChainComp {n k : ℕ} (R : Fin (k + 1) → Ribbon n) : Ribbon n where
  V := Finset.univ.biUnion fun i ↦ (R i).V
  E := ∑ i : Fin (k + 1), (R i).E
  A := (R 0).A
  B := (R (Fin.last k)).B
  hA := (R 0).hA.trans
    (Finset.subset_biUnion_of_mem (u := fun i : Fin (k + 1) ↦ (R i).V) (Finset.mem_univ 0))
  hB := (R (Fin.last k)).hB.trans
    (Finset.subset_biUnion_of_mem (u := fun i : Fin (k + 1) ↦ (R i).V)
      (Finset.mem_univ (Fin.last k)))
  hE := by
    intro e he v hv
    have : ∃ i : Fin (k + 1), e ∈ (R i).E := by
      classical
      suffices ∀ s : Finset (Fin (k + 1)), e ∈ ∑ i ∈ s, (R i).E → ∃ i ∈ s, e ∈ (R i).E by
        obtain ⟨i, _, hi⟩ := this Finset.univ he
        exact ⟨i, hi⟩
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Multiset.mem_add]
        rintro (hea | hes)
        · exact ⟨a, Finset.mem_insert_self a s, hea⟩
        · obtain ⟨i, his, hi⟩ := ih hes
          exact ⟨i, Finset.mem_insert_of_mem his, hi⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (R i).hE e hi v hv⟩

/-- `ribbonChainComp` on `k = 0` equals `R 0`. -/
theorem ribbonChainComp_zero {n : ℕ} (R : Fin 1 → Ribbon n) :
    ribbonChainComp R = R 0 := by
  ext1
  · ext v
    simp only [ribbonChainComp, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ by rwa [Fin.eq_zero i] at hi, fun h ↦ ⟨0, h⟩⟩
  · simp [ribbonChainComp]
  · rfl
  · rfl

/-- `ribbonChainComp` on `k + 1` factors as prefix chain composed with the last ribbon. -/
theorem ribbonChainComp_succ {n k : ℕ} (R : Fin (k + 2) → Ribbon n)
    (h : (R (Fin.last k).castSucc).B = (R (Fin.last (k + 1))).A) :
    ribbonChainComp R =
      (ribbonChainComp (fun i : Fin (k + 1) ↦ R i.castSucc)).comp (R (Fin.last (k + 1))) h := by
  ext1
  · ext v
    simp only [ribbonChainComp, Ribbon.comp, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (fun h ↦ Or.inr h) (fun j h ↦ Or.inl ⟨j, h⟩) i hi
    · rintro (⟨j, hj⟩ | hlast)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last (k + 1), hlast⟩
  · simp [ribbonChainComp, Ribbon.comp, Fin.sum_univ_castSucc]
  · rfl
  · rfl

/-- Product of `k + 1` ribbon matrices equals the composed ribbon matrix when consecutive
boundaries match, and `0` otherwise. -/
theorem finMatrixProd_ribbonMatrix {n k : ℕ} (p : ℝ) (R : Fin (k + 1) → Ribbon n)
    (ω : NonDiagEdge n → Bool) :
    finMatrixProd (fun i ↦ (R i).matrix p ω) =
      if ∀ i : Fin k, (R i.castSucc).B = (R i.succ).A then
        (ribbonChainComp R).matrix p ω
      else 0 := by
  induction k with
  | zero =>
    simp [finMatrixProd_zero, ribbonChainComp_zero]
  | succ k ih =>
    rw [finMatrixProd_succ, ih (fun i ↦ R i.castSucc)]
    by_cases hpre : ∀ i : Fin k, (R i.castSucc.castSucc).B = (R i.succ.castSucc).A
    · rw [ite_eq_left hpre]
      by_cases hlast : (R (Fin.last k).castSucc).B = (R (Fin.last (k + 1))).A
      · have hall : ∀ i : Fin (k + 1), (R i.castSucc).B = (R i.succ).A := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · exact hlast
          · intro j; exact hpre j
        rw [ite_eq_left hall, ribbonChainComp_succ R hlast]
        exact (Ribbon.matrix_comp p (ribbonChainComp fun i : Fin (k + 1) ↦ R i.castSucc)
          (R (Fin.last (k + 1))) hlast ω).symm
      · have hnot : ¬ ∀ i : Fin (k + 1), (R i.castSucc).B = (R i.succ).A := fun hall ↦
          hlast (hall (Fin.last k))
        rw [ite_eq_right hnot]
        exact Ribbon.matrix_mul_eq_zero_of_ne p
          (ribbonChainComp fun i : Fin (k + 1) ↦ R i.castSucc) (R (Fin.last (k + 1))) hlast ω
    · have hnot : ¬ ∀ i : Fin (k + 1), (R i.castSucc).B = (R i.succ).A := fun hall ↦
        hpre fun j ↦ hall j.castSucc
      rw [ite_eq_right hpre, ite_eq_right hnot, Matrix.zero_mul]

/-- Multilinear expansion of `finMatrixProd` of sums. -/
theorem finMatrixProd_sum {ι : Type*} [Fintype ι] {k : ℕ}
    {τ : Fin (k + 1) → Type*} [∀ i, Fintype (τ i)]
    (M : ∀ i : Fin (k + 1), τ i → Matrix ι ι ℝ) :
    finMatrixProd (fun i ↦ ∑ x : τ i, M i x) =
      ∑ f : (∀ i : Fin (k + 1), τ i), finMatrixProd (fun i ↦ M i (f i)) := by
  induction k with
  | zero =>
    simp only [finMatrixProd_zero]
    refine Finset.sum_bij (fun x _ i ↦ Fin.cases x (fun j ↦ nomatch j) i)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ _ x₂ _ hEq
      exact congrFun hEq 0
    · intro f _
      refine ⟨f 0, Finset.mem_univ _, ?_⟩
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi; rfl
    · intro x _; rfl
  | succ k ih =>
    rw [finMatrixProd_succ, ih (fun i ↦ M i.castSucc), Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    have hpair : ∑ f : (∀ i : Fin (k + 1), τ i.castSucc), ∑ y : τ (Fin.last (k + 1)),
        finMatrixProd (fun i : Fin (k + 1) ↦ M i.castSucc (f i)) * M (Fin.last (k + 1)) y =
        ∑ p : (∀ i : Fin (k + 1), τ i.castSucc) × τ (Fin.last (k + 1)),
          finMatrixProd (fun i : Fin (k + 1) ↦ M i.castSucc (p.1 i)) * M (Fin.last (k + 1)) p.2 :=
      (Fintype.sum_prod_type
        (fun p : (∀ i : Fin (k + 1), τ i.castSucc) × τ (Fin.last (k + 1)) ↦
          finMatrixProd (fun i : Fin (k + 1) ↦ M i.castSucc (p.1 i)) *
            M (Fin.last (k + 1)) p.2)).symm
    rw [hpair]
    refine Finset.sum_bij
      (fun p _ i ↦ Fin.lastCases p.2 p.1 i)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ hEq
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · have := congrFun hEq i.castSucc
        simpa using this
      · have := congrFun hEq (Fin.last (k + 1))
        simpa using this
    · intro g _
      refine ⟨(fun i ↦ g i.castSucc, g (Fin.last (k + 1))), Finset.mem_univ _, ?_⟩
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp
    · intro p _
      rw [finMatrixProd_succ]
      simp

/-- Embedding `P.toShape` along `Φ` equals the chain composition of
`(α i).embed ((P.factorEmbed i).trans Φ)`. -/
theorem embed_toShape_eq_ribbonChainComp {n k : ℕ} {α : Fin (k + 1) → Shape}
    (P : IntersectionPattern α) (Φ : Fin P.part.parts.card ↪ Fin n) :
    P.toShape.embed Φ =
      ribbonChainComp (fun i ↦ (α i).embed ((P.factorEmbed i).trans Φ)) := by
  ext1
  · ext v
    simp only [Shape.embed, toShape, ribbonChainComp, Finset.mem_map, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Function.Embedding.trans_apply]
    constructor
    · rintro ⟨b, _, rfl⟩
      obtain ⟨x, _, hx⟩ := P.part.part_surjOn (P.blockEquiv.symm b).2
      refine ⟨x.1, x.2, ?_⟩
      change Φ (P.proj x) = Φ b
      congr 1
      unfold proj
      have : (⟨P.part.part x, P.part.part_mem.mpr (Finset.mem_univ x)⟩ : P.part.parts) =
          P.blockEquiv.symm b := Subtype.ext hx
      rw [this, Equiv.apply_symm_apply]
    · rintro ⟨i, u, rfl⟩
      exact ⟨P.factorEmbed i u, Finset.mem_univ _, rfl⟩
  · simp only [Shape.embed, toShape, ribbonChainComp]
    have hmap_sum : ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) →
      Multiset (NonDiagEdge P.part.parts.card)),
        (∑ i ∈ s, f i).map (mapNonDiagEdge Φ) = ∑ i ∈ s, (f i).map (mapNonDiagEdge Φ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    exact (mapNonDiagEdge_trans (P.factorEmbed i) Φ e).symm
  · simp [Shape.embed, toShape, ribbonChainComp, Finset.map_map]
  · simp [Shape.embed, toShape, ribbonChainComp, Finset.map_map]

/-- Adjacent embedded boundaries match for embeddings factoring through an `IntersectionPattern`. -/
theorem boundary_match_of_pattern {n k : ℕ} {α : Fin (k + 1) → Shape}
    (P : IntersectionPattern α) (Φ : Fin P.part.parts.card ↪ Fin n) (i : Fin k) :
    ((α i.castSucc).embed ((P.factorEmbed i.castSucc).trans Φ)).B =
      ((α i.succ).embed ((P.factorEmbed i.succ).trans Φ)).A := by
  simp only [Shape.embed]
  ext w
  simp only [Finset.mem_map, Function.Embedding.trans_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hmem : P.part.part ⟨i.castSucc, v⟩ ∈
        (α i.succ).U.image (fun u ↦ P.part.part ⟨i.succ, u⟩) := by
      rw [← P.boundary_eq i]
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hmem
    refine ⟨u, hu, ?_⟩
    congr 1
    change P.proj ⟨i.succ, u⟩ = P.proj ⟨i.castSucc, v⟩
    unfold proj
    congr 1
    exact Subtype.ext hEq
  · rintro ⟨u, hu, rfl⟩
    have hmem : P.part.part ⟨i.succ, u⟩ ∈
        (α i.castSucc).V.image (fun v ↦ P.part.part ⟨i.castSucc, v⟩) := by
      rw [P.boundary_eq i]
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hmem
    refine ⟨v, hv, ?_⟩
    congr 1
    change P.proj ⟨i.castSucc, v⟩ = P.proj ⟨i.succ, u⟩
    unfold proj
    congr 1
    exact Subtype.ext hEq

/-- **Proposition (`norm-bounds-and-factoring.tex:182-186`)**:
for any tuple of shapes `α_0, …, α_k`, the product of their graph matrices equals the sum of
graph matrices over all intersection patterns `P ∈ 𝒫_{α_0, …, α_k}`:
`M_{α_0} ⋯ M_{α_k} = ∑ P, M_{α_P}`. -/
theorem prod_graphMatrix_eq_sum_intersectionShape {k : ℕ} (α : Fin (k + 1) → Shape)
    (p : ℝ) (n : ℕ) (ω : NonDiagEdge n → Bool) :
    finMatrixProd (fun i ↦ (α i).graphMatrix p n ω) =
      ∑ P : IntersectionPattern α, P.toShape.graphMatrix p n ω := by
  classical
  simp only [Shape.graphMatrix]
  rw [finMatrixProd_sum]
  simp_rw [finMatrixProd_ribbonMatrix]
  rw [← Finset.sum_filter (s := Finset.univ)]
  have hRHS : ∑ P : IntersectionPattern α, ∑ Φ : Fin P.part.parts.card ↪ Fin n,
      (P.toShape.embed Φ).matrix p ω =
      ∑ x : (Σ P : IntersectionPattern α, Fin P.part.parts.card ↪ Fin n),
        (x.1.toShape.embed x.2).matrix p ω :=
    (Fintype.sum_sigma
      (fun x : (Σ P : IntersectionPattern α, Fin P.part.parts.card ↪ Fin n) ↦
        (x.1.toShape.embed x.2).matrix p ω)).symm
  change _ = ∑ P : IntersectionPattern α, ∑ Φ : Fin P.part.parts.card ↪ Fin n,
      (P.toShape.embed Φ).matrix p ω
  rw [hRHS]
  symm
  let fwd : (Σ P : IntersectionPattern α, Fin P.part.parts.card ↪ Fin n) →
      (∀ i : Fin (k + 1), Fin (α i).v ↪ Fin n) :=
    fun x i ↦ (x.1.factorEmbed i).trans x.2
  refine Finset.sum_bij (fun x _ ↦ fwd x) ?_ ?_ ?_ ?_
  · intro ⟨P, Φ⟩ _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun i ↦ boundary_match_of_pattern P Φ i⟩
  · rintro ⟨P₁, Φ₁⟩ _ ⟨P₂, Φ₂⟩ _ hEq
    have hval : ∀ z : VertSum α, Φ₁ (P₁.proj z) = Φ₂ (P₂.proj z) := fun ⟨i, u⟩ ↦ by
      exact congrArg (fun f : Fin (α i).v ↪ Fin n ↦ f u) (congrFun hEq i)
    have hP : P₁ = P₂ := by
      ext1
      apply Finpartition.ext
      ext B
      have hpart : ∀ z : VertSum α, P₁.part.part z = P₂.part.part z := fun z ↦ by
        ext y
        rw [P₁.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z),
          P₂.part.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ z)]
        constructor <;> intro h
        · have hyz : Φ₁ (P₁.proj y) = Φ₁ (P₁.proj z) := by
            congr 1; unfold proj; congr 1; exact Subtype.ext h
          rw [hval y, hval z] at hyz
          exact congrArg Subtype.val (P₂.blockEquiv.injective (Φ₂.injective hyz))
        · have hyz : Φ₂ (P₂.proj y) = Φ₂ (P₂.proj z) := by
            congr 1; unfold proj; congr 1; exact Subtype.ext h
          rw [← hval y, ← hval z] at hyz
          exact congrArg Subtype.val (P₁.blockEquiv.injective (Φ₁.injective hyz))
      constructor <;> intro hB
      · obtain ⟨z, _, rfl⟩ := P₁.part.part_surjOn hB
        rw [hpart z]
        exact P₂.part.part_mem.mpr (Finset.mem_univ z)
      · obtain ⟨z, _, rfl⟩ := P₂.part.part_surjOn hB
        rw [← hpart z]
        exact P₁.part.part_mem.mpr (Finset.mem_univ z)
    subst hP
    congr 1
    refine Function.Embedding.ext fun b ↦ ?_
    obtain ⟨z, _, hz⟩ := P₁.part.part_surjOn (P₁.blockEquiv.symm b).2
    have hzb : P₁.proj z = b := by
      unfold proj
      have : (⟨P₁.part.part z, P₁.part.part_mem.mpr (Finset.mem_univ z)⟩ : P₁.part.parts) =
          P₁.blockEquiv.symm b := Subtype.ext hz
      rw [this, Equiv.apply_symm_apply]
    rw [← hzb]
    exact hval z
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    let f : VertSum α → Fin n := fun z ↦ φ z.1 z.2
    let s : Setoid (VertSum α) := Setoid.ker f
    let part : Finpartition (Finset.univ : Finset (VertSum α)) := Finpartition.ofSetoid s
    have hpart_eq : ∀ z₁ z₂ : VertSum α, part.part z₁ = part.part z₂ ↔ f z₁ = f z₂ :=
      fun z₁ z₂ ↦ by
        rw [← part.mem_part_iff_part_eq_part (Finset.mem_univ z₁) (Finset.mem_univ z₂),
          Finpartition.mem_part_ofSetoid_iff_rel]
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    let P : IntersectionPattern α :=
      { part := part
        inj_within := fun i u v h ↦ (φ i).injective ((hpart_eq ⟨i, u⟩ ⟨i, v⟩).mp h)
        boundary_eq := fun i ↦ by
          have hb := hφ.2 i
          ext B
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨v, hv, rfl⟩
            have hmem : φ i.castSucc v ∈ ((α i.succ).embed (φ i.succ)).A := by
              rw [← hb]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
            obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp hmem
            exact ⟨u, hu, (hpart_eq ⟨i.succ, u⟩ ⟨i.castSucc, v⟩).mpr hfu⟩
          · rintro ⟨u, hu, rfl⟩
            have hmem : φ i.succ u ∈ ((α i.castSucc).embed (φ i.castSucc)).B := by
              rw [hb]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
            obtain ⟨v, hv, hfv⟩ := Finset.mem_map.mp hmem
            exact ⟨v, hv, (hpart_eq ⟨i.castSucc, v⟩ ⟨i.succ, u⟩).mpr hfv⟩ }
    have hrep : ∀ b : Fin P.part.parts.card, ∃ z : VertSum α, P.proj z = b := fun b ↦ by
      obtain ⟨z, _, hz⟩ := P.part.part_surjOn (P.blockEquiv.symm b).2
      refine ⟨z, ?_⟩
      unfold proj
      have : (⟨P.part.part z, P.part.part_mem.mpr (Finset.mem_univ z)⟩ : P.part.parts) =
          P.blockEquiv.symm b := Subtype.ext hz
      rw [this, Equiv.apply_symm_apply]
    let Φ : Fin P.part.parts.card ↪ Fin n :=
      ⟨fun b ↦ f (Classical.choose (hrep b)), fun b₁ b₂ h ↦ by
        have h1 := Classical.choose_spec (hrep b₁)
        have h2 := Classical.choose_spec (hrep b₂)
        have hpeq : P.part.part (Classical.choose (hrep b₁)) =
            P.part.part (Classical.choose (hrep b₂)) := (hpart_eq _ _).mpr h
        rw [← h1, ← h2]
        unfold proj
        congr 1
        exact Subtype.ext hpeq⟩
    refine ⟨⟨P, Φ⟩, Finset.mem_univ _, ?_⟩
    funext i
    refine Function.Embedding.ext fun u ↦ ?_
    simp only [fwd, Function.Embedding.trans_apply, Φ]
    have hspec := Classical.choose_spec (hrep (P.factorEmbed i u))
    have hpeq : P.part.part (Classical.choose (hrep (P.factorEmbed i u))) =
        P.part.part ⟨i, u⟩ := by
      exact congrArg Subtype.val (P.blockEquiv.injective hspec)
    exact (hpart_eq _ _).mp hpeq
  · intro ⟨P, Φ⟩ _
    rw [embed_toShape_eq_ribbonChainComp P Φ]

end IntersectionPattern

end Papers.arxiv_2111_09250

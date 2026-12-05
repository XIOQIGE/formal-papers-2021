module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422v1, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.TreeFaceInvolution
public import Papers.arxiv_2102_09422.IdealRelations
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Face-Involution Sign Negation, Determinant Descent, and Low-Dimensional Spaces

Algebraic sign negation of edge-partition generators under triangle face involutions, vanishing of
general `d` alternating-sign determinant maps on `IdealS2` over arbitrary commutative rings,
quotient descent, dimension bounds under pretransitivity or alternating sign maps, bases and
dimension-1 theorems for `d = 1, 2`, identification of `Det^{S^2}` with `-det^{S^2}` for `d = 2`,
uniqueness of `det^{S^2}`, and the triangle collinearity criterion over arbitrary fields, proved
under standard Lean axioms.

## Main declarations

- `LambdaS2.partitionGen_faceInvolution`, `LambdaS2.partitionGen_faceInvolution_of_ringChar_ne_two`,
  `LambdaS2.partitionGen_faceInvolutionGroup_smul`, `LambdaS2.partitionGen_mem_span_of_mem_orbit`.
- `detS2MultilinearOfSign_eq_zero_of_triangle_eq`, `detS2OfSign_mem_ker_of_triangle_eq`,
  `idealS2_le_ker_detS2OfSign`, `LambdaS2.detS2OfSign`, `LambdaS2.detS2OfSign_mkQ`,
  `LambdaS2.detS2OfSign_distinguished`, `LambdaS2.detS2OfSign_partitionGen`,
  `sgn_faceInvolution_of_lt`, `LambdaS2.span_distinguished_eq_top_of_isPretransitive`,
  `finrank_lambdaS2_le_one_of_isPretransitive`, `LambdaS2.distinguished_ne_zero_of_sgn`,
  `one_le_finrank_lambdaS2_of_sgn`, `one_le_finrank_lambdaS2_of_sgn_pm_one`.
- `idealS2_two_eq_bot`, `basisDistinguishedOne`, `finrank_lambdaS2_two`, `finrank_lambdaS2_four`,
  `basisDistinguishedTwo`, `LambdaS2.distinguished_two_eq_neg`,
  `detS2MultilinearOfSign_epsilonS2Two_eq_neg`, `detS2OfSign_epsilonS2Two_eq_neg_detS2FinTwo`,
  `detS2FinTwoMultilinear_eq_zero_of_triangle_eq`, `idealS2_le_ker_detS2FinTwo`,
  `detS2FinTwo_mem_ker_idealS2`, `LambdaS2.detS2FinTwo`, `LambdaS2.detS2FinTwo_distinguished`,
  `detS2FinTwoMultilinear_unique`, `detS2MultilinearOfSign_epsilonS2Two_unique`,
  `detS2FinTwoMultilinear_eq_zero_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.09422v1`):
- Section 1.1, Remark 1.4 (`rem14`, `main.tex:217-244`).
- Section 3.2, Lemma 3.7 (`keylemma`, `main.tex:1290-1474`).
- Section 4, Remark 4.1 (`main.tex:1503-1516`).
- Section 5.1, Remark 5.1 (`main.tex:2019-2025`).
- Section 5.3, Remark 5.7 (`rem51`, `main.tex:2171-2196`).
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset
open scoped TensorProduct

section KeyLemmaAlgebraic

private lemma exists_lt_lt_eq_faceSym2Set {V : Type*} [LinearOrder V] {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ a b c : V, a < b ∧ b < c ∧ faceSym2Set x y z = faceSym2Set a b c := by
  have hp : faceSym2Set x z y = faceSym2Set x y z ∧ faceSym2Set y x z = faceSym2Set x y z ∧
      faceSym2Set y z x = faceSym2Set x y z ∧ faceSym2Set z x y = faceSym2Set x y z ∧
      faceSym2Set z y x = faceSym2Set x y z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext e; simp only [mem_faceSym2Set, Sym2.eq_swap]; tauto)
  rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;> rcases lt_or_gt_of_ne hyz with hyz' | hzy'
  · exact ⟨x, y, z, hxy', hyz', rfl⟩
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      [exact ⟨x, z, y, hxz', hzy', hp.1.symm⟩; exact ⟨z, x, y, hzx', hxy', hp.2.2.2.1.symm⟩]
  · rcases lt_or_gt_of_ne hxz with hxz' | hzx' <;>
      [exact ⟨y, x, z, hyx', hxz', hp.2.1.symm⟩; exact ⟨y, z, x, hyz', hzx', hp.2.2.1.symm⟩]
  · exact ⟨z, y, x, hzy', hyx', hp.2.2.2.2.symm⟩

private lemma faceEdgeFinset_val {n : ℕ} {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    (faceEdgeFinset hxy hyz hxz).val = {⟨s(x, y), hxy⟩, ⟨s(x, z), hxz⟩, ⟨s(y, z), hyz⟩} := by
  have h12 : (⟨s(x, y), hxy⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ≠ ⟨s(x, z), hxz⟩ := by
    intro h; rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨_, e⟩ | ⟨e, _⟩
    exacts [hyz e, hxz e]
  have h13 : (⟨s(x, y), hxy⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ≠ ⟨s(y, z), hyz⟩ := by
    intro h; rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨e, _⟩ | ⟨e, _⟩
    exacts [hxy e, hxz e]
  have h23 : (⟨s(x, z), hxz⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ≠ ⟨s(y, z), hyz⟩ := by
    intro h; rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp h) with ⟨e, _⟩ | ⟨_, e⟩
    exacts [hxy e, hyz e.symm]
  have hn1 : (⟨s(x, y), hxy⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∉
      ({⟨s(x, z), hxz⟩, ⟨s(y, z), hyz⟩} : Finset _) := by simp [h12, h13]
  have hn2 : (⟨s(x, z), hxz⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∉
      ({⟨s(y, z), hyz⟩} : Finset _) := by simp [h23]
  rw [faceEdgeFinset_def, Finset.insert_val_of_notMem hn1, Finset.insert_val_of_notMem hn2,
    Finset.singleton_val]
  rfl

private lemma edgePartition_ext_toEdgeLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : EdgePartition G k} (h : ∀ e : G.edgeSet, P.toEdgeLabeling e = Q.toEdgeLabeling e) :
    P = Q := by
  rw [← P.ofEdgeLabeling_toEdgeLabeling, ← Q.ofEdgeLabeling_toEdgeLabeling,
    EdgeLabeling.ext_get fun u v huv ↦ h ⟨s(u, v), huv⟩]

private lemma card_filter_toEdgeLabeling {n d : ℕ} (R : EdgePartition (⊤ : SimpleGraph (Fin n)) d)
    (c : Fin d) [Fintype (R.comp c).edgeSet] :
    (Finset.univ.filter fun e : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      (R.toEdgeLabeling e).val = c.val).card = #(R.comp c).edgeFinset := by
  classical
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]; congr 1; ext e
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_edgeFinset]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (R.toEdgeLabeling_eq_iff a c).mp (Fin.ext ha),
    fun he ↦ ⟨⟨e, edgeSet_mono (R.comp_le c) he⟩,
      congrArg Fin.val ((R.toEdgeLabeling_eq_iff _ c).mpr he), rfl⟩⟩

private lemma isHomogeneous_triangleUpdate_of_multiset_eq {d : ℕ}
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) {u v w : Fin (2 * d)}
    (huv : u < v) (hvw : v < w) {a₁ a₂ a₃ : Fin d}
    (hm : ({a₁, a₂, a₃} : Multiset (Fin d)) =
      {P.1.toEdgeLabeling ⟨s(u, v), huv.ne⟩, P.1.toEdgeLabeling ⟨s(u, w), (huv.trans hvw).ne⟩,
        P.1.toEdgeLabeling ⟨s(v, w), hvw.ne⟩}) :
    (P.1.triangleUpdate huv hvw a₁ a₂ a₃).IsHomogeneous := by
  classical
  let R := P.1.triangleUpdate huv hvw a₁ a₂ a₃
  let F := faceEdgeFinset huv.ne hvw.ne (huv.trans hvw).ne
  have hF_val : F.val = {⟨s(u, v), huv.ne⟩, ⟨s(u, w), (huv.trans hvw).ne⟩, ⟨s(v, w), hvw.ne⟩} :=
    faceEdgeFinset_val huv.ne hvw.ne (huv.trans hvw).ne
  have hcard (c : Fin d) : #(R.comp c).edgeFinset = #(P.1.comp c).edgeFinset := by
    have hsplit (T : EdgePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
        [Fintype (T.comp c).edgeSet] :
        #(T.comp c).edgeFinset =
          Multiset.count c (Multiset.map (fun e ↦ T.toEdgeLabeling e) F.val) +
            (Fᶜ.filter fun e ↦ (T.toEdgeLabeling e).val = c.val).card := by
      have hcnt : Multiset.count c (Multiset.map (fun e ↦ T.toEdgeLabeling e) F.val) =
          (F.filter fun e ↦ (T.toEdgeLabeling e).val = c.val).card := by
        rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
        exact congrArg Multiset.card (Multiset.ext.mpr fun a ↦ by
          simp [Multiset.count_filter, Fin.ext_iff, eq_comm])
      rw [← card_filter_toEdgeLabeling T c, hcnt,
        ← Finset.card_union_of_disjoint (disjoint_filter_filter (@disjoint_compl_right _ _ F))]
      congr 1; ext e; by_cases he : e ∈ F <;> simp [he]
    have hF_eq : Multiset.map (fun e ↦ R.toEdgeLabeling e) F.val =
        Multiset.map (fun e ↦ P.1.toEdgeLabeling e) F.val := by
      rw [hF_val]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, R,
        EdgePartition.triangleUpdate_toEdgeLabeling_xy,
        EdgePartition.triangleUpdate_toEdgeLabeling_xz,
        EdgePartition.triangleUpdate_toEdgeLabeling_yz]
      exact hm
    have hFc : (Fᶜ.filter fun e ↦ (R.toEdgeLabeling e).val = c.val).card =
        (Fᶜ.filter fun e ↦ (P.1.toEdgeLabeling e).val = c.val).card := by
      congr 1; ext e; simp only [mem_filter, mem_compl, mem_faceEdgeFinset, F]
      refine and_congr_right fun he ↦ ?_
      rw [mem_faceSym2Set, not_or, not_or] at he
      rw [P.1.triangleUpdate_toEdgeLabeling_of_ne huv hvw a₁ a₂ a₃ he.1 he.2.1 he.2.2]
    rw [hsplit R, hsplit P.1, hF_eq, hFc]
  rw [EdgePartition.isHomogeneous_iff_edgeFinset_card]; intro i j; rw [hcard i, hcard j]
  exact EdgePartition.isHomogeneous_iff_edgeFinset_card.mp P.2.1 i j

private lemma multiset_three_eq_two_one {α : Type*} {q₁ q₂ q₃ r c : α} (hrc : r ≠ c)
    (hm : ({q₁, q₂, q₃} : Multiset α) = {r, r, c}) :
    (q₁ = r ∧ q₂ = r ∧ q₃ = c) ∨ (q₁ = r ∧ q₂ = c ∧ q₃ = r) ∨
      (q₁ = c ∧ q₂ = r ∧ q₃ = r) := by
  classical
  have h1 : Multiset.count r ({q₁, q₂, q₃} : Multiset α) = 2 := by
    rw [hm]; simp [Multiset.insert_eq_cons, hrc]
  have hmem (x : α) (hx : x ∈ ({q₁, q₂, q₃} : Multiset α)) : x = r ∨ x = c := by
    rw [hm] at hx; simpa using hx
  rcases hmem q₁ (by simp) with rfl | rfl <;>
    rcases hmem q₂ (by simp) with rfl | rfl <;>
    rcases hmem q₃ (by simp) with rfl | rfl
  all_goals simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
    ↓reduceIte, hrc] at h1
  all_goals first | exact absurd h1 (by decide) | simp

private lemma multiset_three_eq_three_distinct {α : Type*} {q₁ q₂ q₃ c₁ c₂ c₃ : α}
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hm : ({q₁, q₂, q₃} : Multiset α) = {c₁, c₂, c₃}) :
    (q₁ = c₁ ∧ q₂ = c₂ ∧ q₃ = c₃) ∨ (q₁ = c₁ ∧ q₂ = c₃ ∧ q₃ = c₂) ∨
      (q₁ = c₂ ∧ q₂ = c₁ ∧ q₃ = c₃) ∨ (q₁ = c₃ ∧ q₂ = c₁ ∧ q₃ = c₂) ∨
      (q₁ = c₂ ∧ q₂ = c₃ ∧ q₃ = c₁) ∨ (q₁ = c₃ ∧ q₂ = c₂ ∧ q₃ = c₁) := by
  classical
  have h1 : Multiset.count c₁ ({q₁, q₂, q₃} : Multiset α) = 1 := by
    rw [hm]; simp [Multiset.insert_eq_cons, h12, h13]
  have h2 : Multiset.count c₂ ({q₁, q₂, q₃} : Multiset α) = 1 := by
    rw [hm]; simp [Multiset.insert_eq_cons, h12.symm, h23]
  have hmem (x : α) (hx : x ∈ ({q₁, q₂, q₃} : Multiset α)) : x = c₁ ∨ x = c₂ ∨ x = c₃ := by
    rw [hm] at hx; simpa using hx
  rcases hmem q₁ (by simp) with rfl | rfl | rfl <;>
    rcases hmem q₂ (by simp) with rfl | rfl | rfl <;>
    rcases hmem q₃ (by simp) with rfl | rfl | rfl
  all_goals simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
    ↓reduceIte, h12, h12.symm, h13, h23] at h1 h2
  all_goals first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | simp

private lemma not_isAcyclic_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : ¬ G.IsAcyclic := by
  intro hacyc
  let p : G.Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
  have htr : p.IsTrail := ⟨by
    simp [p, Walk.edges, huv.ne, huv.ne.symm, hvw.ne, hwu.ne, hwu.ne.symm]⟩
  have hnd : p.support.tail.Nodup := by simp [p, Walk.support, huv.ne.symm, hvw.ne, hwu.ne]
  exact hacyc p ⟨⟨htr, by simp [p]⟩, hnd⟩

namespace LambdaS2

/-- Algebraic half of the face-involution lemma: flipping a triangle `(x, y, z)` via
`faceInvolution` negates the partition generator in `LambdaS2` whenever `2` is a unit in `k`. -/
theorem partitionGen_faceInvolution {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    partitionGen b P.1 = -partitionGen b (faceInvolution P hxy hyz hxz).1 := by
  obtain ⟨u, v, w, huv, hvw, hset⟩ := exists_lt_lt_eq_faceSym2Set hxy hyz hxz
  have huw : u < w := huv.trans hvw
  rw [faceInvolution_congr_set P hxy hyz hxz huv.ne hvw.ne huw.ne hset]
  let Q := faceInvolution P huv.ne hvw.ne huw.ne
  let c₁ := P.1.toEdgeLabeling ⟨s(u, v), huv.ne⟩
  let c₂ := P.1.toEdgeLabeling ⟨s(u, w), huw.ne⟩
  let c₃ := P.1.toEdgeLabeling ⟨s(v, w), hvw.ne⟩
  let q₁ := Q.1.toEdgeLabeling ⟨s(u, v), huv.ne⟩
  let q₂ := Q.1.toEdgeLabeling ⟨s(u, w), huw.ne⟩
  let q₃ := Q.1.toEdgeLabeling ⟨s(v, w), hvw.ne⟩
  have hP_eq : P.1 = P.1.triangleUpdate huv hvw c₁ c₂ c₃ := (P.1.triangleUpdate_self huv hvw).symm
  have hQ_eq : Q.1 = P.1.triangleUpdate huv hvw q₁ q₂ q₃ := by
    refine edgePartition_ext_toEdgeLabeling fun e ↦ ?_
    by_cases he : e.1 ∈ faceSym2Set u v w
    · rcases mem_faceSym2Set.mp he with h | h | h
      · obtain rfl : e = ⟨s(u, v), huv.ne⟩ := Subtype.ext h; simp [q₁]
      · obtain rfl : e = ⟨s(u, w), huw.ne⟩ := Subtype.ext h; simp [q₂]
      · obtain rfl : e = ⟨s(v, w), hvw.ne⟩ := Subtype.ext h; simp [q₃]
    · have hspec := ((isFacePartner_def _ _ _ _ _).mp
        (faceInvolution_spec P huv.ne hvw.ne huw.ne)).1 e he
      rw [mem_faceSym2Set, not_or, not_or] at he
      exact hspec.trans
        (P.1.triangleUpdate_toEdgeLabeling_of_ne huv hvw q₁ q₂ q₃ he.1 he.2.1 he.2.2).symm
  have hms : ({q₁, q₂, q₃} : Multiset (Fin d)) = {c₁, c₂, c₃} := by
    have hm := faceInvolution_color_multiset_eq P huv.ne hvw.ne huw.ne
    rw [faceEdgeFinset_val huv.ne hvw.ne huw.ne] at hm
    change Multiset.map (fun e ↦ Q.1.toEdgeLabeling e) _ =
      Multiset.map (fun e ↦ P.1.toEdgeLabeling e) _ at hm
    simpa [q₁, q₂, q₃, c₁, c₂, c₃] using hm
  have hnot_all : ¬ (c₁ = c₂ ∧ c₂ = c₃) := by
    rintro ⟨h12, h23⟩
    have hadj1 : (P.1.comp c₁).Adj u v :=
      (mem_edgeSet _).mp ((P.1.toEdgeLabeling_eq_iff ⟨s(u, v), huv.ne⟩ c₁).mp rfl)
    have hadj2 : (P.1.comp c₁).Adj v w :=
      (mem_edgeSet _).mp ((P.1.toEdgeLabeling_eq_iff ⟨s(v, w), hvw.ne⟩ c₁).mp
        (h12.trans h23).symm)
    have hadj3 : (P.1.comp c₁).Adj w u :=
      (mem_edgeSet _).mp (Sym2.eq_swap (a := u) (b := w) ▸
        (P.1.toEdgeLabeling_eq_iff ⟨s(u, w), huw.ne⟩ c₁).mp h12.symm)
    exact not_isAcyclic_of_triangle hadj1 hadj2 hadj3 ((P.1.isCycleFree_iff).mp P.2.2 c₁)
  let T (a₁ a₂ a₃ : Fin d) : LambdaS2 k V (2 * d) :=
    partitionGen b (P.1.triangleUpdate huv hvw a₁ a₂ a₃)
  have hTP : T c₁ c₂ c₃ = partitionGen b P.1 := congrArg (partitionGen b) hP_eq.symm
  have hTQ : T q₁ q₂ q₃ = partitionGen b Q.1 := congrArg (partitionGen b) hQ_eq.symm
  have hother {a₁ a₂ a₃ : Fin d}
      (ha_ms : ({a₁, a₂, a₃} : Multiset (Fin d)) = {c₁, c₂, c₃})
      (hneP : (a₁, a₂, a₃) ≠ (c₁, c₂, c₃)) (hneQ : (a₁, a₂, a₃) ≠ (q₁, q₂, q₃)) :
      T a₁ a₂ a₃ = 0 := by
    refine partitionGen_eq_zero_of_not_isCycleFree h2 b fun hcf ↦ ?_
    let R : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d :=
      ⟨P.1.triangleUpdate huv hvw a₁ a₂ a₃,
        isHomogeneous_triangleUpdate_of_multiset_eq P huv hvw ha_ms, hcf⟩
    have hagree : ∀ e : (⊤ : SimpleGraph (Fin (2 * d))).edgeSet,
        e.1 ∉ faceSym2Set u v w → R.1.toEdgeLabeling e = P.1.toEdgeLabeling e := by
      intro e he; rw [mem_faceSym2Set, not_or, not_or] at he
      exact P.1.triangleUpdate_toEdgeLabeling_of_ne huv hvw a₁ a₂ a₃ he.1 he.2.1 he.2.2
    rcases eq_or_eq_faceInvolution_of_agree_outside huv.ne hvw.ne huw.ne hagree with hRP | hRQ
    · exact hneP (by
        have h := congrArg (fun X : HomCycleFreePartition _ _ ↦
          (X.1.toEdgeLabeling ⟨s(u, v), huv.ne⟩, X.1.toEdgeLabeling ⟨s(u, w), huw.ne⟩,
            X.1.toEdgeLabeling ⟨s(v, w), hvw.ne⟩)) hRP
        simpa [R, c₁, c₂, c₃] using h)
    · exact hneQ (by
        have h := congrArg (fun X : HomCycleFreePartition _ _ ↦
          (X.1.toEdgeLabeling ⟨s(u, v), huv.ne⟩, X.1.toEdgeLabeling ⟨s(u, w), huw.ne⟩,
            X.1.toEdgeLabeling ⟨s(v, w), hvw.ne⟩)) hRQ
        simpa [R, Q, q₁, q₂, q₃] using h)
  have hterm {a₁ a₂ a₃ : Fin d}
      (ha_ms : ({a₁, a₂, a₃} : Multiset (Fin d)) = {c₁, c₂, c₃})
      (hneP : (a₁, a₂, a₃) ≠ (c₁, c₂, c₃)) :
      T a₁ a₂ a₃ = if (a₁, a₂, a₃) = (q₁, q₂, q₃) then partitionGen b Q.1 else 0 := by
    by_cases hq : (a₁, a₂, a₃) = (q₁, q₂, q₃)
    · simp only [hq, ↓reduceIte]
      have hq' := hq; simp only [Prod.mk.injEq] at hq'
      rw [← hTQ, hq'.1, hq'.2.1, hq'.2.2]
    · simp only [hq, ↓reduceIte]; exact hother ha_ms hneP hq
  have hQneP : (q₁, q₂, q₃) ≠ (c₁, c₂, c₃) := fun h ↦ by
    apply faceInvolution_ne_self P huv.ne hvw.ne huw.ne
    apply Subtype.ext
    simp only [Prod.mk.injEq] at h
    rw [hQ_eq, h.1, h.2.1, h.2.2, ← hP_eq]
  have hms_perm : ∀ x y z u' v' w' : Fin d,
      ({x, y, z} : Multiset (Fin d)) = {u', v', w'} →
      ({x, z, y} : Multiset (Fin d)) = {u', v', w'} ∧
      ({y, x, z} : Multiset (Fin d)) = {u', v', w'} ∧
      ({z, x, y} : Multiset (Fin d)) = {u', v', w'} ∧
      ({y, z, x} : Multiset (Fin d)) = {u', v', w'} ∧
      ({z, y, x} : Multiset (Fin d)) = {u', v', w'} := fun x y z u' v' w' h ↦ by
    classical
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← h]; ext t
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      ring
  have htwo {r c : Fin d} (hrc : r ≠ c)
      (hPc : (c₁ = r ∧ c₂ = r ∧ c₃ = c) ∨ (c₁ = r ∧ c₂ = c ∧ c₃ = r) ∨
        (c₁ = c ∧ c₂ = r ∧ c₃ = r)) :
      partitionGen b P.1 = -partitionGen b Q.1 := by
    have hms_eq : ({c₁, c₂, c₃} : Multiset (Fin d)) = {r, r, c} := by
      rcases hPc with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
      · rw [hc1, hc2, hc3]
      · rw [hc1, hc2, hc3]; exact (hms_perm r r c r r c rfl).1
      · rw [hc1, hc2, hc3]; exact (hms_perm r r c r r c rfl).2.2.1
    have hms_rc : ({q₁, q₂, q₃} : Multiset (Fin d)) = {r, r, c} := hms.trans hms_eq
    have hsum : T r r c + T r c r + T c r r = 0 :=
      triangle_three_sum_eq_zero h2 b P.1 huv hvw r c
    have ht1 : (r, r, c) ≠ (c₁, c₂, c₃) → T r r c =
        if (r, r, c) = (q₁, q₂, q₃) then partitionGen b Q.1 else 0 := hterm hms_eq.symm
    have ht2 : (r, c, r) ≠ (c₁, c₂, c₃) → T r c r =
        if (r, c, r) = (q₁, q₂, q₃) then partitionGen b Q.1 else 0 :=
      hterm (hms_perm r r c c₁ c₂ c₃ hms_eq.symm).1
    have ht3 : (c, r, r) ≠ (c₁, c₂, c₃) → T c r r =
        if (c, r, r) = (q₁, q₂, q₃) then partitionGen b Q.1 else 0 :=
      hterm (hms_perm r r c c₁ c₂ c₃ hms_eq.symm).2.2.1
    rcases hPc with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
    · have hP' : T r r c = partitionGen b P.1 := by simpa only [hc1, hc2, hc3] using hTP
      rw [hP', ht2 (by simp [hc1, hc2, hrc.symm]), ht3 (by simp [hc1, hc3, hrc.symm])] at hsum
      rcases multiset_three_eq_two_one hrc hms_rc with ⟨hq1, hq2, hq3⟩ |
          ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩
      · exact absurd (Prod.ext (hq1.trans hc1.symm) (Prod.ext (hq2.trans hc2.symm)
          (hq3.trans hc3.symm))) hQneP
      · simp only [Prod.mk.injEq, hq1, hq2, hq3, hrc, hrc.symm, and_self, ↓reduceIte,
          false_and, add_zero] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      · simp only [Prod.mk.injEq, hq1, hq2, hq3, hrc, hrc.symm, and_self, ↓reduceIte,
          false_and, add_zero] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
    · have hP' : T r c r = partitionGen b P.1 := by simpa only [hc1, hc2, hc3] using hTP
      rw [hP', ht1 (by simp [hc2, hc3, hrc]), ht3 (by simp [hc1, hc2, hrc.symm])] at hsum
      rcases multiset_three_eq_two_one hrc hms_rc with ⟨hq1, hq2, hq3⟩ |
          ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩
      · simp only [Prod.mk.injEq, hq1, hq2, hq3, hrc, hrc.symm, and_self, ↓reduceIte,
          and_false, add_zero] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      · exact absurd (Prod.ext (hq1.trans hc1.symm) (Prod.ext (hq2.trans hc2.symm)
          (hq3.trans hc3.symm))) hQneP
      · simp only [Prod.mk.injEq, hq1, hq2, hq3, hrc, hrc.symm, and_self, ↓reduceIte,
          and_false, zero_add] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
    · have hP' : T c r r = partitionGen b P.1 := by simpa only [hc1, hc2, hc3] using hTP
      rw [hP', ht1 (by simp [hc1, hc3, hrc]), ht2 (by simp [hc1, hc2, hrc.symm])] at hsum
      rcases multiset_three_eq_two_one hrc hms_rc with ⟨hq1, hq2, hq3⟩ |
          ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩
      · simp only [Prod.mk.injEq, hq1, hq2, hq3, hrc, hrc.symm, and_self, ↓reduceIte,
          and_false, add_zero] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      · simp only [Prod.mk.injEq, hq1, hq2, hq3, hrc, hrc.symm, and_self, ↓reduceIte,
          and_false, zero_add] at hsum
        exact eq_neg_of_add_eq_zero_right hsum
      · exact absurd (Prod.ext (hq1.trans hc1.symm) (Prod.ext (hq2.trans hc2.symm)
          (hq3.trans hc3.symm))) hQneP
  by_cases h12 : c₁ = c₂
  · have hrc : c₁ ≠ c₃ := fun h ↦ hnot_all ⟨h12, h12.symm.trans h⟩
    exact htwo hrc (Or.inl ⟨rfl, h12.symm, rfl⟩)
  · by_cases h13 : c₁ = c₃
    · exact htwo h12 (Or.inr (Or.inl ⟨rfl, rfl, h13.symm⟩))
    · by_cases h23 : c₂ = c₃
      · exact htwo (Ne.symm h12) (Or.inr (Or.inr ⟨rfl, rfl, h23.symm⟩))
      · have hsum : T c₁ c₂ c₃ + T c₁ c₃ c₂ + T c₂ c₁ c₃ + T c₃ c₁ c₂ +
            T c₂ c₃ c₁ + T c₃ c₂ c₁ = 0 :=
          triangle_six_sum_eq_zero b P.1 huv hvw c₁ c₂ c₃
        have hm := hms_perm c₁ c₂ c₃ c₁ c₂ c₃ rfl
        rw [hTP,
          hterm hm.1 (by simp [Ne.symm h23]), hterm hm.2.1 (by simp [Ne.symm h12]),
          hterm hm.2.2.1 (by simp [Ne.symm h13]), hterm hm.2.2.2.1 (by simp [Ne.symm h12]),
          hterm hm.2.2.2.2 (by simp [Ne.symm h13])] at hsum
        rcases multiset_three_eq_three_distinct h12 h13 h23 hms with ⟨hq1, hq2, hq3⟩ |
            ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩ | ⟨hq1, hq2, hq3⟩ |
            ⟨hq1, hq2, hq3⟩
        · exact absurd (Prod.ext hq1 (Prod.ext hq2 hq3)) hQneP
        all_goals
          simp only [Prod.mk.injEq, hq1, hq2, hq3, h12, h13, h23, Ne.symm h12, Ne.symm h13,
            Ne.symm h23, and_self, ↓reduceIte, and_false, false_and, add_zero] at hsum
          exact eq_neg_of_add_eq_zero_left hsum

/-- Field specialization of `partitionGen_faceInvolution` when `ringChar K ≠ 2`. -/
theorem partitionGen_faceInvolution_of_ringChar_ne_two {K W : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup W] [Module K W] {d : ℕ} (b : Module.Basis (Fin d) K W)
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    partitionGen b P.1 = -partitionGen b (faceInvolution P hxy hyz hxz).1 :=
  partitionGen_faceInvolution (isUnit_two_of_ringChar_ne hchar2) b P hxy hyz hxz

/-- Every element of `faceInvolutionGroup d` scales every partition generator in `LambdaS2`
by `1` or `-1` whenever `2` is a unit in `k`. -/
theorem partitionGen_faceInvolutionGroup_smul {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (g : faceInvolutionGroup d) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d,
        partitionGen b (g • P).1 = ε • partitionGen b P.1 := by
  rcases g with ⟨γ, hγ⟩
  rw [faceInvolutionGroup_def] at hγ
  refine Subgroup.closure_induction
    (p := fun γ _ ↦
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d,
          partitionGen b (γ • P).1 = ε • partitionGen b P.1)
    ?_ ?_ ?_ ?_ hγ
  · rintro _ ⟨x, y, z, hxy, hyz, rfl⟩
    refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [Equiv.Perm.smul_def, faceInvolutionPerm_apply, neg_one_zsmul,
      partitionGen_faceInvolution h2 b P hxy.ne hyz.ne (hxy.trans hyz).ne, neg_neg]
  · exact ⟨1, Or.inl rfl, fun P ↦ by simp⟩
  · rintro γ₁ γ₂ _ _ ⟨ε₁, hε₁, ih₁⟩ ⟨ε₂, hε₂, ih₂⟩
    refine ⟨ε₁ * ε₂, ?_, fun P ↦ ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
    · rw [mul_smul, ih₁ (γ₂ • P), ih₂ P, ← mul_smul]
  · rintro γ _ ⟨ε, hε, ih⟩
    refine ⟨ε, hε, fun P ↦ ?_⟩
    have hP : partitionGen b P.1 = ε • partitionGen b (γ⁻¹ • P).1 := by
      simpa using ih (γ⁻¹ • P)
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> decide
    have hmul := congrArg (ε • ·) hP
    rw [← mul_smul, hε2, one_zsmul] at hmul
    exact hmul.symm

/-- If `Q` lies in the `faceInvolutionGroup d`-orbit of `P`, then `partitionGen b Q.1` lies in
the `k`-span of `{partitionGen b P.1}` whenever `2` is a unit in `k`. -/
theorem partitionGen_mem_span_of_mem_orbit {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    {P Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d}
    (hQ : Q ∈ MulAction.orbit (faceInvolutionGroup d) P) :
    partitionGen b Q.1 ∈ Submodule.span k {partitionGen b P.1} := by
  obtain ⟨g, rfl⟩ := hQ
  obtain ⟨ε, -, hε⟩ := partitionGen_faceInvolutionGroup_smul h2 b g
  rw [hε P, ← Int.cast_smul_eq_zsmul k]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end LambdaS2

end KeyLemmaAlgebraic

section GeneralDetAndRemark57

private lemma sum_eq_zero_of_involution {α M : Type*} [Fintype α] [AddCommGroup M]
    (ι : α → α) (hinv : ∀ x, ι (ι x) = x) (hne : ∀ x, ι x ≠ x) (f : α → M)
    (hneg : ∀ x, f (ι x) = -f x) : ∑ x : α, f x = 0 := by
  classical
  have haux : ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, ι x ∈ s) →
      ∑ x ∈ s, f x = 0 := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro s hcard hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hιx : ι x ∈ s := hs x hx
      let s' := (s.erase x).erase (ι x)
      have hsub1 : (s.erase x).card = n - 1 := by rw [card_erase_of_mem hx, hcard]
      have hιx_er : ι x ∈ s.erase x := mem_erase.mpr ⟨hne x, hιx⟩
      have hcard' : s'.card = n - 2 := by rw [card_erase_of_mem hιx_er, hsub1]; omega
      have hs' : ∀ y ∈ s', ι y ∈ s' := fun y hy ↦ by
        simp only [s', mem_erase] at hy ⊢
        refine ⟨fun h ↦ hy.2.1 (by have h' := congrArg ι h; rwa [hinv y, hinv x] at h'),
          fun h ↦ hy.1 (by have h' := congrArg ι h; rwa [hinv y] at h'), hs y hy.2.2⟩
      have hsum_er : ∑ y ∈ s.erase x, f y = f (ι x) + ∑ y ∈ s', f y :=
        (Finset.add_sum_erase (s.erase x) f hιx_er).symm
      have hsum_s : ∑ y ∈ s, f y = f x + ∑ y ∈ s.erase x, f y :=
        (Finset.add_sum_erase s f hx).symm
      have hlt : s'.card < n := by
        have : 1 ≤ (s.erase x).card := Finset.card_pos.mpr ⟨ι x, hιx_er⟩
        omega
      rw [hsum_s, hsum_er, ih s'.card hlt s' rfl hs', add_zero, hneg x, add_neg_cancel]
  exact haux (Fintype.card α) Finset.univ rfl fun x _ ↦ mem_univ (ι x)

/-- `detS2MultilinearOfSign` vanishes whenever `v` assigns the same vector to all three edges of
some triangle `x < y < z`, over any commutative ring `k`, provided `sgn` reverses sign under
`faceInvolution`. -/
theorem detS2MultilinearOfSign_eq_zero_of_triangle_eq {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P)
    {v : sym2LT (2 * d) → V} {x y z : Fin (2 * d)} (hxy : x < y) (hyz : y < z)
    (h₁ : v ⟨(x, y), hxy⟩ = v ⟨(x, z), hxy.trans hyz⟩)
    (h₂ : v ⟨(x, z), hxy.trans hyz⟩ = v ⟨(y, z), hyz⟩) :
    detS2MultilinearOfSign b sgn v = 0 := by
  classical
  let huw := hxy.trans hyz
  let p₁ : sym2LT (2 * d) := ⟨(x, y), hxy⟩
  let p₂ : sym2LT (2 * d) := ⟨(x, z), huw⟩
  let p₃ : sym2LT (2 * d) := ⟨(y, z), hyz⟩
  have hp12 : p₁ ≠ p₂ := fun h ↦ hyz.ne (congrArg (·.1.2) h)
  have hp13 : p₁ ≠ p₃ := fun h ↦ hxy.ne (congrArg (·.1.1) h)
  have hp23 : p₂ ≠ p₃ := fun h ↦ hxy.ne (congrArg (·.1.1) h)
  let F : Finset (sym2LT (2 * d)) := {p₁, p₂, p₃}
  have hFE_val : (faceEdgeFinset hxy.ne hyz.ne huw.ne).val =
      {⟨s(x, y), hxy.ne⟩, ⟨s(x, z), huw.ne⟩, ⟨s(y, z), hyz.ne⟩} :=
    faceEdgeFinset_val hxy.ne hyz.ne huw.ne
  have hmon_eq (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) :
      monomialMultilinearMap b (faceInvolution P hxy.ne hyz.ne huw.ne).1 v =
        monomialMultilinearMap b P.1 v := by
    let Q := faceInvolution P hxy.ne hyz.ne huw.ne
    change monomialMultilinearMap b Q.1 v = monomialMultilinearMap b P.1 v
    simp only [monomialMultilinearMap_apply]
    have hsplit (R : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) :
        ∏ p : sym2LT (2 * d), b.coord (R.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p))
            (v p) =
          (∏ p ∈ F, b.coord (R.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p)) (v p)) *
            (∏ p ∈ Fᶜ, b.coord (R.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p)) (v p)) :=
      (Finset.prod_mul_prod_compl F _).symm
    have hFc : (∏ p ∈ Fᶜ, b.coord (Q.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p)) (v p)) =
        ∏ p ∈ Fᶜ, b.coord (P.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p)) (v p) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpF : p ∉ F := by simpa using hp
      have hnot : ((edgeEquivSym2LT (2 * d)).symm p).1 ∉ faceSym2Set x y z := by
        rw [mem_faceSym2Set]; rintro (he | he | he) <;> apply hpF
        · exact mem_insert_self _ _ |> fun h ↦ by
            convert h; apply Subtype.ext; simp only [p₁]
            rw [edgeEquivSym2LT_symm_apply] at he
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (h1 ▸ h2 ▸ p.2) (lt_asymm hxy)
        · exact mem_insert_of_mem (mem_insert_self _ _) |> fun h ↦ by
            convert h; apply Subtype.ext; simp only [p₂]
            rw [edgeEquivSym2LT_symm_apply] at he
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (h1 ▸ h2 ▸ p.2) (lt_asymm huw)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)) |> fun h ↦ by
            convert h; apply Subtype.ext; simp only [p₃]
            rw [edgeEquivSym2LT_symm_apply] at he
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (h1 ▸ h2 ▸ p.2) (lt_asymm hyz)
      rw [((isFacePartner_def _ _ _ _ _).mp
        (faceInvolution_spec P hxy.ne hyz.ne huw.ne)).1 _ hnot]
    have hF_prod (R : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) :
        ∏ p ∈ F, b.coord (R.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm p)) (v p) =
          (Multiset.map (fun e ↦ b.coord (R.1.toEdgeLabeling e) (v p₁))
            (faceEdgeFinset hxy.ne hyz.ne huw.ne).val).prod := by
      have hp1_not : p₁ ∉ ({p₂, p₃} : Finset (sym2LT (2 * d))) := by simp [hp12, hp13]
      have hp2_not : p₂ ∉ ({p₃} : Finset (sym2LT (2 * d))) := by simp [hp23]
      rw [show F = insert p₁ (insert p₂ {p₃}) from rfl, Finset.prod_insert hp1_not,
        Finset.prod_insert hp2_not, Finset.prod_singleton, hFE_val, ← h₁, ← h₂, h₁]
      simp only [edgeEquivSym2LT_symm_apply, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
      rfl
    have hm_col : Multiset.map (fun e ↦ b.coord (Q.1.toEdgeLabeling e) (v p₁))
          (faceEdgeFinset hxy.ne hyz.ne huw.ne).val =
        Multiset.map (fun e ↦ b.coord (P.1.toEdgeLabeling e) (v p₁))
          (faceEdgeFinset hxy.ne hyz.ne huw.ne).val := by
      have hm := congrArg (Multiset.map fun c ↦ b.coord c (v p₁))
        (faceInvolution_color_multiset_eq P hxy.ne hyz.ne huw.ne)
      change Multiset.map (fun c ↦ b.coord c (v p₁))
          (Multiset.map (fun e ↦ Q.1.toEdgeLabeling e)
            (faceEdgeFinset hxy.ne hyz.ne huw.ne).val) =
        Multiset.map (fun c ↦ b.coord c (v p₁))
          (Multiset.map (fun e ↦ P.1.toEdgeLabeling e)
            (faceEdgeFinset hxy.ne hyz.ne huw.ne).val) at hm
      rwa [Multiset.map_map, Multiset.map_map] at hm
    rw [hsplit Q, hsplit P, hFc, hF_prod Q, hF_prod P, hm_col]
  rw [detS2MultilinearOfSign_apply]
  refine sum_eq_zero_of_involution (fun P ↦ faceInvolution P hxy.ne hyz.ne huw.ne)
    (fun P ↦ faceInvolution_involutive P hxy.ne hyz.ne huw.ne)
    (fun P ↦ faceInvolution_ne_self P hxy.ne hyz.ne huw.ne) _ fun P ↦ ?_
  rw [hsgn P hxy.ne hyz.ne huw.ne, Int.cast_neg, neg_mul, hmon_eq P]

/-- Any simple tensor having equal entries on the three edges of a triangle `x < y < z` lies in
`LinearMap.ker (detS2OfSign b sgn)` over any commutative ring `k` when `sgn` reverses sign under
`faceInvolution`. -/
theorem detS2OfSign_mem_ker_of_triangle_eq {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P)
    {M : ∀ i j : Fin (2 * d), i < j → V} {x y z : Fin (2 * d)} (hxy : x < y) (hyz : y < z)
    (h₁ : M x y hxy = M x z (hxy.trans hyz)) (h₂ : M x z (hxy.trans hyz) = M y z hyz) :
    simpleTensorMatrix (k := k) M ∈ LinearMap.ker (detS2OfSign b sgn) := by
  rw [LinearMap.mem_ker, ← lift_detS2MultilinearOfSign, simpleTensorMatrix_def,
    PiTensorProduct.lift.tprod]
  exact detS2MultilinearOfSign_eq_zero_of_triangle_eq b sgn hsgn hxy hyz h₁ h₂

/-- `IdealS2 k V (2 * d)` lies in `LinearMap.ker (detS2OfSign b sgn)` over any commutative ring
`k` whenever `sgn` reverses sign under `faceInvolution`. -/
theorem idealS2_le_ker_detS2OfSign {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P) :
    IdealS2 k V (2 * d) ≤ LinearMap.ker (detS2OfSign b sgn) := by
  rw [IdealS2_def, Submodule.span_le]
  rintro _ ⟨M, rfl, x, y, z, hxy, hyz, h₁, h₂⟩
  exact detS2OfSign_mem_ker_of_triangle_eq b sgn hsgn hxy hyz h₁ h₂

namespace LambdaS2

/-- Descent of `detS2OfSign b sgn` to the quotient space `LambdaS2 k V (2 * d)`. -/
noncomputable def detS2OfSign {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P) :
    LambdaS2 k V (2 * d) →ₗ[k] k :=
  liftQ (Papers.arxiv_2102_09422.detS2OfSign b sgn) (idealS2_le_ker_detS2OfSign b sgn hsgn)

theorem detS2OfSign_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P) :
    detS2OfSign b sgn hsgn =
      liftQ (Papers.arxiv_2102_09422.detS2OfSign b sgn)
        (idealS2_le_ker_detS2OfSign b sgn hsgn) := by rfl

@[simp] theorem detS2OfSign_mkQ {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {d : ℕ}
    (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P)
    (x : TensorS2 k V (2 * d)) :
    detS2OfSign b sgn hsgn (mkQ k V (2 * d) x) =
      Papers.arxiv_2102_09422.detS2OfSign b sgn x := by
  simp [detS2OfSign]

@[simp] theorem detS2OfSign_partitionGen {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P)
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) :
    detS2OfSign b sgn hsgn (partitionGen b P.1) = (sgn P : k) := by
  rw [partitionGen_def, detS2OfSign_mkQ, detS2OfSign_partitionTensor]

@[simp] theorem detS2OfSign_distinguished {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P) :
    detS2OfSign b sgn hsgn (distinguished b) = (sgn (distinguishedPartition d) : k) := by
  rw [distinguished_eq_partitionGen, detS2OfSign_partitionGen]

end LambdaS2

/-- Extending sign reversal under `faceInvolution` from strictly ordered triples `x < y < z` to
arbitrary triples of distinct vertices. -/
theorem sgn_faceInvolution_of_lt {d : ℕ}
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hlt : ∀ P {x y z : Fin (2 * d)} (hxy : x < y) (hyz : y < z),
      sgn (faceInvolution P hxy.ne hyz.ne (hxy.trans hyz).ne) = -sgn P)
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)
    {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    sgn (faceInvolution P hxy hyz hxz) = -sgn P := by
  obtain ⟨a, b, c, hab, hbc, hset⟩ := exists_lt_lt_eq_faceSym2Set hxy hyz hxz
  rw [faceInvolution_congr_set P hxy hyz hxz hab.ne hbc.ne (hab.trans hbc).ne hset]
  exact hlt P hab hbc

namespace LambdaS2

/-- When `faceInvolutionGroup d` acts pretransitively on homogeneous cycle-free `d`-partitions of
`K_{2d}` and `2` is a unit in `k`, `LambdaS2 k V (2 * d)` is spanned by `{distinguished b}`. -/
theorem span_distinguished_eq_top_of_isPretransitive {k V : Type*} [CommRing k]
    (h2 : IsUnit (2 : k)) [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V)
    [MulAction.IsPretransitive (faceInvolutionGroup d)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)] :
    Submodule.span k {distinguished b} = ⊤ := by
  rw [eq_top_iff, ← span_homCycleFree_partitionGen h2 b, Submodule.span_le]
  rintro _ ⟨P, rfl⟩
  change partitionGen b P.1 ∈ Submodule.span k {distinguished b}
  rw [distinguished_eq_partitionGen b]
  exact partitionGen_mem_span_of_mem_orbit h2 b
    (MulAction.mem_orbit_iff.mpr (MulAction.exists_smul_eq (faceInvolutionGroup d) _ _))

/-- Nonvanishing of `LambdaS2.distinguished b` induced by an alternating sign map `sgn` taking a
nonzero value in `K` at `distinguishedPartition d`. -/
theorem distinguished_ne_zero_of_sgn {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (b : Module.Basis (Fin d) K V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P)
    (h0 : (sgn (distinguishedPartition d) : K) ≠ 0) :
    distinguished b ≠ 0 := by
  intro hzero
  have hev := congrArg (detS2OfSign b sgn hsgn) hzero
  rw [detS2OfSign_distinguished, map_zero] at hev
  exact h0 hev

end LambdaS2

/-- If `faceInvolutionGroup d` acts pretransitively on homogeneous cycle-free `d`-partitions of
`K_{2d}`, `ringChar K ≠ 2`, and `finrank K V = d`, then `finrank K (LambdaS2 K V (2 * d)) ≤ 1`. -/
theorem finrank_lambdaS2_le_one_of_isPretransitive {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {d : ℕ} (hdim : Module.finrank K V = d)
    [MulAction.IsPretransitive (faceInvolutionGroup d)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d)] :
    Module.finrank K (LambdaS2 K V (2 * d)) ≤ 1 := by
  let b : Module.Basis (Fin d) K V := Module.finBasisOfFinrankEq K V hdim
  have hsp := LambdaS2.span_distinguished_eq_top_of_isPretransitive
    (isUnit_two_of_ringChar_ne hchar2) b
  refine finrank_le_one (LambdaS2.distinguished b) fun w ↦ ?_
  have hw : w ∈ Submodule.span K {LambdaS2.distinguished b} := hsp.symm ▸ Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hw

/-- Existence of an alternating sign map `sgn` nonzero in `K` at `distinguishedPartition d`
implies `1 ≤ Module.finrank K (LambdaS2 K V (2 * d))`. -/
theorem one_le_finrank_lambdaS2_of_sgn {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (b : Module.Basis (Fin d) K V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hsgn : ∀ P {x y z : Fin (2 * d)} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      sgn (faceInvolution P hxy hyz hxz) = -sgn P)
    (h0 : (sgn (distinguishedPartition d) : K) ≠ 0) :
    1 ≤ Module.finrank K (LambdaS2 K V (2 * d)) := by
  have hne := LambdaS2.distinguished_ne_zero_of_sgn b sgn hsgn h0
  have : Module.Finite K (TensorS2 K V (2 * d)) :=
    Module.Finite.of_basis (partitionTensorBasis b (2 * d))
  have : Module.Finite K (LambdaS2 K V (2 * d)) :=
    Module.Finite.of_surjective (LambdaS2.mkQ K V (2 * d)) (LambdaS2.mkQ_surjective (2 * d))
  have : Nontrivial (LambdaS2 K V (2 * d)) := ⟨⟨LambdaS2.distinguished b, 0, hne⟩⟩
  exact Module.finrank_pos

/-- Variant of `one_le_finrank_lambdaS2_of_sgn` for a `{-1, 1}`-valued sign map alternating on
strictly ordered triangles `x < y < z` when `Module.finrank K V = d`. -/
theorem one_le_finrank_lambdaS2_of_sgn_pm_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {d : ℕ} (hdim : Module.finrank K V = d)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (hpm : ∀ P, sgn P = 1 ∨ sgn P = -1)
    (hlt : ∀ P {x y z : Fin (2 * d)} (hxy : x < y) (hyz : y < z),
      sgn (faceInvolution P hxy.ne hyz.ne (hxy.trans hyz).ne) = -sgn P) :
    1 ≤ Module.finrank K (LambdaS2 K V (2 * d)) := by
  let b : Module.Basis (Fin d) K V := Module.finBasisOfFinrankEq K V hdim
  have h0 : (sgn (distinguishedPartition d) : K) ≠ 0 := by
    rcases hpm (distinguishedPartition d) with h | h <;> simp [h]
  exact one_le_finrank_lambdaS2_of_sgn b sgn (sgn_faceInvolution_of_lt sgn hlt) h0

end GeneralDetAndRemark57

section LowDimensionsAndRemark14

/-- In degree `n = 2`, `IdealS2 k V 2 = ⊥` since `Fin 2` contains no strict triple `i < j < l`. -/
theorem idealS2_two_eq_bot (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    IdealS2 k V 2 = ⊥ := by
  rw [IdealS2_def, Submodule.span_eq_bot]
  rintro _ ⟨M, rfl, i, j, l, hij, hjl, -⟩
  omega

private noncomputable instance instUniqueEdgePartitionTwoOne :
    Unique (EdgePartition (⊤ : SimpleGraph (Fin 2)) 1) where
  default := (distinguishedPartition 1).1
  uniq P := by
    apply EdgePartition.ext_adj
    intro i u v
    fin_cases i
    fin_cases u <;> fin_cases v
    · simp
    · have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      obtain ⟨c, hc⟩ := P.exists_comp_adj h01
      fin_cases c
      have hd : ((distinguishedPartition 1).1.comp 0).Adj 0 1 := by
        rw [distinguishedPartition_adj]; exact ⟨by decide, by simp [distinguishedColor_def]⟩
      exact iff_of_true hc hd
    · have h10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
      obtain ⟨c, hc⟩ := P.exists_comp_adj h10
      fin_cases c
      have hd : ((distinguishedPartition 1).1.comp 0).Adj 1 0 := by
        rw [distinguishedPartition_adj]; exact ⟨by decide, by simp [distinguishedColor_def]⟩
      exact iff_of_true hc hd
    · simp

/-- Basis `{E_1}` of `LambdaS2 k V 2` over any commutative ring `k` induced by a 1-element basis
`b` of `V`. -/
noncomputable def basisDistinguishedOne {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 1) k V) : Module.Basis Unit k (LambdaS2 k V 2) :=
  let e : EdgePartition (⊤ : SimpleGraph (Fin 2)) 1 ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ (distinguishedPartition 1).1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ rfl }
  ((partitionTensorBasis b 2).reindex e).map
    (Submodule.quotEquivOfEqBot (IdealS2 k V 2) (idealS2_two_eq_bot k V)).symm

@[simp] theorem basisDistinguishedOne_apply {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 1) k V) :
    basisDistinguishedOne b () = LambdaS2.distinguished b := by
  rw [basisDistinguishedOne, Module.Basis.map_apply, Module.Basis.reindex_apply]
  change (Submodule.quotEquivOfEqBot (IdealS2 k V 2) (idealS2_two_eq_bot k V)).symm
      (partitionTensorBasis b 2 (distinguishedPartition 1).1) = LambdaS2.distinguished b
  rw [partitionTensorBasis_apply, ← distinguishedTensor_eq_partitionTensor,
    Submodule.quotEquivOfEqBot_symm_apply, LambdaS2.distinguished_def, LambdaS2.mkQ_def]
  rfl

/-- Over any field `K`, if `Module.finrank K V = 1`, then `Module.finrank K (LambdaS2 K V 2) = 1`.
-/
theorem finrank_lambdaS2_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 1) :
    Module.finrank K (LambdaS2 K V 2) = 1 := by
  let b : Module.Basis (Fin 1) K V := Module.finBasisOfFinrankEq K V hdim
  rw [Module.finrank_eq_card_basis (basisDistinguishedOne b), Fintype.card_unit]

/-- Over a field `K` with `ringChar K ≠ 2`, if `Module.finrank K V = 2`, then
`Module.finrank K (LambdaS2 K V 4) = 1`. -/
theorem finrank_lambdaS2_four {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hdim : Module.finrank K V = 2) :
    Module.finrank K (LambdaS2 K V 4) = 1 := by
  have : MulAction.IsPretransitive (faceInvolutionGroup 2)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * 2))) 2) :=
    isPretransitive_faceInvolutionGroup_two
  refine le_antisymm (finrank_lambdaS2_le_one_of_isPretransitive hchar2 hdim) ?_
  let b : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hdim
  exact one_le_finrank_lambdaS2_of_sgn b epsilonS2Two
    (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Two_faceInvolution P hxy hyz hxz) (by simp)

/-- Basis `{E_2}` of `LambdaS2 K V 4` when `ringChar K ≠ 2`, induced by a 2-element basis `b`
of `V`. -/
noncomputable def basisDistinguishedTwo {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 2) K V) :
    Module.Basis Unit K (LambdaS2 K V 4) :=
  have : MulAction.IsPretransitive (faceInvolutionGroup 2)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * 2))) 2) :=
    isPretransitive_faceInvolutionGroup_two
  Module.Basis.mk
    (linearIndependent_unique_iff.mpr
      (LambdaS2.distinguished_ne_zero_of_sgn b epsilonS2Two
        (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Two_faceInvolution P hxy hyz hxz) (by simp)))
    (by
      rw [Set.range_const]
      exact (LambdaS2.span_distinguished_eq_top_of_isPretransitive
        (isUnit_two_of_ringChar_ne hchar2) b).ge)

@[simp] theorem basisDistinguishedTwo_apply {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 2) K V) :
    basisDistinguishedTwo hchar2 b () = LambdaS2.distinguished b := by
  simp [basisDistinguishedTwo]

/-- Explicit negation identity for `E_2` on triangle `(0, 2, 3)` when `2` is a unit in `k`. -/
theorem LambdaS2.distinguished_two_eq_neg {k V : Type*} [CommRing k] (h2 : IsUnit (2 : k))
    [AddCommGroup V] [Module k V] (b : Module.Basis (Fin 2) k V) :
    LambdaS2.distinguished b =
      -LambdaS2.mkQ k V 4 (fin4SimpleTensorMatrix (b 0) (b 1) (b 1) (b 0) (b 1) (b 0)) := by
  let f : sym2LT 4 → V := fun p ↦ match p.1.1.val, p.1.2.val with
    | 0, 1 => b 0 | 1, 2 => b 0 | _, _ => b 1
  have hsum := LambdaS2.mkQ_triangle_three_sum_eq_zero (k := k) h2 f
    (x := (0 : Fin 4)) (y := 2) (z := 3) (by decide) (by decide) (b 1) (b 0)
  have ht1 : triangleTprod (k := k) f (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
      (b 1) (b 1) (b 0) = fin4SimpleTensorMatrix (b 0) (b 1) (b 1) (b 0) (b 1) (b 0) := by
    rw [triangleTprod_def, fin4SimpleTensorMatrix_def, simpleTensorMatrix_def]; congr 1
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [triangleUpdate_def, f]
  have ht2 : triangleTprod (k := k) f (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
      (b 1) (b 0) (b 1) = distinguishedTensor b := by
    rw [distinguishedTensor_eq_partitionTensor, ← exampleK4Part1_eq_distinguishedPartition,
      partitionTensor_exampleK4Part1, triangleTprod_def, fin4SimpleTensorMatrix_def,
      simpleTensorMatrix_def]; congr 1
    ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [triangleUpdate_def, f]
  have ht3 : LambdaS2.mkQ k V 4 (triangleTprod (k := k) f (by decide : (0 : Fin 4) < 2)
      (by decide : (2 : Fin 4) < 3) (b 0) (b 1) (b 1)) = 0 := by
    rw [LambdaS2.mkQ_eq_zero_iff, triangleTprod_def]
    exact tprod_mem_idealS2 (i := (0 : Fin 4)) (j := 1) (l := 2) (by decide) (by decide)
      (by simp [triangleUpdate_def, f]) (by simp [triangleUpdate_def, f])
  rw [ht1, ht2, ht3, add_zero, add_comm] at hsum
  rw [LambdaS2.distinguished_def]
  exact eq_neg_of_add_eq_zero_left hsum

private lemma prod_smul_toEdgeLabeling {V : Type*} {d : ℕ}
    (g : Equiv.Perm V × Equiv.Perm (Fin d))
    (P : HomCycleFreePartition (⊤ : SimpleGraph V) d)
    {u v : V} (huv : u ≠ v) :
    (g • P).1.toEdgeLabeling ⟨s(u, v), huv⟩ =
      g.2 (P.1.toEdgeLabeling ⟨s(g.1.symm u, g.1.symm v), g.1.symm.injective.ne huv⟩) := by
  rw [homCycleFree_prod_smul_val, prod_smul_def, EdgePartition.permColor_toEdgeLabeling,
    EdgePartition.permVertexTop_toEdgeLabeling]
  congr 2

private def k4Perm : Fin 12 → Equiv.Perm (Fin 4)
  | 0 => Equiv.swap 0 2
  | 1 => Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
  | 5 => Equiv.swap 1 2
  | 6 => Equiv.swap 0 3 * Equiv.swap 3 1
  | 7 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 8 => Equiv.swap 0 3 * Equiv.swap 1 2
  | 9 => 1
  | 10 => Equiv.swap 0 2 * Equiv.swap 2 1
  | 11 => Equiv.swap 0 3 * Equiv.swap 3 2

private lemma k4Perm_signs :
    Equiv.Perm.sign (k4Perm 0) = -1 ∧ Equiv.Perm.sign (k4Perm 1) = -1 ∧
      Equiv.Perm.sign (k4Perm 2) = -1 ∧ Equiv.Perm.sign (k4Perm 3) = -1 ∧
      Equiv.Perm.sign (k4Perm 4) = -1 ∧ Equiv.Perm.sign (k4Perm 5) = -1 ∧
      Equiv.Perm.sign (k4Perm 6) = 1 ∧ Equiv.Perm.sign (k4Perm 7) = 1 ∧
      Equiv.Perm.sign (k4Perm 8) = 1 ∧ Equiv.Perm.sign (k4Perm 9) = 1 ∧
      Equiv.Perm.sign (k4Perm 10) = 1 ∧ Equiv.Perm.sign (k4Perm 11) = 1 := by decide

private noncomputable def k4PermPart (i : Fin 12) :
    HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2 :=
  ((k4Perm i, (1 : Equiv.Perm (Fin 2))) : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) •
    distinguishedPartition 2

private noncomputable def k4CodeOfPart
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2) : Fin 6 → Fin 2
  | 0 => P.1.toEdgeLabeling ⟨s(0, 1), by decide⟩
  | 1 => P.1.toEdgeLabeling ⟨s(0, 2), by decide⟩
  | 2 => P.1.toEdgeLabeling ⟨s(0, 3), by decide⟩
  | 3 => P.1.toEdgeLabeling ⟨s(1, 2), by decide⟩
  | 4 => P.1.toEdgeLabeling ⟨s(1, 3), by decide⟩
  | 5 => P.1.toEdgeLabeling ⟨s(2, 3), by decide⟩

private def k4CodeTable : Fin 12 → (Fin 6 → Fin 2)
  | 0 => ![0, 1, 1, 0, 1, 0] | 1 => ![0, 1, 0, 1, 1, 0] | 2 => ![0, 0, 1, 1, 0, 1]
  | 3 => ![1, 0, 1, 1, 0, 0] | 4 => ![1, 1, 0, 0, 0, 1] | 5 => ![1, 0, 0, 0, 1, 1]
  | 6 => ![1, 0, 0, 1, 0, 1] | 7 => ![1, 0, 1, 0, 0, 1] | 8 => ![1, 1, 0, 0, 1, 0]
  | 9 => ![0, 1, 0, 0, 1, 1] | 10 => ![0, 0, 1, 1, 1, 0] | 11 => ![0, 1, 1, 1, 0, 0]

private lemma k4CodeOfPart_k4PermPart (i : Fin 12) :
    k4CodeOfPart (k4PermPart i) = k4CodeTable i := by
  have hval {u v : Fin 4} (huv : u ≠ v) :
      (k4PermPart i).1.toEdgeLabeling ⟨s(u, v), huv⟩ =
        distinguishedColor (d := 2) ((k4Perm i).symm u) ((k4Perm i).symm v) := by
    let P0 : HomCycleFreePartition (⊤ : SimpleGraph (Fin 4)) 2 := distinguishedPartition 2
    change (((k4Perm i, (1 : Equiv.Perm (Fin 2))) :
        Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) • P0).1.toEdgeLabeling ⟨s(u, v), huv⟩ = _
    rw [prod_smul_toEdgeLabeling]
    simp only [Equiv.Perm.coe_one, id_eq]
    exact distinguishedPartition_toEdgeLabeling (d := 2) ((k4Perm i).symm.injective.ne huv)
  funext j; fin_cases j <;> refine (hval (by decide)).trans ?_ <;>
    (clear hval; simp only [distinguishedColor_def]; revert i; decide)

private lemma k4PermPart_bijective : Function.Bijective k4PermPart := by
  refine (Fintype.bijective_iff_injective_and_card k4PermPart).mpr ⟨fun i j hij ↦ ?_, ?_⟩
  · have hc := congrArg k4CodeOfPart hij
    rw [k4CodeOfPart_k4PermPart, k4CodeOfPart_k4PermPart] at hc
    exact (by decide : ∀ a b : Fin 12, k4CodeTable a = k4CodeTable b → a = b) i j hc
  · rw [Fintype.card_fin, card_homCycleFreePartition_four]

private lemma monomialMultilinearMap_k4PermPart {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 2) k V) (i : Fin 12) (v : sym2LT 4 → V) :
    monomialMultilinearMap b (k4PermPart i).1 v =
      fin4CoordProdMultilinear b (k4CodeTable i 0) (k4CodeTable i 1) (k4CodeTable i 2)
        (k4CodeTable i 3) (k4CodeTable i 4) (k4CodeTable i 5) v := by
  have hc := k4CodeOfPart_k4PermPart i
  have h0 : (k4PermPart i).1.toEdgeLabeling ⟨s(0, 1), by decide⟩ = k4CodeTable i 0 :=
    congrFun hc 0
  have h1 : (k4PermPart i).1.toEdgeLabeling ⟨s(0, 2), by decide⟩ = k4CodeTable i 1 :=
    congrFun hc 1
  have h2 : (k4PermPart i).1.toEdgeLabeling ⟨s(0, 3), by decide⟩ = k4CodeTable i 2 :=
    congrFun hc 2
  have h3 : (k4PermPart i).1.toEdgeLabeling ⟨s(1, 2), by decide⟩ = k4CodeTable i 3 :=
    congrFun hc 3
  have h4 : (k4PermPart i).1.toEdgeLabeling ⟨s(1, 3), by decide⟩ = k4CodeTable i 4 :=
    congrFun hc 4
  have h5 : (k4PermPart i).1.toEdgeLabeling ⟨s(2, 3), by decide⟩ = k4CodeTable i 5 :=
    congrFun hc 5
  simp only [monomialMultilinearMap_apply, fin4CoordProdMultilinear_apply]
  have hprod : ∀ (f : sym2LT 4 → k),
      ∏ p : sym2LT 4, f p = f ⟨(0, 1), by decide⟩ * f ⟨(0, 2), by decide⟩ *
        f ⟨(0, 3), by decide⟩ * f ⟨(1, 2), by decide⟩ * f ⟨(1, 3), by decide⟩ *
        f ⟨(2, 3), by decide⟩ := by
    intro f
    let e : Fin 6 ≃ sym2LT 4 :=
      { toFun := fun
          | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(0, 3), by decide⟩
          | 3 => ⟨(1, 2), by decide⟩ | 4 => ⟨(1, 3), by decide⟩ | 5 => ⟨(2, 3), by decide⟩
        invFun := fun p ↦ match p.1.1.val, p.1.2.val with
          | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5
        left_inv := fun a ↦ by fin_cases a <;> rfl
        right_inv := fun ⟨⟨a, c⟩, hac⟩ ↦ by
          fin_cases a <;> fin_cases c <;> first | exact absurd hac (by decide) | rfl }
    rw [← Fintype.prod_equiv e (f ∘ e) f fun _ ↦ rfl]
    simp [Fin.prod_univ_six, e, mul_assoc]
  rw [hprod]
  simp only [edgeEquivSym2LT_symm_apply, h0, h1, h2, h3, h4, h5]

/-- For `d = 2`, the alternating-sign multilinear form `detS2MultilinearOfSign b epsilonS2Two`
equals `-detS2FinTwoMultilinear b` over any commutative ring `k`. -/
theorem detS2MultilinearOfSign_epsilonS2Two_eq_neg {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 2) k V) :
    detS2MultilinearOfSign b epsilonS2Two = -detS2FinTwoMultilinear b := by
  ext v
  rw [detS2MultilinearOfSign_apply, neg_apply,
    ← Fintype.sum_equiv (Equiv.ofBijective k4PermPart k4PermPart_bijective) _
      (fun P ↦ (epsilonS2Two P : k) * monomialMultilinearMap b P.1 v) fun _ ↦ rfl]
  simp only [Equiv.ofBijective_apply, k4PermPart, epsilonS2Two_smul_distinguishedPartition,
    Equiv.Perm.sign_one, Units.val_one, mul_one]
  change (∑ i : Fin 12,
      (Equiv.Perm.sign (k4Perm i) : k) * monomialMultilinearMap b (k4PermPart i).1 v) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, monomialMultilinearMap_k4PermPart]
  rcases k4Perm_signs with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_mul, one_mul, k4CodeTable, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [detS2FinTwoMultilinear_def, sub_apply, add_apply]
  ring

/-- For `d = 2`, `detS2OfSign b epsilonS2Two = -detS2FinTwo b` over any commutative ring `k`. -/
theorem detS2OfSign_epsilonS2Two_eq_neg_detS2FinTwo {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 2) k V) :
    detS2OfSign b epsilonS2Two = -detS2FinTwo b := by
  rw [← lift_detS2MultilinearOfSign, detS2FinTwo_def,
    detS2MultilinearOfSign_epsilonS2Two_eq_neg, map_neg]

/-- `detS2FinTwoMultilinear` vanishes whenever `v` assigns the same vector to all three edges of
a triangle `x < y < z` in `Fin 4`, over any commutative ring `k`. -/
theorem detS2FinTwoMultilinear_eq_zero_of_triangle_eq {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 2) k V) {v : sym2LT 4 → V} {x y z : Fin 4} (hxy : x < y)
    (hyz : y < z) (h₁ : v ⟨(x, y), hxy⟩ = v ⟨(x, z), hxy.trans hyz⟩)
    (h₂ : v ⟨(x, z), hxy.trans hyz⟩ = v ⟨(y, z), hyz⟩) :
    detS2FinTwoMultilinear b v = 0 := by
  rw [← neg_eq_zero, ← neg_apply, ← detS2MultilinearOfSign_epsilonS2Two_eq_neg]
  exact detS2MultilinearOfSign_eq_zero_of_triangle_eq b epsilonS2Two
    (fun P _ _ _ hxy' hyz' hxz' ↦ epsilonS2Two_faceInvolution P hxy' hyz' hxz') hxy hyz h₁ h₂

/-- `IdealS2 k V 4` lies in `LinearMap.ker (detS2FinTwo b)` over any commutative ring `k`. -/
theorem idealS2_le_ker_detS2FinTwo {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) :
    IdealS2 k V 4 ≤ LinearMap.ker (detS2FinTwo b) := by
  have hker : LinearMap.ker (detS2OfSign b epsilonS2Two) = LinearMap.ker (detS2FinTwo b) := by
    rw [detS2OfSign_epsilonS2Two_eq_neg_detS2FinTwo, LinearMap.ker_neg]
  rw [← hker]
  exact idealS2_le_ker_detS2OfSign b epsilonS2Two
    (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Two_faceInvolution P hxy hyz hxz)

/-- Every element of `IdealS2 k V 4` lies in the kernel of `detS2FinTwo b`. -/
theorem detS2FinTwo_mem_ker_idealS2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) {x : TensorS2 k V 4} (hx : x ∈ IdealS2 k V 4) :
    detS2FinTwo b x = 0 :=
  LinearMap.mem_ker.mp (idealS2_le_ker_detS2FinTwo b hx)

namespace LambdaS2

/-- Descent of `detS2FinTwo b` to `LambdaS2 k V 4`. -/
noncomputable def detS2FinTwo {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) : LambdaS2 k V 4 →ₗ[k] k :=
  liftQ (Papers.arxiv_2102_09422.detS2FinTwo b) (idealS2_le_ker_detS2FinTwo b)

theorem detS2FinTwo_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) :
    detS2FinTwo b =
      liftQ (Papers.arxiv_2102_09422.detS2FinTwo b) (idealS2_le_ker_detS2FinTwo b) := by rfl

@[simp] theorem detS2FinTwo_mkQ {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) (x : TensorS2 k V 4) :
    detS2FinTwo b (mkQ k V 4 x) = Papers.arxiv_2102_09422.detS2FinTwo b x := by
  simp [detS2FinTwo]

@[simp] theorem detS2FinTwo_distinguished {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 2) k V) : detS2FinTwo b (distinguished b) = -1 := by
  rw [distinguished_def, detS2FinTwo_mkQ, detS2FinTwo_distinguishedTensor]

end LambdaS2

/-- Uniqueness of `detS2FinTwoMultilinear` over a field `K` with `ringChar K ≠ 2`: any
multilinear map on `sym2LT 4 → V` vanishing whenever three triangle entries agree is a scalar
multiple of `detS2FinTwoMultilinear b`, with scalar `-F (fun p ↦ distinguishedMatrix b ...)`. -/
theorem detS2FinTwoMultilinear_unique {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 2) K V)
    (F : MultilinearMap (RingHom.id K) (fun _ : sym2LT 4 ↦ V) K)
    (hF : ∀ (v : sym2LT 4 → V) {x y z : Fin 4} (hxy : x < y) (hyz : y < z),
      v ⟨(x, y), hxy⟩ = v ⟨(x, z), hxy.trans hyz⟩ →
        v ⟨(x, z), hxy.trans hyz⟩ = v ⟨(y, z), hyz⟩ → F v = 0) :
    F = (-F (fun p ↦ distinguishedMatrix b p.1.1 p.1.2 p.2)) • detS2FinTwoMultilinear b := by
  let fT : TensorS2 K V 4 →ₗ[K] K := PiTensorProduct.lift F
  have hker : IdealS2 K V 4 ≤ LinearMap.ker fT := by
    rw [IdealS2_def, Submodule.span_le]
    rintro _ ⟨M, rfl, x, y, z, hxy, hyz, h1, h2⟩
    change fT (simpleTensorMatrix M) = 0
    rw [simpleTensorMatrix_def, PiTensorProduct.lift.tprod]
    exact hF _ hxy hyz h1 h2
  let fL : LambdaS2 K V 4 →ₗ[K] K := LambdaS2.liftQ fT hker
  let c : K := -F (fun p ↦ distinguishedMatrix b p.1.1 p.1.2 p.2)
  have : MulAction.IsPretransitive (faceInvolutionGroup 2)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * 2))) 2) :=
    isPretransitive_faceInvolutionGroup_two
  have hsp := LambdaS2.span_distinguished_eq_top_of_isPretransitive
    (isUnit_two_of_ringChar_ne hchar2) b
  have hL : fL = c • LambdaS2.detS2FinTwo b := by
    apply LinearMap.ext; intro q
    have hq : q ∈ Submodule.span K {LambdaS2.distinguished b} := hsp.symm ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    rw [LambdaS2.distinguished_def, LambdaS2.detS2FinTwo_mkQ, detS2FinTwo_distinguishedTensor]
    simp only [fL, LambdaS2.liftQ_mkQ, fT, distinguishedTensor_def, simpleTensorMatrix_def,
      PiTensorProduct.lift.tprod, c, mul_neg, mul_one, neg_neg]
  ext v
  have hv := LinearMap.congr_fun hL (LambdaS2.mkQ K V 4 (⨂ₜ[K] p, v p))
  dsimp only [fL, fT, c] at hv
  rw [LambdaS2.liftQ_mkQ, PiTensorProduct.lift.tprod, LinearMap.smul_apply,
    LambdaS2.detS2FinTwo_mkQ, detS2FinTwo_def, PiTensorProduct.lift.tprod, smul_eq_mul] at hv
  exact hv

/-- Uniqueness characterization of `detS2MultilinearOfSign b epsilonS2Two`: any multilinear map on
`sym2LT 4 → V` vanishing on equal-triangle inputs and taking value `1` on `distinguishedMatrix b`
equals `detS2MultilinearOfSign b epsilonS2Two`. -/
theorem detS2MultilinearOfSign_epsilonS2Two_unique {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 2) K V)
    (F : MultilinearMap (RingHom.id K) (fun _ : sym2LT 4 ↦ V) K)
    (hF : ∀ (v : sym2LT 4 → V) {x y z : Fin 4} (hxy : x < y) (hyz : y < z),
      v ⟨(x, y), hxy⟩ = v ⟨(x, z), hxy.trans hyz⟩ →
        v ⟨(x, z), hxy.trans hyz⟩ = v ⟨(y, z), hyz⟩ → F v = 0)
    (hE : F (fun p ↦ distinguishedMatrix b p.1.1 p.1.2 p.2) = 1) :
    F = detS2MultilinearOfSign b epsilonS2Two := by
  rw [detS2MultilinearOfSign_epsilonS2Two_eq_neg]
  have hu := detS2FinTwoMultilinear_unique hchar2 b F hF
  rwa [hE, neg_one_smul] at hu

private def edgeAt4 : Fin 6 → sym2LT 4
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 2), by decide⟩ | 4 => ⟨(1, 3), by decide⟩ | 5 => ⟨(2, 3), by decide⟩

private def edgeIdx4 (p : sym2LT 4) : Fin 6 :=
  match p.1.1.val, p.1.2.val with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5

private lemma edgeAt4_edgeIdx4 (p : sym2LT 4) : edgeAt4 (edgeIdx4 p) = p := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

private lemma edgeIdx4_edgeAt4 (i : Fin 6) : edgeIdx4 (edgeAt4 i) = i := by
  fin_cases i <;> rfl

private lemma det_six_sparse {K : Type*} [CommRing K] (A : Matrix (Fin 6) (Fin 6) K)
    (hc50 : A 0 5 = 0) (hc51 : A 1 5 = 0) (hc52 : A 2 5 = 0) (hc53 : A 3 5 = 0)
    (hc40 : A 0 4 = 0) (hc41 : A 1 4 = 0) (hc44 : A 4 4 = 0) (hc45 : A 5 4 = 0)
    (hc32 : A 2 3 = 0) (hc33 : A 3 3 = 0) (hc34 : A 4 3 = 0) (hc35 : A 5 3 = 0) :
    A.det =
      (A 4 5 * A 2 4 * A 0 3 * (A 1 0 * (A 3 1 * A 5 2 - A 3 2 * A 5 1) -
        A 1 1 * (A 3 0 * A 5 2 - A 3 2 * A 5 0) + A 1 2 * (A 3 0 * A 5 1 - A 3 1 * A 5 0)) -
      A 4 5 * A 2 4 * A 1 3 * (A 0 0 * (A 3 1 * A 5 2 - A 3 2 * A 5 1) -
        A 0 1 * (A 3 0 * A 5 2 - A 3 2 * A 5 0) + A 0 2 * (A 3 0 * A 5 1 - A 3 1 * A 5 0)) -
      A 4 5 * A 3 4 * A 0 3 * (A 1 0 * (A 2 1 * A 5 2 - A 2 2 * A 5 1) -
        A 1 1 * (A 2 0 * A 5 2 - A 2 2 * A 5 0) + A 1 2 * (A 2 0 * A 5 1 - A 2 1 * A 5 0)) +
      A 4 5 * A 3 4 * A 1 3 * (A 0 0 * (A 2 1 * A 5 2 - A 2 2 * A 5 1) -
        A 0 1 * (A 2 0 * A 5 2 - A 2 2 * A 5 0) + A 0 2 * (A 2 0 * A 5 1 - A 2 1 * A 5 0))) -
      (A 5 5 * A 2 4 * A 0 3 * (A 1 0 * (A 3 1 * A 4 2 - A 3 2 * A 4 1) -
        A 1 1 * (A 3 0 * A 4 2 - A 3 2 * A 4 0) + A 1 2 * (A 3 0 * A 4 1 - A 3 1 * A 4 0)) -
      A 5 5 * A 2 4 * A 1 3 * (A 0 0 * (A 3 1 * A 4 2 - A 3 2 * A 4 1) -
        A 0 1 * (A 3 0 * A 4 2 - A 3 2 * A 4 0) + A 0 2 * (A 3 0 * A 4 1 - A 3 1 * A 4 0)) -
      A 5 5 * A 3 4 * A 0 3 * (A 1 0 * (A 2 1 * A 4 2 - A 2 2 * A 4 1) -
        A 1 1 * (A 2 0 * A 4 2 - A 2 2 * A 4 0) + A 1 2 * (A 2 0 * A 4 1 - A 2 1 * A 4 0)) +
      A 5 5 * A 3 4 * A 1 3 * (A 0 0 * (A 2 1 * A 4 2 - A 2 2 * A 4 1) -
        A 0 1 * (A 2 0 * A 4 2 - A 2 2 * A 4 0) + A 0 2 * (A 2 0 * A 4 1 - A 2 1 * A 4 0))) := by
  have s6_4 (k : Fin 5) : (4 : Fin 6).succAbove k = ![0, 1, 2, 3, 5] k := by revert k; decide
  have s6_5 (k : Fin 5) : (5 : Fin 6).succAbove k = ![0, 1, 2, 3, 4] k := by revert k; decide
  have s5_2 (k : Fin 4) : (2 : Fin 5).succAbove k = ![0, 1, 3, 4] k := by revert k; decide
  have s5_3 (k : Fin 4) : (3 : Fin 5).succAbove k = ![0, 1, 2, 4] k := by revert k; decide
  have s5_4 (k : Fin 4) : (4 : Fin 5).succAbove k = ![0, 1, 2, 3] k := by revert k; decide
  have s4_0 (k : Fin 3) : (0 : Fin 4).succAbove k = ![1, 2, 3] k := by revert k; decide
  have s4_1 (k : Fin 3) : (1 : Fin 4).succAbove k = ![0, 2, 3] k := by revert k; decide
  have s4_3 (k : Fin 3) : (3 : Fin 4).succAbove k = ![0, 1, 2] k := by revert k; decide
  have expand4 (C : Matrix (Fin 4) (Fin 4) K) (h23 : C 2 3 = 0) (h33 : C 3 3 = 0) :
      C.det = -(C 0 3 * (C 1 0 * (C 2 1 * C 3 2 - C 2 2 * C 3 1) -
          C 1 1 * (C 2 0 * C 3 2 - C 2 2 * C 3 0) + C 1 2 * (C 2 0 * C 3 1 - C 2 1 * C 3 0)) -
        C 1 3 * (C 0 0 * (C 2 1 * C 3 2 - C 2 2 * C 3 1) -
          C 0 1 * (C 2 0 * C 3 2 - C 2 2 * C 3 0) + C 0 2 * (C 2 0 * C 3 1 - C 2 1 * C 3 0))) := by
    rw [Matrix.det_succ_column C 3, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.val_one, Fin.val_two, h23, h33, mul_zero,
      zero_mul, add_zero, Matrix.det_fin_three, Matrix.submatrix_apply, s4_0, s4_1, s4_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    rw [hv3]; ring
  have expand5 (B : Matrix (Fin 5) (Fin 5) K) (h04 : B 0 4 = 0) (h14 : B 1 4 = 0)
      (h44 : B 4 4 = 0) (h23 : B 2 3 = 0) (h33 : B 3 3 = 0) (h43 : B 4 3 = 0) :
      B.det = -(B 2 4 * (B 0 3 * (B 1 0 * (B 3 1 * B 4 2 - B 3 2 * B 4 1) -
            B 1 1 * (B 3 0 * B 4 2 - B 3 2 * B 4 0) +
            B 1 2 * (B 3 0 * B 4 1 - B 3 1 * B 4 0)) -
          B 1 3 * (B 0 0 * (B 3 1 * B 4 2 - B 3 2 * B 4 1) -
            B 0 1 * (B 3 0 * B 4 2 - B 3 2 * B 4 0) +
            B 0 2 * (B 3 0 * B 4 1 - B 3 1 * B 4 0))) -
        B 3 4 * (B 0 3 * (B 1 0 * (B 2 1 * B 4 2 - B 2 2 * B 4 1) -
            B 1 1 * (B 2 0 * B 4 2 - B 2 2 * B 4 0) +
            B 1 2 * (B 2 0 * B 4 1 - B 2 1 * B 4 0)) -
          B 1 3 * (B 0 0 * (B 2 1 * B 4 2 - B 2 2 * B 4 1) -
            B 0 1 * (B 2 0 * B 4 2 - B 2 2 * B 4 0) +
            B 0 2 * (B 2 0 * B 4 1 - B 2 1 * B 4 0)))) := by
    rw [Matrix.det_succ_column B 4, Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.val_zero, zero_add, h04, h14, h44, mul_zero, zero_mul, add_zero,
      zero_add]
    have hv2 : (2 : Fin 5).val = 2 := rfl
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    rw [hv2, hv3, hv4]
    rw [expand4 (B.submatrix (2 : Fin 5).succAbove (4 : Fin 5).succAbove)
        (by simp [Matrix.submatrix_apply, s5_2, s5_4, h33])
        (by simp [Matrix.submatrix_apply, s5_2, s5_4, h43]),
      expand4 (B.submatrix (3 : Fin 5).succAbove (4 : Fin 5).succAbove)
        (by simp [Matrix.submatrix_apply, s5_3, s5_4, h23])
        (by simp [Matrix.submatrix_apply, s5_3, s5_4, h43])]
    simp only [Matrix.submatrix_apply, s5_2, s5_3, s5_4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [Matrix.det_succ_column A 5, Fin.sum_univ_six]
  simp only [Fin.isValue, hc50, hc51, hc52, hc53, mul_zero, zero_mul, zero_add]
  have hv4 : (4 : Fin 6).val = 4 := rfl
  have hv5 : (5 : Fin 6).val = 5 := rfl
  rw [hv4, hv5]
  rw [expand5 (A.submatrix (4 : Fin 6).succAbove (5 : Fin 6).succAbove)
      (by simp [Matrix.submatrix_apply, s6_4, s6_5, hc40])
      (by simp [Matrix.submatrix_apply, s6_4, s6_5, hc41])
      (by simp [Matrix.submatrix_apply, s6_4, s6_5, hc45])
      (by simp [Matrix.submatrix_apply, s6_4, s6_5, hc32])
      (by simp [Matrix.submatrix_apply, s6_4, s6_5, hc33])
      (by simp [Matrix.submatrix_apply, s6_4, s6_5, hc35]),
    expand5 (A.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove)
      (by simp [Matrix.submatrix_apply, s6_5, hc40])
      (by simp [Matrix.submatrix_apply, s6_5, hc41])
      (by simp [Matrix.submatrix_apply, s6_5, hc44])
      (by simp [Matrix.submatrix_apply, s6_5, hc32])
      (by simp [Matrix.submatrix_apply, s6_5, hc33])
      (by simp [Matrix.submatrix_apply, s6_5, hc34])]
  simp only [Matrix.submatrix_apply, s6_4, s6_5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Geometric collinearity-type criterion for `detS2FinTwoMultilinear` over an arbitrary field `K`:
`detS2FinTwoMultilinear b v = 0` if and only if there exists a nonzero scalar assignment
`l : sym2LT 4 → K` satisfying all four triangle equations
`l (x,y) • v (x,y) + l (y,z) • v (y,z) - l (x,z) • v (x,z) = 0`. -/
theorem detS2FinTwoMultilinear_eq_zero_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 2) K V) (v : sym2LT 4 → V) :
    detS2FinTwoMultilinear b v = 0 ↔
      ∃ (l : sym2LT 4 → K), l ≠ 0 ∧
        ∀ (x y z : Fin 4) (hxy : x < y) (hyz : y < z),
          l ⟨(x, y), hxy⟩ • v ⟨(x, y), hxy⟩ + l ⟨(y, z), hyz⟩ • v ⟨(y, z), hyz⟩ -
            l ⟨(x, z), hxy.trans hyz⟩ • v ⟨(x, z), hxy.trans hyz⟩ = 0 := by
  let α : Fin 6 → K := fun i ↦ b.coord 0 (v (edgeAt4 i))
  let β : Fin 6 → K := fun i ↦ b.coord 1 (v (edgeAt4 i))
  let A : Matrix (Fin 6) (Fin 6) K :=
    ![![α 0, -α 1, 0, α 3, 0, 0],
      ![β 0, -β 1, 0, β 3, 0, 0],
      ![α 0, 0, -α 2, 0, α 4, 0],
      ![β 0, 0, -β 2, 0, β 4, 0],
      ![0, α 1, -α 2, 0, 0, α 5],
      ![0, β 1, -β 2, 0, 0, β 5]]
  have hdet : A.det = detS2FinTwoMultilinear b v := by
    have hs := det_six_sparse A rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs
    rw [hs, detS2FinTwoMultilinear_def]
    simp only [sub_apply, add_apply, fin4CoordProdMultilinear_apply, α, β, edgeAt4]
    ring
  have hmulVec_iff (u : Fin 6 → K) :
      Matrix.mulVec A u = 0 ↔
        ∀ (x y z : Fin 4) (hxy : x < y) (hyz : y < z),
          u (edgeIdx4 ⟨(x, y), hxy⟩) • v ⟨(x, y), hxy⟩ +
              u (edgeIdx4 ⟨(y, z), hyz⟩) • v ⟨(y, z), hyz⟩ -
            u (edgeIdx4 ⟨(x, z), hxy.trans hyz⟩) • v ⟨(x, z), hxy.trans hyz⟩ = 0 := by
    have hcoord (w : V) : w = 0 ↔ b.coord 0 w = 0 ∧ b.coord 1 w = 0 :=
      ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ b.ext_elem fun c ↦ by
        fin_cases c
        · simpa [Module.Basis.coord_apply] using h0
        · simpa [Module.Basis.coord_apply] using h1⟩
    have h012 : Matrix.mulVec A u 0 = 0 ∧ Matrix.mulVec A u 1 = 0 ↔
        u 0 • v (edgeAt4 0) + u 3 • v (edgeAt4 3) - u 1 • v (edgeAt4 1) = 0 := by
      rw [hcoord]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, map_sub, map_add,
        map_smul, smul_eq_mul, α, β]
      rw [show α 0 * u 0 + -(α 1) * u 1 + α 3 * u 3 =
            u 0 * b.coord 0 (v (edgeAt4 0)) + u 3 * b.coord 0 (v (edgeAt4 3)) -
              u 1 * b.coord 0 (v (edgeAt4 1)) by dsimp [α]; ring,
        show β 0 * u 0 + -(β 1) * u 1 + β 3 * u 3 =
            u 0 * b.coord 1 (v (edgeAt4 0)) + u 3 * b.coord 1 (v (edgeAt4 3)) -
              u 1 * b.coord 1 (v (edgeAt4 1)) by dsimp [β]; ring]
    have h013 : Matrix.mulVec A u 2 = 0 ∧ Matrix.mulVec A u 3 = 0 ↔
        u 0 • v (edgeAt4 0) + u 4 • v (edgeAt4 4) - u 2 • v (edgeAt4 2) = 0 := by
      rw [hcoord]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, map_sub, map_add,
        map_smul, smul_eq_mul, α, β]
      rw [show α 0 * u 0 + -(α 2) * u 2 + α 4 * u 4 =
            u 0 * b.coord 0 (v (edgeAt4 0)) + u 4 * b.coord 0 (v (edgeAt4 4)) -
              u 2 * b.coord 0 (v (edgeAt4 2)) by dsimp [α]; ring,
        show β 0 * u 0 + -(β 2) * u 2 + β 4 * u 4 =
            u 0 * b.coord 1 (v (edgeAt4 0)) + u 4 * b.coord 1 (v (edgeAt4 4)) -
              u 2 * b.coord 1 (v (edgeAt4 2)) by dsimp [β]; ring]
    have h023 : Matrix.mulVec A u 4 = 0 ∧ Matrix.mulVec A u 5 = 0 ↔
        u 1 • v (edgeAt4 1) + u 5 • v (edgeAt4 5) - u 2 • v (edgeAt4 2) = 0 := by
      rw [hcoord]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, A, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add, map_sub, map_add,
        map_smul, smul_eq_mul, α, β]
      rw [show α 1 * u 1 + -(α 2) * u 2 + α 5 * u 5 =
            u 1 * b.coord 0 (v (edgeAt4 1)) + u 5 * b.coord 0 (v (edgeAt4 5)) -
              u 2 * b.coord 0 (v (edgeAt4 2)) by dsimp [α]; ring,
        show β 1 * u 1 + -(β 2) * u 2 + β 5 * u 5 =
            u 1 * b.coord 1 (v (edgeAt4 1)) + u 5 * b.coord 1 (v (edgeAt4 5)) -
              u 2 * b.coord 1 (v (edgeAt4 2)) by dsimp [β]; ring]
    constructor
    · intro hm x y z hxy hyz
      have e1 := h012.mp ⟨congrFun hm 0, congrFun hm 1⟩
      have e2 := h013.mp ⟨congrFun hm 2, congrFun hm 3⟩
      have e3 := h023.mp ⟨congrFun hm 4, congrFun hm 5⟩
      have heq_cases : (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 1 ∧ z = 3) ∨
          (x = 0 ∧ y = 2 ∧ z = 3) ∨ (x = 1 ∧ y = 2 ∧ z = 3) := by omega
      rcases heq_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩
      · exact e1
      · exact e2
      · exact e3
      · change u 3 • v (edgeAt4 3) + u 5 • v (edgeAt4 5) - u 4 • v (edgeAt4 4) = 0
        rw [show u 3 • v (edgeAt4 3) + u 5 • v (edgeAt4 5) - u 4 • v (edgeAt4 4) =
            (u 0 • v (edgeAt4 0) + u 3 • v (edgeAt4 3) - u 1 • v (edgeAt4 1)) -
            (u 0 • v (edgeAt4 0) + u 4 • v (edgeAt4 4) - u 2 • v (edgeAt4 2)) +
            (u 1 • v (edgeAt4 1) + u 5 • v (edgeAt4 5) - u 2 • v (edgeAt4 2)) by abel,
          e1, e2, e3, sub_self, zero_add]
    · intro hall
      have e1 := h012.mpr (by simpa [edgeAt4, edgeIdx4] using hall 0 1 2 (by decide) (by decide))
      have e2 := h013.mpr (by simpa [edgeAt4, edgeIdx4] using hall 0 1 3 (by decide) (by decide))
      have e3 := h023.mpr (by simpa [edgeAt4, edgeIdx4] using hall 0 2 3 (by decide) (by decide))
      ext i; fin_cases i
      exacts [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  rw [← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨u, hu0, hAu⟩
    refine ⟨fun p ↦ u (edgeIdx4 p), fun hl ↦ hu0 ?_, (hmulVec_iff u).mp hAu⟩
    ext i; simpa [edgeIdx4_edgeAt4] using congrFun hl (edgeAt4 i)
  · rintro ⟨l, hl0, htri⟩
    refine ⟨fun i ↦ l (edgeAt4 i), fun hu ↦ hl0 ?_, (hmulVec_iff _).mpr ?_⟩
    · ext p; simpa [edgeAt4_edgeIdx4] using congrFun hu (edgeIdx4 p)
    · simpa only [edgeAt4_edgeIdx4] using htri

end LowDimensionsAndRemark14

end Papers.arxiv_2102_09422

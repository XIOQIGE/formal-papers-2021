module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.AreaDP
public import Papers.arxiv_2101_03061.AreaGeometry

/-!
# Minimum-Area Inscribed Convex Polygons and Linear-Time Algorithm

Constructive vertex-only reduction, exact dynamic-programming area formula, decision-tree
characterization, and uniqueness corollary for minimum-area convex polygons inscribed in a
strictly positively convex $n$-gon $C$ ($n \ge 5$), completing Subsection 2.1
(``) of Ködmön and Lángi (`arXiv:2101.03061`).

## Main declarations

* `IsInscribedIn.exists_vertexOnly_le_signedArea`,
  `IsStrictlyPosConvex.isInscribedIn_subpolygon_compl_of_isCyclicIndep`,
  `signedArea_subpolygon_compl_of_isCyclicIndep`,
  `IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum`,
  `IsStrictlyPosConvex.minInscribedArea_eq_sub_max_dp`,
  `IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSumFast`,
  `IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_optimalCyclicIndep`,
  `IsStrictlyPosConvex.exists_vertexOnly_isMinAreaInscribed`,
  `IsStrictlyPosConvex.minInscribedArea_pos`,
  `IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_iff` (``),
  `IsStrictlyPosConvex.exists_unique_minArea_of_unique_optimalCyclicIndep`.

## Source correspondence

* `arxiv_re_revised.tex`, Section 2.1
  (``, lines 165–186):
  - Exact area formula $a(C) = \mathrm{area}(C) - \max(A^1_{n-1}, A^2_n)$:
    `IsStrictlyPosConvex.minInscribedArea_eq_sub_max_dp`,
    `IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum`,
    `IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSumFast`.
  - ``: `IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_iff`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Vertex-Only Reduction, Exact Area DP Formula, and Uniqueness -/

section AreaAlgorithmFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma finRotate_ne_self_of_two_le_alg {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    finRotate m j ≠ j := by
  have : NeZero m := ⟨by omega⟩; simpa only [finRotate_apply] using TauCeti.add_one_ne_self hm j

private lemma exists_irredundant_le_signedArea {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∀ (m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C →
      ∃ (m' : ℕ) (Q' : Polygon E m'), IsInscribedIn o Q' C ∧
        Q'.vertexSet ⊆ Q.vertexSet ∧ Q'.signedArea o ≤ Q.signedArea o ∧
        ∀ j : Fin m', ¬∀ k : Fin n, ∃ r : Fin m', r ≠ j ∧ Q' r ∈ C.edgeSet ℝ k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro Q hQ
    by_cases hred : ∃ j : Fin m, ∀ k : Fin n, ∃ r : Fin m, r ≠ j ∧ Q r ∈ C.edgeSet ℝ k
    · obtain ⟨j, hj⟩ := hred
      obtain ⟨m₁, rfl⟩ : ∃ m₁, m = m₁ + 1 := ⟨m - 1, by have := hQ.three_le; omega⟩
      obtain ⟨-, hQ₁, ha₁, -⟩ := hQ.eraseVertex_of_redundant hC hn j hj
      obtain ⟨m', Q', hQ', hsub', ha', hirr⟩ :=
        ih m₁ (Nat.lt_succ_self m₁) (Q.eraseVertex j) hQ₁
      exact ⟨m', Q', hQ', hsub'.trans (Q.vertexSet_eraseVertex_subset j), ha'.trans ha₁.le, hirr⟩
    · exact ⟨m, Q, hQ, Subset.rfl, le_rfl, fun j hj ↦ hred ⟨j, hj⟩⟩

private lemma exists_vertexOnly_of_irredundant_aux {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∀ (d m : ℕ) (Q : Polygon E m), IsInscribedIn o Q C →
      (∀ j : Fin m, ¬∀ k : Fin n, ∃ r : Fin m, r ≠ j ∧ Q r ∈ C.edgeSet ℝ k) →
      (∃ S : Finset (Fin m), S.card ≤ d ∧ ∀ j : Fin m, Q j ∉ C.vertexSet → j ∈ S) →
      ∃ (m' : ℕ) (Q' : Polygon E m'), IsInscribedIn o Q' C ∧
        Q'.vertexSet ⊆ C.vertexSet ∧ Q'.signedArea o ≤ Q.signedArea o := by
  intro d
  induction d with
  | zero =>
    rintro m Q hQ _ ⟨S, hSc, hS⟩
    refine ⟨m, Q, hQ, ?_, le_rfl⟩
    rintro _ ⟨j, rfl⟩
    by_contra hj
    have hemp : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
    exact Finset.notMem_empty j (hemp ▸ hS j hj)
  | succ d ih =>
    rintro m Q hQ hirr ⟨S, hSc, hS⟩
    classical
    let nonV : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ Q j ∉ C.vertexSet)
    have hnonV_le : nonV.card ≤ d + 1 :=
      (Finset.card_le_card fun j hj ↦ hS j (Finset.mem_filter.mp hj).2).trans hSc
    by_cases hemp : nonV = ∅
    · refine ⟨m, Q, hQ, ?_, le_rfl⟩
      rintro _ ⟨j, rfl⟩
      by_contra hj
      exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · obtain ⟨j, hj_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hj_nv : Q j ∉ C.vertexSet := (Finset.mem_filter.mp hj_mem).2
      have hbd : Q j ∈ C.boundary ℝ := by
        by_contra hnot
        exact hirr j fun k ↦ by
          obtain ⟨r, hr⟩ := hQ.side_contains_vertex k
          exact ⟨r, fun h ↦ hnot (mem_iUnion.mpr ⟨k, h ▸ hr⟩), hr⟩
      obtain ⟨i, hi_edge⟩ := mem_iUnion.mp hbd
      have hj_open : Q j ∈ openEdgeSet C i := by
        rw [edgeSet_eq_openEdgeSet_union] at hi_edge
        rcases hi_edge with hopen | (heq | heq)
        · exact hopen
        · exact (hj_nv (heq ▸ C.apply_mem_vertexSet i)).elim
        · exact (hj_nv (heq ▸ C.apply_mem_vertexSet (finRotate n i))).elim
      obtain ⟨s, hs, hsq⟩ := (mem_openEdgeSet_iff_mem_edgePath C i).mp hj_open
      set slope := o.areaForm (C.edgeVec i) (Q (finRotate m j) -ᵥ Q ((finRotate m).symm j))
      let x : E := if 0 ≤ slope then C i else C (finRotate n i)
      have hx_edge : x ∈ C.edgeSet ℝ i := by
        dsimp only [x]; split_ifs
        · exact C.apply_mem_edgeSet_self ℝ i
        · exact C.apply_finRotate_mem_edgeSet ℝ i
      have hx_vert : x ∈ C.vertexSet := by
        dsimp only [x]; split_ifs
        · exact C.apply_mem_vertexSet i
        · exact C.apply_mem_vertexSet (finRotate n i)
      have hQ₁_ins : IsInscribedIn o (updateVertex Q j x) C :=
        isInscribedIn_updateVertex_of_irredundant hC hQ hirr hj_open hx_edge
      have hQ₁_le : (updateVertex Q j x).signedArea o ≤ Q.signedArea o := by
        have hdiff := signedArea_updateVertex_sub o Q j x
        have hv : x -ᵥ Q j = (if 0 ≤ slope then -s else 1 - s) • C.edgeVec i := by
          rw [← hsq]; dsimp only [x]; split_ifs
          · rw [show C i = C.edgePath ℝ i 0 by simp [edgePath], edgePath,
              AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right,
              ← sub_smul, zero_sub, edgeVec_def]
          · rw [show C (finRotate n i) = C.edgePath ℝ i 1 by simp [edgePath], edgePath,
              AffineMap.lineMap_apply, AffineMap.lineMap_apply, vadd_vsub_vadd_cancel_right,
              ← sub_smul, edgeVec_def]
        rw [hv, map_smul, LinearMap.smul_apply, smul_eq_mul] at hdiff
        split_ifs at hdiff with hsp
        · nlinarith [hs.1, hsp]
        · push Not at hsp; nlinarith [hs.2, hsp]
      have hcard_lt :
          (Finset.univ.filter (fun k : Fin m ↦ updateVertex Q j x k ∉ C.vertexSet)).card ≤ d := by
        have hsub : Finset.univ.filter (fun k : Fin m ↦ updateVertex Q j x k ∉ C.vertexSet) ⊆
            nonV.erase j := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hkj : k ≠ j := fun h ↦ by
            subst h; rw [updateVertex_apply_self] at hk; exact hk hx_vert
          rw [updateVertex_apply_of_ne Q x hkj] at hk
          exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
        have hlt := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hj_mem)
        have hpos : 0 < nonV.card := Finset.card_pos.mpr ⟨j, hj_mem⟩
        omega
      obtain ⟨m₁, Q₁, hQ₁_ins', hQ₁_sub', hQ₁_le', hirr₁⟩ :=
        exists_irredundant_le_signedArea hC hn m (updateVertex Q j x) hQ₁_ins
      let nonV₁ := Finset.univ.filter (fun k : Fin m₁ ↦ Q₁ k ∉ C.vertexSet)
      have hsub_nv : nonV₁.card ≤ d := by
        let nonV₀ := Finset.univ.filter (fun k : Fin m ↦ updateVertex Q j x k ∉ C.vertexSet)
        let f : Fin m₁ → Fin m := fun k ↦ (hQ₁_sub' (Q₁.apply_mem_vertexSet k)).choose
        have hf_eq : ∀ k : Fin m₁, updateVertex Q j x (f k) = Q₁ k := fun k ↦
          (hQ₁_sub' (Q₁.apply_mem_vertexSet k)).choose_spec
        have hle : nonV₁.card ≤ nonV₀.card := Finset.card_le_card_of_injOn f
          (fun k hk ↦ by
            simp only [nonV₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp only [nonV₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              hf_eq k]
            exact hk)
          (fun a _ b _ hab ↦ hQ₁_ins'.isStrictlyPosConvex.injective
            ((hf_eq a).symm.trans ((congrArg (updateVertex Q j x) hab).trans (hf_eq b))))
        exact hle.trans hcard_lt
      obtain ⟨m', Q', hQ', hsub', ha'⟩ := ih m₁ Q₁ hQ₁_ins' hirr₁
        ⟨nonV₁, hsub_nv, fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      exact ⟨m', Q', hQ', hsub', ha'.trans (hQ₁_le'.trans hQ₁_le)⟩

/-- **Constructive vertex-only reduction**: for every polygon `Q` inscribed in a strictly
positively convex `n`-gon `C` (`5 ≤ n`), there exists a vertex-only inscribed polygon `Q'`
(`Q'.vertexSet ⊆ C.vertexSet`) with `Q'.signedArea o ≤ Q.signedArea o`. -/
theorem IsInscribedIn.exists_vertexOnly_le_signedArea {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (hQ : IsInscribedIn o Q C) :
    ∃ (m' : ℕ) (Q' : Polygon E m'), IsInscribedIn o Q' C ∧
      Q'.vertexSet ⊆ C.vertexSet ∧ Q'.signedArea o ≤ Q.signedArea o := by
  obtain ⟨m₁, Q₁, hQ₁, -, ha₁, hirr₁⟩ := exists_irredundant_le_signedArea hC hn m Q hQ
  obtain ⟨m', Q', hQ', hsub', ha'⟩ := exists_vertexOnly_of_irredundant_aux hC hn m₁ m₁ Q₁ hQ₁ hirr₁
    ⟨Finset.univ, by simp, fun j _ ↦ Finset.mem_univ j⟩
  exact ⟨m', Q', hQ', hsub', ha'.trans ha₁⟩

private lemma three_le_card_compl_of_isCyclicIndep {n : ℕ} (hn : 5 ≤ n) {D : Finset (Fin n)}
    (hD : IsCyclicIndep D) : 3 ≤ Dᶜ.card := by
  rw [isCyclicIndep_iff] at hD
  have hdisj : Disjoint D (D.image (finRotate n)) := by
    rw [Finset.disjoint_right]
    intro x hx hxD
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hD i hi hxD
  have hcard_img : (D.image (finRotate n)).card = D.card :=
    Finset.card_image_of_injective D (finRotate n).injective
  have hle : D.card + D.card ≤ n := by
    calc D.card + D.card = D.card + (D.image (finRotate n)).card := by rw [hcard_img]
      _ = (D ∪ D.image (finRotate n)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Finset.card_fin n
  have hc := Finset.card_compl D
  rw [Fintype.card_fin] at hc
  omega

/-- If `D ⊆ Fin n` is cyclic independent (`5 ≤ n`), then `subpolygon C Dᶜ` is inscribed in `C`. -/
theorem IsStrictlyPosConvex.isInscribedIn_subpolygon_compl_of_isCyclicIndep {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) {D : Finset (Fin n)}
    (hD : IsCyclicIndep D) : IsInscribedIn o (subpolygon C Dᶜ) C := by
  rw [IsStrictlyPosConvex.isInscribedIn_subpolygon_iff hC
    (three_le_card_compl_of_isCyclicIndep hn hD)]
  intro i
  by_cases hi : i ∈ D
  · exact Or.inr (Finset.mem_compl.mpr ((isCyclicIndep_iff.mp hD) i hi))
  · exact Or.inl (Finset.mem_compl.mpr hi)

/-- Area identity for `subpolygon C Dᶜ` when `D` is cyclic independent:
`(subpolygon C Dᶜ).signedArea o = C.signedArea o - ∑ i ∈ D, cornerTriangleArea o C i`. -/
theorem signedArea_subpolygon_compl_of_isCyclicIndep (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) {D : Finset (Fin n)} (hD : IsCyclicIndep D) :
    (subpolygon C Dᶜ).signedArea o = C.signedArea o - ∑ i ∈ D, cornerTriangleArea o C i := by
  have hno : ∀ i ∉ Dᶜ, finRotate n i ∈ Dᶜ := fun i hi ↦
    Finset.mem_compl.mpr ((isCyclicIndep_iff.mp hD) i (by simpa using hi))
  have hsum := signedArea_subpolygon_add_sum_dropped o C Dᶜ hno
  rw [compl_compl] at hsum
  linarith

private lemma signedArea_iterate_rotate_aux {m : ℕ} (k : ℕ) (Q : Polygon E m) :
    (Polygon.rotate^[k] Q).signedArea o = Q.signedArea o := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, signedArea_rotate]

private lemma isInscribedIn_iterate_rotate_left_iff_aux {n m : ℕ} (k : ℕ)
    (Q : Polygon E m) (C : Polygon E n) :
    IsInscribedIn o (Polygon.rotate^[k] Q) C ↔ IsInscribedIn o Q C := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, isInscribedIn_rotate_left_iff]

private lemma vertexOnly_inscribed_eq_subpolygon_area {n m : ℕ} {C : Polygon E n}
    {Q : Polygon E m} (hC : C.IsStrictlyPosConvex o) (hQ : IsInscribedIn o Q C)
    (hsub : Q.vertexSet ⊆ C.vertexSet) (S : Finset (Fin n))
    (hS : ∀ k : Fin n, k ∈ S ↔ C k ∈ Q.vertexSet) :
    IsCyclicIndep Sᶜ ∧
      Q.signedArea o = C.signedArea o - ∑ i ∈ Sᶜ, cornerTriangleArea o C i := by
  obtain ⟨hcard, r, hrot⟩ := IsStrictlyPosConvex.exists_rotate_eq_subpolygon_of_vertexSet_subset hC
    hQ.isStrictlyPosConvex hsub hS
  subst hcard
  have hpoly : Polygon.rotate^[r] Q = subpolygon C S := Polygon.ext fun k ↦ by
    rw [hrot k, subpolygon_apply]
  have hS_ins : IsInscribedIn o (subpolygon C S) C := by
    rw [← hpoly]; exact (isInscribedIn_iterate_rotate_left_iff_aux r Q C).mpr hQ
  have hS_cond := (IsStrictlyPosConvex.isInscribedIn_subpolygon_iff hC hS_ins.three_le).mp hS_ins
  have hD : IsCyclicIndep Sᶜ := isCyclicIndep_iff.mpr fun i hi hrot_i ↦ by
    rcases hS_cond i with h1 | h2
    · exact Finset.mem_compl.mp hi h1
    · exact Finset.mem_compl.mp hrot_i h2
  have harea : Q.signedArea o = C.signedArea o - ∑ i ∈ Sᶜ, cornerTriangleArea o C i := by
    have h1 := signedArea_subpolygon_compl_of_isCyclicIndep o C hD
    rw [compl_compl] at h1
    rw [← signedArea_iterate_rotate_aux r Q, hpoly, h1]
  exact ⟨hD, harea⟩

/-- **Exact minimum inscribed area formula**: for any strictly positively convex `n`-gon `C`
(`5 ≤ n`), `minInscribedArea o C = C.signedArea o - cyclicMaxIndepSum (cornerTriangleArea o C)`. -/
theorem IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    minInscribedArea o C = C.signedArea o - cyclicMaxIndepSum (cornerTriangleArea o C) := by
  classical
  have hT : ∀ i : Fin n, 0 ≤ cornerTriangleArea o C i := fun i ↦
    (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le
  let D := optimalCyclicIndep (cornerTriangleArea o C)
  have hD : IsCyclicIndep D := isCyclicIndep_optimalCyclicIndep hT
  have hD_sum : ∑ i ∈ D, cornerTriangleArea o C i = cyclicMaxIndepSum (cornerTriangleArea o C) :=
    sum_optimalCyclicIndep_eq hT
  have hle : minInscribedArea o C ≤
      C.signedArea o - cyclicMaxIndepSum (cornerTriangleArea o C) := by
    rw [← hD_sum, ← signedArea_subpolygon_compl_of_isCyclicIndep o C hD]
    exact minInscribedArea_le
      (IsStrictlyPosConvex.isInscribedIn_subpolygon_compl_of_isCyclicIndep hC hn hD)
  have hge : C.signedArea o - cyclicMaxIndepSum (cornerTriangleArea o C) ≤
      minInscribedArea o C := by
    rw [minInscribedArea_def]
    refine le_csInf ⟨C.signedArea o, n, C, IsStrictlyPosConvex.isInscribedIn_self hC, rfl⟩ ?_
    rintro _ ⟨m, Q, hQ, rfl⟩
    obtain ⟨m', Q', hQ', hsub', ha'⟩ := hQ.exists_vertexOnly_le_signedArea hC hn
    let S' : Finset (Fin n) := Finset.univ.filter (fun k ↦ C k ∈ Q'.vertexSet)
    obtain ⟨hD', harea'⟩ :=
      vertexOnly_inscribed_eq_subpolygon_area hC hQ' hsub' S' (fun k ↦ by simp [S'])
    have hsum_le := sum_le_cyclicMaxIndepSum (cornerTriangleArea o C) hD'
    linarith
  exact le_antisymm hle hge

/-- **Linear-time DP formula** (``): for any strictly positively
convex `n`-gon `C` (`5 ≤ n`),
`minInscribedArea o C = C.signedArea o - max (dpType1 (cornerTriangleArea o C) (n - 1))
  (dpType2 (cornerTriangleArea o C) n)`. -/
theorem IsStrictlyPosConvex.minInscribedArea_eq_sub_max_dp {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    minInscribedArea o C = C.signedArea o -
      max (dpType1 (cornerTriangleArea o C) (n - 1)) (dpType2 (cornerTriangleArea o C) n) := by
  rw [IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum hC hn,
    cyclicMaxIndepSum_eq_max_dp (by omega)
      (fun i ↦ (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le)]

/-- Exact agreement of `minInscribedArea o C` with the single-pass $O(n)$ algorithm
`cyclicMaxIndepSumFast`. -/
theorem IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSumFast {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    minInscribedArea o C =
      C.signedArea o - cyclicMaxIndepSumFast (cornerTriangleArea o C) := by
  rw [IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum hC hn,
    cyclicMaxIndepSumFast_eq_cyclicMaxIndepSum
      (fun i ↦ (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le)]

/-- The DP witness `subpolygon C (optimalCyclicIndep (cornerTriangleArea o C))ᶜ` is a minimum-area
convex polygon inscribed in `C` (`5 ≤ n`). -/
theorem IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_optimalCyclicIndep {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    IsMinAreaInscribed o C (subpolygon C (optimalCyclicIndep (cornerTriangleArea o C))ᶜ) := by
  have hT : ∀ i : Fin n, 0 ≤ cornerTriangleArea o C i := fun i ↦
    (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le
  have hD := isCyclicIndep_optimalCyclicIndep hT
  refine isMinAreaInscribed_iff.mpr
    ⟨IsStrictlyPosConvex.isInscribedIn_subpolygon_compl_of_isCyclicIndep hC hn hD, ?_⟩
  rw [signedArea_subpolygon_compl_of_isCyclicIndep o C hD, sum_optimalCyclicIndep_eq hT,
    IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum hC hn]

/-- Every strictly positively convex `n`-gon `C` (`5 ≤ n`) admits a vertex-only minimum-area
inscribed polygon `subpolygon C S` with `IsCyclicIndep Sᶜ`. -/
theorem IsStrictlyPosConvex.exists_vertexOnly_isMinAreaInscribed {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) :
    ∃ S : Finset (Fin n), IsCyclicIndep Sᶜ ∧ IsMinAreaInscribed o C (subpolygon C S) := by
  have hT : ∀ i : Fin n, 0 ≤ cornerTriangleArea o C i := fun i ↦
    (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le
  exact ⟨(optimalCyclicIndep (cornerTriangleArea o C))ᶜ,
    by rw [compl_compl]; exact isCyclicIndep_optimalCyclicIndep hT,
    IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_optimalCyclicIndep hC hn⟩

/-- For any strictly positively convex `n`-gon `C` (`5 ≤ n`), `0 < minInscribedArea o C`. -/
theorem IsStrictlyPosConvex.minInscribedArea_pos {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) : 0 < minInscribedArea o C := by
  have hmin := IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_optimalCyclicIndep hC hn
  rw [← (isMinAreaInscribed_iff.mp hmin).2]
  exact hmin.isInscribedIn.isStrictlyPosConvex.signedArea_pos

/-- **Degeneracy threshold** (``, line 115): a strictly positively convex `n`-gon
`C` admits inscribed convex polygons of arbitrarily small area (`minInscribedArea o C = 0`) if and
only if `n ≤ 4`. -/
theorem IsStrictlyPosConvex.minInscribedArea_eq_zero_iff_le_four {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) : minInscribedArea o C = 0 ↔ n ≤ 4 :=
  ⟨fun h0 ↦ by
    by_contra hgt
    linarith [IsStrictlyPosConvex.minInscribedArea_pos hC (by omega)],
   fun hn ↦ IsStrictlyPosConvex.minInscribedArea_eq_zero_of_le_four hC hn⟩

/-- **Decision-tree characterization of vertex-only area minimizers** (``):
for `5 ≤ n`, `subpolygon C S` is minimum-area inscribed in `C` iff `Sᶜ` belongs to
`(optimalAreaDecisionTree (cornerTriangleArea o C)).solutions`. -/
theorem IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_iff {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) (S : Finset (Fin n)) :
    IsMinAreaInscribed o C (subpolygon C S) ↔
      Sᶜ ∈ (optimalAreaDecisionTree (cornerTriangleArea o C)).solutions := by
  have hT : ∀ i : Fin n, 0 ≤ cornerTriangleArea o C i := fun i ↦
    (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le
  rw [solutions_optimalAreaDecisionTree hT]
  constructor
  · intro hmin
    have hcond := (IsStrictlyPosConvex.isInscribedIn_subpolygon_iff hC
      hmin.isInscribedIn.three_le).mp hmin.isInscribedIn
    have hD : IsCyclicIndep Sᶜ := isCyclicIndep_iff.mpr fun i hi hrot ↦ by
      rcases hcond i with h1 | h2
      · exact Finset.mem_compl.mp hi h1
      · exact Finset.mem_compl.mp hrot h2
    have harea := signedArea_subpolygon_compl_of_isCyclicIndep o C hD
    rw [compl_compl] at harea
    have hmin_eq := (isMinAreaInscribed_iff.mp hmin).2.trans
      (IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum hC hn)
    exact ⟨hD, by linarith⟩
  · rintro ⟨hD, hsum⟩
    have hS : S = Sᶜᶜ := (compl_compl S).symm
    refine isMinAreaInscribed_iff.mpr ⟨?_, ?_⟩
    · rw [hS]; exact IsStrictlyPosConvex.isInscribedIn_subpolygon_compl_of_isCyclicIndep hC hn hD
    have harea := signedArea_subpolygon_compl_of_isCyclicIndep o C hD
    rw [compl_compl] at harea
    rw [harea, hsum, IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum hC hn]

/-- **Uniqueness corollary**: if `D` is the unique cyclic independent subset of `Fin n`
maximizing `∑ i ∈ D, cornerTriangleArea o C i` (`5 ≤ n`), then `subpolygon C Dᶜ` is minimum-area
inscribed in `C`, and every minimum-area inscribed polygon `Q` has `Q.vertexSet ⊆ C.vertexSet`,
`Q.hull ℝ = (subpolygon C Dᶜ).hull ℝ`, and `cyclicSeq C Q = cyclicSeq C (subpolygon C Dᶜ)`. -/
theorem IsStrictlyPosConvex.exists_unique_minArea_of_unique_optimalCyclicIndep {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hn : 5 ≤ n) {D : Finset (Fin n)}
    (hD : IsCyclicIndep D)
    (huniq : ∀ D' : Finset (Fin n), IsCyclicIndep D' →
      ∑ i ∈ D', cornerTriangleArea o C i = cyclicMaxIndepSum (cornerTriangleArea o C) →
      D' = D) :
    IsMinAreaInscribed o C (subpolygon C Dᶜ) ∧
      ∀ (m : ℕ) (Q : Polygon E m), IsMinAreaInscribed o C Q →
        Q.vertexSet ⊆ C.vertexSet ∧ Q.hull ℝ = (subpolygon C Dᶜ).hull ℝ ∧
          cyclicSeq C Q = cyclicSeq C (subpolygon C Dᶜ) := by
  classical
  have hT : ∀ i : Fin n, 0 ≤ cornerTriangleArea o C i := fun i ↦
    (IsStrictlyPosConvex.cornerTriangleArea_pos hC i).le
  have hD_opt : ∑ i ∈ D, cornerTriangleArea o C i = cyclicMaxIndepSum (cornerTriangleArea o C) := by
    have heq := huniq (optimalCyclicIndep (cornerTriangleArea o C))
      (isCyclicIndep_optimalCyclicIndep hT) (sum_optimalCyclicIndep_eq hT)
    rw [← heq]; exact sum_optimalCyclicIndep_eq hT
  have hD_min : IsMinAreaInscribed o C (subpolygon C Dᶜ) := by
    rw [IsStrictlyPosConvex.isMinAreaInscribed_subpolygon_iff hC hn, compl_compl,
      solutions_optimalAreaDecisionTree hT]
    exact ⟨hD, hD_opt⟩
  refine ⟨hD_min, fun m Q hQ ↦ ?_⟩
  have hvo_eq : ∀ {k : ℕ} {P : Polygon E k}, IsMinAreaInscribed o C P → P.vertexSet ⊆ C.vertexSet →
      P.vertexSet = (subpolygon C Dᶜ).vertexSet := fun {k} {P} hP hPsub ↦ by
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ C i ∈ P.vertexSet)
    obtain ⟨hSc, harea⟩ :=
      vertexOnly_inscribed_eq_subpolygon_area hC hP.isInscribedIn hPsub S (fun i ↦ by simp [S])
    have hsum : ∑ i ∈ Sᶜ, cornerTriangleArea o C i =
        cyclicMaxIndepSum (cornerTriangleArea o C) := by
      linarith [(isMinAreaInscribed_iff.mp hP).2,
        IsStrictlyPosConvex.minInscribedArea_eq_sub_cyclicMaxIndepSum hC hn]
    have hSc_eq : Sᶜ = D := huniq Sᶜ hSc hsum
    have hS_eq : S = Dᶜ := by rw [← hSc_eq, compl_compl]
    ext x
    rw [vertexSet_subpolygon, mem_image]
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := hPsub hx
      refine ⟨i, ?_, rfl⟩
      rw [Finset.mem_coe, ← hS_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, ← hS_eq] at hi
      exact (Finset.mem_filter.mp hi).2
  have hQ_sub : Q.vertexSet ⊆ C.vertexSet := by
    rintro _ ⟨j, rfl⟩
    by_contra hj_nv
    obtain ⟨i, hi_edge⟩ :=
      mem_iUnion.mp (hQ.vertexSet_subset_boundary hC hn (Q.apply_mem_vertexSet j))
    have hj_open : Q j ∈ openEdgeSet C i := by
      rw [edgeSet_eq_openEdgeSet_union] at hi_edge
      rcases hi_edge with hopen | (heq | heq)
      · exact hopen
      · exact (hj_nv (heq ▸ C.apply_mem_vertexSet i)).elim
      · exact (hj_nv (heq ▸ C.apply_mem_vertexSet (finRotate n i))).elim
    obtain ⟨Q₀, hQ₀_min, hQ₀_sub, -, hQ₀_snap⟩ :=
      hQ.exists_vertexOnly_minArea_snap_choose hC hn (fun _ ↦ false)
    obtain ⟨Q₁, hQ₁_min, hQ₁_sub, hQ₁_iff, hQ₁_snap⟩ :=
      hQ.exists_vertexOnly_minArea_snap_choose hC hn (fun _ ↦ true)
    have hv_eq : Q₀.vertexSet = Q₁.vertexSet :=
      (hvo_eq hQ₀_min hQ₀_sub).trans (hvo_eq hQ₁_min hQ₁_sub).symm
    have hCi_mem : C i ∈ Q₁.vertexSet := by
      rw [← hv_eq]
      have h0j : Q₀ j = C i := by simpa using hQ₀_snap j i hj_open
      exact h0j ▸ Q₀.apply_mem_vertexSet j
    obtain ⟨j', hj'⟩ := hCi_mem
    have hne : j' ≠ j := fun h ↦ by
      subst h
      have h1j : Q₁ j' = C (finRotate n i) := by simpa using hQ₁_snap j' i hj_open
      exact finRotate_ne_self_of_two_le_alg (by omega) i (hC.injective (h1j.symm.trans hj'))
    by_cases hj'_v : Q j' ∈ C.vertexSet
    · have hqj' : Q j' = C i := ((hQ₁_iff j').mp hj'_v).trans hj'
      exact hne (hQ.unique_on_side_of_mem_openEdgeSet hC hn hj_open
        (hqj' ▸ C.apply_mem_edgeSet_self ℝ i))
    · obtain ⟨i', hi'_edge⟩ :=
        mem_iUnion.mp (hQ.vertexSet_subset_boundary hC hn (Q.apply_mem_vertexSet j'))
      have hj'_open : Q j' ∈ openEdgeSet C i' := by
        rw [edgeSet_eq_openEdgeSet_union] at hi'_edge
        rcases hi'_edge with hopen | (heq | heq)
        · exact hopen
        · exact (hj'_v (heq ▸ C.apply_mem_vertexSet i')).elim
        · exact (hj'_v (heq ▸ C.apply_mem_vertexSet (finRotate n i'))).elim
      have h1j' : Q₁ j' = C (finRotate n i') := by simpa using hQ₁_snap j' i' hj'_open
      have hi'_eq : i' = (finRotate n).symm i :=
        (finRotate n).eq_symm_apply.mpr (hC.injective (h1j'.symm.trans hj'))
      have hnext_j' := (hQ.adjacent_and_parallel_of_mem_openEdgeSet hC hn hj'_open).2.1
      rw [hi'_eq, (finRotate n).apply_symm_apply] at hnext_j'
      have hsame := hQ.unique_on_side_of_mem_openEdgeSet hC hn hj_open
        (hnext_j' ▸ C.apply_finRotate_mem_edgeSet ℝ i)
      exact hQ.no_two_consec_openEdgeSet hC hn j' i' i ⟨hj'_open, hsame ▸ hj_open⟩
  have hv_eq := hvo_eq hQ hQ_sub
  refine ⟨hQ_sub, by rw [hull_def, hull_def, hv_eq], funext fun k ↦ ?_⟩
  by_cases hk : C k ∈ Q.vertexSet
  · rw [cyclicSeq_apply_eq_used_iff.mpr hk, cyclicSeq_apply_eq_used_iff.mpr (hv_eq ▸ hk)]
  · rw [cyclicSeq_apply_eq_unused_iff.mpr hk, cyclicSeq_apply_eq_unused_iff.mpr (hv_eq ▸ hk)]

end AreaAlgorithmFormula

end Papers.arxiv_2101_03061

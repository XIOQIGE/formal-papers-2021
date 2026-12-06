module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Allamigeon, Ricardo D. Katz,
   Pierre-Yves Strub, "Formalizing the Face Lattice of Polyhedra", arXiv:2104.15021,
   https://arxiv.org/abs/2104.15021, DOI: https://doi.org/10.46298/lmcs-18(2:10)2022. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Atoms
public import Papers.arxiv_2104_15021.Faces
public import Papers.arxiv_2104_15021.Operations

/-!
# Face Lattice Structure, Vertices, Minkowski's Theorem, and Atomicity

This module formalizes the finite lattice structure on `faceSet P`, sublattice embeddings,
extreme-point and vertex characterizations, Minkowski's vertex-hull theorem (`conv_vertex_set`),
the face set of a segment (`face_set_segm`), and atomicity of the face lattice of a bounded
polyhedron from Sections 4, 4.2, and 4.3 of Allamigeon, Katz, and Strub (*Formalizing the Face
Lattice of Polyhedra*, `arXiv:2104.15021`, `journalR.tex` lines 555–566, 739–765, 780–785),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.FaceLattice`: subtype `{F // F ∈ faceSet P}` with `Fintype`,
  `CompleteLattice` (`Lattice`, `BoundedOrder`), and `faceSublatticeOrderIso`
- `Papers.arxiv_2104_15021.isExtreme_of_mem_faceSet`, `vertexSet`, `in_vertex_setP`,
  `coe_vertexSet_eq_extremePoints`: extreme-set property and vertex set of a polyhedron
- `Papers.arxiv_2104_15021.conv_vertex_set`, `face_set_segm`: Minkowski's theorem for bounded
  polyhedra and explicit four-element face set of a segment
- `Papers.arxiv_2104_15021.isAtom_faceLattice_iff`, `atomisticP`, `face_atomistic`,
  `isAtomistic_faceLattice`: atoms and atomicity of `FaceLattice P` for bounded polyhedra

## Source correspondence

- `journalR.tex` lines 555–566 (Section 4: finite lattice structure on `face_set P`)
- `journalR.tex` lines 741–755 (`in_vertex_setP`, `conv_vertex_set`)
- `journalR.tex` lines 756–765 (`atomisticP`, `face_atomistic`)
- `journalR.tex` lines 780–785 (`face_set_segm`, sublattice embedding of `face_set F`)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Section 4: Finite `FaceLattice` Carrier, Lattice Operations, and Sublattice Embedding -/

section FaceLatticeOrder

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Classical decidability of point membership in `Polyhedron R n`. -/
noncomputable instance instDecidableMemPolyhedron (x : Fin n → R) (P : Polyhedron R n) :
    Decidable (x ∈ P) :=
  Classical.propDecidable _

/-- The finite face lattice `FaceLattice P` of a polyhedron `P`, realized as the subtype of
faces `F ∈ faceSet P` ordered by polyhedron inclusion. -/
abbrev FaceLattice (P : Polyhedron R n) :=
  { F : Polyhedron R n // F ∈ faceSet P }

noncomputable instance instFintypeFaceLattice (P : Polyhedron R n) : Fintype (FaceLattice P) :=
  Fintype.subtype (faceSet P) fun _ ↦ Iff.rfl

private lemma finset_inf'_mem_faceSet {P : Polyhedron R n} {S : Finset (Polyhedron R n)}
    (hne : S.Nonempty) (hS : ∀ F ∈ S, F ∈ faceSet P) :
    S.inf' hne id ∈ faceSet P :=
  Finset.inf'_induction hne id (fun _ h1 _ h2 ↦ face_set_polyI h1 h2) hS

omit [IsStrictOrderedRing R] in
private lemma mem_finset_inf'_polyhedron {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → Polyhedron R n} {x : Fin n → R} :
    x ∈ s.inf' hs f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s hmem hs' ih =>
    rw [Finset.inf'_cons hs', mem_inf_polyhedron, ih]
    simp

/-- Complete lattice structure on `FaceLattice P` (`journalR.tex` line 565). -/
noncomputable instance instCompleteLatticeFaceLattice (P : Polyhedron R n) :
    CompleteLattice (FaceLattice P) where
  inf Q Q' := ⟨Q.1 ⊓ Q'.1, face_set_polyI Q.2 Q'.2⟩
  inf_le_left _ _ := @inf_le_left (Polyhedron R n) _ _ _
  inf_le_right _ _ := @inf_le_right (Polyhedron R n) _ _ _
  le_inf _ _ _ h1 h2 := @le_inf (Polyhedron R n) _ _ _ _ h1 h2
  sup Q Q' :=
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ Q.1 ≤ F ∧ Q'.1 ≤ F
    have hP : P ∈ S :=
      Finset.mem_filter.mpr ⟨self_mem_faceSet P, le_of_mem_faceSet Q.2, le_of_mem_faceSet Q'.2⟩
    ⟨S.inf' ⟨P, hP⟩ id, Finset.inf'_induction ⟨P, hP⟩ id
      (fun _ h1 _ h2 ↦ face_set_polyI h1 h2)
      fun _ hF ↦ (Finset.mem_filter.mp hF).1⟩
  le_sup_left Q Q' := by
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ Q.1 ≤ F ∧ Q'.1 ≤ F
    have hP : P ∈ S :=
      Finset.mem_filter.mpr ⟨self_mem_faceSet P, le_of_mem_faceSet Q.2, le_of_mem_faceSet Q'.2⟩
    exact Finset.le_inf' ⟨P, hP⟩ id fun _ hF ↦ (Finset.mem_filter.mp hF).2.1
  le_sup_right Q Q' := by
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ Q.1 ≤ F ∧ Q'.1 ≤ F
    have hP : P ∈ S :=
      Finset.mem_filter.mpr ⟨self_mem_faceSet P, le_of_mem_faceSet Q.2, le_of_mem_faceSet Q'.2⟩
    exact Finset.le_inf' ⟨P, hP⟩ id fun _ hF ↦ (Finset.mem_filter.mp hF).2.2
  sup_le Q Q' F h1 h2 := by
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun G ↦ Q.1 ≤ G ∧ Q'.1 ≤ G
    have hP : P ∈ S :=
      Finset.mem_filter.mpr ⟨self_mem_faceSet P, le_of_mem_faceSet Q.2, le_of_mem_faceSet Q'.2⟩
    have hFS : F.1 ∈ S := Finset.mem_filter.mpr ⟨F.2, h1, h2⟩
    exact (Finset.inf'_le (s := S) id hFS).trans_eq' rfl
  top := ⟨P, self_mem_faceSet P⟩
  le_top Q := le_of_mem_faceSet Q.2
  bot := ⟨⊥, bot_mem_faceSet P⟩
  bot_le _ := @bot_le (Polyhedron R n) _ _ _
  sSup s :=
    let _ := Classical.propDecidable
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ ∀ Q ∈ s, Q.1 ≤ F
    have hP : P ∈ S :=
      Finset.mem_filter.mpr ⟨self_mem_faceSet P, fun Q _ ↦ le_of_mem_faceSet Q.2⟩
    ⟨S.inf' ⟨P, hP⟩ id, Finset.inf'_induction ⟨P, hP⟩ id
      (fun _ h1 _ h2 ↦ face_set_polyI h1 h2)
      fun _ hF ↦ (Finset.mem_filter.mp hF).1⟩
  sInf s :=
    let _ := Classical.propDecidable
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ ∀ Q ∈ s, F ≤ Q.1
    let U : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ ∀ G ∈ S, G ≤ F
    have hP : P ∈ U := Finset.mem_filter.mpr
      ⟨self_mem_faceSet P, fun _ hG ↦ le_of_mem_faceSet (Finset.mem_filter.mp hG).1⟩
    ⟨U.inf' ⟨P, hP⟩ id, Finset.inf'_induction ⟨P, hP⟩ id
      (fun _ h1 _ h2 ↦ face_set_polyI h1 h2)
      fun _ hF ↦ (Finset.mem_filter.mp hF).1⟩
  isLUB_sSup s := by
    let _ := Classical.propDecidable
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ ∀ Q ∈ s, Q.1 ≤ F
    have hP : P ∈ S :=
      Finset.mem_filter.mpr ⟨self_mem_faceSet P, fun Q _ ↦ le_of_mem_faceSet Q.2⟩
    refine ⟨fun Q hQ ↦ ?_, fun F hF ↦ ?_⟩
    · exact Finset.le_inf' ⟨P, hP⟩ id fun _ hG ↦ (Finset.mem_filter.mp hG).2 Q hQ
    · have hFS : F.1 ∈ S := Finset.mem_filter.mpr ⟨F.2, fun Q hQ ↦ hF hQ⟩
      exact (Finset.inf'_le (s := S) id hFS).trans_eq' rfl
  isGLB_sInf s := by
    let _ := Classical.propDecidable
    let S : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ ∀ Q ∈ s, F ≤ Q.1
    let U : Finset (Polyhedron R n) := (faceSet P).filter fun F ↦ ∀ G ∈ S, G ≤ F
    have hP : P ∈ U := Finset.mem_filter.mpr
      ⟨self_mem_faceSet P, fun _ hG ↦ le_of_mem_faceSet (Finset.mem_filter.mp hG).1⟩
    refine ⟨fun Q hQ ↦ ?_, fun F hF ↦ ?_⟩
    · have hQU : Q.1 ∈ U :=
        Finset.mem_filter.mpr ⟨Q.2, fun _ hG ↦ (Finset.mem_filter.mp hG).2 Q hQ⟩
      exact (Finset.inf'_le (s := U) id hQU).trans_eq' rfl
    · exact Finset.le_inf' ⟨P, hP⟩ id fun _ hU ↦
        (Finset.mem_filter.mp hU).2 F.1 (Finset.mem_filter.mpr ⟨F.2, fun Q hQ ↦ hF hQ⟩)

@[simp]
theorem coe_bot_faceLattice (P : Polyhedron R n) :
    ((⊥ : FaceLattice P) : Polyhedron R n) = ⊥ :=
  rfl

@[simp]
theorem coe_top_faceLattice (P : Polyhedron R n) :
    ((⊤ : FaceLattice P) : Polyhedron R n) = P :=
  rfl

@[simp]
theorem coe_inf_faceLattice {P : Polyhedron R n} (Q Q' : FaceLattice P) :
    ((Q ⊓ Q' : FaceLattice P) : Polyhedron R n) = Q.1 ⊓ Q'.1 :=
  rfl

theorem le_faceLattice_iff {P : Polyhedron R n} {Q Q' : FaceLattice P} :
    Q ≤ Q' ↔ Q.1 ≤ Q'.1 :=
  Iff.rfl

theorem lt_faceLattice_iff {P : Polyhedron R n} {Q Q' : FaceLattice P} :
    Q < Q' ↔ Q.1 < Q'.1 :=
  Iff.rfl

theorem coe_sup_le_iff {P : Polyhedron R n} (Q Q' F : FaceLattice P) :
    Q ⊔ Q' ≤ F ↔ Q ≤ F ∧ Q' ≤ F :=
  sup_le_iff

theorem le_coe_sup_left {P : Polyhedron R n} (Q Q' : FaceLattice P) :
    Q.1 ≤ (Q ⊔ Q').1 :=
  le_faceLattice_iff.mp le_sup_left

theorem le_coe_sup_right {P : Polyhedron R n} (Q Q' : FaceLattice P) :
    Q'.1 ≤ (Q ⊔ Q').1 :=
  le_faceLattice_iff.mp le_sup_right

theorem coe_finset_sup_faceLattice_le_iff {ι : Type*} {P : Polyhedron R n} (S : Finset ι)
    (f : ι → FaceLattice P) (F : FaceLattice P) :
    (S.sup f).1 ≤ F.1 ↔ ∀ i ∈ S, (f i).1 ≤ F.1 :=
  (le_faceLattice_iff (Q := S.sup f) (Q' := F)).symm.trans
    (Finset.sup_le_iff.trans (forall₂_congr fun _ _ ↦ le_faceLattice_iff))

/-- Order isomorphism between `FaceLattice F` and the principal ideal `Set.Iic ⟨F, hF⟩` in
`FaceLattice P` (`journalR.tex` line 785). -/
noncomputable def faceSublatticeOrderIso {P F : Polyhedron R n} (hF : F ∈ faceSet P) :
    FaceLattice F ≃o Set.Iic (⟨F, hF⟩ : FaceLattice P) where
  toFun Q := ⟨⟨Q.1, faceSet_trans hF Q.2⟩, le_of_mem_faceSet Q.2⟩
  invFun Q := ⟨Q.1.1, face_set_of_face hF Q.1.2 Q.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := Iff.rfl

end FaceLatticeOrder

/-! ### Section 4.2: Extreme Subsets, `vertexSet`, and `Set.extremePoints` Bridge -/

section Vertices

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma pt_injective {x y : Fin n → R} (h : pt x = pt y) : x = y :=
  mem_pt_iff.mp (h ▸ mem_pt_iff.mpr rfl)

/-- Every face `F ∈ faceSet P` is an extreme subset of `P` in the sense of Mathlib's `IsExtreme`.
-/
theorem isExtreme_of_mem_faceSet {P F : Polyhedron R n} (hF : F ∈ faceSet P) :
    IsExtreme R (P : Set (Fin n → R)) (F : Set (Fin n → R)) := by
  refine ⟨le_of_mem_faceSet hF, fun x hxP y hyP z hzF ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := face_argmin hF (Polyhedron.ne_bot_iff_nonempty.mpr ⟨z, hzF⟩)
  rw [SetLike.mem_coe, mem_argmin_iff] at hzF ⊢
  refine ⟨hxP, fun w hwP ↦ ?_⟩
  have hcz_x : c ⬝ᵥ z ≤ c ⬝ᵥ x := hzF.2 x hxP
  have hcz_y : c ⬝ᵥ z ≤ c ⬝ᵥ y := hzF.2 y hyP
  have hcdot : c ⬝ᵥ z = a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y) := by
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have ha0 : 0 ≤ a * (c ⬝ᵥ x - c ⬝ᵥ z) := mul_nonneg ha.le (sub_nonneg.mpr hcz_x)
  have hb0 : 0 ≤ b * (c ⬝ᵥ y - c ⬝ᵥ z) := mul_nonneg hb.le (sub_nonneg.mpr hcz_y)
  have hsum0 : a * (c ⬝ᵥ x - c ⬝ᵥ z) + b * (c ⬝ᵥ y - c ⬝ᵥ z) = 0 := by
    have : (a + b) * (c ⬝ᵥ z) = c ⬝ᵥ z := by rw [hab, one_mul]
    linarith
  have hcx : c ⬝ᵥ x = c ⬝ᵥ z :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')
  exact hcx.le.trans (hzF.2 w hwP)

/-- Finite set `vertexSet P` of vertices of a polyhedron `P`, collecting all points `x` whose
singleton polyhedron `pt x` belongs to `faceSet P`. -/
noncomputable def vertexSet (P : Polyhedron R n) : Finset (Fin n → R) :=
  let _ := Classical.decPred fun F : Polyhedron R n ↦ ∃ x, F = pt x
  (faceSet P).biUnion fun F ↦
    if h : ∃ x : Fin n → R, F = pt x then {h.choose} else ∅

/-- Defining formula for `vertexSet`. -/
theorem vertexSet_def (P : Polyhedron R n) :
    vertexSet P =
      let _ := Classical.decPred fun F : Polyhedron R n ↦ ∃ x, F = pt x
      (faceSet P).biUnion fun F ↦
        if h : ∃ x : Fin n → R, F = pt x then {h.choose} else ∅ := by
  rfl

/-- Characteristic property of the vertex set (`in_vertex_setP`): `x ∈ vertexSet P` if and only
if the singleton polyhedron `pt x` is a face of `P`. -/
@[simp, grind =]
theorem in_vertex_setP (P : Polyhedron R n) (x : Fin n → R) :
    x ∈ vertexSet P ↔ pt x ∈ faceSet P := by
  classical
  rw [vertexSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨F, hF, hx⟩
    split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx
      rwa [hx, ← h.choose_spec]
    · simp at hx
  · intro hpt
    have h : ∃ y : Fin n → R, pt x = pt y := ⟨x, rfl⟩
    refine ⟨pt x, hpt, ?_⟩
    rw [dite_eq_iff.mpr (Or.inl ⟨h, rfl⟩), Finset.mem_singleton]
    exact pt_injective h.choose_spec

/-- Every vertex of `P` belongs to `P`. -/
theorem mem_of_mem_vertexSet {P : Polyhedron R n} {x : Fin n → R} (hx : x ∈ vertexSet P) :
    x ∈ P :=
  (le_of_mem_faceSet ((in_vertex_setP P x).mp hx)) (mem_pt_iff.mpr rfl)

/-- As a set, `vertexSet P` is contained in `P`. -/
theorem vertexSet_subset_coe (P : Polyhedron R n) :
    (vertexSet P : Set (Fin n → R)) ⊆ (P : Set (Fin n → R)) :=
  fun _ hx ↦ mem_of_mem_vertexSet (P := P) hx

/-- The empty polyhedron has no vertices. -/
@[simp]
theorem vertexSet_bot : vertexSet (⊥ : Polyhedron R n) = ∅ := by
  ext x
  simp only [in_vertex_setP, mem_faceSet_iff, isFace_iff, isFaceSet_iff, coe_bot_polyhedron,
    coe_pt, Set.singleton_ne_empty, false_or, Finset.notMem_empty, iff_false]
  rintro ⟨c, hc⟩
  have hx : x ∈ ({x} : Set (Fin n → R)) := rfl
  rw [hc] at hx
  exact hx.1

/-- The singleton polyhedron `pt x` has `{x}` as its vertex set. -/
@[simp]
theorem vertexSet_pt (x : Fin n → R) : vertexSet (pt x) = {x} := by
  ext y
  rw [in_vertex_setP, Finset.mem_singleton]
  exact ⟨fun h ↦ mem_pt_iff.mp ((le_of_mem_faceSet h) (mem_pt_iff.mpr rfl)),
    fun h ↦ h ▸ self_mem_faceSet (pt x)⟩

/-- Vertices of a face `F ∈ faceSet P` are exactly the vertices of `P` lying in `F`. -/
theorem vertexSet_of_mem_faceSet {P F : Polyhedron R n} (hF : F ∈ faceSet P) :
    vertexSet F = (vertexSet P).filter (· ∈ F) := by
  ext x
  rw [Finset.mem_filter, in_vertex_setP, in_vertex_setP]
  refine ⟨fun hxF ↦ ⟨faceSet_trans hF hxF, (le_of_mem_faceSet hxF) (mem_pt_iff.mpr rfl)⟩,
    fun ⟨hxP, hxF⟩ ↦ face_set_of_face hF hxP fun y hy ↦ (mem_pt_iff.mp hy).symm ▸ hxF⟩

/-- Every vertex of a face `F ∈ faceSet P` is a vertex of `P`. -/
theorem vertexSet_subset_of_mem_faceSet {P F : Polyhedron R n} (hF : F ∈ faceSet P) :
    vertexSet F ⊆ vertexSet P := by
  rw [vertexSet_of_mem_faceSet hF]
  exact Finset.filter_subset _ _

/-- **Extreme-point characterization of vertices**: `vertexSet P` coincides as a set with
Mathlib's `(P : Set (Fin n → R)).extremePoints R`. -/
theorem coe_vertexSet_eq_extremePoints (P : Polyhedron R n) :
    (vertexSet P : Set (Fin n → R)) = (P : Set (Fin n → R)).extremePoints R := by
  classical
  ext x
  rw [Finset.mem_coe, in_vertex_setP, ← isExtreme_singleton]
  constructor
  · intro hpt
    simpa only [coe_pt] using isExtreme_of_mem_faceSet hpt
  · intro hext
    have hxP : x ∈ P := hext.subset rfl
    obtain ⟨base, rfl⟩ := exists_finset_polyOfBase P
    let I := base.filter fun e ↦ e.1 ⬝ᵥ x = e.2
    let F := polyOfBaseEq base I
    have hF : F ∈ faceSet (polyOfBase base) := by
      let P0 : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
      let F0 : PolyBase base := ⟨F, hasBase_polyOfBaseEq (Finset.filter_subset _ _)⟩
      exact mem_faceSet_iff.mpr (mem_pbFaceSet_iff_isFace.mp
        ((mem_pbFaceSet_iff (P := P0) (Q := F0)).mpr (polyOfBaseEq_le_polyOfBase base I)))
    have hxF : x ∈ F := mem_polyOfBaseEq_iff.mpr
      ⟨mem_polyOfBase_iff.mp hxP, fun _ he ↦ (Finset.mem_filter.mp he).2⟩
    suffices hFpt : F = pt x by rwa [← hFpt]
    apply SetLike.coe_injective
    rw [coe_pt, Set.eq_singleton_iff_unique_mem]
    refine ⟨hxF, fun y hyF ↦ ?_⟩
    by_contra hyx
    let d := y - x
    have hyF' := mem_polyOfBaseEq_iff.mp hyF
    let S := insert (1 : R)
      ((base \ I).image fun e ↦ (e.1 ⬝ᵥ x - e.2) / (|e.1 ⬝ᵥ d| + 1))
    let t := S.min' (Finset.insert_nonempty _ _)
    have ht_pos : 0 < t := by
      rw [Finset.lt_min'_iff]
      rintro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zero_lt_one
      · obtain ⟨e, heB', rfl⟩ := Finset.mem_image.mp hr'
        obtain ⟨hebase, henotI⟩ := Finset.mem_sdiff.mp heB'
        have hx_gt : e.2 < e.1 ⬝ᵥ x := lt_of_le_of_ne
          (mem_polyOfBase_iff.mp hxP e hebase)
          fun h ↦ henotI (Finset.mem_filter.mpr ⟨hebase, h.symm⟩)
        exact div_pos (sub_pos.mpr hx_gt) (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
    have hmem_pm : ∀ s : R, |s| ≤ t → x + s • d ∈ polyOfBase base := by
      intro s hs
      rw [mem_polyOfBase_iff]
      intro e hebase
      by_cases heI : e ∈ I
      · have hxe := (Finset.mem_filter.mp heI).2
        have hxd : e.1 ⬝ᵥ d = 0 := by simp [d, dotProduct_sub, hxe, hyF'.2 e heI]
        simp [dotProduct_add, dotProduct_smul, hxd, hxe]
      · have heB' := Finset.mem_sdiff.mpr ⟨hebase, heI⟩
        have ht_le : t ≤ (e.1 ⬝ᵥ x - e.2) / (|e.1 ⬝ᵥ d| + 1) :=
          Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ heB'))
        have hmul_le : |s| * |e.1 ⬝ᵥ d| ≤ e.1 ⬝ᵥ x - e.2 :=
          (mul_le_mul hs (le_add_of_nonneg_right zero_le_one) (abs_nonneg _) ht_pos.le).trans
            ((le_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)).mp ht_le)
        have habs : -(s * (e.1 ⬝ᵥ d)) ≤ |s| * |e.1 ⬝ᵥ d| :=
          (neg_le_abs _).trans (abs_mul s (e.1 ⬝ᵥ d)).le
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    have hx_open : x ∈ openSegment R (x + t • d) (x + (-t) • d) := by
      refine ⟨(1 / 2 : R), (1 / 2 : R), by positivity, by positivity, by norm_num, ?_⟩
      simp only [smul_add, smul_smul]
      module
    have hxt : x + t • d = x :=
      hext.mem_extremePoints.2 (hmem_pm t (abs_of_pos ht_pos).le)
        (hmem_pm (-t) (by rw [abs_neg, abs_of_pos ht_pos])) hx_open
    have htd : t • d = 0 := add_left_cancel (a := x) (by simpa using hxt)
    exact hyx (sub_eq_zero.mp ((smul_eq_zero.mp htd).resolve_left ht_pos.ne'))

end Vertices

/-! ### Section 4.2 & 4.3: Minkowski's Theorem, Segments, and Atomicity -/

section MinkowskiAndAtoms

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma conv_vertexSet_le (P : Polyhedron R n) : conv (vertexSet P) ≤ P :=
  conv_le_iff.mpr fun _ hv ↦ mem_of_mem_vertexSet hv

private lemma exists_mem_eq_inf' {ι α : Type*} [LinearOrder α] {s : Finset ι} (hs : s.Nonempty)
    (f : ι → α) : ∃ i ∈ s, s.inf' hs f = f i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, rfl⟩
  | cons a s _ hs' ih =>
    obtain ⟨i, hi, his⟩ := ih
    rw [Finset.inf'_cons hs']
    rcases le_total (f a) (s.inf' hs' f) with h | h
    · exact ⟨a, Finset.mem_cons_self a s, inf_eq_left.mpr h⟩
    · exact ⟨i, Finset.mem_cons.mpr (Or.inr hi), (inf_eq_right.mpr h).trans his⟩

private lemma ray_hit_proper_face {base : Finset (LRel R n)}
    (hbd : IsBoundedPoly (polyOfBase base)) {x u : Fin n → R} (hx : x ∈ polyOfBase base)
    (hu0 : u ≠ 0) (hact : ∀ e ∈ base, e.1 ⬝ᵥ x = e.2 → e.1 ⬝ᵥ u = 0) :
    ∃ t : R, 0 < t ∧ x + t • u ∈ polyOfBase base ∧
      ∃ e ∈ base, e.1 ⬝ᵥ (x + t • u) = e.2 ∧ e.1 ⬝ᵥ u < 0 := by
  classical
  let Bneg := base.filter fun e ↦ e.1 ⬝ᵥ u < 0
  have hBneg : Bneg.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hdir : ∀ e ∈ base, 0 ≤ e.1 ⬝ᵥ u := fun e he ↦ by
      by_contra hlt
      rw [not_le] at hlt
      have : e ∈ Bneg := Finset.mem_filter.mpr ⟨he, hlt⟩
      rw [hEmpty] at this
      exact Finset.notMem_empty e this
    have hray : ∀ t : R, 0 ≤ t → x + t • u ∈ polyOfBase base := fun t ht ↦
      mem_polyOfBase_iff.mpr fun e he ↦ by
        have h1 := mem_polyOfBase_iff.mp hx e he
        have h2 := mul_nonneg ht (hdir e he)
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    obtain ⟨M, hM⟩ := isBoundedPoly_iff.mp hbd
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    have hi_abs : 0 < |u i| := abs_pos.mpr hi
    let t : R := (|M| + |x i| + 1) / |u i|
    have ht : 0 ≤ t := div_nonneg (by positivity) hi_abs.le
    have hbd_i := hM (x + t • u) (hray t ht) i
    have htri : |t * u i| ≤ |(x + t • u) i| + |x i| := by
      have := abs_add_le ((x + t • u) i) (-x i)
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_neg] using this
    rw [abs_mul, abs_of_nonneg ht, div_mul_cancel₀ _ hi_abs.ne'] at htri
    linarith [le_abs_self M]
  let f : LRel R n → R := fun e ↦ (e.1 ⬝ᵥ x - e.2) / (-(e.1 ⬝ᵥ u))
  let t : R := Bneg.inf' hBneg f
  obtain ⟨e, he, hteq⟩ := exists_mem_eq_inf' hBneg f
  obtain ⟨hebase, heu⟩ := Finset.mem_filter.mp he
  have ht_pos : 0 < t := by
    rw [Finset.lt_inf'_iff]
    intro d hd
    obtain ⟨hdbase, hdu⟩ := Finset.mem_filter.mp hd
    have hxgt : d.2 < d.1 ⬝ᵥ x := lt_of_le_of_ne
      (mem_polyOfBase_iff.mp hx d hdbase) fun h ↦ hdu.ne (hact d hdbase h.symm)
    exact div_pos (sub_pos.mpr hxgt) (neg_pos.mpr hdu)
  refine ⟨t, ht_pos, mem_polyOfBase_iff.mpr fun d hdbase ↦ ?_, e, hebase, ?_, heu⟩
  · by_cases hdu : d.1 ⬝ᵥ u < 0
    · have hle : t ≤ f d := Finset.inf'_le f (Finset.mem_filter.mpr ⟨hdbase, hdu⟩)
      have hmul := (le_div_iff₀ (neg_pos.mpr hdu)).mp hle
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    · rw [not_lt] at hdu
      have h1 := mem_polyOfBase_iff.mp hx d hdbase
      have h2 := mul_nonneg ht_pos.le hdu
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
  · have hcalc : t * (-(e.1 ⬝ᵥ u)) = e.1 ⬝ᵥ x - e.2 := by
      change Bneg.inf' hBneg f * (-(e.1 ⬝ᵥ u)) = e.1 ⬝ᵥ x - e.2
      rw [hteq]
      exact div_mul_cancel₀ _ (neg_pos.mpr heu).ne'
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith

private lemma minkowski_aux :
    ∀ k : ℕ, ∀ P : Polyhedron R n, (faceSet P).card ≤ k → IsBoundedPoly P →
      P ≤ conv (vertexSet P) := by
  classical
  intro k
  induction k with
  | zero =>
    intro P hk _
    have hcard : 0 < (faceSet P).card := Finset.card_pos.mpr ⟨P, self_mem_faceSet P⟩
    omega
  | succ k ih =>
    intro P hk hP x hxP
    let S := (faceSet P).filter fun Q ↦ x ∈ Q
    have hPS : P ∈ S := Finset.mem_filter.mpr ⟨self_mem_faceSet P, hxP⟩
    let F := S.inf' ⟨P, hPS⟩ id
    have hF_mem : F ∈ faceSet P :=
      finset_inf'_mem_faceSet ⟨P, hPS⟩ fun _ hQ ↦ (Finset.mem_filter.mp hQ).1
    have hxF : x ∈ F := (mem_finset_inf'_polyhedron ⟨P, hPS⟩).mpr
      fun _ hQ ↦ (Finset.mem_filter.mp hQ).2
    have hcard_lt : ∀ {Q : Polyhedron R n}, Q ∈ faceSet P → Q < P → (faceSet Q).card ≤ k := by
      intro Q hQ hQlt
      have hsub : faceSet Q ⊂ faceSet P := (Finset.ssubset_iff_of_subset
        fun _ hG ↦ faceSet_trans hQ hG).mpr ⟨P, self_mem_faceSet P,
          fun hmem ↦ hQlt.not_ge (le_of_mem_faceSet hmem)⟩
      have := Finset.card_lt_card hsub
      omega
    have to_conv_of_proper : ∀ {Q : Polyhedron R n} {z : Fin n → R},
        Q ∈ faceSet P → Q < P → z ∈ Q → z ∈ conv (vertexSet P) := fun hQ hQlt hzQ ↦
      conv_le_iff.mpr (fun _ hv ↦ mem_conv_of_mem (vertexSet_subset_of_mem_faceSet hQ hv))
        (ih _ (hcard_lt hQ hQlt) (hP.mono (le_of_mem_faceSet hQ)) hzQ)
    by_cases hFP : F = P
    · by_cases hPpt : P = pt x
      · rw [hPpt, vertexSet_pt, conv_singleton]
        exact mem_pt_iff.mpr rfl
      · have hex_y : ∃ y ∈ P, y ≠ x := by
          by_contra hno
          push Not at hno
          exact hPpt (SetLike.coe_injective (coe_pt x ▸ Set.eq_singleton_iff_unique_mem.mpr
            ⟨hxP, hno⟩))
        obtain ⟨y, hyP, hyx⟩ := hex_y
        let d := y - x
        have hd0 : d ≠ 0 := sub_ne_zero.mpr hyx
        obtain ⟨base, rfl⟩ := exists_finset_polyOfBase P
        have hact : ∀ e ∈ base, e.1 ⬝ᵥ x = e.2 → e.1 ⬝ᵥ d = 0 := by
          intro e hebase hxe
          have harg_mem : argmin (polyOfBase base) e.1 ∈ S :=
            Finset.mem_filter.mpr ⟨argmin_mem_faceSet _ _, mem_argmin_iff.mpr ⟨hxP, fun z hz ↦
              hxe.symm ▸ mem_polyOfBase_iff.mp hz e hebase⟩⟩
          have hle_arg : polyOfBase base ≤ argmin (polyOfBase base) e.1 :=
            hFP.symm.trans_le (Finset.inf'_le id harg_mem)
          have hye := (mem_argmin_iff.mp (hle_arg hyP)).2 x hxP
          have heq : e.1 ⬝ᵥ y = e.2 :=
            le_antisymm (hxe ▸ hye) (mem_polyOfBase_iff.mp hyP e hebase)
          simp [d, dotProduct_sub, hxe, heq]
        have hact_neg : ∀ e ∈ base, e.1 ⬝ᵥ x = e.2 → e.1 ⬝ᵥ (-d) = 0 := fun e he hxe ↦ by
          rw [dotProduct_neg, hact e he hxe, neg_zero]
        obtain ⟨tPlus, htp, hzPlusP, ePlus, hePlus, hzPlus_eq, hePlus_lt⟩ :=
          ray_hit_proper_face hP hxP hd0 hact
        obtain ⟨tMinus, htm, hzMinusP, eMinus, heMinus, hzMinus_eq, heMinus_lt⟩ :=
          ray_hit_proper_face hP hxP (neg_ne_zero.mpr hd0) hact_neg
        have hit_conv : ∀ {t : R} {u : Fin n → R} {e : LRel R n},
            x + t • u ∈ polyOfBase base → e ∈ base → e.1 ⬝ᵥ (x + t • u) = e.2 → e.1 ⬝ᵥ u < 0 →
            (∀ d ∈ base, d.1 ⬝ᵥ x = d.2 → d.1 ⬝ᵥ u = 0) →
            x + t • u ∈ conv (vertexSet (polyOfBase base)) := by
          intro t u e hzP hebase hz_eq heu hu_act
          let Q := argmin (polyOfBase base) e.1
          have hQmem : Q ∈ faceSet (polyOfBase base) := argmin_mem_faceSet _ _
          have hzQ : x + t • u ∈ Q := mem_argmin_iff.mpr ⟨hzP, fun w hw ↦
            hz_eq.symm ▸ mem_polyOfBase_iff.mp hw e hebase⟩
          have hQlt : Q < polyOfBase base := by
            refine lt_of_le_of_ne (argmin_le _ _) fun heq ↦ ?_
            have hle := (mem_argmin_iff.mp (heq.symm ▸ hxP)).2 (x + t • u) hzP
            rw [hz_eq] at hle
            exact heu.ne (hu_act e hebase (le_antisymm hle (mem_polyOfBase_iff.mp hxP e hebase)))
          exact to_conv_of_proper hQmem hQlt hzQ
        have hzPlus_conv := hit_conv hzPlusP hePlus hzPlus_eq hePlus_lt hact
        have hzMinus_conv := hit_conv hzMinusP heMinus hzMinus_eq heMinus_lt hact_neg
        have hdenom_pos : 0 < tPlus + tMinus := add_pos htp htm
        let a := tMinus / (tPlus + tMinus)
        let b := tPlus / (tPlus + tMinus)
        have ha : 0 ≤ a := div_nonneg htm.le hdenom_pos.le
        have hb : 0 ≤ b := div_nonneg htp.le hdenom_pos.le
        have hab : a + b = 1 := by
          dsimp [a, b]
          rw [← add_div, add_comm tMinus tPlus, div_self hdenom_pos.ne']
        have hx_comb : a • (x + tPlus • d) + b • (x + tMinus • (-d)) = x := by
          have hc2 : a * tPlus - b * tMinus = 0 := by
            dsimp [a, b]
            field_simp [hdenom_pos.ne']
            ring
          calc
            a • (x + tPlus • d) + b • (x + tMinus • (-d)) =
                (a + b) • x + (a * tPlus - b * tMinus) • d := by
              simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg]
              rw [add_smul, add_smul, neg_smul]
              abel
            _ = x := by rw [hab, one_smul, hc2, zero_smul, add_zero]
        rw [← hx_comb]
        exact (conv (vertexSet (polyOfBase base))).convex hzPlus_conv hzMinus_conv ha hb hab
    · exact to_conv_of_proper hF_mem (lt_of_le_of_ne (le_of_mem_faceSet hF_mem) hFP) hxF

/-- **Minkowski's Theorem** (`conv_vertex_set`): every bounded polyhedron is the convex hull of
its finite vertex set. -/
theorem conv_vertex_set {P : Polyhedron R n} (hP : IsBoundedPoly P) :
    P = conv (vertexSet P) :=
  le_antisymm (minkowski_aux (faceSet P).card P le_rfl hP) (conv_vertexSet_le P)

/-- Every nonempty bounded polyhedron has at least one vertex. -/
theorem vertexSet_nonempty_of_isBounded {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (hne : P ≠ ⊥) : (vertexSet P).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  apply hne
  rw [conv_vertex_set hP, hEmpty, conv_empty]

/-- Every vertex of `conv V` belongs to `V`. -/
theorem vertexSet_conv_subset (V : Finset (Fin n → R)) :
    vertexSet (conv V) ⊆ V := by
  intro v hv
  have hv' : v ∈ (conv V : Set (Fin n → R)).extremePoints R := by
    rw [← coe_vertexSet_eq_extremePoints]
    exact hv
  rw [coe_conv] at hv'
  exact extremePoints_convexHull_subset hv'

private lemma left_mem_extremePoints_segment (x y : Fin n → R) :
    x ∈ (segment R x y).extremePoints R := by
  refine mem_extremePoints.mpr ⟨left_mem_segment R x y, ?_⟩
  rintro u ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ v ⟨s₂, t₂, hs₂, ht₂, hst₂, rfl⟩ ⟨a, b, ha, hb, hab, hx⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨by rw [← add_smul, hst₁, one_smul], by rw [← add_smul, hst₂, one_smul]⟩
  · have h1 : (a * s₁ + b * s₂) • x + (a * t₁ + b * t₂) • y = x := by
      calc
        (a * s₁ + b * s₂) • x + (a * t₁ + b * t₂) • y =
            a • (s₁ • x + t₁ • y) + b • (s₂ • x + t₂ • y) := by
          simp only [smul_add, smul_smul, add_smul]
          abel
        _ = x := hx
    have h2 : a * s₁ + b * s₂ + (a * t₁ + b * t₂) = 1 := by
      calc
        a * s₁ + b * s₂ + (a * t₁ + b * t₂) = a * (s₁ + t₁) + b * (s₂ + t₂) := by ring
        _ = a * 1 + b * 1 := by rw [hst₁, hst₂]
        _ = 1 := by simpa using hab
    have hcomb : (a * t₁ + b * t₂) • (y - x) = 0 := by
      have h3 : (1 : R) - (a * s₁ + b * s₂) = a * t₁ + b * t₂ := by linarith
      calc
        (a * t₁ + b * t₂) • (y - x) = (a * t₁ + b * t₂) • y - (1 - (a * s₁ + b * s₂)) • x := by
          rw [smul_sub, h3]
        _ = ((a * s₁ + b * s₂) • x + (a * t₁ + b * t₂) • y) - x := by
          rw [sub_smul, one_smul]
          abel
        _ = 0 := by rw [h1, sub_self]
    have hzero : a * t₁ + b * t₂ = 0 :=
      (smul_eq_zero.mp hcomb).resolve_right (sub_ne_zero.mpr (Ne.symm hxy))
    have hat1 : 0 ≤ a * t₁ := mul_nonneg ha.le ht₁
    have hbt2 : 0 ≤ b * t₂ := mul_nonneg hb.le ht₂
    have ht1_0 : t₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    have ht2_0 : t₂ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hb.ne'
    have hs1_1 : s₁ = 1 := by linarith
    have hs2_1 : s₂ = 1 := by linarith
    simp [hs1_1, ht1_0, hs2_1, ht2_0]

/-- Explicit characterization of the face set of a line segment `segm x y` (`face_set_segm`,
`journalR.tex` line 781). -/
theorem face_set_segm (x y : Fin n → R) :
    faceSet (segm x y) = {⊥, pt x, pt y, segm x y} := by
  classical
  have hx_mem : pt x ∈ faceSet (segm x y) := by
    rw [← in_vertex_setP, ← Finset.mem_coe, coe_vertexSet_eq_extremePoints, coe_segm]
    exact left_mem_extremePoints_segment x y
  have hy_mem : pt y ∈ faceSet (segm x y) := by
    rw [segm_comm, ← in_vertex_setP, ← Finset.mem_coe, coe_vertexSet_eq_extremePoints, coe_segm]
    exact left_mem_extremePoints_segment y x
  ext F
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hF
    have hV_sub : vertexSet F ⊆ {x, y} :=
      (vertexSet_subset_of_mem_faceSet hF).trans
        (by simpa [segm_def] using vertexSet_conv_subset {x, y})
    have hF_conv : F = conv (vertexSet F) :=
      conv_vertex_set ((compact_segm x y).mono (le_of_mem_faceSet hF))
    by_cases hx : x ∈ vertexSet F <;> by_cases hy : y ∈ vertexSet F
    · have hV : vertexSet F = {x, y} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hz ↦ by simpa using hV_sub hz, by rintro (rfl | rfl) <;> assumption⟩
      right; right; right; rw [hF_conv, hV, segm_def]
    · have hV : vertexSet F = {x} := by
        ext z
        rw [Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hx⟩
        rcases Finset.mem_insert.mp (hV_sub hz) with rfl | hzy
        · rfl
        · exact False.elim (hy (Finset.mem_singleton.mp hzy ▸ hz))
      right; left; rw [hF_conv, hV, conv_singleton]
    · have hV : vertexSet F = {y} := by
        ext z
        rw [Finset.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hy⟩
        rcases Finset.mem_insert.mp (hV_sub hz) with rfl | hzy
        · exact False.elim (hx hz)
        · exact Finset.mem_singleton.mp hzy
      right; right; left; rw [hF_conv, hV, conv_singleton]
    · have hV : vertexSet F = ∅ := by
        ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        rcases Finset.mem_insert.mp (hV_sub hz) with rfl | hzy
        · exact hx hz
        · exact hy (Finset.mem_singleton.mp hzy ▸ hz)
      left; rw [hF_conv, hV, conv_empty]
  · rintro (rfl | rfl | rfl | rfl)
    · exact bot_mem_faceSet _
    · exact hx_mem
    · exact hy_mem
    · exact self_mem_faceSet _

/-- Every vertex `x ∈ vertexSet P` yields an atom `⟨pt x, _⟩` in `FaceLattice P`, for any
(possibly unbounded) polyhedron `P`. -/
theorem isAtom_pt_faceLattice {P : Polyhedron R n} {x : Fin n → R} (hx : x ∈ vertexSet P) :
    IsAtom (⟨pt x, (in_vertex_setP P x).mp hx⟩ : FaceLattice P) := by
  refine ⟨fun hbot ↦ pt_ne_bot x (congrArg Subtype.val hbot), fun B hB ↦ ?_⟩
  apply Subtype.ext
  change B.1 = ⊥
  rw [Polyhedron.eq_bot_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hy_pt : y ∈ pt x := hB.le hy
  rw [mem_pt_iff.mp hy_pt] at hy
  exact hB.not_ge fun z hz ↦ by rwa [mem_pt_iff.mp hz]

/-- Over a bounded polyhedron `P`, the atoms of `FaceLattice P` are precisely the vertex faces
`pt x` (`x ∈ vertexSet P`). -/
theorem isAtom_faceLattice_iff {P : Polyhedron R n} (hP : IsBoundedPoly P) (Q : FaceLattice P) :
    IsAtom Q ↔ ∃ x ∈ vertexSet P, Q.1 = pt x := by
  constructor
  · intro hQ
    have hne : Q.1 ≠ ⊥ := fun hbot ↦ hQ.1 (Subtype.ext hbot)
    obtain ⟨x, hx⟩ := vertexSet_nonempty_of_isBounded (hP.mono (le_of_mem_faceSet Q.2)) hne
    have hxP : x ∈ vertexSet P := vertexSet_subset_of_mem_faceSet Q.2 hx
    let A : FaceLattice P := ⟨pt x, (in_vertex_setP P x).mp hxP⟩
    have hA_ne : A ≠ ⊥ := fun hbot ↦ pt_ne_bot x (congrArg Subtype.val hbot)
    have hAQ : A ≤ Q := fun z hz ↦ (mem_pt_iff.mp hz).symm ▸ mem_of_mem_vertexSet hx
    exact ⟨x, hxP, congrArg Subtype.val ((hQ.le_iff_eq hA_ne).mp hAQ).symm⟩
  · rintro ⟨x, hx, hQx⟩
    rw [show Q = ⟨pt x, (in_vertex_setP P x).mp hx⟩ from Subtype.ext hQx]
    exact isAtom_pt_faceLattice hx

/-- Equivalence between finite atom-join representations and `sSup` of atoms below `Q`
(`atomisticP`, `journalR.tex` line 758). -/
theorem atomisticP {P : Polyhedron R n} (Q : FaceLattice P) :
    (∃ S : Finset (FaceLattice P), (∀ A ∈ S, IsAtom A) ∧ Q = S.sup id) ↔
      Q = sSup {A : FaceLattice P | IsAtom A ∧ A ≤ Q} := by
  classical
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact le_antisymm (Finset.sup_le fun A hA ↦ le_sSup ⟨hS A hA, Finset.le_sup (f := id) hA⟩)
      (sSup_le fun _ hA ↦ hA.2)
  · intro hQ
    let S : Finset (FaceLattice P) := Finset.univ.filter fun A : FaceLattice P ↦ IsAtom A ∧ A ≤ Q
    refine ⟨S, fun _ hA ↦ (Finset.mem_filter.mp hA).2.1, ?_⟩
    rw [hQ]
    exact le_antisymm
      (sSup_le fun A hA ↦ Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩))
      (Finset.sup_le fun _ hA ↦ le_sSup (Finset.mem_filter.mp hA).2)

/-- Every face `Q` of a bounded polyhedron `P` is the join of the finite set of atoms below it
(`face_atomistic`, `journalR.tex` line 761). -/
theorem face_atomistic {P : Polyhedron R n} (hP : IsBoundedPoly P) (Q : FaceLattice P) :
    ∃ S : Finset (FaceLattice P), (∀ A ∈ S, IsAtom A) ∧ Q = S.sup id := by
  classical
  let f : {x // x ∈ vertexSet Q.1} → FaceLattice P :=
    fun x ↦ ⟨pt x.1, faceSet_trans Q.2 ((in_vertex_setP Q.1 x.1).mp x.2)⟩
  let S : Finset (FaceLattice P) := (vertexSet Q.1).attach.image f
  refine ⟨S, ?_, le_antisymm ?_ ?_⟩
  · rintro A hA
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    exact isAtom_pt_faceLattice (vertexSet_subset_of_mem_faceSet Q.2 x.2)
  · rw [le_faceLattice_iff, conv_vertex_set (hP.mono (le_of_mem_faceSet Q.2)), conv_le_iff]
    intro x hx
    have hA : f ⟨x, hx⟩ ∈ S := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    exact (le_faceLattice_iff.mp (Finset.le_sup (f := id) hA)) (mem_pt_iff.mpr rfl)
  · refine Finset.sup_le fun A hA ↦ ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hA
    exact fun z hz ↦ (mem_pt_iff.mp hz).symm ▸ mem_of_mem_vertexSet x.2

/-- The face lattice of any bounded polyhedron is atomistic in the sense of Mathlib's
`IsAtomistic`. -/
theorem isAtomistic_faceLattice {P : Polyhedron R n} (hP : IsBoundedPoly P) :
    IsAtomistic (FaceLattice P) :=
  ⟨fun Q ↦ ⟨{A : FaceLattice P | IsAtom A ∧ A ≤ Q},
    isLUB_iff_sSup_eq.mpr ((atomisticP Q).mp (face_atomistic hP Q)).symm, fun _ h ↦ h.1⟩⟩

/-- Canonical `IsAtomistic` instance on `FaceLattice P.1` for compact polyhedra
`P : CompactPoly R n`. -/
noncomputable instance instIsAtomisticFaceLatticeCompact (P : CompactPoly R n) :
    IsAtomistic (FaceLattice P.1) :=
  isAtomistic_faceLattice P.2

end MinkowskiAndAtoms

end Papers.arxiv_2104_15021


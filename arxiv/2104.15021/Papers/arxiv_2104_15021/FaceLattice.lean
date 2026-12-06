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

public import Papers.arxiv_2104_15021.Dimension
public import Papers.arxiv_2104_15021.Vertices
public import Mathlib.Order.Grade

/-!
# Dimension Monotonicity, Gradedness, Lineality, and Coatomicity of the Face Lattice

Formalizes Sections 4.1 and 4.2 (and coatomicity) of Allamigeon, Katz, and Strub, *Formalizing
the Face Lattice of Polyhedra* (`arXiv:2104.15021`, `journalR.tex` lines 716–767), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.pdim_strictMono_on_faceSet`, `pdim_faceLattice_strictMono`,
  `face_dim1`: strict monotonicity of `pdim` on faces and `1`-dimensional vertex characterization
- `Papers.arxiv_2104_15021.graded_of_ne_bot`: gradedness on nonempty faces
- `Papers.arxiv_2104_15021.slabPoly2`, `slabLine0`, `not_graded_pdim_slab_fin2`,
  `not_graded_pdim`: explicit `2`-dimensional slab counterexample at `Q = ⊥`
- `Papers.arxiv_2104_15021.linealitySpace`, `IsPointed`, `graded_of_isPointed`,
  `graded_of_isBounded`, `gradeMinOrderPointed`: lineality subspace, pointedness, and `pdim`
  grading for pointed and bounded polyhedra
- `Papers.arxiv_2104_15021.faceRank`, `graded_faceRank`, `instGradeMinOrderFaceLattice`:
  universal rank function and canonical `GradeMinOrder ℕ (FaceLattice P)` instance
- `Papers.arxiv_2104_15021.isCoatom_of_isFacet`, `isFacet_of_isCoatom_of_ne_bot`,
  `nonempty_face_eq_inf_facets`, `face_coatomistic`, `isCoatomistic_faceLattice`,
  `instIsCoatomisticFaceLatticeCompact`: coatoms, facet intersections, and coatomicity

## Source correspondence

- `journalR.tex` lines 725–730, 746–748 (`pdim_strictMono_on_faceSet`, `face_dim1`)
- `journalR.tex` lines 732–737 (`Lemma graded`: `graded_of_ne_bot`, `graded_of_isPointed`,
  `graded_of_isBounded`, `graded_faceRank`)
- `journalR.tex` lines 766–767 (`Lemma face_coatomistic`: `face_coatomistic`,
  `isCoatomistic_faceLattice`)

## Formalization Notes

In `journalR.tex` lines 732–735, `Lemma graded` omits `Q ≠ ⊥` (or pointedness). For `slabPoly2` in
`ℝ²`, `⊥` and `slabLine0 = {x | x 0 = 0}` are faces with `pdim ⊥ + 1 = 1 < 2 = pdim slabLine0`,
yet no face lies strictly between them (`not_graded_pdim_slab_fin2`). Gradedness with `pdim` holds
unconditionally when `Q ≠ ⊥` (`graded_of_ne_bot`) and for all pointed/bounded polyhedra
(`graded_of_isPointed`, `graded_of_isBounded`), and universally using `faceRank`
(`graded_faceRank`, `instGradeMinOrderFaceLattice`).
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Section 4.1: Strict Monotonicity of `pdim` and `1`-Dimensional Faces -/

section DimensionStrictMono

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Dimension `pdim` is strictly monotone on comparable faces of a polyhedron `P`. -/
theorem pdim_strictMono_on_faceSet {P Q Q' : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hQ' : Q' ∈ faceSet P) (hlt : Q < Q') : pdim Q < pdim Q' := by
  refine lt_of_le_of_ne (dimS hlt.le) fun heq ↦ hlt.ne ?_
  have hhull : hull Q = hull Q' :=
    eq_of_le_of_adim_eq (hull_mono hlt.le) (by simpa [pdim_def] using heq)
  rw [face_hullI hQ, face_hullI hQ', hhull]

/-- `pdim` is strictly monotone on the face lattice `FaceLattice P`. -/
theorem pdim_faceLattice_strictMono (P : Polyhedron R n) :
    StrictMono (fun Q : FaceLattice P ↦ pdim Q.1) :=
  fun Q Q' hlt ↦ pdim_strictMono_on_faceSet (P := P) Q.2 Q'.2 (lt_faceLattice_iff.mp hlt)

/-- Every `1`-dimensional face of `P` is a vertex singleton `pt x` (`face_dim1`). -/
theorem face_dim1 {P Q : Polyhedron R n} (hQ : Q ∈ faceSet P) (hd : pdim Q = 1) :
    ∃ x ∈ vertexSet P, Q = pt x := by
  obtain ⟨x, hx⟩ := dim1P.mp hd
  exact ⟨x, (in_vertex_setP P x).mpr (hx ▸ hQ), hx⟩

end DimensionStrictMono

/-! ### Section 4.1: Intermediate Facet Property on Nonempty Faces (`Q ≠ ⊥`) -/

section GradedNonempty

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Between any nonempty face `Q` of `P` and `P` itself with `pdim Q + 1 < pdim P`, there lies a
facet `F` of `P`. -/
theorem exists_facet_between_of_ne_bot {P Q : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hne : Q ≠ ⊥) (hd : pdim Q + 1 < pdim P) :
    ∃ F : Polyhedron R n, IsFacet P F ∧ Q < F ∧ F < P := by
  refine non_redundant_baseW
    (Pt := fun P ↦ ∀ Q, Q ∈ faceSet P → Q ≠ ⊥ → pdim Q + 1 < pdim P →
      ∃ F : Polyhedron R n, IsFacet P F ∧ Q < F ∧ F < P)
    (fun base hNR Q hQ hne hd ↦ ?_) P Q hQ hne hd
  let P0 : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  obtain ⟨Q', rfl, hQP⟩ := (mem_faceSet_polyBase_iff (P := P0)).mp hQ
  have hd0 : pdim Q'.1 + 1 < pdim P0.1 := hd
  have hP0_ne : P0.1 ≠ ⊥ := fun hbot ↦ hne (le_bot_iff.mp (hbot ▸ hQP))
  obtain ⟨e, he_sdiff⟩ : (active Q' \ active P0).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub ↦ by
    have hEq : Q'.1 = P0.1 := by
      rw [eq_polyOfBaseEq_active Q' hne, eq_polyOfBaseEq_active P0 hP0_ne,
        le_antisymm hsub (active_anti hQP)]
    rw [hEq] at hd0; omega
  obtain ⟨he_Q, he_notP⟩ := Finset.mem_sdiff.mp he_sdiff
  have he_base : e ∈ base := active_subset_base Q' he_Q
  let F : Polyhedron R n := polyOfBaseEq base {e}
  have hF_facet : IsFacet P0.1 F :=
    (facetP hNR F).mpr ⟨e, Finset.mem_sdiff.mpr ⟨he_base, he_notP⟩, rfl⟩
  have hQF : Q'.1 ≤ F := fun x hx ↦ mem_polyOfBaseEq_iff.mpr
    ⟨mem_polyOfBase_iff.mp (polyBase_le_polyOfBase Q' hx), fun d hd' ↦
      (Finset.mem_singleton.mp hd') ▸ (in_hp e x).mp ((in_active Q' he_base).mp he_Q hx)⟩
  have hF_dim : pdim P0.1 = pdim F + 1 := (isFacet_iff.mp hF_facet).2.2
  have hQ_lt_F : Q'.1 < F := lt_of_le_of_ne hQF fun hEq ↦ by rw [hEq] at hd0; omega
  have hF_lt_P : F < P0.1 :=
    lt_of_le_of_ne (polyOfBaseEq_le_polyOfBase base {e}) fun hEq ↦ by
      rw [show F = P0.1 from hEq] at hF_dim; omega
  exact ⟨F, hF_facet, hQ_lt_F, hF_lt_P⟩

/-- Gradedness on nonempty faces: for `Q, Q' ∈ faceSet P` with `Q ≠ ⊥`, `Q ≤ Q'`, and
`pdim Q + 1 < pdim Q'`, there exists `F ∈ faceSet P` strictly between `Q` and `Q'`. -/
theorem graded_of_ne_bot {P Q Q' : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hQ' : Q' ∈ faceSet P) (hne : Q ≠ ⊥)
    (hle : Q ≤ Q') (hd : pdim Q + 1 < pdim Q') : ∃ F ∈ faceSet P, Q < F ∧ F < Q' := by
  obtain ⟨F, hF_facet, hQF, hFQ'⟩ :=
    exists_facet_between_of_ne_bot (face_set_of_face hQ' hQ hle) hne hd
  exact ⟨F, faceSet_trans hQ' (isFacet_iff.mp hF_facet).1, hQF, hFQ'⟩

end GradedNonempty

/-! ### Source Discrepancy Counterexample: The `2`-Dimensional Slab at `Q = ⊥` -/

section SlabCounterexample

/-- The `2`-dimensional vertical slab `{x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}`. -/
def slabPoly2 : Polyhedron ℝ 2 := hs (Pi.single 0 1, 0) ⊓ hs (-Pi.single 0 1, -1)

/-- Defining formula for `slabPoly2`. -/
theorem slabPoly2_def :
    slabPoly2 = hs (Pi.single 0 1, 0) ⊓ hs (-Pi.single 0 1, -1) := by rfl

/-- The left boundary line `{x : Fin 2 → ℝ | x 0 = 0}` of `slabPoly2`. -/
def slabLine0 : Polyhedron ℝ 2 := slabPoly2 ⊓ hp (Pi.single 0 1, 0)

/-- Defining formula for `slabLine0`. -/
theorem slabLine0_def : slabLine0 = slabPoly2 ⊓ hp (Pi.single 0 1, 0) := by rfl

private lemma single_zero_dotProduct (x : Fin 2 → ℝ) :
    (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ⬝ᵥ x = x 0 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Membership characterization for `slabPoly2`. -/
@[simp, grind =]
theorem mem_slabPoly2_iff {x : Fin 2 → ℝ} : x ∈ slabPoly2 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  rw [slabPoly2_def, mem_inf_polyhedron, in_hs, in_hs]
  simp only [neg_dotProduct, single_zero_dotProduct, neg_le_neg_iff]

/-- Membership characterization for `slabLine0`. -/
@[simp, grind =]
theorem mem_slabLine0_iff {x : Fin 2 → ℝ} : x ∈ slabLine0 ↔ x 0 = 0 := by
  rw [slabLine0_def, mem_inf_polyhedron, mem_slabPoly2_iff, in_hp, single_zero_dotProduct]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith, by linarith⟩, h⟩⟩

/-- `slabLine0` coincides with the hyperplane `hp (Pi.single 0 1, 0)`. -/
theorem slabLine0_eq_hp : slabLine0 = hp (Pi.single (0 : Fin 2) (1 : ℝ), (0 : ℝ)) := by
  ext x; rw [mem_slabLine0_iff, in_hp, single_zero_dotProduct]

private lemma slabLine0_mem_faceSet : slabLine0 ∈ faceSet slabPoly2 := by
  let c : Fin 2 → ℝ := Pi.single 0 1
  have hEq : slabLine0 = argmin slabPoly2 c := by
    ext x; rw [mem_slabLine0_iff, mem_argmin_iff, mem_slabPoly2_iff]
    refine ⟨fun hx0 ↦ ⟨⟨by linarith, by linarith⟩, fun y hy ↦ ?_⟩, fun ⟨hx, hmin⟩ ↦ ?_⟩
    · simpa [c, single_zero_dotProduct, hx0] using (mem_slabPoly2_iff.mp hy).1
    · have hle := hmin 0 (mem_slabPoly2_iff.mpr ⟨le_rfl, zero_le_one⟩)
      simp only [c, single_zero_dotProduct, Pi.zero_apply] at hle
      exact le_antisymm hle hx.1
  rw [hEq]; exact argmin_mem_faceSet slabPoly2 c

/-- Counterexample showing that `pdim` does not satisfy `graded` at `Q = ⊥` when `P` has a
nontrivial lineality space: `⊥` and `slabLine0` are faces of `slabPoly2` with
`pdim ⊥ + 1 = 1 < 2 = pdim slabLine0`, yet no face lies strictly between them. -/
theorem not_graded_pdim_slab_fin2 :
    ⊥ ∈ faceSet slabPoly2 ∧ slabLine0 ∈ faceSet slabPoly2 ∧
      (⊥ : Polyhedron ℝ 2) ≤ slabLine0 ∧ pdim (⊥ : Polyhedron ℝ 2) + 1 < pdim slabLine0 ∧
      ¬ ∃ F ∈ faceSet slabPoly2, (⊥ : Polyhedron ℝ 2) < F ∧ F < slabLine0 := by
  have hne_hp : ((Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ), (0 : ℝ)).1 ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (0 : Fin 2))
  have hdim : pdim slabLine0 = 2 := by rw [slabLine0_eq_hp]; exact dim_hp hne_hp
  refine ⟨bot_mem_faceSet slabPoly2, slabLine0_mem_faceSet, bot_le, ?_, ?_⟩
  · rw [pdim_bot, hdim]; decide
  · rintro ⟨F, hF_mem, hbot_lt, hF_lt⟩
    obtain ⟨c, rfl⟩ :=
      face_argmin (face_set_of_face slabLine0_mem_faceSet hF_mem hF_lt.le) hbot_lt.ne'
    obtain ⟨x₀, hx₀⟩ := Polyhedron.bot_lt_iff_nonempty.mp hbot_lt
    rw [SetLike.mem_coe, mem_argmin_iff, mem_slabLine0_iff] at hx₀
    have hc1 : c 1 = 0 := by
      have h1 := hx₀.2 (x₀ + Pi.single 1 1) (by simp [hx₀.1])
      have h2 := hx₀.2 (x₀ - Pi.single 1 1) (by simp [hx₀.1])
      rw [dotProduct_add, dotProduct_single, mul_one] at h1
      rw [dotProduct_sub, dotProduct_single, mul_one] at h2
      linarith
    have hsub : slabLine0 ≤ argmin slabLine0 c := fun y hy ↦
      mem_argmin_iff.mpr ⟨hy, fun z hz ↦ by
        have hy0 := mem_slabLine0_iff.mp hy
        have hz0 := mem_slabLine0_iff.mp hz
        simp only [dotProduct, Fin.sum_univ_two, hy0, hz0, hc1,
          mul_zero, zero_mul, add_zero, le_rfl]⟩
    exact hF_lt.not_ge hsub

/-- General refutation of `Lemma graded` without the `Q ≠ ⊥` or pointedness hypothesis. -/
theorem not_graded_pdim :
    ¬ ∀ (P Q Q' : Polyhedron ℝ 2), Q ∈ faceSet P → Q' ∈ faceSet P →
      Q ≤ Q' → pdim Q + 1 < pdim Q' → ∃ F ∈ faceSet P, Q < F ∧ F < Q' := fun h ↦ by
  obtain ⟨h1, h2, h3, h4, h5⟩ := not_graded_pdim_slab_fin2
  exact h5 (h slabPoly2 ⊥ slabLine0 h1 h2 h3 h4)

end SlabCounterexample

/-! ### Lineality Space, Pointedness, `faceRank`, and `GradeMinOrder ℕ` -/

section LinealityAndGrading

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- The lineality space of a polyhedron `P`, consisting of directions `d` such that translating
any point of `P` along `t • d` stays in `P` (and equal to `⊥` when `P = ⊥`). -/
def linealitySpace (P : Polyhedron R n) : Submodule R (Fin n → R) where
  carrier := {d : Fin n → R | d = 0 ∨ (P ≠ ⊥ ∧ ∀ x ∈ P, ∀ t : R, x + t • d ∈ P)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨hP, ha⟩
    · simpa using hb
    · rcases hb with rfl | ⟨_, hb⟩
      · simpa using Or.inr ⟨hP, ha⟩
      · exact Or.inr ⟨hP, fun x hx t ↦ by
          simpa [smul_add, add_assoc] using hb (x + t • a) (ha x hx t) t⟩
  smul_mem' c {d} hd := by
    rcases hd with rfl | ⟨hP, hd⟩
    · simp
    · exact Or.inr ⟨hP, fun x hx t ↦ by simpa [smul_smul] using hd x hx (t * c)⟩

/-- Defining membership characterization of `linealitySpace P`. -/
theorem mem_linealitySpace_iff {P : Polyhedron R n} {d : Fin n → R} :
    d ∈ linealitySpace P ↔ d = 0 ∨ (P ≠ ⊥ ∧ ∀ x ∈ P, ∀ t : R, x + t • d ∈ P) := by rfl

/-- The lineality space of the empty polyhedron `⊥` is `⊥`. -/
@[simp]
theorem linealitySpace_bot : linealitySpace (⊥ : Polyhedron R n) = ⊥ := by
  ext d; simp [mem_linealitySpace_iff]

/-- On a nonempty polyhedron `P`, `d ∈ linealitySpace P` iff every line `x + ℝ • d` through
`x ∈ P` lies in `P`. -/
theorem mem_linealitySpace_iff_of_ne_bot {P : Polyhedron R n} (hP : P ≠ ⊥) {d : Fin n → R} :
    d ∈ linealitySpace P ↔ ∀ x ∈ P, ∀ t : R, x + t • d ∈ P := by
  rw [mem_linealitySpace_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨hP, h⟩⟩
  rintro (rfl | ⟨_, h⟩)
  · intro x hx _; simpa using hx
  · exact h

/-- On a nonempty inequality polyhedron `polyOfBase base`, `d ∈ linealitySpace (polyOfBase base)`
iff `e.1 ⬝ᵥ d = 0` for every `e ∈ base`. -/
theorem mem_linealitySpace_polyOfBase_iff {base : Finset (LRel R n)} (hne : polyOfBase base ≠ ⊥)
    {d : Fin n → R} :
    d ∈ linealitySpace (polyOfBase base) ↔ ∀ e ∈ base, e.1 ⬝ᵥ d = 0 := by
  rw [mem_linealitySpace_iff_of_ne_bot hne]
  refine ⟨fun h e he ↦ ?_, fun h x hx t ↦ mem_polyOfBase_iff.mpr fun e he ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Polyhedron.ne_bot_iff_nonempty.mp hne
    by_contra hed
    let t : R := (e.2 - e.1 ⬝ᵥ x₀ - 1) / (e.1 ⬝ᵥ d)
    have hmem := mem_polyOfBase_iff.mp (h x₀ hx₀ t) e he
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
      show t * (e.1 ⬝ᵥ d) = e.2 - e.1 ⬝ᵥ x₀ - 1 from div_mul_cancel₀ _ hed] at hmem
    linarith
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, h e he, mul_zero, add_zero]
    exact mem_polyOfBase_iff.mp hx e he

/-- For any nonempty face `Q` of `P`, `linealitySpace P ≤ (hull Q).direction`. -/
theorem linealitySpace_le_direction {P Q : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hne : Q ≠ ⊥) : linealitySpace P ≤ (hull Q).direction := by
  intro d hd
  have hP_ne : P ≠ ⊥ := fun h ↦ hne (le_bot_iff.mp (h ▸ le_of_mem_faceSet hQ))
  have hdP := (mem_linealitySpace_iff_of_ne_bot hP_ne).mp hd
  obtain ⟨c, rfl⟩ := face_argmin hQ hne
  obtain ⟨q₀, hq₀⟩ := Polyhedron.ne_bot_iff_nonempty.mp hne
  have hq₀P : q₀ ∈ P := (mem_argmin_iff.mp hq₀).1
  have hq₀_min := (mem_argmin_iff.mp hq₀).2
  have hcd : c ⬝ᵥ d = 0 := by
    have h1 := hq₀_min (q₀ + (1 : R) • d) (hdP q₀ hq₀P 1)
    have h2 := hq₀_min (q₀ + (-1 : R) • d) (hdP q₀ hq₀P (-1))
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, one_mul] at h1
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, neg_one_mul] at h2
    linarith
  have hq₀d : q₀ + d ∈ argmin P c := mem_argmin_iff.mpr
    ⟨by simpa using hdP q₀ hq₀P 1, fun y hyP ↦ by
      rw [dotProduct_add, hcd, add_zero]; exact hq₀_min y hyP⟩
  simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
    (mem_affineToPoly_iff.mp (le_affineToPoly_hull _ hq₀d))
    (mem_affineToPoly_iff.mp (le_affineToPoly_hull _ hq₀))

/-- Every nonempty face of `P` has dimension at least `finrank R (linealitySpace P) + 1`. -/
theorem linealityDim_add_one_le_pdim {P Q : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hne : Q ≠ ⊥) :
    Module.finrank R (linealitySpace P) + 1 ≤ pdim Q := by
  rw [pdim_def, adim_of_ne_bot (hull_eq_bot_iff.not.mpr hne)]
  exact Nat.succ_le_succ (Submodule.finrank_mono (linealitySpace_le_direction hQ hne))

private lemma exists_mem_eq_inf'_s {ι α : Type*} [LinearOrder α] {s : Finset ι} (hs : s.Nonempty)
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

/-- Any nonempty face `Q` of `P` whose dimension strictly exceeds `finrank (linealitySpace P) + 1`
contains a nonempty proper subface `⊥ < F < Q`. -/
theorem exists_proper_face_of_linealityDim_lt {P Q : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hne : Q ≠ ⊥)
    (hlt : Module.finrank R (linealitySpace P) + 1 < pdim Q) :
    ∃ F ∈ faceSet P, ⊥ < F ∧ F < Q := by
  classical
  refine non_redundant_baseW
    (Pt := fun P ↦ ∀ Q, Q ∈ faceSet P → Q ≠ ⊥ →
      Module.finrank R (linealitySpace P) + 1 < pdim Q → ∃ F ∈ faceSet P, ⊥ < F ∧ F < Q)
    (fun base _ Q hQ hne hlt ↦ ?_) P Q hQ hne hlt
  let P0 : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  obtain ⟨Q', rfl, hQP⟩ := (mem_faceSet_polyBase_iff (P := P0)).mp hQ
  have hP0_ne : P0.1 ≠ ⊥ := fun hbot ↦ hne (le_bot_iff.mp (hbot ▸ hQP))
  have hlt0 : Module.finrank R (linealitySpace P0.1) + 1 < pdim Q'.1 := hlt
  have hfr_lt :
      Module.finrank R (linealitySpace P0.1) < Module.finrank R (hull Q'.1).direction := by
    rw [pdim_def, adim_of_ne_bot (hull_eq_bot_iff.not.mpr hne)] at hlt0; omega
  have hlt_sub : linealitySpace P0.1 < (hull Q'.1).direction := lt_of_le_of_ne
    (linealitySpace_le_direction hQ hne) fun hEq ↦ by rw [hEq] at hfr_lt; exact lt_irrefl _ hfr_lt
  obtain ⟨u, hu_dir, hu_not⟩ : ∃ u ∈ (hull Q'.1).direction, u ∉ linealitySpace P0.1 := by
    by_contra hno; push Not at hno; exact hlt_sub.not_ge fun v hv ↦ hno v hv
  obtain ⟨e₀, he₀_base, he₀_ne⟩ : ∃ e ∈ base, e.1 ⬝ᵥ u ≠ 0 := by
    by_contra hno; push Not at hno
    exact hu_not ((mem_linealitySpace_polyOfBase_iff hP0_ne).mpr hno)
  let d : Fin n → R := if e₀.1 ⬝ᵥ u < 0 then u else -u
  have hd_dir : d ∈ (hull Q'.1).direction := by
    dsimp only [d]; split_ifs <;> [exact hu_dir; exact (hull Q'.1).direction.neg_mem hu_dir]
  have he₀_neg : e₀.1 ⬝ᵥ d < 0 := by
    dsimp only [d]; split_ifs with h0
    · exact h0
    · rw [dotProduct_neg, neg_lt_zero]; exact lt_of_le_of_ne (not_lt.mp h0) (Ne.symm he₀_ne)
  let q : Fin n → R := relintPt Q'
  have hq_mem : q ∈ Q'.1 := relintPt_mem Q' hne
  have hd_act : ∀ e ∈ active Q', e.1 ⬝ᵥ d = 0 := by
    have hHQ : hull Q'.1 = affineOfSubmodule (Submodule.span R (active Q' : Set (LRel R n))) := by
      rw [hullE Q', pbHull_def, ite_eq_left (bot_lt_iff_ne_bot.mpr hne)]
    have hne_aff : (affineOfSubmodule (Submodule.span R (active Q' : Set (LRel R n))) :
        Set (Fin n → R)).Nonempty :=
      ⟨q, hHQ ▸ mem_affineToPoly_iff.mp (le_affineToPoly_hull Q'.1 hq_mem)⟩
    intro e he; rw [hHQ, mem_direction_affineOfSubmodule hne_aff] at hd_dir
    exact hd_dir e (Submodule.subset_span he)
  let S : Finset (LRel R n) := (base \ active Q').filter fun e ↦ e.1 ⬝ᵥ d < 0
  have hS : S.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨he₀_base, fun h ↦ he₀_neg.ne (hd_act e₀ h)⟩, he₀_neg⟩⟩
  let f : LRel R n → R := fun e ↦ (e.1 ⬝ᵥ q - e.2) / (-(e.1 ⬝ᵥ d))
  let t : R := S.inf' hS f
  obtain ⟨eStar, heStar_S, ht_eq⟩ := exists_mem_eq_inf'_s hS f
  have ht_pos : 0 < t := by
    rw [Finset.lt_inf'_iff]; intro e he
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp he
    exact div_pos (sub_pos.mpr (relintPt_lt Q' hs)) (neg_pos.mpr hn)
  let qStar : Fin n → R := q + t • d
  have hqStar_mem : qStar ∈ Q'.1 := by
    rw [eq_polyOfBaseEq_active Q' hne, mem_polyOfBaseEq_iff]
    refine ⟨fun e he_base ↦ ?_, fun e he_act ↦ ?_⟩
    · by_cases he_act : e ∈ active Q'
      · have hqe := (in_hp e q).mp ((in_active Q' he_base).mp he_act hq_mem)
        simp [qStar, dotProduct_add, dotProduct_smul, hqe, hd_act e he_act]
      · by_cases hed : e.1 ⬝ᵥ d < 0
        · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he_base, he_act⟩, hed⟩
          have hmul := (le_div_iff₀ (neg_pos.mpr hed)).mp (Finset.inf'_le f heS)
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
        · have hq_ge := mem_polyOfBase_iff.mp (polyBase_le_polyOfBase Q' hq_mem) e he_base
          have hmul : 0 ≤ t * (e.1 ⬝ᵥ d) := mul_nonneg ht_pos.le (not_lt.mp hed)
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
    · have hqe := (in_hp e q).mp ((in_active Q' (active_subset_base Q' he_act)).mp he_act hq_mem)
      simp [qStar, dotProduct_add, dotProduct_smul, hqe, hd_act e he_act]
  obtain ⟨heStar_sdiff, heStar_neg⟩ := Finset.mem_filter.mp heStar_S
  have hqStar_eq : eStar.1 ⬝ᵥ qStar = eStar.2 := by
    have hcalc : t * (-(eStar.1 ⬝ᵥ d)) = eStar.1 ⬝ᵥ q - eStar.2 := by
      change S.inf' hS f * (-(eStar.1 ⬝ᵥ d)) = eStar.1 ⬝ᵥ q - eStar.2
      rw [ht_eq]; exact div_mul_cancel₀ _ (neg_pos.mpr heStar_neg).ne'
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  let F : Polyhedron R n := argmin Q'.1 eStar.1
  have hqStar_F : qStar ∈ F := mem_argmin_iff.mpr ⟨hqStar_mem, fun y hyQ ↦
    hqStar_eq.symm ▸ mem_polyOfBase_iff.mp (polyBase_le_polyOfBase Q' hyQ) eStar
      (Finset.mem_sdiff.mp heStar_sdiff).1⟩
  have hq_not_F : q ∉ F := fun hqF ↦ by
    have hmin := (mem_argmin_iff.mp hqF).2 qStar hqStar_mem
    linarith [relintPt_lt Q' heStar_sdiff, hqStar_eq]
  exact ⟨F, faceSet_trans hQ (argmin_mem_faceSet Q'.1 eStar.1),
    Polyhedron.bot_lt_iff_nonempty.mpr ⟨qStar, hqStar_F⟩,
    lt_of_le_of_ne (argmin_le Q'.1 eStar.1) fun hEq ↦ hq_not_F (hEq ▸ hq_mem)⟩

/-- Atom characterization in `FaceLattice P` for an arbitrary polyhedron `P`. -/
theorem isAtom_faceLattice_iff_pdim {P : Polyhedron R n} (Q : FaceLattice P) :
    IsAtom Q ↔ Q.1 ≠ ⊥ ∧ pdim Q.1 = Module.finrank R (linealitySpace P) + 1 := by
  refine ⟨fun hQ ↦ ?_, fun ⟨hne, hdim⟩ ↦ ⟨fun hbot ↦ hne (congrArg Subtype.val hbot), ?_⟩⟩
  · have hne : Q.1 ≠ ⊥ := fun hbot ↦ hQ.1 (Subtype.ext hbot)
    refine ⟨hne, le_antisymm ?_ (linealityDim_add_one_le_pdim Q.2 hne)⟩
    by_contra! hlt
    obtain ⟨F, hF_mem, hbot_F, hFQ⟩ := exists_proper_face_of_linealityDim_lt Q.2 hne hlt
    exact hbot_F.ne' (congrArg Subtype.val (hQ.2 ⟨F, hF_mem⟩ (lt_faceLattice_iff.mpr hFQ)))
  · intro B hBQ; apply Subtype.ext; by_contra hB_ne
    have h1 := linealityDim_add_one_le_pdim B.2 hB_ne
    have h2 := pdim_strictMono_on_faceSet B.2 Q.2 (lt_faceLattice_iff.mpr hBQ)
    omega

/-- A polyhedron `P` is pointed if its lineality space is `{0}`. -/
def IsPointed (P : Polyhedron R n) : Prop := linealitySpace P = ⊥

/-- Defining formula for `IsPointed`. -/
theorem isPointed_def (P : Polyhedron R n) : IsPointed P = (linealitySpace P = ⊥) := by rfl

/-- Characterization of `IsPointed P`. -/
@[grind =]
theorem isPointed_iff {P : Polyhedron R n} : IsPointed P ↔ linealitySpace P = ⊥ := by rfl

/-- Every bounded polyhedron is pointed. -/
theorem IsBoundedPoly.isPointed {P : Polyhedron R n} (hP : IsBoundedPoly P) : IsPointed P := by
  rw [isPointed_iff, Submodule.eq_bot_iff]
  intro d hd
  by_cases hP_bot : P = ⊥
  · simpa [hP_bot] using hd
  · obtain ⟨x₀, hx₀⟩ := Polyhedron.ne_bot_iff_nonempty.mp hP_bot
    obtain ⟨M, hM⟩ := isBoundedPoly_iff.mp hP
    by_contra hd0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd0
    let t : R := (M + 1 - x₀ i) / d i
    have hmem := (mem_linealitySpace_iff_of_ne_bot hP_bot).mp hd x₀ hx₀ t
    have hbd : (x₀ + t • d) i ≤ M := (le_abs_self _).trans (hM (x₀ + t • d) hmem i)
    have hval : (x₀ + t • d) i = M + 1 := by
      simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]; ring
    linarith

/-- Gradedness with `pdim` for any pointed polyhedron `P`. -/
theorem graded_of_isPointed {P Q Q' : Polyhedron R n}
    (hP : IsPointed P) (hQ : Q ∈ faceSet P) (hQ' : Q' ∈ faceSet P)
    (hle : Q ≤ Q') (hd : pdim Q + 1 < pdim Q') : ∃ F ∈ faceSet P, Q < F ∧ F < Q' := by
  by_cases hne : Q = ⊥
  · subst hne; rw [pdim_bot] at hd
    have hfr0 : Module.finrank R (linealitySpace P) = 0 := by
      rw [isPointed_iff.mp hP, finrank_bot]
    exact exists_proper_face_of_linealityDim_lt hQ' (pdim_pos_iff.mp (by omega)) (by omega)
  · exact graded_of_ne_bot hQ hQ' hne hle hd

/-- Gradedness with `pdim` for any bounded polyhedron `P`. -/
theorem graded_of_isBounded {P Q Q' : Polyhedron R n}
    (hP : IsBoundedPoly P) (hQ : Q ∈ faceSet P) (hQ' : Q' ∈ faceSet P)
    (hle : Q ≤ Q') (hd : pdim Q + 1 < pdim Q') : ∃ F ∈ faceSet P, Q < F ∧ F < Q' :=
  graded_of_isPointed hP.isPointed hQ hQ' hle hd

private lemma nat_covBy_of_succ_eq {a b : ℕ} (h : b = a + 1) : a ⋖ b := by
  subst h; exact ⟨Nat.lt_succ_self a, fun c hc1 hc2 ↦ by omega⟩

/-- Explicit `GradeMinOrder ℕ (FaceLattice P)` using `pdim` for any pointed polyhedron `P`. -/
@[instance_reducible]
noncomputable def gradeMinOrderPointed {P : Polyhedron R n} (hP : IsPointed P) :
    GradeMinOrder ℕ (FaceLattice P) where
  grade Q := pdim Q.1
  grade_strictMono := pdim_faceLattice_strictMono P
  covBy_grade Q Q' hcov := by
    refine nat_covBy_of_succ_eq (le_antisymm ?_ (pdim_faceLattice_strictMono P hcov.1))
    by_contra! hlt
    obtain ⟨F, hF_mem, hQF, hFQ'⟩ :=
      graded_of_isPointed hP Q.2 Q'.2 (le_faceLattice_iff.mp hcov.1.le) hlt
    exact hcov.2 (lt_faceLattice_iff (Q := Q) (Q' := ⟨F, hF_mem⟩).mpr hQF)
      (lt_faceLattice_iff (Q := ⟨F, hF_mem⟩) (Q' := Q').mpr hFQ')
  isMin_grade Q hmin := by rw [hmin.eq_bot, coe_bot_faceLattice, pdim_bot]; exact isMin_bot

/-- Universal rank `faceRank P F` of a face `F` of `P`: `0` when `F = ⊥`, and
`pdim F - Module.finrank R (linealitySpace P)` when `F ≠ ⊥`. -/
noncomputable def faceRank (P F : Polyhedron R n) : ℕ :=
  if F = ⊥ then 0 else pdim F - Module.finrank R (linealitySpace P)

/-- Defining formula for `faceRank`. -/
theorem faceRank_def (P F : Polyhedron R n) :
    faceRank P F = if F = ⊥ then 0 else pdim F - Module.finrank R (linealitySpace P) := by rfl

/-- The rank of `⊥` is `0`. -/
@[simp]
theorem faceRank_bot (P : Polyhedron R n) : faceRank P ⊥ = 0 := by simp [faceRank_def P]

/-- Formula for `faceRank P F` when `F ≠ ⊥`. -/
theorem faceRank_of_ne_bot (P : Polyhedron R n) {F : Polyhedron R n} (hne : F ≠ ⊥) :
    faceRank P F = pdim F - Module.finrank R (linealitySpace P) := by simp [faceRank_def P, hne]

/-- For a pointed polyhedron `P`, `faceRank P F` coincides with `pdim F`. -/
@[simp]
theorem faceRank_of_isPointed {P : Polyhedron R n} (hP : IsPointed P) (F : Polyhedron R n) :
    faceRank P F = pdim F := by
  by_cases hne : F = ⊥
  · simp [hne]
  · rw [faceRank_of_ne_bot P hne, isPointed_iff.mp hP, finrank_bot, Nat.sub_zero]

/-- For a bounded polyhedron `P`, `faceRank P F` coincides with `pdim F`. -/
@[simp]
theorem faceRank_of_isBounded {P : Polyhedron R n} (hP : IsBoundedPoly P) (F : Polyhedron R n) :
    faceRank P F = pdim F :=
  faceRank_of_isPointed hP.isPointed F

/-- Strict monotonicity of `faceRank P` on comparable faces of `P`. -/
theorem faceRank_strictMono_on_faceSet {P Q Q' : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hQ' : Q' ∈ faceSet P) (hlt : Q < Q') :
    faceRank P Q < faceRank P Q' := by
  have hQ'_ne : Q' ≠ ⊥ := ne_bot_of_gt hlt
  have hQ'_le := linealityDim_add_one_le_pdim hQ' hQ'_ne
  rw [faceRank_of_ne_bot P hQ'_ne]
  by_cases hQ_bot : Q = ⊥
  · rw [hQ_bot, faceRank_bot]; omega
  · rw [faceRank_of_ne_bot P hQ_bot]
    have hQ_le := linealityDim_add_one_le_pdim hQ hQ_bot
    have hdim_lt := pdim_strictMono_on_faceSet hQ hQ' hlt
    omega

/-- `faceRank P` is strictly monotone on `FaceLattice P`. -/
theorem faceRank_faceLattice_strictMono (P : Polyhedron R n) :
    StrictMono (fun Q : FaceLattice P ↦ faceRank P Q.1) :=
  fun Q Q' hlt ↦ faceRank_strictMono_on_faceSet (P := P) Q.2 Q'.2 (lt_faceLattice_iff.mp hlt)

/-- Universal gradedness with `faceRank P` for an arbitrary polyhedron `P`. -/
theorem graded_faceRank {P Q Q' : Polyhedron R n}
    (hQ : Q ∈ faceSet P) (hQ' : Q' ∈ faceSet P)
    (hle : Q ≤ Q') (hd : faceRank P Q + 1 < faceRank P Q') :
    ∃ F ∈ faceSet P, Q < F ∧ F < Q' := by
  have hQ'_ne : Q' ≠ ⊥ := fun hbot ↦ by rw [hbot, faceRank_bot] at hd; omega
  by_cases hQ_bot : Q = ⊥
  · rw [hQ_bot, faceRank_bot, faceRank_of_ne_bot P hQ'_ne] at hd
    obtain ⟨F, hF_mem, hbot_F, hFQ'⟩ :=
      exists_proper_face_of_linealityDim_lt hQ' hQ'_ne (by omega)
    exact ⟨F, hF_mem, hQ_bot ▸ hbot_F, hFQ'⟩
  · have hQ_le := linealityDim_add_one_le_pdim hQ hQ_bot
    have hQ'_le := linealityDim_add_one_le_pdim hQ' hQ'_ne
    rw [faceRank_of_ne_bot P hQ_bot, faceRank_of_ne_bot P hQ'_ne] at hd
    exact graded_of_ne_bot hQ hQ' hQ_bot hle (by omega)

/-- Canonical `GradeMinOrder ℕ (FaceLattice P)` instance for every polyhedron `P`, graded by
`faceRank P`. -/
noncomputable instance instGradeMinOrderFaceLattice (P : Polyhedron R n) :
    GradeMinOrder ℕ (FaceLattice P) where
  grade Q := faceRank P Q.1
  grade_strictMono := faceRank_faceLattice_strictMono P
  covBy_grade Q Q' hcov := by
    refine nat_covBy_of_succ_eq (le_antisymm ?_ (faceRank_faceLattice_strictMono P hcov.1))
    by_contra! hlt
    obtain ⟨F, hF_mem, hQF, hFQ'⟩ :=
      graded_faceRank Q.2 Q'.2 (le_faceLattice_iff.mp hcov.1.le) hlt
    exact hcov.2 (lt_faceLattice_iff (Q := Q) (Q' := ⟨F, hF_mem⟩).mpr hQF)
      (lt_faceLattice_iff (Q := ⟨F, hF_mem⟩) (Q' := Q').mpr hFQ')
  isMin_grade Q hmin := by rw [hmin.eq_bot, coe_bot_faceLattice, faceRank_bot]; exact isMin_bot

/-- Defining equation for `grade ℕ` on `FaceLattice P`. -/
theorem grade_faceLattice_eq (P : Polyhedron R n) (Q : FaceLattice P) :
    grade ℕ Q = faceRank P Q.1 := rfl

/-- For a pointed polyhedron `P`, `grade ℕ Q` simplifies to `pdim Q.1`. -/
@[simp]
theorem grade_faceLattice_of_isPointed {P : Polyhedron R n} (hP : IsPointed P)
    (Q : FaceLattice P) : grade ℕ Q = pdim Q.1 :=
  faceRank_of_isPointed hP Q.1

/-- For a bounded polyhedron `P`, `grade ℕ Q` simplifies to `pdim Q.1`. -/
@[simp]
theorem grade_faceLattice_of_isBounded {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (Q : FaceLattice P) : grade ℕ Q = pdim Q.1 :=
  faceRank_of_isBounded hP Q.1

end LinealityAndGrading

/-! ### Section 4.2: Coatoms, Facet Intersections, and Coatomicity -/

section Coatomicity

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Classical decidability of the facet predicate `IsFacet P`. -/
noncomputable instance instDecidablePredIsFacet (P : Polyhedron R n) :
    DecidablePred (IsFacet P) := fun _ ↦ Classical.propDecidable _

/-- Every facet of `P` is a coatom in `FaceLattice P`. -/
theorem isCoatom_of_isFacet {P : Polyhedron R n} {F : FaceLattice P} (hF : IsFacet P F.1) :
    IsCoatom F := by
  refine ⟨fun htop ↦ ?_, fun G hFG ↦ ?_⟩
  · rw [htop, coe_top_faceLattice] at hF; have := (isFacet_iff.mp hF).2.2; omega
  · by_contra hne
    have h1 := pdim_strictMono_on_faceSet F.2 G.2 (lt_faceLattice_iff.mp hFG)
    have h2 := pdim_strictMono_on_faceSet G.2 (self_mem_faceSet P)
      (lt_faceLattice_iff.mp (lt_top_iff_ne_top.mpr hne))
    have h3 := (isFacet_iff.mp hF).2.2; omega

/-- Every nonempty coatom in `FaceLattice P` is a facet of `P`. -/
theorem isFacet_of_isCoatom_of_ne_bot {P : Polyhedron R n} {F : FaceLattice P}
    (hF : IsCoatom F) (hne : F.1 ≠ ⊥) : IsFacet P F.1 := by
  refine isFacet_iff.mpr ⟨F.2, hne, le_antisymm ?_
    (pdim_strictMono_on_faceSet F.2 (self_mem_faceSet P)
      (lt_faceLattice_iff.mp (lt_top_iff_ne_top.mpr hF.1)))⟩
  by_contra! hlt
  obtain ⟨G, hG_mem, hFG, hGP⟩ :=
    graded_of_ne_bot F.2 (self_mem_faceSet P) hne (le_of_mem_faceSet F.2) hlt
  exact hGP.ne (congrArg Subtype.val (hF.2 ⟨G, hG_mem⟩ (lt_faceLattice_iff.mpr hFG)))

/-- When `2 ≤ faceRank P P`, the coatoms of `FaceLattice P` are precisely the facets of `P`. -/
theorem isCoatom_faceLattice_iff_of_two_le_faceRank {P : Polyhedron R n}
    (hrank : 2 ≤ faceRank P P) (F : FaceLattice P) : IsCoatom F ↔ IsFacet P F.1 := by
  refine ⟨fun hF ↦ isFacet_of_isCoatom_of_ne_bot hF fun hbot ↦ ?_, isCoatom_of_isFacet⟩
  obtain ⟨G, hG_mem, hbot_G, hGP⟩ := graded_faceRank (bot_mem_faceSet P) (self_mem_faceSet P)
    bot_le (by rw [faceRank_bot]; omega)
  have hF_bot : F = ⊥ := Subtype.ext hbot
  rw [hF_bot] at hF
  exact hGP.ne (congrArg Subtype.val (hF.2 ⟨G, hG_mem⟩ (lt_faceLattice_iff.mpr hbot_G)))

/-- For any pointed polyhedron `P` with `2 ≤ pdim P`, coatoms of `FaceLattice P` coincide with
facets of `P`. -/
theorem isCoatom_faceLattice_iff_of_isPointed {P : Polyhedron R n} (hP : IsPointed P)
    (hd : 2 ≤ pdim P) (F : FaceLattice P) : IsCoatom F ↔ IsFacet P F.1 :=
  isCoatom_faceLattice_iff_of_two_le_faceRank (by simpa [faceRank_of_isPointed hP] using hd) F

/-- For any bounded polyhedron `P` with `2 ≤ pdim P`, coatoms of `FaceLattice P` coincide with
facets of `P`. -/
theorem isCoatom_faceLattice_iff_of_isBounded {P : Polyhedron R n} (hP : IsBoundedPoly P)
    (hd : 2 ≤ pdim P) (F : FaceLattice P) : IsCoatom F ↔ IsFacet P F.1 :=
  isCoatom_faceLattice_iff_of_isPointed hP.isPointed hd F

/-- Every nonempty face `Q` of `P` equals the meet in `FaceLattice P` of the facets of `P`
containing `Q`. -/
theorem nonempty_face_eq_inf_facets {P : Polyhedron R n} (Q : FaceLattice P) (hne : Q.1 ≠ ⊥) :
    Q = ((Finset.univ : Finset (FaceLattice P)).filter fun F ↦ IsFacet P F.1 ∧ Q ≤ F).inf id := by
  classical
  refine non_redundant_baseW
    (Pt := fun P ↦ ∀ Q : FaceLattice P, Q.1 ≠ ⊥ →
      Q = ((Finset.univ : Finset (FaceLattice P)).filter
        fun F ↦ IsFacet P F.1 ∧ Q ≤ F).inf id)
    (fun base hNR Q hne ↦ ?_) P Q hne
  let S : Finset (FaceLattice (polyOfBase base)) :=
    (Finset.univ : Finset (FaceLattice (polyOfBase base))).filter fun F ↦
      IsFacet (polyOfBase base) F.1 ∧ Q ≤ F
  refine le_antisymm (Finset.le_inf fun F hF ↦ (Finset.mem_filter.mp hF).2.2) ?_
  let P0 : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  obtain ⟨Q', hQ'_eq, hQP⟩ := (mem_faceSet_polyBase_iff (P := P0)).mp Q.2
  have hQ'_ne : Q'.1 ≠ ⊥ := hQ'_eq.symm ▸ hne
  have hP0_ne : P0.1 ≠ ⊥ := fun hbot ↦ hQ'_ne (le_bot_iff.mp (hbot ▸ hQP))
  rw [le_faceLattice_iff, ← hQ'_eq, eq_polyOfBaseEq_active Q' hQ'_ne]
  intro x hxS
  have hxP : x ∈ P0.1 := (le_of_mem_faceSet (S.inf id).2) hxS
  have hxP_eq : x ∈ polyOfBaseEq base (active P0) := by rwa [← eq_polyOfBaseEq_active P0 hP0_ne]
  rw [mem_polyOfBaseEq_iff] at hxP_eq ⊢
  refine ⟨hxP_eq.1, fun e he_actQ ↦ ?_⟩
  by_cases he_actP : e ∈ active P0
  · exact hxP_eq.2 e he_actP
  · have he_base := active_subset_base Q' he_actQ
    let Fe : Polyhedron R n := polyOfBaseEq base {e}
    have hFe_facet : IsFacet P0.1 Fe :=
      (facetP hNR Fe).mpr ⟨e, Finset.mem_sdiff.mpr ⟨he_base, he_actP⟩, rfl⟩
    let F : FaceLattice P0.1 := ⟨Fe, (isFacet_iff.mp hFe_facet).1⟩
    have hQF : Q ≤ F := fun y hyQ ↦ mem_polyOfBaseEq_iff.mpr
      ⟨mem_polyOfBase_iff.mp (polyBase_le_polyOfBase Q' (hQ'_eq ▸ hyQ)), fun d hd ↦
        (Finset.mem_singleton.mp hd) ▸
          (in_hp e y).mp ((in_active Q' he_base).mp he_actQ (hQ'_eq ▸ hyQ))⟩
    have hF_S : F ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFe_facet, hQF⟩
    exact (mem_polyOfBaseEq_iff.mp ((le_faceLattice_iff.mp (Finset.inf_le hF_S)) hxS)).2 e
      (Finset.mem_singleton_self e)

/-- For any bounded polyhedron `P` with `2 ≤ pdim P`, the meet of all facets of `P` is `⊥`. -/
theorem inf_facets_eq_bot_of_isBounded {P : Polyhedron R n}
    (hP : IsBoundedPoly P) (hd : 2 ≤ pdim P) :
    ((Finset.univ : Finset (FaceLattice P)).filter fun F ↦ IsFacet P F.1).inf id = ⊥ := by
  classical
  refine non_redundant_baseW
    (Pt := fun P ↦ IsBoundedPoly P → 2 ≤ pdim P →
      ((Finset.univ : Finset (FaceLattice P)).filter fun F ↦ IsFacet P F.1).inf id = ⊥)
    (fun base hNR hP hd ↦ ?_) P hP hd
  let P0 : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  let S : Finset (FaceLattice P0.1) :=
    (Finset.univ : Finset (FaceLattice P0.1)).filter fun F ↦ IsFacet P0.1 F.1
  change S.inf id = ⊥; by_contra hne
  obtain ⟨x, hxS⟩ := Polyhedron.ne_bot_iff_nonempty.mp
    (fun h ↦ hne (Subtype.ext h) : (S.inf id).1 ≠ ⊥)
  have hxP : x ∈ P0.1 := (le_of_mem_faceSet (S.inf id).2) hxS
  have hd0 : 2 ≤ pdim P0.1 := hd
  obtain ⟨y, hyP, hyx⟩ : ∃ y ∈ P0.1, y ≠ x := by
    by_contra hno; push Not at hno
    have hEq : P0.1 = pt x := SetLike.coe_injective (coe_pt x ▸
      Set.eq_singleton_iff_unique_mem.mpr ⟨hxP, hno⟩)
    rw [hEq, dim_pt] at hd0; omega
  have hx_eq : ∀ e ∈ base, e.1 ⬝ᵥ x = e.2 := fun e he_base ↦ by
    by_cases he_actP : e ∈ active P0
    · exact (in_hp e x).mp ((in_active P0 he_base).mp he_actP hxP)
    · let Fe : Polyhedron R n := polyOfBaseEq base {e}
      have hFe_facet : IsFacet P0.1 Fe :=
        (facetP hNR Fe).mpr ⟨e, Finset.mem_sdiff.mpr ⟨he_base, he_actP⟩, rfl⟩
      let F : FaceLattice P0.1 := ⟨Fe, (isFacet_iff.mp hFe_facet).1⟩
      have hF_S : F ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFe_facet⟩
      exact (mem_polyOfBaseEq_iff.mp ((le_faceLattice_iff.mp (Finset.inf_le hF_S)) hxS)).2 e
        (Finset.mem_singleton_self e)
  have hray : ∀ t : R, 0 ≤ t → x + t • (y - x) ∈ P0.1 := fun t ht ↦
      mem_polyOfBase_iff.mpr fun e he ↦ by
    have hdir : 0 ≤ e.1 ⬝ᵥ (y - x) := by
      rw [dotProduct_sub, hx_eq e he]; exact sub_nonneg.mpr (mem_polyOfBase_iff.mp hyP e he)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hx_eq e he]
    exact le_add_of_nonneg_right (mul_nonneg ht hdir)
  obtain ⟨M, hM⟩ := isBoundedPoly_iff.mp hP
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hyx)
  let t : R := (|M| + |x i| + 1) / |(y - x) i|
  have ht : 0 ≤ t := div_nonneg (by positivity) (abs_pos.mpr hi).le
  have hbd := hM (x + t • (y - x)) (hray t ht) i
  have htri : |t * (y - x) i| ≤ |(x + t • (y - x)) i| + |x i| := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_neg] using
      abs_add_le ((x + t • (y - x)) i) (-x i)
  rw [abs_mul, abs_of_nonneg ht, div_mul_cancel₀ _ (abs_pos.mpr hi).ne'] at htri
  linarith [le_abs_self M]

/-- Equivalence between finite coatom-meet representations and `sInf` of coatoms above `Q`. -/
theorem coatomisticP {P : Polyhedron R n} (Q : FaceLattice P) :
    (∃ S : Finset (FaceLattice P), (∀ C ∈ S, IsCoatom C) ∧ Q = S.inf id) ↔
      Q = sInf {C : FaceLattice P | IsCoatom C ∧ Q ≤ C} := by
  classical
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact le_antisymm (le_sInf fun _ hC ↦ hC.2)
      (Finset.le_inf fun C hC ↦ sInf_le ⟨hS C hC, Finset.inf_le (f := id) hC⟩)
  · intro hQ
    let S : Finset (FaceLattice P) :=
      Finset.univ.filter fun C : FaceLattice P ↦ IsCoatom C ∧ Q ≤ C
    refine ⟨S, fun _ hC ↦ (Finset.mem_filter.mp hC).2.1, ?_⟩
    rw [hQ]
    exact le_antisymm (Finset.le_inf fun _ hC ↦ sInf_le (Finset.mem_filter.mp hC).2)
      (le_sInf fun C hC ↦ Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩))

/-- Every face `Q` of a bounded polyhedron `P` is the meet of a finite set of coatoms above it
(`face_coatomistic`). -/
theorem face_coatomistic {P : Polyhedron R n} (hP : IsBoundedPoly P) (Q : FaceLattice P) :
    ∃ S : Finset (FaceLattice P), (∀ C ∈ S, IsCoatom C) ∧ Q = S.inf id := by
  classical
  by_cases hne : Q.1 ≠ ⊥
  · exact ⟨Finset.univ.filter fun F : FaceLattice P ↦ IsFacet P F.1 ∧ Q ≤ F,
      fun _ hF ↦ isCoatom_of_isFacet (Finset.mem_filter.mp hF).2.1,
      nonempty_face_eq_inf_facets Q hne⟩
  · rw [show Q = ⊥ from Subtype.ext (not_not.mp hne)]
    rcases lt_trichotomy (pdim P) 1 with hp0 | hp1 | hp2
    · have hP_bot : P = ⊥ := pdim_eq_zero_iff.mp (by omega)
      exact ⟨∅, fun _ hC ↦ False.elim (Finset.notMem_empty _ hC), Subtype.ext (by simp [hP_bot])⟩
    · have hbot_coatom : IsCoatom (⊥ : FaceLattice P) := ⟨fun hbt ↦ by
        have hEq : (⊥ : Polyhedron R n) = P := congrArg Subtype.val hbt
        rw [← hEq, pdim_bot] at hp1
        exact Nat.zero_ne_one hp1, fun G hG ↦ by
        by_contra hG_top
        have h1 := pdim_pos_iff.mpr (fun hb ↦ hG.ne (Subtype.ext hb).symm)
        have h2 := pdim_strictMono_on_faceSet G.2 (self_mem_faceSet P)
          (lt_faceLattice_iff.mp (lt_top_iff_ne_top.mpr hG_top))
        omega⟩
      exact ⟨{⊥}, fun _ hC ↦ (Finset.mem_singleton.mp hC) ▸ hbot_coatom, by simp⟩
    · exact ⟨Finset.univ.filter fun F : FaceLattice P ↦ IsFacet P F.1,
        fun _ hF ↦ isCoatom_of_isFacet (Finset.mem_filter.mp hF).2,
        (inf_facets_eq_bot_of_isBounded hP hp2).symm⟩

/-- The face lattice of any bounded polyhedron is coatomistic in the sense of Mathlib's
`IsCoatomistic`. -/
theorem isCoatomistic_faceLattice {P : Polyhedron R n} (hP : IsBoundedPoly P) :
    IsCoatomistic (FaceLattice P) :=
  ⟨fun Q ↦ ⟨{C : FaceLattice P | IsCoatom C ∧ Q ≤ C},
    isGLB_iff_sInf_eq.mpr ((coatomisticP Q).mp (face_coatomistic hP Q)).symm, fun _ h ↦ h.1⟩⟩

/-- Canonical `IsCoatomistic` instance on `FaceLattice P.1` for compact polyhedra
`P : CompactPoly R n`. -/
noncomputable instance instIsCoatomisticFaceLatticeCompact (P : CompactPoly R n) :
    IsCoatomistic (FaceLattice P.1) :=
  isCoatomistic_faceLattice P.2

end Coatomicity

end Papers.arxiv_2104_15021

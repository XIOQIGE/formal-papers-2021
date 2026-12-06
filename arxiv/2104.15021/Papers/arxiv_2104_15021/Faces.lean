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

public import Mathlib.Analysis.Convex.Exposed
public import Papers.arxiv_2104_15021.LPDuality

/-!
# Representing Faces of Polyhedra

This module formalizes Section 2 of Allamigeon, Katz, and Strub, *Formalizing the Face Lattice of
Polyhedra* (`arXiv:2104.15021`, `journalR.tex` lines 244–434, together with the face API lemmas on
lines 737 and 905), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.argmin`: polyhedron of minimizers of `x ↦ c ⬝ᵥ x` over `P`
- `Papers.arxiv_2104_15021.IsFaceSet`, `IsFace`, `isFaceSet_real_iff_isExposed`: exposed-face
  predicates on sets and polyhedra, bridged over `ℝ` to `IsExposed ℝ`
- `Papers.arxiv_2104_15021.face_characterization`, `face_of_face`: active-equality
  characterization of faces of H-polyhedra and transitivity of the face relation
- `Papers.arxiv_2104_15021.HasBase`, `PolyBase`, `pbFaceSet`, `argmin_baseP`,
  `argmin_pb_face_set`, `pb_faceP`: ambient H-representation subtype and fiberwise face set
- `Papers.arxiv_2104_15021.reprBase`, `reprPoly`, `sigmaPolyBaseSetoid`,
  `quotientSigmaPolyBaseEquivPolyhedron`, `faceSet`, `face_set_morph`, `polybW`,
  `face_set_polyI`: representation-independent finite face set, dependent-sum quotient
  equivalence, ambient base elimination principle, and closure under intersection

## Source correspondence

- `journalR.tex` lines 252–256, 353 (`def:face`: `IsFaceSet`, `IsFace`, `argmin`)
- `journalR.tex` lines 324–334 (`th:face_characterization`: `face_characterization`;
  `prop:face_of_face`: `face_of_face`, `IsFaceSet.trans`, `IsFace.trans`)
- `journalR.tex` lines 336–395 (`has_base`: `HasBase`, `PolyBase`; `pb_face_set`: `pbFaceSet`;
  `argmin_baseP`, `argmin_pb_face_set`, `pb_faceP`)
- `journalR.tex` lines 396–434, 737, 905 (`\repr_base`: `reprBase`, `reprPoly`;
  `sigmaPolyBaseSetoid`, `quotientSigmaPolyBaseEquivPolyhedron`; `face_set`: `faceSet`;
  `face_set_morph`, `polybW`, `face_set_polyI`, `face_set_of_face`, `face_argmin`)

## Formalization Notes

Following Lean 4 conventions, `IsFaceSet`, `IsFace`, and `HasBase` (`journalR.tex` lines 253, 342)
are formulated as `Prop` predicates, and Coq's canonical-structure phantom casts (`Q %:poly_base`)
are replaced by explicit `HasBase` closure lemmas (`hasBase_bot`, `hasBase_polyOfBase`,
`hasBase_polyOfBaseEq`, `HasBase.inf`, `argmin_baseP`, and `hasBase_slice` in `Intervals.lean`)
producing terms of `PolyBase base := { Q : Polyhedron R n // HasBase base Q }`.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Section 2.1: Linear Minimizers `argmin` and Exposed Face Predicates -/

/-- A subset `F ⊆ Fin n → R` is a face of `P` if `F = ∅` or `F` is the set of points of `P`
minimizing `x ↦ c ⬝ᵥ x` over `P` for some `c : Fin n → R`. -/
def IsFaceSet (R : Type*) [Semiring R] [LE R] {n : ℕ} (P F : Set (Fin n → R)) : Prop :=
  F = ∅ ∨ ∃ c : Fin n → R, F = {x ∈ P | ∀ y ∈ P, c ⬝ᵥ x ≤ c ⬝ᵥ y}

theorem isFaceSet_def (R : Type*) [Semiring R] [LE R] {n : ℕ} (P F : Set (Fin n → R)) :
    IsFaceSet R P F = (F = ∅ ∨ ∃ c : Fin n → R, F = {x ∈ P | ∀ y ∈ P, c ⬝ᵥ x ≤ c ⬝ᵥ y}) := by
  rfl

section SemiringDefs

variable {R : Type*} [Semiring R] [LE R] {n : ℕ}

/-- Classical decidable equality on `Polyhedron R n` for finite face-set constructions. -/
noncomputable instance instDecidableEqPolyhedron : DecidableEq (Polyhedron R n) :=
  Classical.decEq _

/-- Classical decidability of inclusion `≤` on `Polyhedron R n`. -/
noncomputable instance instDecidableRelLePolyhedron :
    DecidableRel ((· ≤ ·) : Polyhedron R n → Polyhedron R n → Prop) :=
  fun _ _ ↦ Classical.propDecidable _

@[grind =]
theorem isFaceSet_iff {P F : Set (Fin n → R)} :
    IsFaceSet R P F ↔ F = ∅ ∨ ∃ c : Fin n → R, F = {x ∈ P | ∀ y ∈ P, c ⬝ᵥ x ≤ c ⬝ᵥ y} := by
  rfl

/-- Face relation between two polyhedra `P, F : Polyhedron R n`, defined as `IsFaceSet` on their
underlying point sets. -/
def IsFace (P F : Polyhedron R n) : Prop :=
  IsFaceSet R (P : Set (Fin n → R)) (F : Set (Fin n → R))

theorem isFace_def (P F : Polyhedron R n) :
    IsFace P F = IsFaceSet R (P : Set (Fin n → R)) (F : Set (Fin n → R)) := by
  rfl

@[grind =]
theorem isFace_iff {P F : Polyhedron R n} :
    IsFace P F ↔ IsFaceSet R (P : Set (Fin n → R)) (F : Set (Fin n → R)) := by
  rfl

/-- Every face `F` of a polyhedron `P` is contained in `P`. -/
theorem IsFace.le {P F : Polyhedron R n} (h : IsFace P F) : F ≤ P := by
  rw [Polyhedron.le_iff_subset]
  rcases isFaceSet_iff.mp (isFace_iff.mp h) with h0 | ⟨_, hc⟩
  · rw [h0]; exact Set.empty_subset _
  · rw [hc]; exact fun _ hx ↦ hx.1

end SemiringDefs

/-- Every polyhedron `P` is a face of itself (witnessed by `c = 0`). -/
@[simp]
theorem isFace_self {R : Type*} [Semiring R] [Preorder R] {n : ℕ} (P : Polyhedron R n) :
    IsFace P P := by
  rw [isFace_iff, isFaceSet_iff]
  exact Or.inr ⟨0, by ext x; simp⟩

section RingArgmin

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- The polyhedron `argmin P c` of points in `P` minimizing the linear functional `x ↦ c ⬝ᵥ x`
over `P` (equal to `⊥` when no minimizer exists). -/
noncomputable def argmin (P : Polyhedron R n) (c : Fin n → R) : Polyhedron R n := by
  classical
  exact if h : ∃ xStar ∈ P, ∀ y ∈ P, c ⬝ᵥ xStar ≤ c ⬝ᵥ y then
    P ⊓ hp (c, c ⬝ᵥ h.choose)
  else
    ⊥

@[simp, grind =]
theorem mem_argmin_iff {P : Polyhedron R n} {c x : Fin n → R} :
    x ∈ argmin P c ↔ x ∈ P ∧ ∀ y ∈ P, c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  classical
  dsimp [argmin]
  split_ifs with h
  · obtain ⟨hxStarP, hxStarMin⟩ := h.choose_spec
    rw [mem_inf_polyhedron, in_hp]
    exact ⟨fun ⟨hxP, hcx⟩ ↦ ⟨hxP, fun y hy ↦ hcx.trans_le (hxStarMin y hy)⟩,
      fun ⟨hxP, hxmin⟩ ↦ ⟨hxP, le_antisymm (hxmin h.choose hxStarP) (hxStarMin x hxP)⟩⟩
  · exact ⟨fun hx ↦ False.elim (notMem_bot_polyhedron x hx),
      fun ⟨hxP, hxmin⟩ ↦ False.elim (h ⟨x, hxP, hxmin⟩)⟩

@[simp]
theorem coe_argmin (P : Polyhedron R n) (c : Fin n → R) :
    (argmin P c : Set (Fin n → R)) = {x ∈ (P : Set (Fin n → R)) | ∀ y ∈ P, c ⬝ᵥ x ≤ c ⬝ᵥ y} := by
  ext x; exact mem_argmin_iff (P := P)

/-- The minimizer polyhedron `argmin P c` is contained in `P`. -/
theorem argmin_le (P : Polyhedron R n) (c : Fin n → R) : argmin P c ≤ P := by
  rw [Polyhedron.le_iff_subset]
  exact fun _ hx ↦ (mem_argmin_iff (P := P).mp hx).1

@[simp]
theorem argmin_zero (P : Polyhedron R n) : argmin P 0 = P := by
  ext x; simp [mem_argmin_iff (P := P)]

@[simp]
theorem argmin_bot (c : Fin n → R) : argmin (⊥ : Polyhedron R n) c = ⊥ := by
  ext x; simp [mem_argmin_iff]

/-- A polyhedron `F` is a face of `P` if and only if `F = ⊥` or `F = argmin P c` for some `c`. -/
theorem isFace_iff_eq_bot_or_exists_argmin {P F : Polyhedron R n} :
    IsFace P F ↔ F = ⊥ ∨ ∃ c : Fin n → R, F = argmin P c := by
  rw [isFace_iff, isFaceSet_iff, Polyhedron.eq_bot_iff]
  refine ⟨?_, ?_⟩
  · rintro (h0 | ⟨c, hc⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨c, SetLike.coe_injective (hc.trans (coe_argmin P c).symm)⟩
  · rintro (h0 | ⟨c, rfl⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨c, coe_argmin P c⟩

/-- The empty polyhedron `⊥` is a face of every polyhedron `P`. -/
@[simp]
theorem isFace_bot (P : Polyhedron R n) : IsFace P ⊥ :=
  (isFace_iff_eq_bot_or_exists_argmin (P := P)).mpr (Or.inl rfl)

/-- For every objective vector `c`, `argmin P c` is a face of `P`. -/
@[simp]
theorem isFace_argmin (P : Polyhedron R n) (c : Fin n → R) : IsFace P (argmin P c) :=
  isFace_iff_eq_bot_or_exists_argmin.mpr (Or.inr ⟨c, rfl⟩)

end RingArgmin

/-- Over `ℝ`, `IsFaceSet ℝ P F` coincides with Mathlib's `IsExposed ℝ P F`. -/
theorem isFaceSet_real_iff_isExposed {n : ℕ} {P F : Set (Fin n → ℝ)} :
    IsFaceSet ℝ P F ↔ IsExposed ℝ P F := by
  rw [isFaceSet_iff]
  constructor
  · rintro (rfl | ⟨c, rfl⟩) hne
    · exact False.elim (Set.not_nonempty_empty hne)
    · let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ (-c) ⬝ᵥ x
          map_add' := fun x y ↦ dotProduct_add (-c) x y
          map_smul' := fun r x ↦ by simp [dotProduct_smul] }
      have hf_cont : Continuous f := by
        change Continuous fun x : Fin n → ℝ ↦ (-c) ⬝ᵥ x
        simp only [dotProduct]
        fun_prop
      refine ⟨⟨f, hf_cont⟩, ?_⟩
      ext x; simp [f]
  · intro h
    by_cases hne : F.Nonempty
    · obtain ⟨l, rfl⟩ := h hne
      let c : Fin n → ℝ := fun i ↦ -l (Pi.single i 1)
      have hlx : ∀ x : Fin n → ℝ, l x = -(c ⬝ᵥ x) := by
        intro x
        conv_lhs => rw [pi_eq_sum_univ' x]
        simp [c, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
      refine Or.inr ⟨c, ?_⟩
      ext x; simp [hlx]
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-! ### Section 2.1: Active-Equality Face Characterization and Transitivity -/

section FaceCharacterization

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- If `P` is nonempty and `c ⬝ᵥ ·` is bounded below on `P`, then `argmin P c` is nonempty. -/
theorem argmin_ne_bot_of_bddBelow {P : Polyhedron R n} {c : Fin n → R} (hne : P ≠ ⊥)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' (P : Set (Fin n → R)))) :
    argmin P c ≠ ⊥ := by
  obtain ⟨xStar, hxStar, hopt⟩ :=
    polyhedron_exists_optimal_of_bddBelow (Polyhedron.ne_bot_iff_nonempty.mp hne) hbdd
  exact Polyhedron.ne_bot_iff_nonempty.mpr ⟨xStar, mem_argmin_iff.mpr ⟨hxStar, hopt⟩⟩

/-- On a nonempty bounded polyhedron `P`, `argmin P c` is nonempty for every objective `c`. -/
theorem argmin_ne_bot_of_isBounded {P : Polyhedron R n} (hP : IsBoundedPoly P) (hne : P ≠ ⊥)
    (c : Fin n → R) : argmin P c ≠ ⊥ :=
  argmin_ne_bot_of_bddBelow hne (hP.bddBelow_dotProduct c)

/-- Active-equality characterization of faces of an H-polyhedron `P = {x | A *ᵥ x ≥ b}`: a subset
`F` is a face of `P.toSet` if and only if `F = ∅` or `F` is obtained from `P.toSet` by turning a
subset `I` of the defining inequalities into equalities. -/
theorem face_characterization (P : HPoly R n) (F : Set (Fin n → R)) :
    IsFaceSet R P.toSet F ↔
      F = ∅ ∨ ∃ I : Finset (Fin P.m), F = P.toSet ∩ {x | ∀ i ∈ I, (P.A *ᵥ x) i = P.b i} := by
  classical
  rw [isFaceSet_iff]
  constructor
  · rintro (rfl | ⟨c, hc⟩)
    · exact Or.inl rfl
    · by_cases hne : F.Nonempty
      · obtain ⟨xStar, hxStarF⟩ := hne
        have hxStar : xStar ∈ P.toSet ∧ ∀ y ∈ P.toSet, c ⬝ᵥ xStar ≤ c ⬝ᵥ y := by
          rwa [hc] at hxStarF
        obtain ⟨y, hy, hAy, hby, _⟩ := hpoly_strong_duality_of_optimal hxStar.1 hxStar.2
        let I : Finset (Fin P.m) := Finset.univ.filter fun i ↦ (0 : R) < y i
        refine Or.inr ⟨I, ?_⟩
        rw [hc]
        have hdiff : ∀ x : Fin n → R,
            c ⬝ᵥ x - c ⬝ᵥ xStar = ∑ i : Fin P.m, y i * ((P.A *ᵥ x) i - P.b i) := by
          intro x
          have hswap : c ⬝ᵥ x = y ⬝ᵥ (P.A *ᵥ x) := by
            rw [← hAy, mulVec_transpose, dotProduct_mulVec]
          rw [hswap, ← hby]
          simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_comm (P.b _)]
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_filter, Finset.mem_univ,
          true_and, I]
        refine and_congr_right fun hxP ↦ ?_
        have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin P.m)),
            0 ≤ y i * ((P.A *ᵥ x) i - P.b i) := fun i _ ↦
          mul_nonneg (hy i) (sub_nonneg.mpr (HPoly.mem_toSet_iff.mp hxP i))
        constructor
        · intro hxmin i hyi
          have hle : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := hxmin xStar hxStar.1
          have hge : c ⬝ᵥ xStar ≤ c ⬝ᵥ x := hxStar.2 x hxP
          have hsum0 : ∑ k : Fin P.m, y k * ((P.A *ᵥ x) k - P.b k) = 0 := by
            rw [← hdiff x, le_antisymm hle hge, sub_self]
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (Finset.mem_univ i)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left hyi.ne')
        · intro hI z hzP
          have hsum0 : ∑ k : Fin P.m, y k * ((P.A *ᵥ x) k - P.b k) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rcases lt_or_eq_of_le (show (0 : R) ≤ y k from hy k) with hk | hk
            · rw [hI k hk, sub_self, mul_zero]
            · rw [← hk, zero_mul]
          have hcx : c ⬝ᵥ x = c ⬝ᵥ xStar := sub_eq_zero.mp ((hdiff x).trans hsum0)
          exact hcx.le.trans (hxStar.2 z hzP)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | ⟨I, hF⟩)
    · exact Or.inl rfl
    · by_cases hne : F.Nonempty
      · obtain ⟨xStar, hxStarF⟩ := hne
        rw [hF] at hxStarF
        obtain ⟨hxStarP, hxStarI⟩ := hxStarF
        let c : Fin n → R := ∑ i ∈ I, fun j ↦ P.A i j
        have hcx : ∀ x : Fin n → R, c ⬝ᵥ x = ∑ i ∈ I, (P.A *ᵥ x) i := by
          intro x
          simp only [c, dotProduct, Finset.sum_apply, Finset.sum_mul, Matrix.mulVec]
          exact Finset.sum_comm
        have hcxStar : c ⬝ᵥ xStar = ∑ i ∈ I, P.b i :=
          (hcx xStar).trans (Finset.sum_congr rfl fun i hi ↦ hxStarI i hi)
        refine Or.inr ⟨c, ?_⟩
        rw [hF]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine and_congr_right fun hxP ↦ ?_
        constructor
        · intro hxI y hyP
          rw [hcx x, hcx y]
          calc
            ∑ i ∈ I, (P.A *ᵥ x) i = ∑ i ∈ I, P.b i :=
              Finset.sum_congr rfl fun i hi ↦ hxI i hi
            _ ≤ ∑ i ∈ I, (P.A *ᵥ y) i :=
              Finset.sum_le_sum fun i _ ↦ HPoly.mem_toSet_iff.mp hyP i
        · intro hxmin i hi
          have hle : ∑ k ∈ I, (P.A *ᵥ x) k ≤ ∑ k ∈ I, P.b k := by
            rw [← hcx x, ← hcxStar]
            exact hxmin xStar hxStarP
          have hge : ∑ k ∈ I, P.b k ≤ ∑ k ∈ I, (P.A *ᵥ x) k :=
            Finset.sum_le_sum fun k _ ↦ HPoly.mem_toSet_iff.mp hxP k
          exact ((Finset.sum_eq_sum_iff_of_le
            (fun k _ ↦ HPoly.mem_toSet_iff.mp hxP k)).mp (le_antisymm hge hle) i hi).symm
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Any face of a face of an H-polyhedron `P` is itself a face of `P`. -/
theorem face_of_face (P : HPoly R n) {F G : Set (Fin n → R)}
    (hPF : IsFaceSet R P.toSet F) (hFG : IsFaceSet R F G) :
    IsFaceSet R P.toSet G := by
  classical
  rcases (face_characterization P F).mp hPF with rfl | ⟨I, hF⟩
  · rcases isFaceSet_iff.mp hFG with rfl | ⟨_, hc⟩
    · exact isFaceSet_iff.mpr (Or.inl rfl)
    · refine isFaceSet_iff.mpr (Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_))
      rw [hc] at hx; exact hx.1
  · let eqv : Fin I.card ≃ {i // i ∈ I} := I.equivFin.symm
    let HF : HPoly R n :=
      { m := P.m + I.card
        A := Matrix.of (Fin.addCases P.A (fun k j ↦ -P.A (eqv k).1 j))
        b := Fin.addCases P.b (fun k ↦ -P.b (eqv k).1) }
    have hHF_left : ∀ (x : Fin n → R) (i : Fin P.m),
        (HF.A *ᵥ x) (Fin.castAdd I.card i) = (P.A *ᵥ x) i := by
      intro x i
      have h : Fin.addCases (motive := fun _ ↦ Fin n → R) P.A
          (fun k j ↦ -P.A (eqv k).1 j) (Fin.castAdd I.card i) = P.A i := Fin.addCases_left i
      simp [HF, Matrix.mulVec, dotProduct, h]
    have hHF_right : ∀ (x : Fin n → R) (k : Fin I.card),
        (HF.A *ᵥ x) (Fin.natAdd P.m k) = -(P.A *ᵥ x) (eqv k).1 := by
      intro x k
      have h : Fin.addCases (motive := fun _ ↦ Fin n → R) P.A
          (fun k j ↦ -P.A (eqv k).1 j) (Fin.natAdd P.m k) = fun j ↦ -P.A (eqv k).1 j :=
        Fin.addCases_right k
      simp [HF, Matrix.mulVec, dotProduct, h]
    have hHF_set : HF.toSet = F := by
      rw [hF]; ext x
      rw [HPoly.mem_toSet_iff, Set.mem_inter_iff, HPoly.mem_toSet_iff, Set.mem_ofPred_eq,
        Fin.forall_fin_add]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ?_, fun k ↦ ?_⟩⟩
      · simpa [HF, hHF_left] using h1 i
      · have hle : (P.A *ᵥ x) i ≤ P.b i := by
          simpa [HF, hHF_right, eqv] using h2 (eqv.symm ⟨i, hi⟩)
        exact le_antisymm hle (by simpa [HF, hHF_left] using h1 i)
      · simpa [HF, hHF_left] using h1 i
      · have hk := h2 (eqv k).1 (eqv k).2
        simp [HF, hHF_right, hk]
    rw [← hHF_set] at hFG
    rcases (face_characterization HF G).mp hFG with rfl | ⟨J, hG⟩
    · exact (face_characterization P ∅).mpr (Or.inl rfl)
    · let I' : Finset (Fin P.m) := Finset.univ.filter fun i ↦ Fin.castAdd I.card i ∈ J
      refine (face_characterization P G).mpr (Or.inr ⟨I ∪ I', ?_⟩)
      rw [hG, hHF_set, hF]; ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, I']
      constructor
      · rintro ⟨⟨hxP, hxI⟩, hxJ⟩
        refine ⟨hxP, fun i hi ↦ hi.elim (hxI i) fun hiJ ↦ ?_⟩
        simpa [HF, hHF_left] using hxJ (Fin.castAdd I.card i) hiJ
      · rintro ⟨hxP, hxII'⟩
        have hxI : ∀ i ∈ I, (P.A *ᵥ x) i = P.b i := fun i hi ↦ hxII' i (Or.inl hi)
        refine ⟨⟨hxP, hxI⟩, fun r hr ↦ Fin.addCases (fun i hiJ ↦ ?_) (fun k _ ↦ ?_) r hr⟩
        · simpa [HF, hHF_left] using hxII' i (Or.inr hiJ)
        · simpa [HF, hHF_right] using congrArg Neg.neg (hxI (eqv k).1 (eqv k).2)

/-- Transitivity of `IsFaceSet` with top set given by a `Polyhedron R n`. -/
theorem IsFaceSet.trans {P : Polyhedron R n} {F G : Set (Fin n → R)}
    (hPF : IsFaceSet R (P : Set (Fin n → R)) F) (hFG : IsFaceSet R F G) :
    IsFaceSet R (P : Set (Fin n → R)) G := by
  obtain ⟨H, hH⟩ := P.exists_hpoly
  rw [← hH] at hPF ⊢
  exact face_of_face H hPF hFG

/-- Transitivity of the polyhedron face relation `IsFace`. -/
theorem IsFace.trans {P F G : Polyhedron R n} (hPF : IsFace P F) (hFG : IsFace F G) :
    IsFace P G :=
  IsFaceSet.trans hPF hFG

end FaceCharacterization

/-! ### Section 2.2: Fixed Ambient H-Representations (`HasBase`, `PolyBase`, `pbFaceSet`) -/

section AmbientBaseRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- A polyhedron `Q` admits `base` as an ambient inequality base (`has_base base Q`) if whenever
`Q ≠ ⊥`, `Q = polyOfBaseEq base I` for some subset `I ⊆ base`. -/
def HasBase (base : Finset (LRel R n)) (Q : Polyhedron R n) : Prop :=
  Q ≠ ⊥ → ∃ I ⊆ base, Q = polyOfBaseEq base I

theorem hasBase_def (base : Finset (LRel R n)) (Q : Polyhedron R n) :
    HasBase base Q = (Q ≠ ⊥ → ∃ I ⊆ base, Q = polyOfBaseEq base I) := by rfl

@[grind =]
theorem hasBase_iff {base : Finset (LRel R n)} {Q : Polyhedron R n} :
    HasBase base Q ↔ (Q ≠ ⊥ → ∃ I ⊆ base, Q = polyOfBaseEq base I) := by
  rfl

/-- Subtype `{poly base}` of polyhedra defined by inequalities and active equalities from `base`.
-/
abbrev PolyBase (base : Finset (LRel R n)) :=
  { Q : Polyhedron R n // HasBase base Q }

/-- The empty polyhedron `⊥` belongs to every ambient base fiber `PolyBase base`. -/
@[simp]
theorem hasBase_bot (base : Finset (LRel R n)) : HasBase base (⊥ : Polyhedron R n) :=
  fun h ↦ False.elim (h rfl)

/-- The top polyhedron `polyOfBase base` belongs to `PolyBase base` (with `I = ∅`). -/
theorem hasBase_polyOfBase (base : Finset (LRel R n)) : HasBase base (polyOfBase base) :=
  fun _ ↦ ⟨∅, Finset.empty_subset base, (polyOfBaseEq_empty_right base).symm⟩

/-- Every mixed inequality/equality polyhedron `polyOfBaseEq base I` with `I ⊆ base` satisfies
`HasBase base`. -/
theorem hasBase_polyOfBaseEq {base I : Finset (LRel R n)} (hI : I ⊆ base) :
    HasBase base (polyOfBaseEq base I) :=
  fun _ ↦ ⟨I, hI, rfl⟩

/-- Closure of `HasBase base` under binary intersection `⊓`. -/
theorem HasBase.inf {base : Finset (LRel R n)} {P Q : Polyhedron R n}
    (hP : HasBase base P) (hQ : HasBase base Q) : HasBase base (P ⊓ Q) := by
  classical
  rw [hasBase_iff] at hP hQ ⊢
  intro hne
  obtain ⟨I, hI, rfl⟩ := hP fun h ↦ hne (by simp [h])
  obtain ⟨J, hJ, rfl⟩ := hQ fun h ↦ hne (by simp [h])
  exact ⟨I ∪ J, Finset.union_subset hI hJ, (polyOfBaseEq_union_right base I J).symm⟩

/-- Finite enumeration of all polyhedra in the ambient fiber `PolyBase base`. -/
noncomputable def allPolyBase (base : Finset (LRel R n)) : Finset (PolyBase base) := by
  classical
  exact insert ⟨⊥, hasBase_bot base⟩
    (base.powerset.attach.image fun s ↦
      ⟨polyOfBaseEq base s.1, hasBase_polyOfBaseEq (Finset.mem_powerset.mp s.2)⟩)

@[simp]
theorem mem_allPolyBase {base : Finset (LRel R n)} (Q : PolyBase base) :
    Q ∈ allPolyBase base := by
  classical
  dsimp [allPolyBase]
  by_cases hQ : Q.1 = ⊥
  · rw [show Q = ⟨⊥, hasBase_bot base⟩ from Subtype.ext hQ]
    exact Finset.mem_insert_self _ _
  · obtain ⟨I, hI, hQI⟩ := hasBase_iff.mp Q.2 hQ
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
    exact ⟨⟨I, Finset.mem_powerset.mpr hI⟩, Finset.mem_attach _ _, Subtype.ext hQI.symm⟩

/-- The finite set `pb_face_set P` of elements of `PolyBase base` contained in `P`. -/
noncomputable def pbFaceSet {base : Finset (LRel R n)} (P : PolyBase base) :
    Finset (PolyBase base) :=
  (allPolyBase base).filter fun Q ↦ Q.1 ≤ P.1

theorem pbFaceSet_def {base : Finset (LRel R n)} (P : PolyBase base) :
    pbFaceSet P = (allPolyBase base).filter fun Q ↦ Q.1 ≤ P.1 := by
  rfl

@[simp, grind =]
theorem mem_pbFaceSet_iff {base : Finset (LRel R n)} {P Q : PolyBase base} :
    Q ∈ pbFaceSet P ↔ Q.1 ≤ P.1 := by
  simp [pbFaceSet_def, mem_allPolyBase]

end AmbientBaseRing

section AmbientBaseField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma argmin_polyOfBase_hasBase (B : Finset (LRel R n)) (c : Fin n → R) :
    HasBase B (argmin (polyOfBase B) c) := by
  classical
  rw [hasBase_iff]
  intro hne
  obtain ⟨xStar, hxStar⟩ := Polyhedron.ne_bot_iff_nonempty.mp hne
  obtain ⟨hxStarB, hopt⟩ := mem_argmin_iff.mp hxStar
  obtain ⟨w, hw, hwc, hwb, _⟩ := polyOfBase_strong_duality_of_optimal hxStarB hopt
  let J : Finset (LRel R n) := B.filter fun e ↦ 0 < w e
  refine ⟨J, Finset.filter_subset _ B, ?_⟩
  have hdiff : ∀ x : Fin n → R,
      c ⬝ᵥ x - c ⬝ᵥ xStar = ∑ e ∈ B, w e * (e.1 ⬝ᵥ x - e.2) := by
    intro x
    have hcx : c ⬝ᵥ x = ∑ e ∈ B, w e * (e.1 ⬝ᵥ x) := by
      rw [← hwc]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦
        (Finset.mul_sum Finset.univ (fun j ↦ e.1 j * x j) (w e)).symm
    rw [hcx, ← hwb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ (mul_sub (w e) (e.1 ⬝ᵥ x) e.2).symm
  ext x
  rw [mem_argmin_iff, mem_polyOfBaseEq_iff, mem_polyOfBase_iff]
  refine and_congr_right fun hxB ↦ ?_
  have hnonneg : ∀ e ∈ B, 0 ≤ w e * (e.1 ⬝ᵥ x - e.2) := fun e he ↦
    mul_nonneg (hw e he) (sub_nonneg.mpr (hxB e he))
  constructor
  · intro hxmin e heJ
    obtain ⟨heB, hwe⟩ := Finset.mem_filter.mp heJ
    have hsum0 : ∑ d ∈ B, w d * (d.1 ⬝ᵥ x - d.2) = 0 := by
      rw [← hdiff x,
        le_antisymm (hxmin xStar hxStarB) (hopt x (mem_polyOfBase_iff.mpr hxB)), sub_self]
    have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 e heB
    exact sub_eq_zero.mp ((mul_eq_zero.mp he0).resolve_left hwe.ne')
  · intro hJ y hyB
    have hsum0 : ∑ d ∈ B, w d * (d.1 ⬝ᵥ x - d.2) = 0 := by
      refine Finset.sum_eq_zero fun d hdB ↦ ?_
      rcases lt_or_eq_of_le (hw d hdB) with hwd | hwd
      · rw [hJ d (Finset.mem_filter.mpr ⟨hdB, hwd⟩), sub_self, mul_zero]
      · rw [← hwd, zero_mul]
    exact (sub_eq_zero.mp ((hdiff x).trans hsum0)).le.trans (hopt y hyB)

/-- Closure of `HasBase base` under taking linear minimizers `argmin P c` (`argmin_baseP`). -/
theorem argmin_baseP {base : Finset (LRel R n)} {P : Polyhedron R n}
    (hP : HasBase base P) (c : Fin n → R) : HasBase base (argmin P c) := by
  classical
  rw [hasBase_iff]
  intro hne
  obtain ⟨I, hI, rfl⟩ := hasBase_iff.mp hP fun h ↦ hne (by simp [h])
  let B : Finset (LRel R n) := base ∪ I ∪ I.image (- ·)
  have hflat : polyOfBaseEq base I = polyOfBase B :=
    polyOfBaseEq_eq_polyOfBase_union_neg base I
  obtain ⟨J, hJB, hargB⟩ := hasBase_iff.mp (argmin_polyOfBase_hasBase B c) (hflat ▸ hne)
  let K : Finset (LRel R n) := I ∪ J.filter (· ∈ base)
  refine ⟨K, Finset.union_subset hI fun _ he ↦ (Finset.mem_filter.mp he).2, ?_⟩
  rw [hflat, hargB]
  ext x
  rw [mem_polyOfBaseEq_iff, mem_polyOfBaseEq_iff]
  constructor
  · rintro ⟨hxB, hxJ⟩
    have hxPI : x ∈ polyOfBaseEq base I := hflat.symm ▸ mem_polyOfBase_iff.mpr hxB
    obtain ⟨hxbase, hxI⟩ := mem_polyOfBaseEq_iff.mp hxPI
    refine ⟨hxbase, fun e heK ↦ ?_⟩
    rcases Finset.mem_union.mp heK with heI | heJ
    · exact hxI e heI
    · exact hxJ e (Finset.mem_filter.mp heJ).1
  · rintro ⟨hxbase, hxK⟩
    have hxI : ∀ d ∈ I, d.1 ⬝ᵥ x = d.2 := fun d hdI ↦ hxK d (Finset.mem_union_left _ hdI)
    have hxB : x ∈ polyOfBase B := hflat ▸ mem_polyOfBaseEq_iff.mpr ⟨hxbase, hxI⟩
    refine ⟨mem_polyOfBase_iff.mp hxB, fun e heJ ↦ ?_⟩
    rcases Finset.mem_union.mp (hJB heJ) with he_baseI | he_negI
    · rcases Finset.mem_union.mp he_baseI with he_base | heI
      · exact hxK e (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heJ, he_base⟩))
      · exact hxI e heI
    · obtain ⟨d, hdI, rfl⟩ := Finset.mem_image.mp he_negI
      simpa [neg_dotProduct] using congrArg Neg.neg (hxI d hdI)

/-- Every linear minimizer `argmin P.1 c` belongs to `pbFaceSet P` (`argmin_pb_face_set`). -/
theorem argmin_pb_face_set (base : Finset (LRel R n)) (P : PolyBase base) (c : Fin n → R) :
    (⟨argmin P.1 c, argmin_baseP P.2 c⟩ : PolyBase base) ∈ pbFaceSet P :=
  mem_pbFaceSet_iff.mpr (argmin_le P.1 c)

/-- Every nonempty element `Q ∈ pbFaceSet P` is of the form `argmin P.1 c` for some `c`
(`pb_faceP`). -/
theorem pb_faceP (base : Finset (LRel R n)) (P Q : PolyBase base)
    (hQ : Q ∈ pbFaceSet P) (hne : Q.1 ≠ ⊥) :
    ∃ c : Fin n → R, Q = ⟨argmin P.1 c, argmin_baseP P.2 c⟩ := by
  have hQP : Q.1 ≤ P.1 := mem_pbFaceSet_iff.mp hQ
  obtain ⟨I, hI, hQI⟩ := hasBase_iff.mp Q.2 hne
  obtain ⟨IP, _, hPI⟩ := hasBase_iff.mp P.2 fun h ↦ hne (le_bot_iff.mp (h ▸ hQP))
  have hP_base : P.1 ≤ polyOfBase base := hPI ▸ polyOfBaseEq_le_polyOfBase base IP
  obtain ⟨xStar, hxStarQ⟩ := Polyhedron.ne_bot_iff_nonempty.mp hne
  have hxStarP : xStar ∈ P.1 := hQP hxStarQ
  have hxStarI : ∀ e ∈ I, e.1 ⬝ᵥ xStar = e.2 := by
    rw [SetLike.mem_coe, hQI, mem_polyOfBaseEq_iff] at hxStarQ
    exact hxStarQ.2
  let c : Fin n → R := ∑ e ∈ I, e.1
  have hcx : ∀ x : Fin n → R, c ⬝ᵥ x = ∑ e ∈ I, e.1 ⬝ᵥ x := by
    intro x
    simp only [c, dotProduct, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hcxStar : c ⬝ᵥ xStar = ∑ e ∈ I, e.2 :=
    (hcx xStar).trans (Finset.sum_congr rfl fun e he ↦ hxStarI e he)
  refine ⟨c, Subtype.ext ?_⟩
  rw [hQI]; ext x
  rw [mem_polyOfBaseEq_iff, mem_argmin_iff]
  constructor
  · rintro ⟨hxbase, hxI⟩
    have hxQ : x ∈ Q.1 := by rw [hQI, mem_polyOfBaseEq_iff]; exact ⟨hxbase, hxI⟩
    refine ⟨hQP hxQ, fun y hyP ↦ ?_⟩
    rw [hcx x, hcx y]
    exact (Finset.sum_congr rfl fun e he ↦ hxI e he).trans_le
      (Finset.sum_le_sum fun e he ↦ (mem_polyOfBase_iff.mp (hP_base hyP)) e (hI he))
  · rintro ⟨hxP, hxmin⟩
    have hxbase : ∀ e ∈ base, e.2 ≤ e.1 ⬝ᵥ x := mem_polyOfBase_iff.mp (hP_base hxP)
    refine ⟨hxbase, fun e heI ↦ ?_⟩
    have hle : ∑ d ∈ I, d.1 ⬝ᵥ x ≤ ∑ d ∈ I, d.2 := by
      rw [← hcx x, ← hcxStar]; exact hxmin xStar hxStarP
    have hge : ∑ d ∈ I, d.2 ≤ ∑ d ∈ I, d.1 ⬝ᵥ x :=
      Finset.sum_le_sum fun d hd ↦ hxbase d (hI hd)
    exact ((Finset.sum_eq_sum_iff_of_le fun d hd ↦ hxbase d (hI hd)).mp
      (le_antisymm hge hle) e heI).symm

/-- Equivalence between fiberwise face membership `Q ∈ pbFaceSet P` and the intrinsic face
predicate `IsFace P.1 Q.1`. -/
theorem mem_pbFaceSet_iff_isFace {base : Finset (LRel R n)} {P Q : PolyBase base} :
    Q ∈ pbFaceSet P ↔ IsFace P.1 Q.1 := by
  refine ⟨fun hQ ↦ ?_, fun h ↦ mem_pbFaceSet_iff.mpr h.le⟩
  by_cases hne : Q.1 = ⊥
  · rw [hne]; exact isFace_bot P.1
  · obtain ⟨c, hc⟩ := pb_faceP base P Q hQ hne
    rw [congrArg Subtype.val hc]
    exact isFace_argmin P.1 c

end AmbientBaseField

/-! ### Section 2.3: Representation-Independent `faceSet` and Ambient Base Elimination -/

section ReprBaseDefs

variable {R : Type*} [Semiring R] [LE R] {n : ℕ}

/-- Canonical ambient inequality base `\repr_base P` chosen for any `P : Polyhedron R n`. -/
noncomputable def reprBase (P : Polyhedron R n) : Finset (LRel R n) :=
  (exists_finset_polyOfBase P).choose

theorem reprBase_def (P : Polyhedron R n) :
    reprBase P = (exists_finset_polyOfBase P).choose := by rfl

theorem polyOfBase_reprBase (P : Polyhedron R n) : polyOfBase (reprBase P) = P :=
  (exists_finset_polyOfBase P).choose_spec.symm

end ReprBaseDefs

section ReprPolyDefs

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

theorem hasBase_reprBase (P : Polyhedron R n) : HasBase (reprBase P) P := by
  have h := hasBase_polyOfBase (reprBase P)
  rwa [polyOfBase_reprBase P] at h

/-- Canonical fiber representative `\repr P : PolyBase (reprBase P)` with underlying polyhedron
`P`. -/
noncomputable def reprPoly (P : Polyhedron R n) : PolyBase (reprBase P) :=
  ⟨P, hasBase_reprBase P⟩

theorem reprPoly_def (P : Polyhedron R n) : reprPoly P = ⟨P, hasBase_reprBase P⟩ := by rfl

@[simp]
theorem reprPoly_val (P : Polyhedron R n) : (reprPoly P).1 = P := by rfl

/-- The finite set `faceSet P` of all faces (including `⊥`) of a polyhedron `P : Polyhedron R n`.
-/
noncomputable def faceSet (P : Polyhedron R n) : Finset (Polyhedron R n) :=
  (pbFaceSet (reprPoly P)).image Subtype.val

theorem faceSet_def (P : Polyhedron R n) :
    faceSet P = (pbFaceSet (reprPoly P)).image Subtype.val := by rfl

/-- Ambient base elimination principle (`polybW`): to prove a property `Pt P` for all polyhedra
`P`, it suffices to prove `Pt Q.1` for every ambient base `base` and `Q : PolyBase base`. -/
theorem polybW {Pt : Polyhedron R n → Prop}
    (h : ∀ (base : Finset (LRel R n)) (Q : PolyBase base), Pt Q.1)
    (P : Polyhedron R n) : Pt P :=
  reprPoly_val P ▸ h (reprBase P) (reprPoly P)

end ReprPolyDefs

section SigmaPolyBaseQuotient

/-- Setoid on the dependent sum `Σ base, PolyBase base` identifying two ambient-base
polyhedra whenever their underlying `Polyhedron R n` values agree (`journalR.tex` line 402). -/
def sigmaPolyBaseSetoid (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    Setoid ((base : Finset (LRel R n)) × PolyBase base) where
  r p q := p.2.1 = q.2.1
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Explicit equivalence between the quotient of `Σ base, PolyBase base` by underlying-polyhedron
equality and `Polyhedron R n` (`journalR.tex` line 402). -/
noncomputable def quotientSigmaPolyBaseEquivPolyhedron (R : Type*)
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (n : ℕ) :
    Quotient (sigmaPolyBaseSetoid R n) ≃ Polyhedron R n where
  toFun := Quotient.lift (fun p ↦ p.2.1) fun _ _ h ↦ h
  invFun P := Quotient.mk (sigmaPolyBaseSetoid R n) ⟨reprBase P, reprPoly P⟩
  left_inv := Quotient.ind fun p ↦ Quotient.sound (reprPoly_val p.2.1)
  right_inv P := reprPoly_val P

@[simp]
theorem quotientSigmaPolyBaseEquivPolyhedron_mk {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {base : Finset (LRel R n)} (Q : PolyBase base) :
    quotientSigmaPolyBaseEquivPolyhedron R n
      (Quotient.mk (sigmaPolyBaseSetoid R n) ⟨base, Q⟩) = Q.1 := by
  rfl

end SigmaPolyBaseQuotient

section FaceSetAPI

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma mem_image_pbFaceSet_iff_isFace {base : Finset (LRel R n)} {P : PolyBase base}
    {F : Polyhedron R n} :
    F ∈ (pbFaceSet P).image Subtype.val ↔ IsFace P.1 F := by
  rw [Finset.mem_image]
  refine ⟨fun ⟨Q, hQ, hval⟩ ↦ hval ▸ mem_pbFaceSet_iff_isFace.mp hQ, fun hF ↦ ?_⟩
  rcases isFace_iff_eq_bot_or_exists_argmin.mp hF with rfl | ⟨c, rfl⟩
  · exact ⟨⟨⊥, hasBase_bot base⟩, mem_pbFaceSet_iff.mpr bot_le, rfl⟩
  · exact ⟨⟨argmin P.1 c, argmin_baseP P.2 c⟩, argmin_pb_face_set base P c, rfl⟩

/-- Representation independence of `faceSet`: for any ambient base `base` and `P : PolyBase base`,
`faceSet P.1` coincides with the projection of `pbFaceSet P` (`face_set_morph`). -/
theorem face_set_morph (base : Finset (LRel R n)) (P : PolyBase base) :
    faceSet P.1 = (pbFaceSet P).image Subtype.val := by
  ext F
  rw [faceSet_def, mem_image_pbFaceSet_iff_isFace, reprPoly_val, mem_image_pbFaceSet_iff_isFace]

@[simp, grind =]
theorem mem_faceSet_iff {P F : Polyhedron R n} : F ∈ faceSet P ↔ IsFace P F := by
  rw [faceSet_def, mem_image_pbFaceSet_iff_isFace, reprPoly_val]

/-- Membership in `faceSet P.1` for `P : PolyBase base` via existence of a subtype lift in
`PolyBase base`. -/
theorem mem_faceSet_polyBase_iff {base : Finset (LRel R n)} {P : PolyBase base}
    {F : Polyhedron R n} :
    F ∈ faceSet P.1 ↔ ∃ Q : PolyBase base, Q.1 = F ∧ Q.1 ≤ P.1 := by
  rw [face_set_morph, Finset.mem_image]
  exact exists_congr fun Q ↦ by rw [mem_pbFaceSet_iff, and_comm]

/-- The intersection of two faces of `P` is a face of `P` (`face_set_polyI`). -/
theorem face_set_polyI {P Q₁ Q₂ : Polyhedron R n}
    (h₁ : Q₁ ∈ faceSet P) (h₂ : Q₂ ∈ faceSet P) : Q₁ ⊓ Q₂ ∈ faceSet P := by
  refine polybW
    (Pt := fun P ↦ ∀ Q₁ Q₂, Q₁ ∈ faceSet P → Q₂ ∈ faceSet P → Q₁ ⊓ Q₂ ∈ faceSet P)
    (fun base P Q₁ Q₂ h₁ h₂ ↦ ?_) P Q₁ Q₂ h₁ h₂
  obtain ⟨Q₁', rfl, h₁'⟩ := mem_faceSet_polyBase_iff.mp h₁
  obtain ⟨Q₂', rfl, _⟩ := mem_faceSet_polyBase_iff.mp h₂
  exact mem_faceSet_polyBase_iff.mpr
    ⟨⟨Q₁'.1 ⊓ Q₂'.1, Q₁'.2.inf Q₂'.2⟩, rfl, inf_le_of_left_le h₁'⟩

/-- The empty polyhedron `⊥` belongs to `faceSet P`. -/
theorem bot_mem_faceSet (P : Polyhedron R n) : ⊥ ∈ faceSet P :=
  mem_faceSet_iff.mpr (isFace_bot P)

/-- Every polyhedron `P` belongs to its own `faceSet P`. -/
theorem self_mem_faceSet (P : Polyhedron R n) : P ∈ faceSet P :=
  mem_faceSet_iff.mpr (isFace_self P)

/-- Every member of `faceSet P` is contained in `P`. -/
theorem le_of_mem_faceSet {P F : Polyhedron R n} (h : F ∈ faceSet P) : F ≤ P :=
  (mem_faceSet_iff.mp h).le

/-- Every linear minimizer `argmin P c` belongs to `faceSet P`. -/
theorem argmin_mem_faceSet (P : Polyhedron R n) (c : Fin n → R) : argmin P c ∈ faceSet P :=
  mem_faceSet_iff.mpr (isFace_argmin P c)

/-- Every nonempty face `F ∈ faceSet P` is of the form `argmin P c` for some objective `c`
(`face_argmin`). -/
theorem face_argmin {P F : Polyhedron R n} (hF : F ∈ faceSet P) (hne : F ≠ ⊥) :
    ∃ c : Fin n → R, F = argmin P c := by
  rcases isFace_iff_eq_bot_or_exists_argmin.mp (mem_faceSet_iff.mp hF) with rfl | hc
  · exact False.elim (hne rfl)
  · exact hc

/-- Transitivity of `faceSet`: a face of a face of `P` belongs to `faceSet P`. -/
theorem faceSet_trans {P F G : Polyhedron R n} (hPF : F ∈ faceSet P) (hFG : G ∈ faceSet F) :
    G ∈ faceSet P :=
  mem_faceSet_iff.mpr ((mem_faceSet_iff.mp hPF).trans (mem_faceSet_iff.mp hFG))

/-- If `F` and `Q` are faces of `P` with `Q ≤ F`, then `Q` is a face of `F` (`face_set_of_face`).
-/
theorem face_set_of_face {P F Q : Polyhedron R n}
    (hF : F ∈ faceSet P) (hQ : Q ∈ faceSet P) (hQF : Q ≤ F) : Q ∈ faceSet F := by
  refine polybW
    (Pt := fun P ↦ ∀ F Q, F ∈ faceSet P → Q ∈ faceSet P → Q ≤ F → Q ∈ faceSet F)
    (fun base P F Q hF hQ hQF ↦ ?_) P F Q hF hQ hQF
  obtain ⟨F', rfl, _⟩ := mem_faceSet_polyBase_iff.mp hF
  obtain ⟨Q', rfl, _⟩ := mem_faceSet_polyBase_iff.mp hQ
  exact mem_faceSet_polyBase_iff.mpr ⟨Q', rfl, hQF⟩

/-- For any face `F ∈ faceSet P`, `faceSet F` consists of the faces of `P` contained in `F`. -/
theorem faceSet_eq_filter_of_mem_faceSet {P F : Polyhedron R n} (hF : F ∈ faceSet P) :
    faceSet F = (faceSet P).filter (· ≤ F) := by
  ext Q
  rw [Finset.mem_filter]
  exact ⟨fun hQF ↦ ⟨faceSet_trans hF hQF, le_of_mem_faceSet hQF⟩,
    fun ⟨hQP, hQF⟩ ↦ face_set_of_face hF hQP hQF⟩

/-- Every face of a bounded polyhedron is bounded. -/
theorem isBoundedPoly_of_mem_faceSet {P F : Polyhedron R n} (hP : IsBoundedPoly P)
    (hF : F ∈ faceSet P) : IsBoundedPoly F :=
  hP.mono (le_of_mem_faceSet hF)

end FaceSetAPI

end Papers.arxiv_2104_15021

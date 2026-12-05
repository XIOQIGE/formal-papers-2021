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

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Dimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2104_15021.Faces
public import Papers.arxiv_2104_15021.Operations
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Active Inequalities, Affine Hull, Dimension, and Facets of Polyhedra

Section 3 (and `face_hullI` from Section 4.1) of Allamigeon, Katz, and Strub, *Formalizing the
Face Lattice of Polyhedra* (`arXiv:2104.15021`, `journalR.tex` lines 435–554, 725, 727–729), proved
under standard Lean axioms: `active`, `affineOfSubmodule`, `affineToPoly`, `pbHull`, `hull`,
`relintPt`, `face_hullI`, `adim`, `pdim`, `dim2P`, `dim1P`, `dim_hp`, `NonRedundant`, `activeU1`,
`dim_facet`, `IsFacet`, and `facetP`.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

section ActiveInequalities

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Classical decidability of strict inclusion `<` on `Polyhedron R n`. -/
noncomputable instance instDecidableRelLtPolyhedron :
    DecidableRel ((· < ·) : Polyhedron R n → Polyhedron R n → Prop) :=
  fun _ _ ↦ Classical.propDecidable _

/-- Finite set `{eq P}` of active inequalities of `P : PolyBase base` (`Definition active`). -/
noncomputable def active {base : Finset (LRel R n)} (P : PolyBase base) : Finset (LRel R n) :=
  (base.powerset.filter fun I ↦ P.1 ≤ polyOfBaseEq base I).biUnion id

/-- Defining formula for `active`. -/
theorem active_def {base : Finset (LRel R n)} (P : PolyBase base) :
    active P = (base.powerset.filter fun I ↦ P.1 ≤ polyOfBaseEq base I).biUnion id := by rfl

/-- Every element `P : PolyBase base` is contained in `polyOfBase base`. -/
theorem polyBase_le_polyOfBase {base : Finset (LRel R n)} (P : PolyBase base) :
    P.1 ≤ polyOfBase base := by
  by_cases hne : P.1 = ⊥
  · exact hne ▸ bot_le
  · obtain ⟨I, _, hPI⟩ := hasBase_iff.mp P.2 hne; exact hPI ▸ polyOfBaseEq_le_polyOfBase base I

/-- Every active inequality of `P : PolyBase base` belongs to the ambient `base`. -/
theorem active_subset_base {base : Finset (LRel R n)} (P : PolyBase base) : active P ⊆ base := by
  intro e he; obtain ⟨I, hI, heI⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1 heI

/-- An element `e ∈ base` lies in `active P` iff `P.1 ≤ hp e` (`Lemma in_active`). -/
theorem in_active {base : Finset (LRel R n)} (P : PolyBase base) {e : LRel R n} (he : e ∈ base) :
    e ∈ active P ↔ P.1 ≤ hp e := by
  rw [active_def, Finset.mem_biUnion]
  refine ⟨fun ⟨I, hI, heI⟩ x hx ↦ (in_hp e x).mpr
    ((mem_polyOfBaseEq_iff.mp ((Finset.mem_filter.mp hI).2 hx)).2 e heI), fun hPhp ↦
    ⟨{e}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),
      fun x hx ↦ mem_polyOfBaseEq_iff.mpr ⟨mem_polyOfBase_iff.mp (polyBase_le_polyOfBase P hx),
        fun d hd ↦ (Finset.mem_singleton.mp hd) ▸ (in_hp e x).mp (hPhp hx)⟩⟩,
      Finset.mem_singleton_self e⟩⟩

/-- `active P` filters `base` by inequalities holding with equality on `P`. -/
theorem active_eq_filter {base : Finset (LRel R n)} (P : PolyBase base) :
    active P = base.filter fun e ↦ P.1 ≤ hp e := by
  ext e; rw [Finset.mem_filter]
  exact ⟨fun he ↦ ⟨active_subset_base P he, (in_active P (active_subset_base P he)).mp he⟩,
    fun ⟨he, hle⟩ ↦ (in_active P he).mpr hle⟩

/-- On the empty polyhedron `⊥`, every inequality in `base` is active. -/
@[simp] theorem active_bot (base : Finset (LRel R n)) :
    active (⟨⊥, hasBase_bot base⟩ : PolyBase base) = base := by
  rw [active_eq_filter]; exact Finset.filter_true_of_mem fun _ _ ↦ bot_le

/-- Any nonempty `P : PolyBase base` equals `polyOfBaseEq base (active P)`. -/
theorem eq_polyOfBaseEq_active {base : Finset (LRel R n)} (P : PolyBase base) (hne : P.1 ≠ ⊥) :
    P.1 = polyOfBaseEq base (active P) := by
  obtain ⟨I, hI, hPI⟩ := hasBase_iff.mp P.2 hne
  exact le_antisymm (fun x hx ↦ mem_polyOfBaseEq_iff.mpr
    ⟨mem_polyOfBase_iff.mp (polyBase_le_polyOfBase P hx), fun e he ↦
      (in_hp e x).mp ((in_active P (active_subset_base P he)).mp he hx)⟩)
    (hPI ▸ polyOfBaseEq_anti_right fun e he ↦ Finset.mem_biUnion.mpr
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI, hPI.le⟩, he⟩)

/-- Any equality set `I ⊆ base` representing `P` is contained in `active P`. -/
theorem subset_active_of_eq_polyOfBaseEq {base I : Finset (LRel R n)} (P : PolyBase base)
    (hI : I ⊆ base) (hEq : P.1 = polyOfBaseEq base I) : I ⊆ active P := fun _ he ↦
  Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI, hEq.le⟩, he⟩

/-- Active inequality sets are antitone with respect to polyhedron inclusion. -/
theorem active_anti {base : Finset (LRel R n)} {P Q : PolyBase base} (h : P.1 ≤ Q.1) :
    active Q ⊆ active P := fun _ he ↦
  (in_active P (active_subset_base Q he)).mpr
    (h.trans ((in_active Q (active_subset_base Q he)).mp he))

end ActiveInequalities

section AffineHull

variable {R : Type*} [Field R] {n : ℕ}

/-- Affine subspace `[affine U]` defined by equations `e.1 ⬝ᵥ x = e.2` for all `e ∈ U`. -/
noncomputable def affineOfSubmodule (U : Submodule R (LRel R n)) :
    AffineSubspace R (Fin n → R) where
  carrier := {x : Fin n → R | ∀ e ∈ U, e.1 ⬝ᵥ x = e.2}
  smul_vsub_vadd_mem' c x₁ x₂ x₃ hx₁ hx₂ hx₃ e he := by
    simp only [vadd_eq_add, vsub_eq_sub, dotProduct_add, dotProduct_smul, dotProduct_sub,
      smul_eq_mul, hx₁ e he, hx₂ e he, hx₃ e he, sub_self, mul_zero, zero_add]

/-- Membership characterization for `affineOfSubmodule U` (`Lemma in_affineP`). -/
@[simp, grind =] theorem in_affineP (U : Submodule R (LRel R n)) (x : Fin n → R) :
    x ∈ affineOfSubmodule U ↔ ∀ e ∈ U, e.1 ⬝ᵥ x = e.2 := by rfl

private lemma mem_affineOfSubmodule_span_iff (S : Set (LRel R n)) (x : Fin n → R) :
    x ∈ affineOfSubmodule (Submodule.span R S) ↔ ∀ e ∈ S, e.1 ⬝ᵥ x = e.2 := by
  rw [in_affineP]; refine ⟨fun h e he ↦ h e (Submodule.subset_span he), fun h e he ↦ ?_⟩
  induction he using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add _ _ _ _ ha hb => simp [add_dotProduct, ha, hb]
  | smul _ _ _ ha => simp [smul_dotProduct, ha]

/-- Direction space of a nonempty `affineOfSubmodule U`. -/
theorem mem_direction_affineOfSubmodule {U : Submodule R (LRel R n)}
    (hne : (affineOfSubmodule U : Set (Fin n → R)).Nonempty) (d : Fin n → R) :
    d ∈ (affineOfSubmodule U).direction ↔ ∀ e ∈ U, e.1 ⬝ᵥ d = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne; rw [← AffineSubspace.vadd_mem_iff_mem_direction d hx₀, in_affineP]
  exact forall₂_congr fun e he ↦ by
    simp only [vadd_eq_add, dotProduct_add, (in_affineP U x₀).mp hx₀ e he, add_eq_right]

variable [LinearOrder R] [IsStrictOrderedRing R]

private lemma isPolyhedronSet_affineSubspace (V : AffineSubspace R (Fin n → R)) :
    IsPolyhedronSet R (V : Set (Fin n → R)) := by
  rw [isPolyhedronSet_iff]
  rcases AffineSubspace.eq_bot_or_nonempty V with rfl | ⟨x₀, hx₀⟩
  · obtain ⟨H, hH⟩ := (⊥ : Polyhedron R n).exists_hpoly
    exact ⟨H, by rw [hH, coe_bot_polyhedron, AffineSubspace.bot_coe]⟩
  · let W := V.direction.dualAnnihilator
    let b := Module.Basis.ofVectorSpace R W
    let _ := (Module.Basis.finite_ofVectorSpaceIndex_of_rank_lt_aleph0
      (Module.rank_lt_aleph0 R W)).fintype
    let eqv := dotProductEquiv R (Fin n)
    let Q : Polyhedron R n := Finset.univ.inf fun i ↦ hp (eqv.symm (b i).1, (b i).1 x₀)
    obtain ⟨H, hH⟩ := Q.exists_hpoly
    refine ⟨H, hH.trans (Set.ext fun x ↦ ?_)⟩
    have hb_iff : (∀ i, (b i).1 (x - x₀) = 0) ↔ ∀ φ ∈ W, φ (x - x₀) = 0 := by
      refine ⟨fun h φ hφ ↦ ?_, fun h i ↦ h (b i).1 (b i).2⟩
      have hv : (⟨φ, hφ⟩ : W) ∈ Submodule.span R (Set.range b) := b.span_eq ▸ Submodule.mem_top
      have hpred : ∀ v : W, v ∈ Submodule.span R (Set.range b) → v.1 (x - x₀) = 0 := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact h i
        | zero => simp
        | add u₁ u₂ _ _ hu₁ hu₂ => change (u₁.1 + u₂.1) (x - x₀) = 0; simp [hu₁, hu₂]
        | smul c u _ hu => change (c • u.1) (x - x₀) = 0; simp [hu]
      exact hpred ⟨φ, hφ⟩ hv
    change x ∈ Q ↔ x ∈ V; dsimp only [Q]; rw [mem_finset_inf_polyhedron]
    simp only [Finset.mem_univ, forall_true_left, in_hp]
    have hsub : (∀ i, eqv.symm (b i).1 ⬝ᵥ x = (b i).1 x₀) ↔ ∀ i, (b i).1 (x - x₀) = 0 :=
      forall_congr' fun i ↦ by
        change eqv (eqv.symm (b i).1) x = (b i).1 x₀ ↔ _
        rw [eqv.apply_symm_apply, map_sub, sub_eq_zero]
    rw [hsub, hb_iff, Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x

/-- Coercion from `AffineSubspace R (Fin n → R)` to `Polyhedron R n` (`V%:PH`). -/
noncomputable def affineToPoly (V : AffineSubspace R (Fin n → R)) : Polyhedron R n :=
  ⟨(V : Set (Fin n → R)), isPolyhedronSet_affineSubspace V⟩

/-- Underlying set of `affineToPoly V`. -/
@[simp] theorem coe_affineToPoly (V : AffineSubspace R (Fin n → R)) :
    (affineToPoly V : Set (Fin n → R)) = (V : Set (Fin n → R)) := by rfl

/-- Membership in `affineToPoly V` coincides with membership in `V`. -/
@[simp, grind =] theorem mem_affineToPoly_iff {V : AffineSubspace R (Fin n → R)} {x : Fin n → R} :
    x ∈ affineToPoly V ↔ x ∈ V := by rfl

/-- The empty affine subspace maps to `⊥`. -/
@[simp] theorem affineToPoly_bot : affineToPoly (⊥ : AffineSubspace R (Fin n → R)) = ⊥ :=
  SetLike.coe_injective (by simp)

/-- The full affine space maps to `⊤`. -/
@[simp] theorem affineToPoly_top : affineToPoly (⊤ : AffineSubspace R (Fin n → R)) = ⊤ :=
  SetLike.coe_injective (by simp)

private lemma affineToPoly_mono {V₁ V₂ : AffineSubspace R (Fin n → R)} (h : V₁ ≤ V₂) :
    affineToPoly V₁ ≤ affineToPoly V₂ := fun _ hx ↦ h hx

/-- Affine hull `pbHull P` of `P : PolyBase base` (`Definition pb_hull`). -/
noncomputable def pbHull {base : Finset (LRel R n)} (P : PolyBase base) :
    AffineSubspace R (Fin n → R) :=
  if ⊥ < P.1 then affineOfSubmodule (Submodule.span R (active P : Set (LRel R n))) else ⊥

/-- Defining formula for `pbHull`. -/
theorem pbHull_def {base : Finset (LRel R n)} (P : PolyBase base) : pbHull P =
    if ⊥ < P.1 then affineOfSubmodule (Submodule.span R (active P : Set (LRel R n))) else ⊥ := by
  rfl

/-- Representation-independent affine hull `hull P` (`Definition hull`). -/
noncomputable def hull (P : Polyhedron R n) : AffineSubspace R (Fin n → R) := pbHull (reprPoly P)

/-- Defining formula for `hull`. -/
theorem hull_def (P : Polyhedron R n) : hull P = pbHull (reprPoly P) := by rfl

/-- Every `P : PolyBase base` is contained in its `pbHull P` (`Lemma pb_hull_subset`). -/
theorem pb_hull_subset {base : Finset (LRel R n)} (P : PolyBase base) :
    P.1 ≤ affineToPoly (pbHull P) := by
  rw [pbHull_def]; split_ifs with hbot
  · exact fun x hx ↦ (mem_affineOfSubmodule_span_iff _ x).mpr fun e he ↦
      (in_hp e x).mp ((in_active P (active_subset_base P he)).mp he hx)
  · rw [bot_lt_iff_ne_bot, not_not] at hbot; exact hbot ▸ bot_le

private lemma exists_strict_mem {base : Finset (LRel R n)} (P : PolyBase base)
    {e : LRel R n} (he : e ∈ base) (hnact : e ∉ active P) : ∃ y ∈ P.1, e.2 < e.1 ⬝ᵥ y := by
  have hnot : ¬ (P.1 ≤ hp e) := by rwa [← in_active P he]
  rw [Polyhedron.le_iff_subset, Set.not_subset] at hnot; obtain ⟨y, hyP, hynot⟩ := hnot
  exact ⟨y, hyP, lt_of_le_of_ne ((mem_polyOfBase_iff.mp (polyBase_le_polyOfBase P hyP)) e he)
    fun h ↦ hynot ((in_hp e y).mpr h.symm)⟩

/-- Relative interior point `relintPt P` of `P : PolyBase base` via inactive witnesses. -/
noncomputable def relintPt {base : Finset (LRel R n)} (P : PolyBase base) : Fin n → R :=
  if hne : P.1 ≠ ⊥ then
    let S := base \ active P
    if _hS : S.Nonempty then
      ((S.card : R)⁻¹) • ∑ e ∈ S, if he : e ∈ S then
        (exists_strict_mem P (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2).choose else 0
    else (Polyhedron.ne_bot_iff_nonempty.mp hne).some
  else 0

private lemma polyBase_ne_bot_of_mem_sdiff {base : Finset (LRel R n)} (P : PolyBase base)
    {e : LRel R n} (he : e ∈ base \ active P) : P.1 ≠ ⊥ := fun hbot ↦ by
  have hP : P = ⟨⊥, hasBase_bot base⟩ := Subtype.ext hbot
  exact (Finset.mem_sdiff.mp he).2 (by rw [hP, active_bot]; exact (Finset.mem_sdiff.mp he).1)

/-- Whenever `P` is nonempty, `relintPt P` belongs to `P`. -/
theorem relintPt_mem {base : Finset (LRel R n)} (P : PolyBase base) (hne : P.1 ≠ ⊥) :
    relintPt P ∈ P.1 := by
  dsimp only [relintPt]; rw [dite_eq_left hne]; split_ifs with hS
  · let y : LRel R n → (Fin n → R) := fun e ↦ if he : e ∈ base \ active P then
      (exists_strict_mem P (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2).choose else 0
    have hcm : (base \ active P).centerMass (fun _ ↦ (1 : R)) y ∈ P.1 := by
      refine P.1.convex.centerMass_mem (fun _ _ ↦ zero_le_one) ?_ fun d hd ↦ ?_
      · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact Nat.cast_pos.mpr hS.card_pos
      · dsimp only [y]; rw [dite_eq_left hd]
        exact (exists_strict_mem P (Finset.mem_sdiff.mp hd).1
          (Finset.mem_sdiff.mp hd).2).choose_spec.1
    simpa [Finset.centerMass, y] using hcm
  · exact (Polyhedron.ne_bot_iff_nonempty.mp hne).some_mem

/-- On every inactive inequality `e ∈ base \ active P`, `e.2 < e.1 ⬝ᵥ relintPt P`. -/
theorem relintPt_lt {base : Finset (LRel R n)} (P : PolyBase base) {e : LRel R n}
    (he : e ∈ base \ active P) : e.2 < e.1 ⬝ᵥ relintPt P := by
  obtain ⟨he_base, he_not⟩ := Finset.mem_sdiff.mp he
  have hne := polyBase_ne_bot_of_mem_sdiff P he
  have hS : (base \ active P).Nonempty := ⟨e, he⟩
  dsimp only [relintPt]; rw [dite_eq_left hne, dite_eq_left hS]
  let S := base \ active P
  let y : LRel R n → (Fin n → R) := fun d ↦ if hd : d ∈ S then
    (exists_strict_mem P (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd).2).choose else 0
  have hsum : (S.card : R) * e.2 < ∑ d ∈ S, e.1 ⬝ᵥ y d := by
    have hsum' : ∑ _ ∈ S, e.2 < ∑ d ∈ S, e.1 ⬝ᵥ y d :=
      Finset.sum_lt_sum (fun d hd ↦ (mem_polyOfBase_iff.mp (polyBase_le_polyOfBase P (by
        dsimp only [y]; rw [dite_eq_left hd]
        exact (exists_strict_mem P (Finset.mem_sdiff.mp hd).1
          (Finset.mem_sdiff.mp hd).2).choose_spec.1))) e he_base)
        ⟨e, he, by dsimp only [y]; rw [dite_eq_left he]
                   exact (exists_strict_mem P he_base he_not).choose_spec.2⟩
    simpa using hsum'
  have hk : (0 : R) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sum, ← mul_lt_mul_iff_right₀ hk, ← mul_assoc,
    mul_inv_cancel₀ hk.ne', one_mul]; exact hsum

/-- On every inactive inequality `e ∈ base \ active P`, `relintPt P ∉ hp e` (`Lemma relint_ptP`). -/
theorem relint_ptP {base : Finset (LRel R n)} (P : PolyBase base) {e : LRel R n}
    (he : e ∈ base \ active P) : relintPt P ∉ hp e := by
  rw [in_hp]; exact (relintPt_lt P he).ne'

/-- Universal property of `pbHull P` as the smallest affine subspace containing `P`
(`Lemma pb_hullP`). -/
theorem pb_hullP {base : Finset (LRel R n)} (P : PolyBase base)
    (V : AffineSubspace R (Fin n → R)) : P.1 ≤ affineToPoly V ↔ pbHull P ≤ V := by
  refine ⟨fun hPV ↦ ?_, fun hpbV ↦ (pb_hull_subset P).trans (affineToPoly_mono hpbV)⟩
  by_cases hne : P.1 = ⊥
  · rw [pbHull_def, ite_eq_right (by rw [hne]; exact lt_irrefl ⊥)]; exact bot_le
  · have hpb : pbHull P = affineOfSubmodule (Submodule.span R (active P : Set (LRel R n))) := by
      rw [pbHull_def, ite_eq_left (bot_lt_iff_ne_bot.mpr hne)]
    let z := relintPt P; have hzP : z ∈ P.1 := relintPt_mem P hne
    have hzpb : z ∈ pbHull P := pb_hull_subset P hzP
    refine AffineSubspace.le_of_direction_le (fun d hd ↦ ?_) ⟨z, hzpb, hPV hzP⟩
    rw [hpb, mem_direction_affineOfSubmodule ⟨z, hpb ▸ hzpb⟩] at hd
    have hd_act : ∀ e ∈ active P, e.1 ⬝ᵥ d = 0 := fun e he ↦ hd e (Submodule.subset_span he)
    let S := base \ active P
    let t : R := if hS : S.Nonempty then
      S.inf' hS fun e ↦ (e.1 ⬝ᵥ z - e.2) / (|e.1 ⬝ᵥ d| + 1) else 1
    have ht_pos : 0 < t := by
      dsimp only [t]; split_ifs with hS
      · rw [Finset.lt_inf'_iff]; exact fun e he ↦ div_pos (sub_pos.mpr (relintPt_lt P he))
          (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
      · exact zero_lt_one
    have hztdP : z + t • d ∈ P.1 := by
      rw [eq_polyOfBaseEq_active P hne, mem_polyOfBaseEq_iff]
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · by_cases he_act : e ∈ active P
        · have hze := (in_hp e z).mp ((in_active P he).mp he_act hzP)
          simp [dotProduct_add, dotProduct_smul, hze, hd_act e he_act]
        · have heS : e ∈ S := Finset.mem_sdiff.mpr ⟨he, he_act⟩
          have hle : t ≤ (e.1 ⬝ᵥ z - e.2) / (|e.1 ⬝ᵥ d| + 1) := by
            dsimp only [t]; rw [dite_eq_left ⟨e, heS⟩]; exact Finset.inf'_le _ heS
          have h1 := (le_div_iff₀ (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)).mp hle
          have h2 : t * (-(e.1 ⬝ᵥ d)) ≤ t * (|e.1 ⬝ᵥ d| + 1) :=
            mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one))
              ht_pos.le
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
      · have hze := (in_hp e z).mp ((in_active P (active_subset_base P he)).mp he hzP)
        simp [dotProduct_add, dotProduct_smul, hze, hd_act e he]
    have htd : t • d ∈ V.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hPV hztdP) (hPV hzP)
    simpa [smul_smul, ht_pos.ne'] using V.direction.smul_mem t⁻¹ htd

/-- Representation independence of `hull` (`Lemma hullE`). -/
theorem hullE {base : Finset (LRel R n)} (P : PolyBase base) : hull P.1 = pbHull P := by
  refine le_antisymm ?_ ?_
  · rw [hull_def, ← pb_hullP (reprPoly P.1) (pbHull P), reprPoly_val]; exact pb_hull_subset P
  · rw [← pb_hullP P (hull P.1), hull_def]
    have h := pb_hull_subset (reprPoly P.1); rwa [reprPoly_val] at h

/-- Characteristic property of `hull P` (`Lemma hullP`). -/
theorem hullP (P : Polyhedron R n) (V : AffineSubspace R (Fin n → R)) :
    P ≤ affineToPoly V ↔ hull P ≤ V := by simpa [hull_def] using pb_hullP (reprPoly P) V

/-- Every polyhedron `P` is contained in its affine hull `hull P`. -/
theorem le_affineToPoly_hull (P : Polyhedron R n) : P ≤ affineToPoly (hull P) :=
  (hullP P (hull P)).mpr le_rfl

/-- Bridge identifying `hull P` with Mathlib's `affineSpan R (P : Set (Fin n → R))`. -/
theorem hull_eq_affineSpan (P : Polyhedron R n) :
    hull P = affineSpan R (P : Set (Fin n → R)) :=
  le_antisymm ((hullP _ _).mp fun _ hx ↦ subset_affineSpan R _ hx)
    (affineSpan_le.mpr fun _ hx ↦ le_affineToPoly_hull P hx)

/-- The affine hull of `⊥` is `⊥`. -/
@[simp] theorem hull_bot : hull (⊥ : Polyhedron R n) = ⊥ := by
  rw [hull_eq_affineSpan, coe_bot_polyhedron, AffineSubspace.span_empty]

/-- The affine hull of `P` is `⊥` iff `P = ⊥`. -/
theorem hull_eq_bot_iff {P : Polyhedron R n} : hull P = ⊥ ↔ P = ⊥ := by
  rw [hull_eq_affineSpan, ← AffineSubspace.coe_eq_bot_iff, coe_affineSpan,
    ← Set.not_nonempty_iff_eq_empty, spanPoints_nonempty, Set.not_nonempty_iff_eq_empty,
    ← Polyhedron.eq_bot_iff]

/-- Monotonicity of `hull` with respect to polyhedron inclusion. -/
theorem hull_mono {P Q : Polyhedron R n} (h : P ≤ Q) : hull P ≤ hull Q :=
  (hullP P (hull Q)).mp (h.trans (le_affineToPoly_hull Q))

/-- Every face `F` of `P` equals `P ⊓ affineToPoly (hull F)` (`Lemma face_hullI`). -/
theorem face_hullI {P F : Polyhedron R n} (hF : F ∈ faceSet P) :
    F = P ⊓ affineToPoly (hull F) := by
  refine polybW (Pt := fun P ↦ ∀ F, F ∈ faceSet P → F = P ⊓ affineToPoly (hull F))
    (fun base P F hF ↦ ?_) P F hF
  obtain ⟨F', rfl, hFP⟩ := mem_faceSet_polyBase_iff.mp hF
  refine le_antisymm (le_inf hFP (le_affineToPoly_hull F'.1)) ?_
  by_cases hne : F'.1 = ⊥
  · rw [hne, hull_bot, affineToPoly_bot, inf_bot_eq]
  · rw [hullE F', pbHull_def, ite_eq_left (bot_lt_iff_ne_bot.mpr hne)]
    intro x ⟨hxP, hxH⟩; rw [eq_polyOfBaseEq_active F' hne, mem_polyOfBaseEq_iff]
    change x ∈ affineOfSubmodule (Submodule.span R (active F' : Set (LRel R n))) at hxH
    exact ⟨mem_polyOfBase_iff.mp (polyBase_le_polyOfBase P hxP),
      (mem_affineOfSubmodule_span_iff _ x).mp hxH⟩

end AffineHull

section AffineDimension

variable {R : Type*} [Field R] {n : ℕ}

/-- Dimension `adim V` of an affine subspace: `0` for `⊥`, else `finrank V.direction + 1`. -/
noncomputable def adim (V : AffineSubspace R (Fin n → R)) : ℕ := by
  classical exact if V = ⊥ then 0 else Module.finrank R V.direction + 1

/-- Dimension of the empty affine subspace `⊥`. -/
@[simp] theorem adim_bot : adim (⊥ : AffineSubspace R (Fin n → R)) = 0 := by classical simp [adim]

/-- Formula for `adim V` on a nonempty affine subspace `V ≠ ⊥`. -/
theorem adim_of_ne_bot {V : AffineSubspace R (Fin n → R)} (hV : V ≠ ⊥) :
    adim V = Module.finrank R V.direction + 1 := by classical simp [adim, hV]

/-- `adim V = 0` iff `V = ⊥`. -/
@[simp] theorem adim_eq_zero_iff {V : AffineSubspace R (Fin n → R)} : adim V = 0 ↔ V = ⊥ := by
  by_cases hV : V = ⊥ <;> simp [adim_of_ne_bot, hV]

/-- Dimension of the full affine space `⊤` is `n + 1`. -/
@[simp] theorem adim_top : adim (⊤ : AffineSubspace R (Fin n → R)) = n + 1 := by
  rw [adim_of_ne_bot (AffineSubspace.bot_ne_top R (Fin n → R) (Fin n → R)).symm,
    AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-- Monotonicity of `adim`. -/
theorem adim_mono {V₁ V₂ : AffineSubspace R (Fin n → R)} (h : V₁ ≤ V₂) : adim V₁ ≤ adim V₂ := by
  by_cases hV₁ : V₁ = ⊥
  · simp [hV₁]
  · rw [adim_of_ne_bot hV₁, adim_of_ne_bot (ne_bot_of_le_ne_bot hV₁ h)]
    exact Nat.succ_le_succ (Submodule.finrank_mono (AffineSubspace.direction_le h))

/-- Equality of comparable affine subspaces having equal `adim`. -/
theorem eq_of_le_of_adim_eq {V₁ V₂ : AffineSubspace R (Fin n → R)} (h : V₁ ≤ V₂)
    (hd : adim V₁ = adim V₂) : V₁ = V₂ := by
  by_cases hV₁ : V₁ = ⊥
  · rw [hV₁, adim_bot, eq_comm, adim_eq_zero_iff] at hd; rw [hV₁, hd]
  · rw [adim_of_ne_bot hV₁, adim_of_ne_bot (ne_bot_of_le_ne_bot hV₁ h), Nat.succ_inj] at hd
    exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h) hd)
      ((AffineSubspace.nonempty_iff_ne_bot V₁).mpr hV₁) h

end AffineDimension

section PolyDimension

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Dimension `pdim P` of a polyhedron `P : Polyhedron R n` (`\pdim P`). -/
noncomputable def pdim (P : Polyhedron R n) : ℕ := adim (hull P)

/-- Defining formula for `pdim`. -/
theorem pdim_def (P : Polyhedron R n) : pdim P = adim (hull P) := by rfl

/-- Dimension of the empty polyhedron `⊥` is `0`. -/
@[simp] theorem pdim_bot : pdim (⊥ : Polyhedron R n) = 0 := by rw [pdim_def, hull_bot, adim_bot]

/-- `pdim P = 0` iff `P = ⊥`. -/
@[simp] theorem pdim_eq_zero_iff {P : Polyhedron R n} : pdim P = 0 ↔ P = ⊥ := by
  rw [pdim_def, adim_eq_zero_iff, hull_eq_bot_iff]

/-- `0 < pdim P` iff `P ≠ ⊥`. -/
theorem pdim_pos_iff {P : Polyhedron R n} : 0 < pdim P ↔ P ≠ ⊥ :=
  Nat.pos_iff_ne_zero.trans pdim_eq_zero_iff.not

/-- Dimension of the full space polyhedron `⊤` is `n + 1`. -/
@[simp] theorem pdim_top : pdim (⊤ : Polyhedron R n) = n + 1 := by
  rw [pdim_def, hull_eq_affineSpan, coe_top_polyhedron, AffineSubspace.span_univ, adim_top]

/-- Upper bound `pdim P ≤ n + 1` for every polyhedron in `Fin n → R`. -/
theorem pdim_le (P : Polyhedron R n) : pdim P ≤ n + 1 :=
  (adim_mono (le_top : hull P ≤ ⊤)).trans_eq adim_top

/-- Monotonicity of `pdim` (`Lemma dimS`). -/
theorem dimS {P Q : Polyhedron R n} (h : P ≤ Q) : pdim P ≤ pdim Q := adim_mono (hull_mono h)

/-- Affine hull of a segment `segm x y` (`Lemma hull_line`). -/
theorem hull_line (x y : Fin n → R) :
    hull (segm x y) = AffineSubspace.mk' x (Submodule.span R {y - x}) := by
  refine le_antisymm ((hullP _ _).mp fun z hz ↦ ?_) ?_
  · rw [mem_segm_iff, segment_eq_image'] at hz; obtain ⟨t, _, rfl⟩ := hz
    rw [mem_affineToPoly_iff, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
  · refine AffineSubspace.le_of_direction_le ?_
      ⟨x, AffineSubspace.self_mem_mk' x _, le_affineToPoly_hull _ (left_mem_segm x y)⟩
    rw [AffineSubspace.direction_mk', Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction
      (le_affineToPoly_hull _ (right_mem_segm x y)) (le_affineToPoly_hull _ (left_mem_segm x y))

/-- Dimension formula for a segment (`Lemma dim_segm`). -/
theorem dim_segm (x y : Fin n → R) : pdim (segm x y) = (if x ≠ y then 1 else 0) + 1 := by
  have hne : hull (segm x y) ≠ ⊥ :=
    hull_eq_bot_iff.not.mpr (Polyhedron.ne_bot_iff_nonempty.mpr ⟨x, left_mem_segm x y⟩)
  rw [pdim_def, adim_of_ne_bot hne, hull_line, AffineSubspace.direction_mk']
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hxy),
      finrank_span_singleton (sub_ne_zero.mpr (Ne.symm hxy))]

/-- Every bounded `2`-dimensional polyhedron is a non-degenerate segment (`Lemma dim2P`). -/
theorem dim2P {P : Polyhedron R n} (hP : IsBoundedPoly P) (hd : pdim P = 2) :
    ∃ x y : Fin n → R, P = segm x y ∧ x ≠ y := by
  have hP_ne : P ≠ ⊥ := pdim_eq_zero_iff.not.mp (by omega)
  have hP_nonempty := Polyhedron.ne_bot_iff_nonempty.mp hP_ne
  have hfr : Module.finrank R (hull P).direction = 1 := by
    have := adim_of_ne_bot (hull_eq_bot_iff.not.mpr hP_ne); rw [← pdim_def, hd] at this; omega
  have hdir_ne : (hull P).direction ≠ ⊥ := fun hbot ↦
    Nat.zero_ne_one (by rwa [hbot, finrank_bot] at hfr)
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  have hspan : Submodule.span R {d} = (hull P).direction := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem))
    (by rw [finrank_span_singleton hd_ne, hfr])
  obtain ⟨x, hxP, hxmin⟩ := polyhedron_exists_optimal_of_isBounded hP hP_nonempty d
  obtain ⟨y, hyP, hymax'⟩ := polyhedron_exists_optimal_of_isBounded hP hP_nonempty (-d)
  have hymax : ∀ z ∈ P, d ⬝ᵥ z ≤ d ⬝ᵥ y := fun z hz ↦ by
    have h := hymax' z hz; rwa [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at h
  have hdd : 0 < d ⬝ᵥ d := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (d i))
    fun h ↦ hd_ne (dotProduct_self_eq_zero.mp h.symm)
  have hlt_xy : d ⬝ᵥ x < d ⬝ᵥ y := lt_of_le_of_ne (hxmin y hyP) fun heq ↦ by
    let V := affineOfSubmodule (Submodule.span R {(d, d ⬝ᵥ x)})
    have hPV : P ≤ affineToPoly V := fun z hz ↦ (mem_affineOfSubmodule_span_iff _ z).mpr
      fun e he ↦ (Set.mem_singleton_iff.mp he) ▸ le_antisymm (heq ▸ hymax z hz) (hxmin z hz)
    have hxdV := (hullP P V).mp hPV
      ((AffineSubspace.vadd_mem_iff_mem_direction d (le_affineToPoly_hull P hxP)).mpr hd_mem)
    have h0 := (mem_affineOfSubmodule_span_iff _ _).mp hxdV (d, d ⬝ᵥ x) (Set.mem_singleton _)
    rw [vadd_eq_add, dotProduct_add, add_eq_right] at h0; exact hdd.ne' h0
  refine ⟨x, y, le_antisymm (fun z hz ↦ ?_) (segm_le_iff.mpr ⟨hxP, hyP⟩),
    fun h ↦ hlt_xy.ne (h ▸ rfl)⟩
  have hzx := AffineSubspace.vsub_mem_direction
    (le_affineToPoly_hull P hz) (le_affineToPoly_hull P hxP)
  have hyx := AffineSubspace.vsub_mem_direction
    (le_affineToPoly_hull P hyP) (le_affineToPoly_hull P hxP)
  rw [vsub_eq_sub, ← hspan, Submodule.mem_span_singleton] at hzx hyx
  obtain ⟨s, hs_eq⟩ := hzx; obtain ⟨u, hu_eq⟩ := hyx
  have hu_pos : 0 < u := pos_of_mul_pos_left (by
    have h1 : 0 < d ⬝ᵥ (y - x) := by rw [dotProduct_sub, sub_pos]; exact hlt_xy
    rwa [← hu_eq, dotProduct_smul, smul_eq_mul] at h1) hdd.le
  have hs_nonneg : 0 ≤ s := nonneg_of_mul_nonneg_left (by
    have h1 : 0 ≤ d ⬝ᵥ (z - x) := by rw [dotProduct_sub, sub_nonneg]; exact hxmin z hz
    rwa [← hs_eq, dotProduct_smul, smul_eq_mul] at h1) hdd
  have hs_le_u : s ≤ u := sub_nonneg.mp (nonneg_of_mul_nonneg_left (by
    have h1 : 0 ≤ d ⬝ᵥ (y - x) - d ⬝ᵥ (z - x) := by
      rw [dotProduct_sub, dotProduct_sub]; linarith [hymax z hz]
    rwa [← hu_eq, ← hs_eq, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← sub_mul] at h1) hdd)
  rw [mem_segm_iff, segment_eq_image']
  refine ⟨s / u, ⟨div_nonneg hs_nonneg hu_pos.le, div_le_one_of_le₀ hs_le_u hu_pos.le⟩, ?_⟩
  dsimp only
  rw [← hu_eq, ← smul_assoc, smul_eq_mul, div_mul_cancel₀ s hu_pos.ne', hs_eq, add_sub_cancel]

/-- Dimension of a singleton point polyhedron (`Lemma dim_pt`). -/
@[simp] theorem dim_pt (x : Fin n → R) : pdim (pt x) = 1 := by rw [← segm_self, dim_segm]; simp

/-- A polyhedron has dimension `1` if and only if it is a singleton (`Lemma dim1P`). -/
theorem dim1P {P : Polyhedron R n} : pdim P = 1 ↔ ∃ x : Fin n → R, P = pt x := by
  refine ⟨fun hp_dim ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ dim_pt x⟩
  have hne : P ≠ ⊥ := pdim_eq_zero_iff.not.mp (by omega)
  obtain ⟨x, hx⟩ := Polyhedron.ne_bot_iff_nonempty.mp hne
  have hfr : Module.finrank R (hull P).direction = 0 := by
    have := adim_of_ne_bot (hull_eq_bot_iff.not.mpr hne); rw [← pdim_def, hp_dim] at this; omega
  have hsub := AffineSubspace.direction_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp hfr)
  refine ⟨x, Polyhedron.ext fun y ↦ ?_⟩; rw [mem_pt_iff]
  exact ⟨fun hy ↦ hsub (le_affineToPoly_hull P hy) (le_affineToPoly_hull P hx), fun h ↦ h ▸ hx⟩

/-- Dimension of a proper affine hyperplane (`Lemma dim_hp`). -/
theorem dim_hp {e : LRel R n} (he : e.1 ≠ 0) : pdim (hp e) = n := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, e.1 i ≠ 0 :=
    by_contra fun h ↦ he (funext (by push Not at h; exact h))
  let x₀ : Fin n → R := (e.2 / e.1 i) • Pi.single i 1
  have hx₀ : x₀ ∈ hp e := by
    rw [in_hp, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, div_mul_cancel₀ _ hi]
  let f : (Fin n → R) →ₗ[R] R :=
    { toFun := fun v ↦ e.1 ⬝ᵥ v, map_add' := dotProduct_add e.1,
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  have hf_ne : f ≠ 0 := fun h ↦ hi (by simpa [f] using LinearMap.congr_fun h (Pi.single i 1))
  have hhull : hull (hp e) = AffineSubspace.mk' x₀ (LinearMap.ker f) := by
    rw [hull_eq_affineSpan, (_ : (hp e : Set (Fin n → R)) =
      (AffineSubspace.mk' x₀ (LinearMap.ker f) : Set (Fin n → R))), AffineSubspace.affineSpan_coe]
    ext x; simp only [SetLike.mem_coe, in_hp, AffineSubspace.mem_mk', LinearMap.mem_ker,
      vsub_eq_sub, f, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sub, sub_eq_zero,
      (in_hp e x₀).mp hx₀]
  have hne : hull (hp e) ≠ ⊥ :=
    hull_eq_bot_iff.not.mpr (Polyhedron.ne_bot_iff_nonempty.mpr ⟨x₀, hx₀⟩)
  rw [pdim_def, adim_of_ne_bot hne, hhull, AffineSubspace.direction_mk']
  exact (Module.Dual.finrank_ker_add_one_of_ne_zero hf_ne).trans (Module.finrank_fin_fun R)

end PolyDimension

section NonRedundantBase

variable {R : Type*} [Ring R] [LinearOrder R] {n : ℕ}

/-- An ambient base `base` is non-redundant if no proper subset defines `polyOfBase base`. -/
def NonRedundant (base : Finset (LRel R n)) : Prop :=
  ∀ B ⊂ base, polyOfBase B ≠ polyOfBase base

/-- Defining formula for `NonRedundant`. -/
theorem nonRedundant_def (base : Finset (LRel R n)) :
    NonRedundant base = (∀ B ⊂ base, polyOfBase B ≠ polyOfBase base) := by rfl

/-- `base` is non-redundant iff erasing any element changes `polyOfBase`. -/
theorem nonRedundant_iff_forall_erase {base : Finset (LRel R n)} :
    NonRedundant base ↔ ∀ e ∈ base, polyOfBase (base.erase e) ≠ polyOfBase base := by
  refine ⟨fun hNR e he ↦ hNR _ (Finset.erase_ssubset he), fun h B hB heq ↦ ?_⟩
  obtain ⟨e, he_base, he_not⟩ := Finset.exists_of_ssubset hB
  exact h e he_base (le_antisymm
    ((polyOfBase_anti (Finset.subset_erase.mpr ⟨hB.subset, he_not⟩)).trans_eq heq)
    (polyOfBase_anti (Finset.erase_subset e base)))

/-- Every finite inequality base contains a non-redundant subset defining the same polyhedron. -/
theorem exists_nonRedundant_subset (base : Finset (LRel R n)) :
    ∃ B ⊆ base, NonRedundant B ∧ polyOfBase B = polyOfBase base := by
  induction base using Finset.strongInduction with
  | H base ih =>
    by_cases hNR : NonRedundant base
    · exact ⟨base, Finset.Subset.refl base, hNR, rfl⟩
    · rw [nonRedundant_def] at hNR; push Not at hNR; obtain ⟨B₀, hB₀, heq⟩ := hNR
      obtain ⟨B, hBB₀, hBNR, hBeq⟩ := ih B₀ hB₀
      exact ⟨B, hBB₀.trans hB₀.subset, hBNR, hBeq.trans heq⟩

/-- Non-redundant base elimination principle (`Lemma non_redundant_baseW`). -/
theorem non_redundant_baseW {Pt : Polyhedron R n → Prop}
    (h : ∀ base : Finset (LRel R n), NonRedundant base → Pt (polyOfBase base))
    (P : Polyhedron R n) : Pt P := by
  obtain ⟨base₀, hbase₀⟩ := exists_finset_polyOfBase P
  obtain ⟨B, _, hNR, hEq⟩ := exists_nonRedundant_subset base₀
  rw [hbase₀, ← hEq]; exact h B hNR

end NonRedundantBase

section Facets

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

private lemma exists_witness_polyOfBaseEq_singleton {base : Finset (LRel R n)}
    (hNR : NonRedundant base) {e : LRel R n}
    (he : e ∈ base \ active ⟨polyOfBase base, hasBase_polyOfBase base⟩) :
    ∃ w ∈ polyOfBaseEq base {e},
      ∀ d ∈ base \ insert e (active ⟨polyOfBase base, hasBase_polyOfBase base⟩),
        d.2 < d.1 ⬝ᵥ w := by
  let P : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  obtain ⟨he_base, _⟩ := Finset.mem_sdiff.mp he
  have hne : P.1 ≠ ⊥ := polyBase_ne_bot_of_mem_sdiff P he
  have hnot_le : ¬ (polyOfBase (base.erase e) ≤ polyOfBase base) := fun hle ↦
    nonRedundant_iff_forall_erase.mp hNR e he_base
      (le_antisymm hle (polyOfBase_anti (Finset.erase_subset e base)))
  rw [Polyhedron.le_iff_subset, Set.not_subset] at hnot_le; obtain ⟨y, hy_erase, hy_not⟩ := hnot_le
  rw [SetLike.mem_coe, mem_polyOfBase_iff] at hy_erase hy_not
  have hy_lt : e.1 ⬝ᵥ y < e.2 := by
    by_contra! hge; exact hy_not fun d hd ↦
      if hde : d = e then hde ▸ hge else hy_erase d (Finset.mem_erase.mpr ⟨hde, hd⟩)
  let z := relintPt P; let α : R := e.1 ⬝ᵥ z - e.2; let β : R := e.2 - e.1 ⬝ᵥ y
  have hα : 0 < α := sub_pos.mpr (relintPt_lt P he); have hβ : 0 < β := sub_pos.mpr hy_lt
  have hαβ : 0 < α + β := add_pos hα hβ
  let a : R := β / (α + β); let b : R := α / (α + β)
  have ha : 0 < a := div_pos hβ hαβ; have hb : 0 < b := div_pos hα hαβ
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← add_div, add_comm, div_self hαβ.ne']
  let w : Fin n → R := a • z + b • y
  have hw_eq : e.1 ⬝ᵥ w = e.2 := by
    have hz_eq : e.1 ⬝ᵥ z = e.2 + α := by dsimp [α]; ring
    have hy_eq : e.1 ⬝ᵥ y = e.2 - β := by dsimp [β]; ring
    dsimp only [w, a, b]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hz_eq, hy_eq]
    field_simp [hαβ.ne']; ring
  have hw_dot : ∀ d : LRel R n, d.1 ⬝ᵥ w = a * (d.1 ⬝ᵥ z) + b * (d.1 ⬝ᵥ y) := fun d ↦ by
    dsimp only [w]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨w, mem_polyOfBaseEq_iff.mpr
    ⟨fun d hd ↦ ?_, fun d hd ↦ (Finset.mem_singleton.mp hd) ▸ hw_eq⟩, fun d hd ↦ ?_⟩
  · rcases eq_or_ne d e with rfl | hde
    · exact hw_eq.symm.le
    · rw [hw_dot d, (_ : d.2 = a * d.2 + b * d.2)]
      · exact add_le_add
          (mul_le_mul_of_nonneg_left (mem_polyOfBase_iff.mp (relintPt_mem P hne) d hd) ha.le)
          (mul_le_mul_of_nonneg_left (hy_erase d (Finset.mem_erase.mpr ⟨hde, hd⟩)) hb.le)
      · rw [← add_mul, hab, one_mul]
  · rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hd; obtain ⟨hd_base, hd_ne, hd_not⟩ := hd
    rw [hw_dot d, (_ : d.2 = a * d.2 + b * d.2)]
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (relintPt_lt P (Finset.mem_sdiff.mpr ⟨hd_base, hd_not⟩)) ha)
        (mul_le_mul_of_nonneg_left (hy_erase d (Finset.mem_erase.mpr ⟨hd_ne, hd_base⟩)) hb.le)
    · rw [← add_mul, hab, one_mul]

/-- For a non-redundant `base` and inactive `e`, `polyOfBaseEq base {e}` is nonempty. -/
theorem polyOfBaseEq_singleton_ne_bot {base : Finset (LRel R n)} (hNR : NonRedundant base)
    {e : LRel R n} (he : e ∈ base \ active ⟨polyOfBase base, hasBase_polyOfBase base⟩) :
    polyOfBaseEq base {e} ≠ ⊥ := by
  obtain ⟨w, hw, _⟩ := exists_witness_polyOfBaseEq_singleton hNR he
  exact Polyhedron.ne_bot_iff_nonempty.mpr ⟨w, hw⟩

/-- Active inequalities of `polyOfBaseEq base {e}` for non-redundant `base` (`Lemma activeU1`). -/
theorem activeU1 {base : Finset (LRel R n)} (hNR : NonRedundant base) {e : LRel R n}
    (he : e ∈ base) :
    active (⟨polyOfBaseEq base {e},
      hasBase_polyOfBaseEq (Finset.singleton_subset_iff.mpr he)⟩ : PolyBase base) =
      active ⟨polyOfBase base, hasBase_polyOfBase base⟩ ∪ {e} := by
  let P : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  let Q : PolyBase base :=
    ⟨polyOfBaseEq base {e}, hasBase_polyOfBaseEq (Finset.singleton_subset_iff.mpr he)⟩
  change active Q = active P ∪ {e}
  by_cases he_act : e ∈ active P
  · have hQeqP : Q = P := Subtype.ext (le_antisymm (polyOfBaseEq_le_polyOfBase base {e}) fun x hx ↦
      mem_polyOfBaseEq_iff.mpr ⟨mem_polyOfBase_iff.mp hx, fun d hd ↦
        (Finset.mem_singleton.mp hd) ▸ (in_hp e x).mp ((in_active P he).mp he_act hx)⟩)
    rw [hQeqP, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr he_act)]
  · refine Finset.Subset.antisymm (fun d hd ↦ ?_)
      (Finset.union_subset (active_anti (polyOfBaseEq_le_polyOfBase base {e}))
        (Finset.singleton_subset_iff.mpr ((in_active Q he).mpr fun x hx ↦
          (in_hp e x).mpr ((mem_polyOfBaseEq_iff.mp hx).2 e (Finset.mem_singleton_self e)))))
    have hd_base := active_subset_base Q hd
    by_cases hd_ins : d ∈ insert e (active P)
    · rcases Finset.mem_insert.mp hd_ins with rfl | hd_act
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ hd_act
    · obtain ⟨w, hwQ, hw_strict⟩ :=
        exists_witness_polyOfBaseEq_singleton hNR (Finset.mem_sdiff.mpr ⟨he, he_act⟩)
      exact False.elim ((hw_strict d (Finset.mem_sdiff.mpr ⟨hd_base, hd_ins⟩)).ne
        ((in_hp d w).mp ((in_active Q hd_base).mp hd hwQ)).symm)

/-- Dimension drop by `1` on a facet `polyOfBaseEq base {e}` (`Lemma dim_facet`). -/
theorem dim_facet {base : Finset (LRel R n)} (hNR : NonRedundant base) {e : LRel R n}
    (he : e ∈ base \ active ⟨polyOfBase base, hasBase_polyOfBase base⟩) :
    pdim (polyOfBase base) = pdim (polyOfBaseEq base {e}) + 1 := by
  let P : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  obtain ⟨he_base, he_not⟩ := Finset.mem_sdiff.mp he
  let Q : PolyBase base :=
    ⟨polyOfBaseEq base {e}, hasBase_polyOfBaseEq (Finset.singleton_subset_iff.mpr he_base)⟩
  have hP_ne := polyBase_ne_bot_of_mem_sdiff P he
  have hQ_ne := polyOfBaseEq_singleton_ne_bot hNR he
  have hHP : hull P.1 = affineOfSubmodule (Submodule.span R (active P : Set (LRel R n))) := by
    rw [hullE P, pbHull_def, ite_eq_left (bot_lt_iff_ne_bot.mpr hP_ne)]
  have hHQ : hull Q.1 = affineOfSubmodule (Submodule.span R (active Q : Set (LRel R n))) := by
    rw [hullE Q, pbHull_def, ite_eq_left (bot_lt_iff_ne_bot.mpr hQ_ne)]
  obtain ⟨x₀, hx₀Q⟩ := Polyhedron.ne_bot_iff_nonempty.mp hQ_ne
  have hx₀HP := le_affineToPoly_hull P.1 (polyOfBaseEq_le_polyOfBase base {e} hx₀Q)
  have hx₀e := (mem_polyOfBaseEq_iff.mp hx₀Q).2 e (Finset.mem_singleton_self e)
  let f : (hull P.1).direction →ₗ[R] R :=
    { toFun := fun v ↦ e.1 ⬝ᵥ v.1, map_add' := fun u v ↦ dotProduct_add e.1 u.1 v.1,
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  have hf_ne : f ≠ 0 := fun hf0 ↦ he_not ((in_active P he_base).mpr fun x hxP ↦ by
    have hdir : x - x₀ ∈ (hull P.1).direction := by
      simpa [vsub_eq_sub] using
        AffineSubspace.vsub_mem_direction (le_affineToPoly_hull P.1 hxP) hx₀HP
    have h0 : e.1 ⬝ᵥ (x - x₀) = 0 := LinearMap.congr_fun hf0 ⟨x - x₀, hdir⟩
    rw [dotProduct_sub, sub_eq_zero, hx₀e] at h0; exact (in_hp e x).mpr h0)
  have hdirQ : (hull Q.1).direction = (LinearMap.ker f).map (hull P.1).direction.subtype := by
    ext v; rw [← AffineSubspace.vadd_mem_iff_mem_direction v (le_affineToPoly_hull Q.1 hx₀Q), hHQ,
      mem_affineOfSubmodule_span_iff]
    have hactQ : active Q = active P ∪ {e} := activeU1 hNR he_base
    have hvP : ∀ u, (∀ d ∈ active P, d.1 ⬝ᵥ (u +ᵥ x₀) = d.2) ↔ u ∈ (hull P.1).direction :=
      fun u ↦ by rw [← AffineSubspace.vadd_mem_iff_mem_direction u hx₀HP, hHP,
        mem_affineOfSubmodule_span_iff]; rfl
    simp only [Finset.mem_coe, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    refine ⟨fun h ↦ ?_, fun ⟨⟨w, hw⟩, hfw, hweq⟩ d hd ↦ ?_⟩
    · have he_eq : e.1 ⬝ᵥ (v + x₀) = e.2 := h e (hactQ ▸ Finset.mem_union_right _ (by simp))
      rw [dotProduct_add, hx₀e, add_eq_right] at he_eq
      exact ⟨⟨v, (hvP v).mp fun d hd ↦ h d (hactQ ▸ Finset.mem_union_left _ hd)⟩, he_eq, rfl⟩
    · rw [← hweq]; rw [hactQ, Finset.mem_union, Finset.mem_singleton] at hd
      rcases hd with hd | hde
      · exact (hvP w).mpr hw d hd
      · rw [hde]; have hwe : e.1 ⬝ᵥ w = 0 := hfw; simp [dotProduct_add, hwe, hx₀e]
  rw [pdim_def, pdim_def, adim_of_ne_bot (hull_eq_bot_iff.not.mpr hP_ne),
    adim_of_ne_bot (hull_eq_bot_iff.not.mpr hQ_ne), hdirQ, Submodule.finrank_map_subtype_eq,
    Module.Dual.finrank_ker_add_one_of_ne_zero hf_ne]

/-- A facet of `P` is a nonempty face of `P` of dimension `pdim P - 1` (codimension `1`). -/
def IsFacet (P F : Polyhedron R n) : Prop := F ∈ faceSet P ∧ F ≠ ⊥ ∧ pdim P = pdim F + 1

/-- Defining formula for `IsFacet`. -/
theorem isFacet_def (P F : Polyhedron R n) :
    IsFacet P F = (F ∈ faceSet P ∧ F ≠ ⊥ ∧ pdim P = pdim F + 1) := by rfl

/-- Equivalence unfolding `IsFacet P F`. -/
@[grind =] theorem isFacet_iff {P F : Polyhedron R n} :
    IsFacet P F ↔ F ∈ faceSet P ∧ F ≠ ⊥ ∧ pdim P = pdim F + 1 := by rfl

/-- Characterization of facets for a non-redundant H-representation (`Lemma facetP`). -/
theorem facetP {base : Finset (LRel R n)} (hNR : NonRedundant base) (F : Polyhedron R n) :
    IsFacet (polyOfBase base) F ↔ ∃ e ∈ base \ active ⟨polyOfBase base, hasBase_polyOfBase base⟩,
      F = polyOfBaseEq base {e} := by
  let P : PolyBase base := ⟨polyOfBase base, hasBase_polyOfBase base⟩
  change IsFacet P.1 F ↔ ∃ e ∈ base \ active P, F = polyOfBaseEq base {e}
  refine ⟨fun ⟨hF_face, hF_ne, hF_dim⟩ ↦ ?_, fun ⟨e, he, hFeq⟩ ↦ ?_⟩
  · obtain ⟨F', rfl, hFP⟩ := mem_faceSet_polyBase_iff.mp hF_face
    obtain ⟨e, he_sdiff⟩ : (active F' \ active P).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
      by have hP_ne : P.1 ≠ ⊥ := fun hbot ↦ hF_ne (le_bot_iff.mp (hbot ▸ hFP))
         have hF_eq_P : F'.1 = P.1 := by rw [eq_polyOfBaseEq_active F' hF_ne,
           eq_polyOfBaseEq_active P hP_ne, le_antisymm hsub (active_anti hFP)]
         rw [hF_eq_P] at hF_dim; omega
    obtain ⟨he_actF, he_notP⟩ := Finset.mem_sdiff.mp he_sdiff
    have he_base := active_subset_base F' he_actF
    have he_in : e ∈ base \ active P := Finset.mem_sdiff.mpr ⟨he_base, he_notP⟩
    let Q : PolyBase base :=
      ⟨polyOfBaseEq base {e}, hasBase_polyOfBaseEq (Finset.singleton_subset_iff.mpr he_base)⟩
    have hFQ : F'.1 ≤ Q.1 := fun x hx ↦ mem_polyOfBaseEq_iff.mpr
      ⟨mem_polyOfBase_iff.mp (polyBase_le_polyOfBase F' hx), fun d hd ↦
        (Finset.mem_singleton.mp hd) ▸ (in_hp e x).mp ((in_active F' he_base).mp he_actF hx)⟩
    have hQ_face : Q.1 ∈ faceSet P.1 :=
      mem_faceSet_polyBase_iff.mpr ⟨Q, rfl, polyOfBaseEq_le_polyOfBase base {e}⟩
    have hdim_eq : pdim F'.1 = pdim Q.1 := by
      have h1 := dim_facet hNR he_in; change pdim P.1 = pdim Q.1 + 1 at h1; omega
    refine ⟨e, he_in, ?_⟩; change F'.1 = Q.1
    rw [face_hullI hF_face, face_hullI hQ_face,
      eq_of_le_of_adim_eq (hull_mono hFQ) (by simpa [pdim_def] using hdim_eq)]
  · let Q : PolyBase base := ⟨polyOfBaseEq base {e},
      hasBase_polyOfBaseEq (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp he).1)⟩
    exact hFeq ▸ ⟨mem_faceSet_polyBase_iff.mpr ⟨Q, rfl, polyOfBaseEq_le_polyOfBase base {e}⟩,
      polyOfBaseEq_singleton_ne_bot hNR he, dim_facet hNR he⟩

end Facets

end Papers.arxiv_2104_15021

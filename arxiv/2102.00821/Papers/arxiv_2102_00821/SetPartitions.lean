module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2102_00821.Partitions
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Set-Partition Shapes, Orbit Partitions, and Isotropy Sign Cancellation

This module formalizes the set-partition enumeration and isotropy-group sign cancellation
ingredients from Section 3.4 of Roudy El Haddad, *Multiple Sums and Partition Identities*
(`arXiv:2102.00821v1`), all proved unconditionally under standard Lean axioms.

## Main declarations

- **Set-partition shapes & enumeration**: `partShape`, `partShape_parts`, `count_parts_partShape`,
  `card_parts_partShape`, `finpartitionsOfShape`, `finpartitionsOfShape_def`,
  `mem_finpartitionsOfShape`, `exists_finpartition_partShape_eq`,
  `card_finpartitionsOfShape_pos`, `card_finpartitionsOfShape_mul`,
  `card_finpartitionsOfShape_eq`, `remark_coeff_identity`.
- **Fiber/orbit partitions & sign cancellation**: `fiberPartition`, `fiberPartition_def`,
  `mem_part_fiberPartition`, `le_fiberPartition_iff`, `orbitPartition`,
  `mem_part_orbitPartition`, `sign_orbitPartition`, `orbitPartition_le_fiberPartition_iff`,
  `card_filter_orbitPartition_eq`, `sum_finpartition_le_fiberPartition`.

## Source correspondence (`Multiple_Sums_Arxiv.tex`, lines 890–970)

- `` (`904–913`): `partShape`, `finpartitionsOfShape`,
  `card_finpartitionsOfShape_mul`, `card_finpartitionsOfShape_eq`.
- Remark (`927–939`): `remark_coeff_identity`.
- Isotropy & `` (`940–970`): `fiberPartition`, `orbitPartition`,
  `sign_orbitPartition`, `card_filter_orbitPartition_eq`, `sum_finpartition_le_fiberPartition`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2102_00821

open Nat Nat.Partition

/-! ### Set-partition shapes and enumeration -/

/-- The integer partition obtained from the block cardinalities of a finite set partition
of `Fin m`. -/
def partShape {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) : m.Partition where
  parts := P.parts.val.map Finset.card
  parts_pos hi := by
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hi
    exact (P.nonempty_of_mem_parts hB).card_pos
  parts_sum := by
    change ∑ B ∈ P.parts, #B = m
    rw [P.sum_card_parts, Finset.card_univ, Fintype.card_fin]

/-- The parts multiset of `partShape P` is the multiset of block sizes of `P`. -/
theorem partShape_parts {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) :
    (partShape P).parts = P.parts.val.map Finset.card := by rfl

/-- The multiplicity of `i` in `partShape P` equals the number of blocks of `P` of size `i`. -/
@[simp]
theorem count_parts_partShape {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m)))
    (i : ℕ) : (partShape P).parts.count i = #{B ∈ P.parts | #B = i} := by
  rw [partShape_parts, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change (P.parts.val.filter (fun B ↦ i = #B)).card = (P.parts.filter (fun B ↦ #B = i)).val.card
  rw [Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- The number of parts in `partShape P` equals the number of blocks of `P`. -/
@[simp]
theorem card_parts_partShape {m : ℕ} (P : Finpartition (Finset.univ : Finset (Fin m))) :
    (partShape P).parts.card = #P.parts := by simp [partShape_parts]

/-- The finset of all set partitions of `Fin m` whose block-size multiset equals `p`. -/
def finpartitionsOfShape {m : ℕ} (p : m.Partition) :
    Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
  Finset.univ.filter fun P ↦ partShape P = p

/-- Definitional unfolding of `finpartitionsOfShape`. -/
theorem finpartitionsOfShape_def {m : ℕ} (p : m.Partition) :
    finpartitionsOfShape p = Finset.univ.filter fun P ↦ partShape P = p := by rfl

/-- Membership characterization for `finpartitionsOfShape`. -/
@[simp, grind =]
theorem mem_finpartitionsOfShape {m : ℕ} {p : m.Partition}
    {P : Finpartition (Finset.univ : Finset (Fin m))} :
    P ∈ finpartitionsOfShape p ↔ partShape P = p := by simp [finpartitionsOfShape_def]

private def mapPerm {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) : Finpartition (Finset.univ : Finset α) where
  parts := P.parts.image (Finset.image g)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    rintro _ hX _ hY hXY
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
    exact (Finset.disjoint_image g.injective).mpr
      (P.disjoint hB hC fun h ↦ hXY (congrArg (Finset.image g) h))
  sup_parts := by
    ext x
    simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_image,
      Finset.mem_univ, iff_true]
    obtain ⟨B, hB, hx⟩ := P.exists_mem (Finset.mem_univ (g⁻¹ x))
    exact ⟨B, hB, g⁻¹ x, hx, by simp⟩
  bot_notMem h := by
    obtain ⟨B, hB, hBe⟩ := Finset.mem_image.mp h
    rw [Finset.bot_eq_empty, Finset.image_eq_empty] at hBe
    exact P.ne_empty hB hBe

private theorem parts_mapPerm {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) :
    (mapPerm g P).parts = P.parts.image (Finset.image g) := rfl

private theorem mapPerm_one {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) : mapPerm 1 P = P := by
  ext B; simp [parts_mapPerm]

private theorem mapPerm_mul {α : Type*} [Fintype α] [DecidableEq α] (g h : Equiv.Perm α)
    (P : Finpartition (Finset.univ : Finset α)) :
    mapPerm (g * h) P = mapPerm g (mapPerm h P) := by
  ext B; simp [parts_mapPerm, Finset.image_image]

private theorem partShape_mapPerm {m : ℕ} (g : Equiv.Perm (Fin m))
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    partShape (mapPerm g P) = partShape P := by
  ext1
  rw [partShape_parts, partShape_parts, parts_mapPerm, Finset.image_val,
    Multiset.dedup_eq_self.mpr (P.parts.nodup.map_on fun _ _ _ _ h ↦
      Finset.image_injective g.injective h), Multiset.map_map]
  exact Multiset.map_congr rfl fun B _ ↦ Finset.card_image_of_injective B g.injective

/-- Every integer partition `p : m.Partition` is realized as the block-size shape of at least
one finite set partition of `Fin m`. -/
theorem exists_finpartition_partShape_eq (m : ℕ) (p : m.Partition) :
    ∃ P : Finpartition (Finset.univ : Finset (Fin m)), partShape P = p := by
  let l : List ℕ := p.parts.sort (· ≤ ·)
  have hl_sum : l.sum = m :=
    (congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≤ ·))).trans p.parts_sum
  have hl_pos : ∀ j : Fin l.length, 0 < l[j] := fun j ↦
    p.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.isLt))
  have hofFn_l : (List.ofFn fun j : Fin l.length ↦ l[j]) = l := by
    simpa only [Fin.getElem_fin] using List.ofFn_getElem (xs := l)
  have hcard : Fintype.card (Σ j : Fin l.length, Fin l[j]) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← List.sum_ofFn, hofFn_l, hl_sum]
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  let B : Fin l.length → Finset (Fin m) := fun j ↦ Finset.univ.image fun y : Fin l[j] ↦ e ⟨j, y⟩
  have hB_inj : Function.Injective B := fun j₁ j₂ heq ↦ by
    have hmem : e ⟨j₁, ⟨0, hl_pos j₁⟩⟩ ∈ B j₂ := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
    exact congrArg Sigma.fst (e.injective hy).symm
  have hB_card : ∀ j, #(B j) = l[j] := fun j ↦ by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      eq_of_heq (Sigma.ext_iff.mp (e.injective h)).2, Finset.card_univ, Fintype.card_fin]
  let P : Finpartition (Finset.univ : Finset (Fin m)) :=
    { parts := Finset.univ.image B
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro _ hX _ hY hXY
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hXY ?_
        obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨y₂, _, hy₂⟩ := Finset.mem_image.mp hx₂
        exact congrArg B (congrArg Sigma.fst (e.injective hy₂).symm)
      sup_parts := by
        ext x
        simp only [Finset.sup_image, Function.id_comp, Finset.mem_sup, Finset.mem_univ,
          true_and, iff_true]
        exact ⟨(e.symm x).1, Finset.mem_image.mpr
          ⟨(e.symm x).2, Finset.mem_univ _, e.apply_symm_apply x⟩⟩
      bot_notMem h := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        have hc := congrArg Finset.card hj
        rw [hB_card j, Finset.bot_eq_empty, Finset.card_empty] at hc
        exact (hl_pos j).ne' hc }
  refine ⟨P, ?_⟩
  ext1
  rw [partShape_parts, Finset.image_val, Multiset.dedup_eq_self.mpr
    (Finset.univ.nodup.map_on fun j₁ _ j₂ _ h ↦ hB_inj h), Multiset.map_map]
  have hmap : Finset.univ.val.map (Finset.card ∘ B) = (l : Multiset ℕ) := by
    have hc : Finset.univ.val.map (Finset.card ∘ B) =
        Finset.univ.val.map (fun j : Fin l.length ↦ l[j]) :=
      Multiset.map_congr rfl fun j _ ↦ hB_card j
    rw [hc]; simp [List.ofFn_eq_map]
  exact hmap.trans (Multiset.sort_eq p.parts (· ≤ ·))

/-- Every integer partition `p : m.Partition` has at least one set partition of `Fin m` of
shape `p`. -/
theorem card_finpartitionsOfShape_pos (m : ℕ) (p : m.Partition) :
    0 < #(finpartitionsOfShape p) := by
  obtain ⟨P, hP⟩ := exists_finpartition_partShape_eq m p
  exact Finset.card_pos.mpr ⟨P, mem_finpartitionsOfShape.mpr hP⟩

private def univEquiv (m : ℕ) : Fin m ≃ (Finset.univ : Finset (Fin m)) where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_parts_size_equiv {m : ℕ} (p : m.Partition)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin m))}
    (hP₀ : partShape P₀ = p) (hP : partShape P = p) :
    Fintype.card {φ : P₀.parts ≃ P.parts // ∀ B, #(φ B).1 = #B.1} =
      ∏ i ∈ Finset.Icc 1 m, (p.parts.count i)! := by
  have hIcc : ∀ {Q : Finpartition (Finset.univ : Finset (Fin m))} (A : Q.parts),
      #A.1 ∈ Finset.Icc 1 m := fun {Q} A ↦ Finset.mem_Icc.mpr
    ⟨(Q.nonempty_of_mem_parts A.2).card_pos,
      (Finset.card_le_univ A.1).trans_eq (Fintype.card_fin m)⟩
  let f₀ : P₀.parts → Finset.Icc 1 m := fun B ↦ ⟨#B.1, hIcc B⟩
  let f₁ : P.parts → Finset.Icc 1 m := fun C ↦ ⟨#C.1, hIcc C⟩
  let e₀ := (Equiv.sigmaFiberEquiv f₀).symm
  let e₁ := (Equiv.sigmaFiberEquiv f₁).symm
  let ΦType := ∀ i : Finset.Icc 1 m, {B : P₀.parts // f₀ B = i} ≃ {C : P.parts // f₁ C = i}
  have heq : {φ : P₀.parts ≃ P.parts // ∀ B, #(φ B).1 = #B.1} ≃ ΦType :=
    { toFun := fun ⟨φ, hφ⟩ i ↦
        { toFun := fun ⟨B, hB⟩ ↦ ⟨φ B, Subtype.ext ((hφ B).trans (congrArg Subtype.val hB))⟩
          invFun := fun ⟨C, hC⟩ ↦ ⟨φ.symm C, Subtype.ext (by
            have h := hφ (φ.symm C); rw [φ.apply_symm_apply] at h
            exact h.symm.trans (congrArg Subtype.val hC))⟩
          left_inv := fun ⟨B, _⟩ ↦ Subtype.ext (φ.symm_apply_apply B)
          right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (φ.apply_symm_apply C) }
      invFun := fun ψ ↦
        ⟨e₀.trans ((Equiv.sigmaCongrRight ψ).trans e₁.symm), fun B ↦
          congrArg Subtype.val (ψ (f₀ B) ⟨B, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun ψ ↦ funext fun i ↦ Equiv.ext fun ⟨B, hB⟩ ↦ Subtype.ext (by
        cases hB; rfl) }
  rw [Fintype.card_congr heq, Fintype.card_pi]
  have hcnt : ∀ {Q : Finpartition (Finset.univ : Finset (Fin m))} (hQ : partShape Q = p)
      (i : Finset.Icc 1 m),
      Fintype.card {A : Q.parts // (⟨#A.1, hIcc A⟩ : Finset.Icc 1 m) = i} =
        p.parts.count i.1 := fun {Q} hQ i ↦ by
    rw [← hQ, count_parts_partShape, Fintype.card_subtype]
    exact Finset.card_bij (fun A _ ↦ A.1)
      (fun A hA ↦ Finset.mem_filter.mpr ⟨A.2, congrArg Subtype.val (Finset.mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun A hA ↦ ⟨⟨A, (Finset.mem_filter.mp hA).1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp hA).2⟩, rfl⟩)
  have hP_count : ∀ i : Finset.Icc 1 m,
      Fintype.card ({B : P₀.parts // f₀ B = i} ≃ {C : P.parts // f₁ C = i}) =
        (p.parts.count i.1)! := fun i ↦ by
    obtain ⟨ei⟩ := Fintype.truncEquivOfCardEq ((hcnt hP₀ i).trans (hcnt hP i).symm)
    rw [Fintype.card_equiv ei, hcnt hP₀ i]
  simp_rw [hP_count]
  exact Finset.prod_coe_sort (Finset.Icc 1 m) (fun k ↦ (p.parts.count k)!)

private theorem card_filter_mapPerm_eq {m : ℕ} (p : m.Partition)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin m))}
    (hP₀ : partShape P₀ = p) (hP : partShape P = p) :
    #{g : Equiv.Perm (Fin m) | mapPerm g P₀ = P} =
      ∏ i ∈ Finset.Icc 1 m, (i !) ^ p.parts.count i * (p.parts.count i)! := by
  let PartsBij := {φ : P₀.parts ≃ P.parts // ∀ B, #(φ B).1 = #B.1}
  let BijType := Σ φ : PartsBij, ∀ B : P₀.parts, B.1 ≃ (φ.1 B).1
  let e₀ : Fin m ≃ Σ B : P₀.parts, B.1 := (univEquiv m).trans P₀.equivSigmaParts
  let e₁ : Fin m ≃ Σ C : P.parts, C.1 := (univEquiv m).trans P.equivSigmaParts
  have he₀_apply : ∀ {B : P₀.parts} {x : Fin m} (hx : x ∈ B.1), e₀ x = ⟨B, ⟨x, hx⟩⟩ :=
    fun {B} {x} hx ↦ by
      have hsym : e₀.symm ⟨B, ⟨x, hx⟩⟩ = x := rfl
      conv_lhs => rw [← hsym]
      exact e₀.apply_symm_apply _
  have himg_eq : ∀ {g : Equiv.Perm (Fin m)} {φ : PartsBij} {ψ : ∀ B : P₀.parts, B.1 ≃ (φ.1 B).1}
      (hg : ∀ {B : P₀.parts} {x : Fin m} (hx : x ∈ B.1), g x = (ψ B ⟨x, hx⟩).1) (B : P₀.parts),
      B.1.image g = (φ.1 B).1 := fun {g} {φ} {ψ} hg B ↦ by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hg hx]; exact (ψ B ⟨x, hx⟩).2
    · refine Finset.mem_image.mpr ⟨((ψ B).symm ⟨y, hy⟩).1, ((ψ B).symm ⟨y, hy⟩).2, ?_⟩
      rw [hg ((ψ B).symm ⟨y, hy⟩).2]
      exact congrArg Subtype.val ((ψ B).apply_symm_apply ⟨y, hy⟩)
  let toBij : {g : Equiv.Perm (Fin m) // mapPerm g P₀ = P} → BijType := fun ⟨g, hg⟩ ↦
    have hmem : ∀ B : P₀.parts, B.1.image g ∈ P.parts := fun B ↦
      hg ▸ parts_mapPerm g P₀ ▸ Finset.mem_image_of_mem _ B.2
    have hmem_inv : ∀ C : P.parts, C.1.image (g⁻¹ : Equiv.Perm (Fin m)) ∈ P₀.parts := fun C ↦ by
      have hinv : mapPerm (g⁻¹ : Equiv.Perm (Fin m)) P = P₀ := by
        rw [← hg, ← mapPerm_mul, inv_mul_cancel, mapPerm_one]
      exact hinv ▸ parts_mapPerm g⁻¹ P ▸ Finset.mem_image_of_mem _ C.2
    ⟨⟨{ toFun := fun B ↦ ⟨B.1.image g, hmem B⟩
        invFun := fun C ↦ ⟨C.1.image (g⁻¹ : Equiv.Perm (Fin m)), hmem_inv C⟩
        left_inv := fun B ↦ Subtype.ext (by simp [Finset.image_image, Function.comp_def])
        right_inv := fun C ↦ Subtype.ext (by simp [Finset.image_image, Function.comp_def]) },
      fun B ↦ Finset.card_image_of_injective B.1 g.injective⟩,
     fun B ↦
      { toFun := fun x ↦ ⟨g x.1, Finset.mem_image_of_mem g x.2⟩
        invFun := fun y ↦ ⟨(g⁻¹ : Equiv.Perm (Fin m)) y.1, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2; simpa [← hxy] using hx⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (g.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (g.apply_symm_apply y) }⟩
  let ofBij : BijType → {g : Equiv.Perm (Fin m) // mapPerm g P₀ = P} := fun ⟨φ, ψ⟩ ↦
    let g : Equiv.Perm (Fin m) := e₀.trans ((Equiv.sigmaCongr φ.1 ψ).trans e₁.symm)
    have hg : ∀ {B : P₀.parts} {x : Fin m} (hx : x ∈ B.1), g x = (ψ B ⟨x, hx⟩).1 :=
      fun {B} {x} hx ↦ by dsimp only [g, Equiv.trans_apply]; rw [he₀_apply hx]; rfl
    ⟨g, Finpartition.ext (Finset.ext fun C ↦ by
      rw [parts_mapPerm, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ?_⟩
      · rintro ⟨B, hB, rfl⟩
        exact (himg_eq hg ⟨B, hB⟩).symm ▸ (φ.1 ⟨B, hB⟩).2
      · let B := φ.1.symm ⟨C, hC⟩
        exact ⟨B.1, B.2,
          (himg_eq hg B).trans (congrArg Subtype.val (φ.1.apply_symm_apply ⟨C, hC⟩))⟩)⟩
  have heq_perm : {g : Equiv.Perm (Fin m) // mapPerm g P₀ = P} ≃ BijType :=
    { toFun := toBij
      invFun := ofBij
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Equiv.Perm.ext fun x ↦ by
        have hx : x ∈ P₀.part x := P₀.mem_part (Finset.mem_univ x)
        let B : P₀.parts := ⟨P₀.part x, P₀.part_mem.mpr (Finset.mem_univ x)⟩
        dsimp only [ofBij, toBij, Equiv.trans_apply]; rw [he₀_apply (B := B) hx]; rfl)
      right_inv := fun ⟨φ, ψ⟩ ↦ by
        let g := (ofBij ⟨φ, ψ⟩).1
        have hg : ∀ {B : P₀.parts} {x : Fin m} (hx : x ∈ B.1), g x = (ψ B ⟨x, hx⟩).1 :=
          fun {B} {x} hx ↦ by
            change e₁.symm (Equiv.sigmaCongr φ.1 ψ (e₀ x)) = (ψ B ⟨x, hx⟩).1
            rw [he₀_apply hx]; rfl
        have hφ : (toBij (ofBij ⟨φ, ψ⟩)).1 = φ :=
          Subtype.ext (Equiv.ext fun B ↦ Subtype.ext (himg_eq hg B))
        refine Sigma.ext hφ (Function.hfunext rfl fun B B' hB ↦ ?_)
        subst hB
        have haux : ∀ {T₁ T₂ : Finset (Fin m)} (_ : T₁ = T₂) (eA : B.1 ≃ T₁) (eB : B.1 ≃ T₂),
            (∀ x, (eA x).1 = (eB x).1) → HEq eA eB := by
          rintro T₁ T₂ rfl eA eB hxy; exact heq_of_eq (Equiv.ext fun x ↦ Subtype.ext (hxy x))
        exact haux (congrArg (fun f : PartsBij ↦ (f.1 B).1) hφ) _ _ fun ⟨x, hx⟩ ↦ hg hx }
  rw [← Fintype.card_subtype, Fintype.card_congr heq_perm, Fintype.card_sigma]
  have hfiber : ∀ φ : PartsBij,
      Fintype.card (∀ B : P₀.parts, B.1 ≃ (φ.1 B).1) =
        ∏ i ∈ Finset.Icc 1 m, (i !) ^ p.parts.count i := fun φ ↦ by
    rw [Fintype.card_pi]
    have hcard_each : ∀ B : P₀.parts, Fintype.card (B.1 ≃ (φ.1 B).1) = (#B.1)! := fun B ↦ by
      have hsz : Fintype.card B.1 = Fintype.card (φ.1 B).1 := by
        rw [Fintype.card_coe, Fintype.card_coe]; exact (φ.2 B).symm
      obtain ⟨eB⟩ := Fintype.truncEquivOfCardEq hsz
      rw [Fintype.card_equiv eB, Fintype.card_coe]
    simp_rw [hcard_each]
    rw [Finset.prod_coe_sort P₀.parts (fun B ↦ (#B)!),
      ← Finset.prod_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 m)
        (fun B hB ↦ Finset.mem_Icc.mpr ⟨(P₀.nonempty_of_mem_parts hB).card_pos,
          (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)⟩)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconst : (∏ B ∈ P₀.parts with #B = i, (#B)!) = ∏ B ∈ P₀.parts with #B = i, i ! :=
      Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
    rw [hconst, Finset.prod_const, ← count_parts_partShape P₀ i, hP₀]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [card_parts_size_equiv p hP₀ hP, ← Finset.prod_mul_distrib]

/-- Set-partition enumeration identity: the number of set partitions of `Fin m` of block-size
shape `p` multiplied by $\prod_{i=1}^m (i!)^{c_i(p)} c_i(p)!$ equals $m!$. -/
theorem card_finpartitionsOfShape_mul (m : ℕ) (p : m.Partition) :
    #(finpartitionsOfShape p) *
        (∏ i ∈ Finset.Icc 1 m, (i !) ^ p.parts.count i * (p.parts.count i)!) =
      m ! := by
  obtain ⟨P₀, hP₀⟩ := exists_finpartition_partShape_eq m p
  have hmaps : ∀ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      mapPerm g P₀ ∈ finpartitionsOfShape p := fun g _ ↦
    mem_finpartitionsOfShape.mpr ((partShape_mapPerm g P₀).trans hP₀)
  have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m ! := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard_perm, Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ P ∈ finpartitionsOfShape p,
      #{g : Equiv.Perm (Fin m) | mapPerm g P₀ = P} =
        ∏ i ∈ Finset.Icc 1 m, (i !) ^ p.parts.count i * (p.parts.count i)! := fun P hP ↦
    card_filter_mapPerm_eq p hP₀ (mem_finpartitionsOfShape.mp hP)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Exact division formula for the number of set partitions of `Fin m` of shape `p`:
$|\Omega_p| = \frac{m!}{\prod_{i=1}^m (i!)^{c_i(p)} c_i(p)!}$. -/
theorem card_finpartitionsOfShape_eq (m : ℕ) (p : m.Partition) :
    #(finpartitionsOfShape p) =
      m ! / ∏ i ∈ Finset.Icc 1 m, (i !) ^ p.parts.count i * (p.parts.count i)! :=
  Nat.eq_div_of_mul_eq_left (Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (Nat.factorial_pos i) _) (Nat.factorial_pos _)).ne'
    (card_finpartitionsOfShape_mul m p)

/-- Coefficient reconciliation identity relating the inverse shape count factor to the
partition cycle-size factor over any field of characteristic zero. -/
theorem remark_coeff_identity {R : Type*} [Field R] [CharZero R] (m : ℕ) (p : m.Partition) :
    ((-1 : R) ^ m * (m ! : R) / (#(finpartitionsOfShape p) : R)) *
        (∏ i ∈ Finset.Icc 1 m,
          (-1 : R) ^ p.parts.count i /
            (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
      (-1 : R) ^ (m - p.parts.card) *
        ∏ i ∈ Finset.Icc 1 m, ((i - 1)! : R) ^ p.parts.count i := by
  have hmul : (#(finpartitionsOfShape p) : R) *
      (∏ i ∈ Finset.Icc 1 m, ((i ! : R) ^ p.parts.count i * ((p.parts.count i)! : R))) =
      (m ! : R) := by exact_mod_cast card_finpartitionsOfShape_mul m p
  have hshape_ne : (#(finpartitionsOfShape p) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_finpartitionsOfShape_pos m p).ne'
  have hdiv : (m ! : R) / (#(finpartitionsOfShape p) : R) =
      ∏ i ∈ Finset.Icc 1 m, ((i ! : R) ^ p.parts.count i * ((p.parts.count i)! : R)) := by
    rw [← hmul, mul_comm, mul_div_cancel_right₀ _ hshape_ne]
  rw [mul_div_assoc, hdiv, mul_assoc, ← Finset.prod_mul_distrib]
  have heach : ∀ i ∈ Finset.Icc 1 m,
      ((i ! : R) ^ p.parts.count i * ((p.parts.count i)! : R)) *
        ((-1 : R) ^ p.parts.count i /
          (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
        (-1 : R) ^ p.parts.count i * ((i - 1)! : R) ^ p.parts.count i := fun i hi ↦ by
    have hi_pos : 0 < i := (Finset.mem_Icc.mp hi).1
    have hfac : (i ! : R) = (i : R) * ((i - 1)! : R) := by
      exact_mod_cast (Nat.mul_factorial_pred hi_pos.ne').symm
    have hden : ((p.parts.count i)! : R) * (i : R) ^ p.parts.count i ≠ 0 := mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hi_pos.ne'))
    rw [hfac, mul_pow]
    calc (((i : R) ^ p.parts.count i * ((i - 1)! : R) ^ p.parts.count i) *
            ((p.parts.count i)! : R)) *
          ((-1 : R) ^ p.parts.count i / (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i))
        = (-1 : R) ^ p.parts.count i * ((i - 1)! : R) ^ p.parts.count i *
            ((((p.parts.count i)! : R) * (i : R) ^ p.parts.count i) /
              (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) := by ring
      _ = (-1 : R) ^ p.parts.count i * ((i - 1)! : R) ^ p.parts.count i := by
          rw [div_self hden, mul_one]
  rw [Finset.prod_congr rfl heach, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_Icc_self_count_parts p, ← mul_assoc]
  congr 1
  have hsplit : (m - p.parts.card) + p.parts.card = m :=
    Nat.sub_add_cancel (Nat.Partition.card_parts_le p)
  have hpow_m : (-1 : R) ^ m = (-1 : R) ^ (m - p.parts.card + p.parts.card) := by rw [hsplit]
  rw [hpow_m, pow_add, mul_assoc, ← mul_pow]
  simp

/-! ### Fiber partitions, orbit partitions, and isotropy sign cancellation -/

/-- The partition of `Fin m` into the nonempty fibers of `N : Fin m → ℕ`. -/
def fiberPartition {m : ℕ} (N : Fin m → ℕ) :
    Finpartition (Finset.univ : Finset (Fin m)) :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker N)
    (fun i j ↦ inferInstanceAs (Decidable (N i = N j)))

/-- Unfolding identity for `fiberPartition`. -/
theorem fiberPartition_def {m : ℕ} (N : Fin m → ℕ) :
    fiberPartition N = @Finpartition.ofSetoid _ _ _ (Setoid.ker N)
      (fun i j ↦ inferInstanceAs (Decidable (N i = N j))) := by rfl

/-- Two indices lie in the same block of `fiberPartition N` iff `N` assigns them the same
value. -/
@[simp]
theorem mem_part_fiberPartition {m : ℕ} (N : Fin m → ℕ) {i j : Fin m} :
    j ∈ (fiberPartition N).part i ↔ N i = N j := by
  rw [fiberPartition_def]
  exact @Finpartition.mem_part_ofSetoid_iff_rel _ _ i _ (Setoid.ker N)
    (fun x y ↦ inferInstanceAs (Decidable (N x = N y))) j

/-- A set partition `P` refines `fiberPartition N` iff `N` is constant on every block of `P`. -/
theorem le_fiberPartition_iff {m : ℕ} (N : Fin m → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    P ≤ fiberPartition N ↔ ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B, N i = N j := by
  rw [Finpartition.le_iff_forall_part_subset]
  refine ⟨fun h B hB i hi j hj ↦ ?_, fun h i j hj ↦ ?_⟩
  · have hsub := h i; rw [P.part_eq_of_mem hB hi] at hsub
    exact (mem_part_fiberPartition N).mp (hsub hj)
  · rw [mem_part_fiberPartition]
    exact h (P.part i) (P.part_mem.mpr (Finset.mem_univ i)) i
      (P.mem_part (Finset.mem_univ i)) j hj

/-- The partition of `Fin m` into the cycle orbits of a permutation `σ : Equiv.Perm (Fin m)`. -/
noncomputable def orbitPartition {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Finpartition (Finset.univ : Finset (Fin m)) :=
  @Finpartition.ofSetoid _ _ _ (Equiv.Perm.SameCycle.setoid σ)
    (fun i j ↦ Classical.propDecidable (σ.SameCycle i j))

/-- Two indices lie in the same block of `orbitPartition σ` iff they lie in the same cycle of
`σ`. -/
@[simp]
theorem mem_part_orbitPartition {m : ℕ} (σ : Equiv.Perm (Fin m)) {i j : Fin m} :
    j ∈ (orbitPartition σ).part i ↔ σ.SameCycle i j := by
  classical
  rw [orbitPartition]
  exact @Finpartition.mem_part_ofSetoid_iff_rel _ _ i _ (Equiv.Perm.SameCycle.setoid σ) _ j

private theorem card_parts_orbitPartition {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    #(orbitPartition σ).parts = TauCeti.orbitCount σ := by
  classical
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun q _ ↦ Quotient.liftOn (s := Equiv.Perm.SameCycle.setoid σ) q
      (fun a ↦ (orbitPartition σ).part a) fun a b hab ↦ ?_) ?_ ?_ ?_
  · ext c; simp only [mem_part_orbitPartition]
    exact ⟨fun hca ↦ (Equiv.Perm.SameCycle.symm hab).trans hca, fun hcb ↦ hab.trans hcb⟩
  · exact fun q _ ↦ Quotient.inductionOn q fun a ↦
      (orbitPartition σ).part_mem.mpr (Finset.mem_univ a)
  · intro q₁ _ q₂ _ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ ?_) h
    apply Quotient.sound
    change σ.SameCycle a b
    rw [← mem_part_orbitPartition σ]
    change (orbitPartition σ).part a = (orbitPartition σ).part b at hab
    rw [hab]
    exact (orbitPartition σ).mem_part (Finset.mem_univ b)
  · intro B hB
    obtain ⟨a, ha⟩ := (orbitPartition σ).nonempty_of_mem_parts hB
    exact ⟨Quotient.mk _ a, Finset.mem_univ _, (orbitPartition σ).part_eq_of_mem hB ha⟩

/-- The sign of `σ : Equiv.Perm (Fin m)` is determined by the block count of
`orbitPartition σ`. -/
theorem sign_orbitPartition {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (m - #(orbitPartition σ).parts) := by
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin,
    card_parts_orbitPartition]

/-- The orbit partition of `σ` refines `fiberPartition N` iff `σ` preserves the fibers of
`N`. -/
theorem orbitPartition_le_fiberPartition_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (N : Fin m → ℕ) :
    orbitPartition σ ≤ fiberPartition N ↔ ∀ i, N (σ i) = N i := by
  rw [Finpartition.le_iff_forall_part_subset]
  refine ⟨fun h i ↦ ((mem_part_fiberPartition N).mp
      (h i ((mem_part_orbitPartition σ).mpr ⟨1, by simp⟩))).symm, fun h i j hj ↦ ?_⟩
  have hinv : ∀ z : Fin m, N (σ⁻¹ z) = N z := fun z ↦ by
    rw [← h (σ⁻¹ z)]; simp
  rw [mem_part_orbitPartition] at hj; rw [mem_part_fiberPartition]
  obtain ⟨k, rfl⟩ := hj
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, h, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      hinv, ih]

/-- For each set partition `P` of `Fin m`, the number of permutations `σ : Equiv.Perm (Fin m)`
whose orbit partition equals `P` is $\prod_{B \in P} (|B| - 1)!$. -/
theorem card_filter_orbitPartition_eq {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) :
    #{σ : Equiv.Perm (Fin m) | orbitPartition σ = P} = ∏ B ∈ P.parts, (#B - 1)! := by
  classical
  let e₀ : Fin m ≃ Σ B : P.parts, B.1 := (univEquiv m).trans P.equivSigmaParts
  have he₀_apply : ∀ {B : P.parts} {x : Fin m} (hx : x ∈ B.1), e₀ x = ⟨B, ⟨x, hx⟩⟩ :=
    fun {B} {x} hx ↦ by
      have hsym : e₀.symm ⟨B, ⟨x, hx⟩⟩ = x := rfl
      conv_lhs => rw [← hsym]
      exact e₀.apply_symm_apply _
  let SingleCycles := ∀ B : P.parts, {π : Equiv.Perm B.1 // TauCeti.orbitCount π = 1}
  have heq : {σ : Equiv.Perm (Fin m) // orbitPartition σ = P} ≃ SingleCycles :=
    { toFun := fun ⟨σ, hσ⟩ B ↦ by
        have hpres : ∀ x : Fin m, x ∈ B.1 → σ x ∈ B.1 := fun x hx ↦ by
          have horb : σ x ∈ (orbitPartition σ).part x :=
            (mem_part_orbitPartition σ).mpr ⟨1, by simp⟩
          rwa [hσ, P.part_eq_of_mem B.2 hx] at horb
        have hpres_inv : ∀ y : Fin m, y ∈ B.1 → σ⁻¹ y ∈ B.1 := fun y hy ↦ by
          have horb : σ⁻¹ y ∈ (orbitPartition σ).part y :=
            (mem_part_orbitPartition σ).mpr ⟨-1, by simp⟩
          rwa [hσ, P.part_eq_of_mem B.2 hy] at horb
        let πB : Equiv.Perm B.1 := σ.subtypePerm fun x ↦
          ⟨fun hx ↦ by simpa using hpres_inv (σ x) hx, fun hx ↦ hpres x hx⟩
        refine ⟨πB, ?_⟩
        have : Nonempty B.1 := (P.nonempty_of_mem_parts B.2).to_subtype
        refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
        rw [Equiv.Perm.sameCycle_subtypePerm, ← mem_part_orbitPartition σ, hσ,
          P.part_eq_of_mem B.2 x.2]
        exact y.2
      invFun := fun π ↦ by
        let σ : Equiv.Perm (Fin m) :=
          e₀.trans ((Equiv.sigmaCongrRight fun B ↦ (π B).1).trans e₀.symm)
        have hσ_apply : ∀ {B : P.parts} {x : Fin m} (hx : x ∈ B.1),
            σ x = ((π B).1 ⟨x, hx⟩).1 := fun {B} {x} hx ↦ by
          dsimp only [σ, Equiv.trans_apply]; rw [he₀_apply hx]; rfl
        have hσ_zpow : ∀ (k : ℤ) {B : P.parts} {x : Fin m} (hx : x ∈ B.1),
            (σ ^ k) x = (((π B).1 ^ k) ⟨x, hx⟩).1 := fun k B x hx ↦ by
          induction k using Int.induction_on with
          | zero => simp
          | succ k ih =>
            rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
              hσ_apply (((π B).1 ^ (k : ℤ)) ⟨x, hx⟩).2]
            simp [zpow_add]
          | pred k ih =>
            rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih]
            have hpre : σ⁻¹ (((π B).1 ^ (-(k : ℤ))) ⟨x, hx⟩).1 =
                (((π B).1)⁻¹ (((π B).1 ^ (-(k : ℤ))) ⟨x, hx⟩)).1 := by
              apply σ.injective
              change σ (σ.symm (((π B).1 ^ (-(k : ℤ))) ⟨x, hx⟩).1) = _
              rw [σ.apply_symm_apply, hσ_apply (((π B).1)⁻¹ _).2]
              exact congrArg Subtype.val (((π B).1).apply_symm_apply _).symm
            rw [hpre, ← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add, add_comm (-1 : ℤ),
              ← sub_eq_add_neg]
        refine ⟨σ, Finpartition.ext_of_part fun i _ ↦ ?_⟩
        ext j; rw [mem_part_orbitPartition]
        let B : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
        have hi : i ∈ B.1 := P.mem_part (Finset.mem_univ i)
        refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hσ_zpow k hi ▸ (((π B).1 ^ k) ⟨i, hi⟩).2), fun hj ↦ ?_⟩
        obtain ⟨k, hk⟩ := (TauCeti.orbitCount_le_one_iff.mp (π B).2.le) ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨k, (hσ_zpow k hi).trans (congrArg Subtype.val hk)⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.Perm.ext fun x ↦ by
        have hx : x ∈ P.part x := P.mem_part (Finset.mem_univ x)
        let B : P.parts := ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩
        change e₀.symm (Equiv.sigmaCongrRight _ (e₀ x)) = σ x
        rw [he₀_apply (B := B) hx]; rfl)
      right_inv := fun π ↦ funext fun B ↦ Subtype.ext (Equiv.Perm.ext fun ⟨x, hx⟩ ↦
        Subtype.ext (by
          let σ : Equiv.Perm (Fin m) :=
            e₀.trans ((Equiv.sigmaCongrRight fun B ↦ (π B).1).trans e₀.symm)
          have he₀_symm : ∀ {C : P.parts} (y : C.1), e₀.symm ⟨C, y⟩ = y.1 := fun _ ↦ rfl
          change σ x = ((π B).1 ⟨x, hx⟩).1
          dsimp only [σ, Equiv.trans_apply]
          rw [he₀_apply (B := B) hx, Equiv.sigmaCongrRight_apply]
          exact he₀_symm _)) }
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_pi]
  have hB_card : ∀ B : P.parts,
      Fintype.card {π : Equiv.Perm B.1 // TauCeti.orbitCount π = 1} = (#B.1 - 1)! := fun B ↦ by
    rw [Fintype.card_subtype, Equiv.Perm.card_filter_orbitCount_eq 1, Fintype.card_coe]
    have hpred : (#B.1 - 1) + 1 = #B.1 := Nat.sub_add_cancel (P.nonempty_of_mem_parts B.2).card_pos
    rw [← hpred, Nat.stirlingFirst_one_right, Nat.add_sub_cancel]
  simp_rw [hB_card]
  exact Finset.prod_coe_sort P.parts (fun B ↦ (#B - 1)!)

/-- Isotropy-group sign cancellation identity: over any commutative ring `R`, the signed
cycle-arrangement sum over set partitions refining `fiberPartition N` equals `1` when `N` is
injective and `0` otherwise. -/
theorem sum_finpartition_le_fiberPartition {R : Type*} [CommRing R] {m : ℕ} (N : Fin m → ℕ) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin m)) with P ≤ fiberPartition N,
        (-1 : R) ^ (m - #P.parts) * ∏ B ∈ P.parts, ((#B - 1)! : R) =
      if Function.Injective N then 1 else 0 := by
  classical
  have hcast_sign : ∀ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ (m - #(orbitPartition σ).parts) := fun σ ↦ by
    rw [sign_orbitPartition σ, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter fun σ ↦ ∀ i, N (σ i) = N i
  let T : Finset (Finpartition (Finset.univ : Finset (Fin m))) :=
    Finset.univ.filter fun P ↦ P ≤ fiberPartition N
  have hterm : ∀ P ∈ T,
      (-1 : R) ^ (m - #P.parts) * (∏ B ∈ P.parts, ((#B - 1)! : R)) =
        ∑ σ ∈ S with orbitPartition σ = P, ((Equiv.Perm.sign σ : ℤ) : R) := fun P hP ↦ by
    have hsub : S.filter (fun σ ↦ orbitPartition σ = P) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ orbitPartition σ = P) := by
      ext σ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hσ; rw [← orbitPartition_le_fiberPartition_iff, hσ]; exact (Finset.mem_filter.mp hP).2
    rw [hsub, Finset.sum_congr rfl fun σ hσ ↦ by rw [hcast_sign, (Finset.mem_filter.mp hσ).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm, ← Nat.cast_prod, card_filter_orbitPartition_eq P]
  have hmaps : ∀ σ ∈ S, orbitPartition σ ∈ T := fun σ hσ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (orbitPartition_le_fiberPartition_iff σ N).mpr (Finset.mem_filter.mp hσ).2⟩
  have hdec : (∑ P : Finpartition (Finset.univ : Finset (Fin m)) with P ≤ fiberPartition N,
        (-1 : R) ^ (m - #P.parts) * ∏ B ∈ P.parts, ((#B - 1)! : R)) =
      ∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : R) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_congr rfl hterm]
  rw [hdec]
  by_cases hinj : Function.Injective N
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hinj h)]
    have hS : S = {1} := by
      ext σ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Equiv.Perm.ext fun i ↦ hinj (h i), fun h i ↦ by rw [h]; rfl⟩
    rw [hS, Finset.sum_singleton, Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hinj)]
    obtain ⟨i, j, hNij, hij⟩ : ∃ i j : Fin m, N i = N j ∧ i ≠ j := by
      simpa [Function.Injective, not_forall, exists_prop] using hinj
    let τ : Equiv.Perm (Fin m) := Equiv.swap i j
    have hτ_mem : ∀ σ ∈ S, τ * σ ∈ S := fun σ hσ ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro k
      have hτ_fix : ∀ x : Fin m, N (τ x) = N x := fun x ↦ by
        dsimp only [τ]
        by_cases hxi : x = i
        · subst hxi; rw [Equiv.swap_apply_left, hNij]
        · by_cases hxj : x = j
          · subst hxj; rw [Equiv.swap_apply_right, hNij]
          · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rw [Equiv.Perm.mul_apply, hτ_fix, hσ k]
    refine Finset.sum_involution (fun σ _ ↦ τ * σ) ?_ ?_ hτ_mem ?_
    · intro σ _; rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, neg_one_mul, Units.val_neg,
        Int.cast_neg, add_neg_cancel]
    · intro σ _ _ hfix
      have hτ1 : τ = 1 := mul_right_cancel (hfix.trans (one_mul σ).symm)
      have hi_eq : τ i = i := by rw [hτ1]; rfl
      rw [show τ i = j from Equiv.swap_apply_left i j] at hi_eq
      exact hij hi_eq.symm
    · intro σ _; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

end Papers.arxiv_2102_00821

end

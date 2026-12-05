module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05837.InverseCategory
public import Papers.arxiv_2109_05837.RigCategory
public import Papers.arxiv_2109_05837.PatternMatching
public import Papers.arxiv_2109_05837.Kastl

/-!
# The `PId_S` and `PId⊕_S` Models (`arXiv:2109.05837`, Examples 2.8, 2.12, 3.3, 4.16)

This module constructs the concrete inverse-category and join-inverse-rig-category models
`PId_S` and `PId⊕_S` from Chardonnet, Lemonnier, and Valiron (`arXiv:2109.05837`):

- `PId S` (`ex:pid`): the one-object join inverse monoidal category of subsets of `S` under
  intersection, with restriction order coinciding with subset inclusion (Example 2.12).
- `PIdPlus S` (`PId⊕_S`, `ex:pid`, `ex:pidrig`): sets with labeled partial bijections, forming
  a full `JoinInverseRigCategory` where `𝟙 1` is not even weakly non-decomposable whenever `S`
  has at least two elements (`ex:pidsub`).

## Main definitions

- `PId`, `PIdHom`: the category `PId_S`.
- `PIdPlus`, `PIdPlusHom`: the join inverse rig category `PId⊕_S`.

## Main results

- `pid_resLE_iff`, `pidPlus_resLE_iff`: order characterizations (Example 2.12).
- `pidPlus_id1_not_wnd`: `𝟙 1` is not `wnd` in `PId⊕_S` when `Nontrivial S` (`ex:pidsub`).
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory
open MonoidalCategory
open BraidedCategory

universe u w

/-! ### Section 1: The One-Object Inverse Category `PId_S` (`ex:pid`, Example 2.12) -/

/-- The single object of the category `PId_S` (`ex:pid`, `main.tex:752-765`). -/
inductive PId (S : Type w) : Type w
  | star : PId S

/-- Morphisms in `PId_S` are subsets `Y ⊆ S`. -/
@[ext] structure PIdHom (S : Type w) : Type w where
  /-- The underlying subset of `S`. -/
  subset : Set S

instance (S : Type w) : Category.{w} (PId S) where
  Hom _ _ := PIdHom S
  id _ := ⟨Set.univ⟩
  comp X Y := ⟨X.subset ∩ Y.subset⟩
  id_comp X := PIdHom.ext (Set.univ_inter X.subset)
  comp_id X := PIdHom.ext (Set.inter_univ X.subset)
  assoc X Y Z := PIdHom.ext (Set.inter_assoc X.subset Y.subset Z.subset)

instance (S : Type w) : RestrictionCategory (PId S) where
  res X := X
  res_comp_self X := PIdHom.ext (Set.inter_self X.subset)
  res_comm X Y := PIdHom.ext (Set.inter_comm X.subset Y.subset)
  res_comp_res _ _ := rfl
  comp_res X Y := PIdHom.ext (by
    change X.subset ∩ Y.subset = (X.subset ∩ Y.subset) ∩ X.subset
    ext s
    simp only [Set.mem_inter_iff]
    tauto)

instance (S : Type w) : InverseCategory (PId S) where
  pinv X := X
  comp_pinv X := PIdHom.ext (Set.inter_self X.subset)
  pinv_comp X := PIdHom.ext (Set.inter_self X.subset)

/-- Order characterization in `PId_S` (Example 2.12, `main.tex:844-845`): `X ≤ Y ↔ X ⊆ Y`. -/
theorem pid_resLE_iff {S : Type w} {A B : PId S} (X Y : A ⟶ B) :
    ResLE X Y ↔ X.subset ⊆ Y.subset := by
  rw [resLE_iff]
  change PIdHom.mk (X.subset ∩ Y.subset) = X ↔ X.subset ⊆ Y.subset
  constructor
  · intro h
    have hset : X.subset ∩ Y.subset = X.subset := congrArg PIdHom.subset h
    exact Set.inter_eq_left.mp hset
  · intro hsub
    exact PIdHom.ext (Set.inter_eq_left.mpr hsub)

instance (S : Type w) : JoinInverseCategory (PId S) where
  sJoin T _ := ⟨⋃ X ∈ T, X.subset⟩
  le_sJoin := fun _ X hX ↦ by
    rw [pid_resLE_iff]
    intro s hs
    exact Set.mem_iUnion.mpr ⟨X, Set.mem_iUnion.mpr ⟨hX, hs⟩⟩
  sJoin_le := fun _ Y hY ↦ by
    rw [pid_resLE_iff]
    intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨X, hX⟩
    rcases Set.mem_iUnion.mp hX with ⟨hXT, hsX⟩
    exact (pid_resLE_iff X Y).mp (hY X hXT) hsX
  res_sJoin := fun {_ _} {T} _ ↦ by
    refine PIdHom.ext ?_
    change (⋃ X ∈ T, X.subset) = ⋃ Z ∈ (res '' T), Z.subset
    ext s
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨X, hX, hs⟩
      exact ⟨res X, ⟨X, hX, rfl⟩, hs⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, hs⟩
      exact ⟨X, hX, hs⟩
  sJoin_comp := fun {_ _ _} {T} _ Y ↦ by
    refine PIdHom.ext ?_
    change (⋃ X ∈ T, X.subset) ∩ Y.subset = ⋃ Z ∈ (· ≫ Y) '' T, Z.subset
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨⟨X, hX, hsX⟩, hsY⟩
      exact ⟨X ≫ Y, ⟨X, hX, rfl⟩, ⟨hsX, hsY⟩⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, ⟨hsX, hsY⟩⟩
      exact ⟨⟨X, hX, hsX⟩, hsY⟩
  comp_sJoin := fun {_ _ _} Y {T} _ ↦ by
    refine PIdHom.ext ?_
    change Y.subset ∩ (⋃ X ∈ T, X.subset) = ⋃ Z ∈ (Y ≫ ·) '' T, Z.subset
    ext s
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨hsY, ⟨X, hX, hsX⟩⟩
      exact ⟨Y ≫ X, ⟨X, hX, rfl⟩, ⟨hsY, hsX⟩⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, ⟨hsY, hsX⟩⟩
      exact ⟨hsY, ⟨X, hX, hsX⟩⟩

instance (S : Type w) : MonoidalCategory (PId S) where
  tensorObj _ _ := .star
  tensorUnit := .star
  tensorHom X Y := ⟨X.subset ∩ Y.subset⟩
  whiskerLeft _ _ _ Y := ⟨Set.univ ∩ Y.subset⟩
  whiskerRight X _ := ⟨X.subset ∩ Set.univ⟩
  associator _ _ _ := Iso.refl (PId.star : PId S)
  leftUnitor _ := Iso.refl (PId.star : PId S)
  rightUnitor _ := Iso.refl (PId.star : PId S)
  tensorHom_def X Y := PIdHom.ext (by
    change X.subset ∩ Y.subset = (X.subset ∩ Set.univ) ∩ (Set.univ ∩ Y.subset)
    simp)
  id_tensorHom_id _ _ := PIdHom.ext (Set.inter_univ Set.univ)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := PIdHom.ext (by
    change (f₁.subset ∩ f₂.subset) ∩ (g₁.subset ∩ g₂.subset) =
      (f₁.subset ∩ g₁.subset) ∩ (f₂.subset ∩ g₂.subset)
    ext s
    simp only [Set.mem_inter_iff]
    tauto)
  whiskerLeft_id _ _ := PIdHom.ext (Set.univ_inter Set.univ)
  id_whiskerRight _ _ := PIdHom.ext (Set.inter_univ Set.univ)
  associator_naturality f₁ f₂ f₃ := PIdHom.ext (by
    change ((f₁.subset ∩ f₂.subset) ∩ f₃.subset) ∩ Set.univ =
      Set.univ ∩ (f₁.subset ∩ (f₂.subset ∩ f₃.subset))
    ext s
    simp only [Set.mem_inter_iff, Set.mem_univ]
    tauto)
  leftUnitor_naturality f := PIdHom.ext (by
    change (Set.univ ∩ f.subset) ∩ Set.univ = Set.univ ∩ f.subset
    simp)
  rightUnitor_naturality f := PIdHom.ext (by
    change (f.subset ∩ Set.univ) ∩ Set.univ = Set.univ ∩ f.subset
    simp)
  pentagon _ _ _ _ := PIdHom.ext (by
    simp only [Iso.refl_hom]
    change ((Set.univ ∩ Set.univ) ∩ (Set.univ ∩ (Set.univ ∩ Set.univ))) = Set.univ ∩ Set.univ
    simp)
  triangle _ _ := PIdHom.ext (by
    simp only [Iso.refl_hom]
    change Set.univ ∩ (Set.univ ∩ Set.univ) = Set.univ ∩ Set.univ
    simp)

/-! ### Section 2: The Join Inverse Rig Category `PId⊕_S` (`ex:pid`, `ex:pidrig`, `ex:pidsub`) -/

/-- Domain restriction partial bijection `f ∘ f⁻¹` on `α`. -/
@[expose] def pequivRes {α β : Type u} (f : α ≃. β) : α ≃. α where
  toFun a := if (f a).isSome then some a else none
  invFun a := if (f a).isSome then some a else none
  inv a b := by
    by_cases hb : (f b).isSome <;> by_cases ha : (f a).isSome
    · simp only [ha, hb, ↓reduceIte, Option.some.injEq]
      exact eq_comm
    · simp only [ha, hb, ↓reduceIte, reduceCtorEq, Option.some.injEq, iff_false]
      rintro rfl
      exact ha hb
    · simp only [ha, hb, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff]
      rintro rfl
      exact hb ha
    · simp only [ha, hb, ↓reduceIte, reduceCtorEq]

/-- Evaluation of `pequivRes`. -/
@[simp] theorem pequivRes_apply {α β : Type u} (f : α ≃. β) (a : α) :
    pequivRes f a = if (f a).isSome then some a else none := rfl

private theorem pequiv_trans_apply {α β γ : Type*} (f : α ≃. β) (g : β ≃. γ) (a : α) :
    (f.trans g) a = (f a).bind g := rfl

/-- Objects of `PId⊕_S` (`ex:pid`, `main.tex:766-782`): sets (types) at universe `u`. -/
structure PIdPlus (S : Type w) : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u

/-- Morphisms in `PId⊕_S`: pairs `(σ_f, {X^f_a})` where `σ_f : A ≃. B` is a partial
bijection and `X^f_a ⊆ S` for each `a ∈ dom(σ_f)` (normalized to `∅` outside `dom(σ_f)`). -/
@[ext] structure PIdPlusHom (S : Type w) (A B : PIdPlus.{u} S) : Type (max u w) where
  /-- Underlying partial bijection `σ_f`. -/
  toPEquiv : A.carrier ≃. B.carrier
  /-- Subset label `X^f_a ⊆ S` assigned to each `a : A.carrier`. -/
  label : A.carrier → Set S
  /-- Outside the domain of `σ_f`, the normalized label is `∅`. -/
  label_of_none : ∀ a, toPEquiv a = none → label a = ∅

/-- Pointwise extensionality for morphisms in `PId⊕_S`. -/
theorem PIdPlusHom.ext_apply {S : Type w} {A B : PIdPlus.{u} S} {f g : PIdPlusHom S A B}
    (hmap : ∀ a, f.toPEquiv a = g.toPEquiv a) (hlab : ∀ a, f.label a = g.label a) : f = g :=
  PIdPlusHom.ext (PEquiv.ext hmap) (funext hlab)

/-- Composition of morphisms in `PId⊕_S` (`ex:pid`). -/
@[expose] def pidPlusComp {S : Type w} {A B D : PIdPlus.{u} S}
    (f : PIdPlusHom S A B) (g : PIdPlusHom S B D) : PIdPlusHom S A D where
  toPEquiv := f.toPEquiv.trans g.toPEquiv
  label a := match f.toPEquiv a with
    | none => ∅
    | some b => if (g.toPEquiv b).isSome then f.label a ∩ g.label b else ∅
  label_of_none a ha := by
    change (f.toPEquiv a).bind g.toPEquiv = none at ha
    cases hf : f.toPEquiv a with
    | none => rfl
    | some b =>
      simp only [hf, Option.bind_some] at ha
      simp [ha]

instance (S : Type w) : Category.{max u w} (PIdPlus.{u} S) where
  Hom A B := PIdPlusHom S A B
  id A :=
    { toPEquiv := PEquiv.refl A.carrier
      label := fun _ ↦ Set.univ
      label_of_none := fun _ h ↦ nomatch h }
  comp := pidPlusComp
  id_comp f := PIdPlusHom.ext_apply
    (fun a ↦ congrArg (fun k : _ ≃. _ ↦ k a) (PEquiv.refl_trans f.toPEquiv))
    (fun a ↦ by
      change (if (f.toPEquiv a).isSome then Set.univ ∩ f.label a else ∅) = f.label a
      cases hf : f.toPEquiv a with
      | none => simp [f.label_of_none a hf]
      | some b => simp)
  comp_id f := PIdPlusHom.ext_apply
    (fun a ↦ congrArg (fun k : _ ≃. _ ↦ k a) (PEquiv.trans_refl f.toPEquiv))
    (fun a ↦ by
      change (match f.toPEquiv a with
        | none => ∅
        | some b => if (some b).isSome then f.label a ∩ Set.univ else ∅) = f.label a
      cases hf : f.toPEquiv a with
      | none => exact (f.label_of_none a hf).symm
      | some b => simp)
  assoc f g h := PIdPlusHom.ext_apply
    (fun a ↦ congrArg (fun k : _ ≃. _ ↦ k a)
      (PEquiv.trans_assoc f.toPEquiv g.toPEquiv h.toPEquiv))
    (fun a ↦ by
      simp only [pidPlusComp, PEquiv.trans]
      cases hf : f.toPEquiv a with
      | none => simp [hf]
      | some b =>
        cases hg : g.toPEquiv b with
        | none => simp [hf, hg]
        | some d =>
          cases hh : h.toPEquiv d with
          | none => simp [hf, hg, hh]
          | some e => simp [hf, hg, hh, Set.inter_assoc])

/-- Underlying partial bijection of an identity morphism in `PId⊕_S`. -/
@[simp] theorem pidPlus_id_toPEquiv {S : Type w} (A : PIdPlus.{u} S) :
    (𝟙 A : A ⟶ A).toPEquiv = PEquiv.refl A.carrier := by rfl

/-- Label of an identity morphism in `PId⊕_S`. -/
@[simp] theorem pidPlus_id_label {S : Type w} (A : PIdPlus.{u} S) (a : A.carrier) :
    (𝟙 A : A ⟶ A).label a = Set.univ := by rfl

/-- Underlying partial bijection of a composite in `PId⊕_S`. -/
@[simp] theorem pidPlus_comp_toPEquiv {S : Type w} {A B D : PIdPlus.{u} S}
    (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toPEquiv = f.toPEquiv.trans g.toPEquiv := by rfl

/-- Label of a composite in `PId⊕_S`. -/
theorem pidPlus_comp_label {S : Type w} {A B D : PIdPlus.{u} S}
    (f : A ⟶ B) (g : B ⟶ D) (a : A.carrier) :
    (f ≫ g).label a = match f.toPEquiv a with
      | none => ∅
      | some b => if (g.toPEquiv b).isSome then f.label a ∩ g.label b else ∅ := by rfl

/-- Restriction of a morphism in `PId⊕_S`. -/
@[expose] def pidPlusRes {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) : A ⟶ A where
  toPEquiv := pequivRes f.toPEquiv
  label := f.label
  label_of_none a ha := by
    change (if (f.toPEquiv a).isSome then some a else none) = none at ha
    cases hf : f.toPEquiv a with
    | none => exact f.label_of_none a hf
    | some _ => simp [hf] at ha

/-- Partial inverse of a morphism in `PId⊕_S`. -/
@[expose] def pidPlusPinv {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) : B ⟶ A where
  toPEquiv := f.toPEquiv.symm
  label b := match f.toPEquiv.symm b with
    | none => ∅
    | some a => f.label a
  label_of_none b hb := by simp [hb]

instance (S : Type w) : RestrictionCategory (PIdPlus.{u} S) where
  res := pidPlusRes
  res_comp_self f := PIdPlusHom.ext_apply
    (fun a ↦ by
      change (if (f.toPEquiv a).isSome then some a else none).bind f.toPEquiv = f.toPEquiv a
      cases hf : f.toPEquiv a <;> simp [hf])
    (fun a ↦ by
      rw [pidPlus_comp_label]
      change (match (if (f.toPEquiv a).isSome then some a else none) with
        | none => ∅
        | some b => if (f.toPEquiv b).isSome then f.label a ∩ f.label b else ∅) = f.label a
      cases hf : f.toPEquiv a with
      | none => exact (f.label_of_none a hf).symm
      | some _ => simp [hf])
  res_comm f g := PIdPlusHom.ext_apply
    (fun a ↦ by
      change (if (f.toPEquiv a).isSome then some a else none).bind (pequivRes g.toPEquiv) =
        (if (g.toPEquiv a).isSome then some a else none).bind (pequivRes f.toPEquiv)
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv a <;> simp [pequivRes_apply, hf, hg])
    (fun a ↦ by
      rw [pidPlus_comp_label, pidPlus_comp_label]
      change (match pequivRes f.toPEquiv a with
          | none => ∅
          | some b => if (pequivRes g.toPEquiv b).isSome then f.label a ∩ g.label b else ∅) =
        (match pequivRes g.toPEquiv a with
          | none => ∅
          | some b => if (pequivRes f.toPEquiv b).isSome then g.label a ∩ f.label b else ∅)
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv a <;>
        simp [pequivRes_apply, hf, hg, Set.inter_comm])
  res_comp_res f g := PIdPlusHom.ext_apply
    (fun a ↦ by
      change pequivRes ((pequivRes g.toPEquiv).trans f.toPEquiv) a =
        ((pequivRes g.toPEquiv).trans (pequivRes f.toPEquiv)) a
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv a <;>
        simp [pequivRes_apply, PEquiv.trans, hf, hg])
    (fun a ↦ by
      change (pidPlusComp (pidPlusRes g) f).label a =
        (pidPlusComp (pidPlusRes g) (pidPlusRes f)).label a
      simp only [pidPlusComp, pidPlusRes, pequivRes_apply]
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv a <;> simp [hf])
  comp_res f g := PIdPlusHom.ext_apply
    (fun a ↦ by
      change (f.toPEquiv a).bind (pequivRes g.toPEquiv) =
        (pequivRes (f.toPEquiv.trans g.toPEquiv) a).bind f.toPEquiv
      cases hf : f.toPEquiv a with
      | none => simp [pequivRes_apply, PEquiv.trans, hf]
      | some b => cases hg : g.toPEquiv b <;> simp [pequivRes_apply, PEquiv.trans, hf, hg])
    (fun a ↦ by
      change (pidPlusComp f (pidPlusRes g)).label a =
        (pidPlusComp (pidPlusRes (pidPlusComp f g)) f).label a
      cases hf : f.toPEquiv a with
      | none => simp [pidPlusComp, pidPlusRes, pequivRes_apply, pequiv_trans_apply, hf]
      | some b =>
        cases hg : g.toPEquiv b with
        | none => simp [pidPlusComp, pidPlusRes, pequivRes_apply, pequiv_trans_apply, hf, hg]
        | some d =>
          simp only [pidPlusComp, pidPlusRes, pequivRes_apply, pequiv_trans_apply, hf, hg,
            Option.bind_some, Option.isSome_some, ↓reduceIte]
          ext s
          simp only [Set.mem_inter_iff]
          tauto)

instance (S : Type w) : InverseCategory (PIdPlus.{u} S) where
  pinv := pidPlusPinv
  comp_pinv f := PIdPlusHom.ext_apply
    (fun a ↦ by
      change (f.toPEquiv a).bind f.toPEquiv.symm = pequivRes f.toPEquiv a
      cases hf : f.toPEquiv a with
      | none => simp [pequivRes_apply, hf]
      | some b => simp [pequivRes_apply, hf, (PEquiv.eq_some_iff f.toPEquiv).mpr hf])
    (fun a ↦ by
      change (pidPlusComp f (pidPlusPinv f)).label a = f.label a
      simp only [pidPlusComp, pidPlusPinv]
      cases hf : f.toPEquiv a with
      | none => exact (f.label_of_none a hf).symm
      | some b =>
        have hsym := (PEquiv.eq_some_iff f.toPEquiv).mpr hf
        simp [hsym])
  pinv_comp f := PIdPlusHom.ext_apply
    (fun b ↦ by
      change (f.toPEquiv.symm b).bind f.toPEquiv = pequivRes f.toPEquiv.symm b
      cases hf : f.toPEquiv.symm b with
      | none => simp [pequivRes_apply, hf]
      | some a => simp [pequivRes_apply, hf, (PEquiv.eq_some_iff f.toPEquiv).mp hf])
    (fun b ↦ by
      change (pidPlusComp (pidPlusPinv f) f).label b = (pidPlusPinv f).label b
      simp only [pidPlusComp, pidPlusPinv]
      cases hf : f.toPEquiv.symm b with
      | none => rfl
      | some a =>
        have hfwd := (PEquiv.eq_some_iff f.toPEquiv).mp hf
        simp [hfwd])

/-- Underlying partial bijection of a restriction in `PId⊕_S`. -/
@[simp] theorem pidPlus_res_toPEquiv {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) :
    (res f).toPEquiv = pequivRes f.toPEquiv := by rfl

/-- Label of a restriction in `PId⊕_S`. -/
@[simp] theorem pidPlus_res_label {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) :
    (res f).label = f.label := by rfl

/-- Underlying partial bijection of a partial inverse in `PId⊕_S`. -/
@[simp] theorem pidPlus_pinv_toPEquiv {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) :
    (pinv f).toPEquiv = f.toPEquiv.symm := by rfl

/-- Label of a partial inverse in `PId⊕_S`. -/
theorem pidPlus_pinv_label {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) (b : B.carrier) :
    (pinv f).label b = match f.toPEquiv.symm b with
      | none => ∅
      | some a => f.label a := by rfl

/-- Order characterization in `PId⊕_S` (Example 2.12, `main.tex:847-850`): `f ≤ g` iff
`σ_f ≤ σ_g` (domain inclusion + agreement) and `X^f_a ⊆ X^g_a` for all `a ∈ dom(σ_f)`. -/
theorem pidPlus_resLE_iff {S : Type w} {A B : PIdPlus.{u} S} (f g : A ⟶ B) :
    ResLE f g ↔
      (∀ a b, f.toPEquiv a = some b → g.toPEquiv a = some b) ∧
      (∀ a, (f.toPEquiv a).isSome → f.label a ⊆ g.label a) := by
  rw [resLE_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b hab
      have h1 := congrArg (fun k : A ⟶ B ↦ k.toPEquiv a) h
      change (pequivRes f.toPEquiv a).bind g.toPEquiv = f.toPEquiv a at h1
      simpa [pequivRes_apply, hab] using h1
    · intro a hsome
      have h1 := congrArg (fun k : A ⟶ B ↦ k.label a) h
      change (pidPlusComp (pidPlusRes f) g).label a = f.label a at h1
      cases hf : f.toPEquiv a with
      | none => simp [hf] at hsome
      | some b =>
        have hg : g.toPEquiv a = some b := by
          have hm := congrArg (fun k : A ⟶ B ↦ k.toPEquiv a) h
          change (pequivRes f.toPEquiv a).bind g.toPEquiv = f.toPEquiv a at hm
          simpa [pequivRes_apply, hf] using hm
        simp only [pidPlusComp, pidPlusRes, pequivRes_apply, hf, hg, Option.isSome_some,
          ↓reduceIte] at h1
        exact Set.inter_eq_left.mp h1
  · rintro ⟨hmap, hlab⟩
    refine PIdPlusHom.ext_apply (fun a ↦ ?_) (fun a ↦ ?_)
    · change (pequivRes f.toPEquiv a).bind g.toPEquiv = f.toPEquiv a
      cases hf : f.toPEquiv a with
      | none => simp [pequivRes_apply, hf]
      | some b => simp [pequivRes_apply, hf, hmap a b hf]
    · change (pidPlusComp (pidPlusRes f) g).label a = f.label a
      simp only [pidPlusComp, pidPlusRes, pequivRes_apply]
      cases hf : f.toPEquiv a with
      | none => simp [f.label_of_none a hf]
      | some b =>
        have hg := hmap a b hf
        simp only [Option.isSome_some, ↓reduceIte, hg]
        exact Set.inter_eq_left.mpr (hlab a (by simp [hf]))

/-- Forgetful map from `PId⊕_S` morphisms to `PInj` morphisms. -/
@[expose] def PIdPlusHom.toPInj {S : Type w} {A B : PIdPlus.{u} S} (f : A ⟶ B) :
    (⟨A.carrier⟩ : PInj.{u}) ⟶ ⟨B.carrier⟩ :=
  ⟨f.toPEquiv⟩

/-- Inverse compatibility in `PId⊕_S` reduces to inverse compatibility of the underlying
partial bijections in `PInj`. -/
theorem pidPlus_invCompat_iff {S : Type w} {A B : PIdPlus.{u} S} (f g : A ⟶ B) :
    InvCompat f g ↔ InvCompat f.toPInj g.toPInj := by
  have hL : InvCompat f g ↔ ResCompat f g ∧ ResCompat (pinv f) (pinv g) := by
    rw [invCompat_iff, resCompat_iff, resCompat_iff]
  have hR : InvCompat f.toPInj g.toPInj ↔
      ResCompat f.toPInj g.toPInj ∧ ResCompat (pinv f.toPInj) (pinv g.toPInj) := by
    rw [invCompat_iff, resCompat_iff, resCompat_iff]
  rw [hL, hR, resCompat_iff, resCompat_iff, pinj_resCompat_iff, pinj_resCompat_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · intro a b₁ b₂ hf hg
      change f.toPEquiv a = some b₁ at hf
      change g.toPEquiv a = some b₂ at hg
      have hm := congrArg (fun k : A ⟶ B ↦ k.toPEquiv a) h₁
      change (pequivRes g.toPEquiv a).bind f.toPEquiv =
        (pequivRes f.toPEquiv a).bind g.toPEquiv at hm
      simp only [pequivRes_apply, hf, hg, Option.isSome_some, ↓reduceIte, Option.bind_some] at hm
      exact Option.some.inj hm
    · intro b a₁ a₂ hf hg
      change f.toPEquiv.symm b = some a₁ at hf
      change g.toPEquiv.symm b = some a₂ at hg
      have hm := congrArg (fun k : B ⟶ A ↦ k.toPEquiv b) h₂
      change (pequivRes g.toPEquiv.symm b).bind f.toPEquiv.symm =
        (pequivRes f.toPEquiv.symm b).bind g.toPEquiv.symm at hm
      simp only [pequivRes_apply, hf, hg, Option.isSome_some, ↓reduceIte, Option.bind_some] at hm
      exact Option.some.inj hm
  · rintro ⟨h₁, h₂⟩
    refine ⟨PIdPlusHom.ext_apply (fun a ↦ ?_) (fun a ↦ ?_),
      PIdPlusHom.ext_apply (fun b ↦ ?_) (fun b ↦ ?_)⟩
    · change (pequivRes g.toPEquiv a).bind f.toPEquiv =
        (pequivRes f.toPEquiv a).bind g.toPEquiv
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv a
      · simp [pequivRes_apply, hf, hg]
      · simp [pequivRes_apply, hf, hg]
      · simp [pequivRes_apply, hf, hg]
      · simp only [pequivRes_apply, Option.isSome_some, ↓reduceIte, Option.bind_some, hf, hg,
          Option.some.injEq]
        exact h₁ a _ _ hf hg
    · change (pidPlusComp (pidPlusRes g) f).label a = (pidPlusComp (pidPlusRes f) g).label a
      simp only [pidPlusComp, pidPlusRes, pequivRes_apply]
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv a <;>
        simp [hf, hg, Set.inter_comm]
    · change (pequivRes g.toPEquiv.symm b).bind f.toPEquiv.symm =
        (pequivRes f.toPEquiv.symm b).bind g.toPEquiv.symm
      cases hf : f.toPEquiv.symm b <;> cases hg : g.toPEquiv.symm b
      · simp [pequivRes_apply, hf, hg]
      · simp [pequivRes_apply, hf, hg]
      · simp [pequivRes_apply, hf, hg]
      · simp only [pequivRes_apply, Option.isSome_some, ↓reduceIte, Option.bind_some, hf, hg,
          Option.some.injEq]
        exact h₂ b _ _ hf hg
    · change (pidPlusComp (pidPlusRes (pidPlusPinv g)) (pidPlusPinv f)).label b =
        (pidPlusComp (pidPlusRes (pidPlusPinv f)) (pidPlusPinv g)).label b
      simp only [pidPlusComp, pidPlusRes, pidPlusPinv, pequivRes_apply]
      cases hf : f.toPEquiv.symm b <;> cases hg : g.toPEquiv.symm b
      · simp
      · simp [hf]
      · simp [hg]
      · simp only [hf, hg, Option.isSome_some, ↓reduceIte]
        have ha := h₂ b _ _ hf hg
        subst ha
        exact Set.inter_comm _ _

/-- Image of an inverse-compatible set of `PId⊕_S` morphisms in `PInj` is inverse-compatible. -/
theorem setInvCompat_toPInj {S : Type w} {A B : PIdPlus.{u} S}
    {T : Set (A ⟶ B)} (hT : SetInvCompat T) :
    SetInvCompat (PIdPlusHom.toPInj '' T) := by
  rw [setInvCompat_iff] at hT ⊢
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact (pidPlus_invCompat_iff f g).mp (hT f hf g hg)

/-- Join of an inverse-compatible set of morphisms in `PId⊕_S`. -/
@[expose] noncomputable def pidPlusSJoin {S : Type w} {A B : PIdPlus.{u} S}
    (T : Set (A ⟶ B)) (hT : SetInvCompat T) : A ⟶ B where
  toPEquiv := (sJoin (PIdPlusHom.toPInj '' T) (setInvCompat_toPInj hT)).toPEquiv
  label a := ⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a
  label_of_none a ha := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
    intro f hf hsome _
    cases hfa : f.toPEquiv a with
    | none => simp [hfa] at hsome
    | some b =>
      have hjoin :
          (sJoin (PIdPlusHom.toPInj '' T) (setInvCompat_toPInj hT)).toPEquiv a = some b :=
        (pinj_sJoin_eq_some_iff (setInvCompat_toPInj hT) a b).mpr ⟨f.toPInj, ⟨f, hf, rfl⟩, hfa⟩
      rw [ha] at hjoin
      cases hjoin

/-- Underlying partial bijection characterization of `pidPlusSJoin`. -/
theorem pidPlusSJoin_toPEquiv_eq_some_iff {S : Type w} {A B : PIdPlus.{u} S}
    {T : Set (A ⟶ B)} (hT : SetInvCompat T) (a : A.carrier) (b : B.carrier) :
    (pidPlusSJoin T hT).toPEquiv a = some b ↔ ∃ f ∈ T, f.toPEquiv a = some b := by
  change (sJoin (PIdPlusHom.toPInj '' T) (setInvCompat_toPInj hT)).toPEquiv a = some b ↔ _
  rw [pinj_sJoin_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hfa⟩; exact ⟨f, hf, hfa⟩
  · rintro ⟨f, hf, hfa⟩; exact ⟨f.toPInj, ⟨f, hf, rfl⟩, hfa⟩

noncomputable instance (S : Type w) : JoinInverseCategory (PIdPlus.{u} S) where
  sJoin := pidPlusSJoin
  le_sJoin hT f hf := (pidPlus_resLE_iff _ _).mpr
    ⟨fun a b hab ↦ (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hf, hab⟩,
     fun a hsome s hs ↦
       Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf, Set.mem_iUnion.mpr ⟨hsome, hs⟩⟩⟩⟩
  sJoin_le hT g hg := (pidPlus_resLE_iff _ _).mpr
    ⟨fun a b hab ↦ by
        rcases (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mp hab with ⟨f, hf, hfa⟩
        exact ((pidPlus_resLE_iff f g).mp (hg f hf)).1 a b hfa,
     fun a _ s hs ↦ by
        simp only [pidPlusSJoin, Set.mem_iUnion] at hs
        rcases hs with ⟨f, hf, hsome, hfs⟩
        exact ((pidPlus_resLE_iff f g).mp (hg f hf)).2 a hsome hfs⟩
  res_sJoin := fun {_ _} {T} hT ↦ PIdPlusHom.ext_apply
    (fun a ↦ Option.ext fun a' ↦ by
      change (pequivRes (pidPlusSJoin T hT).toPEquiv) a = some a' ↔
        (pidPlusSJoin (res '' T) (setInvCompat_res T)).toPEquiv a = some a'
      rw [pidPlusSJoin_toPEquiv_eq_some_iff, pequivRes_apply]
      constructor
      · intro h
        split_ifs at h with hsome
        injection h with ha'
        subst ha'
        cases hj : (pidPlusSJoin T hT).toPEquiv a with
        | none => simp [hj] at hsome
        | some b =>
          rcases (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mp hj with ⟨f, hf, hfa⟩
          exact ⟨res f, ⟨f, hf, rfl⟩, by simp [pidPlus_res_toPEquiv, pequivRes_apply, hfa]⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, hra⟩
        rw [pidPlus_res_toPEquiv, pequivRes_apply] at hra
        split_ifs at hra with hfsome
        injection hra with ha'
        subst ha'
        cases hfa : f.toPEquiv a with
        | none => simp [hfa] at hfsome
        | some b =>
          have hj := (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hf, hfa⟩
          simp [hj])
    (fun a ↦ by
      change (⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a) =
        ⋃ (g ∈ res '' T) (_ : (g.toPEquiv a).isSome), g.label a
      ext s
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨f, hf, hsome, hfs⟩
        exact ⟨res f, ⟨f, hf, rfl⟩, by simp [pidPlus_res_toPEquiv, pequivRes_apply, hsome], hfs⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, hsome, hfs⟩
        refine ⟨f, hf, ?_, hfs⟩
        cases hfa : f.toPEquiv a <;>
          simp [pidPlus_res_toPEquiv, pequivRes_apply, hfa] at hsome ⊢)
  sJoin_comp := fun {_ _ _} {T} hT g ↦ PIdPlusHom.ext_apply
    (fun a ↦ Option.ext fun d ↦ by
      change ((pidPlusSJoin T hT).toPEquiv a).bind g.toPEquiv = some d ↔
        (pidPlusSJoin ((· ≫ g) '' T) (setInvCompat_comp_right g hT)).toPEquiv a = some d
      rw [Option.bind_eq_some_iff, pidPlusSJoin_toPEquiv_eq_some_iff]
      constructor
      · rintro ⟨b, hjb, hgd⟩
        rcases (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mp hjb with ⟨f, hf, hfa⟩
        exact ⟨f ≫ g, ⟨f, hf, rfl⟩, by
          change (f.toPEquiv a).bind g.toPEquiv = some d; simp [hfa, hgd]⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, hfg⟩
        change (f.toPEquiv a).bind g.toPEquiv = some d at hfg
        rw [Option.bind_eq_some_iff] at hfg
        rcases hfg with ⟨b, hfa, hgd⟩
        exact ⟨b, (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hf, hfa⟩, hgd⟩)
    (fun a ↦ by
      rw [pidPlus_comp_label]
      change (match (pidPlusSJoin T hT).toPEquiv a with
          | none => ∅
          | some b =>
              if (g.toPEquiv b).isSome then (pidPlusSJoin T hT).label a ∩ g.label b else ∅) =
        ⋃ (k ∈ (· ≫ g) '' T) (_ : (k.toPEquiv a).isSome), k.label a
      ext s
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hs
        cases hj : (pidPlusSJoin T hT).toPEquiv a with
        | none => simp [hj] at hs
        | some b =>
          simp only [hj] at hs
          split_ifs at hs with hgb
          · rcases hs with ⟨hflab, hglab⟩
            change s ∈ ⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a at hflab
            simp only [Set.mem_iUnion] at hflab
            rcases hflab with ⟨f, hf, hfsome, hfs⟩
            cases hfa : f.toPEquiv a with
            | none => simp [hfa] at hfsome
            | some b' =>
              have hbb' : b = b' := Option.some.inj (hj.symm.trans
                ((pidPlusSJoin_toPEquiv_eq_some_iff hT a b').mpr ⟨f, hf, hfa⟩))
              subst hbb'
              refine ⟨f ≫ g, ⟨f, hf, rfl⟩, ?_, ?_⟩
              · change ((f.toPEquiv a).bind g.toPEquiv).isSome
                simp [hfa, hgb]
              · rw [pidPlus_comp_label, hfa]
                simp [hgb, hfs, hglab]
          · exact False.elim hs
      · rintro ⟨_, ⟨f, hf, rfl⟩, hfgsome, hs⟩
        rw [pidPlus_comp_label] at hs
        cases hfa : f.toPEquiv a with
        | none => simp [hfa] at hs
        | some b =>
          simp only [hfa] at hs
          split_ifs at hs with hgb
          · have hj : (pidPlusSJoin T hT).toPEquiv a = some b :=
              (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hf, hfa⟩
            simp only [hj, hgb, ↓reduceIte, Set.mem_inter_iff]
            refine ⟨?_, hs.2⟩
            change s ∈ ⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a
            simp only [Set.mem_iUnion]
            exact ⟨f, hf, by simp [hfa], hs.1⟩
          · exact False.elim hs)
  comp_sJoin := fun {_ _ _} g {T} hT ↦ PIdPlusHom.ext_apply
    (fun d ↦ Option.ext fun b ↦ by
      change (g.toPEquiv d).bind (pidPlusSJoin T hT).toPEquiv = some b ↔
        (pidPlusSJoin ((g ≫ ·) '' T) (setInvCompat_comp_left g hT)).toPEquiv d = some b
      rw [Option.bind_eq_some_iff, pidPlusSJoin_toPEquiv_eq_some_iff]
      constructor
      · rintro ⟨a, hga, hjb⟩
        rcases (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mp hjb with ⟨f, hf, hfa⟩
        exact ⟨g ≫ f, ⟨f, hf, rfl⟩, by
          change (g.toPEquiv d).bind f.toPEquiv = some b; simp [hga, hfa]⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, hgf⟩
        change (g.toPEquiv d).bind f.toPEquiv = some b at hgf
        rw [Option.bind_eq_some_iff] at hgf
        rcases hgf with ⟨a, hga, hfa⟩
        exact ⟨a, hga, (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hf, hfa⟩⟩)
    (fun d ↦ by
      rw [pidPlus_comp_label]
      change (match g.toPEquiv d with
          | none => ∅
          | some a => if ((pidPlusSJoin T hT).toPEquiv a).isSome then
              g.label d ∩ (pidPlusSJoin T hT).label a else ∅) =
        ⋃ (k ∈ (g ≫ ·) '' T) (_ : (k.toPEquiv d).isSome), k.label d
      ext s
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hs
        cases hgd : g.toPEquiv d with
        | none => simp [hgd] at hs
        | some a =>
          simp only [hgd] at hs
          split_ifs at hs with hja
          · rcases hs with ⟨hglab, hflab⟩
            change s ∈ ⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a at hflab
            simp only [Set.mem_iUnion] at hflab
            rcases hflab with ⟨f, hf, hfsome, hfs⟩
            refine ⟨g ≫ f, ⟨f, hf, rfl⟩, ?_, ?_⟩
            · change ((g.toPEquiv d).bind f.toPEquiv).isSome
              simp [hgd, hfsome]
            · rw [pidPlus_comp_label, hgd]
              simp [hfsome, hglab, hfs]
          · exact False.elim hs
      · rintro ⟨_, ⟨f, hf, rfl⟩, hgfsome, hs⟩
        rw [pidPlus_comp_label] at hs
        cases hgd : g.toPEquiv d with
        | none => simp [hgd] at hs
        | some a =>
          simp only [hgd] at hs
          split_ifs at hs with hfsome
          · cases hfa : f.toPEquiv a with
            | none => simp [hfa] at hfsome
            | some b =>
              have hj : (pidPlusSJoin T hT).toPEquiv a = some b :=
                (pidPlusSJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hf, hfa⟩
              simp only [hj, Option.isSome_some, ↓reduceIte, Set.mem_inter_iff]
              refine ⟨hs.1, ?_⟩
              change s ∈ ⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a
              simp only [Set.mem_iUnion]
              exact ⟨f, hf, by simp [hfa], hs.2⟩
          · exact False.elim hs)

/-- Underlying partial bijection characterization of `sJoin` in `PId⊕_S`. -/
theorem pidPlus_sJoin_toPEquiv_eq_some_iff {S : Type w} {A B : PIdPlus.{u} S}
    {T : Set (A ⟶ B)} (hT : SetInvCompat T) (a : A.carrier) (b : B.carrier) :
    (sJoin T hT).toPEquiv a = some b ↔ ∃ f ∈ T, f.toPEquiv a = some b :=
  pidPlusSJoin_toPEquiv_eq_some_iff hT a b

/-- Label characterization of `sJoin` in `PId⊕_S`. -/
theorem pidPlus_sJoin_label {S : Type w} {A B : PIdPlus.{u} S}
    {T : Set (A ⟶ B)} (hT : SetInvCompat T) (a : A.carrier) :
    (sJoin T hT).label a = ⋃ (f ∈ T) (_ : (f.toPEquiv a).isSome), f.label a := by rfl

/-- Zero morphism in `PId⊕_S` has empty domain. -/
theorem pidPlus_zeroHom_toPEquiv {S : Type w} (A B : PIdPlus.{u} S) (a : A.carrier) :
    (zeroHom A B).toPEquiv a = none := by
  rw [zeroHom_eq_sJoin]
  cases h : (sJoin (∅ : Set (A ⟶ B)) setInvCompat_empty).toPEquiv a with
  | none => rfl
  | some b =>
    rcases (pidPlus_sJoin_toPEquiv_eq_some_iff setInvCompat_empty a b).mp h with ⟨_, hf, _⟩
    exact False.elim hf

/-- Zero morphism in `PId⊕_S` has empty labels. -/
theorem pidPlus_zeroHom_label {S : Type w} (A B : PIdPlus.{u} S) (a : A.carrier) :
    (zeroHom A B).label a = ∅ :=
  (zeroHom A B).label_of_none a (pidPlus_zeroHom_toPEquiv A B a)

/-- Lift an equivalence `A.carrier ≃ B.carrier` to a total isomorphism in `PId⊕_S`. -/
@[expose] def pidPlusIsoOfEquiv {S : Type w} {A B : PIdPlus.{u} S}
    (e : A.carrier ≃ B.carrier) : A ≅ B where
  hom :=
    { toPEquiv := e.toPEquiv
      label := fun _ ↦ Set.univ
      label_of_none := fun _ h ↦ nomatch h }
  inv :=
    { toPEquiv := e.symm.toPEquiv
      label := fun _ ↦ Set.univ
      label_of_none := fun _ h ↦ nomatch h }
  hom_inv_id := PIdPlusHom.ext_apply
    (fun a ↦ by change (some (e a)).bind (fun b ↦ some (e.symm b)) = some a; simp)
    (fun a ↦ by
      change (if (some (e.symm (e a))).isSome then Set.univ ∩ Set.univ else ∅) = Set.univ
      simp)
  inv_hom_id := PIdPlusHom.ext_apply
    (fun b ↦ by change (some (e.symm b)).bind (fun a ↦ some (e a)) = some b; simp)
    (fun b ↦ by
      change (if (some (e (e.symm b))).isSome then Set.univ ∩ Set.univ else ∅) = Set.univ
      simp)

/-- Tensor product of morphisms in `PId⊕_S` (`ex:pidrig`). -/
@[expose] def pidPlusTensorHom {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (⟨A₁.carrier × A₂.carrier⟩ : PIdPlus.{u} S) ⟶ ⟨B₁.carrier × B₂.carrier⟩ where
  toPEquiv := pequivProdMap f.toPEquiv g.toPEquiv
  label p := if (f.toPEquiv p.1).isSome ∧ (g.toPEquiv p.2).isSome then
      f.label p.1 ∩ g.label p.2 else ∅
  label_of_none p hp := by
    rw [pequivProdMap_apply] at hp
    cases hf : f.toPEquiv p.1 <;> cases hg : g.toPEquiv p.2 <;> simp [hf, hg] at hp ⊢

/-- Disjoint union of morphisms in `PId⊕_S` (`ex:pidrig`). -/
@[expose] def pidPlusSumMap {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (⟨A₁.carrier ⊕ A₂.carrier⟩ : PIdPlus.{u} S) ⟶ ⟨B₁.carrier ⊕ B₂.carrier⟩ where
  toPEquiv := pequivSumMap f.toPEquiv g.toPEquiv
  label
    | .inl a => f.label a
    | .inr b => g.label b
  label_of_none x hx := by
    cases x with
    | inl a =>
      rw [pequivSumMap_inl] at hx
      cases hf : f.toPEquiv a with
      | none => exact f.label_of_none a hf
      | some _ => simp [hf] at hx
    | inr b =>
      rw [pequivSumMap_inr] at hx
      cases hg : g.toPEquiv b with
      | none => exact g.label_of_none b hg
      | some _ => simp [hg] at hx

instance (S : Type w) : MonoidalCategory (PIdPlus.{u} S) where
  tensorObj A B := ⟨A.carrier × B.carrier⟩
  tensorUnit := ⟨PUnit.{u + 1}⟩
  tensorHom := pidPlusTensorHom
  whiskerLeft A _ _ g := pidPlusTensorHom (𝟙 A) g
  whiskerRight f B := pidPlusTensorHom f (𝟙 B)
  associator A B D := pidPlusIsoOfEquiv (Equiv.prodAssoc A.carrier B.carrier D.carrier)
  leftUnitor A := pidPlusIsoOfEquiv (Equiv.punitProd A.carrier)
  rightUnitor A := pidPlusIsoOfEquiv (Equiv.prodPUnit A.carrier)
  tensorHom_def f g := PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change pequivProdMap f.toPEquiv g.toPEquiv (a, b) =
        (pequivProdMap f.toPEquiv (PEquiv.refl _) (a, b)).bind
          (pequivProdMap (PEquiv.refl _) g.toPEquiv)
      simp only [pequivProdMap_apply, PEquiv.refl_apply]
      cases f.toPEquiv a <;> cases hg : g.toPEquiv b <;> simp [hg])
    (fun ⟨a, b⟩ ↦ by
      change (pidPlusTensorHom f g).label (a, b) =
        (pidPlusComp (pidPlusTensorHom f (𝟙 _)) (pidPlusTensorHom (𝟙 _) g)).label (a, b)
      simp only [pidPlusTensorHom, pidPlusComp, pequivProdMap_apply, pidPlus_id_toPEquiv,
        pidPlus_id_label, PEquiv.refl_apply]
      cases hf : f.toPEquiv a <;> cases hg : g.toPEquiv b <;> simp [hg])
  id_tensorHom_id _ _ := PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change pequivProdMap (PEquiv.refl _) (PEquiv.refl _) (a, b) = some (a, b); simp)
    (fun ⟨a, b⟩ ↦ by change (if true ∧ true then Set.univ ∩ Set.univ else ∅) = Set.univ; simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change (pequivProdMap f₁.toPEquiv f₂.toPEquiv (a, b)).bind
          (pequivProdMap g₁.toPEquiv g₂.toPEquiv) =
        pequivProdMap (f₁.toPEquiv.trans g₁.toPEquiv) (f₂.toPEquiv.trans g₂.toPEquiv) (a, b)
      simp only [pequivProdMap_apply, pequiv_trans_apply]
      cases f₁.toPEquiv a <;> cases f₂.toPEquiv b <;> simp)
    (fun ⟨a, b⟩ ↦ by
      change (pidPlusComp (pidPlusTensorHom f₁ f₂) (pidPlusTensorHom g₁ g₂)).label (a, b) =
        (pidPlusTensorHom (f₁ ≫ g₁) (f₂ ≫ g₂)).label (a, b)
      simp only [pidPlusComp, pidPlusTensorHom, pequivProdMap_apply, pidPlus_comp_toPEquiv,
        pequiv_trans_apply]
      cases hf₁ : f₁.toPEquiv a with
      | none => simp
      | some b₁ =>
        cases hf₂ : f₂.toPEquiv b with
        | none => simp
        | some b₂ =>
          cases hg₁ : g₁.toPEquiv b₁ with
          | none => simp [hg₁]
          | some c₁ =>
            cases hg₂ : g₂.toPEquiv b₂ with
            | none => simp [hg₁, hg₂]
            | some c₂ =>
              simp only [Option.bind_some, Option.map_some, Option.isSome_some, and_self,
                ↓reduceIte, pidPlus_comp_label, hf₁, hf₂, hg₁, hg₂]
              ext s
              simp only [Set.mem_inter_iff]
              tauto)
  whiskerLeft_id _ _ := PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change pequivProdMap (PEquiv.refl _) (PEquiv.refl _) (a, b) = some (a, b); simp)
    (fun ⟨a, b⟩ ↦ by change (if true ∧ true then Set.univ ∩ Set.univ else ∅) = Set.univ; simp)
  id_whiskerRight _ _ := PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change pequivProdMap (PEquiv.refl _) (PEquiv.refl _) (a, b) = some (a, b); simp)
    (fun ⟨a, b⟩ ↦ by change (if true ∧ true then Set.univ ∩ Set.univ else ∅) = Set.univ; simp)
  associator_naturality f₁ f₂ f₃ := PIdPlusHom.ext_apply
    (fun ⟨⟨a, b⟩, d⟩ ↦ by
      change (pequivProdMap (pequivProdMap f₁.toPEquiv f₂.toPEquiv) f₃.toPEquiv ((a, b), d)).bind
          (fun x ↦ some (Equiv.prodAssoc _ _ _ x)) =
        (some (Equiv.prodAssoc _ _ _ ((a, b), d))).bind
          (pequivProdMap f₁.toPEquiv (pequivProdMap f₂.toPEquiv f₃.toPEquiv))
      simp only [pequivProdMap_apply, Equiv.prodAssoc_apply, Option.bind_some]
      cases f₁.toPEquiv a <;> cases f₂.toPEquiv b <;> cases f₃.toPEquiv d <;> simp)
    (fun ⟨⟨a, b⟩, d⟩ ↦ by
      change (pidPlusComp (pidPlusTensorHom (pidPlusTensorHom f₁ f₂) f₃)
          (pidPlusIsoOfEquiv (Equiv.prodAssoc _ _ _)).hom).label ((a, b), d) =
        (pidPlusComp (pidPlusIsoOfEquiv (Equiv.prodAssoc _ _ _)).hom
          (pidPlusTensorHom f₁ (pidPlusTensorHom f₂ f₃))).label ((a, b), d)
      simp only [pidPlusComp, pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply,
        Equiv.toPEquiv_apply, Equiv.prodAssoc_apply]
      cases f₁.toPEquiv a <;> cases f₂.toPEquiv b <;> cases f₃.toPEquiv d <;>
        simp [Set.inter_assoc])
  leftUnitor_naturality f := PIdPlusHom.ext_apply
    (fun ⟨u, a⟩ ↦ by
      change (pequivProdMap (PEquiv.refl _) f.toPEquiv (u, a)).bind
          (fun x ↦ some (Equiv.punitProd _ x)) =
        (some (Equiv.punitProd _ (u, a))).bind f.toPEquiv
      simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.punitProd_apply, Option.bind_some]
      cases f.toPEquiv a <;> simp)
    (fun ⟨u, a⟩ ↦ by
      change (pidPlusComp (pidPlusTensorHom (𝟙 _) f)
          (pidPlusIsoOfEquiv (Equiv.punitProd _)).hom).label (u, a) =
        (pidPlusComp (pidPlusIsoOfEquiv (Equiv.punitProd _)).hom f).label (u, a)
      simp only [pidPlusComp, pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply,
        pidPlus_id_toPEquiv, pidPlus_id_label, PEquiv.refl_apply, Equiv.toPEquiv_apply,
        Equiv.punitProd_apply]
      cases f.toPEquiv a <;> simp)
  rightUnitor_naturality f := PIdPlusHom.ext_apply
    (fun ⟨a, u⟩ ↦ by
      change (pequivProdMap f.toPEquiv (PEquiv.refl _) (a, u)).bind
          (fun x ↦ some (Equiv.prodPUnit _ x)) =
        (some (Equiv.prodPUnit _ (a, u))).bind f.toPEquiv
      simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.prodPUnit_apply, Option.bind_some]
      cases f.toPEquiv a <;> simp)
    (fun ⟨a, u⟩ ↦ by
      change (pidPlusComp (pidPlusTensorHom f (𝟙 _))
          (pidPlusIsoOfEquiv (Equiv.prodPUnit _)).hom).label (a, u) =
        (pidPlusComp (pidPlusIsoOfEquiv (Equiv.prodPUnit _)).hom f).label (a, u)
      simp only [pidPlusComp, pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply,
        pidPlus_id_toPEquiv, pidPlus_id_label, PEquiv.refl_apply, Equiv.toPEquiv_apply,
        Equiv.prodPUnit_apply]
      cases f.toPEquiv a <;> simp)
  pentagon _ _ _ _ := PIdPlusHom.ext_apply
    (fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ by
      simp [pidPlus_comp_toPEquiv, pidPlus_id_toPEquiv, pidPlusTensorHom, pidPlusIsoOfEquiv,
        pequivProdMap_apply, PEquiv.trans])
    (fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ by
      simp [pidPlus_comp_label, pidPlus_comp_toPEquiv, pidPlus_id_toPEquiv, pidPlus_id_label,
        pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply, PEquiv.trans])
  triangle _ _ := PIdPlusHom.ext_apply
    (fun ⟨⟨a, u⟩, b⟩ ↦ by
      simp [pidPlus_comp_toPEquiv, pidPlus_id_toPEquiv, pidPlusTensorHom, pidPlusIsoOfEquiv,
        pequivProdMap_apply, PEquiv.trans])
    (fun ⟨⟨a, u⟩, b⟩ ↦ by
      simp [pidPlus_comp_label, pidPlus_id_toPEquiv, pidPlus_id_label,
        pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply])

/-- Underlying partial bijection of a tensor product in `PId⊕_S`. -/
@[simp] theorem pidPlus_tensorHom_toPEquiv {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g).toPEquiv = pequivProdMap f.toPEquiv g.toPEquiv := by rfl

/-- Label of a tensor product in `PId⊕_S`. -/
theorem pidPlus_tensorHom_label {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (p : A₁.carrier × A₂.carrier) :
    (f ⊗ₘ g).label p = if (f.toPEquiv p.1).isSome ∧ (g.toPEquiv p.2).isSome then
      f.label p.1 ∩ g.label p.2 else ∅ := by rfl

private theorem pidPlus_associator_hom_toPEquiv {S : Type w} (A B D : PIdPlus.{u} S) :
    (α_ A B D).hom.toPEquiv = (Equiv.prodAssoc A.carrier B.carrier D.carrier).toPEquiv := rfl

private theorem pidPlus_associator_inv_toPEquiv {S : Type w} (A B D : PIdPlus.{u} S) :
    (α_ A B D).inv.toPEquiv = (Equiv.prodAssoc A.carrier B.carrier D.carrier).symm.toPEquiv := rfl

private theorem pidPlus_associator_hom_label {S : Type w} (A B D : PIdPlus.{u} S) (x) :
    (α_ A B D).hom.label x = Set.univ := rfl

private theorem pidPlus_associator_inv_label {S : Type w} (A B D : PIdPlus.{u} S) (x) :
    (α_ A B D).inv.label x = Set.univ := rfl

private theorem pidPlus_whiskerLeft_toPEquiv {S : Type w} (A : PIdPlus.{u} S)
    {B D : PIdPlus.{u} S} (f : B ⟶ D) :
    (A ◁ f).toPEquiv = pequivProdMap (PEquiv.refl A.carrier) f.toPEquiv := rfl

private theorem pidPlus_whiskerRight_toPEquiv {S : Type w} {A B : PIdPlus.{u} S}
    (f : A ⟶ B) (D : PIdPlus.{u} S) :
    (f ▷ D).toPEquiv = pequivProdMap f.toPEquiv (PEquiv.refl D.carrier) := rfl

private theorem pidPlus_whiskerLeft_label {S : Type w} (A : PIdPlus.{u} S)
    {B D : PIdPlus.{u} S} (f : B ⟶ D) (p : A.carrier × B.carrier) :
    (A ◁ f).label p = if (f.toPEquiv p.2).isSome then f.label p.2 else ∅ := by
  change (if true ∧ (f.toPEquiv p.2).isSome then Set.univ ∩ f.label p.2 else ∅) = _
  simp

private theorem pidPlus_whiskerRight_label {S : Type w} {A B : PIdPlus.{u} S}
    (f : A ⟶ B) (D : PIdPlus.{u} S) (p : A.carrier × D.carrier) :
    (f ▷ D).label p = if (f.toPEquiv p.1).isSome then f.label p.1 else ∅ := by
  change (if (f.toPEquiv p.1).isSome ∧ true then f.label p.1 ∩ Set.univ else ∅) = _
  simp

instance (S : Type w) : SymmetricCategory (PIdPlus.{u} S) where
  braiding A B := pidPlusIsoOfEquiv (Equiv.prodComm A.carrier B.carrier)
  braiding_naturality_right := fun X _ _ f ↦ PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change (pequivProdMap (PEquiv.refl X.carrier) f.toPEquiv (a, b)).bind
          (fun x ↦ some (Equiv.prodComm _ _ x)) =
        (some (Equiv.prodComm _ _ (a, b))).bind
          (pequivProdMap f.toPEquiv (PEquiv.refl X.carrier))
      simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Option.bind_some]
      cases f.toPEquiv b <;> simp)
    (fun ⟨a, b⟩ ↦ by
      change (pidPlusComp (pidPlusTensorHom (𝟙 X) f)
          (pidPlusIsoOfEquiv (Equiv.prodComm _ _)).hom).label (a, b) =
        (pidPlusComp (pidPlusIsoOfEquiv (Equiv.prodComm _ _)).hom
          (pidPlusTensorHom f (𝟙 X))).label (a, b)
      simp only [pidPlusComp, pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply,
        pidPlus_id_toPEquiv, pidPlus_id_label, PEquiv.refl_apply, Equiv.toPEquiv_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk]
      cases f.toPEquiv b <;> simp)
  braiding_naturality_left := fun f X ↦ PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      change (pequivProdMap f.toPEquiv (PEquiv.refl X.carrier) (a, b)).bind
          (fun x ↦ some (Equiv.prodComm _ _ x)) =
        (some (Equiv.prodComm _ _ (a, b))).bind
          (pequivProdMap (PEquiv.refl X.carrier) f.toPEquiv)
      simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Option.bind_some]
      cases f.toPEquiv a <;> simp)
    (fun ⟨a, b⟩ ↦ by
      change (pidPlusComp (pidPlusTensorHom f (𝟙 X))
          (pidPlusIsoOfEquiv (Equiv.prodComm _ _)).hom).label (a, b) =
        (pidPlusComp (pidPlusIsoOfEquiv (Equiv.prodComm _ _)).hom
          (pidPlusTensorHom (𝟙 X) f)).label (a, b)
      simp only [pidPlusComp, pidPlusTensorHom, pidPlusIsoOfEquiv, pequivProdMap_apply,
        pidPlus_id_toPEquiv, pidPlus_id_label, PEquiv.refl_apply, Equiv.toPEquiv_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk]
      cases f.toPEquiv a <;> simp)
  hexagon_forward := fun _ _ _ ↦ PIdPlusHom.ext_apply
    (fun ⟨⟨a, b⟩, c⟩ ↦ by
      simp only [pidPlus_comp_toPEquiv, pidPlus_associator_hom_toPEquiv,
        pidPlus_whiskerLeft_toPEquiv, pidPlus_whiskerRight_toPEquiv, pidPlusIsoOfEquiv,
        pequiv_trans_apply]
      change ((Equiv.prodAssoc _ _ _).toPEquiv ((a, b), c)).bind
          (fun x ↦ ((Equiv.prodComm _ _).toPEquiv x).bind (Equiv.prodAssoc _ _ _).toPEquiv) =
        (pequivProdMap (Equiv.prodComm _ _).toPEquiv (PEquiv.refl _) ((a, b), c)).bind
          (fun x ↦ ((Equiv.prodAssoc _ _ _).toPEquiv x).bind
            (pequivProdMap (PEquiv.refl _) (Equiv.prodComm _ _).toPEquiv))
      simp [pequivProdMap_apply])
    (fun ⟨⟨a, b⟩, c⟩ ↦ by
      simp only [pidPlus_comp_label, pidPlus_comp_toPEquiv, pidPlus_associator_hom_toPEquiv,
        pidPlus_associator_hom_label, pidPlus_whiskerLeft_toPEquiv, pidPlus_whiskerRight_toPEquiv,
        pidPlus_whiskerLeft_label, pidPlus_whiskerRight_label, pidPlusIsoOfEquiv,
        pequiv_trans_apply]
      have h1 : pequivProdMap (Equiv.prodComm _ _).toPEquiv (PEquiv.refl _) ((a, b), c) =
          some ((b, a), c) := by simp [pequivProdMap_apply]
      have h2 : pequivProdMap (PEquiv.refl _) (Equiv.prodComm _ _).toPEquiv
          (Equiv.prodAssoc _ _ _ ((b, a), c)) = some (b, (c, a)) := by
        simp [pequivProdMap_apply]
      simp [h1, h2])
  hexagon_reverse := fun _ _ _ ↦ PIdPlusHom.ext_apply
    (fun ⟨a, ⟨b, c⟩⟩ ↦ by
      simp only [pidPlus_comp_toPEquiv, pidPlus_associator_inv_toPEquiv,
        pidPlus_whiskerLeft_toPEquiv, pidPlus_whiskerRight_toPEquiv, pidPlusIsoOfEquiv,
        pequiv_trans_apply]
      change ((Equiv.prodAssoc _ _ _).symm.toPEquiv (a, (b, c))).bind
          (fun x ↦ ((Equiv.prodComm _ _).toPEquiv x).bind (Equiv.prodAssoc _ _ _).symm.toPEquiv) =
        (pequivProdMap (PEquiv.refl _) (Equiv.prodComm _ _).toPEquiv (a, (b, c))).bind
          (fun x ↦ ((Equiv.prodAssoc _ _ _).symm.toPEquiv x).bind
            (pequivProdMap (Equiv.prodComm _ _).toPEquiv (PEquiv.refl _)))
      simp [pequivProdMap_apply])
    (fun ⟨a, ⟨b, c⟩⟩ ↦ by
      simp only [pidPlus_comp_label, pidPlus_comp_toPEquiv, pidPlus_associator_inv_toPEquiv,
        pidPlus_associator_inv_label, pidPlus_whiskerLeft_toPEquiv, pidPlus_whiskerRight_toPEquiv,
        pidPlus_whiskerLeft_label, pidPlus_whiskerRight_label, pidPlusIsoOfEquiv,
        pequiv_trans_apply]
      have h1 : pequivProdMap (PEquiv.refl _) (Equiv.prodComm _ _).toPEquiv (a, (b, c)) =
          some (a, (c, b)) := by simp [pequivProdMap_apply]
      have h2 : pequivProdMap (Equiv.prodComm _ _).toPEquiv (PEquiv.refl _)
          ((Equiv.prodAssoc _ _ _).symm (a, (c, b))) = some ((c, a), b) := by
        simp [pequivProdMap_apply]
      simp [h1, h2])
  symmetry := fun _ _ ↦ PIdPlusHom.ext_apply
    (fun ⟨a, b⟩ ↦ by
      simp only [pidPlus_comp_toPEquiv, pidPlus_id_toPEquiv, pidPlusIsoOfEquiv, pequiv_trans_apply,
        Equiv.toPEquiv_apply, Option.bind_some, PEquiv.refl_apply]
      rfl)
    (fun ⟨a, b⟩ ↦ by
      simp [pidPlus_comp_label, pidPlus_id_label, pidPlusIsoOfEquiv])

noncomputable instance (S : Type w) : DisjointnessTensor (PIdPlus.{u} S) where
  sumFunctor :=
    { obj := fun p ↦ ⟨p.1.carrier ⊕ p.2.carrier⟩
      map := fun fg ↦ pidPlusSumMap fg.1 fg.2
      map_id := fun _ ↦ PIdPlusHom.ext_apply
        (fun x ↦ by cases x <;> simp [pidPlusSumMap, pequivSumMap_inl, pequivSumMap_inr])
        (fun x ↦ by cases x <;> rfl)
      map_comp := fun f g ↦ PIdPlusHom.ext_apply
        (fun x ↦ by
          cases x with
          | inl a =>
            simp only [pidPlus_comp_toPEquiv, pidPlusSumMap, pequiv_trans_apply, pequivSumMap_inl]
            cases hf : f.1.toPEquiv a <;> simp [pequiv_trans_apply, hf]
          | inr b =>
            simp only [pidPlus_comp_toPEquiv, pidPlusSumMap, pequiv_trans_apply, pequivSumMap_inr]
            cases hf : f.2.toPEquiv b <;> simp [pequiv_trans_apply, hf])
        (fun x ↦ by
          cases x with
          | inl a =>
            change (pidPlusComp f.1 g.1).label a =
              (pidPlusComp (pidPlusSumMap f.1 f.2) (pidPlusSumMap g.1 g.2)).label (.inl a)
            simp only [pidPlusComp, pidPlusSumMap, pequivSumMap_inl]
            cases hf : f.1.toPEquiv a with
            | none => rfl
            | some b => cases hg : g.1.toPEquiv b <;> simp [hg]
          | inr a =>
            change (pidPlusComp f.2 g.2).label a =
              (pidPlusComp (pidPlusSumMap f.1 f.2) (pidPlusSumMap g.1 g.2)).label (.inr a)
            simp only [pidPlusComp, pidPlusSumMap, pequivSumMap_inr]
            cases hf : f.2.toPEquiv a with
            | none => rfl
            | some b => cases hg : g.2.toPEquiv b <;> simp [hg]) }
  zeroObj := ⟨PEmpty.{u + 1}⟩
  sumLeftUnitor A := pidPlusIsoOfEquiv (Equiv.emptySum PEmpty A.carrier)
  sumRightUnitor A := pidPlusIsoOfEquiv (Equiv.sumEmpty A.carrier PEmpty)
  inl A B :=
    { toPEquiv := pequivInl A.carrier B.carrier
      label := fun _ ↦ Set.univ
      label_of_none := fun _ h ↦ by simp at h }
  inr A B :=
    { toPEquiv := pequivInr A.carrier B.carrier
      label := fun _ ↦ Set.univ
      label_of_none := fun _ h ↦ by simp at h }
  inl_total A B := (isTotal_iff _).mpr (PIdPlusHom.ext_apply
    (fun a ↦ by simp [pidPlus_res_toPEquiv, pequivRes_apply, pequivInl_apply])
    (fun _ ↦ rfl))
  inr_total A B := (isTotal_iff _).mpr (PIdPlusHom.ext_apply
    (fun b ↦ by simp [pidPlus_res_toPEquiv, pequivRes_apply, pequivInr_apply])
    (fun _ ↦ rfl))
  inl_inr_disjoint A B := PIdPlusHom.ext_apply
    (fun x ↦ by
      rw [pidPlus_zeroHom_toPEquiv]
      change (pequivRes (pequivInl A.carrier B.carrier).symm x).bind
        (pequivRes (pequivInr A.carrier B.carrier).symm) = none
      cases x <;> simp [pequivRes_apply])
    (fun x ↦ by
      rw [pidPlus_zeroHom_label]
      change (pidPlusComp (pidPlusRes (pidPlusPinv ⟨pequivInl A.carrier B.carrier, _, _⟩))
        (pidPlusRes (pidPlusPinv ⟨pequivInr A.carrier B.carrier, _, _⟩))).label x = ∅
      cases x <;> simp [pidPlusComp, pidPlusRes, pidPlusPinv, pequivRes_apply])

/-- Underlying partial bijection of a disjointness sum map in `PId⊕_S`. -/
@[simp] theorem pidPlus_sumMap_toPEquiv {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (sumMap f g).toPEquiv = pequivSumMap f.toPEquiv g.toPEquiv := by rfl

/-- Left-branch label of a disjointness sum map in `PId⊕_S`. -/
@[simp] theorem pidPlus_sumMap_label_inl {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (a : A₁.carrier) :
    (sumMap f g).label (.inl a) = f.label a := by rfl

/-- Right-branch label of a disjointness sum map in `PId⊕_S`. -/
@[simp] theorem pidPlus_sumMap_label_inr {S : Type w} {A₁ B₁ A₂ B₂ : PIdPlus.{u} S}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (b : A₂.carrier) :
    (sumMap f g).label (.inr b) = g.label b := by rfl

noncomputable instance (S : Type w) : JoinInverseRigCategory (PIdPlus.{u} S) where
  tensorHom_sJoin_right := fun {_ _ _ _} f {T} hT ↦ PIdPlusHom.ext_apply
    (fun ⟨a, c⟩ ↦ Option.ext fun q ↦ by
      change pequivProdMap f.toPEquiv (sJoin T hT).toPEquiv (a, c) = some q ↔
        (sJoin _ (setInvCompat_tensorHom_right f hT)).toPEquiv (a, c) = some q
      rw [pidPlus_sJoin_toPEquiv_eq_some_iff, pequivProdMap_apply, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨b, hfb, hmap⟩
        rw [Option.map_eq_some_iff] at hmap
        rcases hmap with ⟨d, hjd, rfl⟩
        rcases (pidPlus_sJoin_toPEquiv_eq_some_iff hT c d).mp hjd with ⟨g, hgT, hgc⟩
        exact ⟨f ⊗ₘ g, ⟨g, hgT, rfl⟩, by
          change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some (b, d)
          simp [hfb, hgc]⟩
      · rintro ⟨_, ⟨g, hgT, rfl⟩, hfg⟩
        change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some q at hfg
        rw [pequivProdMap_apply, Option.bind_eq_some_iff] at hfg
        rcases hfg with ⟨b, hfb, hmap⟩
        rw [Option.map_eq_some_iff] at hmap
        rcases hmap with ⟨d, hgc, rfl⟩
        exact ⟨b, hfb, Option.map_eq_some_iff.mpr
          ⟨d, (pidPlus_sJoin_toPEquiv_eq_some_iff hT c d).mpr ⟨g, hgT, hgc⟩, rfl⟩⟩)
    (fun ⟨a, c⟩ ↦ by
      change (if (f.toPEquiv a).isSome ∧ ((sJoin T hT).toPEquiv c).isSome then
          f.label a ∩ (sJoin T hT).label c else ∅) =
        ⋃ (k ∈ (f ⊗ₘ ·) '' T), ⋃ (_ : (k.toPEquiv (a, c)).isSome), k.label (a, c)
      ext s
      simp only [pidPlus_sJoin_label, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hs
        split_ifs at hs with hdom
        · rcases hs with ⟨hfs, hgs⟩
          simp only [Set.mem_iUnion] at hgs
          rcases hgs with ⟨g, hgT, hgsome, hgs⟩
          refine ⟨f ⊗ₘ g, ⟨g, hgT, rfl⟩, ?_, ?_⟩
          · change (pequivProdMap f.toPEquiv g.toPEquiv (a, c)).isSome
            cases hfa : f.toPEquiv a <;> cases hgc : g.toPEquiv c <;>
              simp [hfa, hgc] at hdom hgsome ⊢
          · change s ∈ (if (f.toPEquiv a).isSome ∧ (g.toPEquiv c).isSome then
                f.label a ∩ g.label c else ∅)
            simp [hdom.1, hgsome, hfs, hgs]
        · exact False.elim hs
      · rintro ⟨_, ⟨g, hgT, rfl⟩, hsome, hs⟩
        change s ∈ (if (f.toPEquiv a).isSome ∧ (g.toPEquiv c).isSome then
            f.label a ∩ g.label c else ∅) at hs
        split_ifs at hs with hdom
        · cases hgc : g.toPEquiv c with
          | none => simp [hgc] at hdom
          | some d =>
            have hj := (pidPlus_sJoin_toPEquiv_eq_some_iff hT c d).mpr ⟨g, hgT, hgc⟩
            simp only [hdom.1, hj, Option.isSome_some, and_self, ↓reduceIte, Set.mem_inter_iff,
              Set.mem_iUnion]
            exact ⟨hs.1, ⟨g, hgT, by simp [hgc], hs.2⟩⟩
        · exact False.elim hs)
  tensorHom_sJoin_left := fun {_ _ _ _} {T} hT g ↦ PIdPlusHom.ext_apply
    (fun ⟨a, c⟩ ↦ Option.ext fun q ↦ by
      change pequivProdMap (sJoin T hT).toPEquiv g.toPEquiv (a, c) = some q ↔
        (sJoin _ (setInvCompat_tensorHom_left hT g)).toPEquiv (a, c) = some q
      rw [pidPlus_sJoin_toPEquiv_eq_some_iff, pequivProdMap_apply, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨b, hjb, hmap⟩
        rw [Option.map_eq_some_iff] at hmap
        rcases hmap with ⟨d, hgc, rfl⟩
        rcases (pidPlus_sJoin_toPEquiv_eq_some_iff hT a b).mp hjb with ⟨f, hfT, hfa⟩
        exact ⟨f ⊗ₘ g, ⟨f, hfT, rfl⟩, by
          change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some (b, d)
          simp [hfa, hgc]⟩
      · rintro ⟨_, ⟨f, hfT, rfl⟩, hfg⟩
        change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some q at hfg
        rw [pequivProdMap_apply, Option.bind_eq_some_iff] at hfg
        rcases hfg with ⟨b, hfa, hmap⟩
        rw [Option.map_eq_some_iff] at hmap
        rcases hmap with ⟨d, hgc, rfl⟩
        exact ⟨b, (pidPlus_sJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hfT, hfa⟩,
          Option.map_eq_some_iff.mpr ⟨d, hgc, rfl⟩⟩)
    (fun ⟨a, c⟩ ↦ by
      change (if ((sJoin T hT).toPEquiv a).isSome ∧ (g.toPEquiv c).isSome then
          (sJoin T hT).label a ∩ g.label c else ∅) =
        ⋃ (k ∈ (· ⊗ₘ g) '' T), ⋃ (_ : (k.toPEquiv (a, c)).isSome), k.label (a, c)
      ext s
      simp only [pidPlus_sJoin_label, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hs
        split_ifs at hs with hdom
        · rcases hs with ⟨hfs, hgs⟩
          simp only [Set.mem_iUnion] at hfs
          rcases hfs with ⟨f, hfT, hfsome, hfs⟩
          refine ⟨f ⊗ₘ g, ⟨f, hfT, rfl⟩, ?_, ?_⟩
          · change (pequivProdMap f.toPEquiv g.toPEquiv (a, c)).isSome
            cases hfa : f.toPEquiv a <;> cases hgc : g.toPEquiv c <;>
              simp [hfa, hgc] at hdom hfsome ⊢
          · change s ∈ (if (f.toPEquiv a).isSome ∧ (g.toPEquiv c).isSome then
                f.label a ∩ g.label c else ∅)
            simp [hdom.2, hfsome, hfs, hgs]
        · exact False.elim hs
      · rintro ⟨_, ⟨f, hfT, rfl⟩, hsome, hs⟩
        change s ∈ (if (f.toPEquiv a).isSome ∧ (g.toPEquiv c).isSome then
            f.label a ∩ g.label c else ∅) at hs
        split_ifs at hs with hdom
        · cases hfa : f.toPEquiv a with
          | none => simp [hfa] at hdom
          | some b =>
            have hj := (pidPlus_sJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hfT, hfa⟩
            simp only [hdom.2, hj, Option.isSome_some, and_self, ↓reduceIte, Set.mem_inter_iff,
              Set.mem_iUnion]
            exact ⟨⟨f, hfT, by simp [hfa], hs.1⟩, hs.2⟩
        · exact False.elim hs)
  sumMap_sJoin_right := fun {_ _ _ _} f {T} hT hne ↦ PIdPlusHom.ext_apply
    (fun x ↦ Option.ext fun y ↦ by
      change pequivSumMap f.toPEquiv (sJoin T hT).toPEquiv x = some y ↔
        (sJoin _ (setInvCompat_sumMap_right f hT)).toPEquiv x = some y
      rw [pidPlus_sJoin_toPEquiv_eq_some_iff]
      cases x with
      | inl a =>
        simp only [pequivSumMap_inl, Option.map_eq_some_iff]
        constructor
        · rintro ⟨b, hfb, rfl⟩
          rcases hne with ⟨g₀, hg₀⟩
          exact ⟨sumMap f g₀, ⟨g₀, hg₀, rfl⟩, by
            change pequivSumMap f.toPEquiv g₀.toPEquiv (.inl a) = some (.inl b)
            simp [hfb]⟩
        · rintro ⟨_, ⟨g, _, rfl⟩, hfg⟩
          change pequivSumMap f.toPEquiv g.toPEquiv (.inl a) = some y at hfg
          simpa [pequivSumMap_inl] using hfg
      | inr c =>
        simp only [pequivSumMap_inr, Option.map_eq_some_iff]
        constructor
        · rintro ⟨d, hjd, rfl⟩
          rcases (pidPlus_sJoin_toPEquiv_eq_some_iff hT c d).mp hjd with ⟨g, hgT, hgc⟩
          exact ⟨sumMap f g, ⟨g, hgT, rfl⟩, by
            change pequivSumMap f.toPEquiv g.toPEquiv (.inr c) = some (.inr d)
            simp [hgc]⟩
        · rintro ⟨_, ⟨g, hgT, rfl⟩, hfg⟩
          change pequivSumMap f.toPEquiv g.toPEquiv (.inr c) = some y at hfg
          simp only [pequivSumMap_inr, Option.map_eq_some_iff] at hfg
          rcases hfg with ⟨d, hgc, rfl⟩
          exact ⟨d, (pidPlus_sJoin_toPEquiv_eq_some_iff hT c d).mpr ⟨g, hgT, hgc⟩, rfl⟩)
    (fun x ↦ by
      ext s
      simp only [pidPlus_sJoin_label, Set.mem_iUnion, Set.mem_image]
      cases x with
      | inl a =>
        change s ∈ f.label a ↔ _
        constructor
        · intro hs
          have hfsome : (f.toPEquiv a).isSome := by
            cases hfa : f.toPEquiv a with
            | none => rw [f.label_of_none a hfa] at hs; exact False.elim hs
            | some _ => rfl
          rcases hne with ⟨g₀, hg₀⟩
          refine ⟨sumMap f g₀, ⟨g₀, hg₀, rfl⟩, ?_, hs⟩
          change (pequivSumMap f.toPEquiv g₀.toPEquiv (.inl a)).isSome
          simp [hfsome]
        · rintro ⟨_, ⟨g, _, rfl⟩, _, hs⟩
          exact hs
      | inr c =>
        change s ∈ (⋃ (g ∈ T), ⋃ (_ : (g.toPEquiv c).isSome), g.label c) ↔ _
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨g, hgT, hgsome, hs⟩
          refine ⟨sumMap f g, ⟨g, hgT, rfl⟩, ?_, hs⟩
          change (pequivSumMap f.toPEquiv g.toPEquiv (.inr c)).isSome
          simp [hgsome]
        · rintro ⟨_, ⟨g, hgT, rfl⟩, hsome, hs⟩
          refine ⟨g, hgT, ?_, hs⟩
          change (pequivSumMap f.toPEquiv g.toPEquiv (.inr c)).isSome at hsome
          simpa using hsome)
  sumMap_sJoin_left := fun {_ _ _ _} {T} hT g hne ↦ PIdPlusHom.ext_apply
    (fun x ↦ Option.ext fun y ↦ by
      change pequivSumMap (sJoin T hT).toPEquiv g.toPEquiv x = some y ↔
        (sJoin _ (setInvCompat_sumMap_left hT g)).toPEquiv x = some y
      rw [pidPlus_sJoin_toPEquiv_eq_some_iff]
      cases x with
      | inl a =>
        simp only [pequivSumMap_inl, Option.map_eq_some_iff]
        constructor
        · rintro ⟨b, hjb, rfl⟩
          rcases (pidPlus_sJoin_toPEquiv_eq_some_iff hT a b).mp hjb with ⟨f, hfT, hfa⟩
          exact ⟨sumMap f g, ⟨f, hfT, rfl⟩, by
            change pequivSumMap f.toPEquiv g.toPEquiv (.inl a) = some (.inl b)
            simp [hfa]⟩
        · rintro ⟨_, ⟨f, hfT, rfl⟩, hfg⟩
          change pequivSumMap f.toPEquiv g.toPEquiv (.inl a) = some y at hfg
          simp only [pequivSumMap_inl, Option.map_eq_some_iff] at hfg
          rcases hfg with ⟨b, hfa, rfl⟩
          exact ⟨b, (pidPlus_sJoin_toPEquiv_eq_some_iff hT a b).mpr ⟨f, hfT, hfa⟩, rfl⟩
      | inr c =>
        simp only [pequivSumMap_inr, Option.map_eq_some_iff]
        constructor
        · rintro ⟨d, hgc, rfl⟩
          rcases hne with ⟨f₀, hf₀⟩
          exact ⟨sumMap f₀ g, ⟨f₀, hf₀, rfl⟩, by
            change pequivSumMap f₀.toPEquiv g.toPEquiv (.inr c) = some (.inr d)
            simp [hgc]⟩
        · rintro ⟨_, ⟨f, _, rfl⟩, hfg⟩
          change pequivSumMap f.toPEquiv g.toPEquiv (.inr c) = some y at hfg
          simpa [pequivSumMap_inr] using hfg)
    (fun x ↦ by
      ext s
      simp only [pidPlus_sJoin_label, Set.mem_iUnion, Set.mem_image]
      cases x with
      | inl a =>
        change s ∈ (⋃ (f ∈ T), ⋃ (_ : (f.toPEquiv a).isSome), f.label a) ↔ _
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨f, hfT, hfsome, hs⟩
          refine ⟨sumMap f g, ⟨f, hfT, rfl⟩, ?_, hs⟩
          change (pequivSumMap f.toPEquiv g.toPEquiv (.inl a)).isSome
          simp [hfsome]
        · rintro ⟨_, ⟨f, hfT, rfl⟩, hsome, hs⟩
          refine ⟨f, hfT, ?_, hs⟩
          change (pequivSumMap f.toPEquiv g.toPEquiv (.inl a)).isSome at hsome
          simpa using hsome
      | inr c =>
        change s ∈ g.label c ↔ _
        constructor
        · intro hs
          have hgsome : (g.toPEquiv c).isSome := by
            cases hgc : g.toPEquiv c with
            | none => rw [g.label_of_none c hgc] at hs; exact False.elim hs
            | some _ => rfl
          rcases hne with ⟨f₀, hf₀⟩
          refine ⟨sumMap f₀ g, ⟨f₀, hf₀, rfl⟩, ?_, hs⟩
          change (pequivSumMap f₀.toPEquiv g.toPEquiv (.inr c)).isSome
          simp [hgsome]
        · rintro ⟨_, ⟨f, _, rfl⟩, _, hs⟩
          exact hs)
  sumMap_zero_zero A₁ B₁ A₂ B₂ := PIdPlusHom.ext_apply
    (fun x ↦ by
      rw [pidPlus_zeroHom_toPEquiv, pidPlus_sumMap_toPEquiv]
      cases x with
      | inl a => rw [pequivSumMap_inl, pidPlus_zeroHom_toPEquiv]; rfl
      | inr c => rw [pequivSumMap_inr, pidPlus_zeroHom_toPEquiv]; rfl)
    (fun x ↦ by
      rw [pidPlus_zeroHom_label]
      cases x with
      | inl a => rw [pidPlus_sumMap_label_inl]; exact pidPlus_zeroHom_label A₁ B₁ a
      | inr c => rw [pidPlus_sumMap_label_inr]; exact pidPlus_zeroHom_label A₂ B₂ c)
  distribIso A B D := pidPlusIsoOfEquiv (Equiv.prodSumDistrib A.carrier B.carrier D.carrier)

/-- Example `ex:pidsub` (first part, `main.tex:1665-1667`): if `S` has at least two elements,
then `𝟙 1` in `PId⊕_S` is not even weakly non-decomposable. -/
theorem pidPlus_id1_not_wnd {S : Type w} [Nontrivial S] :
    ¬ IsWeaklyNonDecomposable (𝟙 (𝟙_ (PIdPlus.{u} S))) := by
  intro hw
  rw [isWeaklyNonDecomposable_iff] at hw
  rcases exists_pair_ne S with ⟨s₁, s₂, hne⟩
  let f : 𝟙_ (PIdPlus.{u} S) ⟶ 𝟙_ (PIdPlus.{u} S) :=
    ⟨PEquiv.refl _, fun _ ↦ {s₁}, fun _ h ↦ nomatch h⟩
  let g : 𝟙_ (PIdPlus.{u} S) ⟶ 𝟙_ (PIdPlus.{u} S) :=
    ⟨PEquiv.refl _, fun _ ↦ Set.univ \ {s₁}, fun _ h ↦ nomatch h⟩
  have hfg : InvCompat f g := (pidPlus_invCompat_iff f g).mpr (invCompat_refl _)
  have hjoin : 𝟙 (𝟙_ (PIdPlus.{u} S)) = binJoin f g hfg := by
    refine resLE_antisymm ?_ (binJoin_le hfg
      ((pidPlus_resLE_iff f _).mpr ⟨fun _ _ h ↦ h, fun _ _ ↦ Set.subset_univ _⟩)
      ((pidPlus_resLE_iff g _).mpr ⟨fun _ _ h ↦ h, fun _ _ ↦ Set.subset_univ _⟩))
    have hbin : binJoin f g hfg = sJoin {f, g} (setInvCompat_pair hfg) := by
      refine (sJoin_eq_of_isLUB (setInvCompat_pair hfg) ?_ ?_).symm
      · intro k hk
        rcases hk with rfl | rfl
        · exact le_binJoin_left hfg
        · exact le_binJoin_right hfg
      · intro t ht
        exact binJoin_le hfg (ht f (Set.mem_insert _ _))
          (ht g (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [hbin, pidPlus_resLE_iff]
    refine ⟨fun a b hab ↦
      (pidPlus_sJoin_toPEquiv_eq_some_iff _ a b).mpr ⟨f, Set.mem_insert _ _, hab⟩, ?_⟩
    intro a _ s _
    rw [pidPlus_sJoin_label]
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hs : s = s₁
    · exact ⟨f, Or.inl rfl, rfl, hs⟩
    · exact ⟨g, Or.inr rfl, rfl, ⟨trivial, hs⟩⟩
  rcases hw f g hfg hjoin with hle | hle
  · have hsub := ((pidPlus_resLE_iff f g).mp hle).2 PUnit.unit rfl
    exact (hsub rfl).2 rfl
  · have hsub := ((pidPlus_resLE_iff g f).mp hle).2 PUnit.unit rfl
    have hs₂ : s₂ ∈ g.label PUnit.unit := ⟨trivial, hne.symm⟩
    exact hne (hsub hs₂).symm

end Papers.arxiv_2109_05837

end

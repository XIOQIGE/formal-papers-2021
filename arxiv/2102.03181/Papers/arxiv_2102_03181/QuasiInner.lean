module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Quasi-Inner and Potentially Quasi-Inner Automorphisms of Concrete Categories

This module formalizes Sections 2 and 3 of Grigori Zhitomirski's *On automorphisms of categories*
(`arXiv:2102.03181v1`): inner and quasi-inner automorphisms of a category `C` equipped with a
faithful functor `Q : C ⥤ Type w`, unique determination of `Φ.map μ` from bimorphism naturality and
relational graph inclusions, conditions `(1Q)` and `(2Q)` on a pair `(A₀, x₀)`, `C`-bijections,
potentially quasi-inner automorphisms, the main epimorphism `η^Φ`, the main function `s^Φ`, central
functions, and the factorization of any potentially quasi-inner family via the main function and a
central function.

## Main declarations

- `Papers.«arxiv-2102.03181».IsInner`, `Papers.«arxiv-2102.03181».IsQuasiInner`: inner and
  quasi-inner automorphisms (`IsoCat C C`).
- `Papers.«arxiv-2102.03181».fnGraph_map_eq_relComp`,
  `Papers.«arxiv-2102.03181».not_fnGraph_map_eq_relComp_intThin`,
  `Papers.«arxiv-2102.03181».eq_map_of_epi_natTrans`,
  `Papers.«arxiv-2102.03181».graph_subset_map`,
  `Papers.«arxiv-2102.03181».eq_map_of_graph_subset`: recovery of `Q(μ)` (with thin-category
  counterexample under `[Q.Faithful]` alone) and unique determination of `Φ.functor.map μ` from an
  epimorphic natural transformation `𝟭 C ⟶ Φ.functor` and its relational graph inclusion.
- `Papers.«arxiv-2102.03181».HasRepFunctor`, `Papers.«arxiv-2102.03181».HasSurjToBase`:
  conditions `(1Q)` and `(2Q)` for `(Q : C ⥤ Type w, A₀ : C, x₀ : Q.obj A₀)`.
- `Papers.«arxiv-2102.03181».epi_of_surjective`, `Papers.«arxiv-2102.03181».mono_iff_injective`,
  `Papers.«arxiv-2102.03181».fnGraph_map_eq_relComp_of_mono`,
  `Papers.«arxiv-2102.03181».IsPotentiallyInner`,
  `Papers.«arxiv-2102.03181».exists_epi_to_map`,
  `Papers.«arxiv-2102.03181».isPotentiallyInner_of_isIso_epi`,
  `Papers.«arxiv-2102.03181».exists_epi_and_isPotentiallyInner`: epimorphism/monomorphism
  characterizations, relational graph recovery under `(1Q)`, and potential innerness when
  `η : A₀ ⟶ Φ(A₀)` is an isomorphism.
- `Papers.«arxiv-2102.03181».IsCBijection`, `Papers.«arxiv-2102.03181».IsPotentiallyQuasiInner`,
  `Papers.«arxiv-2102.03181».alphaMor`, `Papers.«arxiv-2102.03181».mainEpi₀`,
  `Papers.«arxiv-2102.03181».mainEpi`, `Papers.«arxiv-2102.03181».mainFuncOf`,
  `Papers.«arxiv-2102.03181».mainFunc`, `Papers.«arxiv-2102.03181».mainFuncOf_bijective_of_isIso`,
  `Papers.«arxiv-2102.03181».isPotentiallyQuasiInner_of_conds`: `C`-bijections, the main
  epimorphism and main function `s_A^Φ`, and the theorem that every automorphism of a category
  satisfying `(1Q)` and `(2Q)` is potentially quasi-inner.
- `Papers.«arxiv-2102.03181».IsCentralFunction`,
  `Papers.«arxiv-2102.03181».isCentralFunction_iff_determines_refl`,
  `Papers.«arxiv-2102.03181».mainCentralFuncOf`,
  `Papers.«arxiv-2102.03181».mainCentralFunc`, `Papers.«arxiv-2102.03181».centralOfDetermines`,
  `Papers.«arxiv-2102.03181».mainCentral_comp_determines`,
  `Papers.«arxiv-2102.03181».fnGraph_eq_relComp_mainCentral_inv`: central functions, the main
  central function `c_A^Φ`, and factoring any determining family through `s_A^Φ` and a central
  function.

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`):
  - Section 2 (`\label{quasi}`): `\label{inner}`, `main.tex:210` (`fnGraph_map_eq_relComp`,
    `not_fnGraph_map_eq_relComp_intThin`), `\label{square}`.
  - Section 3 (`\label{PotQuasi}`): conditions `1Q` and `2Q`, `\label{mono_and_epi}` (and
    `fnGraph_map_eq_relComp_of_mono`), `\label{main_epi}`, `\label{bijection}`,
    `\label{potentially}`, `\label{alpha}`, `\label{allAuto}`, `\label{main_function}`,
    `\label{cntr}`, `\label{twofunctions}`.

## Formalization notes

- On `main.tex:210` (Section 2, prior to introducing condition `1Q` in Section 3), for a
  quasi-inner automorphism `Φ` witnessed by bimorphisms `σ_A : A ⟶ Φ(A)`, the relational formula
  `Q(μ) = Q(σ_B)⁻¹ ∘ Q(Φ(μ)) ∘ Q(σ_A)` requires `Q(σ_B)` to be injective (which holds under `1Q`
  by `fnGraph_map_eq_relComp_of_mono` via `Mono (σ.app B) → Function.Injective (Q.map (σ.app B))`,
  but can fail under faithfulness of `Q` alone as shown by `not_fnGraph_map_eq_relComp_intThin`);
  see `README.md#formalization-notes`.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace Papers.arxiv_2102_03181

/-! ### Section 2: Inner and Quasi-Inner Automorphisms -/

section QuasiInner

variable {C : Type u} [Category.{v} C]

/-- An automorphism `Φ : IsoCat C C` is *inner* if its forward functor is naturally isomorphic to
the identity functor `𝟭 C`. -/
def IsInner (Φ : IsoCat C C) : Prop :=
  Nonempty (𝟭 C ≅ Φ.functor)

/-- Definitional equality for `IsInner`. -/
theorem isInner_def (Φ : IsoCat C C) : IsInner Φ = Nonempty (𝟭 C ≅ Φ.functor) := rfl

/-- Unfolding characterization of `IsInner`. -/
@[simp, grind =] theorem isInner_iff (Φ : IsoCat C C) :
    IsInner Φ ↔ Nonempty (𝟭 C ≅ Φ.functor) := Iff.rfl

/-- An automorphism `Φ : IsoCat C C` is *quasi-inner* if there exists a natural transformation
`σ : 𝟭 C ⟶ Φ.functor` whose every component `σ.app A : A ⟶ Φ.functor.obj A` is a bimorphism
(both a monomorphism and an epimorphism). -/
def IsQuasiInner (Φ : IsoCat C C) : Prop :=
  ∃ σ : 𝟭 C ⟶ Φ.functor, ∀ A : C, Mono (σ.app A) ∧ Epi (σ.app A)

/-- Definitional equality for `IsQuasiInner`. -/
theorem isQuasiInner_def (Φ : IsoCat C C) :
    IsQuasiInner Φ = ∃ σ : 𝟭 C ⟶ Φ.functor, ∀ A : C, Mono (σ.app A) ∧ Epi (σ.app A) := rfl

/-- Unfolding characterization of `IsQuasiInner`. -/
@[simp, grind =] theorem isQuasiInner_iff (Φ : IsoCat C C) :
    IsQuasiInner Φ ↔ ∃ σ : 𝟭 C ⟶ Φ.functor, ∀ A : C, Mono (σ.app A) ∧ Epi (σ.app A) :=
  Iff.rfl

/-- Every inner automorphism is quasi-inner. -/
theorem IsInner.isQuasiInner {Φ : IsoCat C C} (hΦ : IsInner Φ) : IsQuasiInner Φ := by
  rcases hΦ with ⟨σ⟩
  exact ⟨σ.hom, fun A ↦ ⟨inferInstance, inferInstance⟩⟩

/-- In an inner automorphism witnessed by `σ : 𝟭 C ≅ Φ.functor`, every morphism satisfies
`Φ.functor.map μ = σ.inv.app A ≫ μ ≫ σ.hom.app B`. -/
theorem map_eq_of_natIso {Φ : IsoCat C C} (σ : 𝟭 C ≅ Φ.functor) {A B : C} (μ : A ⟶ B) :
    Φ.functor.map μ = σ.inv.app A ≫ μ ≫ σ.hom.app B := by
  have h := σ.hom.naturality μ
  dsimp at h
  calc Φ.functor.map μ = (σ.inv.app A ≫ σ.hom.app A) ≫ Φ.functor.map μ := by simp
    _ = σ.inv.app A ≫ (σ.hom.app A ≫ Φ.functor.map μ) := Category.assoc _ _ _
    _ = σ.inv.app A ≫ μ ≫ σ.hom.app B := by rw [← h]

/-- If `σ : 𝟭 C ⟶ Φ.functor` has epimorphic components and `μ ≫ σ.app B = σ.app A ≫ ν`, then
`ν = Φ.functor.map μ`. -/
theorem eq_map_of_epi_natTrans {Φ : IsoCat C C} (σ : 𝟭 C ⟶ Φ.functor)
    (hepi : ∀ X : C, Epi (σ.app X)) {A B : C} (μ : A ⟶ B)
    (ν : Φ.functor.obj A ⟶ Φ.functor.obj B) (hsq : μ ≫ σ.app B = σ.app A ≫ ν) :
    ν = Φ.functor.map μ := by
  let _ : Epi (σ.app A) := hepi A
  apply (cancel_epi (σ.app A)).mp
  have hnat := σ.naturality μ
  dsimp at hnat
  exact hsq.symm.trans hnat

/-- Graph of a function `f : α → β` as a subset of `α × β`. -/
def fnGraph {α β : Type*} (f : α → β) : Set (α × β) :=
  {p : α × β | f p.1 = p.2}

/-- Membership in `fnGraph f`. -/
@[simp, grind =] theorem mem_fnGraph {α β : Type*} {f : α → β} {a : α} {b : β} :
    (a, b) ∈ fnGraph f ↔ f a = b := Iff.rfl

/-- Relational composite `R₂ ∘ R₁` of two binary relations viewed as subsets of products. -/
def relComp {α β γ : Type*} (R₂ : Set (β × γ)) (R₁ : Set (α × β)) : Set (α × γ) :=
  {p : α × γ | ∃ b : β, (p.1, b) ∈ R₁ ∧ (b, p.2) ∈ R₂}

/-- Relational converse `R⁻¹` of a relation `R ⊆ α × β`. -/
def relInv {α β : Type*} (R : Set (α × β)) : Set (β × α) :=
  {p : β × α | (p.2, p.1) ∈ R}

/-- Membership in `relComp`. -/
@[simp, grind =] theorem mem_relComp {α β γ : Type*} {R₂ : Set (β × γ)} {R₁ : Set (α × β)}
    {a : α} {c : γ} : (a, c) ∈ relComp R₂ R₁ ↔ ∃ b : β, (a, b) ∈ R₁ ∧ (b, c) ∈ R₂ := Iff.rfl

/-- Membership in `relInv`. -/
@[simp, grind =] theorem mem_relInv {α β : Type*} {R : Set (α × β)} {b : β} {a : α} :
    (b, a) ∈ relInv R ↔ (a, b) ∈ R := Iff.rfl

/-- Whenever `σ : 𝟭 C ⟶ Φ.functor` is natural and `Q.map (σ.app B)` is injective, the graph of
`Q.map μ` equals the relational composite `Q(σ_B)⁻¹ ∘ Q(Φ(μ)) ∘ Q(σ_A)`. -/
theorem fnGraph_map_eq_relComp {Φ : IsoCat C C} (Q : C ⥤ Type w) (σ : 𝟭 C ⟶ Φ.functor)
    {A B : C} (hinjB : Function.Injective (Q.map (σ.app B))) (μ : A ⟶ B) :
    fnGraph (Q.map μ) =
      relComp (relInv (fnGraph (Q.map (σ.app B))))
        (relComp (fnGraph (Q.map (Φ.functor.map μ))) (fnGraph (Q.map (σ.app A)))) := by
  have hnat := congr_arg Q.map (σ.naturality μ)
  dsimp at hnat
  ext ⟨a, b⟩
  simp only [mem_fnGraph, mem_relComp, mem_relInv]
  have hx := ConcreteCategory.congr_hom hnat a
  simp only [Functor.map_comp, types_comp_apply] at hx
  constructor
  · rintro rfl
    exact ⟨Q.map (σ.app B) (Q.map μ a), ⟨Q.map (σ.app A) a, rfl, hx.symm⟩, rfl⟩
  · rintro ⟨y, ⟨x, rfl, hy⟩, hσb⟩
    exact hinjB (hx.trans (hy.trans hσb.symm))

/-- For any natural transformation `σ : 𝟭 C ⟶ Φ.functor` and functor `Q : C ⥤ Type w`, the
relational composite `Q(σ_B) ∘ Q(μ) ∘ Q(σ_A)⁻¹` is contained in `Q(Φ(μ))`. -/
theorem graph_subset_map {Φ : IsoCat C C} (Q : C ⥤ Type w) (σ : 𝟭 C ⟶ Φ.functor)
    {A B : C} (μ : A ⟶ B) :
    relComp (fnGraph (Q.map (σ.app B)))
      (relComp (fnGraph (Q.map μ)) (relInv (fnGraph (Q.map (σ.app A))))) ⊆
      fnGraph (Q.map (Φ.functor.map μ)) := by
  rintro ⟨x, y⟩ ⟨b, ⟨a, ha, hb⟩, hy⟩
  rw [mem_relInv, mem_fnGraph] at ha
  rw [mem_fnGraph] at hb hy ⊢
  change Q.map (σ.app A) a = x at ha
  change Q.map μ a = b at hb
  change Q.map (σ.app B) b = y at hy
  have hnat := congr_arg Q.map (σ.naturality μ)
  dsimp at hnat
  have hx := ConcreteCategory.congr_hom hnat a
  simp only [Functor.map_comp, types_comp_apply] at hx
  calc
    Q.map (Φ.functor.map μ) x = Q.map (Φ.functor.map μ) (Q.map (σ.app A) a) := by rw [ha]
    _ = Q.map (σ.app B) (Q.map μ a) := hx.symm
    _ = Q.map (σ.app B) b := congrArg (Q.map (σ.app B)) hb
    _ = y := hy

/-- If `Q` is faithful and `σ.app A` is an epimorphism, then any morphism `ν : Φ(A) ⟶ Φ(B)`
whose graph contains `Q(σ_B) ∘ Q(μ) ∘ Q(σ_A)⁻¹` equals `Φ.functor.map μ`. -/
theorem eq_map_of_graph_subset {Φ : IsoCat C C} (Q : C ⥤ Type w) [Q.Faithful]
    (σ : 𝟭 C ⟶ Φ.functor) (hepi : ∀ X : C, Epi (σ.app X)) {A B : C} (μ : A ⟶ B)
    (ν : Φ.functor.obj A ⟶ Φ.functor.obj B)
    (hsub : relComp (fnGraph (Q.map (σ.app B)))
      (relComp (fnGraph (Q.map μ)) (relInv (fnGraph (Q.map (σ.app A))))) ⊆
      fnGraph (Q.map ν)) :
    ν = Φ.functor.map μ := by
  apply eq_map_of_epi_natTrans σ hepi μ ν
  apply Q.map_injective
  ext a
  have hmem : (Q.map (σ.app A) a, Q.map (σ.app B) (Q.map μ a)) ∈
      relComp (fnGraph (Q.map (σ.app B)))
        (relComp (fnGraph (Q.map μ)) (relInv (fnGraph (Q.map (σ.app A))))) :=
    ⟨Q.map μ a, ⟨a, rfl, rfl⟩, rfl⟩
  have hfn := hsub hmem
  rw [mem_fnGraph] at hfn
  change (Q.map (μ ≫ σ.app B)) a = (Q.map (σ.app A ≫ ν)) a
  simp only [Functor.map_comp, types_comp_apply, hfn]

end QuasiInner

/-! ### Counterexample to Relational Inverse Formula Without Injectivity of `Q(σ_B)` -/

section ThinCounterexample

/-- Objects of the thin poset category `(ℤ, ≤)`. -/
structure IntThinCat : Type where
  /-- Underlying integer coordinate. -/
  val : ℤ

/-- Thin category structure on `IntThinCat` with morphisms `PLift (x.val ≤ y.val)`. -/
instance instCategoryIntThinCat : Category.{0} IntThinCat where
  Hom x y := PLift (x.val ≤ y.val)
  id x := ⟨Int.le_refl x.val⟩
  comp f g := ⟨Int.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Every hom-set in `IntThinCat` has at most one morphism. -/
instance instSubsingletonIntThinHom (x y : IntThinCat) : Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Fiber of `intThinForget` at `n : ℤ`: `Bool` for `n ≤ 0` and `Unit` for `n ≥ 1`. -/
def IntThinFiber : ℤ → Type
  | .ofNat 0 => Bool
  | .negSucc _ => Bool
  | .ofNat (_ + 1) => Unit

/-- Transition map on `IntThinFiber` along `m ≤ n`: identity on `Bool` for `m ≤ n ≤ 0`, constant
`()` for `m ≤ 0 < n`, and identity on `Unit` for `0 < m ≤ n`. -/
def intThinMapFun : ∀ {m n : ℤ}, m ≤ n → IntThinFiber m → IntThinFiber n
  | .ofNat 0, .ofNat 0, _, b => b
  | .ofNat 0, .ofNat (_ + 1), _, _ => ()
  | .ofNat 0, .negSucc _, h, _ => nomatch h
  | .negSucc _, .ofNat 0, _, b => b
  | .negSucc _, .ofNat (_ + 1), _, _ => ()
  | .negSucc _, .negSucc _, _, b => b
  | .ofNat (_ + 1), .ofNat (_ + 1), _, u => u
  | .ofNat (_ + 1), .ofNat 0, h, _ => nomatch h
  | .ofNat (_ + 1), .negSucc _, h, _ => nomatch h

private theorem intThinMapFun_id : ∀ (m : ℤ) (a : IntThinFiber m),
    intThinMapFun (Int.le_refl m) a = a
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), _ => rfl
  | .negSucc _, _ => rfl

private theorem intThinMapFun_comp : ∀ {k m n : ℤ} (h₁ : k ≤ m) (h₂ : m ≤ n)
    (a : IntThinFiber k),
    intThinMapFun (Int.le_trans h₁ h₂) a = intThinMapFun h₂ (intThinMapFun h₁ a)
  | .ofNat 0, .ofNat 0, .ofNat 0, _, _, _ => rfl
  | .ofNat 0, .ofNat 0, .ofNat (_ + 1), _, _, _ => rfl
  | .ofNat 0, .ofNat 0, .negSucc _, _, h₂, _ => nomatch h₂
  | .ofNat 0, .ofNat (_ + 1), .ofNat (_ + 1), _, _, _ => rfl
  | .ofNat 0, .ofNat (_ + 1), .ofNat 0, _, h₂, _ => nomatch h₂
  | .ofNat 0, .ofNat (_ + 1), .negSucc _, _, h₂, _ => nomatch h₂
  | .ofNat 0, .negSucc _, _, h₁, _, _ => nomatch h₁
  | .ofNat (_ + 1), .ofNat (_ + 1), .ofNat (_ + 1), _, _, _ => rfl
  | .ofNat (_ + 1), .ofNat (_ + 1), .ofNat 0, _, h₂, _ => nomatch h₂
  | .ofNat (_ + 1), .ofNat (_ + 1), .negSucc _, _, h₂, _ => nomatch h₂
  | .ofNat (_ + 1), .ofNat 0, _, h₁, _, _ => nomatch h₁
  | .ofNat (_ + 1), .negSucc _, _, h₁, _, _ => nomatch h₁
  | .negSucc _, .negSucc _, .negSucc _, _, _, _ => rfl
  | .negSucc _, .negSucc _, .ofNat 0, _, _, _ => rfl
  | .negSucc _, .negSucc _, .ofNat (_ + 1), _, _, _ => rfl
  | .negSucc _, .ofNat 0, .ofNat 0, _, _, _ => rfl
  | .negSucc _, .ofNat 0, .ofNat (_ + 1), _, _, _ => rfl
  | .negSucc _, .ofNat 0, .negSucc _, _, h₂, _ => nomatch h₂
  | .negSucc _, .ofNat (_ + 1), .ofNat (_ + 1), _, _, _ => rfl
  | .negSucc _, .ofNat (_ + 1), .ofNat 0, _, h₂, _ => nomatch h₂
  | .negSucc _, .ofNat (_ + 1), .negSucc _, _, h₂, _ => nomatch h₂

/-- Forgetful functor `IntThinCat ⥤ Type` sending `n ≤ 0` to `Bool` and `n > 0` to `Unit`. -/
def intThinForget : IntThinCat ⥤ Type where
  obj x := IntThinFiber x.val
  map f := TypeCat.ofHom (intThinMapFun f.down)
  map_id x := by
    ext a
    exact intThinMapFun_id x.val a
  map_comp f g := by
    ext a
    exact intThinMapFun_comp f.down g.down a

/-- `intThinForget` is faithful since hom-types in `IntThinCat` are subsingletons. -/
instance instFaithfulIntThinForget : intThinForget.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Order-shift endofunctor `n ↦ n + d` on `IntThinCat`. -/
def intThinShiftFunctor (d : ℤ) : IntThinCat ⥤ IntThinCat where
  obj x := ⟨x.val + d⟩
  map f := ⟨Int.add_le_add_right f.down d⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composing opposite integer shifts yields the identity functor on `IntThinCat`. -/
theorem intThinShiftFunctor_add (d₁ d₂ : ℤ) (hd : d₁ + d₂ = 0) :
    intThinShiftFunctor d₁ ⋙ intThinShiftFunctor d₂ = 𝟭 IntThinCat :=
  CategoryTheory.Functor.ext
    (fun x ↦ congrArg IntThinCat.mk (by dsimp [intThinShiftFunctor]; omega))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Unit-shift automorphism `n ↦ n + 1` of `IntThinCat`. -/
def intThinShiftAut : IsoCat IntThinCat IntThinCat where
  functor := intThinShiftFunctor 1
  inverse := intThinShiftFunctor (-1)
  unit_eq := (intThinShiftFunctor_add 1 (-1) (by omega)).symm
  counit_eq := intThinShiftFunctor_add (-1) 1 (by omega)

/-- Canonical natural transformation `σ_n : n ⟶ n + 1` from `𝟭 IntThinCat` to `intThinShiftAut`. -/
def intThinShiftNatTrans : 𝟭 IntThinCat ⟶ intThinShiftAut.functor where
  app x := ⟨by change x.val ≤ x.val + 1; omega⟩
  naturality _ _ _ := Subsingleton.elim _ _

/-- Every component of `intThinShiftNatTrans` is a bimorphism (`Mono ∧ Epi`) in `IntThinCat`. -/
theorem intThinShiftNatTrans_bimor (x : IntThinCat) :
    Mono (intThinShiftNatTrans.app x) ∧ Epi (intThinShiftNatTrans.app x) :=
  ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩, ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- `intThinShiftAut` is a quasi-inner automorphism of `IntThinCat`. -/
theorem intThinShiftAut_isQuasiInner : IsQuasiInner intThinShiftAut :=
  ⟨intThinShiftNatTrans, intThinShiftNatTrans_bimor⟩

/-- Counterexample showing that under `[Q.Faithful]` and `IsQuasiInner Φ` alone (without `(1Q)` or
injectivity of `Q.map (σ.app B)`), `fnGraph (Q.map μ)` need not equal
`Q(σ_B)⁻¹ ∘ Q(Φ(μ)) ∘ Q(σ_A)`: at `A = B = ⟨0⟩` and `μ = 𝟙 ⟨0⟩`, `(true, false)` belongs to the
right-hand relational composite via `() : Unit` in `intThinForget.obj ⟨1⟩` but not to
`fnGraph (intThinForget.map (𝟙 ⟨0⟩))`. -/
theorem not_fnGraph_map_eq_relComp_intThin :
    fnGraph (intThinForget.map (𝟙 ⟨0⟩)) ≠
      relComp (relInv (fnGraph (intThinForget.map (intThinShiftNatTrans.app ⟨0⟩))))
        (relComp (fnGraph (intThinForget.map (intThinShiftAut.functor.map (𝟙 ⟨0⟩))))
          (fnGraph (intThinForget.map (intThinShiftNatTrans.app ⟨0⟩)))) := by
  intro heq
  have hpR : ((true : intThinForget.obj ⟨0⟩), (false : intThinForget.obj ⟨0⟩)) ∈
      relComp (relInv (fnGraph (intThinForget.map (intThinShiftNatTrans.app ⟨0⟩))))
        (relComp (fnGraph (intThinForget.map (intThinShiftAut.functor.map (𝟙 ⟨0⟩))))
          (fnGraph (intThinForget.map (intThinShiftNatTrans.app ⟨0⟩)))) :=
    ⟨(() : intThinForget.obj (intThinShiftAut.functor.obj ⟨0⟩)),
      ⟨(() : intThinForget.obj (intThinShiftAut.functor.obj ⟨0⟩)), rfl, rfl⟩, rfl⟩
  have hpL := mem_fnGraph.mp ((Set.ext_iff.mp heq (true, false)).mpr hpR)
  exact Bool.noConfusion hpL

end ThinCounterexample

/-! ### Potentially Quasi-Inner Automorphisms -/

section PotQuasi

variable {C : Type u} [Category.{v} C]

/-- Condition `(1Q)` for a functor `Q : C ⥤ Type w`, an object `A₀ : C`, and an element
`x₀ : Q.obj A₀`: the pair `(A₀, x₀)` represents `Q`, meaning that for every `A : C` and
`a : Q.obj A` there is a unique morphism `α : A₀ ⟶ A` satisfying `Q.map α x₀ = a`. -/
def HasRepFunctor (Q : C ⥤ Type w) (A₀ : C) (x₀ : Q.obj A₀) : Prop :=
  ∀ (A : C) (a : Q.obj A), ∃! α : A₀ ⟶ A, Q.map α x₀ = a

/-- Definitional equality for `HasRepFunctor`. -/
theorem hasRepFunctor_def (Q : C ⥤ Type w) (A₀ : C) (x₀ : Q.obj A₀) :
    HasRepFunctor Q A₀ x₀ = ∀ (A : C) (a : Q.obj A), ∃! α : A₀ ⟶ A, Q.map α x₀ = a := rfl

/-- Unfolding characterization of `HasRepFunctor`. -/
@[simp, grind =] theorem hasRepFunctor_iff (Q : C ⥤ Type w) (A₀ : C) (x₀ : Q.obj A₀) :
    HasRepFunctor Q A₀ x₀ ↔ ∀ (A : C) (a : Q.obj A), ∃! α : A₀ ⟶ A, Q.map α x₀ = a := Iff.rfl

/-- Condition `(2Q)` for `Q : C ⥤ Type w` and `A₀ : C`: every object `A : C` admits a morphism
`α : A ⟶ A₀` whose image under `Q` is surjective. -/
def HasSurjToBase (Q : C ⥤ Type w) (A₀ : C) : Prop :=
  ∀ A : C, ∃ α : A ⟶ A₀, Function.Surjective (Q.map α)

/-- Definitional equality for `HasSurjToBase`. -/
theorem hasSurjToBase_def (Q : C ⥤ Type w) (A₀ : C) :
    HasSurjToBase Q A₀ = ∀ A : C, ∃ α : A ⟶ A₀, Function.Surjective (Q.map α) := rfl

/-- Unfolding characterization of `HasSurjToBase`. -/
@[simp, grind =] theorem hasSurjToBase_iff (Q : C ⥤ Type w) (A₀ : C) :
    HasSurjToBase Q A₀ ↔ ∀ A : C, ∃ α : A ⟶ A₀, Function.Surjective (Q.map α) := Iff.rfl

/-- For a faithful functor `Q : C ⥤ Type w`, if `Q.map μ` is surjective then `μ` is an
epimorphism. -/
theorem epi_of_surjective {Q : C ⥤ Type w} [Q.Faithful] {A B : C} {μ : A ⟶ B}
    (hμ : Function.Surjective (Q.map μ)) : Epi μ := by
  refine ⟨fun {Z} g₁ g₂ hg ↦ Q.map_injective ?_⟩
  refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
  obtain ⟨a, rfl⟩ := hμ b
  have hg' := ConcreteCategory.congr_hom (congr_arg Q.map hg) a
  simpa only [Functor.map_comp, types_comp_apply] using hg'

/-- Under `(1Q)` and faithfulness of `Q`, a morphism `μ` is a monomorphism if and only if
`Q.map μ` is injective. -/
theorem mono_iff_injective {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {A B : C} (μ : A ⟶ B) :
    Mono μ ↔ Function.Injective (Q.map μ) := by
  refine ⟨fun hmono a₁ a₂ ha ↦ ?_, fun hinj ↦ ⟨fun {Z} g₁ g₂ hg ↦ Q.map_injective ?_⟩⟩
  · obtain ⟨α₁, hα₁, _⟩ := h1Q A a₁
    obtain ⟨α₂, hα₂, _⟩ := h1Q A a₂
    have heq : α₁ ≫ μ = α₂ ≫ μ := by
      obtain ⟨β, _, huniq⟩ := h1Q B (Q.map μ a₁)
      have h1 : Q.map (α₁ ≫ μ) x₀ = Q.map μ a₁ := by
        simp only [Functor.map_comp, types_comp_apply, hα₁]
      have h2 : Q.map (α₂ ≫ μ) x₀ = Q.map μ a₁ := by
        simp only [Functor.map_comp, types_comp_apply, hα₂, ha]
      exact (huniq _ h1).trans (huniq _ h2).symm
    have hα : α₁ = α₂ := (cancel_mono μ).mp heq
    rw [← hα₁, ← hα₂, hα]
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ hinj ?_
    have hg' := ConcreteCategory.congr_hom (congr_arg Q.map hg) z
    simpa only [Functor.map_comp, types_comp_apply] using hg'

/-- Under `(1Q)` and faithfulness of `Q`, for any natural transformation `σ : 𝟭 C ⟶ Φ.functor`
whose component `σ.app B` is a monomorphism (in particular, any quasi-inner witness), the graph of
`Q.map μ` equals `Q(σ_B)⁻¹ ∘ Q(Φ(μ)) ∘ Q(σ_A)` with no extra injectivity binder. -/
theorem fnGraph_map_eq_relComp_of_mono {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (σ : 𝟭 C ⟶ Φ.functor)
    {A B : C} [Mono (σ.app B)] (μ : A ⟶ B) :
    fnGraph (Q.map μ) =
      relComp (relInv (fnGraph (Q.map (σ.app B))))
        (relComp (fnGraph (Q.map (Φ.functor.map μ))) (fnGraph (Q.map (σ.app A)))) :=
  fnGraph_map_eq_relComp Q σ ((mono_iff_injective h1Q (σ.app B)).mp inferInstance) μ

/-- For `(Q, A₀, x₀)` satisfying `(1Q)`, `alphaMor h1Q a` is the unique morphism `α_a^A : A₀ ⟶ A`
satisfying `Q.map α_a^A x₀ = a`. -/
noncomputable def alphaMor {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {A : C} (a : Q.obj A) : A₀ ⟶ A :=
  (h1Q A a).choose

/-- Specification of `alphaMor`: `Q.map (alphaMor h1Q a) x₀ = a`. -/
@[simp, grind =] theorem alphaMor_apply {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {A : C} (a : Q.obj A) :
    Q.map (alphaMor h1Q a) x₀ = a :=
  (h1Q A a).choose_spec.1

/-- Uniqueness of `alphaMor`: any `α : A₀ ⟶ A` with `Q.map α x₀ = a` equals `alphaMor h1Q a`. -/
theorem alphaMor_unique {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {A : C} {a : Q.obj A} {α : A₀ ⟶ A}
    (hα : Q.map α x₀ = a) : α = alphaMor h1Q a :=
  (h1Q A a).choose_spec.2 α hα

/-- Functoriality of `alphaMor`: `alphaMor h1Q a ≫ μ = alphaMor h1Q (Q.map μ a)`. -/
theorem alphaMor_comp {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {A B : C} (a : Q.obj A) (μ : A ⟶ B) :
    alphaMor h1Q a ≫ μ = alphaMor h1Q (Q.map μ a) :=
  alphaMor_unique h1Q (by simp only [Functor.map_comp, types_comp_apply, alphaMor_apply])

/-- Evaluating `alphaMor` at `x₀` yields `𝟙 A₀`. -/
@[simp] theorem alphaMor_base {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) : alphaMor h1Q x₀ = 𝟙 A₀ :=
  (alphaMor_unique h1Q (by simp)).symm

/-- Pointwise separation on `A₀`: two morphisms `f g : A ⟶ B` coincide if `alphaMor h1Q a ≫ f =
alphaMor h1Q a ≫ g` for all `a : Q.obj A`. -/
theorem hom_eq_of_alphaMor_comp_eq {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {A B : C} {f g : A ⟶ B}
    (h : ∀ a : Q.obj A, alphaMor h1Q a ≫ f = alphaMor h1Q a ≫ g) : f = g := by
  apply Q.map_injective
  refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
  have ha := congr_arg Q.map (h a)
  have hfa := ConcreteCategory.congr_hom ha x₀
  simpa only [Functor.map_comp, types_comp_apply, alphaMor_apply] using hfa

/-- An automorphism `Φ : IsoCat C C` is *potentially inner* with respect to `Q : C ⥤ Type w` if
there exists a family of bijections `s_A : Q.obj A ≃ Q.obj (Φ.functor.obj A)` making
`Q.map (Φ.functor.map μ) ∘ s_A = s_B ∘ Q.map μ` commute for every `μ : A ⟶ B`. -/
def IsPotentiallyInner (Q : C ⥤ Type w) (Φ : IsoCat C C) : Prop :=
  ∃ s : ∀ A : C, Q.obj A ≃ Q.obj (Φ.functor.obj A),
    ∀ ⦃A B : C⦄ (μ : A ⟶ B) (a : Q.obj A),
      Q.map (Φ.functor.map μ) (s A a) = s B (Q.map μ a)

/-- Definitional equality for `IsPotentiallyInner`. -/
theorem isPotentiallyInner_def (Q : C ⥤ Type w) (Φ : IsoCat C C) :
    IsPotentiallyInner Q Φ =
      (∃ s : ∀ A : C, Q.obj A ≃ Q.obj (Φ.functor.obj A),
        ∀ ⦃A B : C⦄ (μ : A ⟶ B) (a : Q.obj A),
          Q.map (Φ.functor.map μ) (s A a) = s B (Q.map μ a)) := rfl

private theorem isoCat_functor_inverse_obj (Φ : IsoCat C C) (A : C) :
    Φ.functor.obj (Φ.inverse.obj A) = A :=
  Functor.congr_obj Φ.counit_eq A

private theorem isoCat_inverse_functor_obj (Φ : IsoCat C C) (A : C) :
    Φ.inverse.obj (Φ.functor.obj A) = A :=
  (Functor.congr_obj Φ.unit_eq A).symm

private theorem isoCat_functor_map_inverse_map (Φ : IsoCat C C) {A B : C} (f : A ⟶ B) :
    Φ.functor.map (Φ.inverse.map f) =
      eqToHom (isoCat_functor_inverse_obj Φ A) ≫ f ≫
        eqToHom (isoCat_functor_inverse_obj Φ B).symm := by
  simpa [isoCat_functor_inverse_obj] using (Functor.congr_hom Φ.counit_eq f)

private theorem isoCat_inverse_map_functor_map (Φ : IsoCat C C) {A B : C} (f : A ⟶ B) :
    Φ.inverse.map (Φ.functor.map f) =
      eqToHom (isoCat_inverse_functor_obj Φ A) ≫ f ≫
        eqToHom (isoCat_inverse_functor_obj Φ B).symm := by
  simpa [isoCat_inverse_functor_obj] using (Functor.congr_hom Φ.unit_eq.symm f)

/-- Fixed choice of base epimorphism `η₀^Φ : Φ⁻¹(A₀) ⟶ A₀` with `Q.map η₀^Φ` surjective, chosen to
be `eqToHom` when `Φ(A₀) = A₀`. -/
noncomputable def mainEpi₀ {Q : C ⥤ Type w} {A₀ : C} (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) : Φ.inverse.obj A₀ ⟶ A₀ := by
  classical
  exact if h : Φ.functor.obj A₀ = A₀ then
    eqToHom (by conv_lhs => rw [← h, isoCat_inverse_functor_obj Φ A₀])
  else
    (h2Q (Φ.inverse.obj A₀)).choose

/-- `Q.map (mainEpi₀ h2Q Φ)` is surjective. -/
theorem mainEpi₀_surjective {Q : C ⥤ Type w} {A₀ : C} (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) : Function.Surjective (Q.map (mainEpi₀ h2Q Φ)) := by
  classical
  dsimp only [mainEpi₀]
  split_ifs with h
  · intro y
    have hinv : Φ.inverse.obj A₀ = A₀ := by
      conv_lhs => rw [← h, isoCat_inverse_functor_obj Φ A₀]
    refine ⟨Q.map (eqToHom hinv.symm) y, ?_⟩
    simp only [← types_comp_apply (Q.map _), ← Q.map_comp, eqToHom_trans, eqToHom_refl,
      Q.map_id, types_id_apply]
  · exact (h2Q (Φ.inverse.obj A₀)).choose_spec

/-- `mainEpi₀` is an epimorphism when `Q` is faithful. -/
theorem epi_mainEpi₀ {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) : Epi (mainEpi₀ h2Q Φ) :=
  epi_of_surjective (mainEpi₀_surjective h2Q Φ)

/-- The main epimorphism `η^Φ : A₀ ⟶ Φ(A₀)`, obtained by applying `Φ.functor` to `mainEpi₀ h2Q Φ`
and transporting along `Φ.functor.obj (Φ.inverse.obj A₀) = A₀`. -/
noncomputable def mainEpi {Q : C ⥤ Type w} {A₀ : C} (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) : A₀ ⟶ Φ.functor.obj A₀ :=
  eqToHom (Functor.congr_obj Φ.counit_eq A₀).symm ≫ Φ.functor.map (mainEpi₀ h2Q Φ)

/-- `mainEpi h2Q Φ` is an epimorphism. -/
theorem epi_mainEpi {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) : Epi (mainEpi h2Q Φ) := by
  rw [mainEpi]
  let _ : Epi (mainEpi₀ h2Q Φ) := epi_mainEpi₀ h2Q Φ
  have : Epi (Φ.functor.map (mainEpi₀ h2Q Φ)) := by
    refine ⟨fun {Z} g₁ g₂ hg ↦ Φ.symm.isIso_functor.faithful.map_injective ?_⟩
    have hg' := congr_arg Φ.inverse.map hg
    simp only [Φ.inverse.map_comp, isoCat_inverse_map_functor_map, Category.assoc] at hg'
    have hg'' := (cancel_epi (eqToHom (isoCat_inverse_functor_obj Φ (Φ.inverse.obj A₀)))).mp hg'
    have hg''' := (cancel_epi (mainEpi₀ h2Q Φ)).mp hg''
    exact (cancel_epi (eqToHom (isoCat_inverse_functor_obj Φ A₀).symm)).mp hg'''
  infer_instance

/-- When `Φ.functor.obj A₀ = A₀`, `mainEpi` equals `eqToHom` (in particular, `𝟙 A₀` for
`IsoCat.refl`). -/
theorem mainEpi_of_obj_eq {Q : C ⥤ Type w} {A₀ : C} (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (h : Φ.functor.obj A₀ = A₀) :
    mainEpi h2Q Φ = eqToHom h.symm := by
  classical
  simp only [mainEpi, mainEpi₀, h, ↓reduceDIte, eqToHom_map, eqToHom_trans]

/-- For the identity automorphism `IsoCat.refl C`, `mainEpi` is `𝟙 A₀`. -/
@[simp] theorem mainEpi_refl {Q : C ⥤ Type w} {A₀ : C} (h2Q : HasSurjToBase Q A₀) :
    mainEpi h2Q (IsoCat.refl C) = 𝟙 A₀ := by
  rw [mainEpi_of_obj_eq h2Q (IsoCat.refl C) rfl, eqToHom_refl]

/-- Under `(2Q)` and faithfulness of `Q`, every automorphism `Φ : IsoCat C C` admits an epimorphism
`η : A₀ ⟶ Φ.functor.obj A₀`. -/
theorem exists_epi_to_map {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C}
    (h2Q : HasSurjToBase Q A₀) (Φ : IsoCat C C) :
    ∃ η : A₀ ⟶ Φ.functor.obj A₀, Epi η :=
  ⟨mainEpi h2Q Φ, epi_mainEpi h2Q Φ⟩

/-- Under `(1Q)`, if `η : A₀ ⟶ Φ.functor.obj A₀` is an isomorphism, then `Φ` is potentially
inner. -/
theorem isPotentiallyInner_of_isIso_epi {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C}
    (η : A₀ ⟶ Φ.functor.obj A₀) [IsIso η] : IsPotentiallyInner Q Φ := by
  let fwd (A : C) (a : Q.obj A) : Q.obj (Φ.functor.obj A) :=
    Q.map (η ≫ Φ.functor.map (alphaMor h1Q a)) x₀
  let bwd (A : C) (b : Q.obj (Φ.functor.obj A)) : Q.obj A :=
    Q.map (eqToHom (isoCat_inverse_functor_obj Φ A₀).symm ≫
      Φ.inverse.map (inv η ≫ alphaMor h1Q b) ≫
      eqToHom (isoCat_inverse_functor_obj Φ A)) x₀
  refine ⟨fun A ↦ ⟨fwd A, bwd A, fun a ↦ ?_, fun b ↦ ?_⟩, fun A B μ a ↦ ?_⟩
  · have hmor : eqToHom (isoCat_inverse_functor_obj Φ A₀).symm ≫
        Φ.inverse.map (inv η ≫ alphaMor h1Q (fwd A a)) ≫
        eqToHom (isoCat_inverse_functor_obj Φ A) = alphaMor h1Q a := by
      have hα : alphaMor h1Q (fwd A a) = η ≫ Φ.functor.map (alphaMor h1Q a) :=
        (alphaMor_unique h1Q rfl).symm
      rw [hα, IsIso.inv_hom_id_assoc, isoCat_inverse_map_functor_map]
      simp
    simp only [bwd, hmor, alphaMor_apply]
  · have hmor : η ≫ Φ.functor.map (alphaMor h1Q (bwd A b)) = alphaMor h1Q b := by
      have hα : alphaMor h1Q (bwd A b) = eqToHom (isoCat_inverse_functor_obj Φ A₀).symm ≫
          Φ.inverse.map (inv η ≫ alphaMor h1Q b) ≫
          eqToHom (isoCat_inverse_functor_obj Φ A) := (alphaMor_unique h1Q rfl).symm
      rw [hα, Φ.functor.map_comp, Φ.functor.map_comp, isoCat_functor_map_inverse_map]
      simp [eqToHom_map]
    simp only [fwd, hmor, alphaMor_apply]
  · dsimp only [Equiv.coe_fn_mk]
    simp only [fwd]
    have hcomp : η ≫ Φ.functor.map (alphaMor h1Q a) ≫ Φ.functor.map μ =
        η ≫ Φ.functor.map (alphaMor h1Q (Q.map μ a)) := by
      rw [← Φ.functor.map_comp, alphaMor_comp]
    have hq := congr_arg (fun f ↦ Q.map f x₀) hcomp
    simpa only [Functor.map_comp, types_comp_apply, Category.assoc] using hq

/-- Under `(1Q)` and `(2Q)` with faithful `Q`, there exists an epimorphism `η : A₀ ⟶ Φ(A₀)`, and if
`η` is an isomorphism then `Φ` is potentially inner. -/
theorem exists_epi_and_isPotentiallyInner {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) :
    ∃ η : A₀ ⟶ Φ.functor.obj A₀, Epi η ∧ (IsIso η → IsPotentiallyInner Q Φ) :=
  ⟨mainEpi h2Q Φ, epi_mainEpi h2Q Φ, fun _ ↦ isPotentiallyInner_of_isIso_epi h1Q (mainEpi h2Q Φ)⟩

/-- A function `s : Q.obj A → Q.obj B` is a *`C`-bijection* if `s` is injective and satisfies the
epimorphism cancellation property with respect to all `C`-morphisms `α₁ α₂ : B ⟶ D`. -/
def IsCBijection (Q : C ⥤ Type w) {A B : C} (s : Q.obj A → Q.obj B) : Prop :=
  Function.Injective s ∧
    ∀ ⦃D : C⦄ (α₁ α₂ : B ⟶ D), Q.map α₁ ∘ s = Q.map α₂ ∘ s → α₁ = α₂

/-- Definitional equality for `IsCBijection`. -/
theorem isCBijection_def (Q : C ⥤ Type w) {A B : C} (s : Q.obj A → Q.obj B) :
    IsCBijection Q s = (Function.Injective s ∧
      ∀ ⦃D : C⦄ (α₁ α₂ : B ⟶ D), Q.map α₁ ∘ s = Q.map α₂ ∘ s → α₁ = α₂) := rfl

/-- Unfolding characterization of `IsCBijection`. -/
@[simp, grind =] theorem isCBijection_iff (Q : C ⥤ Type w) {A B : C} (s : Q.obj A → Q.obj B) :
    IsCBijection Q s ↔ Function.Injective s ∧
      ∀ ⦃D : C⦄ (α₁ α₂ : B ⟶ D), Q.map α₁ ∘ s = Q.map α₂ ∘ s → α₁ = α₂ := Iff.rfl

/-- Every bijection `Q.obj A → Q.obj B` is a `C`-bijection when `Q` is faithful. -/
theorem isCBijection_of_bijective {Q : C ⥤ Type w} [Q.Faithful] {A B : C}
    {s : Q.obj A → Q.obj B} (hs : Function.Bijective s) : IsCBijection Q s :=
  ⟨hs.1, fun _ _ _ h ↦ Q.map_injective (ConcreteCategory.hom_ext _ _ fun b ↦ by
    obtain ⟨a, rfl⟩ := hs.2 b
    exact congr_fun h a)⟩

/-- If a morphism `σ : A ⟶ B` has `Q.map σ` a `C`-bijection (and `Q` is faithful), then `σ` is a
bimorphism (both a monomorphism and an epimorphism). -/
theorem mono_epi_of_isCBijection {Q : C ⥤ Type w} [Q.Faithful] {A B : C} {σ : A ⟶ B}
    (hσ : IsCBijection Q (Q.map σ)) : Mono σ ∧ Epi σ := by
  refine ⟨⟨fun {Z} g₁ g₂ hg ↦ Q.map_injective ?_⟩,
    ⟨fun {D} α₁ α₂ hα ↦ hσ.2 α₁ α₂ (funext fun a ↦ ?_)⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ hσ.1 ?_
    have hg' := ConcreteCategory.congr_hom (congr_arg Q.map hg) z
    simpa only [Functor.map_comp, types_comp_apply] using hg'
  · have hα' := ConcreteCategory.congr_hom (congr_arg Q.map hα) a
    simpa only [Functor.map_comp, types_comp_apply, Function.comp_apply] using hα'

/-- An automorphism `Φ : IsoCat C C` is *potentially quasi-inner* if there is a family of
`C`-bijections `s_A : Q.obj A → Q.obj (Φ.functor.obj A)` such that
`Q.map (Φ.functor.map μ) ∘ s_A = s_B ∘ Q.map μ` for every `μ : A ⟶ B`. -/
def IsPotentiallyQuasiInner (Q : C ⥤ Type w) (Φ : IsoCat C C) : Prop :=
  ∃ s : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A),
    (∀ A : C, IsCBijection Q (s A)) ∧
      ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ s A = s B ∘ Q.map μ

/-- Definitional equality for `IsPotentiallyQuasiInner`. -/
theorem isPotentiallyQuasiInner_def (Q : C ⥤ Type w) (Φ : IsoCat C C) :
    IsPotentiallyQuasiInner Q Φ =
      (∃ s : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A),
        (∀ A : C, IsCBijection Q (s A)) ∧
          ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ s A = s B ∘ Q.map μ) := rfl

/-- If a `C`-bijective family `s` determines `Φ` and `s B ∘ Q.map μ = Q.map ν ∘ s A` for some
`ν : Φ(A) ⟶ Φ(B)`, then `ν = Φ.functor.map μ`. -/
theorem eq_map_of_potentiallyQuasiInner {Q : C ⥤ Type w} {Φ : IsoCat C C}
    {s : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (hs : ∀ A : C, IsCBijection Q (s A))
    (hnat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ s A = s B ∘ Q.map μ)
    {A B : C} (μ : A ⟶ B) (ν : Φ.functor.obj A ⟶ Φ.functor.obj B)
    (hν : s B ∘ Q.map μ = Q.map ν ∘ s A) : ν = Φ.functor.map μ :=
  (hs A).2 ν (Φ.functor.map μ) (hν.symm.trans (hnat μ).symm)

/-- Main function associated to an arbitrary morphism `η : A₀ ⟶ Φ.functor.obj A₀` under `(1Q)`:
`a ↦ Q.map (η ≫ Φ.functor.map (alphaMor h1Q a)) x₀`. -/
noncomputable def mainFuncOf {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (η : A₀ ⟶ Φ.functor.obj A₀)
    (A : C) (a : Q.obj A) : Q.obj (Φ.functor.obj A) :=
  Q.map (η ≫ Φ.functor.map (alphaMor h1Q a)) x₀

/-- Definitional equality for `mainFuncOf`. -/
theorem mainFuncOf_def {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (η : A₀ ⟶ Φ.functor.obj A₀)
    (A : C) (a : Q.obj A) :
    mainFuncOf h1Q η A a = Q.map (η ≫ Φ.functor.map (alphaMor h1Q a)) x₀ := rfl

/-- When `Φ = IsoCat.refl C` and `η = 𝟙 A₀`, `mainFuncOf` is the identity map. -/
@[simp] theorem mainFuncOf_refl {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (A : C) (a : Q.obj A) :
    mainFuncOf h1Q (Φ := IsoCat.refl C) (𝟙 A₀) A a = a := by
  simp [mainFuncOf]

/-- Each component `mainFuncOf h1Q η A` is a `C`-bijection whenever `η` is an epimorphism. -/
theorem isCBijection_mainFuncOf {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (η : A₀ ⟶ Φ.functor.obj A₀) [Epi η]
    (A : C) : IsCBijection Q (mainFuncOf h1Q η A) := by
  refine ⟨fun u v huv ↦ ?_, fun D γ δ h ↦ ?_⟩
  · have hα : η ≫ Φ.functor.map (alphaMor h1Q u) = η ≫ Φ.functor.map (alphaMor h1Q v) := by
      have hu : η ≫ Φ.functor.map (alphaMor h1Q u) = alphaMor h1Q (mainFuncOf h1Q η A u) :=
        alphaMor_unique h1Q rfl
      have hv : η ≫ Φ.functor.map (alphaMor h1Q v) = alphaMor h1Q (mainFuncOf h1Q η A v) :=
        alphaMor_unique h1Q rfl
      rw [hu, hv, huv]
    have hΦ : Φ.functor.map (alphaMor h1Q u) = Φ.functor.map (alphaMor h1Q v) :=
      (cancel_epi η).mp hα
    have hαuv : alphaMor h1Q u = alphaMor h1Q v := Φ.isIso_functor.faithful.map_injective hΦ
    rw [← alphaMor_apply h1Q u, ← alphaMor_apply h1Q v, hαuv]
  · have heq : eqToHom (isoCat_inverse_functor_obj Φ A).symm ≫ Φ.inverse.map γ =
        eqToHom (isoCat_inverse_functor_obj Φ A).symm ≫ Φ.inverse.map δ := by
      apply hom_eq_of_alphaMor_comp_eq h1Q
      intro a
      apply Φ.isIso_functor.faithful.map_injective
      have ha := congr_fun h a
      simp only [Function.comp_apply, mainFuncOf, ← types_comp_apply (Q.map _), ← Q.map_comp] at ha
      have hα := (alphaMor_unique h1Q ha).trans (alphaMor_unique h1Q rfl).symm
      rw [Category.assoc, Category.assoc] at hα
      have hcancel := (cancel_epi η).mp hα
      have hm (μ : Φ.functor.obj A ⟶ D) :
          Φ.functor.map (alphaMor h1Q a ≫ eqToHom (isoCat_inverse_functor_obj Φ A).symm ≫
            Φ.inverse.map μ) =
          Φ.functor.map (alphaMor h1Q a) ≫ μ ≫
            eqToHom (isoCat_functor_inverse_obj Φ D).symm := by
        simp only [Φ.functor.map_comp, eqToHom_map, isoCat_functor_map_inverse_map]
        have h1 : eqToHom (congrArg Φ.functor.obj (isoCat_inverse_functor_obj Φ A).symm) ≫
            eqToHom (isoCat_functor_inverse_obj Φ (Φ.functor.obj A)) = 𝟙 _ := by simp
        rw [← Category.assoc (eqToHom _), h1, Category.id_comp]
      rw [hm γ, hm δ, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ eqToHom (isoCat_functor_inverse_obj Φ D).symm) hcancel
    have hc := (cancel_epi (eqToHom (isoCat_inverse_functor_obj Φ A).symm)).mp heq
    exact Φ.symm.isIso_functor.faithful.map_injective hc

/-- Naturality of `mainFuncOf`: `Q.map (Φ.functor.map μ) ∘ mainFuncOf h1Q η A =
mainFuncOf h1Q η B ∘ Q.map μ`. -/
theorem mainFuncOf_naturality {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (η : A₀ ⟶ Φ.functor.obj A₀)
    {A B : C} (μ : A ⟶ B) :
    Q.map (Φ.functor.map μ) ∘ mainFuncOf h1Q η A = mainFuncOf h1Q η B ∘ Q.map μ := by
  funext a
  simp only [Function.comp_apply, mainFuncOf]
  rw [← types_comp_apply (Q.map (η ≫ _)) (Q.map (Φ.functor.map μ)), ← Q.map_comp,
    Category.assoc, ← Φ.functor.map_comp, alphaMor_comp]

/-- When `η : A₀ ⟶ Φ.functor.obj A₀` is an isomorphism, `mainFuncOf h1Q η A` is a bijection
`Q.obj A ≃ Q.obj (Φ.functor.obj A)`. -/
theorem mainFuncOf_bijective_of_isIso {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (η : A₀ ⟶ Φ.functor.obj A₀) [IsIso η]
    (A : C) : Function.Bijective (mainFuncOf h1Q η A) := by
  let bwd (b : Q.obj (Φ.functor.obj A)) : Q.obj A :=
    Q.map (eqToHom (isoCat_inverse_functor_obj Φ A₀).symm ≫
      Φ.inverse.map (inv η ≫ alphaMor h1Q b) ≫
      eqToHom (isoCat_inverse_functor_obj Φ A)) x₀
  refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun a ↦ ?_, fun b ↦ ?_⟩
  · have hmor : eqToHom (isoCat_inverse_functor_obj Φ A₀).symm ≫
        Φ.inverse.map (inv η ≫ alphaMor h1Q (mainFuncOf h1Q η A a)) ≫
        eqToHom (isoCat_inverse_functor_obj Φ A) = alphaMor h1Q a := by
      have hα : alphaMor h1Q (mainFuncOf h1Q η A a) = η ≫ Φ.functor.map (alphaMor h1Q a) :=
        (alphaMor_unique h1Q rfl).symm
      rw [hα, IsIso.inv_hom_id_assoc, isoCat_inverse_map_functor_map]
      simp
    simp only [bwd, hmor, alphaMor_apply]
  · have hmor : η ≫ Φ.functor.map (alphaMor h1Q (bwd b)) = alphaMor h1Q b := by
      have hα : alphaMor h1Q (bwd b) = eqToHom (isoCat_inverse_functor_obj Φ A₀).symm ≫
          Φ.inverse.map (inv η ≫ alphaMor h1Q b) ≫
          eqToHom (isoCat_inverse_functor_obj Φ A) := (alphaMor_unique h1Q rfl).symm
      rw [hα, Φ.functor.map_comp, Φ.functor.map_comp, isoCat_functor_map_inverse_map]
      simp [eqToHom_map]
    simp only [mainFuncOf, hmor, alphaMor_apply]

/-- The *main function* `s_A^Φ : Q.obj A → Q.obj (Φ(A))` associated to an automorphism
`Φ : IsoCat C C` under `(1Q)` and `(2Q)`. -/
noncomputable def mainFunc {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (A : C) (a : Q.obj A) : Q.obj (Φ.functor.obj A) :=
  mainFuncOf h1Q (mainEpi h2Q Φ) A a

/-- Definitional equality for `mainFunc`. -/
theorem mainFunc_def {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (A : C) (a : Q.obj A) :
    mainFunc h1Q h2Q Φ A a = Q.map (mainEpi h2Q Φ ≫ Φ.functor.map (alphaMor h1Q a)) x₀ := rfl

/-- `mainFunc` coincides with `mainFuncOf` at `mainEpi`. -/
theorem mainFunc_eq_mainFuncOf {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀) (Φ : IsoCat C C) :
    mainFunc h1Q h2Q Φ = mainFuncOf h1Q (mainEpi h2Q Φ) := rfl

/-- For the identity automorphism `IsoCat.refl C`, `mainFunc` is the identity map. -/
@[simp] theorem mainFunc_refl {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀) (A : C) (a : Q.obj A) :
    mainFunc h1Q h2Q (IsoCat.refl C) A a = a := by
  simp [mainFunc]

/-- Each component `mainFunc h1Q h2Q Φ A` is a `C`-bijection. -/
theorem isCBijection_mainFunc {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (A : C) : IsCBijection Q (mainFunc h1Q h2Q Φ A) :=
  let _ : Epi (mainEpi h2Q Φ) := epi_mainEpi h2Q Φ
  isCBijection_mainFuncOf h1Q (mainEpi h2Q Φ) A

/-- Naturality of `mainFunc`: `Q.map (Φ.functor.map μ) ∘ mainFunc h1Q h2Q Φ A =
mainFunc h1Q h2Q Φ B ∘ Q.map μ`. -/
theorem mainFunc_naturality {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) {A B : C} (μ : A ⟶ B) :
    Q.map (Φ.functor.map μ) ∘ mainFunc h1Q h2Q Φ A = mainFunc h1Q h2Q Φ B ∘ Q.map μ :=
  mainFuncOf_naturality h1Q (mainEpi h2Q Φ) μ

/-- Every automorphism of a category `C` equipped with a faithful functor `Q : C ⥤ Type w`
satisfying `(1Q)` and `(2Q)` is potentially quasi-inner. -/
theorem isPotentiallyQuasiInner_of_conds {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀) (Φ : IsoCat C C) :
    IsPotentiallyQuasiInner Q Φ :=
  ⟨mainFunc h1Q h2Q Φ, isCBijection_mainFunc h1Q h2Q Φ, fun _ _ μ ↦ mainFunc_naturality h1Q h2Q Φ μ⟩

/-- A family `(c_A : Q.obj A → Q.obj A)_{A ∈ Ob C}` of `C`-bijections is a *central function* if
`c_B ∘ Q.map μ = Q.map μ ∘ c_A` for every morphism `μ : A ⟶ B`. -/
def IsCentralFunction (Q : C ⥤ Type w) (c : ∀ A : C, Q.obj A → Q.obj A) : Prop :=
  (∀ A : C, IsCBijection Q (c A)) ∧
    ∀ ⦃A B : C⦄ (μ : A ⟶ B), c B ∘ Q.map μ = Q.map μ ∘ c A

/-- Definitional equality for `IsCentralFunction`. -/
theorem isCentralFunction_def (Q : C ⥤ Type w) (c : ∀ A : C, Q.obj A → Q.obj A) :
    IsCentralFunction Q c =
      ((∀ A : C, IsCBijection Q (c A)) ∧
        ∀ ⦃A B : C⦄ (μ : A ⟶ B), c B ∘ Q.map μ = Q.map μ ∘ c A) := rfl

/-- Unfolding characterization of `IsCentralFunction`. -/
@[simp, grind =] theorem isCentralFunction_iff (Q : C ⥤ Type w)
    (c : ∀ A : C, Q.obj A → Q.obj A) :
    IsCentralFunction Q c ↔
      ((∀ A : C, IsCBijection Q (c A)) ∧
        ∀ ⦃A B : C⦄ (μ : A ⟶ B), c B ∘ Q.map μ = Q.map μ ∘ c A) := Iff.rfl

/-- A family `c_A : Q.obj A → Q.obj A` is a central function if and only if it is a family of
`C`-bijections determining the identity automorphism `IsoCat.refl C`. -/
theorem isCentralFunction_iff_determines_refl (Q : C ⥤ Type w)
    (c : ∀ A : C, Q.obj A → Q.obj A) :
    IsCentralFunction Q c ↔
      (∀ A : C, IsCBijection Q (c A)) ∧
        ∀ ⦃A B : C⦄ (μ : A ⟶ B),
          Q.map ((IsoCat.refl C).functor.map μ) ∘ c A = c B ∘ Q.map μ :=
  and_congr_right' (forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ eq_comm)

private theorem cast_obj_eq_map_eqToHom (Q : C ⥤ Type w) {X Y : C} (heq : X = Y) (z : Q.obj X) :
    cast (congrArg Q.obj heq) z = Q.map (eqToHom heq) z := by
  subst heq; simp

/-- Composing a `C`-bijective family `s` determining `Φ` with an injective natural family `t`
determining `Φ⁻¹` produces a `C`-bijection on `Q.obj A`. -/
theorem isCBijection_comp_inv_nat {Q : C ⥤ Type w} {Φ : IsoCat C C}
    {s : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    {t : ∀ B : C, Q.obj B → Q.obj (Φ.inverse.obj B)}
    (hs : ∀ A : C, IsCBijection Q (s A))
    (ht_inj : ∀ B : C, Function.Injective (t B))
    (ht_nat : ∀ ⦃B₁ B₂ : C⦄ (ν : B₁ ⟶ B₂),
      Q.map (Φ.inverse.map ν) ∘ t B₁ = t B₂ ∘ Q.map ν)
    (A : C) :
    IsCBijection Q (fun a ↦ cast (congrArg Q.obj (Functor.congr_obj Φ.unit_eq A).symm)
      (t (Φ.functor.obj A) (s A a))) := by
  refine ⟨fun u v huv ↦ ?_, fun D α₁ α₂ h ↦ ?_⟩
  · have hc : ∀ {X Y : C} (heq : X = Y) {x y : Q.obj X},
        cast (congrArg Q.obj heq) x = cast (congrArg Q.obj heq) y → x = y := by
      rintro X _ rfl x y hxy; exact hxy
    exact (hs A).1 (ht_inj (Φ.functor.obj A) (hc (isoCat_inverse_functor_obj Φ A) huv))
  · have hstep (α : A ⟶ D) (a : Q.obj A) :
        Q.map α (cast (congrArg Q.obj (Functor.congr_obj Φ.unit_eq A).symm)
          (t (Φ.functor.obj A) (s A a))) =
          cast (congrArg Q.obj (Functor.congr_obj Φ.unit_eq D).symm)
            (t (Φ.functor.obj D)
              (Q.map (Φ.functor.map α) (s A a))) := by
      rw [cast_obj_eq_map_eqToHom Q (isoCat_inverse_functor_obj Φ A),
        cast_obj_eq_map_eqToHom Q (isoCat_inverse_functor_obj Φ D)]
      have h1 := congr_fun (ht_nat (Φ.functor.map α)) (s A a)
      dsimp at h1
      rw [← types_comp_apply (Q.map _) (Q.map α), ← Q.map_comp]
      have hmor : eqToHom (isoCat_inverse_functor_obj Φ A) ≫ α =
          Φ.inverse.map (Φ.functor.map α) ≫ eqToHom (isoCat_inverse_functor_obj Φ D) := by
        rw [isoCat_inverse_map_functor_map]; simp
      rw [hmor, Q.map_comp, types_comp_apply, h1]
    have heq' : Q.map (Φ.functor.map α₁) ∘ s A = Q.map (Φ.functor.map α₂) ∘ s A := by
      funext a
      have ha := congr_fun h a
      simp only [Function.comp_apply] at ha
      rw [hstep α₁ a, hstep α₂ a] at ha
      have hc : ∀ {X Y : C} (heq : X = Y) {x y : Q.obj X},
          cast (congrArg Q.obj heq) x = cast (congrArg Q.obj heq) y → x = y := by
        rintro X _ rfl x y hxy; exact hxy
      exact ht_inj (Φ.functor.obj D) (hc (isoCat_inverse_functor_obj Φ D) ha)
    exact Φ.isIso_functor.faithful.map_injective ((hs A).2 _ _ heq')

/-- Main central function `c_A^{Φ} = s_{Φ(A)}^{Φ⁻¹} ∘ s_A^{Φ}` associated to arbitrary morphisms
`η : A₀ ⟶ Φ.functor.obj A₀` and `ηInv : A₀ ⟶ Φ.inverse.obj A₀`. -/
noncomputable def mainCentralFuncOf {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C}
    (η : A₀ ⟶ Φ.functor.obj A₀) (ηInv : A₀ ⟶ Φ.inverse.obj A₀)
    (A : C) (a : Q.obj A) : Q.obj A :=
  cast (congrArg Q.obj (Functor.congr_obj Φ.unit_eq A).symm)
    (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (mainFuncOf h1Q η A a))

/-- Definitional evaluation of `mainCentralFuncOf` via `Q.map (eqToHom ...)`. -/
theorem mainCentralFuncOf_eq {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C}
    (η : A₀ ⟶ Φ.functor.obj A₀) (ηInv : A₀ ⟶ Φ.inverse.obj A₀)
    (A : C) (a : Q.obj A) :
    mainCentralFuncOf h1Q η ηInv A a =
      Q.map (eqToHom (Functor.congr_obj Φ.unit_eq A).symm)
        (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (mainFuncOf h1Q η A a)) :=
  cast_obj_eq_map_eqToHom Q _ _

/-- `mainCentralFuncOf h1Q η ηInv` is a central function whenever `η` and `ηInv` are
epimorphisms. -/
theorem isCentralFunction_mainCentralFuncOf {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C}
    (η : A₀ ⟶ Φ.functor.obj A₀) (ηInv : A₀ ⟶ Φ.inverse.obj A₀) [Epi η] [Epi ηInv] :
    IsCentralFunction Q (mainCentralFuncOf h1Q η ηInv) := by
  refine ⟨fun A ↦ isCBijection_comp_inv_nat (isCBijection_mainFuncOf h1Q η)
      (fun B ↦ (isCBijection_mainFuncOf h1Q (Φ := Φ.symm) ηInv B).1)
      (fun B₁ B₂ ν ↦ mainFuncOf_naturality h1Q (Φ := Φ.symm) ηInv ν) A, fun A B μ ↦ ?_⟩
  funext a
  simp only [Function.comp_apply, mainCentralFuncOf_eq]
  rw [← types_comp_apply (Q.map _) (Q.map μ), ← Q.map_comp]
  have hmor : eqToHom (isoCat_inverse_functor_obj Φ A) ≫ μ =
      Φ.inverse.map (Φ.functor.map μ) ≫ eqToHom (isoCat_inverse_functor_obj Φ B) := by
    rw [isoCat_inverse_map_functor_map]; simp
  rw [hmor, Q.map_comp, types_comp_apply]
  have hnat₁ := congr_fun (mainFuncOf_naturality h1Q (Φ := Φ.symm) ηInv (Φ.functor.map μ))
    (mainFuncOf h1Q η A a)
  have hnat₂ := congr_fun (mainFuncOf_naturality h1Q η μ) a
  dsimp at hnat₁ hnat₂ ⊢
  rw [hnat₁, hnat₂]

/-- The *main central function* `c_A^Φ = s_{Φ(A)}^{Φ⁻¹} ∘ s_A^Φ` associated to `Φ : IsoCat C C`. -/
noncomputable def mainCentralFunc {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (A : C) (a : Q.obj A) : Q.obj A :=
  mainCentralFuncOf h1Q (mainEpi h2Q Φ) (mainEpi h2Q Φ.symm) A a

/-- Definitional evaluation of `mainCentralFunc` via `Q.map (eqToHom ...)`. -/
theorem mainCentralFunc_eq {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (A : C) (a : Q.obj A) :
    mainCentralFunc h1Q h2Q Φ A a =
      Q.map (eqToHom (Functor.congr_obj Φ.unit_eq A).symm)
        (mainFunc h1Q h2Q Φ.symm (Φ.functor.obj A) (mainFunc h1Q h2Q Φ A a)) :=
  mainCentralFuncOf_eq h1Q (mainEpi h2Q Φ) (mainEpi h2Q Φ.symm) A a

/-- The main central function `mainCentralFunc h1Q h2Q Φ` is indeed a central function. -/
theorem isCentralFunction_mainCentralFunc {Q : C ⥤ Type w} [Q.Faithful] {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀) (Φ : IsoCat C C) :
    IsCentralFunction Q (mainCentralFunc h1Q h2Q Φ) :=
  let _ : Epi (mainEpi h2Q Φ) := epi_mainEpi h2Q Φ
  let _ : Epi (mainEpi h2Q Φ.symm) := epi_mainEpi h2Q Φ.symm
  isCentralFunction_mainCentralFuncOf h1Q (mainEpi h2Q Φ) (mainEpi h2Q Φ.symm)

/-- Sandwiching a family `s` determining `Φ` between two central functions `e` and `d` yields a
family `A ↦ e (Φ.functor.obj A) ∘ s A ∘ d A` that also determines `Φ`. -/
theorem determines_comp_central {Q : C ⥤ Type w} {Φ : IsoCat C C}
    {s : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (hs_bij : ∀ A : C, IsCBijection Q (s A))
    (hs_nat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ s A = s B ∘ Q.map μ)
    {d e : ∀ A : C, Q.obj A → Q.obj A}
    (hd : IsCentralFunction Q d) (he : IsCentralFunction Q e) :
    (∀ A : C, IsCBijection Q (e (Φ.functor.obj A) ∘ s A ∘ d A)) ∧
      ∀ ⦃A B : C⦄ (μ : A ⟶ B),
        Q.map (Φ.functor.map μ) ∘ (e (Φ.functor.obj A) ∘ s A ∘ d A) =
          (e (Φ.functor.obj B) ∘ s B ∘ d B) ∘ Q.map μ := by
  refine ⟨fun A ↦ ⟨((he.1 _).1.comp (hs_bij A).1).comp (hd.1 A).1, fun D α₁ α₂ h ↦ ?_⟩,
    fun A B μ ↦ ?_⟩
  · have h1 (α : Φ.functor.obj A ⟶ D) :
        Q.map α ∘ e (Φ.functor.obj A) ∘ s A ∘ d A =
          e D ∘ Q.map α ∘ s A ∘ d A := by
      funext a
      have he' := congr_fun (he.2 α) (s A (d A a))
      simpa only [Function.comp_apply] using he'.symm
    rw [h1 α₁, h1 α₂] at h
    have h2 : Q.map α₁ ∘ s A ∘ d A = Q.map α₂ ∘ s A ∘ d A := by
      funext a
      exact (he.1 D).1 (congr_fun h a)
    let β (α : Φ.functor.obj A ⟶ D) : A ⟶ Φ.inverse.obj D :=
      eqToHom (isoCat_inverse_functor_obj Φ A).symm ≫ Φ.inverse.map α
    have h3 (α : Φ.functor.obj A ⟶ D) :
        Q.map α ∘ s A ∘ d A =
          Q.map (eqToHom (isoCat_functor_inverse_obj Φ D)) ∘
            s (Φ.inverse.obj D) ∘ Q.map (β α) ∘ d A := by
      funext a
      simp only [Function.comp_apply]
      have hnat := congr_fun (hs_nat (β α)) (d A a)
      dsimp at hnat ⊢
      rw [← hnat, ← types_comp_apply (Q.map _) (Q.map (eqToHom _)), ← Q.map_comp]
      have hmor : Φ.functor.map (β α) ≫ eqToHom (isoCat_functor_inverse_obj Φ D) = α := by
        simp only [β, Φ.functor.map_comp, eqToHom_map, isoCat_functor_map_inverse_map]
        simp
      rw [hmor]
    rw [h3 α₁, h3 α₂] at h2
    have h4 : Q.map (β α₁) ∘ d A = Q.map (β α₂) ∘ d A := by
      funext a
      have ha := congr_fun h2 a
      simp only [Function.comp_apply] at ha
      have ha₁ : Q.map (eqToHom (isoCat_functor_inverse_obj Φ D).symm)
          (Q.map (eqToHom (isoCat_functor_inverse_obj Φ D))
            (s (Φ.inverse.obj D) (Q.map (β α₁) (d A a)))) =
          Q.map (eqToHom (isoCat_functor_inverse_obj Φ D).symm)
          (Q.map (eqToHom (isoCat_functor_inverse_obj Φ D))
            (s (Φ.inverse.obj D) (Q.map (β α₂) (d A a)))) := congrArg _ ha
      simp only [← types_comp_apply (Q.map _) (Q.map _), ← Q.map_comp, eqToHom_trans,
        eqToHom_refl, Q.map_id, types_id_apply] at ha₁
      exact (hs_bij (Φ.inverse.obj D)).1 ha₁
    have hβ : β α₁ = β α₂ := (hd.1 A).2 (β α₁) (β α₂) h4
    have hβ' := congr_arg Φ.functor.map hβ
    have hmor (α : Φ.functor.obj A ⟶ D) :
        Φ.functor.map (β α) ≫ eqToHom (isoCat_functor_inverse_obj Φ D) = α := by
      simp only [β, Φ.functor.map_comp, eqToHom_map, isoCat_functor_map_inverse_map]
      simp
    calc α₁ = Φ.functor.map (β α₁) ≫ eqToHom (isoCat_functor_inverse_obj Φ D) := (hmor α₁).symm
      _ = Φ.functor.map (β α₂) ≫ eqToHom (isoCat_functor_inverse_obj Φ D) := by rw [hβ']
      _ = α₂ := hmor α₂
  · funext a
    simp only [Function.comp_apply]
    have h1 := congr_fun (he.2 (Φ.functor.map μ)) (s A (d A a))
    have h2 := congr_fun (hs_nat μ) (d A a)
    have h3 := congr_fun (hd.2 μ) a
    dsimp at h1 h2 h3 ⊢
    rw [← h1, h2, ← h3]

/-- Given a family `t : ∀ A, Q.obj A → Q.obj (Φ.functor.obj A)` and a morphism
`ηInv : A₀ ⟶ Φ.inverse.obj A₀`, `centralOfDeterminesOf` defines `d_A := s_{Φ(A)}^{Φ⁻¹} ∘ t_A`
transported along `Φ.inverse.obj (Φ.functor.obj A) = A`. -/
noncomputable def centralOfDeterminesOf {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C} (ηInv : A₀ ⟶ Φ.inverse.obj A₀)
    (t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)) (A : C) (a : Q.obj A) : Q.obj A :=
  cast (congrArg Q.obj (Functor.congr_obj Φ.unit_eq A).symm)
    (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (t A a))

/-- `centralOfDeterminesOf` is a central function whenever `t` determines `Φ` and `ηInv` is epi. -/
theorem isCentralFunction_centralOfDeterminesOf {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C}
    (ηInv : A₀ ⟶ Φ.inverse.obj A₀) [Epi ηInv]
    {t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (ht_bij : ∀ A : C, IsCBijection Q (t A))
    (ht_nat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ t A = t B ∘ Q.map μ) :
    IsCentralFunction Q (centralOfDeterminesOf h1Q ηInv t) := by
  refine ⟨fun A ↦ isCBijection_comp_inv_nat ht_bij
      (fun B ↦ (isCBijection_mainFuncOf h1Q (Φ := Φ.symm) ηInv B).1)
      (fun B₁ B₂ ν ↦ mainFuncOf_naturality h1Q (Φ := Φ.symm) ηInv ν) A, fun A B μ ↦ ?_⟩
  funext a
  simp only [Function.comp_apply, centralOfDeterminesOf]
  rw [cast_obj_eq_map_eqToHom Q (isoCat_inverse_functor_obj Φ B),
    cast_obj_eq_map_eqToHom Q (isoCat_inverse_functor_obj Φ A)]
  rw [← types_comp_apply (Q.map _) (Q.map μ), ← Q.map_comp]
  have hmor : eqToHom (isoCat_inverse_functor_obj Φ A) ≫ μ =
      Φ.inverse.map (Φ.functor.map μ) ≫ eqToHom (isoCat_inverse_functor_obj Φ B) := by
    rw [isoCat_inverse_map_functor_map]; simp
  rw [hmor, Q.map_comp, types_comp_apply]
  have hnat₁ := congr_fun (mainFuncOf_naturality h1Q (Φ := Φ.symm) ηInv (Φ.functor.map μ)) (t A a)
  have hnat₂ := congr_fun (ht_nat μ) a
  dsimp at hnat₁ hnat₂ ⊢
  rw [hnat₁, hnat₂]

/-- Factorization of any `C`-bijective family `t` determining `Φ` via `mainFuncOf` and a central
function `d` for arbitrary epimorphisms `η` and `ηInv`. -/
theorem mainCentral_comp_determinesOf {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) {Φ : IsoCat C C}
    (η : A₀ ⟶ Φ.functor.obj A₀) (ηInv : A₀ ⟶ Φ.inverse.obj A₀) [Epi η] [Epi ηInv]
    {t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (ht_bij : ∀ A : C, IsCBijection Q (t A))
    (ht_nat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ t A = t B ∘ Q.map μ) :
    ∃ d : ∀ A : C, Q.obj A → Q.obj A,
      IsCentralFunction Q d ∧
        ∀ A : C, IsCBijection Q (mainCentralFuncOf (Φ := Φ.symm) h1Q ηInv η (Φ.functor.obj A)) ∧
          ∀ a : Q.obj A,
            mainCentralFuncOf (Φ := Φ.symm) h1Q ηInv η (Φ.functor.obj A) (t A a) =
              mainFuncOf h1Q η A (d A a) := by
  refine ⟨centralOfDeterminesOf h1Q ηInv t,
    isCentralFunction_centralOfDeterminesOf h1Q ηInv ht_bij ht_nat, fun A ↦ ?_⟩
  refine ⟨(isCentralFunction_mainCentralFuncOf (Φ := Φ.symm) h1Q ηInv η).1 (Φ.functor.obj A),
    fun a ↦ ?_⟩
  rw [mainCentralFuncOf_eq]
  change Q.map (eqToHom (isoCat_inverse_functor_obj Φ.symm (Φ.functor.obj A)))
      (mainFuncOf h1Q (Φ := Φ.symm.symm) η (Φ.symm.functor.obj (Φ.functor.obj A))
        (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (t A a))) =
    mainFuncOf h1Q η A (cast (congrArg Q.obj (isoCat_inverse_functor_obj Φ A))
      (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (t A a)))
  rw [cast_obj_eq_map_eqToHom Q (isoCat_inverse_functor_obj Φ A)]
  have hnat := congr_fun (mainFuncOf_naturality h1Q η (eqToHom (isoCat_inverse_functor_obj Φ A)))
    (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (t A a))
  dsimp at hnat ⊢
  rw [← hnat]
  have heq : Q.map (Φ.functor.map (eqToHom (isoCat_inverse_functor_obj Φ A)))
      (mainFuncOf h1Q η (Φ.inverse.obj (Φ.functor.obj A))
        (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (t A a))) =
      Q.map (eqToHom (isoCat_inverse_functor_obj Φ.symm (Φ.functor.obj A)))
        (mainFuncOf h1Q (Φ := Φ.symm.symm) η (Φ.inverse.obj (Φ.functor.obj A))
          (mainFuncOf h1Q (Φ := Φ.symm) ηInv (Φ.functor.obj A) (t A a))) := by
    rw [eqToHom_map]
  exact heq.symm

/-- Given a family `t : ∀ A, Q.obj A → Q.obj (Φ.functor.obj A)`, `centralOfDetermines` defines
`d_A := s_{Φ(A)}^{Φ⁻¹} ∘ t_A` transported back to `Q.obj A` along
`Φ.inverse.obj (Φ.functor.obj A) = A`. -/
noncomputable def centralOfDetermines {Q : C ⥤ Type w} {A₀ : C} {x₀ : Q.obj A₀}
    (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    (Φ : IsoCat C C) (t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A))
    (A : C) (a : Q.obj A) : Q.obj A :=
  centralOfDeterminesOf h1Q (mainEpi h2Q Φ.symm) t A a

/-- `centralOfDetermines` is a central function whenever `t` determines `Φ`. -/
theorem isCentralFunction_centralOfDetermines {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    {Φ : IsoCat C C} {t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (ht_bij : ∀ A : C, IsCBijection Q (t A))
    (ht_nat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ t A = t B ∘ Q.map μ) :
    IsCentralFunction Q (centralOfDetermines h1Q h2Q Φ t) :=
  let _ : Epi (mainEpi h2Q Φ.symm) := epi_mainEpi h2Q Φ.symm
  isCentralFunction_centralOfDeterminesOf h1Q (mainEpi h2Q Φ.symm) ht_bij ht_nat

/-- If a `C`-bijective family `t_A : Q.obj A → Q.obj (Φ(A))` determines `Φ`, then there exists a
central function `d` such that `c_{Φ(A)}^{Φ⁻¹} ∘ t_A = s_A^Φ ∘ d_A` for all `A : C`. -/
theorem mainCentral_comp_determines {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    {Φ : IsoCat C C} {t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (ht_bij : ∀ A : C, IsCBijection Q (t A))
    (ht_nat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ t A = t B ∘ Q.map μ) :
    ∃ d : ∀ A : C, Q.obj A → Q.obj A,
      IsCentralFunction Q d ∧
        ∀ A : C, IsCBijection Q (mainCentralFunc h1Q h2Q Φ.symm (Φ.functor.obj A)) ∧
          ∀ a : Q.obj A,
            mainCentralFunc h1Q h2Q Φ.symm (Φ.functor.obj A) (t A a) =
              mainFunc h1Q h2Q Φ A (d A a) :=
  let _ : Epi (mainEpi h2Q Φ) := epi_mainEpi h2Q Φ
  let _ : Epi (mainEpi h2Q Φ.symm) := epi_mainEpi h2Q Φ.symm
  mainCentral_comp_determinesOf h1Q (mainEpi h2Q Φ) (mainEpi h2Q Φ.symm) ht_bij ht_nat

/-- Relational-graph form of the factorization of any `C`-bijective family `t` determining `Φ`:
there exists a central function `d` such that the graph of `t_A` equals the relational composite
`(c_{Φ(A)}^{Φ⁻¹})⁻¹ ∘ s_A^Φ ∘ d_A` for every `A : C`. -/
theorem fnGraph_eq_relComp_mainCentral_inv {Q : C ⥤ Type w} [Q.Faithful]
    {A₀ : C} {x₀ : Q.obj A₀} (h1Q : HasRepFunctor Q A₀ x₀) (h2Q : HasSurjToBase Q A₀)
    {Φ : IsoCat C C} {t : ∀ A : C, Q.obj A → Q.obj (Φ.functor.obj A)}
    (ht_bij : ∀ A : C, IsCBijection Q (t A))
    (ht_nat : ∀ ⦃A B : C⦄ (μ : A ⟶ B), Q.map (Φ.functor.map μ) ∘ t A = t B ∘ Q.map μ) :
    ∃ d : ∀ A : C, Q.obj A → Q.obj A,
      IsCentralFunction Q d ∧
        ∀ A : C,
          fnGraph (t A) =
            relComp (relInv (fnGraph (mainCentralFunc h1Q h2Q Φ.symm (Φ.functor.obj A))))
              (fnGraph (mainFunc h1Q h2Q Φ A ∘ d A)) := by
  obtain ⟨d, hd, hfac⟩ := mainCentral_comp_determines h1Q h2Q ht_bij ht_nat
  refine ⟨d, hd, fun A ↦ ?_⟩
  ext ⟨a, y⟩
  simp only [mem_fnGraph, mem_relComp, mem_relInv, Function.comp_apply]
  constructor
  · rintro rfl
    exact ⟨mainFunc h1Q h2Q Φ A (d A a), rfl, (hfac A).2 a⟩
  · rintro ⟨z, rfl, hy⟩
    exact (hfac A).1.1 (((hfac A).2 a).trans hy.symm)

end PotQuasi

end Papers.arxiv_2102_03181

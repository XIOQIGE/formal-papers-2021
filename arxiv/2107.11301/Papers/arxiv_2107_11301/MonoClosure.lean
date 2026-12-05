module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo Ochs, "Each closure operator induces
a topology and vice-versa ("version for children")", arXiv:2107.11301v1,
https://arxiv.org/abs/2107.11301. Original paper copyright (c) 2021 Eduardo Ochs, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
public import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# Morphism-Level Closure Operators (`MC1`–`MC5`), Restrictions, and Dense/Closed Factorizations

This module formalizes the inclusion-free morphism-level infrastructure underlying Section 3 of
Eduardo Ochs, *Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`):

1. **Morphism-level equivalence, containment, arrow isomorphisms, and intersection pullbacks**:
   `MonoEquiv` (`≡`), `MonoLe` (`⊆`), `ArrowIso`, and `interPullbackObj` / `interPullbackFst` /
   `interPullbackSnd` / `interPullbackHom`, with `Subobject.mk` bridges, symmetry, and absorption.
2. **Mono-level universal closure operators**: `MonoClosureOperator` satisfying axioms MC1–MC5 up
   to `MonoEquiv` and `MonoLe`, congruence deduced from MC3, `MonoClosureOperator.Equiv`, and
   mutual-inverse correspondence with `Subobject.UniversalSubobjectClosure`.
3. **Explicit restriction derivation and dense/closed factorizations**: deduction steps showing
   `(m : C ↣ D) ≡ (d⁻¹(m ≫ d) : d⁻¹(C) ↣ D)` and
   `cl.clHom m ≡ interPullbackFst d (cl.clHom (m ≫ d))`, `IsDenseMono`, `IsClosedMono`, isomorphism
   of dense closed monomorphisms, and the dense–closed factorization `d = cl.toCl d ≫ cl.clHom d`.

## Main declarations

- `Papers.arxiv_2107_11301.MonoEquiv`,
  `Papers.arxiv_2107_11301.MonoLe`,
  `Papers.arxiv_2107_11301.ArrowIso`,
  `Papers.arxiv_2107_11301.subobject_mk_eq_mk_iff_monoEquiv`,
  `Papers.arxiv_2107_11301.subobject_mk_le_mk_iff_monoLe`
- `Papers.arxiv_2107_11301.interPullbackObj`,
  `Papers.arxiv_2107_11301.interPullbackFst`,
  `Papers.arxiv_2107_11301.interPullbackSnd`,
  `Papers.arxiv_2107_11301.interPullbackHom`,
  `Papers.arxiv_2107_11301.monoEquiv_interPullbackHom_comm`,
  `Papers.arxiv_2107_11301.monoEquiv_interPullbackHom_of_monoLe`,
  `Papers.arxiv_2107_11301.monoEquiv_interPullbackHom_id_right`,
  `Papers.arxiv_2107_11301.monoEquiv_interPullbackHom_id_left`
- `Papers.arxiv_2107_11301.MonoClosureOperator`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.Equiv`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.toUniversalSubobjectClosure`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.ofUniversalSubobjectClosure`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.clHom_monoEquiv_interPullbackFst`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.IsDenseMono`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.IsClosedMono`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.isIso_of_isDenseMono_of_isClosedMono`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.isClosedMono_clHom`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.isDenseMono_toCl`

## Source correspondence

- `2020clops-and-tops.tex` (`\label{without-inclusions}`, §3,
  lines 2317–2535, and inclusion-free §2.3–§2.4 translations):
  - `\diag{intersection-pullback}` & `\diag{how-to-interpret-the-isos}` (lines 487–560, 2359–2526):
    `MonoEquiv`, `MonoLe`, `ArrowIso`, `MonoEquiv.arrowIso`, `interPullbackObj`, `interPullbackFst`,
    `interPullbackSnd`, `interPullbackHom`, `isPullback_interPullback`,
    `monoEquiv_interPullbackHom_comm`, `monoEquiv_interPullbackHom_of_monoLe`,
    `monoEquiv_interPullbackHom_id_right`, `monoEquiv_interPullbackHom_id_left`.
  - `\label{clops}` (C1–C5 via §3, lines 1085–1194, 2529–2531): `MonoClosureOperator`,
    `MonoClosureOperator.le_clHom`, `MonoClosureOperator.clHom_congr`, `MonoClosureOperator.Equiv`,
    `MonoClosureOperator.toUniversalSubobjectClosure`,
    `MonoClosureOperator.ofUniversalSubobjectClosure`,
    `MonoClosureOperator.toUniversalSubobjectClosure_ofUniversalSubobjectClosure`,
    `MonoClosureOperator.equiv_ofUniversalSubobjectClosure_toUniversalSubobjectClosure`.
  - `\label{thm:restr-clop-1}`, `\label{thm:restr-clop-2}`, `\ded{without-incs-2}`, &
    `\diag{after-translation-1}` (lines 1607–1702, 2320–2498):
    `monoEquiv_pullback_fst_comp_interPullbackHom_id_left`, `monoEquiv_pullback_fst_comp`,
    `MonoClosureOperator.clHom_monoEquiv_clHom_pullback_fst`,
    `MonoClosureOperator.clHom_monoEquiv_interPullbackFst_comp`,
    `MonoClosureOperator.clHom_monoEquiv_interPullbackFst`,
    `MonoClosureOperator.clObjIsoInterPullbackObj`,
    `MonoClosureOperator.subobject_mk_clHom_eq_pullback`.
  - `\label{thm:dense-and-closed-1}` & `\label{thm:dense-and-closed-2}` (lines 1710–1820):
    `MonoClosureOperator.IsDenseMono`, `MonoClosureOperator.IsClosedMono`,
    `MonoClosureOperator.monoEquiv_id_of_isDenseMono_of_isClosedMono`,
    `MonoClosureOperator.isIso_of_isDenseMono_of_isClosedMono`,
    `MonoClosureOperator.isClosedMono_clHom`, `MonoClosureOperator.isDenseMono_toCl`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory Category Limits

universe v u

/-! ### 1. Morphism-Level Equivalence, Containment, and Diagram Arrow Isomorphisms -/

section MonoEquivAndArrowIso
variable {E : Type u} [Category.{v} E]

/-- Morphism-level equivalence (`f ≡ g`) of morphisms sharing a common codomain `C`, witnessed by
a domain isomorphism `e : A ≅ B` satisfying `e.hom ≫ g = f`. -/
def MonoEquiv {A B C : E} (f : A ⟶ C) (g : B ⟶ C) : Prop := ∃ e : A ≅ B, e.hom ≫ g = f

theorem monoEquiv_def {A B C : E} (f : A ⟶ C) (g : B ⟶ C) :
    MonoEquiv f g = (∃ e : A ≅ B, e.hom ≫ g = f) := rfl

theorem monoEquiv_iff {A B C : E} {f : A ⟶ C} {g : B ⟶ C} :
    MonoEquiv f g ↔ ∃ e : A ≅ B, e.hom ≫ g = f := Iff.rfl

@[simp]
theorem MonoEquiv.refl {A C : E} (f : A ⟶ C) : MonoEquiv f f := ⟨Iso.refl A, Category.id_comp f⟩

theorem MonoEquiv.symm {A B C : E} {f : A ⟶ C} {g : B ⟶ C} (h : MonoEquiv f g) :
    MonoEquiv g f := by obtain ⟨e, he⟩ := h; exact ⟨e.symm, (Iso.inv_comp_eq e).mpr he.symm⟩

theorem monoEquiv_comm {A B C : E} {f : A ⟶ C} {g : B ⟶ C} : MonoEquiv f g ↔ MonoEquiv g f :=
  ⟨MonoEquiv.symm, MonoEquiv.symm⟩

theorem MonoEquiv.trans {A₁ A₂ A₃ C : E} {f₁ : A₁ ⟶ C} {f₂ : A₂ ⟶ C} {f₃ : A₃ ⟶ C}
    (h₁₂ : MonoEquiv f₁ f₂) (h₂₃ : MonoEquiv f₂ f₃) : MonoEquiv f₁ f₃ := by
  obtain ⟨e₁₂, he₁₂⟩ := h₁₂; obtain ⟨e₂₃, he₂₃⟩ := h₂₃
  exact ⟨e₁₂.trans e₂₃, by rw [Iso.trans_hom, Category.assoc, he₂₃, he₁₂]⟩

/-- `MonoEquiv` preserves monicity in both directions. -/
theorem MonoEquiv.mono_iff {A B C : E} {f : A ⟶ C} {g : B ⟶ C} (h : MonoEquiv f g) :
    Mono f ↔ Mono g := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun _ ↦ ((Iso.inv_comp_eq e).mpr he.symm) ▸ mono_comp e.inv f,
    fun _ ↦ he ▸ mono_comp e.hom g⟩

/-- A morphism `f : A ⟶ B` satisfies `MonoEquiv f (𝟙 B)` if and only if `IsIso f`. -/
theorem monoEquiv_id_iff_isIso {A B : E} (f : A ⟶ B) : MonoEquiv f (𝟙 B) ↔ IsIso f :=
  ⟨fun ⟨e, he⟩ ↦ (Category.comp_id e.hom ▸ he) ▸ e.isIso_hom,
    fun _ ↦ ⟨asIso f, Category.comp_id f⟩⟩

/-- Morphism-level monic containment (`f ⊆ g`) of morphisms into a common codomain `C`, witnessed
by a monomorphism `m : A ⟶ B` satisfying `m ≫ g = f`. -/
def MonoLe {A B C : E} (f : A ⟶ C) (g : B ⟶ C) : Prop := ∃ m : A ⟶ B, Mono m ∧ m ≫ g = f

theorem monoLe_def {A B C : E} (f : A ⟶ C) (g : B ⟶ C) :
    MonoLe f g = (∃ m : A ⟶ B, Mono m ∧ m ≫ g = f) := rfl

theorem monoLe_iff {A B C : E} {f : A ⟶ C} {g : B ⟶ C} :
    MonoLe f g ↔ ∃ m : A ⟶ B, Mono m ∧ m ≫ g = f := Iff.rfl

/-- For monic `f`, `MonoLe f g` reduces to `∃ m : A ⟶ B, m ≫ g = f`. -/
theorem monoLe_iff_exists_comp {A B C : E} (f : A ⟶ C) [Mono f] (g : B ⟶ C) :
    MonoLe f g ↔ ∃ m : A ⟶ B, m ≫ g = f :=
  ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, mono_of_mono_fac hm, hm⟩⟩

theorem MonoLe.of_comp {A B C : E} {f : A ⟶ C} [Mono f] {g : B ⟶ C}
    (m : A ⟶ B) (hm : m ≫ g = f) : MonoLe f g := ⟨m, mono_of_mono_fac hm, hm⟩

@[simp]
theorem MonoLe.refl {A C : E} (f : A ⟶ C) : MonoLe f f := ⟨𝟙 A, inferInstance, Category.id_comp f⟩

theorem MonoLe.trans {A₁ A₂ A₃ C : E} {f₁ : A₁ ⟶ C} {f₂ : A₂ ⟶ C} {f₃ : A₃ ⟶ C}
    (h₁₂ : MonoLe f₁ f₂) (h₂₃ : MonoLe f₂ f₃) : MonoLe f₁ f₃ := by
  obtain ⟨m₁₂, hm₁₂, hc₁₂⟩ := h₁₂; obtain ⟨m₂₃, hm₂₃, hc₂₃⟩ := h₂₃
  have := hm₁₂; have := hm₂₃
  exact ⟨m₁₂ ≫ m₂₃, mono_comp m₁₂ m₂₃, by rw [Category.assoc, hc₂₃, hc₁₂]⟩

theorem MonoEquiv.monoLe {A B C : E} {f : A ⟶ C} {g : B ⟶ C} (h : MonoEquiv f g) : MonoLe f g := by
  obtain ⟨e, he⟩ := h; exact ⟨e.hom, inferInstance, he⟩

/-- Every monomorphism `m : C ⟶ D` is contained in `𝟙 D : D ⟶ D`. -/
theorem monoLe_id {C D : E} (m : C ⟶ D) [Mono m] : MonoLe m (𝟙 D) :=
  ⟨m, inferInstance, Category.comp_id m⟩

/-- Antisymmetry of `MonoLe` up to `MonoEquiv` for monomorphisms. -/
theorem MonoEquiv.of_monoLe_of_monoLe {A B C : E} {f : A ⟶ C} {g : B ⟶ C} [Mono f] [Mono g]
    (hfg : MonoLe f g) (hgf : MonoLe g f) : MonoEquiv f g := by
  obtain ⟨m₁, _, hm₁⟩ := hfg; obtain ⟨m₂, _, hm₂⟩ := hgf
  refine ⟨{ hom := m₁, inv := m₂, hom_inv_id := ?_, inv_hom_id := ?_ }, hm₁⟩
  · exact (cancel_mono f).mp (by rw [Category.assoc, hm₂, hm₁, Category.id_comp])
  · exact (cancel_mono g).mp (by rw [Category.assoc, hm₁, hm₂, Category.id_comp])

theorem MonoEquiv.monoLe_congr {A₁ A₂ B₁ B₂ C : E} {f₁ : A₁ ⟶ C} {f₂ : A₂ ⟶ C}
    {g₁ : B₁ ⟶ C} {g₂ : B₂ ⟶ C} (hf : MonoEquiv f₁ f₂) (hg : MonoEquiv g₁ g₂) :
    MonoLe f₁ g₁ ↔ MonoLe f₂ g₂ :=
  ⟨fun h ↦ hf.symm.monoLe.trans (h.trans hg.monoLe),
    fun h ↦ hf.monoLe.trans (h.trans hg.symm.monoLe)⟩

/-- `Subobject.mk f = Subobject.mk g` iff `MonoEquiv f g`. -/
theorem subobject_mk_eq_mk_iff_monoEquiv {A B C : E} (f : A ⟶ C) (g : B ⟶ C) [Mono f] [Mono g] :
    Subobject.mk f = Subobject.mk g ↔ MonoEquiv f g :=
  ⟨fun h ↦ ⟨Subobject.isoOfMkEqMk f g h, Subobject.ofMkLEMk_comp h.le⟩,
    fun ⟨e, he⟩ ↦ Subobject.mk_eq_mk_of_comm f g e he⟩

/-- `Subobject.mk f ≤ Subobject.mk g` iff `MonoLe f g`. -/
theorem subobject_mk_le_mk_iff_monoLe {A B C : E} (f : A ⟶ C) (g : B ⟶ C) [Mono f] [Mono g] :
    Subobject.mk f ≤ Subobject.mk g ↔ MonoLe f g :=
  ⟨fun h ↦ ⟨Subobject.ofMkLEMk f g h, inferInstance, Subobject.ofMkLEMk_comp h⟩,
    fun ⟨m, _, hm⟩ ↦ Subobject.mk_le_mk_of_comm m hm⟩

/-- Diagrammatic arrow isomorphism `Nonempty (Arrow.mk f₁ ≅ Arrow.mk f₂)` in `Arrow E`. -/
def ArrowIso {A₁ B₁ A₂ B₂ : E} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) : Prop :=
  Nonempty (Arrow.mk f₁ ≅ Arrow.mk f₂)

theorem arrowIso_def {A₁ B₁ A₂ B₂ : E} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) :
    ArrowIso f₁ f₂ = Nonempty (Arrow.mk f₁ ≅ Arrow.mk f₂) := rfl

/-- `ArrowIso f₁ f₂` via domain and codomain isomorphisms `eA` and `eB`. -/
theorem arrowIso_iff_exists_iso {A₁ B₁ A₂ B₂ : E} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) :
    ArrowIso f₁ f₂ ↔ ∃ (eA : A₁ ≅ A₂) (eB : B₁ ≅ B₂), eA.hom ≫ f₂ = f₁ ≫ eB.hom :=
  ⟨fun ⟨e⟩ ↦ ⟨(Comma.fst (𝟭 E) (𝟭 E)).mapIso e, (Comma.snd (𝟭 E) (𝟭 E)).mapIso e, Arrow.w_mk e.hom⟩,
    fun ⟨eA, eB, h⟩ ↦ ⟨Arrow.isoMk' f₁ f₂ eA eB h⟩⟩

@[simp]
theorem ArrowIso.refl {A B : E} (f : A ⟶ B) : ArrowIso f f := ⟨Iso.refl (Arrow.mk f)⟩

theorem ArrowIso.symm {A₁ B₁ A₂ B₂ : E} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} (h : ArrowIso f₁ f₂) :
    ArrowIso f₂ f₁ := let ⟨e⟩ := h; ⟨e.symm⟩

theorem ArrowIso.trans {A₁ B₁ A₂ B₂ A₃ B₃ : E} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (h₁₂ : ArrowIso f₁ f₂) (h₂₃ : ArrowIso f₂ f₃) : ArrowIso f₁ f₃ :=
  let ⟨e₁₂⟩ := h₁₂; let ⟨e₂₃⟩ := h₂₃; ⟨e₁₂.trans e₂₃⟩

/-- `MonoEquiv f g` implies `ArrowIso f g` via `Iso.refl C` on the shared codomain `C`. -/
theorem MonoEquiv.arrowIso {A B C : E} {f : A ⟶ C} {g : B ⟶ C} (h : MonoEquiv f g) :
    ArrowIso f g := by
  obtain ⟨e, he⟩ := h; exact ⟨Arrow.isoMk' f g e (Iso.refl C) (by simpa using he)⟩

end MonoEquivAndArrowIso

/-! ### 2. Intersection Pullbacks of Monomorphisms -/

section InterPullback
variable {E : Type u} [Category.{v} E] [HasPullbacks E]

/-- The intersection pullback object `A ∩ B := Limits.pullback a b` of morphisms `a` and `b`. -/
noncomputable def interPullbackObj {A B C : E} (a : A ⟶ C) (b : B ⟶ C) : E :=
  Limits.pullback a b

theorem interPullbackObj_def {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackObj a b = Limits.pullback a b := rfl

/-- The left leg `(a ∩ b)' : A ∩ B ⟶ A` of the intersection pullback of `a` and `b`. -/
noncomputable def interPullbackFst {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackObj a b ⟶ A := Limits.pullback.fst a b

theorem interPullbackFst_def {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackFst a b = Limits.pullback.fst a b := rfl

/-- Monicity of the left intersection leg `interPullbackFst a b`. -/
instance mono_interPullbackFst {A B C : E} (a : A ⟶ C) (b : B ⟶ C) [Mono b] :
    Mono (interPullbackFst a b) := Limits.pullback.fst_of_mono

/-- The top leg `(a ∩ b)'' : A ∩ B ⟶ B` of the intersection pullback of `a` and `b`. -/
noncomputable def interPullbackSnd {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackObj a b ⟶ B := Limits.pullback.snd a b

theorem interPullbackSnd_def {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackSnd a b = Limits.pullback.snd a b := rfl

/-- Monicity of the top intersection leg `interPullbackSnd a b`. -/
instance mono_interPullbackSnd {A B C : E} (a : A ⟶ C) (b : B ⟶ C) [Mono a] :
    Mono (interPullbackSnd a b) := Limits.pullback.snd_of_mono

/-- The diagonal intersection monomorphism `(a ∩ b) := (a ∩ b)' ≫ a : A ∩ B ⟶ C`. -/
noncomputable def interPullbackHom {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackObj a b ⟶ C := interPullbackFst a b ≫ a

theorem interPullbackHom_def {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackHom a b = interPullbackFst a b ≫ a := rfl

/-- Monicity of the diagonal intersection morphism `interPullbackHom a b`. -/
instance mono_interPullbackHom {A B C : E} (a : A ⟶ C) (b : B ⟶ C) [Mono a] [Mono b] :
    Mono (interPullbackHom a b) := mono_comp (interPullbackFst a b) a

/-- The intersection pullback square `IsPullback (interPullbackFst a b) (interPullbackSnd a b) a b`
for morphisms `a : A ⟶ C` and `b : B ⟶ C`. -/
theorem isPullback_interPullback {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    IsPullback (interPullbackFst a b) (interPullbackSnd a b) a b := IsPullback.of_hasPullback a b

@[reassoc]
theorem interPullback_condition {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackFst a b ≫ a = interPullbackSnd a b ≫ b := Limits.pullback.condition

theorem interPullbackHom_eq_snd_comp {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    interPullbackHom a b = interPullbackSnd a b ≫ b := Limits.pullback.condition

@[simp, grind =]
theorem subobject_mk_interPullbackHom {A B C : E} (a : A ⟶ C) (b : B ⟶ C) [Mono a] [Mono b] :
    Subobject.mk (interPullbackHom a b) = Subobject.mk a ⊓ Subobject.mk b := by
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [le_inf_iff, ← Subobject.mk_arrow R, subobject_mk_le_mk_iff_monoLe,
    subobject_mk_le_mk_iff_monoLe, subobject_mk_le_mk_iff_monoLe,
    monoLe_iff_exists_comp, monoLe_iff_exists_comp, monoLe_iff_exists_comp]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨u ≫ interPullbackFst a b, by rwa [Category.assoc]⟩,
      ⟨u ≫ interPullbackSnd a b, by rwa [Category.assoc, ← interPullbackHom_eq_snd_comp]⟩⟩,
    fun ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ ↦ ⟨(isPullback_interPullback a b).lift u₁ u₂ (hu₁.trans hu₂.symm),
      by rw [interPullbackHom_def, ← Category.assoc, (isPullback_interPullback a b).lift_fst, hu₁]⟩⟩

/-- Symmetry of intersection pullbacks up to `MonoEquiv`: `(a ∩ b) ≡ (b ∩ a)`. -/
theorem monoEquiv_interPullbackHom_comm {A B C : E} (a : A ⟶ C) (b : B ⟶ C) :
    MonoEquiv (interPullbackHom a b) (interPullbackHom b a) := by
  refine ⟨(isPullback_interPullback a b).flip.isoIsPullback _ _ (isPullback_interPullback b a), ?_⟩
  rw [interPullbackHom_def, ← Category.assoc,
    (isPullback_interPullback a b).flip.isoIsPullback_hom_fst _ _ (isPullback_interPullback b a),
    ← interPullbackHom_eq_snd_comp]

/-- Absorption of monic containment into intersection: `MonoLe a b → a ≡ (a ∩ b)`. -/
theorem monoEquiv_interPullbackHom_of_monoLe {A B C : E} {a : A ⟶ C} {b : B ⟶ C} [Mono b]
    (h : MonoLe a b) : MonoEquiv a (interPullbackHom a b) := by
  obtain ⟨k, _, hk⟩ := h
  have hsq : IsPullback (𝟙 A) k a b :=
    ⟨⟨(Category.id_comp a).trans hk.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst)
      (fun s ↦ Category.comp_id s.fst)
      (fun s ↦ (cancel_mono b).mp (by rw [Category.assoc, hk, s.condition]))
      (fun _ _ hm _ ↦ by simpa only [Category.comp_id] using hm)⟩⟩
  refine ⟨hsq.isoIsPullback _ _ (isPullback_interPullback a b), ?_⟩
  rw [interPullbackHom_def, ← Category.assoc,
    hsq.isoIsPullback_hom_fst _ _ (isPullback_interPullback a b), Category.id_comp]

/-- Characterization of `MonoLe a b` via absorption `MonoEquiv a (interPullbackHom a b)`. -/
theorem monoLe_iff_monoEquiv_interPullbackHom {A B C : E} (a : A ⟶ C) (b : B ⟶ C)
    [Mono a] [Mono b] : MonoLe a b ↔ MonoEquiv a (interPullbackHom a b) :=
  ⟨monoEquiv_interPullbackHom_of_monoLe, fun ⟨e, he⟩ ↦ MonoLe.of_comp (e.hom ≫ interPullbackSnd a b)
    (by rw [Category.assoc, ← interPullbackHom_eq_snd_comp, he])⟩

/-- Right identity absorption for intersection pullbacks: `m ≡ (m ∩ 𝟙 D)`. -/
theorem monoEquiv_interPullbackHom_id_right {C D : E} (m : C ⟶ D) [Mono m] :
    MonoEquiv m (interPullbackHom m (𝟙 D)) := monoEquiv_interPullbackHom_of_monoLe (monoLe_id m)

/-- Left identity absorption for intersection pullbacks: `m ≡ (𝟙 D ∩ m)`. -/
theorem monoEquiv_interPullbackHom_id_left {C D : E} (m : C ⟶ D) [Mono m] :
    MonoEquiv m (interPullbackHom (𝟙 D) m) :=
  (monoEquiv_interPullbackHom_id_right m).trans (monoEquiv_interPullbackHom_comm m (𝟙 D))

/-- Left-branch pullback equivalence in the inclusion-free restriction derivation: for morphisms
`m : C ⟶ D` and `d : D ⟶ X` with `[Mono d]`, pulling back `m ≫ d` along `d` is `MonoEquiv` to
`(𝟙 D ∩ m)`. -/
theorem monoEquiv_pullback_fst_comp_interPullbackHom_id_left {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) [Mono d] :
    MonoEquiv (Limits.pullback.fst d (m ≫ d)) (interPullbackHom (𝟙 D) m) := by
  have hcomm : interPullbackFst (𝟙 D) m ≫ d = interPullbackSnd (𝟙 D) m ≫ (m ≫ d) := by
    rw [← Category.comp_id (interPullbackFst (𝟙 D) m), interPullback_condition, Category.assoc]
  have hsq : IsPullback (interPullbackFst (𝟙 D) m) (interPullbackSnd (𝟙 D) m) d (m ≫ d) :=
    ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ (isPullback_interPullback (𝟙 D) m).lift s.fst s.snd
        ((Category.comp_id s.fst).trans ((cancel_mono d).mp (by simpa using s.condition))))
      (fun _ ↦ (isPullback_interPullback (𝟙 D) m).lift_fst _ _ _)
      (fun _ ↦ (isPullback_interPullback (𝟙 D) m).lift_snd _ _ _)
      (fun _ _ hk₁ hk₂ ↦ (isPullback_interPullback (𝟙 D) m).hom_ext
        (hk₁.trans ((isPullback_interPullback (𝟙 D) m).lift_fst _ _ _).symm)
        (hk₂.trans ((isPullback_interPullback (𝟙 D) m).lift_snd _ _ _).symm))⟩⟩
  refine ⟨(IsPullback.of_hasPullback d (m ≫ d)).isoIsPullback _ _ hsq, ?_⟩
  rw [interPullbackHom_def, Category.comp_id]
  exact (IsPullback.of_hasPullback d (m ≫ d)).isoIsPullback_hom_fst _ _ hsq

/-- Pulling back a composite monomorphism `m ≫ d` along `d` recovers `m` up to `MonoEquiv`:
`(d⁻¹(m ≫ d) : d⁻¹(C) ↣ D) ≡ (m : C ↣ D)`. -/
theorem monoEquiv_pullback_fst_comp {C D X : E} (m : C ⟶ D) (d : D ⟶ X) [Mono m] [Mono d] :
    MonoEquiv (Limits.pullback.fst d (m ≫ d)) m :=
  (monoEquiv_pullback_fst_comp_interPullbackHom_id_left m d).trans
    (monoEquiv_interPullbackHom_id_left m).symm

/-- For any monomorphism `g : D ⟶ X`, `interPullbackFst g g` is `MonoEquiv` to `𝟙 D`. -/
theorem monoEquiv_interPullbackFst_self {D X : E} (g : D ⟶ X) [Mono g] :
    MonoEquiv (interPullbackFst g g) (𝟙 D) := by
  have hsq : IsPullback (𝟙 D) (𝟙 D) g g :=
    ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ Category.comp_id s.fst)
      (fun s ↦ (Category.comp_id s.fst).trans ((cancel_mono g).mp s.condition))
      (fun _ _ hk _ ↦ by simpa only [Category.comp_id] using hk)⟩⟩
  exact ⟨(isPullback_interPullback g g).isoIsPullback _ _ hsq,
    (isPullback_interPullback g g).isoIsPullback_hom_fst _ _ hsq⟩

end InterPullback

/-! ### 3. Mono-Level Universal Closure Operators, Restriction, and Dense/Closed Factorizations -/

/-- A morphism-level universal closure operator on a category `E` with pullbacks assigns to every
monomorphism `d : C ⟶ D` a closed object `clObj d`, a monomorphism `clHom d : clObj d ⟶ D`, and an
inflation morphism `toCl d : C ⟶ clObj d` satisfying axioms MC1–MC5 up to `MonoEquiv` and
`MonoLe`. -/
structure MonoClosureOperator (E : Type u) [Category.{v} E] [HasPullbacks E] where
  /-- The closed domain object `C̄` of the closure of a monomorphism `d : C ⟶ D`. -/
  clObj : ∀ {C D : E} (d : C ⟶ D) [Mono d], E
  /-- The closure monomorphism `d̄ : clObj d ⟶ D` of a monomorphism `d : C ⟶ D`. -/
  clHom : ∀ {C D : E} (d : C ⟶ D) [Mono d], clObj d ⟶ D
  /-- Monicity of the closure morphism `clHom d`. -/
  [mono_clHom : ∀ {C D : E} (d : C ⟶ D) [Mono d], Mono (clHom d)]
  /-- The inflation morphism `C ⟶ clObj d` factoring `d` through its closure `clHom d`. -/
  toCl : ∀ {C D : E} (d : C ⟶ D) [Mono d], C ⟶ clObj d
  /-- **MC1**: `d` factors through its closure `clHom d` via `toCl d`. -/
  toCl_comp_clHom : ∀ {C D : E} (d : C ⟶ D) [Mono d], toCl d ≫ clHom d = d
  /-- **MC2**: idempotence of closure up to `MonoEquiv` (`clHom (clHom d) ≡ clHom d`). -/
  clHom_idem : ∀ {C D : E} (d : C ⟶ D) [Mono d], MonoEquiv (clHom (clHom d)) (clHom d)
  /-- **MC3**: monotonicity of closure with respect to `MonoLe` (`c ⊆ d → c̄ ⊆ d̄`). -/
  clHom_mono : ∀ {C₁ C₂ D : E} {c : C₁ ⟶ D} {d : C₂ ⟶ D} [Mono c] [Mono d],
    MonoLe c d → MonoLe (clHom c) (clHom d)
  /-- **MC4**: preservation of binary intersection pullbacks up to `MonoEquiv`. -/
  clHom_inter : ∀ {C₁ C₂ D : E} (c : C₁ ⟶ D) (d : C₂ ⟶ D) [Mono c] [Mono d],
    MonoEquiv (clHom (interPullbackHom c d)) (interPullbackHom (clHom c) (clHom d))
  /-- **MC5**: stability under pullback along arbitrary morphisms `f : B ⟶ X` up to `MonoEquiv`. -/
  clHom_pullback : ∀ {B D X : E} (f : B ⟶ X) (d : D ⟶ X) [Mono d],
    MonoEquiv (clHom (Limits.pullback.fst f d)) (Limits.pullback.fst f (clHom d))

attribute [reassoc (attr := simp), grind =] MonoClosureOperator.toCl_comp_clHom

namespace MonoClosureOperator
variable {E : Type u} [Category.{v} E] [HasPullbacks E]

/-- Monicity of the closure morphism `cl.clHom d : cl.clObj d ⟶ D`. -/
instance instMonoClHom (cl : MonoClosureOperator E) {C D : E} (d : C ⟶ D) [Mono d] :
    Mono (cl.clHom d) := cl.mono_clHom d

/-- Monicity of the inflation morphism `cl.toCl d : C ⟶ cl.clObj d`, deduced from MC1. -/
instance mono_toCl (cl : MonoClosureOperator E) {C D : E} (d : C ⟶ D) [Mono d] :
    Mono (cl.toCl d) := mono_of_mono_fac (cl.toCl_comp_clHom d)

/-- Containment form of **MC1**: `MonoLe d (cl.clHom d)` for every monomorphism `d`. -/
theorem le_clHom (cl : MonoClosureOperator E) {C D : E} (d : C ⟶ D) [Mono d] :
    MonoLe d (cl.clHom d) := ⟨cl.toCl d, inferInstance, cl.toCl_comp_clHom d⟩

/-- Congruence of `cl.clHom` under `MonoEquiv`, deduced from **MC3** (`clHom_mono`). -/
theorem clHom_congr (cl : MonoClosureOperator E) {C₁ C₂ D : E} {c : C₁ ⟶ D} {d : C₂ ⟶ D}
    [Mono c] [Mono d] (h : MonoEquiv c d) : MonoEquiv (cl.clHom c) (cl.clHom d) :=
  MonoEquiv.of_monoLe_of_monoLe (cl.clHom_mono h.monoLe) (cl.clHom_mono h.symm.monoLe)

/-- Every `MonoClosureOperator` preserves identity monomorphisms up to `MonoEquiv`. -/
theorem clHom_id (cl : MonoClosureOperator E) (X : E) : MonoEquiv (cl.clHom (𝟙 X)) (𝟙 X) :=
  MonoEquiv.of_monoLe_of_monoLe (monoLe_id (cl.clHom (𝟙 X))) (cl.le_clHom (𝟙 X))

/-- Pointwise monic equivalence of two `MonoClosureOperator`s on `E`. -/
def Equiv (c₁ c₂ : MonoClosureOperator E) : Prop :=
  ∀ ⦃D X : E⦄ (d : D ⟶ X) [Mono d], MonoEquiv (c₁.clHom d) (c₂.clHom d)

theorem equiv_def (c₁ c₂ : MonoClosureOperator E) :
    Equiv c₁ c₂ = ∀ ⦃D X : E⦄ (d : D ⟶ X) [Mono d], MonoEquiv (c₁.clHom d) (c₂.clHom d) := rfl

theorem equiv_iff {c₁ c₂ : MonoClosureOperator E} :
    Equiv c₁ c₂ ↔ ∀ ⦃D X : E⦄ (d : D ⟶ X) [Mono d], MonoEquiv (c₁.clHom d) (c₂.clHom d) := Iff.rfl

@[simp]
theorem Equiv.refl (c : MonoClosureOperator E) : Equiv c c := fun _ _ _ _ ↦ MonoEquiv.refl _

theorem Equiv.symm {c₁ c₂ : MonoClosureOperator E} (h : Equiv c₁ c₂) : Equiv c₂ c₁ :=
  fun _ _ d _ ↦ (h d).symm

theorem Equiv.trans {c₁ c₂ c₃ : MonoClosureOperator E} (h₁₂ : Equiv c₁ c₂) (h₂₃ : Equiv c₂ c₃) :
    Equiv c₁ c₃ := fun _ _ d _ ↦ (h₁₂ d).trans (h₂₃ d)

/-- Well-defined subobject closure map `Subobject X → Subobject X` descended from `cl.clHom`. -/
noncomputable def clSubobject (cl : MonoClosureOperator E) (X : E) : Subobject X → Subobject X :=
  Subobject.lift (fun _ d _ ↦ Subobject.mk (cl.clHom d)) fun _ _ c d _ _ e he ↦
    (subobject_mk_eq_mk_iff_monoEquiv (cl.clHom c) (cl.clHom d)).mpr (cl.clHom_congr ⟨e, he⟩)

@[simp, grind =]
theorem clSubobject_mk (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] :
    cl.clSubobject X (Subobject.mk d) = Subobject.mk (cl.clHom d) := rfl

/-- The `Subobject.UniversalSubobjectClosure E` induced by a `MonoClosureOperator E`. -/
noncomputable def toUniversalSubobjectClosure (cl : MonoClosureOperator E) :
    Subobject.UniversalSubobjectClosure E where
  cl X :=
    { toFun := cl.clSubobject X
      monotone' := fun P Q hPQ ↦ by
        induction P, Q using Subobject.ind₂ with | _ c d =>
        exact (subobject_mk_le_mk_iff_monoLe _ _).mpr
          (cl.clHom_mono ((subobject_mk_le_mk_iff_monoLe c d).mp hPQ))
      le_closure' := fun P ↦ by
        induction P using Subobject.ind with | _ d =>
        exact (subobject_mk_le_mk_iff_monoLe _ _).mpr (cl.le_clHom d)
      idempotent' := fun P ↦ by
        induction P using Subobject.ind with | _ d =>
        exact (subobject_mk_eq_mk_iff_monoEquiv _ _).mpr (cl.clHom_idem d) }
  map_inf {X} P Q := by
    induction P, Q using Subobject.ind₂ with | _ c d =>
    change cl.clSubobject X (Subobject.mk c ⊓ Subobject.mk d) =
      cl.clSubobject X (Subobject.mk c) ⊓ cl.clSubobject X (Subobject.mk d)
    rw [← subobject_mk_interPullbackHom, clSubobject_mk, clSubobject_mk, clSubobject_mk,
      ← subobject_mk_interPullbackHom]
    exact (subobject_mk_eq_mk_iff_monoEquiv _ _).mpr (cl.clHom_inter c d)
  pullback_cl {X Y} f P := by
    induction P using Subobject.ind with | _ d =>
    change (Subobject.pullback f).obj (cl.clSubobject Y (Subobject.mk d)) =
      cl.clSubobject X ((Subobject.pullback f).obj (Subobject.mk d))
    rw [clSubobject_mk, Subobject.pullback_obj_mk (IsPullback.of_hasPullback f d).flip,
      Subobject.pullback_obj_mk (IsPullback.of_hasPullback f (cl.clHom d)).flip, clSubobject_mk]
    exact (subobject_mk_eq_mk_iff_monoEquiv _ _).mpr (cl.clHom_pullback f d).symm

@[simp, grind =]
theorem toUniversalSubobjectClosure_cl_mk (cl : MonoClosureOperator E)
    {D X : E} (d : D ⟶ X) [Mono d] :
    cl.toUniversalSubobjectClosure.cl X (Subobject.mk d) = Subobject.mk (cl.clHom d) := rfl

/-- Two `MonoClosureOperator`s are `Equiv` iff they induce the same `UniversalSubobjectClosure`. -/
theorem equiv_iff_toUniversalSubobjectClosure_eq {c₁ c₂ : MonoClosureOperator E} :
    Equiv c₁ c₂ ↔ c₁.toUniversalSubobjectClosure = c₂.toUniversalSubobjectClosure := by
  refine ⟨fun h ↦ Subobject.UniversalSubobjectClosure.ext fun X P ↦ ?_,
    fun h _ X d _ ↦ (subobject_mk_eq_mk_iff_monoEquiv _ _).mp
      (congrArg (fun u ↦ u.cl X (Subobject.mk d)) h)⟩
  induction P using Subobject.ind with | _ d =>
  exact (subobject_mk_eq_mk_iff_monoEquiv _ _).mpr (h d)

/-- Canonical `MonoClosureOperator E` constructed from `u : Subobject.UniversalSubobjectClosure E`
using `Subobject.arrow` representatives. -/
noncomputable def ofUniversalSubobjectClosure (u : Subobject.UniversalSubobjectClosure E) :
    MonoClosureOperator E where
  clObj {_ D} d _ := (u.cl D (Subobject.mk d) : E)
  clHom {_ D} d _ := (u.cl D (Subobject.mk d)).arrow
  toCl {_ D} d _ := Subobject.ofMkLE d (u.cl D (Subobject.mk d)) (u.le_cl (Subobject.mk d))
  toCl_comp_clHom {_ D} d _ := Subobject.ofMkLE_arrow (u.le_cl (Subobject.mk d))
  clHom_idem {_ D} d _ := (subobject_mk_eq_mk_iff_monoEquiv _ _).mp <| by
    simp only [Subobject.mk_arrow, u.cl_idem]
  clHom_mono {_ _ D c d} _ _ hcd := (subobject_mk_le_mk_iff_monoLe _ _).mp <| by
    rw [Subobject.mk_arrow, Subobject.mk_arrow]
    exact (u.cl D).monotone ((subobject_mk_le_mk_iff_monoLe c d).mpr hcd)
  clHom_inter {_ _ D} c d _ _ := (subobject_mk_eq_mk_iff_monoEquiv _ _).mp <| by
    simp only [Subobject.mk_arrow, subobject_mk_interPullbackHom, u.map_inf]
  clHom_pullback {_ _ X} f d _ := (subobject_mk_eq_mk_iff_monoEquiv _ _).mp <| by
    have hpb₂ : Subobject.mk (Limits.pullback.fst f (u.cl X (Subobject.mk d)).arrow) =
        (Subobject.pullback f).obj (u.cl X (Subobject.mk d)) := by
      simpa only [Subobject.mk_arrow] using (Subobject.pullback_obj_mk
        (IsPullback.of_hasPullback f (u.cl X (Subobject.mk d)).arrow).flip).symm
    rw [Subobject.mk_arrow, ← Subobject.pullback_obj_mk (IsPullback.of_hasPullback f d).flip,
      hpb₂, u.pullback_cl]

/-- Default `Inhabited` instance on `MonoClosureOperator E`, induced by `⊥` (identity closure). -/
noncomputable instance instInhabitedMonoClosureOperator : Inhabited (MonoClosureOperator E) :=
  ⟨ofUniversalSubobjectClosure ⊥⟩

@[simp, grind =]
theorem subobject_mk_ofUniversalSubobjectClosure_clHom (u : Subobject.UniversalSubobjectClosure E)
    {D X : E} (d : D ⟶ X) [Mono d] :
    Subobject.mk ((ofUniversalSubobjectClosure u).clHom d) = u.cl X (Subobject.mk d) :=
  Subobject.mk_arrow _

/-- Descended subobject closure of `ofUniversalSubobjectClosure u` recovers `u` strictly. -/
@[simp, grind =]
theorem toUniversalSubobjectClosure_ofUniversalSubobjectClosure
    (u : Subobject.UniversalSubobjectClosure E) :
    (ofUniversalSubobjectClosure u).toUniversalSubobjectClosure = u := by
  refine Subobject.UniversalSubobjectClosure.ext fun _ P ↦ ?_
  induction P using Subobject.ind with | _ _ => exact Subobject.mk_arrow _

/-- Reconstructing a `MonoClosureOperator` from `cl.toUniversalSubobjectClosure` recovers `cl` up
to `MonoClosureOperator.Equiv`. -/
theorem equiv_ofUniversalSubobjectClosure_toUniversalSubobjectClosure
    (cl : MonoClosureOperator E) :
    Equiv (ofUniversalSubobjectClosure cl.toUniversalSubobjectClosure) cl :=
  fun _ _ _ _ ↦ (subobject_mk_eq_mk_iff_monoEquiv _ _).mp (Subobject.mk_arrow _)

/-! #### Inclusion-Free Restriction Theorem and Derivation Steps -/

/-- Root equivalence of the upper-left restriction derivation: for monomorphisms `m : C ⟶ D` and
`d : D ⟶ X`, `cl.clHom m ≡ cl.clHom (Limits.pullback.fst d (m ≫ d))`. -/
theorem clHom_monoEquiv_clHom_pullback_fst (cl : MonoClosureOperator E) {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) [Mono m] [Mono d] :
    MonoEquiv (cl.clHom m) (cl.clHom (Limits.pullback.fst d (m ≫ d))) :=
  cl.clHom_congr (monoEquiv_pullback_fst_comp m d).symm

/-- Inclusion-free restriction of closure along `d : D ⟶ X`:
`cl.clHom m ≡ interPullbackFst d (cl.clHom (m ≫ d))`. -/
theorem clHom_monoEquiv_interPullbackFst_comp (cl : MonoClosureOperator E) {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) [Mono m] [Mono d] :
    MonoEquiv (cl.clHom m) (interPullbackFst d (cl.clHom (m ≫ d))) :=
  (cl.clHom_monoEquiv_clHom_pullback_fst m d).trans (cl.clHom_pullback d (m ≫ d))

/-- Inclusion-free restriction theorem for `c : C ⟶ X` satisfying `m ≫ d = c`:
`MonoEquiv (cl.clHom m) (interPullbackFst d (cl.clHom c))`. -/
theorem clHom_monoEquiv_interPullbackFst (cl : MonoClosureOperator E) {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) (c : C ⟶ X) [Mono m] [Mono d] [Mono c] (hc : m ≫ d = c) :
    MonoEquiv (cl.clHom m) (interPullbackFst d (cl.clHom c)) :=
  hc ▸ cl.clHom_monoEquiv_interPullbackFst_comp m d

/-- Object isomorphism `C^D ≅ D ∩ C̄` between the relative closure domain `cl.clObj m` and the
intersection pullback `interPullbackObj d (cl.clHom (m ≫ d))`, commuting over `D`. -/
noncomputable def clObjIsoInterPullbackObj (cl : MonoClosureOperator E) {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) [Mono m] [Mono d] :
    cl.clObj m ≅ interPullbackObj d (cl.clHom (m ≫ d)) :=
  Subobject.isoOfMkEqMk (cl.clHom m) (interPullbackFst d (cl.clHom (m ≫ d)))
    ((subobject_mk_eq_mk_iff_monoEquiv _ _).mpr (cl.clHom_monoEquiv_interPullbackFst_comp m d))

@[reassoc (attr := simp), grind =]
theorem clObjIsoInterPullbackObj_hom_comp (cl : MonoClosureOperator E) {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) [Mono m] [Mono d] :
    (cl.clObjIsoInterPullbackObj m d).hom ≫ interPullbackFst d (cl.clHom (m ≫ d)) =
      cl.clHom m := Subobject.ofMkLEMk_comp _

/-- Subobject formulation of the restriction theorem: for `m : C ⟶ D`, `d : D ⟶ X`, and `c : C ⟶ X`
satisfying `m ≫ d = c`,
`Subobject.mk (cl.clHom m) = (Subobject.pullback d).obj (Subobject.mk (cl.clHom c))`. -/
theorem subobject_mk_clHom_eq_pullback (cl : MonoClosureOperator E) {C D X : E}
    (m : C ⟶ D) (d : D ⟶ X) (c : C ⟶ X) [Mono m] [Mono d] [Mono c] (hc : m ≫ d = c) :
    Subobject.mk (cl.clHom m) = (Subobject.pullback d).obj (Subobject.mk (cl.clHom c)) :=
  ((subobject_mk_eq_mk_iff_monoEquiv _ _).mpr
    (cl.clHom_monoEquiv_interPullbackFst m d c hc)).trans
    (Subobject.pullback_obj_mk (isPullback_interPullback d (cl.clHom c)).flip).symm

/-! #### Dense and Closed Monomorphisms and Dense–Closed Factorizations -/

/-- A monomorphism `c : C ⟶ D` is `cl`-*dense* if `MonoEquiv (cl.clHom c) (𝟙 D)`. -/
def IsDenseMono (cl : MonoClosureOperator E) {C D : E} (c : C ⟶ D) [Mono c] : Prop :=
  MonoEquiv (cl.clHom c) (𝟙 D)

theorem isDenseMono_def (cl : MonoClosureOperator E) {C D : E} (c : C ⟶ D) [Mono c] :
    cl.IsDenseMono c = MonoEquiv (cl.clHom c) (𝟙 D) := rfl

theorem isDenseMono_iff (cl : MonoClosureOperator E) {C D : E} (c : C ⟶ D) [Mono c] :
    cl.IsDenseMono c ↔ MonoEquiv (cl.clHom c) (𝟙 D) := Iff.rfl

/-- A monomorphism `c : C ⟶ D` is `cl`-dense if and only if `IsIso (cl.clHom c)`. -/
theorem isDenseMono_iff_isIso_clHom (cl : MonoClosureOperator E) {C D : E} (c : C ⟶ D) [Mono c] :
    cl.IsDenseMono c ↔ IsIso (cl.clHom c) := monoEquiv_id_iff_isIso (cl.clHom c)

/-- Subobject characterization of `cl.IsDenseMono c`: `cl.toUniversalSubobjectClosure.cl D` sends
`Subobject.mk c` to `⊤ : Subobject D`. -/
theorem isDenseMono_iff_subobject_cl_eq_top (cl : MonoClosureOperator E) {C D : E}
    (c : C ⟶ D) [Mono c] :
    cl.IsDenseMono c ↔ cl.toUniversalSubobjectClosure.cl D (Subobject.mk c) = ⊤ := by
  rw [isDenseMono_iff, ← subobject_mk_eq_mk_iff_monoEquiv, ← Subobject.top_eq_id,
    toUniversalSubobjectClosure_cl_mk]

theorem isDenseMono_congr (cl : MonoClosureOperator E) {C₁ C₂ D : E}
    {c₁ : C₁ ⟶ D} {c₂ : C₂ ⟶ D} [Mono c₁] [Mono c₂] (h : MonoEquiv c₁ c₂) :
    cl.IsDenseMono c₁ ↔ cl.IsDenseMono c₂ :=
  let hc := cl.clHom_congr h; ⟨hc.symm.trans, hc.trans⟩

theorem isDenseMono_of_isIso (cl : MonoClosureOperator E) {C D : E} (c : C ⟶ D) [IsIso c] :
    cl.IsDenseMono c :=
  (cl.isDenseMono_congr ((monoEquiv_id_iff_isIso c).mpr inferInstance)).mpr (cl.clHom_id D)

/-- A monomorphism `d : D ⟶ X` is `cl`-*closed* if `MonoEquiv (cl.clHom d) d`. -/
def IsClosedMono (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] : Prop :=
  MonoEquiv (cl.clHom d) d

theorem isClosedMono_def (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] :
    cl.IsClosedMono d = MonoEquiv (cl.clHom d) d := rfl

theorem isClosedMono_iff (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] :
    cl.IsClosedMono d ↔ MonoEquiv (cl.clHom d) d := Iff.rfl

/-- A monomorphism `d : D ⟶ X` is `cl`-closed if and only if `cl.toCl d` is an isomorphism. -/
theorem isClosedMono_iff_isIso_toCl (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] :
    cl.IsClosedMono d ↔ IsIso (cl.toCl d) := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨⟨e.hom, ?_, ?_⟩⟩, fun _ ↦ ⟨(asIso (cl.toCl d)).symm, ?_⟩⟩
  · exact (cancel_mono d).mp (by rw [Category.assoc, he, cl.toCl_comp_clHom, Category.id_comp])
  · exact (cancel_mono (cl.clHom d)).mp
      (by rw [Category.assoc, cl.toCl_comp_clHom, he, Category.id_comp])
  · change inv (cl.toCl d) ≫ d = cl.clHom d
    rw [IsIso.inv_comp_eq, cl.toCl_comp_clHom]

/-- Subobject characterization of `cl.IsClosedMono d`: `Subobject.mk d` is fixed by
`cl.toUniversalSubobjectClosure.cl X`. -/
theorem isClosedMono_iff_subobject_cl_eq_self (cl : MonoClosureOperator E) {D X : E}
    (d : D ⟶ X) [Mono d] :
    cl.IsClosedMono d ↔ cl.toUniversalSubobjectClosure.cl X (Subobject.mk d) = Subobject.mk d := by
  rw [isClosedMono_iff, ← subobject_mk_eq_mk_iff_monoEquiv, toUniversalSubobjectClosure_cl_mk]

theorem isClosedMono_congr (cl : MonoClosureOperator E) {D₁ D₂ X : E}
    {d₁ : D₁ ⟶ X} {d₂ : D₂ ⟶ X} [Mono d₁] [Mono d₂] (h : MonoEquiv d₁ d₂) :
    cl.IsClosedMono d₁ ↔ cl.IsClosedMono d₂ :=
  let hc := cl.clHom_congr h
  ⟨fun h₁ ↦ hc.symm.trans (h₁.trans h), fun h₂ ↦ hc.trans (h₂.trans h.symm)⟩

theorem isClosedMono_of_isIso (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [IsIso d] :
    cl.IsClosedMono d :=
  let heq := (monoEquiv_id_iff_isIso d).mpr inferInstance
  (cl.clHom_congr heq).trans ((cl.clHom_id X).trans heq.symm)

/-- Any monomorphism `a : A ⟶ B` that is both `cl`-dense and `cl`-closed is `MonoEquiv` to `𝟙 B`. -/
theorem monoEquiv_id_of_isDenseMono_of_isClosedMono (cl : MonoClosureOperator E) {A B : E}
    {a : A ⟶ B} [Mono a] (hd : cl.IsDenseMono a) (hc : cl.IsClosedMono a) :
    MonoEquiv a (𝟙 B) := hc.symm.trans hd

/-- **Dense and closed monomorphisms are isomorphisms**: if `a : A ⟶ B` is both `cl`-dense and
`cl`-closed, then `IsIso a`. -/
theorem isIso_of_isDenseMono_of_isClosedMono (cl : MonoClosureOperator E) {A B : E}
    {a : A ⟶ B} [Mono a] (hd : cl.IsDenseMono a) (hc : cl.IsClosedMono a) : IsIso a :=
  (monoEquiv_id_iff_isIso a).mp (cl.monoEquiv_id_of_isDenseMono_of_isClosedMono hd hc)

theorem isIso_iff_isDenseMono_and_isClosedMono (cl : MonoClosureOperator E) {A B : E}
    (a : A ⟶ B) [Mono a] : IsIso a ↔ cl.IsDenseMono a ∧ cl.IsClosedMono a :=
  ⟨fun _ ↦ ⟨cl.isDenseMono_of_isIso a, cl.isClosedMono_of_isIso a⟩,
    fun ⟨hd, hc⟩ ↦ cl.isIso_of_isDenseMono_of_isClosedMono hd hc⟩

/-- For every monomorphism `d : D ⟶ X`, its closure `cl.clHom d : cl.clObj d ⟶ X` is `cl`-closed. -/
theorem isClosedMono_clHom (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] :
    cl.IsClosedMono (cl.clHom d) := cl.clHom_idem d

/-- **Dense–closed factorization**: for every monomorphism `d : D ⟶ X`, the inflation morphism
`cl.toCl d : D ⟶ cl.clObj d` in `d = cl.toCl d ≫ cl.clHom d` is `cl`-dense. -/
theorem isDenseMono_toCl (cl : MonoClosureOperator E) {D X : E} (d : D ⟶ X) [Mono d] :
    cl.IsDenseMono (cl.toCl d) :=
  (cl.clHom_monoEquiv_interPullbackFst (cl.toCl d) (cl.clHom d) d
    (cl.toCl_comp_clHom d)).trans (monoEquiv_interPullbackFst_self (cl.clHom d))

end MonoClosureOperator

end Papers.arxiv_2107_11301

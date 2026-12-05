module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C S Preenu, A R Rajan, and K S Zeenath,
   "Partial Order in the Normal Category Arising from Normal Bands", Adv. Math. Sci. J. 9 (2020),
   arXiv:2105.01135 (v1), https://arxiv.org/abs/2105.01135. Original paper copyright (c) 2021
   C S Preenu, A R Rajan, and K S Zeenath, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Papers.arxiv_2105_01135.Defs

/-!
# Preliminaries: Normal Categories, Normal Bands, and Strong Cones

This module formalizes Section 1 of C. S. Preenu, A. R. Rajan, and K. S. Zeenath, *Partial Order in
the Normal Category Arising from Normal Bands*, `arXiv:2105.01135v1`
(`main.tex`), all scoped strictly inside
`Papers.arxiv_2105_01135`:

1. **Right and left translations and $\mathcal{L}(S)$ (Section 1.1)**: proves
   `isRightTranslation_innerRightTranslation`, `innerRightTranslation_comp`,
   `innerRightTranslation_mem_leftPrincipalIdeal`, `exists_idempotent_leftPrincipalIdeal_eq`,
   `rMor_toFun_eq_innerRightTranslation`, `rMor_comp_rMor`, `rMor_comp_eqToHom_rMor`,
   `incl_mkObj_eq_rMor`, and `normalCategory_leftIdealCat`.
2. **Categories with normal factorization and uniqueness of normal factorizations (Definition 1.1,
   Proposition 1.1, Definition 1.3)**: provides `NormalCategory.toNormalFacCategory`, the
   inclusion functor `NormalFacCategory.inclFunctor`, uniqueness of normal factorizations
   `NormalFacCategory.eq_of_normal_fac_eq`, image and epimorphic component API
   (`NormalFacCategory.im`, `NormalFacCategory.epiPart`, `NormalFacCategory.im_eq_of_normal_fac`,
   `NormalFacCategory.epiPart_eq_of_normal_fac`), coherence with `Semigroup.im`/`Semigroup.epiPart`,
   `NormalFacCategory.toNormalCategory`, `nonempty_normalCategory_iff_normalFac_and_cones`, and
   `exists_cone_not_principalCone`.
3. **Yamada–Kimura structure theorem for normal bands (Section 1.2, Theorem 1.2)**: proves
   `yamada_kimura_normalBand_tfae`, the cross-universe sufficiency theorem
   `isNormalBand_of_strongSemilattice_decomp`, and recalls `isNormalBand_tfae`.
4. **Strong cones and characterization of $\mathcal{L}(B)$ (Section 1.3, Definition 1.4,
   Theorem 1.3)**: recalls `principalCone_app_iso`, `isStrongCone_principalCone`,
   `unique_normal_fac_leftIdealCat`, and `exists_normalBand_normalCatIso_leftIdealCat_iff`, and
   provides the joint intended-domain witness `twoLevelNormalBand_preliminaries_witness`.

## Main declarations and source correspondence

Formalizes Section 1 of C. S. Preenu, A. R. Rajan, and K. S. Zeenath, *Partial Order in the
Normal Category Arising from Normal Bands*, `arXiv:2105.01135v1` (2021)
(`main.tex`, lines 43–126):

- **Section 1.1 (line 49)**: `Papers.arxiv_2105_01135.isRightTranslation_innerRightTranslation`,
  `Papers.arxiv_2105_01135.innerRightTranslation_comp`,
  `Papers.arxiv_2105_01135.innerRightTranslation_mem_leftPrincipalIdeal`,
  `Papers.arxiv_2105_01135.exists_idempotent_leftPrincipalIdeal_eq`,
  `Papers.arxiv_2105_01135.rMor_toFun_eq_innerRightTranslation`,
  `Papers.arxiv_2105_01135.rMor_comp_rMor`, `Papers.arxiv_2105_01135.rMor_comp_eqToHom_rMor`,
  `Papers.arxiv_2105_01135.incl_mkObj_eq_rMor`,
  `Papers.arxiv_2105_01135.normalCategory_leftIdealCat`.
- **Definition 1.1 (lines 52–62)**: `Papers.arxiv_2105_01135.NormalCategory.toNormalFacCategory`,
  `Papers.arxiv_2105_01135.NormalFacCategory.inclFunctor`.
- **Proposition 1.1 (lines 64–69)**:
  `Papers.arxiv_2105_01135.NormalFacCategory.exists_canonical_fac`,
  `Papers.arxiv_2105_01135.NormalFacCategory.eq_of_epi_comp_incl`,
  `Papers.arxiv_2105_01135.NormalFacCategory.eq_of_normal_fac_eq`,
  `Papers.arxiv_2105_01135.NormalFacCategory.im`,
  `Papers.arxiv_2105_01135.NormalFacCategory.im_subLE`,
  `Papers.arxiv_2105_01135.NormalFacCategory.epiPart`,
  `Papers.arxiv_2105_01135.NormalFacCategory.epi_epiPart`,
  `Papers.arxiv_2105_01135.NormalFacCategory.epiPart_comp_incl`,
  `Papers.arxiv_2105_01135.NormalFacCategory.im_eq_of_normal_fac`,
  `Papers.arxiv_2105_01135.NormalFacCategory.epiPart_eq_of_normal_fac`,
  `Papers.arxiv_2105_01135.NormalFacCategory.im_eq_im`,
  `Papers.arxiv_2105_01135.NormalFacCategory.epiPart_eq_epiPart`.
- **Definition 1.3 & Section 1.1 remark (lines 82–86)**:
  `Papers.arxiv_2105_01135.NormalFacCategory.toNormalCategory`,
  `Papers.arxiv_2105_01135.nonempty_normalCategory_iff_normalFac_and_cones`,
  `Papers.arxiv_2105_01135.exists_cone_not_principalCone`.
- **Section 1.2 & Theorem 1.2 (``, lines 88–107)**:
  `Papers.arxiv_2105_01135.isNormalBand_of_strongSemilattice_decomp`,
  `Papers.arxiv_2105_01135.yamada_kimura_normalBand_tfae`,
  `Papers.arxiv_2105_01135.isNormalBand_tfae`.
- **Section 1.3, Definition 1.4 & Theorem 1.3 (``, lines 109–126)**:
  `Papers.arxiv_2105_01135.principalCone_app_iso`,
  `Papers.arxiv_2105_01135.isStrongCone_principalCone`,
  `Papers.arxiv_2105_01135.unique_normal_fac_leftIdealCat`,
  `Papers.arxiv_2105_01135.exists_normalBand_normalCatIso_leftIdealCat_iff`,
  `Papers.arxiv_2105_01135.twoLevelNormalBand_preliminaries_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01135

open CategoryTheory Semigroup LeftIdealCat

universe u v

/-! ### 1. Right and Left Translations of Semigroups and $\mathcal{L}(S)$ (Section 1.1) -/
section TranslationsAndLeftIdealCat

/-- Every inner right translation $\rho_u$ is a right translation of $S$ (Section 1.1). -/
theorem isRightTranslation_innerRightTranslation {S : Type*} [Semigroup S] (u : S) :
    IsRightTranslation (innerRightTranslation u) :=
  fun x y ↦ mul_assoc x y u

/-- Every inner left translation $\lambda_u$ is a left translation of $S$ (Section 1.1). -/
theorem isLeftTranslation_innerLeftTranslation {S : Type*} [Semigroup S] (u : S) :
    IsLeftTranslation (innerLeftTranslation u) :=
  fun x y ↦ (mul_assoc u x y).symm

/-- Composition of inner right translations satisfies $\rho_v \circ \rho_u = \rho_{u v}$
(Section 1.1). -/
theorem innerRightTranslation_comp {S : Type*} [Semigroup S] (u v : S) :
    innerRightTranslation v ∘ innerRightTranslation u = innerRightTranslation (u * v) :=
  funext fun x ↦ mul_assoc x u v

/-- Every inner right translation $\rho_u$ maps $S$ into the principal left ideal $S u$
(Section 1.1). -/
theorem innerRightTranslation_mem_leftPrincipalIdeal {S : Type*} [Semigroup S] (u x : S) :
    innerRightTranslation u x ∈ leftPrincipalIdeal u :=
  mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left x u)

/-- In a regular semigroup $S$, every principal left ideal $S u$ equals $S f$ for some
idempotent $f \in E(S)$ (Section 1.1). -/
theorem exists_idempotent_leftPrincipalIdeal_eq {S : Type*} [Semigroup S]
    [IsRegularSemigroup S] (u : S) :
    ∃ f : S, IsIdempotentElem f ∧ leftPrincipalIdeal u = leftPrincipalIdeal f := by
  simpa only [Semigroup.LeftIdealCat.idealObj_carrier] using
    (Semigroup.LeftIdealCat.idealObj u).exists_idempotent

/-- Every morphism `rMor he hf u hu` acts on elements of $S e$ as the restriction of
the inner right translation `innerRightTranslation u` (Section 1.1). -/
theorem rMor_toFun_eq_innerRightTranslation {S : Type u} [Semigroup S] {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (u : S) (hu : e * u * f = u)
    (x : (mkObj he).carrier) :
    ((rMor he hf u hu).toFun x).1 = innerRightTranslation u x.1 := rfl

/-- Composition of morphisms $\rho(e, u, f) : S e \to S f$ and $\rho(f, v, h) : S f \to S h$ in
$\mathcal{L}(S)$ (1:1 recall of `LeftIdealCat.rMor_comp_rMor`, Section 1.1). -/
theorem rMor_comp_rMor {S : Type u} [Semigroup S] {e f h : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hh : IsIdempotentElem h)
    {u v : S} (hu : e * u * f = u) (hv : f * v * h = v) :
    rMor he hf u hu ≫ rMor hf hh v hv = rMor he hh (u * v)
      (by calc e * (u * v) * h = e * ((e * u * f) * (f * v * h)) * h := by rw [hu, hv]
        _ = (e * e) * u * f * (f * v * (h * h)) := by simp only [mul_assoc]
        _ = (e * u * f) * (f * v * h) := by rw [he.eq, hh.eq]
        _ = u * v := by rw [hu, hv]) :=
  Semigroup.LeftIdealCat.rMor_comp_rMor he hf hh hu hv

/-- Composition of morphisms $\rho(e, u, f) : S e \to S f$ and $\rho(g, v, h) : S g \to S h$
when $S f = S g$ yields $\rho(e, u v, h) : S e \to S h$ (Section 1.1). -/
theorem rMor_comp_eqToHom_rMor {S : Type u} [Semigroup S] {e f g h : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    {u v : S} (hu : e * u * f = u) (hv : g * v * h = v)
    (hfg : leftPrincipalIdeal f = leftPrincipalIdeal g) :
    rMor he hf u hu ≫
        eqToHom (Semigroup.LeftIdealCat.ext
          ((mkObj_carrier hf).trans (hfg.trans (mkObj_carrier hg).symm))) ≫
        rMor hg hh v hv =
      rMor he hh (u * v) (by
        have hL : GreenL f g := greenL_iff_leftPrincipalIdeal_eq.mpr hfg
        have huv : u * v = e * u * f * v * h := by
          calc u * v = (e * u * f) * (g * v * h) := by rw [hu, hv]
            _ = e * u * (f * g) * v * h := by simp only [mul_assoc]
            _ = e * u * f * v * h := by rw [hg.mul_eq_left_of_greenLLE hL.1]
        calc e * (u * v) * h = e * (e * u * f * v * h) * h := by rw [huv]
          _ = (e * e) * u * f * v * (h * h) := by simp only [mul_assoc]
          _ = e * u * f * v * h := by rw [he.eq, hh.eq]
          _ = u * v := huv.symm) := by
  refine Semigroup.LeftIdealCat.Hom.ext_val fun x ↦ ?_
  simp only [comp_toFun, rMor_toFun_coe, eqToHom_toFun_coe, mul_assoc]

/-- Whenever $S e \subseteq S f$, the inclusion morphism $j(S e, S f)$ equals $\rho(e, e, f)$
(1:1 recall of `LeftIdealCat.incl_mkObj_eq_rMor`, Section 1.1). -/
theorem incl_mkObj_eq_rMor {S : Type u} [Semigroup S] {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : subLE (mkObj he) (mkObj hf)) :
    incl h = rMor he hf e
      (by rw [he.eq]; exact hf.mul_eq_left_of_greenLLE ((subLE_mkObj_iff he hf).mp h)) :=
  Semigroup.LeftIdealCat.incl_mkObj_eq_rMor he hf h

/-- For any regular semigroup $S$, Nambooripad's category $\mathcal{L}(S)$ of principal left
ideals is a normal category (Section 1.1). -/
@[expose, instance_reducible]
noncomputable def normalCategory_leftIdealCat (S : Type u) [Semigroup S] [IsRegularSemigroup S] :
    NormalCategory (LeftIdealCat S) :=
  Semigroup.instNormalCategoryLeftIdealCat (S := S)

end TranslationsAndLeftIdealCat

/-! ### 2. Categories with Normal Factorization and Uniqueness of Normal Factorizations -/

section NormalFacCategorySection

/-- Every normal category is a category with normal factorization (Definition 1.1). -/
instance (priority := 100) NormalCategory.toNormalFacCategory (C : Type u) [Category.{v} C]
    [inst : NormalCategory C] : NormalFacCategory C where
  toSubobjectCategory := inst.toSubobjectCategory
  splitIncl := split_incl
  hasNormalFac := has_normal_fac

namespace NormalFacCategory

/-- The inclusion functor $j : (vC, \le) \to C$ mapping each subobject inclusion $a \le b$ to the
inclusion morphism $j(a, b) : a \to b$ (Definition 1.1(2)). -/
@[expose] def inclFunctor (C : Type u) [Category.{v} C] [NormalFacCategory C] :
    SubobjectOrder C ⥤ C where
  obj x := ofSubobjectOrder x
  map f := incl (subobjectOrder_le_iff.mp (leOfHom f))
  map_id _ := incl_self (C := C) _
  map_comp _ _ := (incl_comp (C := C) _ _).symm

section FactorizationTheory

variable {C : Type u} [Category.{v} C] [NormalFacCategory C]

/-- Every morphism $f : a \to b$ in a category with normal factorization admits an epi-inclusion
factorization $f = p \gg j(d, b)$ with $p$ an epimorphism (Proposition 1.1). -/
theorem exists_canonical_fac {a b : C} (f : a ⟶ b) :
    ∃ d : C, ∃ hdb : subLE d b, ∃ p : a ⟶ d, Epi p ∧ p ≫ incl hdb = f := by
  obtain ⟨c, d, q, u, hdb, hq, hu, rfl⟩ := hasNormalFac f
  have _ : Epi q := hq.epi
  exact ⟨d, hdb, q ≫ u, inferInstance, Category.assoc q u (incl hdb)⟩

/-- Uniqueness of epi-inclusion factorizations in any category with normal factorization: if
$p_1 \gg j(d_1, b) = p_2 \gg j(d_2, b)$ with $p_1, p_2$ epimorphisms, then $d_1 = d_2$ and
$p_1 = p_2$ up to `eqToHom` (Proposition 1.1). -/
theorem eq_of_epi_comp_incl {a b d₁ d₂ : C}
    (p₁ : a ⟶ d₁) [Epi p₁] (h₁ : subLE d₁ b)
    (p₂ : a ⟶ d₂) [Epi p₂] (h₂ : subLE d₂ b)
    (heq : p₁ ≫ incl h₁ = p₂ ≫ incl h₂) :
    ∃ hd : d₁ = d₂, p₁ ≫ eqToHom hd = p₂ := by
  obtain ⟨q₁, hq₁⟩ := splitIncl h₁
  obtain ⟨q₂, hq₂⟩ := splitIncl h₂
  have h12_comp : (incl h₁ ≫ q₂) ≫ incl h₂ = incl h₁ := by
    apply (cancel_epi p₁).mp
    calc p₁ ≫ (incl h₁ ≫ q₂) ≫ incl h₂
        = (p₁ ≫ incl h₁) ≫ q₂ ≫ incl h₂ := by simp only [Category.assoc]
      _ = (p₂ ≫ incl h₂) ≫ q₂ ≫ incl h₂ := by rw [heq]
      _ = p₂ ≫ (incl h₂ ≫ q₂) ≫ incl h₂ := by simp only [Category.assoc]
      _ = p₂ ≫ incl h₂ := by rw [hq₂, Category.id_comp]
      _ = p₁ ≫ incl h₁ := heq.symm
  have h21_comp : (incl h₂ ≫ q₁) ≫ incl h₁ = incl h₂ := by
    apply (cancel_epi p₂).mp
    calc p₂ ≫ (incl h₂ ≫ q₁) ≫ incl h₁
        = (p₂ ≫ incl h₂) ≫ q₁ ≫ incl h₁ := by simp only [Category.assoc]
      _ = (p₁ ≫ incl h₁) ≫ q₁ ≫ incl h₁ := by rw [heq]
      _ = p₁ ≫ (incl h₁ ≫ q₁) ≫ incl h₁ := by simp only [Category.assoc]
      _ = p₁ ≫ incl h₁ := by rw [hq₁, Category.id_comp]
      _ = p₂ ≫ incl h₂ := heq
  obtain ⟨h12, -⟩ := incl_of_comp h₁ h₂ (incl h₁ ≫ q₂) h12_comp
  obtain ⟨h21, -⟩ := incl_of_comp h₂ h₁ (incl h₂ ≫ q₁) h21_comp
  have hd : d₁ = d₂ := subLE_antisymm h12 h21
  refine ⟨hd, (comp_eqToHom_iff hd p₁ p₂).mpr ?_⟩
  apply (cancel_mono (incl h₁)).mp
  have hincl : eqToHom hd.symm ≫ incl h₁ = incl h₂ := by cases hd; simp
  rw [heq, Category.assoc, hincl]

/-- Uniqueness of the inclusion and epimorphic components in any normal factorization: if
$f = q_1 \gg u_1 \gg j(d_1, b) = q_2 \gg u_2 \gg j(d_2, b)$ are two normal factorizations of $f$
in a category with normal factorization, then $d_1 = d_2$, $j(d_1, b) = j(d_2, b)$, and
$q_1 \gg u_1 = q_2 \gg u_2$ up to `eqToHom` (Proposition 1.1). -/
theorem eq_of_normal_fac_eq {a b c₁ c₂ d₁ d₂ : C} {f : a ⟶ b}
    {q₁ : a ⟶ c₁} {u₁ : c₁ ⟶ d₁} {h₁ : subLE d₁ b}
    {q₂ : a ⟶ c₂} {u₂ : c₂ ⟶ d₂} {h₂ : subLE d₂ b}
    (hq₁ : IsRetraction q₁) (hu₁ : IsIso u₁) (hf₁ : f = q₁ ≫ u₁ ≫ incl h₁)
    (hq₂ : IsRetraction q₂) (hu₂ : IsIso u₂) (hf₂ : f = q₂ ≫ u₂ ≫ incl h₂) :
    ∃ hd : d₁ = d₂,
      incl h₁ = eqToHom hd ≫ incl h₂ ∧ (q₁ ≫ u₁) ≫ eqToHom hd = q₂ ≫ u₂ := by
  have _ : Epi q₁ := hq₁.epi; have _ : Epi q₂ := hq₂.epi
  have _ : IsIso u₁ := hu₁; have _ : IsIso u₂ := hu₂
  obtain ⟨hd, hqu⟩ := eq_of_epi_comp_incl (q₁ ≫ u₁) h₁ (q₂ ≫ u₂) h₂
    (by rw [Category.assoc, ← hf₁, hf₂, Category.assoc])
  exact ⟨hd, by subst hd; simp, hqu⟩

/-- The unique image object $\mathrm{im}(f)$ of a morphism $f : a \to b$ in a category with normal
factorization (Proposition 1.1). -/
@[expose] noncomputable def im {a b : C} (f : a ⟶ b) : C :=
  Classical.choose (exists_canonical_fac f)

/-- The image object `NormalFacCategory.im f` satisfies `subLE (im f) b` (Proposition 1.1). -/
theorem im_subLE {a b : C} (f : a ⟶ b) : subLE (im f) b :=
  (Classical.choose_spec (exists_canonical_fac f)).1

/-- The canonical epimorphic component $f^\circ : a \to \mathrm{im}(f)$ of $f : a \to b$ in a
category with normal factorization (Proposition 1.1). -/
@[expose] noncomputable def epiPart {a b : C} (f : a ⟶ b) : a ⟶ im f :=
  Classical.choose (Classical.choose_spec (exists_canonical_fac f)).2

/-- The epimorphic component `NormalFacCategory.epiPart f` is an epimorphism (Proposition 1.1). -/
instance epi_epiPart {a b : C} (f : a ⟶ b) : Epi (epiPart f) :=
  (Classical.choose_spec (Classical.choose_spec (exists_canonical_fac f)).2).1

/-- Canonical factorization identity in a category with normal factorization:
$f^\circ \gg j(\mathrm{im}(f), b) = f$ (Proposition 1.1). -/
@[reassoc (attr := simp)]
theorem epiPart_comp_incl {a b : C} (f : a ⟶ b) :
    epiPart f ≫ incl (im_subLE f) = f :=
  (Classical.choose_spec (Classical.choose_spec (exists_canonical_fac f)).2).2

/-- For any normal factorization $f = q \gg u \gg j(d, b)$ in a category with normal
factorization, the image $\mathrm{im}(f)$ coincides with $d$ (Proposition 1.1). -/
theorem im_eq_of_normal_fac {a b c d : C} {f : a ⟶ b} {q : a ⟶ c} {u : c ⟶ d} {hdb : subLE d b}
    (hq : IsRetraction q) (hu : IsIso u) (hf : f = q ≫ u ≫ incl hdb) :
    im f = d := by
  have _ : Epi q := hq.epi
  have _ : IsIso u := hu
  exact (eq_of_epi_comp_incl (epiPart f) (im_subLE f) (q ≫ u) hdb
    (by rw [epiPart_comp_incl, hf, Category.assoc])).1

/-- For any normal factorization $f = q \gg u \gg j(d, b)$ in a category with normal
factorization, the epimorphic component $f^\circ$ coincides with $q \gg u$ up to `eqToHom`
(Proposition 1.1). -/
theorem epiPart_eq_of_normal_fac {a b c d : C} {f : a ⟶ b} {q : a ⟶ c} {u : c ⟶ d}
    {hdb : subLE d b} (hq : IsRetraction q) (hu : IsIso u) (hf : f = q ≫ u ≫ incl hdb) :
    epiPart f ≫ eqToHom (im_eq_of_normal_fac hq hu hf) = q ≫ u := by
  have _ : Epi q := hq.epi
  have _ : IsIso u := hu
  exact (eq_of_epi_comp_incl (epiPart f) (im_subLE f) (q ≫ u) hdb
    (by rw [epiPart_comp_incl, hf, Category.assoc])).2

end FactorizationTheory

section NormalCategoryBridge

/-- In a normal category, `NormalFacCategory.im f` coincides with `Semigroup.im f`. -/
theorem im_eq_im {C : Type u} [Category.{v} C] [NormalCategory C] {a b : C} (f : a ⟶ b) :
    NormalFacCategory.im f = Semigroup.im f :=
  (im_eq_of_epi_comp_incl (NormalFacCategory.epiPart f) (NormalFacCategory.im_subLE f)
    (NormalFacCategory.epiPart_comp_incl f)).symm

/-- In a normal category, `NormalFacCategory.epiPart f` coincides with `Semigroup.epiPart f`
up to `eqToHom`. -/
theorem epiPart_eq_epiPart {C : Type u} [Category.{v} C] [NormalCategory C] {a b : C} (f : a ⟶ b) :
    NormalFacCategory.epiPart f ≫ eqToHom (NormalFacCategory.im_eq_im f) = Semigroup.epiPart f := by
  have h := epiPart_eq_of_epi_comp_incl (NormalFacCategory.epiPart f) (NormalFacCategory.im_subLE f)
    (NormalFacCategory.epiPart_comp_incl f)
  rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A category with normal factorization in which every object is the vertex of an idempotent
cone carries a `NormalCategory` structure extending the same `SubobjectCategory`
(Definition 1.3). -/
@[expose, instance_reducible]
def toNormalCategory {C : Type u} [Category.{v} C] [inst : NormalFacCategory C]
    (hcone : ∀ a : C, ∃ γ : Cone C, γ.vertex = a ∧ γ.app γ.vertex = 𝟙 γ.vertex) :
    NormalCategory C where
  toSubobjectCategory := inst.toSubobjectCategory
  split_incl := splitIncl
  has_normal_fac := hasNormalFac
  exists_idempotent_cone := hcone

end NormalCategoryBridge

end NormalFacCategory

/-- A category with subobjects `inst : SubobjectCategory C` extends to a `NormalCategory` if and
only if it extends to a `NormalFacCategory` and every object is the vertex of an idempotent cone
(Definition 1.3). -/
theorem nonempty_normalCategory_iff_normalFac_and_cones (C : Type u) [Category.{v} C]
    [inst : SubobjectCategory C] :
    (∃ hN : NormalCategory C, hN.toSubobjectCategory = inst) ↔
      (∃ hF : NormalFacCategory C, hF.toSubobjectCategory = inst) ∧
        ∀ a : C, ∃ γ : Cone C, γ.vertex = a ∧ γ.app γ.vertex = 𝟙 γ.vertex := by
  refine ⟨fun ⟨hN, hEq⟩ ↦ ?_, fun ⟨⟨hF, hEq⟩, hcone⟩ ↦ ?_⟩
  · subst hEq
    exact ⟨⟨NormalCategory.toNormalFacCategory C, rfl⟩, hN.exists_idempotent_cone⟩
  · subst hEq
    exact ⟨NormalFacCategory.toNormalCategory hcone, rfl⟩

/-- The normal category $\mathcal{L}(B)$ of a normal band can contain normal cones other than
principal cones (Section 1.1 remark): on `TwoLevelNormalBand`, there exists a cone $\delta$ not
equal to `principalCone x` for any $x$. -/
theorem exists_cone_not_principalCone :
    ∃ δ : Cone (LeftIdealCat TwoLevelNormalBand), ∀ x : TwoLevelNormalBand, δ ≠
      principalCone x := by
  obtain ⟨δ, _, hδ⟩ := exists_not_isStrongCone_twoLevelNormalBand
  exact ⟨δ, fun x hEq ↦ hδ (hEq ▸ IsNormalBand.isStrongCone_principalCone x)⟩

end NormalFacCategorySection

/-! ### 3. Yamada–Kimura Structure Theorem for Normal Bands (Section 1.2, Theorem 1.2) -/
section YamadaKimura

private lemma strongSemilattice_ext_sub {B : Type u} {Γ : Type v}
    [Semigroup B] [SemilatticeInf Γ] {E : Γ → Subsemigroup B}
    {Φ : StrongSemilatticeBundle Γ (fun α ↦ E α)} {α β : Γ} {s t : B}
    {hs : s ∈ E α} {ht : t ∈ E β} (hidx : α = β) (hval : s = t) :
    (⟨α, ⟨s, hs⟩⟩ : StrongSemilattice Φ) = ⟨β, ⟨t, ht⟩⟩ := by
  subst hidx; subst hval; rfl

/-- Cross-universe $(2) \Rightarrow (1)$ direction of the Yamada–Kimura structure theorem
(Theorem 1.2): any semigroup $B : \mathrm{Type}\ u$ admitting a disjoint set-union strong
semilattice decomposition $B = \bigcup_{\alpha \in \Gamma} E_\alpha$ into rectangular bands indexed
by a meet-semilattice $\Gamma : \mathrm{Type}\ v$ is a normal band. -/
theorem isNormalBand_of_strongSemilattice_decomp {B : Type u} {Γ : Type v}
    [Semigroup B] [SemilatticeInf Γ] (E : Γ → Subsemigroup B)
    (φ : ∀ ⦃α β : Γ⦄, β ≤ α → E α →ₙ* E β)
    (hDisj : ∀ ⦃α β : Γ⦄, α ≠ β → Disjoint (E α : Set B) (E β : Set B))
    (hUnion : (⋃ α : Γ, (E α : Set B)) = Set.univ)
    (hRect : ∀ α : Γ, IsRectangularBand (E α))
    (hId : ∀ (α : Γ) (x : E α), φ le_rfl x = x)
    (hComp : ∀ ⦃α β γ : Γ⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : E α),
      φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x)
    (hMul : ∀ ⦃α β : Γ⦄ ⦃a b : B⦄ (ha : a ∈ E α) (hb : b ∈ E β),
      a * b = (φ (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ : B) *
        (φ (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ : B)) :
    IsNormalBand B := by
  let Φ : StrongSemilatticeBundle Γ (fun α ↦ E α) :=
    { map := fun {_ _} h ↦ φ h
      map_refl := hId
      map_comp := fun {_ _ _} h₁ h₂ x ↦ hComp h₁ h₂ x }
  have hPart : IsSemilatticePartition E :=
    isSemilatticePartition_iff.mpr ⟨hDisj, Set.iUnion_eq_univ_iff.mp hUnion,
      fun _ _ _ _ ha hb ↦ by
        rw [hMul ha hb]
        exact (E _).mul_mem (φ (inf_le_left : _ ⊓ _ ≤ _) ⟨_, ha⟩).2
          (φ (inf_le_right : _ ⊓ _ ≤ _) ⟨_, hb⟩).2⟩
  let idxOf : B → Γ := fun s ↦ Classical.choose (hPart.exists_mem s)
  have hMem : ∀ s : B, s ∈ E (idxOf s) := fun s ↦ Classical.choose_spec (hPart.exists_mem s)
  let e : B ≃* StrongSemilattice Φ :=
    { toFun := fun s ↦ ⟨idxOf s, ⟨s, hMem s⟩⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨α, ⟨s, hs⟩⟩
        exact strongSemilattice_ext_sub (hPart.eq_of_mem (hMem s) hs) rfl
      map_mul' := fun a b ↦
        strongSemilattice_ext_sub
          (hPart.eq_of_mem (hMem (a * b)) (hPart.mul_mem (hMem a) (hMem b)))
          (hMul (hMem a) (hMem b)) }
  exact e.isNormalBand_iff.mpr (StrongSemilattice.isNormalBand_of_isRectangularBand Φ hRect)

/-- **Yamada–Kimura structure theorem (set-union formulation, Theorem 1.2)**: for a semigroup $B$,
the following three conditions are equivalent:
1. $B$ is a normal band ($a^2 = a$ and $a b c a = a c b a$);
2. $B$ is a disjoint union $B = \bigcup_{\alpha \in \Gamma} E_\alpha$ of rectangular bands indexed
   by a meet-semilattice $\Gamma$, with connecting homomorphisms
   $\phi_{\alpha, \beta} : E_\alpha \to_{\mathrm{n}*} E_\beta$ ($\beta \le \alpha$) satisfying
   $\phi_{\alpha, \alpha} = \mathrm{id}$,
   $\phi_{\beta, \gamma} \circ \phi_{\alpha, \beta} = \phi_{\alpha, \gamma}$, and
   $a b = \phi_{\alpha, \alpha \sqcap \beta}(a) \cdot \phi_{\beta, \alpha \sqcap \beta}(b)$
   for $a \in E_\alpha$, $b \in E_\beta$;
3. $B$ is a band satisfying $a b c d = a c b d$ for all $a, b, c, d \in B$. -/
theorem yamada_kimura_normalBand_tfae (B : Type u) [Semigroup B] :
    [IsNormalBand B,
     ∃ (Γ : Type u) (_ : SemilatticeInf Γ) (E : Γ → Subsemigroup B)
       (φ : ∀ ⦃α β : Γ⦄, β ≤ α → E α →ₙ* E β),
       (∀ ⦃α β : Γ⦄, α ≠ β → Disjoint (E α : Set B) (E β : Set B)) ∧
         (⋃ α : Γ, (E α : Set B)) = Set.univ ∧
         (∀ α : Γ, IsRectangularBand (E α)) ∧
         (∀ (α : Γ) (x : E α), φ le_rfl x = x) ∧
         (∀ ⦃α β γ : Γ⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : E α),
           φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x) ∧
         (∀ ⦃α β : Γ⦄ ⦃a b : B⦄ (ha : a ∈ E α) (hb : b ∈ E β),
           a * b = (φ (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ : B) *
             (φ (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ : B)),
     IsBand B ∧ ∀ a b c d : B, a * b * c * d = a * c * b * d].TFAE := by
  tfae_have 1 → 2 := fun h ↦ by
    rcases ((Semigroup.isNormalBand_tfae B).out 1 2).mp h with
      ⟨Γ, _, E, Φ, hPart, hRect, hMul⟩
    exact ⟨Γ, inferInstance, E, fun _ _ hle ↦ Φ.map hle,
      fun _ _ hne ↦ hPart.disjoint hne,
      Set.iUnion_eq_univ_iff.mpr fun s ↦ hPart.exists_mem s,
      hRect, Φ.map_refl, fun _ _ _ h₁ h₂ x ↦ Φ.map_comp h₁ h₂ x, hMul⟩
  tfae_have 2 → 1 := by
    rintro ⟨Γ, _, E, φ, hDisj, hUnion, hRect, hId, hComp, hMul⟩
    exact isNormalBand_of_strongSemilattice_decomp E φ hDisj hUnion hRect hId hComp hMul
  tfae_have 1 ↔ 3 := (Semigroup.isNormalBand_tfae B).out 1 3
  tfae_finish

/-- **Yamada–Kimura structure theorem (internal bundle formulation, Theorem 1.2)**: 1:1 recall of
`Semigroup.isNormalBand_tfae`. -/
theorem isNormalBand_tfae (B : Type u) [Semigroup B] :
    [IsNormalBand B,
     ∃ (Γ : Type u) (_ : SemilatticeInf Γ) (E : Γ → Subsemigroup B)
       (Φ : StrongSemilatticeBundle Γ (fun α ↦ E α)),
       IsSemilatticePartition E ∧ (∀ α : Γ, IsRectangularBand (E α)) ∧
         ∀ ⦃α β : Γ⦄ ⦃a b : B⦄ (ha : a ∈ E α) (hb : b ∈ E β),
           a * b = (Φ.map (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ : B) *
             (Φ.map (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ : B),
     IsBand B ∧ ∀ a b c d : B, a * b * c * d = a * c * b * d].TFAE :=
  Semigroup.isNormalBand_tfae B

end YamadaKimura

/-! ### 4. Strong Cones and Characterization of $\mathcal{L}(B)$ (Section 1.3, Theorem 1.3) -/

section StrongConesAndCharacterization

/-- Compatibility of every principal cone $\rho^x$ in $\mathcal{L}(B)$ with the canonical
isomorphism $\rho(a, a b, b)$ between isomorphic objects $B a \cong B b$ (Section 1.3). -/
theorem principalCone_app_iso {B : Type u} [Semigroup B] [IsNormalBand B] (x : B) {a b : B}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hIso : Nonempty (mkObj ha ≅ mkObj hb)) :
    (principalCone x).app (mkObj ha) =
      rMor ha hb (a * b)
          (by rw [← mul_assoc, IsNormalBand.mul_self, mul_assoc, IsNormalBand.mul_self]) ≫
        (principalCone x).app (mkObj hb) :=
  IsNormalBand.principalCone_app_iso x ha hb hIso

/-- Every principal cone $\rho^x$ in $\mathcal{L}(B)$ of a normal band $B$ is a strong cone
(Section 1.3, Definition 1.4). -/
theorem isStrongCone_principalCone {B : Type u} [Semigroup B] [IsNormalBand B] (x : B) :
    IsStrongCone (principalCone x) :=
  IsNormalBand.isStrongCone_principalCone x

/-- Every morphism in $\mathcal{L}(B)$ of a normal band $B$ admits a unique normal factorization
(Section 1.3). -/
theorem unique_normal_fac_leftIdealCat {B : Type u} [Semigroup B] [IsNormalBand B]
    {a b c₁ c₂ d₁ d₂ : LeftIdealCat B} {f : a ⟶ b}
    {q₁ : a ⟶ c₁} {u₁ : c₁ ⟶ d₁} {h₁ : subLE d₁ b}
    {q₂ : a ⟶ c₂} {u₂ : c₂ ⟶ d₂} {h₂ : subLE d₂ b}
    (hq₁ : IsRetraction q₁) (hu₁ : IsIso u₁) (hf₁ : f = q₁ ≫ u₁ ≫ incl h₁)
    (hq₂ : IsRetraction q₂) (hu₂ : IsIso u₂) (hf₂ : f = q₂ ≫ u₂ ≫ incl h₂) :
    ∃ (hc : c₁ = c₂) (hd : d₁ = d₂),
      q₁ ≫ eqToHom hc = q₂ ∧ eqToHom hc.symm ≫ u₁ ≫ eqToHom hd = u₂ :=
  IsNormalBand.unique_normal_fac_leftIdealCat hq₁ hu₁ hf₁ hq₂ hu₂ hf₂

/-- **Preenu–Rajan–Zeenath characterization** (Theorem 1.3): a small normal category $C$ is
isomorphic as a normal category to $\mathcal{L}(B)$ for some normal band $B$ if and only if $C$
satisfies (SC1), (SC2), and (SC3). -/
theorem exists_normalBand_normalCatIso_leftIdealCat_iff
    (C : Type u) [SmallCategory C] [NormalCategory C] :
    (HasUniqueIso C ∧ HasUniqueRetraction C ∧ HasStrongConeAtEveryObj C) ↔
      ∃ (B : Type u) (_ : Semigroup B),
        IsNormalBand B ∧ Nonempty (NormalCatIso C (LeftIdealCat B)) :=
  Semigroup.exists_normalBand_normalCatIso_leftIdealCat_iff C

end StrongConesAndCharacterization

/-! ### 5. Joint Intended-Domain Witness on `TwoLevelNormalBand` -/

section Witness

private lemma twoLevelTop_false_ne_true : twoLevelTop false ≠ twoLevelTop true := fun h ↦ by
  rw [twoLevelTop_def, twoLevelTop_def] at h
  exact Bool.false_ne_true
    (congrArg RightZeroSemigroup.val (StrongSemilattice.of_injective twoLevelBundle true h))

/-- Joint intended-domain witness on `TwoLevelNormalBand` instantiating `NormalFacCategory` and
`NormalCategory` on `LeftIdealCat TwoLevelNormalBand`, `IsNormalBand TwoLevelNormalBand` with its
Yamada–Kimura equivalents (2) and (3), conditions (SC1)–(SC3), two distinct isomorphic top objects
with a strong principal cone satisfying the isomorphism identity, and an explicit non-strong cone.
-/
theorem twoLevelNormalBand_preliminaries_witness :
    let ha := IsNormalBand.isIdempotentElem (twoLevelTop false)
    let hb := IsNormalBand.isIdempotentElem (twoLevelTop true)
    Nonempty (NormalFacCategory (LeftIdealCat TwoLevelNormalBand)) ∧
      Nonempty (NormalCategory (LeftIdealCat TwoLevelNormalBand)) ∧
      IsNormalBand TwoLevelNormalBand ∧
      (IsBand TwoLevelNormalBand ∧
        ∀ a b c d : TwoLevelNormalBand, a * b * c * d = a * c * b * d) ∧
      (∃ (Γ : Type) (_ : SemilatticeInf Γ) (E : Γ → Subsemigroup TwoLevelNormalBand)
        (φ : ∀ ⦃α β : Γ⦄, β ≤ α → E α →ₙ* E β),
        (∀ ⦃α β : Γ⦄, α ≠ β →
          Disjoint (E α : Set TwoLevelNormalBand) (E β : Set TwoLevelNormalBand)) ∧
          (⋃ α : Γ, (E α : Set TwoLevelNormalBand)) = Set.univ ∧
          (∀ α : Γ, IsRectangularBand (E α)) ∧
          (∀ (α : Γ) (x : E α), φ le_rfl x = x) ∧
          (∀ ⦃α β γ : Γ⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : E α),
            φ h₂ (φ h₁ x) = φ (h₂.trans h₁) x) ∧
          (∀ ⦃α β : Γ⦄ ⦃a b : TwoLevelNormalBand⦄ (ha : a ∈ E α) (hb : b ∈ E β),
            a * b = (φ (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ : TwoLevelNormalBand) *
              (φ (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ : TwoLevelNormalBand))) ∧
      HasUniqueIso (LeftIdealCat TwoLevelNormalBand) ∧
      HasUniqueRetraction (LeftIdealCat TwoLevelNormalBand) ∧
      HasStrongConeAtEveryObj (LeftIdealCat TwoLevelNormalBand) ∧
      (mkObj ha ≠ mkObj hb ∧
        Nonempty (mkObj ha ≅ mkObj hb) ∧
        IsStrongCone (principalCone (twoLevelBot true false)) ∧
        (principalCone (twoLevelBot true false)).app (mkObj ha) =
          rMor ha hb (twoLevelTop false * twoLevelTop true)
            (by rw [← mul_assoc, IsNormalBand.mul_self, mul_assoc, IsNormalBand.mul_self]) ≫
            (principalCone (twoLevelBot true false)).app (mkObj hb)) ∧
      (∃ δ : Cone (LeftIdealCat TwoLevelNormalBand), ¬ IsStrongCone δ) := by
  intro ha hb
  have hNB : IsNormalBand TwoLevelNormalBand := inferInstance
  have hIsoTop : Nonempty (mkObj ha ≅ mkObj hb) :=
    (IsNormalBand.nonempty_iso_mkObj_iff_greenJ ha hb).mpr
      (IsNormalBand.greenJ_iff.mpr ⟨rfl, rfl⟩)
  have hNeTop : mkObj ha ≠ mkObj hb := fun hEq ↦ by
    have hmul : twoLevelTop false * twoLevelTop true = twoLevelTop false :=
      (IsNormalBand.isBand.greenL_iff.mp ((mkObj_eq_mkObj_iff ha hb).mp hEq)).1
    rw [twoLevelTop_mul_twoLevelTop] at hmul
    exact twoLevelTop_false_ne_true hmul.symm
  obtain ⟨δ, _, hδ⟩ := exists_not_isStrongCone_twoLevelNormalBand
  exact ⟨⟨inferInstance⟩, ⟨normalCategory_leftIdealCat TwoLevelNormalBand⟩, hNB,
    ((yamada_kimura_normalBand_tfae TwoLevelNormalBand).out 1 3).mp hNB,
    ((yamada_kimura_normalBand_tfae TwoLevelNormalBand).out 1 2).mp hNB,
    IsNormalBand.hasUniqueIso_leftIdealCat,
    IsNormalBand.hasUniqueRetraction_leftIdealCat,
    IsNormalBand.hasStrongConeAtEveryObj_leftIdealCat,
    ⟨hNeTop, hIsoTop, IsNormalBand.isStrongCone_principalCone (twoLevelBot true false),
      IsNormalBand.principalCone_app_iso (twoLevelBot true false) ha hb hIsoTop⟩,
    ⟨δ, hδ⟩⟩

end Witness

end Papers.arxiv_2105_01135

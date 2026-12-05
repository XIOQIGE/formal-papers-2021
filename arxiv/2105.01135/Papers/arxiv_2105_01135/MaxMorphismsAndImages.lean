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

public import Papers.arxiv_2105_01135.HomPartialOrder

/-!
# Maximum Morphisms, Principal Cones, and Image Characterization in $\mathcal{L}(B)$

This module formalizes Sections 2.4–2.7, Theorem 2.9, and Theorem 2.10 of C. S. Preenu,
A. R. Rajan, and K. S. Zeenath, *Partial Order in the Normal Category Arising from Normal Bands*,
`arXiv:2105.01135v1` (`main.tex`), together with a concrete
non-degenerate intended-domain witness on `TwoLevelNormalBand`:

1. **Preservation of maximum morphisms (Sections 2.4–2.7, Propositions 2.4–2.7)**: proves that
   maximum elements of morphism sets in `LeftIdealCat B` are preserved by post-composition with
   isomorphisms (`isGreatest_comp_of_isIso`, `top_comp_of_isIso`), pre-composition with inclusions
   (`incl_comp_top`, `isGreatest_incl_comp`), post-composition with retractions
   (`isGreatest_comp_of_isRetraction`, `top_comp_of_isRetraction`), and post-composition with
   epimorphic parts `epiPart f` (`isGreatest_comp_epiPart`, `top_comp_epiPart`).
2. **Principal cones as families of maximum morphisms (Theorem 2.9)**: proves that every component
   `(principalCone a).app I` of a principal cone equals `⊤` (`principalCone_app_eq_top`), is
   greatest in its hom-set (`isGreatest_principalCone_app`), and restricts on `mkObj hb` to
   $r(b, b a, a)$ (`principalCone_app_mkObj_eq_rMor`).
3. **Normal factorization and image characterization of the morphism partial order (Theorem 2.10)**:
   constructs the explicit unique normal factorization
   $\rho(a, u, b) = \rho(a, u a, u a)\,\rho(u a, u, b u)\,\rho(b u, b u, b)$ with image
   $B(b u) = B u$ (`rMor_normal_fac_eq`) and proves that $f \le g \iff \mathrm{im}\,f \subseteq
   \mathrm{im}\,g$ (`hom_le_iff_im_subLE`, `rMor_le_rMor_iff_im_subset`).
4. **Concrete non-degenerate witness**: instantiates distinct isomorphic objects $I_0 \neq I_1$,
   a proper subobject $J_0 \subsetneq I_0$, and morphisms $f < g = \top$ in $I_0 \to I_1$ with
   `IsIso g`, `¬ IsIso f`, and $\mathrm{im}\,f \subsetneq \mathrm{im}\,g$ on `TwoLevelNormalBand`
   (`twoLevelNormalBand_homPartialOrder_witness`).

## Main declarations

- `Papers.arxiv_2105_01135.isGreatest_comp_of_isIso`,
  `Papers.arxiv_2105_01135.top_comp_of_isIso`.
- `Papers.arxiv_2105_01135.incl_comp_top`,
  `Papers.arxiv_2105_01135.isGreatest_incl_comp`.
- `Papers.arxiv_2105_01135.isGreatest_comp_of_isRetraction`,
  `Papers.arxiv_2105_01135.top_comp_of_isRetraction`.
- `Papers.arxiv_2105_01135.isGreatest_comp_epiPart`,
  `Papers.arxiv_2105_01135.top_comp_epiPart`.
- `Papers.arxiv_2105_01135.principalCone_app_eq_top`,
  `Papers.arxiv_2105_01135.isGreatest_principalCone_app`,
  `Papers.arxiv_2105_01135.principalCone_app_mkObj_eq_rMor`.
- `Papers.arxiv_2105_01135.rMor_normal_fac_eq`,
  `Papers.arxiv_2105_01135.hom_le_iff_im_subLE`,
  `Papers.arxiv_2105_01135.rMor_le_rMor_iff_im_subset`.
- `Papers.arxiv_2105_01135.twoLevelNormalBand_homPartialOrder_witness`.

## Source correspondence

C. S. Preenu, A. R. Rajan, and K. S. Zeenath, *Partial Order in the Normal Category Arising from
Normal Bands*, `arXiv:2105.01135v1` (2021), Section 2 (`main.tex`,
lines 159–245):

- Proposition 2.4 (``, lines 161–169): `isGreatest_comp_of_isIso`,
  `top_comp_of_isIso`.
- Proposition 2.5 (lines 170–178): `incl_comp_top`, `isGreatest_incl_comp`.
- Proposition 2.6 (``, lines 180–189): `isGreatest_comp_of_isRetraction`,
  `top_comp_of_isRetraction`.
- Proposition 2.7 (lines 192–198): `isGreatest_comp_epiPart`, `top_comp_epiPart`.
- Theorem 2.9 (lines 209–217): `principalCone_app_eq_top`, `isGreatest_principalCone_app`,
  `principalCone_app_mkObj_eq_rMor`.
- Theorem 2.10 (lines 219–244): `rMor_normal_fac_eq`, `hom_le_iff_im_subLE`,
  `rMor_le_rMor_iff_im_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01135

open CategoryTheory Semigroup LeftIdealCat
open scoped Papers.arxiv_2105_01135

universe u

private lemma mul_left_of_sandwich {B : Type u} [Semigroup B] [IsNormalBand B]
    {a b u : B} (hu : a * u * b = u) : a * u = u := by
  calc a * u = a * (a * u * b) := by rw [hu]
    _ = (a * a) * u * b := by simp only [mul_assoc]
    _ = u := by rw [IsNormalBand.mul_self, hu]

private lemma mul_right_of_sandwich {B : Type u} [Semigroup B] [IsNormalBand B]
    {a b u : B} (hu : a * u * b = u) : u * b = u := by
  calc u * b = (a * u * b) * b := by rw [hu]
    _ = a * u * (b * b) := by simp only [mul_assoc]
    _ = u := by rw [IsNormalBand.mul_self, hu]

private lemma greenL_gen_idealObj {B : Type u} [Semigroup B] [IsNormalBand B] (a : B) :
    GreenL (idealObj a).gen a :=
  greenL_iff_leftPrincipalIdeal_eq.mpr (idealObj a).carrier_eq_gen.symm

/-! ### 1. Preservation of Maximum Morphisms (Sections 2.4–2.7) -/

section MaxMorphismsPreservation

variable {B : Type u} [Semigroup B] [IsNormalBand B]

/-- Proposition 2.4: post-composition with an isomorphism `α : J ⟶ K` preserves the greatest
element of a morphism set in `LeftIdealCat B`. -/
theorem isGreatest_comp_of_isIso {I J K : LeftIdealCat B} {m : I ⟶ J}
    (hm : IsGreatest (Set.univ : Set (I ⟶ J)) m) (α : J ⟶ K) [IsIso α] :
    IsGreatest (Set.univ : Set (I ⟶ K)) (m ≫ α) := by
  refine ⟨trivial, fun f _ ↦ ?_⟩
  have h1 : f ≫ inv α ≤ m := hm.2 trivial
  calc f = (f ≫ inv α) ≫ α := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ ≤ m ≫ α := comp_le_comp_right h1 α

/-- Post-composing the maximum morphism `(⊤ : I ⟶ J)` with an isomorphism `α : J ⟶ K` yields
`(⊤ : I ⟶ K)`. -/
theorem top_comp_of_isIso {I J K : LeftIdealCat B} (α : J ⟶ K) [IsIso α] :
    (⊤ : I ⟶ J) ≫ α = ⊤ :=
  le_antisymm le_top
    ((isGreatest_comp_of_isIso ⟨trivial, fun f _ ↦ le_top (a := f)⟩ α).2 trivial)

/-- Proposition 2.5: pre-composing `(⊤ : J ⟶ K)` with an inclusion `incl h : I ⟶ J` yields
`(⊤ : I ⟶ K)`. -/
theorem incl_comp_top {I J K : LeftIdealCat B} (h : subLE I J) :
    incl h ≫ (⊤ : J ⟶ K) = ⊤ :=
  Hom.ext_val fun x ↦ by simp only [comp_toFun, incl_toFun_coe, top_toFun_coe]

/-- Pre-composition with an inclusion `incl h : I ⟶ J` preserves the greatest element of a
morphism set `J ⟶ K`. -/
theorem isGreatest_incl_comp {I J K : LeftIdealCat B} {m : J ⟶ K}
    (hm : IsGreatest (Set.univ : Set (J ⟶ K)) m) (h : subLE I J) :
    IsGreatest (Set.univ : Set (I ⟶ K)) (incl h ≫ m) := by
  have hm_top : m = ⊤ := le_antisymm le_top (hm.2 trivial)
  rw [hm_top, incl_comp_top h]
  exact ⟨trivial, fun f _ ↦ le_top (a := f)⟩

/-- Proposition 2.6: post-composition with a retraction `q : J ⟶ K` preserves the greatest
element of a morphism set `I ⟶ J`. -/
theorem isGreatest_comp_of_isRetraction {I J K : LeftIdealCat B} {m : I ⟶ J}
    (hm : IsGreatest (Set.univ : Set (I ⟶ J)) m) {q : J ⟶ K} (hq : IsRetraction q) :
    IsGreatest (Set.univ : Set (I ⟶ K)) (m ≫ q) := by
  obtain ⟨hKJ, hq_sec⟩ := hq
  refine ⟨trivial, fun f _ ↦ ?_⟩
  have h1 : f ≫ incl hKJ ≤ m := hm.2 trivial
  calc f = (f ≫ incl hKJ) ≫ q := by rw [Category.assoc, hq_sec, Category.comp_id]
    _ ≤ m ≫ q := comp_le_comp_right h1 q

/-- Post-composing `(⊤ : I ⟶ J)` with a retraction `q : J ⟶ K` yields `(⊤ : I ⟶ K)`. -/
theorem top_comp_of_isRetraction {I J K : LeftIdealCat B} {q : J ⟶ K} (hq : IsRetraction q) :
    (⊤ : I ⟶ J) ≫ q = ⊤ :=
  le_antisymm le_top
    ((isGreatest_comp_of_isRetraction ⟨trivial, fun f _ ↦ le_top (a := f)⟩ hq).2 trivial)

/-- Proposition 2.7: post-composition with the epimorphic component `epiPart f : J ⟶ im f` of
any morphism `f : J ⟶ K` preserves the greatest element of `I ⟶ J`. -/
theorem isGreatest_comp_epiPart {I J K : LeftIdealCat B} {m : I ⟶ J}
    (hm : IsGreatest (Set.univ : Set (I ⟶ J)) m) (f : J ⟶ K) :
    IsGreatest (Set.univ : Set (I ⟶ im f)) (m ≫ epiPart f) := by
  obtain ⟨c, d, q, u, hdb, hq, hu, hfac⟩ := has_normal_fac f
  have : Epi q := hq.epi
  have : IsIso u := hu
  have hqu_fac : (q ≫ u) ≫ incl hdb = f := by rw [Category.assoc, ← hfac]
  have hd : im f = d := im_eq_of_epi_comp_incl (q ≫ u) hdb hqu_fac
  have hepi : epiPart f = (q ≫ u) ≫ eqToHom hd.symm := by
    rw [← epiPart_eq_of_epi_comp_incl (q ≫ u) hdb hqu_fac, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  have h1 : IsGreatest (Set.univ : Set (I ⟶ c)) (m ≫ q) :=
    isGreatest_comp_of_isRetraction hm hq
  have h2 : IsGreatest (Set.univ : Set (I ⟶ d)) ((m ≫ q) ≫ u) :=
    isGreatest_comp_of_isIso h1 u
  have h3 : IsGreatest (Set.univ : Set (I ⟶ im f)) (((m ≫ q) ≫ u) ≫ eqToHom hd.symm) :=
    isGreatest_comp_of_isIso h2 (eqToHom hd.symm)
  have hm_eq : ((m ≫ q) ≫ u) ≫ eqToHom hd.symm = m ≫ epiPart f := by
    rw [hepi]; simp only [Category.assoc]
  rwa [hm_eq] at h3

/-- Post-composing `(⊤ : I ⟶ J)` with `epiPart f : J ⟶ im f` yields `(⊤ : I ⟶ im f)`. -/
theorem top_comp_epiPart {I J K : LeftIdealCat B} (f : J ⟶ K) :
    (⊤ : I ⟶ J) ≫ epiPart f = ⊤ :=
  le_antisymm le_top
    ((isGreatest_comp_epiPart ⟨trivial, fun g _ ↦ le_top (a := g)⟩ f).2 trivial)

end MaxMorphismsPreservation

/-! ### 2. Principal Cones and Image Characterization (Theorems 2.9 & 2.10) -/

section PrincipalConesAndImages

variable {B : Type u} [Semigroup B] [IsNormalBand B]

/-- Theorem 2.9: for every $a \in B$ and $I \in \mathcal{L}(B)$, the component
`(principalCone a).app I` equals the maximum morphism `⊤ : I ⟶ (principalCone a).vertex`. -/
theorem principalCone_app_eq_top (a : B) (I : LeftIdealCat B) :
    (principalCone a).app I = ⊤ :=
  Hom.ext_val fun x ↦ by
    rw [principalCone_app_toFun_coe, top_toFun_coe, principalCone_vertex]
    exact IsNormalBand.mul_eq_of_greenL x.1 (greenL_gen_idealObj a).symm

/-- Every component `(principalCone a).app I` of a principal cone is the greatest element in its
morphism set. -/
theorem isGreatest_principalCone_app (a : B) (I : LeftIdealCat B) :
    IsGreatest (Set.univ : Set (I ⟶ (principalCone a).vertex)) ((principalCone a).app I) := by
  rw [principalCone_app_eq_top]
  exact ⟨trivial, fun f _ ↦ le_top (a := f)⟩

/-- Explicit Nambooripad representation of `(principalCone a).app (mkObj hb)` as $r(b, b a, a)$
when $a, b \in E(B)$. -/
theorem principalCone_app_mkObj_eq_rMor {a b : B} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) :
    (principalCone a).app (mkObj hb) ≫
        eqToHom ((principalCone_vertex a).trans (idealObj_eq_mkObj_of_greenL ha (GreenL.refl a))) =
      rMor hb ha (b * a) (mul_sandwich_self b a) := by
  refine Hom.ext_val fun x ↦ ?_
  simp only [comp_toFun, eqToHom_toFun_coe, principalCone_app_toFun_coe, rMor_toFun_coe]
  rw [← mul_assoc, hb.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.2)]

/-- Theorem 2.10 (normal factorization): in `LeftIdealCat B` of a normal band $B$, every morphism
$r(a, u, b)$ factors normally as $r(a, u a, u a) \gg r(u a, u, b u) \gg \mathrm{incl}$, with
image `mkObj hh = idealObj u` for $g = u a$ and $h = b u$. -/
theorem rMor_normal_fac_eq {a b u : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hu : a * u * b = u) :
    ∃ (hg : IsIdempotentElem (u * a)) (hh : IsIdempotentElem (b * u))
      (hag : a * (u * a) * (u * a) = u * a) (hgu : (u * a) * u * (b * u) = u)
      (hsub : subLE (mkObj hh) (mkObj hb)),
      RegularLE (u * a) a ∧ RegularLE (b * u) b ∧
      GreenR u (u * a) ∧ GreenL u (b * u) ∧
      IsRetraction (rMor ha hg (u * a) hag) ∧
      IsIso (rMor hg hh u hgu) ∧
      rMor ha hb u hu = rMor ha hg (u * a) hag ≫ rMor hg hh u hgu ≫ incl hsub ∧
      im (rMor ha hb u hu) = mkObj hh ∧
      im (rMor ha hb u hu) = idealObj u := by
  have hau : a * u = u := mul_left_of_sandwich hu
  have hub : u * b = u := mul_right_of_sandwich hu
  have huu : u * u = u := IsNormalBand.mul_self u
  have hg : IsIdempotentElem (u * a) := by
    change (u * a) * (u * a) = u * a
    calc (u * a) * (u * a) = u * (a * u) * a := by simp only [mul_assoc]
      _ = u * a := by rw [hau, huu]
  have hh : IsIdempotentElem (b * u) := by
    change (b * u) * (b * u) = b * u
    calc (b * u) * (b * u) = b * (u * b) * u := by simp only [mul_assoc]
      _ = b * u * u := by rw [hub]
      _ = b * u := by rw [mul_assoc, huu]
  have hRga : RegularLE (u * a) a :=
    IsNormalBand.isBand.regularLE_iff.mpr
      ⟨by rw [mul_assoc, ha.eq], by rw [← mul_assoc, hau]⟩
  have hRhb : RegularLE (b * u) b :=
    IsNormalBand.isBand.regularLE_iff.mpr
      ⟨by rw [mul_assoc, hub], by rw [← mul_assoc, hb.eq]⟩
  have hRu : GreenR u (u * a) :=
    IsNormalBand.isBand.greenR_iff.mpr
      ⟨by rw [mul_assoc, hau, huu], by rw [← mul_assoc, huu]⟩
  have hLu : GreenL u (b * u) :=
    IsNormalBand.isBand.greenL_iff.mpr
      ⟨by rw [← mul_assoc, hub, huu], by rw [mul_assoc, huu]⟩
  have hag : a * (u * a) * (u * a) = u * a := by
    calc a * (u * a) * (u * a) = ((a * u) * a) * (u * a) := by simp only [mul_assoc]
      _ = (u * a) * (u * a) := by rw [hau]
      _ = u * a := hg.eq
  have hgu : (u * a) * u * (b * u) = u := by
    rw [(IsNormalBand.isBand.greenR_iff.mp hRu).1, (IsNormalBand.isBand.greenL_iff.mp hLu).1]
  have hsub : subLE (mkObj hh) (mkObj hb) :=
    (subLE_mkObj_iff hh hb).mpr (IsNormalBand.isBand.greenLLE_iff.mpr
      (IsNormalBand.isBand.regularLE_iff.mp hRhb).1)
  have hga : subLE (mkObj hg) (mkObj ha) :=
    (subLE_mkObj_iff hg ha).mpr (IsNormalBand.isBand.greenLLE_iff.mpr
      (IsNormalBand.isBand.regularLE_iff.mp hRga).1)
  have hq : IsRetraction (rMor ha hg (u * a) hag) := by
    refine ⟨hga, ?_⟩
    rw [incl_mkObj_eq_rMor hg ha hga, rMor_comp_rMor, ← rMor_self hg, rMor_eq_rMor_same_iff]
    exact hg.eq
  have hw : IsIso (rMor hg hh u hgu) := (isIso_rMor_iff hg hh hgu).mpr ⟨hRu, hLu⟩
  have hfac : rMor ha hb u hu = rMor ha hg (u * a) hag ≫ rMor hg hh u hgu ≫ incl hsub := by
    rw [incl_mkObj_eq_rMor hh hb hsub, rMor_comp_rMor, rMor_comp_rMor, rMor_eq_rMor_same_iff,
      ← mul_assoc (u * a), hgu]
  have : Epi (rMor ha hg (u * a) hag) := hq.epi
  have : Epi (rMor ha hg (u * a) hag ≫ rMor hg hh u hgu) := epi_comp _ _
  have him_mk : im (rMor ha hb u hu) = mkObj hh :=
    im_eq_of_epi_comp_incl (rMor ha hg (u * a) hag ≫ rMor hg hh u hgu) hsub
      (by rw [Category.assoc, ← hfac])
  exact ⟨hg, hh, hag, hgu, hsub, hRga, hRhb, hRu, hLu, hq, hw, hfac, him_mk,
    him_mk.trans (idealObj_eq_mkObj_of_greenL hh hLu).symm⟩

/-- Theorem 2.10: for any two morphisms $r(a, u, b), r(a, v, b) \in [B a, B b]$,
$r(a, u, b) \le r(a, v, b) \iff \mathrm{im}\,r(a, u, b) \subseteq \mathrm{im}\,r(a, v, b)$. -/
theorem rMor_le_rMor_iff_im_subset {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    {u v : B} (hu : a * u * b = u) (hv : a * v * b = v) :
    rMor ha hb u hu ≤ rMor ha hb v hv ↔
      (im (rMor ha hb u hu)).carrier ⊆ (im (rMor ha hb v hv)).carrier := by
  rw [rMor_le_rMor_iff ha hb hu hv, im_rMor_carrier ha hb hu, im_rMor_carrier ha hb hv,
    ← greenLLE_iff_leftPrincipalIdeal_subset]
  exact ⟨fun h ↦ IsNormalBand.isBand.greenLLE_iff.mpr (IsNormalBand.isBand.regularLE_iff.mp h).1,
    IsNormalBand.regularLE_of_sandwich_of_greenLLE hu hv⟩

/-- Theorem 2.10 (object-level form): for any two morphisms `f, g : I ⟶ J` in `LeftIdealCat B`,
$f \le g \iff \mathrm{im}\,f \subseteq \mathrm{im}\,g$. -/
theorem hom_le_iff_im_subLE {I J : LeftIdealCat B} {f g : I ⟶ J} :
    f ≤ g ↔ subLE (im f) (im g) := by
  obtain ⟨a, ha, rfl⟩ := I.exists_mkObj
  obtain ⟨b, hb, rfl⟩ := J.exists_mkObj
  rw [← rMor_homVal ha hb f, ← rMor_homVal ha hb g]
  exact rMor_le_rMor_iff_im_subset ha hb (homVal_spec ha hb f) (homVal_spec ha hb g)

end PrincipalConesAndImages

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

private lemma twoLevelTop_false_ne_true : twoLevelTop false ≠ twoLevelTop true := fun h ↦ by
  rw [twoLevelTop_def, twoLevelTop_def] at h
  exact Bool.false_ne_true
    (congrArg RightZeroSemigroup.val (StrongSemilattice.of_injective twoLevelBundle true h))

private lemma twoLevelTop_ne_twoLevelBot (r l r' : Bool) :
    twoLevelTop r ≠ twoLevelBot l r' := fun h ↦ by
  rw [twoLevelTop_def, twoLevelBot_def] at h
  exact Bool.false_ne_true.symm (congrArg StrongSemilattice.idx h)

/-- Concrete non-degenerate intended-domain witness on `LeftIdealCat TwoLevelNormalBand`:
distinct isomorphic objects `I₀ ≠ I₁`, a proper subobject `J₀ ≤ I₀` (`J₀ ≠ I₀`), and morphisms
`f < g = ⊤` in `I₀ ⟶ I₁` with `g` an isomorphism, `f` not an isomorphism, and strictly nested
images `im f ≤ im g` with `im f ≠ im g`. -/
theorem twoLevelNormalBand_homPartialOrder_witness :
    ∃ (I₀ I₁ J₀ : LeftIdealCat TwoLevelNormalBand),
      I₀ ≠ I₁ ∧ Nonempty (I₀ ≅ I₁) ∧ subLE J₀ I₀ ∧ J₀ ≠ I₀ ∧
        ∃ (f g : I₀ ⟶ I₁),
          f < g ∧ g = ⊤ ∧ IsIso g ∧ ¬ IsIso f ∧ subLE (im f) (im g) ∧ im f ≠ im g := by
  let a := twoLevelTop false
  let b := twoLevelTop true
  let c := twoLevelBot false false
  let u := twoLevelBot false true
  have ha : IsIdempotentElem a := IsNormalBand.isIdempotentElem a
  have hb : IsIdempotentElem b := IsNormalBand.isIdempotentElem b
  have hc : IsIdempotentElem c := IsNormalBand.isIdempotentElem c
  let I₀ : LeftIdealCat TwoLevelNormalBand := mkObj ha
  let I₁ : LeftIdealCat TwoLevelNormalBand := mkObj hb
  let J₀ : LeftIdealCat TwoLevelNormalBand := mkObj hc
  have hNe : I₀ ≠ I₁ := fun hEq ↦ by
    have hmul : a * b = a :=
      (IsNormalBand.isBand.greenL_iff.mp ((mkObj_eq_mkObj_iff ha hb).mp hEq)).1
    simp only [a, b, twoLevelTop_mul_twoLevelTop] at hmul
    exact twoLevelTop_false_ne_true hmul.symm
  have hIso : Nonempty (I₀ ≅ I₁) :=
    (IsNormalBand.nonempty_iso_mkObj_iff_greenJ ha hb).mpr
      (IsNormalBand.greenJ_iff.mpr ⟨rfl, rfl⟩)
  have hsubJ : subLE J₀ I₀ :=
    (subLE_mkObj_iff hc ha).mpr (IsNormalBand.isBand.greenLLE_iff.mpr rfl)
  have hNeJ : J₀ ≠ I₀ := fun hEq ↦ by
    have hmul : a * c = a :=
      (IsNormalBand.isBand.greenL_iff.mp ((mkObj_eq_mkObj_iff hc ha).mp hEq)).2
    simp only [a, c, twoLevelTop_mul_twoLevelBot] at hmul
    exact twoLevelTop_ne_twoLevelBot false false false hmul.symm
  have hu : a * u * b = u := by
    simp only [a, b, u, twoLevelTop_mul_twoLevelBot, twoLevelBot_mul_twoLevelTop]
  let f : I₀ ⟶ I₁ := rMor ha hb u hu
  let g : I₀ ⟶ I₁ := rMor ha hb (a * b) (mul_sandwich_self a b)
  have hg_top : g = ⊤ := (top_mkObj_eq_rMor ha hb).symm
  have hg_iso : IsIso g := IsNormalBand.isIso_rMor_mul_of_iso ha hb hIso
  have hle : f ≤ g :=
    (rMor_le_rMor_iff_mul ha hb hu (mul_sandwich_self a b)).mpr ⟨rfl, rfl⟩
  have hnle : ¬ g ≤ f := fun hgf ↦ by
    have hmul := ((rMor_le_rMor_iff_mul ha hb (mul_sandwich_self a b) hu).mp hgf).1
    simp only [a, b, u, twoLevelTop_mul_twoLevelTop, twoLevelTop_mul_twoLevelBot] at hmul
    exact twoLevelTop_ne_twoLevelBot true false true hmul.symm
  have hlt : f < g := lt_iff_le_not_ge.mpr ⟨hle, hnle⟩
  have hf_niso : ¬ IsIso f := fun hf_iso ↦ by
    have heq := IsNormalBand.isIso_rMor_eq_mul ha hb hu hf_iso
    simp only [a, b, u, twoLevelTop_mul_twoLevelTop] at heq
    exact twoLevelTop_ne_twoLevelBot true false true heq.symm
  have him_sub : subLE (im f) (im g) := hom_le_iff_im_subLE.mp hle
  have him_ne : im f ≠ im g := fun him_eq ↦
    hnle (hom_le_iff_im_subLE.mpr (him_eq ▸ subLE_refl (im g)))
  exact ⟨I₀, I₁, J₀, hNe, hIso, hsubJ, hNeJ, f, g, hlt, hg_top, hg_iso, hf_niso, him_sub, him_ne⟩

end Witness

end Papers.arxiv_2105_01135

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

public import Papers.arxiv_2105_01135.Defs

/-!
# Partial Order on Morphism Sets in the Normal Category of a Normal Band

This module formalizes Sections 2.1–2.3 and 2.8 of C. S. Preenu, A. R. Rajan, and K. S. Zeenath,
*Partial Order in the Normal Category Arising from Normal Bands*, `arXiv:2105.01135v1`
(`main.tex`), establishing the partial order on the morphism sets
$[B a, B b]$ of Nambooripad's normal category $\mathcal{L}(B)$ of principal left ideals of a
normal band $B$:

1. **Partial order on morphism sets (Section 2.1, Theorem 2.1)**: proves generator-independence
   `homLE_rMor_iff`, equips every hom-set `I ⟶ J` with `PartialOrder (I ⟶ J)` (scoped to
   `Papers.arxiv_2105_01135`), establishes the order isomorphisms `homOrderIsoIic` and
   `homOrderIsoIicObj` identifying $[B a, B b]$ with the principal order ideal
   $\omega(a b) = \mathrm{Set.Iic}\,(a b)$ in `BandOrder B`, and records `isLowerSet_Iic_mul`.
2. **Maximum elements and unique isomorphisms (Sections 2.2 & 2.8, Propositions 2.2 & 2.8)**:
   constructs `maxHom I J` (realizing $\rho(a, a b, b)$ on `mkObj ha ⟶ mkObj hb`), equips every
   hom-set with `OrderTop (I ⟶ J)` (scoped to `Papers.arxiv_2105_01135`), proves the existence
   and exact formula of maximum morphisms, and proves that $\rho(a, a b, b)$ is the unique
   isomorphism whenever $B a \cong B b$.
3. **Compatibility with composition (Section 2.3, Proposition 2.3)**: proves monotonicity of
   composition on both sides (`comp_le_comp_right`, `comp_le_comp_left`, `comp_le_comp`) and
   their explicit `rMor` forms.

## Main declarations

- `Papers.arxiv_2105_01135.mul_sandwich_self`,
  `Papers.arxiv_2105_01135.homLE_rMor_iff`,
  `Papers.arxiv_2105_01135.homLE_rMor_iff_mul`,
  `Papers.arxiv_2105_01135.instPartialOrderHom`,
  `Papers.arxiv_2105_01135.le_iff_homLE`,
  `Papers.arxiv_2105_01135.rMor_le_rMor_iff`,
  `Papers.arxiv_2105_01135.rMor_le_rMor_iff_mul`,
  `Papers.arxiv_2105_01135.homOrderIsoIic`,
  `Papers.arxiv_2105_01135.homOrderIsoIic_apply`,
  `Papers.arxiv_2105_01135.homOrderIsoIic_symm_apply`,
  `Papers.arxiv_2105_01135.homOrderIsoIicObj`,
  `Papers.arxiv_2105_01135.isLowerSet_Iic_mul`.
- `Papers.arxiv_2105_01135.maxHom`,
  `Papers.arxiv_2105_01135.maxHom_def`,
  `Papers.arxiv_2105_01135.maxHom_toFun_coe`,
  `Papers.arxiv_2105_01135.maxHom_mkObj_eq_rMor`,
  `Papers.arxiv_2105_01135.le_maxHom`,
  `Papers.arxiv_2105_01135.instOrderTopHom`,
  `Papers.arxiv_2105_01135.top_eq_maxHom`,
  `Papers.arxiv_2105_01135.top_toFun_coe`,
  `Papers.arxiv_2105_01135.top_mkObj_eq_rMor`,
  `Papers.arxiv_2105_01135.exists_isGreatest_hom`,
  `Papers.arxiv_2105_01135.isGreatest_rMor_mul`,
  `Papers.arxiv_2105_01135.isIso_rMor_mul_unique`,
  `Papers.arxiv_2105_01135.existsUnique_isIso_hom`.
- `Papers.arxiv_2105_01135.comp_le_comp_right`,
  `Papers.arxiv_2105_01135.comp_le_comp_left`,
  `Papers.arxiv_2105_01135.comp_le_comp`,
  `Papers.arxiv_2105_01135.rMor_comp_le_rMor_comp_right`,
  `Papers.arxiv_2105_01135.rMor_comp_le_rMor_comp_left`.

## Source correspondence

C. S. Preenu, A. R. Rajan, and K. S. Zeenath, *Partial Order in the Normal Category Arising from
Normal Bands*, `arXiv:2105.01135v1` (2021), Section 2 (`main.tex`,
lines 127–208):

- Theorem 2.1 (lines 128–134): `homLE_rMor_iff`, `instPartialOrderHom`, `rMor_le_rMor_iff`,
  `homOrderIsoIic`, `homOrderIsoIicObj`, `isLowerSet_Iic_mul`.
- Proposition 2.2 (lines 137–144): `maxHom`, `le_maxHom`, `instOrderTopHom`,
  `exists_isGreatest_hom`.
- Proposition 2.3 (``, lines 147–157): `comp_le_comp_right`,
  `comp_le_comp_left`, `comp_le_comp`, `rMor_comp_le_rMor_comp_right`,
  `rMor_comp_le_rMor_comp_left`.
- Proposition 2.8 (``, lines 201–208) and remark (line 208):
  `maxHom_mkObj_eq_rMor`, `top_mkObj_eq_rMor`, `isGreatest_rMor_mul`, `isIso_rMor_mul_unique`,
  `existsUnique_isIso_hom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01135

open CategoryTheory Semigroup LeftIdealCat

universe u

/-! ### 1. Partial Order on Morphism Sets (Section 2.1) -/

private lemma greenL_gen_mkObj {B : Type u} [Semigroup B] {a : B} (ha : IsIdempotentElem a) :
    GreenL (mkObj ha).gen a :=
  (mkObj_eq_mkObj_iff (mkObj ha).isIdempotentElem_gen ha).mp (mkObj ha).mkObj_gen

section NormalBandHomOrder

variable {B : Type u} [Semigroup B] [IsNormalBand B]

private lemma mul_left_of_sandwich {a b u : B} (hu : a * u * b = u) : a * u = u := by
  calc a * u = a * (a * u * b) := by rw [hu]
    _ = (a * a) * u * b := by simp only [mul_assoc]
    _ = u := by rw [IsNormalBand.mul_self, hu]

private lemma mul_right_of_sandwich {a b u : B} (hu : a * u * b = u) : u * b = u := by
  calc u * b = (a * u * b) * b := by rw [hu]
    _ = a * u * (b * b) := by simp only [mul_assoc]
    _ = u := by rw [IsNormalBand.mul_self, hu]

/-- In a normal band $B$, every product $a b$ satisfies the sandwich identity
$a (a b) b = a b$. -/
theorem mul_sandwich_self (a b : B) : a * (a * b) * b = a * b := by
  rw [← mul_assoc, IsNormalBand.mul_self, mul_assoc, IsNormalBand.mul_self]

/-- Generator-independent characterization of `homLE` on Nambooripad morphisms `rMor` in a normal
band: `homLE (rMor ha hb u hu) (rMor ha hb v hv)` holds iff `RegularLE u v`. -/
theorem homLE_rMor_iff {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    {u v : B} (hu : a * u * b = u) (hv : a * v * b = v) :
    homLE (rMor ha hb u hu) (rMor ha hb v hv) ↔ RegularLE u v := by
  rw [homLE_iff, rMor_toFun_coe, rMor_toFun_coe, coe_genMem]
  have hag : a * (mkObj ha).gen = a := (IsNormalBand.isBand.greenL_iff.mp (greenL_gen_mkObj ha)).2
  refine ⟨fun h ↦ ?_, fun h ↦ IsNormalBand.regularLE_mul_left (mkObj ha).gen h⟩
  have h' := IsNormalBand.regularLE_mul_left a h
  rwa [← mul_assoc, hag, mul_left_of_sandwich hu, ← mul_assoc, hag, mul_left_of_sandwich hv] at h'

/-- Multiplicative characterization of `homLE` on Nambooripad morphisms `rMor` in a normal band:
`homLE (rMor ha hb u hu) (rMor ha hb v hv)` holds iff $u v = u \land v u = u$. -/
theorem homLE_rMor_iff_mul {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    {u v : B} (hu : a * u * b = u) (hv : a * v * b = v) :
    homLE (rMor ha hb u hu) (rMor ha hb v hv) ↔ u * v = u ∧ v * u = u :=
  (homLE_rMor_iff ha hb hu hv).trans IsNormalBand.isBand.regularLE_iff

/-- Natural partial order on the morphism set `I ⟶ J` in `LeftIdealCat B` for a normal band $B$,
induced by `Papers.arxiv_2105_01135.homLE`. -/
scoped instance instPartialOrderHom (I J : LeftIdealCat B) :
    PartialOrder (I ⟶ J) where
  le := homLE
  le_refl f := RegularLE.refl (IsNormalBand.isRegular B) (f.toFun I.genMem).1
  le_trans _ _ _ h₁ h₂ := RegularLE.trans (IsNormalBand.isRegular B) h₁ h₂
  le_antisymm f g h₁ h₂ := Hom.ext_val fun x ↦ by
    rw [toFun_coe_eq_mul_genMem f x, toFun_coe_eq_mul_genMem g x, RegularLE.antisymm h₁ h₂]

open scoped Papers.arxiv_2105_01135

/-- Equivalence between `f ≤ g` in `I ⟶ J` and `homLE f g`. -/
theorem le_iff_homLE {I J : LeftIdealCat B} {f g : I ⟶ J} : f ≤ g ↔ homLE f g := Iff.rfl

/-- Characterization of the morphism partial order on `rMor`:
$r(a, u, b) \le r(a, v, b)$ iff `RegularLE u v`. -/
theorem rMor_le_rMor_iff {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    {u v : B} (hu : a * u * b = u) (hv : a * v * b = v) :
    rMor ha hb u hu ≤ rMor ha hb v hv ↔ RegularLE u v :=
  homLE_rMor_iff ha hb hu hv

/-- Multiplicative characterization of the morphism partial order on `rMor`:
$r(a, u, b) \le r(a, v, b)$ iff $u v = u \land v u = u$. -/
theorem rMor_le_rMor_iff_mul {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    {u v : B} (hu : a * u * b = u) (hv : a * v * b = v) :
    rMor ha hb u hu ≤ rMor ha hb v hv ↔ u * v = u ∧ v * u = u :=
  homLE_rMor_iff_mul ha hb hu hv

/-- Order isomorphism identifying the morphism set $[B a, B b]$ in `LeftIdealCat B` with the
principal order ideal $\mathrm{Set.Iic}\,(a b)$ of `BandOrder B`. -/
@[expose] def homOrderIsoIic (a b : B) :
    (mkObj (IsNormalBand.isIdempotentElem a) ⟶ mkObj (IsNormalBand.isIdempotentElem b)) ≃o
      Set.Iic (toBandOrder (a * b)) where
  toFun f :=
    ⟨toBandOrder (homVal (IsNormalBand.isIdempotentElem a) (IsNormalBand.isIdempotentElem b) f),
      Set.mem_Iic.mpr
        (bandOrder_le_iff.mpr (IsNormalBand.sandwich_iff_regularLE_mul.mp (homVal_spec _ _ f)))⟩
  invFun x :=
    rMor (IsNormalBand.isIdempotentElem a) (IsNormalBand.isIdempotentElem b) (ofBandOrder x.1)
      (IsNormalBand.sandwich_iff_regularLE_mul.mpr
        (bandOrder_le_iff.mp (by simpa only [toBandOrder_ofBandOrder] using Set.mem_Iic.mp x.2)))
  left_inv f := rMor_homVal _ _ f
  right_inv x := Subtype.ext <| by
    change toBandOrder (homVal _ _ (rMor _ _ (ofBandOrder x.1) _)) = x.1
    rw [homVal_rMor, toBandOrder_ofBandOrder]
  map_rel_iff' {f g} := by
    change toBandOrder (homVal _ _ f) ≤ toBandOrder (homVal _ _ g) ↔ f ≤ g
    rw [bandOrder_le_iff]
    conv_rhs => rw [← rMor_homVal (IsNormalBand.isIdempotentElem a)
      (IsNormalBand.isIdempotentElem b) f,
      ← rMor_homVal (IsNormalBand.isIdempotentElem a) (IsNormalBand.isIdempotentElem b) g]
    exact (rMor_le_rMor_iff _ _ _ _).symm

@[simp, grind =]
theorem homOrderIsoIic_apply (a b : B)
    (f : mkObj (IsNormalBand.isIdempotentElem a) ⟶ mkObj (IsNormalBand.isIdempotentElem b)) :
    (homOrderIsoIic a b f : BandOrder B) =
      toBandOrder (homVal (IsNormalBand.isIdempotentElem a) (IsNormalBand.isIdempotentElem b) f) :=
  rfl

@[simp, grind =]
theorem homOrderIsoIic_symm_apply (a b : B) (x : Set.Iic (toBandOrder (a * b))) :
    (homOrderIsoIic a b).symm x =
      rMor (IsNormalBand.isIdempotentElem a) (IsNormalBand.isIdempotentElem b) (ofBandOrder x.1)
        (IsNormalBand.sandwich_iff_regularLE_mul.mpr
          (bandOrder_le_iff.mp
            (by simpa only [toBandOrder_ofBandOrder] using Set.mem_Iic.mp x.2))) :=
  rfl

/-- Order isomorphism identifying `I ⟶ J` for arbitrary objects `I J : LeftIdealCat B` with the
principal order ideal $\mathrm{Set.Iic}\,(I.\mathrm{gen} \cdot J.\mathrm{gen})$ of `BandOrder B`. -/
@[expose] noncomputable def homOrderIsoIicObj (I J : LeftIdealCat B) :
    (I ⟶ J) ≃o Set.Iic (toBandOrder (I.gen * J.gen)) :=
  ((fun {I₁ I₂ J₁ J₂ : LeftIdealCat B} (hI : I₁ = I₂) (hJ : J₁ = J₂) ↦
      (by
        subst hI
        subst hJ
        exact OrderIso.refl _ : (I₁ ⟶ J₁) ≃o (I₂ ⟶ J₂)))
    I.mkObj_gen.symm J.mkObj_gen.symm).trans (homOrderIsoIic I.gen J.gen)

/-- The principal order ideal $\mathrm{Set.Iic}\,(a b)$ in `BandOrder B` is a lower set. -/
theorem isLowerSet_Iic_mul (a b : B) : IsLowerSet (Set.Iic (toBandOrder (a * b))) :=
  IsLowerSet.Iic _

/-! ### 2. Maximum Elements and Unique Isomorphisms (Sections 2.2 & 2.8) -/

/-- The maximum morphism in `I ⟶ J` in `LeftIdealCat B` for a normal band $B$, defined via
$r(I.\mathrm{gen}, I.\mathrm{gen} \cdot J.\mathrm{gen}, J.\mathrm{gen})$. -/
@[expose] noncomputable def maxHom (I J : LeftIdealCat B) : I ⟶ J :=
  eqToHom I.mkObj_gen.symm ≫
    rMor I.isIdempotentElem_gen J.isIdempotentElem_gen (I.gen * J.gen)
      (mul_sandwich_self I.gen J.gen) ≫
    eqToHom J.mkObj_gen

/-- Definitional unfolding of `Papers.arxiv_2105_01135.maxHom`. -/
lemma maxHom_def (I J : LeftIdealCat B) :
    maxHom I J =
      eqToHom I.mkObj_gen.symm ≫
        rMor I.isIdempotentElem_gen J.isIdempotentElem_gen (I.gen * J.gen)
          (mul_sandwich_self I.gen J.gen) ≫
        eqToHom J.mkObj_gen := rfl

@[simp, grind =]
theorem maxHom_toFun_coe (I J : LeftIdealCat B) (x : I.carrier) :
    ((maxHom I J).toFun x).1 = x.1 * J.gen := by
  simp only [maxHom, comp_toFun, eqToHom_toFun_coe, rMor_toFun_coe]
  rw [← mul_assoc, I.mul_gen_eq x]

/-- Exact formula for `maxHom` between `mkObj ha` and `mkObj hb`: it equals $r(a, a b, b)$. -/
theorem maxHom_mkObj_eq_rMor {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    maxHom (mkObj ha) (mkObj hb) = rMor ha hb (a * b) (mul_sandwich_self a b) := by
  refine Hom.ext_val fun x ↦ ?_
  rw [maxHom_toFun_coe, rMor_toFun_coe, IsNormalBand.mul_eq_of_greenL x.1 (greenL_gen_mkObj hb),
    ← mul_assoc, ha.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.2)]

/-- Every morphism `f : I ⟶ J` lies below `maxHom I J` in the natural partial order. -/
theorem le_maxHom {I J : LeftIdealCat B} (f : I ⟶ J) : f ≤ maxHom I J := by
  rw [le_iff_homLE, homLE_iff, maxHom_toFun_coe, coe_genMem,
    ← IsNormalBand.sandwich_iff_regularLE_mul]
  have hl : I.gen * (f.toFun I.genMem).1 = (f.toFun I.genMem).1 := by
    simpa only [coe_genMem] using (toFun_coe_eq_mul_genMem f I.genMem).symm
  rw [hl, J.mul_gen_eq (f.toFun I.genMem)]

/-- Top-element order structure on `I ⟶ J` in `LeftIdealCat B` with maximum `maxHom I J`. -/
noncomputable scoped instance instOrderTopHom (I J : LeftIdealCat B) :
    OrderTop (I ⟶ J) where
  top := maxHom I J
  le_top := le_maxHom

/-- Identification of `⊤ : I ⟶ J` with `maxHom I J`. -/
theorem top_eq_maxHom (I J : LeftIdealCat B) : (⊤ : I ⟶ J) = maxHom I J := rfl

/-- Action of the top morphism `⊤ : I ⟶ J` on elements of `I.carrier`. -/
theorem top_toFun_coe (I J : LeftIdealCat B) (x : I.carrier) :
    ((⊤ : I ⟶ J).toFun x).1 = x.1 * J.gen :=
  maxHom_toFun_coe I J x

/-- Exact formula for the top morphism in `mkObj ha ⟶ mkObj hb`: $\top = r(a, a b, b)$. -/
theorem top_mkObj_eq_rMor {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    (⊤ : mkObj ha ⟶ mkObj hb) = rMor ha hb (a * b) (mul_sandwich_self a b) :=
  maxHom_mkObj_eq_rMor ha hb

/-- Every morphism set `I ⟶ J` in `LeftIdealCat B` has a greatest element. -/
theorem exists_isGreatest_hom (I J : LeftIdealCat B) :
    ∃ m : I ⟶ J, IsGreatest (Set.univ : Set (I ⟶ J)) m :=
  ⟨⊤, trivial, fun f _ ↦ le_top (a := f)⟩

/-- The morphism $r(a, a b, b)$ is the greatest element of `mkObj ha ⟶ mkObj hb`. -/
theorem isGreatest_rMor_mul {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    IsGreatest (Set.univ : Set (mkObj ha ⟶ mkObj hb))
      (rMor ha hb (a * b) (mul_sandwich_self a b)) := by
  rw [← top_mkObj_eq_rMor ha hb]
  exact ⟨trivial, fun f _ ↦ le_top (a := f)⟩

private lemma eq_rMor_mul_of_isIso {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (α : mkObj ha ⟶ mkObj hb) (hα : IsIso α) :
    α = rMor ha hb (a * b) (mul_sandwich_self a b) := by
  set u := homVal ha hb α
  have hu := homVal_spec ha hb α
  have hα_eq : rMor ha hb u hu = α := rMor_homVal ha hb α
  have ⟨hRa, _⟩ := (isIso_rMor_iff ha hb hu).mp (hα_eq.symm ▸ hα)
  have hu_eq : u = a * b := by
    rw [IsNormalBand.mul_eq_of_greenR hRa.symm b, mul_right_of_sandwich hu]
  rw [← hα_eq, rMor_eq_rMor_same_iff]
  exact hu_eq

/-- Whenever `mkObj ha` and `mkObj hb` are isomorphic in `LeftIdealCat B`, $r(a, a b, b)$ is an
isomorphism and is the unique isomorphism from `mkObj ha` to `mkObj hb`. -/
theorem isIso_rMor_mul_unique {a b : B} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hiso : Nonempty (mkObj ha ≅ mkObj hb)) :
    IsIso (rMor ha hb (a * b) (mul_sandwich_self a b)) ∧
      ∀ α : mkObj ha ⟶ mkObj hb, IsIso α →
        α = rMor ha hb (a * b) (mul_sandwich_self a b) := by
  obtain ⟨e⟩ := hiso
  have he : e.hom = rMor ha hb (a * b) (mul_sandwich_self a b) :=
    eq_rMor_mul_of_isIso ha hb e.hom inferInstance
  exact ⟨he ▸ inferInstance, fun α hα ↦ eq_rMor_mul_of_isIso ha hb α hα⟩

/-- Between any two isomorphic objects in `LeftIdealCat B`, there is a unique isomorphism. -/
theorem existsUnique_isIso_hom {I J : LeftIdealCat B} (hiso : Nonempty (I ≅ J)) :
    ∃! α : I ⟶ J, IsIso α := by
  obtain ⟨a, ha, rfl⟩ := I.exists_mkObj
  obtain ⟨b, hb, rfl⟩ := J.exists_mkObj
  exact ⟨rMor ha hb (a * b) (mul_sandwich_self a b), isIso_rMor_mul_unique ha hb hiso⟩

/-! ### 3. Compatibility with Composition (Section 2.3) -/

/-- Post-composition in `LeftIdealCat B` is monotone with respect to the morphism partial order. -/
theorem comp_le_comp_right {I J K : LeftIdealCat B} {f g : I ⟶ J} (hfg : f ≤ g) (h : J ⟶ K) :
    f ≫ h ≤ g ≫ h := by
  rw [le_iff_homLE, homLE_iff, comp_toFun, comp_toFun,
    toFun_coe_eq_mul_genMem h (f.toFun I.genMem), toFun_coe_eq_mul_genMem h (g.toFun I.genMem)]
  exact IsNormalBand.regularLE_mul_right hfg (h.toFun J.genMem).1

/-- Pre-composition in `LeftIdealCat B` is monotone with respect to the morphism partial order. -/
theorem comp_le_comp_left {I J K : LeftIdealCat B} (k : K ⟶ I) {f g : I ⟶ J} (hfg : f ≤ g) :
    k ≫ f ≤ k ≫ g := by
  rw [le_iff_homLE, homLE_iff, comp_toFun, comp_toFun,
    toFun_coe_eq_mul_genMem f (k.toFun K.genMem), toFun_coe_eq_mul_genMem g (k.toFun K.genMem)]
  exact IsNormalBand.regularLE_mul_left (k.toFun K.genMem).1 hfg

/-- Composition in `LeftIdealCat B` is monotone in both arguments. -/
theorem comp_le_comp {I J K : LeftIdealCat B} {f₁ f₂ : I ⟶ J} {g₁ g₂ : J ⟶ K}
    (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) : f₁ ≫ g₁ ≤ f₂ ≫ g₂ :=
  le_trans (comp_le_comp_right hf g₁) (comp_le_comp_left f₂ hg)

/-- Right compatibility of the partial order on `rMor`:
$r(a, u, b) \le r(a, v, b) \implies r(a, u, b) \gg r(b, w, c) \le r(a, v, b) \gg r(b, w, c)$. -/
theorem rMor_comp_le_rMor_comp_right {a b c : B} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) (hc : IsIdempotentElem c) {u v w : B}
    (hu : a * u * b = u) (hv : a * v * b = v) (hw : b * w * c = w)
    (huv : rMor ha hb u hu ≤ rMor ha hb v hv) :
    rMor ha hb u hu ≫ rMor hb hc w hw ≤ rMor ha hb v hv ≫ rMor hb hc w hw :=
  comp_le_comp_right huv (rMor hb hc w hw)

/-- Left compatibility of the partial order on `rMor`:
$r(a, u, b) \le r(a, v, b) \implies r(d, x, a) \gg r(a, u, b) \le r(d, x, a) \gg r(a, v, b)$. -/
theorem rMor_comp_le_rMor_comp_left {a b d : B} (ha : IsIdempotentElem a)
    (hb : IsIdempotentElem b) (hd : IsIdempotentElem d) {u v x : B}
    (hu : a * u * b = u) (hv : a * v * b = v) (hx : d * x * a = x)
    (huv : rMor ha hb u hu ≤ rMor ha hb v hv) :
    rMor hd ha x hx ≫ rMor ha hb u hu ≤ rMor hd ha x hx ≫ rMor ha hb v hv :=
  comp_le_comp_left (rMor hd ha x hx) huv

end NormalBandHomOrder

end Papers.arxiv_2105_01135

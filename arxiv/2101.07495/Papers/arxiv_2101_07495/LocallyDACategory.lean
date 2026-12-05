module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.Defs

import Mathlib.Data.Fintype.Basic

/-!
# Locally-`DA` Finite Categories and Green's Stability (`arXiv:2101.07495`, Section 4)

Under standard Lean axioms, this module formalizes finite categories `FinCat`, their local
endomorphism monoids `endMon C p`, categorical Green's preorders (`LeRCat`, `LeLCat`, `LeJCat`),
and categorical Green's stability when every local endomorphism monoid belongs to `DA`
(`eqRCat_of_leRCat_of_leJCat`, `eqLCat_of_leLCat_of_leJCat`, `eq_of_eqRCat_of_eqLCat`,
`greens_cat_da_R`, `greens_cat_da_L`), providing the algebraic foundation for Almeida's locality
theorem for `DA` (`isLocal_da`).
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib

/-- Small finite category used in the derived-category proof of `IsLocal MonoidVariety.da`. -/
structure FinCat where
  /-- Type of objects of the finite category. -/
  Ob : Type
  instFinOb : Finite Ob
  /-- Type of morphisms of the finite category. -/
  Mor : Type
  instFinMor : Finite Mor
  /-- Source object of a morphism. -/
  src : Mor → Ob
  /-- Target object of a morphism. -/
  dst : Mor → Ob
  /-- Identity morphism at an object. -/
  idMor : Ob → Mor
  id_src : ∀ p, src (idMor p) = p
  id_dst : ∀ p, dst (idMor p) = p
  /-- Composition of compatible morphisms `f` and `g` (`dst f = src g`). -/
  comp : ∀ (f g : Mor), dst f = src g → Mor
  comp_src : ∀ f g h, src (comp f g h) = src f
  comp_dst : ∀ f g h, dst (comp f g h) = dst g
  id_comp : ∀ (p : Ob) (f : Mor) (h : dst (idMor p) = src f), comp (idMor p) f h = f
  comp_id : ∀ (f : Mor) (p : Ob) (h : dst f = src (idMor p)), comp f (idMor p) h = f
  comp_assoc : ∀ (f g k : Mor) (hfg : dst f = src g) (hgk : dst g = src k),
    comp (comp f g hfg) k ((comp_dst f g hfg).trans hgk) =
      comp f (comp g k hgk) (hfg.trans (comp_src g k hgk).symm)

private lemma comp_congr_left {C : FinCat} {f₁ f₂ g : C.Mor} (hf : f₁ = f₂)
    (h₁ : C.dst f₁ = C.src g) (h₂ : C.dst f₂ = C.src g) :
    C.comp f₁ g h₁ = C.comp f₂ g h₂ := by
  subst hf; rfl

private lemma comp_congr_right {C : FinCat} {f g₁ g₂ : C.Mor} (hg : g₁ = g₂)
    (h₁ : C.dst f = C.src g₁) (h₂ : C.dst f = C.src g₂) :
    C.comp f g₁ h₁ = C.comp f g₂ h₂ := by
  subst hg; rfl

private lemma comp_congr {C : FinCat} {f₁ f₂ g₁ g₂ : C.Mor} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : C.dst f₁ = C.src g₁) (h₂ : C.dst f₂ = C.src g₂) :
    C.comp f₁ g₁ h₁ = C.comp f₂ g₂ h₂ := by
  subst hf; subst hg; rfl

/-- Local endomorphism monoid `C(p, p)` at object `p` of a finite category `C`. -/
abbrev endMon (C : FinCat) (p : C.Ob) : Type :=
  {f : C.Mor // C.src f = p ∧ C.dst f = p}

instance instFiniteEndMon (C : FinCat) (p : C.Ob) : Finite (endMon C p) :=
  have _ : Finite C.Mor := C.instFinMor
  Subtype.finite

instance instMonoidEndMon (C : FinCat) (p : C.Ob) : Monoid (endMon C p) where
  one := ⟨C.idMor p, C.id_src p, C.id_dst p⟩
  mul a b := ⟨C.comp a.1 b.1 (a.2.2.trans b.2.1.symm),
    (C.comp_src _ _ _).trans a.2.1, (C.comp_dst _ _ _).trans b.2.2⟩
  one_mul a := Subtype.ext (C.id_comp p a.1 _)
  mul_one a := Subtype.ext (C.comp_id a.1 p _)
  mul_assoc a b c := Subtype.ext (C.comp_assoc a.1 b.1 c.1 _ _)

/-- Green's `≤_R` preorder on morphisms of `C` (`f₁ = f₂ ∘ g`). -/
@[expose]
def LeRCat (C : FinCat) (f₁ f₂ : C.Mor) : Prop :=
  ∃ (g : C.Mor) (h : C.dst f₂ = C.src g), f₁ = C.comp f₂ g h

/-- Green's `R`-equivalence on morphisms of `C`. -/
@[expose]
def EqRCat (C : FinCat) (f₁ f₂ : C.Mor) : Prop :=
  LeRCat C f₁ f₂ ∧ LeRCat C f₂ f₁

/-- Strict Green's `<_R` relation on morphisms of `C` (`f₁ <_R f₂`). -/
@[expose]
def LtRCat (C : FinCat) (f₂ f₁ : C.Mor) : Prop :=
  LeRCat C f₁ f₂ ∧ ¬ EqRCat C f₁ f₂

/-- Green's `≤_L` preorder on morphisms of `C` (`f₁ = g ∘ f₂`). -/
@[expose]
def LeLCat (C : FinCat) (f₁ f₂ : C.Mor) : Prop :=
  ∃ (g : C.Mor) (h : C.dst g = C.src f₂), f₁ = C.comp g f₂ h

/-- Green's `L`-equivalence on morphisms of `C`. -/
@[expose]
def EqLCat (C : FinCat) (f₁ f₂ : C.Mor) : Prop :=
  LeLCat C f₁ f₂ ∧ LeLCat C f₂ f₁

/-- Strict Green's `<_L` relation on morphisms of `C` (`f₁ <_L f₂`). -/
@[expose]
def LtLCat (C : FinCat) (f₂ f₁ : C.Mor) : Prop :=
  LeLCat C f₁ f₂ ∧ ¬ EqLCat C f₁ f₂

/-- Green's `≤_J` two-sided preorder on morphisms of `C` (`f₁ = g₁ ∘ f₂ ∘ g₂`). -/
@[expose]
def LeJCat (C : FinCat) (f₁ f₂ : C.Mor) : Prop :=
  ∃ (g₁ g₂ : C.Mor) (h₁ : C.dst g₁ = C.src f₂) (h₂ : C.dst (C.comp g₁ f₂ h₁) = C.src g₂),
    f₁ = C.comp (C.comp g₁ f₂ h₁) g₂ h₂

theorem leRCat_refl (C : FinCat) (f : C.Mor) : LeRCat C f f :=
  ⟨C.idMor (C.dst f), (C.id_src _).symm, (C.comp_id f _ _).symm⟩

theorem leRCat_trans {C : FinCat} {a b c : C.Mor}
    (hab : LeRCat C a b) (hbc : LeRCat C b c) : LeRCat C a c := by
  rcases hab with ⟨g₁, h₁, rfl⟩
  rcases hbc with ⟨g₂, h₂, rfl⟩
  exact ⟨C.comp g₂ g₁ ((C.comp_dst c g₂ h₂).symm.trans h₁),
    h₂.trans (C.comp_src _ _ _).symm, C.comp_assoc c g₂ g₁ h₂ _⟩

theorem leLCat_refl (C : FinCat) (f : C.Mor) : LeLCat C f f :=
  ⟨C.idMor (C.src f), C.id_dst _, (C.id_comp _ f _).symm⟩

theorem leLCat_trans {C : FinCat} {a b c : C.Mor}
    (hab : LeLCat C a b) (hbc : LeLCat C b c) : LeLCat C a c := by
  rcases hab with ⟨g₁, h₁, rfl⟩
  rcases hbc with ⟨g₂, h₂, rfl⟩
  refine ⟨C.comp g₁ g₂ (h₁.trans (C.comp_src g₂ c h₂)),
    (C.comp_dst _ _ _).trans h₂, ?_⟩
  exact (C.comp_assoc g₁ g₂ c _ h₂).symm

theorem leJCat_refl (C : FinCat) (f : C.Mor) : LeJCat C f f := by
  refine ⟨C.idMor (C.src f), C.idMor (C.dst f), C.id_dst _, ?_, ?_⟩
  · rw [C.comp_dst, C.id_src]
  · rw [C.comp_id]
    exact (C.id_comp _ f _).symm

theorem leJCat_trans {C : FinCat} {a b c : C.Mor}
    (hab : LeJCat C a b) (hbc : LeJCat C b c) : LeJCat C a c := by
  rcases hab with ⟨p₁, q₁, hp₁, hq₁, rfl⟩
  rcases hbc with ⟨p₂, q₂, hp₂, hq₂, rfl⟩
  have h1 : C.dst p₁ = C.src p₂ := by rw [hp₁, C.comp_src, C.comp_src]
  have h2 : C.dst q₂ = C.src q₁ := by rw [← hq₁, C.comp_dst, C.comp_dst]
  let P := C.comp p₁ p₂ h1
  let Q := C.comp q₂ q₁ h2
  have hPc : C.dst P = C.src c := (C.comp_dst _ _ _).trans hp₂
  have hPQ : C.dst (C.comp P c hPc) = C.src Q := by
    rw [C.comp_dst, C.comp_src]; exact (C.comp_dst p₂ c hp₂).symm.trans hq₂
  refine ⟨P, Q, hPc, hPQ, ?_⟩
  have ha1 : C.comp p₁ (C.comp (C.comp p₂ c hp₂) q₂ hq₂) hp₁ =
      C.comp (C.comp P c hPc) q₂ ((C.comp_dst P c hPc).trans
        ((C.comp_dst p₂ c hp₂).symm.trans hq₂)) := by
    have hfg0 : C.dst p₁ = C.src (C.comp p₂ c hp₂) := h1.trans (C.comp_src p₂ c hp₂).symm
    refine (C.comp_assoc p₁ (C.comp p₂ c hp₂) q₂ hfg0 hq₂).symm.trans ?_
    exact comp_congr_left (C.comp_assoc p₁ p₂ c h1 hp₂).symm _
      ((C.comp_dst P c hPc).trans ((C.comp_dst p₂ c hp₂).symm.trans hq₂))
  exact (comp_congr_left ha1 hq₁ ((C.comp_dst _ _ _).trans h2)).trans
    (C.comp_assoc (C.comp P c hPc) q₂ q₁
      ((C.comp_dst P c hPc).trans ((C.comp_dst p₂ c hp₂).symm.trans hq₂)) h2)

theorem leJCat_of_leRCat {C : FinCat} {a b : C.Mor} (h : LeRCat C a b) : LeJCat C a b := by
  rcases h with ⟨g, hg, rfl⟩
  refine ⟨C.idMor (C.src b), g, C.id_dst _, ?_, ?_⟩
  · rw [C.comp_dst]; exact hg
  · exact comp_congr_left (C.id_comp _ b _).symm hg _

theorem leJCat_of_leLCat {C : FinCat} {a b : C.Mor} (h : LeLCat C a b) : LeJCat C a b := by
  rcases h with ⟨g, hg, rfl⟩
  refine ⟨g, C.idMor (C.dst b), hg, ?_, ?_⟩
  · rw [C.comp_dst, C.id_src]
  · exact (C.comp_id _ _ _).symm

private def actRight {C : FinCat} (u : C.Mor) (z : endMon C (C.dst u)) : C.Mor :=
  C.comp u z.1 z.2.1.symm

private lemma actRight_one {C : FinCat} (u : C.Mor) : actRight u 1 = u :=
  C.comp_id u _ _

private lemma actRight_mul {C : FinCat} (u : C.Mor) (z₁ z₂ : endMon C (C.dst u)) :
    actRight u (z₁ * z₂) =
      C.comp (actRight u z₁) z₂.1 (((C.comp_dst _ _ _).trans z₁.2.2).trans z₂.2.1.symm) :=
  (C.comp_assoc u z₁.1 z₂.1 _ _).symm

private lemma actRight_fix_pow {C : FinCat} {u : C.Mor} {z : endMon C (C.dst u)}
    (hz : actRight u z = u) : ∀ m : ℕ, actRight u (z ^ m) = u
  | 0 => actRight_one u
  | m + 1 => by
    rw [pow_succ]
    refine (actRight_mul u (z ^ m) z).trans ?_
    exact (comp_congr_left (actRight_fix_pow hz m) _ z.2.1.symm).trans hz

private lemma sandwich_pow_eq {C : FinCat} {u : C.Mor}
    (zL : endMon C (C.src u)) (zR : endMon C (C.dst u))
    (hfix : C.comp (C.comp zL.1 u zL.2.2) zR.1
      ((C.comp_dst _ _ _).trans zR.2.1.symm) = u) :
    ∀ m : ℕ, C.comp (C.comp (zL ^ m).1 u (zL ^ m).2.2) (zR ^ m).1
      ((C.comp_dst _ _ _).trans (zR ^ m).2.1.symm) = u
  | 0 => by
    have h0L : (zL ^ 0).1 = C.idMor (C.src u) := rfl
    have h0R : (zR ^ 0).1 = C.idMor (C.dst u) := rfl
    refine (comp_congr (comp_congr h0L rfl (zL ^ 0).2.2 (C.id_dst (C.src u))) h0R _
      ((C.comp_dst (C.idMor (C.src u)) u (C.id_dst (C.src u))).trans
        (C.id_src (C.dst u)).symm)).trans ?_
    rw [C.comp_id]
    exact C.id_comp (C.src u) u (C.id_dst (C.src u))
  | m + 1 => by
    have ih := sandwich_pow_eq zL zR hfix m
    have hL_conn : C.dst zL.1 = C.src (zL ^ m).1 := zL.2.2.trans (zL ^ m).2.1.symm
    have hzRm_zR : C.dst (zR ^ m).1 = C.src zR.1 := (zR ^ m).2.2.trans zR.2.1.symm
    have hL : (zL ^ (m + 1)).1 = C.comp zL.1 (zL ^ m).1 hL_conn := by
      rw [pow_succ']; rfl
    have hR : (zR ^ (m + 1)).1 = C.comp (zR ^ m).1 zR.1 hzRm_zR := by
      rw [pow_succ]; rfl
    let A₁ := C.comp (zL ^ m).1 u (zL ^ m).2.2
    let B₁ := C.comp (zR ^ m).1 zR.1 hzRm_zR
    have hzLA₁ : C.dst zL.1 = C.src A₁ :=
      zL.2.2.trans ((C.comp_src (zL ^ m).1 u (zL ^ m).2.2).trans (zL ^ m).2.1).symm
    have hA₁B₁ : C.dst A₁ = C.src B₁ :=
      ((C.comp_dst (zL ^ m).1 u (zL ^ m).2.2).trans (zR ^ m).2.1.symm).trans
        (C.comp_src (zR ^ m).1 zR.1 hzRm_zR).symm
    have step1 : C.comp (zL ^ (m + 1)).1 u (zL ^ (m + 1)).2.2 = C.comp zL.1 A₁ hzLA₁ :=
      (comp_congr_left hL (zL ^ (m + 1)).2.2
        ((C.comp_dst zL.1 (zL ^ m).1 hL_conn).trans (zL ^ m).2.2)).trans
        (C.comp_assoc zL.1 (zL ^ m).1 u hL_conn (zL ^ m).2.2)
    refine (comp_congr step1 hR ((C.comp_dst _ _ _).trans (zR ^ (m + 1)).2.1.symm)
      ((C.comp_dst zL.1 A₁ hzLA₁).trans hA₁B₁)).trans ?_
    refine (C.comp_assoc zL.1 A₁ B₁ hzLA₁ hA₁B₁).trans ?_
    have hA₁zRm : C.dst A₁ = C.src (zR ^ m).1 :=
      (C.comp_dst (zL ^ m).1 u (zL ^ m).2.2).trans (zR ^ m).2.1.symm
    have inner : C.comp A₁ B₁ hA₁B₁ = C.comp u zR.1 zR.2.1.symm :=
      (C.comp_assoc A₁ (zR ^ m).1 zR.1 hA₁zRm hzRm_zR).symm.trans
        (comp_congr_left ih ((C.comp_dst A₁ (zR ^ m).1 hA₁zRm).trans hzRm_zR) zR.2.1.symm)
    refine (comp_congr_right inner (hzLA₁.trans (C.comp_src A₁ B₁ hA₁B₁).symm)
      (zL.2.2.trans (C.comp_src u zR.1 zR.2.1.symm).symm)).trans ?_
    exact (C.comp_assoc zL.1 u zR.1 zL.2.2 zR.2.1.symm).symm.trans hfix

theorem eqRCat_of_leRCat_of_leJCat {C : FinCat}
    (hDA : ∀ p : C.Ob, IsDA (endMon C p)) {u v : C.Mor}
    (hR : LeRCat C u v) (hJ : LeJCat C v u) : EqRCat C u v := by
  classical
  refine ⟨hR, ?_⟩
  rcases hR with ⟨g, hg, rfl⟩
  rcases hJ with ⟨p, q, hp, hq, hv_eq⟩
  have hp_src : C.src p = C.src v := by
    have := congrArg C.src hv_eq
    rw [C.comp_src, C.comp_src] at this
    exact this.symm
  have hp_dst : C.dst p = C.src v := hp.trans (C.comp_src v g hg)
  have hq_dst : C.dst q = C.dst v := by
    have := congrArg C.dst hv_eq
    rw [C.comp_dst] at this
    exact this.symm
  have hgq_conn : C.dst g = C.src q :=
    (C.comp_dst v g hg).symm.trans ((C.comp_dst _ _ _).symm.trans hq)
  let zL : endMon C (C.src v) := ⟨p, hp_src, hp_dst⟩
  let zR : endMon C (C.dst v) :=
    ⟨C.comp g q hgq_conn, (C.comp_src _ _ _).trans hg.symm, (C.comp_dst _ _ _).trans hq_dst⟩
  have hfix : C.comp (C.comp zL.1 v zL.2.2) zR.1 ((C.comp_dst _ _ _).trans zR.2.1.symm) = v := by
    have hp_vgq : C.dst p = C.src (C.comp (C.comp v g hg) q ((C.comp_dst v g hg).trans hgq_conn)) :=
      hp_dst.trans ((C.comp_src _ _ _).trans (C.comp_src v g hg)).symm
    refine (C.comp_assoc p v (C.comp g q hgq_conn) hp_dst zR.2.1.symm).trans ?_
    refine (comp_congr_right (C.comp_assoc v g q hg hgq_conn).symm _ hp_vgq).trans ?_
    exact (C.comp_assoc p (C.comp v g hg) q hp
      ((C.comp_dst p (C.comp v g hg) hp).symm.trans hq)).symm.trans hv_eq.symm
  let _ : Finite (endMon C (C.src v)) := instFiniteEndMon C (C.src v)
  let _ : Finite (endMon C (C.dst v)) := instFiniteEndMon C (C.dst v)
  let ω := Semigroup.idempotentPower (endMon C (C.src v)) *
    Semigroup.idempotentPower (endMon C (C.dst v))
  have hωR : zR ^ ω * zR = zR ^ ω := by
    have hposL := Semigroup.idempotentPower_pos (endMon C (C.src v))
    have haperR := (hDA (C.dst v)).isAperiodic zR
    have hidemR := isIdempotentElem_pow_idempotentPower zR
    have hpow_mul : zR ^ ω = zR ^ Semigroup.idempotentPower (endMon C (C.dst v)) := by
      dsimp [ω]; rw [Nat.mul_comm, pow_mul]
      exact pow_eq_self_of_isIdempotentElem hidemR hposL
    rw [hpow_mul, ← pow_succ, ← haperR]
  have hsand := sandwich_pow_eq zL zR hfix ω
  have hsand_conn : C.dst (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) = C.src (zR ^ ω).1 :=
    (C.comp_dst (zL ^ ω).1 v (zL ^ ω).2.2).trans (zR ^ ω).2.1.symm
  have hstep : C.comp v zR.1 zR.2.1.symm = v := by
    have h1 := congrArg (fun w : C.Mor ↦
      if h : C.dst w = C.src zR.1 then some (C.comp w zR.1 h) else none) hsand
    have hd1 : C.dst (C.comp (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) =
        C.src zR.1 := by
      rw [C.comp_dst]; exact (zR ^ ω).2.2.trans zR.2.1.symm
    have hd2 : C.dst v = C.src zR.1 := zR.2.1.symm
    simp only [hd1, hd2, ↓reduceDIte, Option.some.injEq] at h1
    have h2 : C.comp (C.comp (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) zR.1 hd1 =
        v := by
      refine (C.comp_assoc (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1 zR.1
        hsand_conn ((zR ^ ω).2.2.trans zR.2.1.symm)).trans ?_
      exact (comp_congr_right (congrArg Subtype.val hωR) _ hsand_conn).trans hsand
    exact (h2.symm.trans h1).symm
  refine ⟨q, (C.comp_dst p (C.comp v g hg) hp).symm.trans hq, ?_⟩
  exact ((C.comp_assoc v g q hg hgq_conn).trans hstep).symm

theorem eqLCat_of_leLCat_of_leJCat {C : FinCat}
    (hDA : ∀ p : C.Ob, IsDA (endMon C p)) {u v : C.Mor}
    (hL : LeLCat C u v) (hJ : LeJCat C v u) : EqLCat C u v := by
  classical
  refine ⟨hL, ?_⟩
  rcases hL with ⟨g, hg, rfl⟩
  rcases hJ with ⟨p, q, hp, hq, hv_eq⟩
  have hp_src : C.src p = C.src v := by
    have := congrArg C.src hv_eq
    rw [C.comp_src, C.comp_src] at this
    exact this.symm
  have hq_src : C.src q = C.dst v := by
    rw [← hq, C.comp_dst, C.comp_dst]
  have hq_dst : C.dst q = C.dst v := by
    have := congrArg C.dst hv_eq
    rw [C.comp_dst] at this
    exact this.symm
  have hpg_conn : C.dst p = C.src g := hp.trans (C.comp_src g v hg)
  let zL : endMon C (C.src v) :=
    ⟨C.comp p g hpg_conn, (C.comp_src _ _ _).trans hp_src, (C.comp_dst _ _ _).trans hg⟩
  let zR : endMon C (C.dst v) := ⟨q, hq_src, hq_dst⟩
  have hfix : C.comp (C.comp zL.1 v zL.2.2) zR.1 ((C.comp_dst _ _ _).trans zR.2.1.symm) = v := by
    refine (comp_congr_left (C.comp_assoc p g v hpg_conn hg) _ hq).trans hv_eq.symm
  let _ : Finite (endMon C (C.src v)) := instFiniteEndMon C (C.src v)
  let _ : Finite (endMon C (C.dst v)) := instFiniteEndMon C (C.dst v)
  let ω := Semigroup.idempotentPower (endMon C (C.src v)) *
    Semigroup.idempotentPower (endMon C (C.dst v))
  have hωL : zL * zL ^ ω = zL ^ ω := by
    have hposR := Semigroup.idempotentPower_pos (endMon C (C.dst v))
    have haperL := (hDA (C.src v)).isAperiodic zL
    have hidemL := isIdempotentElem_pow_idempotentPower zL
    have hpow_mul : zL ^ ω = zL ^ Semigroup.idempotentPower (endMon C (C.src v)) := by
      dsimp [ω]; rw [pow_mul]
      exact pow_eq_self_of_isIdempotentElem hidemL hposR
    rw [hpow_mul, ← pow_succ', ← haperL]
  have hsand := sandwich_pow_eq zL zR hfix ω
  have hsand_conn : C.dst (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) = C.src (zR ^ ω).1 :=
    (C.comp_dst (zL ^ ω).1 v (zL ^ ω).2.2).trans (zR ^ ω).2.1.symm
  have hstep : C.comp zL.1 v zL.2.2 = v := by
    have hs1 : C.dst zL.1 =
        C.src (C.comp (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) := by
      rw [C.comp_src, C.comp_src]; exact zL.2.2.trans (zL ^ ω).2.1.symm
    have h1 : C.comp zL.1 (C.comp (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) hs1 =
        C.comp zL.1 v zL.2.2 :=
      comp_congr_right hsand hs1 zL.2.2
    have hzL_sub : C.dst zL.1 = C.src (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) :=
      zL.2.2.trans ((C.comp_src _ _ _).trans (zL ^ ω).2.1).symm
    have h2 : C.comp zL.1 (C.comp (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) hs1 =
        v := by
      refine (C.comp_assoc zL.1 (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) (zR ^ ω).1
        hzL_sub hsand_conn).symm.trans ?_
      have hL_step : C.comp zL.1 (C.comp (zL ^ ω).1 v (zL ^ ω).2.2) hzL_sub =
          C.comp (zL ^ ω).1 v (zL ^ ω).2.2 :=
        (C.comp_assoc zL.1 (zL ^ ω).1 v (zL.2.2.trans (zL ^ ω).2.1.symm)
          (zL ^ ω).2.2).symm.trans
          (comp_congr_left (congrArg Subtype.val hωL) _ (zL ^ ω).2.2)
      exact (comp_congr_left hL_step _ hsand_conn).trans hsand
    exact (h2.symm.trans h1).symm
  exact ⟨p, hp, ((C.comp_assoc p g v hpg_conn hg).symm.trans hstep).symm⟩

theorem eq_of_eqRCat_of_eqLCat {C : FinCat}
    (hDA : ∀ p : C.Ob, IsDA (endMon C p)) {f₁ f₂ : C.Mor}
    (hR : EqRCat C f₁ f₂) (hL : EqLCat C f₁ f₂) : f₁ = f₂ := by
  classical
  have hsrc : C.src f₁ = C.src f₂ := by
    rcases hR.1 with ⟨g, _, h⟩
    rw [h, C.comp_src]
  have hdst : C.dst f₁ = C.dst f₂ := by
    rcases hL.1 with ⟨g, _, h⟩
    rw [h, C.comp_dst]
  rcases hR.2 with ⟨g, hg, hf₂_g⟩
  rcases hL.1 with ⟨h', hh', hf₁_h⟩
  have hg_src : C.src g = C.dst f₁ := hg.symm
  have hg_dst : C.dst g = C.dst f₁ := by
    have := congrArg C.dst hf₂_g
    rw [C.comp_dst] at this
    exact this.symm.trans hdst.symm
  have hh_src : C.src h' = C.src f₁ := by
    have := congrArg C.src hf₁_h
    rw [C.comp_src] at this
    exact this.symm
  have hh_dst : C.dst h' = C.src f₁ := hh'.trans hsrc.symm
  let zL : endMon C (C.src f₁) := ⟨h', hh_src, hh_dst⟩
  let zR : endMon C (C.dst f₁) := ⟨g, hg_src, hg_dst⟩
  have hfix :
      C.comp (C.comp zL.1 f₁ zL.2.2) zR.1 ((C.comp_dst _ _ _).trans zR.2.1.symm) = f₁ := by
    refine (C.comp_assoc h' f₁ g hh_dst hg).trans ?_
    exact (comp_congr_right hf₂_g.symm _ hh').trans hf₁_h.symm
  let _ : Finite (endMon C (C.src f₁)) := instFiniteEndMon C (C.src f₁)
  let _ : Finite (endMon C (C.dst f₁)) := instFiniteEndMon C (C.dst f₁)
  let ω := Semigroup.idempotentPower (endMon C (C.src f₁)) *
    Semigroup.idempotentPower (endMon C (C.dst f₁))
  have hωR : zR ^ ω * zR = zR ^ ω := by
    have hposL := Semigroup.idempotentPower_pos (endMon C (C.src f₁))
    have haperR := (hDA (C.dst f₁)).isAperiodic zR
    have hidemR := isIdempotentElem_pow_idempotentPower zR
    have hpow_mul : zR ^ ω = zR ^ Semigroup.idempotentPower (endMon C (C.dst f₁)) := by
      dsimp [ω]; rw [Nat.mul_comm, pow_mul]
      exact pow_eq_self_of_isIdempotentElem hidemR hposL
    rw [hpow_mul, ← pow_succ, ← haperR]
  have hsand := sandwich_pow_eq zL zR hfix ω
  have hsand_conn : C.dst (C.comp (zL ^ ω).1 f₁ (zL ^ ω).2.2) = C.src (zR ^ ω).1 :=
    (C.comp_dst (zL ^ ω).1 f₁ (zL ^ ω).2.2).trans (zR ^ ω).2.1.symm
  have h1 := congrArg (fun w : C.Mor ↦
    if h : C.dst w = C.src zR.1 then some (C.comp w zR.1 h) else none) hsand
  have hd1 : C.dst (C.comp (C.comp (zL ^ ω).1 f₁ (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) =
      C.src zR.1 := by
    rw [C.comp_dst]; exact (zR ^ ω).2.2.trans zR.2.1.symm
  have hd2 : C.dst f₁ = C.src zR.1 := zR.2.1.symm
  simp only [hd1, hd2, ↓reduceDIte, Option.some.injEq] at h1
  have h2 : C.comp (C.comp (C.comp (zL ^ ω).1 f₁ (zL ^ ω).2.2) (zR ^ ω).1 hsand_conn) zR.1 hd1 =
      f₁ := by
    refine (C.comp_assoc (C.comp (zL ^ ω).1 f₁ (zL ^ ω).2.2) (zR ^ ω).1 zR.1
      hsand_conn ((zR ^ ω).2.2.trans zR.2.1.symm)).trans ?_
    exact (comp_congr_right (congrArg Subtype.val hωR) _ hsand_conn).trans hsand
  exact (h2.symm.trans h1).trans hf₂_g.symm

theorem greens_cat_da_R {C : FinCat}
    (hDA : ∀ p : C.Ob, IsDA (endMon C p)) {u u' r : C.Mor}
    (hur : C.dst u = C.src r) (hu'r : C.dst u' = C.src r)
    (huu' : EqRCat C u u') (hur_eq : EqRCat C (C.comp u r hur) u) :
    EqRCat C (C.comp u' r hu'r) u := by
  have hp_u : C.dst u = C.dst u' := hur.trans hu'r.symm
  rcases huu'.2 with ⟨g₁_raw, hg₁_src, hu'_eq⟩
  rcases huu'.1 with ⟨g₂_raw, hg₂_src, hu_eq⟩
  rcases hur_eq.2 with ⟨h_raw, hh_src, hur_back⟩
  let g₁ : endMon C (C.dst u') :=
    ⟨g₁_raw, hg₁_src.symm.trans hp_u,
      (C.comp_dst u g₁_raw hg₁_src).symm.trans (congrArg C.dst hu'_eq.symm)⟩
  let g₂ : endMon C (C.dst u') :=
    ⟨g₂_raw, hg₂_src.symm,
      (C.comp_dst u' g₂_raw hg₂_src).symm.trans ((congrArg C.dst hu_eq.symm).trans hp_u)⟩
  let r_h : endMon C (C.dst u') :=
    ⟨C.comp r h_raw ((C.comp_dst u r hur).symm.trans hh_src),
      (C.comp_src _ _ _).trans hu'r.symm,
      (C.comp_dst _ _ _).trans ((C.comp_dst (C.comp u r hur) h_raw hh_src).symm.trans
        ((congrArg C.dst hur_back.symm).trans hp_u))⟩
  let _ : Finite (endMon C (C.dst u')) := instFiniteEndMon C (C.dst u')
  have hM_DA : IsDA (endMon C (C.dst u')) := hDA (C.dst u')
  let ω := Semigroup.idempotentPower (endMon C (C.dst u'))
  have h_step1 : actRight u' g₂ = u := hu_eq.symm
  have h_step2 : actRight u' (g₂ * r_h) = u := by
    refine (actRight_mul u' g₂ r_h).trans ?_
    refine (comp_congr_left h_step1 _ (hp_u.trans r_h.2.1.symm)).trans ?_
    exact (C.comp_assoc u r h_raw hur _).symm.trans hur_back.symm
  have hu'_step : actRight u' (g₂ * r_h * g₁) = u' := by
    refine (actRight_mul u' (g₂ * r_h) g₁).trans ?_
    exact (comp_congr_left h_step2 _ hg₁_src).trans hu'_eq.symm
  let e : endMon C (C.dst u') := (g₂ * r_h * g₁) ^ ω
  have hu'_e : actRight u' e = u' := actRight_fix_pow hu'_step ω
  have he_mid : e = e * r_h * e := hM_DA.pow_mul_mid g₂ r_h g₁
  have hu_from_u'r : LeRCat C u (C.comp u' r hu'r) := by
    have h1 : actRight u' (e * g₂) = u :=
      (actRight_mul u' e g₂).trans ((comp_congr_left hu'_e _ hg₂_src).trans hu_eq.symm)
    have h2 : actRight u' ((e * r_h * e) * g₂) = u := by rwa [← he_mid]
    have hrh_conn : C.dst r = C.src h_raw := (C.comp_dst u r hur).symm.trans hh_src
    have hheg2_conn : C.dst h_raw = C.src (e * g₂).1 :=
      ((C.comp_dst (C.comp u r hur) h_raw hh_src).symm.trans
        ((congrArg C.dst hur_back.symm).trans hp_u)).trans (e * g₂).2.1.symm
    let tail_mor := C.comp h_raw (e * g₂).1 hheg2_conn
    have htail_conn : C.dst (C.comp u' r hu'r) = C.src tail_mor := by
      rw [C.comp_dst, C.comp_src]; exact hrh_conn
    have hu'rh_eg2 : C.dst (C.comp (C.comp u' r hu'r) h_raw ((C.comp_dst u' r hu'r).trans hrh_conn))
        = C.src (e * g₂).1 :=
      (C.comp_dst _ _ _).trans hheg2_conn
    have h3 : actRight u' ((e * r_h * e) * g₂) =
        C.comp (C.comp u' r hu'r) tail_mor htail_conn := by
      have hmul_eq : (e * r_h * e) * g₂ = e * (r_h * (e * g₂)) := by simp [mul_assoc]
      rw [hmul_eq]
      refine (actRight_mul u' e (r_h * (e * g₂))).trans ?_
      refine (comp_congr_left hu'_e _ (r_h * (e * g₂)).2.1.symm).trans ?_
      change actRight u' (r_h * (e * g₂)) = _
      refine (actRight_mul u' r_h (e * g₂)).trans ?_
      refine (comp_congr_left (C.comp_assoc u' r h_raw hu'r hrh_conn).symm _ hu'rh_eg2).trans ?_
      exact C.comp_assoc (C.comp u' r hu'r) h_raw (e * g₂).1
        ((C.comp_dst u' r hu'r).trans hrh_conn) hheg2_conn
    exact ⟨tail_mor, htail_conn, h2.symm.trans h3⟩
  exact ⟨leRCat_trans ⟨r, hu'r, rfl⟩ huu'.2, hu_from_u'r⟩

private abbrev oppCat (C : FinCat) : FinCat where
  Ob := C.Ob
  instFinOb := C.instFinOb
  Mor := C.Mor
  instFinMor := C.instFinMor
  src := C.dst
  dst := C.src
  idMor := C.idMor
  id_src := C.id_dst
  id_dst := C.id_src
  comp f g h := C.comp g f h.symm
  comp_src f g h := C.comp_dst g f h.symm
  comp_dst f g h := C.comp_src g f h.symm
  id_comp p f h := C.comp_id f p h.symm
  comp_id f p h := C.id_comp p f h.symm
  comp_assoc f g k hfg hgk := (C.comp_assoc k g f hgk.symm hfg.symm).symm

private lemma isDA_endMon_opp {C : FinCat} (hDA : ∀ p : C.Ob, IsDA (endMon C p))
    (p : C.Ob) : IsDA (endMon (oppCat C) p) := by
  let _ : Monoid (endMon (oppCat C) p) := instMonoidEndMon (oppCat C) p
  let _ : Finite (endMon C p) := instFiniteEndMon C p
  let _ : Finite (endMon (oppCat C) p) := instFiniteEndMon (oppCat C) p
  have hDA_p := hDA p
  intro x y
  let a : endMon C p := ⟨x.1, x.2.2, x.2.1⟩
  let b : endMon C p := ⟨y.1, y.2.2, y.2.1⟩
  let ω₁ := Semigroup.idempotentPower (endMon C p)
  let ω₂ := Semigroup.idempotentPower (endMon (oppCat C) p)
  have hpos₁ : 0 < ω₁ := Semigroup.idempotentPower_pos (endMon C p)
  have hpos₂ : 0 < ω₂ := Semigroup.idempotentPower_pos (endMon (oppCat C) p)
  have hpow_opp : ∀ (u : endMon (oppCat C) p) (m : ℕ),
      (u ^ m).1 = ((⟨u.1, u.2.2, u.2.1⟩ : endMon C p) ^ m).1 := by
    intro u m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ']
      change C.comp u.1 (u ^ m).1 _ =
        C.comp u.1 ((⟨u.1, u.2.2, u.2.1⟩ : endMon C p) ^ m).1 _
      exact comp_congr_right (C := C) ih _ _
  let ba_opp : endMon (oppCat C) p := x * y
  let M := ω₁ * ω₂
  have h1 : (ba_opp ^ ω₂).1 = ((b * a) ^ ω₁).1 := by
    have ha1 : ba_opp ^ M = ba_opp ^ ω₂ := by
      dsimp [M]; rw [Nat.mul_comm, pow_mul]
      exact pow_eq_self_of_isIdempotentElem (isIdempotentElem_pow_idempotentPower ba_opp) hpos₁
    have ha2 : (b * a) ^ M = (b * a) ^ ω₁ := by
      dsimp [M]; rw [pow_mul]
      exact pow_eq_self_of_isIdempotentElem (isIdempotentElem_pow_idempotentPower (b * a)) hpos₂
    rw [← ha1, ← ha2, hpow_opp]
    rfl
  have hba_a : (b * a) ^ ω₁ = (b * a) ^ ω₁ * a * (b * a) ^ ω₁ := hDA_p.pow_mul_right b a
  apply Subtype.ext
  have hc_inner : C.dst x.1 = C.src (ba_opp ^ ω₂).1 := x.2.1.trans (ba_opp ^ ω₂).2.2.symm
  have hc_outer : C.dst (ba_opp ^ ω₂).1 = C.src (C.comp x.1 (ba_opp ^ ω₂).1 hc_inner) :=
    (ba_opp ^ ω₂).2.1.trans ((C.comp_src _ _ _).trans x.2.2).symm
  change (ba_opp ^ ω₂).1 = C.comp (ba_opp ^ ω₂).1 (C.comp x.1 (ba_opp ^ ω₂).1 hc_inner) hc_outer
  have hrhs_opp : C.comp (ba_opp ^ ω₂).1 (C.comp x.1 (ba_opp ^ ω₂).1 hc_inner) hc_outer =
      (((b * a) ^ ω₁) * a * ((b * a) ^ ω₁)).1 := by
    have hc_ba : C.dst ((b * a) ^ ω₁).1 = C.src a.1 :=
      ((b * a) ^ ω₁).2.2.trans a.2.1.symm
    have hc_ba2 : C.dst (C.comp ((b * a) ^ ω₁).1 a.1 hc_ba) = C.src ((b * a) ^ ω₁).1 :=
      (C.comp_dst _ _ _).trans (a.2.2.trans ((b * a) ^ ω₁).2.1.symm)
    change _ = C.comp (C.comp ((b * a) ^ ω₁).1 a.1 hc_ba) ((b * a) ^ ω₁).1 hc_ba2
    refine ((C.comp_assoc ((b * a) ^ ω₁).1 a.1 ((b * a) ^ ω₁).1
      hc_ba (a.2.2.trans ((b * a) ^ ω₁).2.1.symm)).trans ?_).symm
    exact comp_congr (C := C) h1.symm
      (comp_congr_right (C := C) h1.symm _ hc_inner) _ hc_outer
  rw [hrhs_opp, ← congrArg Subtype.val hba_a, h1]

theorem greens_cat_da_L {C : FinCat}
    (hDA : ∀ p : C.Ob, IsDA (endMon C p)) {v v' l : C.Mor}
    (hlv : C.dst l = C.src v) (hlv' : C.dst l = C.src v')
    (hvv' : EqLCat C v v') (hlv_eq : EqLCat C (C.comp l v hlv) v) :
    EqLCat C (C.comp l v' hlv') v := by
  have hopp := greens_cat_da_R (C := oppCat C) (isDA_endMon_opp hDA)
    (u := v) (u' := v') (r := l) hlv.symm hlv'.symm
  have h1 : EqRCat (oppCat C) v v' := by
    rcases hvv' with ⟨⟨g₁, h₁, heq₁⟩, ⟨g₂, h₂, heq₂⟩⟩
    exact ⟨⟨g₁, h₁.symm, heq₁⟩, ⟨g₂, h₂.symm, heq₂⟩⟩
  have h2 : EqRCat (oppCat C) ((oppCat C).comp v l hlv.symm) v := by
    rcases hlv_eq with ⟨⟨g₁, h₁, heq₁⟩, ⟨g₂, h₂, heq₂⟩⟩
    exact ⟨⟨g₁, h₁.symm, heq₁⟩, ⟨g₂, h₂.symm, heq₂⟩⟩
  rcases hopp h1 h2 with ⟨⟨g₁, h₁, heq₁⟩, ⟨g₂, h₂, heq₂⟩⟩
  exact ⟨⟨g₁, h₁.symm, heq₁⟩, ⟨g₂, h₂.symm, heq₂⟩⟩

end Papers.arxiv_2101_07495

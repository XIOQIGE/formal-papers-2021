module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Petrişan, Ralph Sarkis,
   "Semialgebras and Weak Distributive Laws", arXiv:2106.13489,
   https://arxiv.org/abs/2106.13489, DOI: https://doi.org/10.4204/EPTCS.351.14. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import PaperLib.CategoryTheory.Monad.Semialgebra
public import PaperLib.CategoryTheory.Monad.TypeDistributiveLaw
public import Papers.arxiv_2106_13489.SemifreeMonad

/-!
# Liftings of Weak Distributive Laws and Strong Laws for the Semifree Monad

This module formalizes Beck's correspondence (`background.tex`), Section 4 (`dllifts.tex`), and
Appendix A.1 (`appendix.tex:1-198`) of Petrişan and Sarkis (`arXiv:2106.13489`) under standard
Lean axioms:
1. Beck's bijection between distributive laws `M ∘ T ⟹ T ∘ M` and liftings of `T` to `EM(M)`;
2. Bijection between weak distributive laws `M ∘ T ⟹ T ∘ M` and liftings of `T` to `EM_s(M)`
   satisfying unit absorption `L.str A = M(T(η^M_A)) ≫ M(T(A.a)) ≫ L.str A`;
3. Conjugation bijection between liftings of `T` to `EM_s(M)` and to `EM(M^s)`;
4. Bijection between weak distributive laws `M ∘ T ⟹ T ∘ M` and strong Beck distributive laws
   `M^s ∘ T ⟹ T ∘ M^s` satisfying `inr ≫ δ_X = inr ≫ δ_X ≫ T[η^M_X ≫ inr, inr]`;
5. Plotkin-vs-semifree separation on `Type 0` for `setTypeMonad` and `exceptTypeMonad Bool`.

## Main declarations

- `distributiveLawEquivStrictLifting`, `distributiveLawEquivMonadLifting`: Beck's correspondence.
- `SemialgebraStrictLifting.SatisfiesUnitAbsorption`,
  `SemialgebraMonadLifting.SatisfiesUnitAbsorption`,
  `weakDistributiveLawEquivSemialgebraStrictLifting`,
  `weakDistributiveLawEquivSemialgebraMonadLifting`: unit-absorption characterization of liftings.
- `semialgebraStrictLiftingEquivSemifreeStrictLifting`,
  `semialgebraMonadLiftingEquivSemifreeMonadLifting`: liftings to `EM_s(M)` vs `EM(M^s)`.
- `semifreeDistributiveLawRight`, `IsRestrictedSemifreeDistributiveLaw`,
  `weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw`,
  `inr_weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw_app`: restricted strong laws.
- `setExceptSemifreeDistributiveLaw`, `plotkin_vs_semifree_setExcept_bool`: separation witness.

## Source correspondence

In `{background.tex,dllifts.tex,appendix.tex,intro.tex}`:
- `` (`background.tex:157-162`): `distributiveLawEquivStrictLifting`,
  `distributiveLawEquivMonadLifting`.
- ``, `` (`dllifts.tex:48-61`,
  `appendix.tex:2-198`): `SemialgebraStrictLifting.SatisfiesUnitAbsorption`,
  `SemialgebraMonadLifting.SatisfiesUnitAbsorption`,
  `weakDistributiveLawEquivSemialgebraStrictLifting`,
  `weakDistributiveLawEquivSemialgebraMonadLifting`.
- ``, `` (`dllifts.tex:69-90`):
  `semialgebraStrictLiftingEquivSemifreeStrictLifting`,
  `semialgebraMonadLiftingEquivSemifreeMonadLifting`.
- ``, ``, ``
  (`dllifts.tex:100-144`): `semifreeDistributiveLawRight`, `IsRestrictedSemifreeDistributiveLaw`,
  `weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw`,
  `inr_weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw_app`.
- `intro.tex:99-109`: `setExceptSemifreeDistributiveLaw`, `plotkin_vs_semifree_setExcept_bool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_13489

open CategoryTheory CategoryTheory.Limits CategoryTheory.Monad

universe v u

section BeckCorrespondence

variable {C : Type u} [Category.{v} C] {M T : Monad C}

/-- Beck's bijection between distributive laws `M ∘ T ⟹ T ∘ M` and strict liftings of `T` to
`M.Algebra`. -/
def distributiveLawEquivStrictLifting (M T : Monad C) :
    DistributiveLaw M T ≃ StrictLifting M T := DistributiveLaw.equivStrictLifting

@[simp, grind =] lemma distributiveLawEquivStrictLifting_apply_str (l : DistributiveLaw M T)
    (A : M.Algebra) : (distributiveLawEquivStrictLifting M T l).str A = l.app A.A ≫ T.map A.a :=
  DistributiveLaw.equivStrictLifting_apply_str l A

@[simp, grind =] lemma distributiveLawEquivStrictLifting_symm_apply_app (L : StrictLifting M T)
    (X : C) : ((distributiveLawEquivStrictLifting M T).symm L).app X =
      M.map (T.map (M.η.app X)) ≫ L.str (M.free.obj X) :=
  DistributiveLaw.equivStrictLifting_symm_apply_app L X

/-- Beck's bijection between distributive laws `M ∘ T ⟹ T ∘ M` and monad liftings of `T` to
`M.Algebra` commuting strictly with `M.forget`. -/
def distributiveLawEquivMonadLifting (M T : Monad C) :
    DistributiveLaw M T ≃ AlgebraMonadLifting M T :=
  (distributiveLawEquivStrictLifting M T).trans StrictLifting.equivMonadLifting

@[simp, grind =] lemma distributiveLawEquivMonadLifting_apply_lifted (l : DistributiveLaw M T) :
    (distributiveLawEquivMonadLifting M T l).lifted = l.liftedMonad := by rfl

end BeckCorrespondence

section WeakDistributiveLawLiftings

variable {C : Type u} [Category.{v} C] {M T : Monad C}

/-- Unit-absorption condition on a strict lifting `L : SemialgebraStrictLifting M T`: for every
`M`-semialgebra `A`, `L.str A = M.map (T.map (M.η.app A.A)) ≫ M.map (T.map A.a) ≫ L.str A`. -/
def SemialgebraStrictLifting.SatisfiesUnitAbsorption (L : SemialgebraStrictLifting M T) : Prop :=
  ∀ A : M.Semialgebra, L.str A = M.map (T.map (M.η.app A.A)) ≫ M.map (T.map A.a) ≫ L.str A

lemma SemialgebraStrictLifting.satisfiesUnitAbsorption_def (L : SemialgebraStrictLifting M T) :
    SemialgebraStrictLifting.SatisfiesUnitAbsorption L = (∀ A : M.Semialgebra,
      L.str A = M.map (T.map (M.η.app A.A)) ≫ M.map (T.map A.a) ≫ L.str A) := by rfl

@[simp, grind =] lemma SemialgebraStrictLifting.satisfiesUnitAbsorption_iff
    (L : SemialgebraStrictLifting M T) :
    SemialgebraStrictLifting.SatisfiesUnitAbsorption L ↔ ∀ A : M.Semialgebra,
      L.str A = M.map (T.map (M.η.app A.A)) ≫ M.map (T.map A.a) ≫ L.str A := Iff.rfl

/-- Reformulation of `SemialgebraStrictLifting.SatisfiesUnitAbsorption` in terms of the canonical
idempotent endomorphism `M.η.app A.A ≫ A.a` of `A : M.Semialgebra`. -/
theorem SemialgebraStrictLifting.satisfiesUnitAbsorption_iff_idempotent
    (L : SemialgebraStrictLifting M T) :
    SemialgebraStrictLifting.SatisfiesUnitAbsorption L ↔
      ∀ A : M.Semialgebra, L.str A = M.map (T.map (M.η.app A.A ≫ A.a)) ≫ L.str A := by
  rw [SemialgebraStrictLifting.satisfiesUnitAbsorption_iff]
  exact forall_congr' fun _ ↦ by rw [(T : C ⥤ C).map_comp, (M : C ⥤ C).map_comp, Category.assoc]

/-- Intrinsic unit-absorption condition on a lifted monad `N : SemialgebraMonadLifting M T` on
`M.Semialgebra`. -/
def SemialgebraMonadLifting.SatisfiesUnitAbsorption (N : SemialgebraMonadLifting M T) : Prop :=
  ∀ A : M.Semialgebra,
    let hA : (N.lifted.obj A).A = T.obj A.A := Functor.congr_obj N.forget_comp A
    (N.lifted.obj A).a = M.map (eqToHom hA ≫ T.map (M.η.app A.A) ≫ T.map A.a ≫ eqToHom hA.symm) ≫
      (N.lifted.obj A).a

lemma SemialgebraMonadLifting.satisfiesUnitAbsorption_def (N : SemialgebraMonadLifting M T) :
    SemialgebraMonadLifting.SatisfiesUnitAbsorption N = (∀ A : M.Semialgebra,
      let hA : (N.lifted.obj A).A = T.obj A.A := Functor.congr_obj N.forget_comp A
      (N.lifted.obj A).a =
        M.map (eqToHom hA ≫ T.map (M.η.app A.A) ≫ T.map A.a ≫ eqToHom hA.symm) ≫
          (N.lifted.obj A).a) := by rfl

@[simp, grind =] lemma SemialgebraMonadLifting.satisfiesUnitAbsorption_iff
    (N : SemialgebraMonadLifting M T) :
    SemialgebraMonadLifting.SatisfiesUnitAbsorption N ↔ ∀ A : M.Semialgebra,
      let hA : (N.lifted.obj A).A = T.obj A.A := Functor.congr_obj N.forget_comp A
      (N.lifted.obj A).a =
        M.map (eqToHom hA ≫ T.map (M.η.app A.A) ≫ T.map A.a ≫ eqToHom hA.symm) ≫
          (N.lifted.obj A).a := Iff.rfl

/-- `SemialgebraStrictLifting.equivMonadLifting` preserves `SatisfiesUnitAbsorption`. -/
theorem satisfiesUnitAbsorption_equivMonadLifting (L : SemialgebraStrictLifting M T) :
    SemialgebraMonadLifting.SatisfiesUnitAbsorption
        (SemialgebraStrictLifting.equivMonadLifting L) ↔
      SemialgebraStrictLifting.SatisfiesUnitAbsorption L := by
  rw [SemialgebraMonadLifting.satisfiesUnitAbsorption_iff,
    SemialgebraStrictLifting.satisfiesUnitAbsorption_iff]
  refine forall_congr' fun A ↦ ?_
  change L.str A = M.map (𝟙 (T.obj A.A) ≫ T.map (M.η.app A.A) ≫ T.map A.a ≫ 𝟙 (T.obj A.A)) ≫
    L.str A ↔ _
  rw [Category.id_comp, Category.comp_id, (M : C ⥤ C).map_comp, Category.assoc]

/-- `SemialgebraStrictLifting.equivMonadLifting.symm` preserves `SatisfiesUnitAbsorption`. -/
theorem satisfiesUnitAbsorption_equivMonadLifting_symm (N : SemialgebraMonadLifting M T) :
    SemialgebraStrictLifting.SatisfiesUnitAbsorption
        (SemialgebraStrictLifting.equivMonadLifting.symm N) ↔
      SemialgebraMonadLifting.SatisfiesUnitAbsorption N := by
  conv_rhs => rw [← SemialgebraStrictLifting.equivMonadLifting.apply_symm_apply N]
  exact (satisfiesUnitAbsorption_equivMonadLifting _).symm

/-- For every weak distributive law `l : WeakDistributiveLaw M T`, the induced strict lifting
`l.toSemialgebraStrictLifting` satisfies `SatisfiesUnitAbsorption`. -/
theorem toSemialgebraStrictLifting_satisfiesUnitAbsorption (l : WeakDistributiveLaw M T) :
    SemialgebraStrictLifting.SatisfiesUnitAbsorption l.toSemialgebraStrictLifting := by
  rw [SemialgebraStrictLifting.satisfiesUnitAbsorption_iff]; intro A
  let ηA : A.A ⟶ M.obj A.A := M.η.app A.A
  have hru : M.map ηA ≫ M.μ.app A.A = 𝟙 (M.obj A.A) := M.right_unit A.A
  change l.app A.A ≫ T.map A.a = M.map (T.map ηA) ≫ M.map (T.map A.a) ≫ l.app A.A ≫ T.map A.a
  symm
  rw [l.app_naturality_assoc A.a, l.app_naturality_assoc ηA, ← (T : C ⥤ C).map_comp (M.map A.a),
    ← A.assoc, (T : C ⥤ C).map_comp, ← (T : C ⥤ C).map_comp_assoc, hru, (T : C ⥤ C).map_id,
    Category.id_comp]

/-- Free-semialgebra decomposition for any `L : SemialgebraStrictLifting M T` satisfying
`SatisfiesUnitAbsorption`: `L.str B = M(T(η^M_B)) ≫ L.str (M B, μ^M_B) ≫ T(B.a)`. -/
theorem semialgebraStrictLifting_str_eq_free (L : SemialgebraStrictLifting M T)
    (hL : SemialgebraStrictLifting.SatisfiesUnitAbsorption L) (B : M.Semialgebra) :
    L.str B = M.map (T.map (M.η.app B.A)) ≫ L.str ((Semialgebra.free M).obj B.A) ≫ T.map B.a := by
  let bHom : (Semialgebra.free M).obj B.A ⟶ B := { f := B.a, h := B.assoc.symm }
  exact (SemialgebraStrictLifting.satisfiesUnitAbsorption_iff L |>.mp hL B).trans
    (congrArg (M.map (T.map (M.η.app B.A)) ≫ ·) (L.str_hom bHom))

/-- Component morphism `M.map (T.map (M.η.app X)) ≫ L.str ((Semialgebra.free M).obj X)` extracted
from a strict lifting `L : SemialgebraStrictLifting M T`. -/
def semialgebraStrictLiftingApp (L : SemialgebraStrictLifting M T) (X : C) :
    M.obj (T.obj X) ⟶ T.obj (M.obj X) :=
  M.map (T.map (M.η.app X)) ≫ L.str ((Semialgebra.free M).obj X)

lemma semialgebraStrictLiftingApp_def (L : SemialgebraStrictLifting M T) (X : C) :
    semialgebraStrictLiftingApp L X =
      M.map (T.map (M.η.app X)) ≫ L.str ((Semialgebra.free M).obj X) := by rfl

/-- Naturality of `semialgebraStrictLiftingApp L` with respect to `f : X ⟶ Y`. -/
@[reassoc] theorem semialgebraStrictLiftingApp_naturality (L : SemialgebraStrictLifting M T)
    {X Y : C} (f : X ⟶ Y) : M.map (T.map f) ≫ semialgebraStrictLiftingApp L Y =
      semialgebraStrictLiftingApp L X ≫ T.map (M.map f) := by
  let F (Z : C) : M.Semialgebra := { A := M.obj Z, a := M.μ.app Z, assoc := (M.assoc Z).symm }
  let η (Z : C) : Z ⟶ M.obj Z := M.η.app Z
  have ha : f ≫ η Y = η X ≫ M.map f := Monad.unit_naturality C M f
  have hb : M.map (T.map (M.map f)) ≫ L.str (F Y) = L.str (F X) ≫ T.map (M.map f) :=
    L.str_hom ((Semialgebra.free M).map f)
  change M.map (T.map f) ≫ (M.map (T.map (η Y)) ≫ L.str (F Y)) =
    (M.map (T.map (η X)) ≫ L.str (F X)) ≫ T.map (M.map f)
  rw [← (M : C ⥤ C).map_comp_assoc, ← (T : C ⥤ C).map_comp, ha, (T : C ⥤ C).map_comp,
    (M : C ⥤ C).map_comp, Category.assoc, hb, Category.assoc]

/-- Right-unit coherence `M.map (T.η.app X) ≫ semialgebraStrictLiftingApp L X = T.η.app (M.obj X)`
for `semialgebraStrictLiftingApp L`. -/
@[reassoc] theorem semialgebraStrictLiftingApp_unit_right (L : SemialgebraStrictLifting M T)
    (X : C) : M.map (T.η.app X) ≫ semialgebraStrictLiftingApp L X = T.η.app (M.obj X) := by
  let FX : M.Semialgebra := { A := M.obj X, a := M.μ.app X, assoc := (M.assoc X).symm }
  let ηX : X ⟶ M.obj X := M.η.app X
  let ηTX : X ⟶ T.obj X := T.η.app X
  let ηTMX : M.obj X ⟶ T.obj (M.obj X) := T.η.app (M.obj X)
  have ha : ηTX ≫ T.map ηX = ηX ≫ ηTMX := (Monad.unit_naturality C T ηX).symm
  have hb : M.map ηX ≫ M.μ.app X = 𝟙 (M.obj X) := M.right_unit X
  have hc : M.map ηTMX ≫ L.str FX = M.μ.app X ≫ ηTMX := L.str_η ((Semialgebra.free M).obj X)
  change M.map ηTX ≫ (M.map (T.map ηX) ≫ L.str FX) = ηTMX
  rw [← (M : C ⥤ C).map_comp_assoc, ha, (M : C ⥤ C).map_comp_assoc, hc, ← Category.assoc, hb,
    Category.id_comp]

/-- Left-multiplication coherence for `M.μ` satisfied by `semialgebraStrictLiftingApp L`. -/
@[reassoc] theorem semialgebraStrictLiftingApp_mul_left (L : SemialgebraStrictLifting M T)
    (X : C) : M.μ.app (T.obj X) ≫ semialgebraStrictLiftingApp L X =
      M.map (semialgebraStrictLiftingApp L X) ≫
        semialgebraStrictLiftingApp L (M.obj X) ≫ T.map (M.μ.app X) := by
  let F (Z : C) : M.Semialgebra := { A := M.obj Z, a := M.μ.app Z, assoc := (M.assoc Z).symm }
  let η (Z : C) : Z ⟶ M.obj Z := M.η.app Z
  have hlu : η (M.obj X) ≫ M.μ.app X = 𝟙 (M.obj X) := M.left_unit X
  have hd : M.map (T.map (η (M.obj X) ≫ M.μ.app X)) = 𝟙 (M.obj (T.obj (M.obj X))) := by
    rw [hlu, (T : C ⥤ C).map_id, (M : C ⥤ C).map_id]
  have he : M.map (T.map (M.μ.app X)) ≫ L.str (F X) = L.str (F (M.obj X)) ≫ T.map (M.μ.app X) :=
    L.str_hom (A := F (M.obj X)) (B := F X) { f := M.μ.app X, h := M.assoc X }
  have hde : L.str (F X) =
      M.map (T.map (η (M.obj X))) ≫ L.str (F (M.obj X)) ≫ T.map (M.μ.app X) := by
    rw [← Category.id_comp (L.str (F X)), ← hd, (T : C ⥤ C).map_comp, (M : C ⥤ C).map_comp,
      Category.assoc, he]
  have hf : M.μ.app (T.obj X) ≫ M.map (T.map (η X)) =
      M.map (M.map (T.map (η X))) ≫ M.μ.app (T.obj (M.obj X)) :=
    (Monad.mu_naturality C M (T.map (η X))).symm
  have hg : M.μ.app (T.obj (M.obj X)) ≫ L.str (F X) = M.map (L.str (F X)) ≫ L.str (F X) :=
    L.str_assoc (F X)
  change M.μ.app (T.obj X) ≫ (M.map (T.map (η X)) ≫ L.str (F X)) =
    M.map (M.map (T.map (η X)) ≫ L.str (F X)) ≫
      (M.map (T.map (η (M.obj X))) ≫ L.str (F (M.obj X))) ≫ T.map (M.μ.app X)
  rw [← Category.assoc, hf, Category.assoc, hg]; conv_lhs => rhs; rhs; rw [hde]
  simp only [(M : C ⥤ C).map_comp, Category.assoc]

/-- Right-multiplication coherence for `T.μ` satisfied by `semialgebraStrictLiftingApp L` whenever
`L` satisfies `SatisfiesUnitAbsorption`. -/
@[reassoc] theorem semialgebraStrictLiftingApp_mul_right (L : SemialgebraStrictLifting M T)
    (hL : SemialgebraStrictLifting.SatisfiesUnitAbsorption L) (X : C) :
    M.map (T.μ.app X) ≫ semialgebraStrictLiftingApp L X =
      semialgebraStrictLiftingApp L (T.obj X) ≫
        T.map (semialgebraStrictLiftingApp L X) ≫ T.μ.app (M.obj X) := by
  let F (Z : C) : M.Semialgebra := { A := M.obj Z, a := M.μ.app Z, assoc := (M.assoc Z).symm }
  let η (Z : C) : Z ⟶ M.obj Z := M.η.app Z
  let μT (Z : C) : T.obj (T.obj Z) ⟶ T.obj Z := T.μ.app Z
  let B₀ : M.Semialgebra := { A := T.obj (M.obj X), a := L.str (F X), assoc := L.str_assoc (F X) }
  have hk : μT X ≫ T.map (η X) = T.map (T.map (η X)) ≫ μT (M.obj X) :=
    (Monad.mu_naturality C T (η X)).symm
  have hm : M.map (μT (M.obj X)) ≫ L.str (F X) = L.str B₀ ≫ μT (M.obj X) := L.str_μ (F X)
  have hlj : L.str B₀ =
      M.map (T.map (η (T.obj (M.obj X)))) ≫ L.str (F (T.obj (M.obj X))) ≫ T.map (L.str (F X)) :=
    semialgebraStrictLifting_str_eq_free L hL B₀
  have hi : M.map (T.map (M.map (T.map (η X)))) ≫ L.str (F (T.obj (M.obj X))) =
      L.str (F (T.obj X)) ≫ T.map (M.map (T.map (η X))) :=
    L.str_hom ((Semialgebra.free M).map (T.map (η X)))
  have hh : T.map (η X) ≫ η (T.obj (M.obj X)) = η (T.obj X) ≫ M.map (T.map (η X)) :=
    Monad.unit_naturality C M (T.map (η X))
  change M.map (μT X) ≫ (M.map (T.map (η X)) ≫ L.str (F X)) =
    (M.map (T.map (η (T.obj X))) ≫ L.str (F (T.obj X))) ≫
      T.map (M.map (T.map (η X)) ≫ L.str (F X)) ≫ μT (M.obj X)
  rw [← (M : C ⥤ C).map_comp_assoc, hk, (M : C ⥤ C).map_comp_assoc, hm, hlj]
  simp only [Category.assoc]
  rw [← (M : C ⥤ C).map_comp_assoc, ← (T : C ⥤ C).map_comp, hh, (T : C ⥤ C).map_comp,
    (M : C ⥤ C).map_comp_assoc, reassoc_of% hi, (T : C ⥤ C).map_comp, Category.assoc]

/-- Weak distributive law induced by a strict lifting `L : SemialgebraStrictLifting M T`
satisfying `SatisfiesUnitAbsorption`. -/
def weakDistributiveLawOfSemialgebraStrictLifting (L : SemialgebraStrictLifting M T)
    (hL : SemialgebraStrictLifting.SatisfiesUnitAbsorption L) : WeakDistributiveLaw M T where
  app X := semialgebraStrictLiftingApp L X
  naturality _ _ f := semialgebraStrictLiftingApp_naturality L f
  unit_right X := semialgebraStrictLiftingApp_unit_right L X
  mul_left X := semialgebraStrictLiftingApp_mul_left L X
  mul_right X := semialgebraStrictLiftingApp_mul_right L hL X

@[simp, grind =] lemma weakDistributiveLawOfSemialgebraStrictLifting_app
    (L : SemialgebraStrictLifting M T)
    (hL : SemialgebraStrictLifting.SatisfiesUnitAbsorption L) (X : C) :
    (weakDistributiveLawOfSemialgebraStrictLifting L hL).app X =
      M.map (T.map (M.η.app X)) ≫ L.str ((Semialgebra.free M).obj X) := by rfl

/-- Extracting the weak distributive law from `l.toSemialgebraStrictLifting` recovers `l`. -/
@[simp, grind =] theorem weakDistributiveLawOfSemialgebraStrictLifting_toSemialgebraStrictLifting
    (l : WeakDistributiveLaw M T) :
    weakDistributiveLawOfSemialgebraStrictLifting l.toSemialgebraStrictLifting
        (toSemialgebraStrictLifting_satisfiesUnitAbsorption l) = l := by
  ext X
  let ηX : X ⟶ M.obj X := M.η.app X
  have hru : M.map ηX ≫ M.μ.app X = 𝟙 (M.obj X) := M.right_unit X
  change M.map (T.map ηX) ≫ l.app (M.obj X) ≫ T.map (M.μ.app X) = l.app X
  rw [l.app_naturality_assoc ηX, ← (T : C ⥤ C).map_comp, hru, (T : C ⥤ C).map_id,
    Category.comp_id]

/-- Constructing the semialgebra strict lifting of `weakDistributiveLawOfSemialgebraStrictLifting`
recovers `L` whenever `L` satisfies `SatisfiesUnitAbsorption`. -/
@[simp, grind =] theorem toSemialgebraStrictLifting_weakDistributiveLawOfSemialgebraStrictLifting
    (L : SemialgebraStrictLifting M T)
    (hL : SemialgebraStrictLifting.SatisfiesUnitAbsorption L) :
    (weakDistributiveLawOfSemialgebraStrictLifting L hL).toSemialgebraStrictLifting = L := by
  ext A; exact (Category.assoc _ _ _).trans (semialgebraStrictLifting_str_eq_free L hL A).symm

/-- Bijection between weak distributive laws `M ∘ T ⟹ T ∘ M` and strict liftings of `T` to
`M.Semialgebra` satisfying `SatisfiesUnitAbsorption`. -/
def weakDistributiveLawEquivSemialgebraStrictLifting (M T : Monad C) :
    WeakDistributiveLaw M T ≃
      {L : SemialgebraStrictLifting M T //
        SemialgebraStrictLifting.SatisfiesUnitAbsorption L} where
  toFun l := ⟨l.toSemialgebraStrictLifting, toSemialgebraStrictLifting_satisfiesUnitAbsorption l⟩
  invFun L := weakDistributiveLawOfSemialgebraStrictLifting L.1 L.2
  left_inv l := weakDistributiveLawOfSemialgebraStrictLifting_toSemialgebraStrictLifting l
  right_inv L := Subtype.ext
    (toSemialgebraStrictLifting_weakDistributiveLawOfSemialgebraStrictLifting L.1 L.2)

@[simp, grind =] lemma weakDistributiveLawEquivSemialgebraStrictLifting_apply_coe
    (l : WeakDistributiveLaw M T) :
    ((weakDistributiveLawEquivSemialgebraStrictLifting M T l) : SemialgebraStrictLifting M T) =
      l.toSemialgebraStrictLifting := by rfl

@[simp, grind =] lemma weakDistributiveLawEquivSemialgebraStrictLifting_symm_apply_app
    (L : {L : SemialgebraStrictLifting M T //
      SemialgebraStrictLifting.SatisfiesUnitAbsorption L}) (X : C) :
    ((weakDistributiveLawEquivSemialgebraStrictLifting M T).symm L).app X =
      M.map (T.map (M.η.app X)) ≫ L.1.str ((Semialgebra.free M).obj X) := by rfl

/-- Bijection between weak distributive laws `M ∘ T ⟹ T ∘ M` and monad liftings of `T` to
`M.Semialgebra` satisfying `SatisfiesUnitAbsorption`. -/
def weakDistributiveLawEquivSemialgebraMonadLifting (M T : Monad C) :
    WeakDistributiveLaw M T ≃
      {N : SemialgebraMonadLifting M T // SemialgebraMonadLifting.SatisfiesUnitAbsorption N} :=
  (weakDistributiveLawEquivSemialgebraStrictLifting M T).trans
    (Equiv.subtypeEquiv SemialgebraStrictLifting.equivMonadLifting fun L ↦
      (satisfiesUnitAbsorption_equivMonadLifting L).symm)

@[simp, grind =] lemma weakDistributiveLawEquivSemialgebraMonadLifting_apply_lifted
    (l : WeakDistributiveLaw M T) :
    ((weakDistributiveLawEquivSemialgebraMonadLifting M T l) :
      SemialgebraMonadLifting M T).lifted = l.liftedSemialgebraMonad := by rfl

end WeakDistributiveLawLiftings

section SemifreeLiftings

variable {C : Type u} [Category.{v} C] {M T : Monad C}

private lemma semialgebra_str_eq (L : SemialgebraStrictLifting M T) {X₀ : C}
    {a₁ a₂ : M.obj X₀ ⟶ X₀} (asc₁ : M.μ.app X₀ ≫ a₁ = M.map a₁ ≫ a₁)
    (asc₂ : M.μ.app X₀ ≫ a₂ = M.map a₂ ≫ a₂) (ha : a₁ = a₂) :
    L.str ⟨X₀, a₁, asc₁⟩ = L.str ⟨X₀, a₂, asc₂⟩ := by subst ha; rfl

private lemma algebra_str_eq {S : Monad C} (Ls : StrictLifting S T) {X₀ : C}
    {a₁ a₂ : S.obj X₀ ⟶ X₀} (u₁ : S.η.app X₀ ≫ a₁ = 𝟙 X₀)
    (asc₁ : S.μ.app X₀ ≫ a₁ = S.map a₁ ≫ a₁) (u₂ : S.η.app X₀ ≫ a₂ = 𝟙 X₀)
    (asc₂ : S.μ.app X₀ ≫ a₂ = S.map a₂ ≫ a₂) (ha : a₁ = a₂) :
    Ls.str ⟨X₀, a₁, u₁, asc₁⟩ = Ls.str ⟨X₀, a₂, u₂, asc₂⟩ := by subst ha; rfl

variable [HasBinaryCoproducts C]

/-- Bijection between strict liftings of `T` to `M.Semialgebra` and strict liftings of `T` to
`(semifree M).Algebra`. -/
noncomputable def semialgebraStrictLiftingEquivSemifreeStrictLifting (M T : Monad C) :
    SemialgebraStrictLifting M T ≃ StrictLifting (semifree M) T where
  toFun L :=
    { str Y := coprod.desc (𝟙 (T.obj Y.A)) (L.str ((semifreeAlgebraToSemialgebra M).obj Y))
      str_unit Y := coprod.inl_desc _ _
      str_assoc Y := ((semialgebraToSemifreeAlgebra M).obj
        (L.toMonad.obj ((semifreeAlgebraToSemialgebra M).obj Y))).assoc
      str_hom g := ((semialgebraToSemifreeAlgebra M).map
        (L.toMonad.map ((semifreeAlgebraToSemialgebra M).map g))).h
      str_η Y := by
        let α : Y.A ⨿ M.obj Y.A ⟶ Y.A := Y.a
        let Ys : M.Semialgebra :=
          { A := Y.A, a := coprod.inr ≫ α,
            assoc := ((semifreeAlgebraToSemialgebra M).obj Y).assoc }
        have hunit : (coprod.inl : Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α = 𝟙 Y.A := Y.unit
        change coprod.map (T.η.app Y.A) (M.map (T.η.app Y.A)) ≫
          coprod.desc (𝟙 (T.obj Y.A)) (L.str Ys) = α ≫ T.η.app Y.A
        rw [coprod.map_desc, Category.comp_id, L.str_η Ys]
        refine coprod.hom_ext ?_ (by rw [coprod.inr_desc]; exact Category.assoc _ _ _)
        rw [coprod.inl_desc]
        exact (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (T.η.app Y.A : Y.A ⟶ T.obj Y.A)) hunit)).trans (Category.id_comp _)).symm
      str_μ Y := by
        let Ys : M.Semialgebra :=
          { A := Y.A, a := coprod.inr ≫ Y.a,
            assoc := ((semifreeAlgebraToSemialgebra M).obj Y).assoc }
        let B₁ := (semialgebraToSemifreeAlgebra M).obj (L.toMonad.obj Ys)
        have hLBs : L.str ((semifreeAlgebraToSemialgebra M).obj B₁) = L.str (L.toMonad.obj Ys) :=
          semialgebra_str_eq L _ _ (coprod.inr_desc (𝟙 (T.obj Y.A)) (L.str Ys))
        let strB₁ : M.obj (T.obj (T.obj Y.A)) ⟶ T.obj (T.obj Y.A) :=
          L.str ((semifreeAlgebraToSemialgebra M).obj B₁)
        let μY : T.obj (T.obj Y.A) ⟶ T.obj Y.A := T.μ.app Y.A
        change coprod.map μY (M.map μY) ≫ coprod.desc (𝟙 (T.obj Y.A)) (L.str Ys) =
          coprod.desc (𝟙 (T.obj (T.obj Y.A))) strB₁ ≫ μY
        refine coprod.hom_ext ?_ ?_
        · rw [coprod.inl_map_assoc, coprod.inl_desc, Category.comp_id, coprod.inl_desc_assoc,
            Category.id_comp]
        · rw [coprod.inr_map_assoc, coprod.inr_desc, L.str_μ Ys, coprod.inr_desc_assoc]
          exact congrArg (· ≫ μY) hLBs.symm }
  invFun Ls :=
    { str A := (coprod.inr : M.obj (T.obj A.A) ⟶ T.obj A.A ⨿ M.obj (T.obj A.A)) ≫
        Ls.str ((semialgebraToSemifreeAlgebra M).obj A)
      str_assoc A := ((semifreeAlgebraToSemialgebra M).obj
        (Ls.toMonad.obj ((semialgebraToSemifreeAlgebra M).obj A))).assoc
      str_hom f := ((semifreeAlgebraToSemialgebra M).map
        (Ls.toMonad.map ((semialgebraToSemifreeAlgebra M).map f))).h
      str_η A := by
        let As := (semialgebraToSemifreeAlgebra M).obj A
        let strAs : T.obj A.A ⨿ M.obj (T.obj A.A) ⟶ T.obj A.A := Ls.str As
        let ηTA : A.A ⟶ T.obj A.A := T.η.app A.A
        have h := congrArg ((coprod.inr : M.obj A.A ⟶ A.A ⨿ M.obj A.A) ≫ ·) (Ls.str_η As)
        change (coprod.inr : M.obj A.A ⟶ A.A ⨿ M.obj A.A) ≫ (coprod.map ηTA (M.map ηTA) ≫ strAs) =
          (coprod.inr : M.obj A.A ⟶ A.A ⨿ M.obj A.A) ≫ (coprod.desc (𝟙 A.A) A.a ≫ ηTA) at h
        rw [coprod.inr_map_assoc, coprod.inr_desc_assoc] at h; exact h
      str_μ A := by
        let As := (semialgebraToSemifreeAlgebra M).obj A
        let strAs : T.obj A.A ⨿ M.obj (T.obj A.A) ⟶ T.obj A.A := Ls.str As
        let inrTA : M.obj (T.obj A.A) ⟶ T.obj A.A ⨿ M.obj (T.obj A.A) := coprod.inr
        let μTA : T.obj (T.obj A.A) ⟶ T.obj A.A := T.μ.app A.A
        let C₁ : M.Semialgebra :=
          { A := T.obj A.A, a := inrTA ≫ strAs,
            assoc := ((semifreeAlgebraToSemialgebra M).obj (Ls.toMonad.obj As)).assoc }
        have hstr : coprod.desc (𝟙 (T.obj A.A)) (inrTA ≫ strAs) = strAs := by
          refine coprod.hom_ext ?_ (coprod.inr_desc _ _)
          have hu : (coprod.inl : T.obj A.A ⟶ _) ≫ strAs = 𝟙 (T.obj A.A) := Ls.str_unit As
          rw [coprod.inl_desc, hu]
        let strAs₂ : T.obj (T.obj A.A) ⨿ M.obj (T.obj (T.obj A.A)) ⟶ T.obj (T.obj A.A) :=
          Ls.str (Ls.toMonad.obj As)
        let strC₁ : T.obj (T.obj A.A) ⨿ M.obj (T.obj (T.obj A.A)) ⟶ T.obj (T.obj A.A) :=
          Ls.str ((semialgebraToSemifreeAlgebra M).obj C₁)
        have hLCs' : strC₁ = strAs₂ := algebra_str_eq Ls _ _ _ _ hstr
        let inrTTA : M.obj (T.obj (T.obj A.A)) ⟶
            T.obj (T.obj A.A) ⨿ M.obj (T.obj (T.obj A.A)) := coprod.inr
        have h := congrArg (inrTTA ≫ ·) (Ls.str_μ As)
        change inrTTA ≫ (coprod.map μTA (M.map μTA) ≫ strAs) = inrTTA ≫ (strAs₂ ≫ μTA) at h
        rw [coprod.inr_map_assoc, ← hLCs'] at h
        exact h.trans (Category.assoc _ _ _).symm }
  left_inv L := by
    ext A
    let SinvS := (semifreeAlgebraToSemialgebra M).obj ((semialgebraToSemifreeAlgebra M).obj A)
    have hLA : L.str SinvS = L.str A := semialgebra_str_eq L _ _ (coprod.inr_desc (𝟙 A.A) A.a)
    let strAA : M.obj (T.obj A.A) ⟶ T.obj A.A := L.str SinvS
    exact (coprod.inr_desc (𝟙 (T.obj A.A)) strAA).trans hLA
  right_inv Ls := by
    ext Y
    let α : Y.A ⨿ M.obj Y.A ⟶ Y.A := Y.a
    have hα : coprod.desc (𝟙 Y.A) ((coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α) = α := by
      refine coprod.hom_ext ?_ (coprod.inr_desc _ _)
      have huY : (coprod.inl : Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ α = 𝟙 Y.A := Y.unit
      rw [coprod.inl_desc, huY]
    let SSinv := (semialgebraToSemifreeAlgebra M).obj ((semifreeAlgebraToSemialgebra M).obj Y)
    let strYY : T.obj Y.A ⨿ M.obj (T.obj Y.A) ⟶ T.obj Y.A := Ls.str SSinv
    let strY : T.obj Y.A ⨿ M.obj (T.obj Y.A) ⟶ T.obj Y.A := Ls.str Y
    have hLY' : strYY = strY := algebra_str_eq Ls _ _ _ _ hα
    have hu : (coprod.inl : T.obj Y.A ⟶ _) ≫ strY = 𝟙 (T.obj Y.A) := Ls.str_unit Y
    change coprod.desc (𝟙 (T.obj Y.A)) ((coprod.inr : M.obj (T.obj Y.A) ⟶ _) ≫ strYY) = strY
    rw [hLY']; refine coprod.hom_ext ?_ (coprod.inr_desc _ _); rw [coprod.inl_desc, hu]

@[simp, grind =] lemma semialgebraStrictLiftingEquivSemifreeStrictLifting_apply_str
    (L : SemialgebraStrictLifting M T) (Y : (semifree M).Algebra) :
    (semialgebraStrictLiftingEquivSemifreeStrictLifting M T L).str Y =
      coprod.desc (𝟙 (T.obj Y.A)) (L.str ((semifreeAlgebraToSemialgebra M).obj Y)) := by rfl

@[simp, grind =] lemma semialgebraStrictLiftingEquivSemifreeStrictLifting_symm_apply_str
    (Ls : StrictLifting (semifree M) T) (A : M.Semialgebra) :
    ((semialgebraStrictLiftingEquivSemifreeStrictLifting M T).symm Ls).str A =
      (coprod.inr : M.obj (T.obj A.A) ⟶ T.obj A.A ⨿ M.obj (T.obj A.A)) ≫
        Ls.str ((semialgebraToSemifreeAlgebra M).obj A) := by rfl

/-- Bijection between monad liftings of `T` to `M.Semialgebra` and monad liftings of `T` to
`(semifree M).Algebra`. -/
noncomputable def semialgebraMonadLiftingEquivSemifreeMonadLifting (M T : Monad C) :
    SemialgebraMonadLifting M T ≃ AlgebraMonadLifting (semifree M) T :=
  SemialgebraStrictLifting.equivMonadLifting.symm.trans
    ((semialgebraStrictLiftingEquivSemifreeStrictLifting M T).trans
      StrictLifting.equivMonadLifting)

/-- Forward conjugation identity on underlying endofunctors: the lifted endofunctor on
`(semifree M).Algebra` equals `semifreeAlgebraToSemialgebra M ⋙ N.lifted ⋙
semialgebraToSemifreeAlgebra M`. -/
theorem semialgebraMonadLiftingEquivSemifreeMonadLifting_lifted_toFunctor
    (N : SemialgebraMonadLifting M T) :
    ((semialgebraMonadLiftingEquivSemifreeMonadLifting M T N).lifted :
        (semifree M).Algebra ⥤ (semifree M).Algebra) =
      semifreeAlgebraToSemialgebra M ⋙
        (N.lifted : M.Semialgebra ⥤ M.Semialgebra) ⋙ semialgebraToSemifreeAlgebra M := by
  obtain ⟨L, rfl⟩ := SemialgebraStrictLifting.equivMonadLifting.surjective N
  have hL := SemialgebraStrictLifting.equivMonadLifting.symm_apply_apply L
  change ((semialgebraStrictLiftingEquivSemifreeStrictLifting M T
      (SemialgebraStrictLifting.equivMonadLifting.symm
        (SemialgebraStrictLifting.equivMonadLifting L))).toMonad : _ ⥤ _) =
    semifreeAlgebraToSemialgebra M ⋙ (L.toMonad : _ ⥤ _) ⋙ semialgebraToSemifreeAlgebra M
  rw [hL]; rfl

/-- Inverse conjugation identity on underlying endofunctors: the lifted endofunctor on
`M.Semialgebra` equals `semialgebraToSemifreeAlgebra M ⋙ Ns.lifted ⋙
semifreeAlgebraToSemialgebra M`. -/
theorem semialgebraMonadLiftingEquivSemifreeMonadLifting_symm_lifted_toFunctor
    (Ns : AlgebraMonadLifting (semifree M) T) :
    (((semialgebraMonadLiftingEquivSemifreeMonadLifting M T).symm Ns).lifted :
        M.Semialgebra ⥤ M.Semialgebra) =
      semialgebraToSemifreeAlgebra M ⋙
        (Ns.lifted : (semifree M).Algebra ⥤ (semifree M).Algebra) ⋙
          semifreeAlgebraToSemialgebra M := by
  obtain ⟨Ls, rfl⟩ := StrictLifting.equivMonadLifting.surjective Ns
  have hLs := StrictLifting.equivMonadLifting.symm_apply_apply Ls
  change (((semialgebraStrictLiftingEquivSemifreeStrictLifting M T).symm
      (StrictLifting.equivMonadLifting.symm (StrictLifting.equivMonadLifting Ls))).toMonad :
      _ ⥤ _) =
    semialgebraToSemifreeAlgebra M ⋙ (Ls.toMonad : _ ⥤ _) ⋙ semifreeAlgebraToSemialgebra M
  rw [hLs]; rfl

end SemifreeLiftings

section RestrictedSemifreeDistributiveLaw

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] {M T : Monad C}

/-- Right-summand natural transformation `M ∘ T ⟹ T ∘ semifree M` extracted by precomposing a
distributive law `δ : DistributiveLaw (semifree M) T` with `coprod.inr`. -/
noncomputable def semifreeDistributiveLawRight (δ : DistributiveLaw (semifree M) T) :
    (T : C ⥤ C) ⋙ (M : C ⥤ C) ⟶ (semifree M : C ⥤ C) ⋙ (T : C ⥤ C) where
  app X := (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X
  naturality X Y f := by
    let δX : T.obj X ⨿ M.obj (T.obj X) ⟶ T.obj (X ⨿ M.obj X) := δ.app X
    let δY : T.obj Y ⨿ M.obj (T.obj Y) ⟶ T.obj (Y ⨿ M.obj Y) := δ.app Y
    have hnat : coprod.map (T.map f) (M.map (T.map f)) ≫ δY =
        δX ≫ T.map (coprod.map f (M.map f)) := δ.app_naturality f
    change M.map (T.map f) ≫ (coprod.inr ≫ δY) =
      (coprod.inr ≫ δX) ≫ T.map (coprod.map f (M.map f))
    rw [← coprod.inr_map_assoc, hnat, Category.assoc]

@[simp, grind =] lemma semifreeDistributiveLawRight_app (δ : DistributiveLaw (semifree M) T)
    (X : C) : (semifreeDistributiveLawRight δ).app X =
      (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X := by rfl

/-- Coproduct decomposition `δ.app X = coprod.desc (T.map coprod.inl) (δ^r.app X)` implied by
`δ.unit_left`. -/
theorem semifreeDistributiveLaw_app_eq_desc (δ : DistributiveLaw (semifree M) T) (X : C) :
    δ.app X = coprod.desc (T.map (coprod.inl : X ⟶ X ⨿ M.obj X))
      ((semifreeDistributiveLawRight δ).app X) := by
  let δX : T.obj X ⨿ M.obj (T.obj X) ⟶ T.obj (X ⨿ M.obj X) := δ.app X
  have hul : (coprod.inl : T.obj X ⟶ _) ≫ δX = T.map (coprod.inl : X ⟶ X ⨿ M.obj X) :=
    δ.unit_left X
  change δX = coprod.desc (T.map (coprod.inl : X ⟶ X ⨿ M.obj X)) (coprod.inr ≫ δX)
  refine coprod.hom_ext ?_ (coprod.inr_desc _ _).symm; rw [coprod.inl_desc, hul]

/-- Right-summand restriction condition `inr ≫ δ.app X = inr ≫ δ.app X ≫ T[η^M_X ≫ inr, inr]`
characterizing Beck distributive laws of `semifree M` over `T` coming from weak distributive laws
of `M` over `T`. -/
def IsRestrictedSemifreeDistributiveLaw (δ : DistributiveLaw (semifree M) T) : Prop :=
  ∀ X : C, (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X =
    (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X ≫
      T.map (coprod.desc (M.η.app X ≫ coprod.inr) coprod.inr)

lemma isRestrictedSemifreeDistributiveLaw_def (δ : DistributiveLaw (semifree M) T) :
    IsRestrictedSemifreeDistributiveLaw δ = (∀ X : C,
      (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X =
        (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X ≫
          T.map (coprod.desc (M.η.app X ≫ coprod.inr) coprod.inr)) := by rfl

@[simp, grind =] lemma isRestrictedSemifreeDistributiveLaw_iff
    (δ : DistributiveLaw (semifree M) T) :
    IsRestrictedSemifreeDistributiveLaw δ ↔ ∀ X : C,
      (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X =
        (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫ δ.app X ≫
          T.map (coprod.desc (M.η.app X ≫ coprod.inr) coprod.inr) := Iff.rfl

/-- Simplified right-component formulation of `IsRestrictedSemifreeDistributiveLaw` via
`semifreeDistributiveLawRight δ`. -/
theorem isRestrictedSemifreeDistributiveLaw_iff_right (δ : DistributiveLaw (semifree M) T) :
    IsRestrictedSemifreeDistributiveLaw δ ↔ ∀ X : C, (semifreeDistributiveLawRight δ).app X =
      (semifreeDistributiveLawRight δ).app X ≫
        T.map (coprod.desc (M.η.app X ≫ coprod.inr) coprod.inr) := by
  rw [isRestrictedSemifreeDistributiveLaw_iff]; refine forall_congr' fun X ↦ ?_
  let δX : T.obj X ⨿ M.obj (T.obj X) ⟶ T.obj (X ⨿ M.obj X) := δ.app X
  let rX : X ⨿ M.obj X ⟶ X ⨿ M.obj X := coprod.desc (M.η.app X ≫ coprod.inr) coprod.inr
  change (coprod.inr ≫ δX = coprod.inr ≫ δX ≫ T.map rX) ↔
    (coprod.inr ≫ δX = (coprod.inr ≫ δX) ≫ T.map rX)
  rw [Category.assoc]

/-- Right-summand evaluation formula for the Beck distributive law of `semifree M` over `T`
associated to `L : SemialgebraStrictLifting M T`. -/
theorem inr_semifreeDistributiveLaw_of_semialgebraStrictLifting (L : SemialgebraStrictLifting M T)
    (X : C) : (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫
      ((distributiveLawEquivStrictLifting (semifree M) T).symm
        (semialgebraStrictLiftingEquivSemifreeStrictLifting M T L)).app X =
      M.map (T.map (coprod.inl : X ⟶ X ⨿ M.obj X)) ≫
        L.str ((semifreeAlgebraToSemialgebra M).obj ((semifree M).free.obj X)) := by
  let inlX : X ⟶ X ⨿ M.obj X := coprod.inl
  let strFree : M.obj (T.obj (X ⨿ M.obj X)) ⟶ T.obj (X ⨿ M.obj X) :=
    L.str ((semifreeAlgebraToSemialgebra M).obj ((semifree M).free.obj X))
  change (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫
      (coprod.map (T.map inlX) (M.map (T.map inlX)) ≫
        coprod.desc (𝟙 (T.obj (X ⨿ M.obj X))) strFree) = M.map (T.map inlX) ≫ strFree
  rw [coprod.inr_map_assoc, coprod.inr_desc]

/-- Under `semialgebraStrictLiftingEquivSemifreeStrictLifting` and
`distributiveLawEquivStrictLifting`, `SatisfiesUnitAbsorption` holds if and only if
`IsRestrictedSemifreeDistributiveLaw` holds. -/
theorem satisfiesUnitAbsorption_iff_isRestrictedSemifreeDistributiveLaw
    (δ : DistributiveLaw (semifree M) T) :
    SemialgebraStrictLifting.SatisfiesUnitAbsorption
        ((semialgebraStrictLiftingEquivSemifreeStrictLifting M T).symm
          (distributiveLawEquivStrictLifting (semifree M) T δ)) ↔
      IsRestrictedSemifreeDistributiveLaw δ := by
  let Ls := distributiveLawEquivStrictLifting (semifree M) T δ
  let L := (semialgebraStrictLiftingEquivSemifreeStrictLifting M T).symm Ls
  let δr (Z : C) : M.obj (T.obj Z) ⟶ T.obj (Z ⨿ M.obj Z) :=
    (coprod.inr : M.obj (T.obj Z) ⟶ T.obj Z ⨿ M.obj (T.obj Z)) ≫ δ.app Z
  constructor
  · intro hL
    let l := (weakDistributiveLawEquivSemialgebraStrictLifting M T).symm ⟨L, hL⟩
    have hLl : L = l.toSemialgebraStrictLifting := congrArg Subtype.val
      ((weakDistributiveLawEquivSemialgebraStrictLifting M T).apply_symm_apply ⟨L, hL⟩).symm
    have hδ : δ = (distributiveLawEquivStrictLifting (semifree M) T).symm
        (semialgebraStrictLiftingEquivSemifreeStrictLifting M T L) := by simp [L, Ls]
    rw [isRestrictedSemifreeDistributiveLaw_iff]; intro X
    let inlX : X ⟶ X ⨿ M.obj X := coprod.inl
    let rX : X ⨿ M.obj X ⟶ X ⨿ M.obj X := coprod.desc (M.η.app X ≫ coprod.inr) coprod.inr
    have hinr : δr X = M.map (T.map inlX) ≫ l.app (X ⨿ M.obj X) ≫ T.map (semifreeμRight M X) := by
      change (coprod.inr : M.obj (T.obj X) ⟶ _) ≫ δ.app X = _
      rw [hδ, inr_semifreeDistributiveLaw_of_semialgebraStrictLifting, hLl,
        WeakDistributiveLaw.toSemialgebraStrictLifting_str]
      change M.map (T.map inlX) ≫ (l.app (X ⨿ M.obj X) ≫
        T.map ((coprod.inr : M.obj (X ⨿ M.obj X) ⟶ _) ≫
          coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X))) = _
      rw [coprod.inr_desc]
    have hμr : semifreeμRight M X ≫ rX = semifreeμRight M X := by
      dsimp only [rX]; rw [semifreeμRight_def, Category.assoc, Category.assoc, coprod.inr_desc]
    let inrTX : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X) := coprod.inr
    change δr X = inrTX ≫ (δ.app X ≫ T.map rX)
    calc δr X = M.map (T.map inlX) ≫ l.app (X ⨿ M.obj X) ≫ T.map (semifreeμRight M X) := hinr
      _ = M.map (T.map inlX) ≫ l.app (X ⨿ M.obj X) ≫ T.map (semifreeμRight M X) ≫ T.map rX := by
          rw [← (T : C ⥤ C).map_comp, hμr]
      _ = δr X ≫ T.map rX := by
          rw [← Category.assoc (l.app _), ← Category.assoc (M.map _), ← hinr]
      _ = inrTX ≫ (δ.app X ≫ T.map rX) := Category.assoc _ _ _
  · intro hδ
    rw [SemialgebraStrictLifting.satisfiesUnitAbsorption_iff]; intro A
    let rA : A.A ⨿ M.obj A.A ⟶ A.A ⨿ M.obj A.A :=
      coprod.desc (M.η.app A.A ≫ coprod.inr) coprod.inr
    let kA : A.A ⨿ M.obj A.A ⟶ A.A := coprod.desc (𝟙 A.A) A.a
    have hLstr : L.str A = δr A.A ≫ T.map kA :=
      (Category.assoc (coprod.inr : M.obj (T.obj A.A) ⟶ _) (δ.app A.A) (T.map kA)).symm
    rw [hLstr]
    have hδA : δr A.A = δr A.A ≫ T.map rA :=
      (isRestrictedSemifreeDistributiveLaw_iff δ |>.mp hδ A.A).trans (Category.assoc _ _ _).symm
    have hnat {X Y : C} (f : X ⟶ Y) :
        M.map (T.map f) ≫ δr Y = δr X ≫ T.map (coprod.map f (M.map f)) :=
      (semifreeDistributiveLawRight δ).naturality f
    have hcoprod : coprod.map (M.η.app A.A) (M.map (M.η.app A.A)) ≫
          coprod.map A.a (M.map A.a) ≫ kA = rA ≫ kA := by
      dsimp only [rA, kA]
      rw [coprod.map_desc, Category.comp_id, coprod.map_desc, A.map_η_comp_map_a_comp_a,
        coprod.desc_comp, Category.assoc, coprod.inr_desc]; rfl
    calc
      δr A.A ≫ T.map kA = δr A.A ≫ T.map rA ≫ T.map kA := by
            conv_lhs => rw [hδA]; exact Category.assoc _ _ _
      _ = δr A.A ≫ T.map (coprod.map (M.η.app A.A) (M.map (M.η.app A.A)) ≫
            coprod.map A.a (M.map A.a) ≫ kA) := by rw [← (T : C ⥤ C).map_comp, hcoprod]
      _ = δr A.A ≫ T.map (coprod.map (M.η.app A.A) (M.map (M.η.app A.A))) ≫
            T.map (coprod.map A.a (M.map A.a)) ≫ T.map kA := by
            rw [(T : C ⥤ C).map_comp, (T : C ⥤ C).map_comp]
      _ = M.map (T.map (M.η.app A.A)) ≫ M.map (T.map A.a) ≫ δr A.A ≫ T.map kA := by
            rw [← reassoc_of% hnat (M.η.app A.A : A.A ⟶ M.obj A.A), ← reassoc_of% hnat A.a]

/-- Bijection between weak distributive laws `M ∘ T ⟹ T ∘ M` and strong Beck distributive laws
`semifree M ∘ T ⟹ T ∘ semifree M` satisfying `IsRestrictedSemifreeDistributiveLaw`. -/
noncomputable def weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw (M T : Monad C) :
    WeakDistributiveLaw M T ≃
      {δ : DistributiveLaw (semifree M) T // IsRestrictedSemifreeDistributiveLaw δ} :=
  (weakDistributiveLawEquivSemialgebraStrictLifting M T).trans
    (Equiv.subtypeEquiv
      ((semialgebraStrictLiftingEquivSemifreeStrictLifting M T).trans
        (distributiveLawEquivStrictLifting (semifree M) T).symm) fun L ↦ by
      have h := satisfiesUnitAbsorption_iff_isRestrictedSemifreeDistributiveLaw
        ((distributiveLawEquivStrictLifting (semifree M) T).symm
          (semialgebraStrictLiftingEquivSemifreeStrictLifting M T L))
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h; exact h)

/-- Explicit right-summand component formula `inr ≫ δ_X = M(T inl) ≫ l_{X ⨿ M X} ≫ T(μ^{s,r}_X)`
for `δ = (weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw M T l).1`. -/
@[reassoc] theorem inr_weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw_app
    (l : WeakDistributiveLaw M T) (X : C) :
    (coprod.inr : M.obj (T.obj X) ⟶ T.obj X ⨿ M.obj (T.obj X)) ≫
        (weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw M T l).1.app X =
      M.map (T.map (coprod.inl : X ⟶ X ⨿ M.obj X)) ≫
        l.app (X ⨿ M.obj X) ≫ T.map (semifreeμRight M X) := by
  change (coprod.inr : M.obj (T.obj X) ⟶ _) ≫ ((distributiveLawEquivStrictLifting (semifree M)
    T).symm (semialgebraStrictLiftingEquivSemifreeStrictLifting M T
      l.toSemialgebraStrictLifting)).app X = _
  rw [inr_semifreeDistributiveLaw_of_semialgebraStrictLifting,
    WeakDistributiveLaw.toSemialgebraStrictLifting_str]
  change M.map (T.map coprod.inl) ≫ (l.app (X ⨿ M.obj X) ≫ T.map
    ((coprod.inr : M.obj (X ⨿ M.obj X) ⟶ _) ≫
      coprod.desc (𝟙 (X ⨿ M.obj X)) (semifreeμRight M X))) = _
  rw [coprod.inr_desc]

/-- Explicit component formula recovering the weak distributive law `M ∘ T ⟹ T ∘ M` from a
restricted strong Beck distributive law `δ : DistributiveLaw (semifree M) T`. -/
@[simp, grind =] theorem weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw_symm_app
    (δ : {δ : DistributiveLaw (semifree M) T // IsRestrictedSemifreeDistributiveLaw δ}) (X : C) :
    ((weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw M T).symm δ).app X =
      M.map (T.map (M.η.app X)) ≫ (coprod.inr : M.obj (T.obj (M.obj X)) ⟶ _) ≫
        δ.1.app (M.obj X) ≫ T.map (coprod.desc (𝟙 (M.obj X)) (M.μ.app X)) := by rfl

end RestrictedSemifreeDistributiveLaw

section PlotkinVsSemifreeSeparation

/-- Strong Beck distributive law of `semifree setTypeMonad` over `exceptTypeMonad Bool` on
`Type 0` induced by the non-strong weak distributive law `setExceptWeakDistributiveLaw Bool`. -/
noncomputable def setExceptSemifreeDistributiveLaw :
    DistributiveLaw (semifree setTypeMonad) (exceptTypeMonad Bool) :=
  (weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw
    setTypeMonad (exceptTypeMonad Bool) (setExceptWeakDistributiveLaw Bool)).1

/-- `setExceptSemifreeDistributiveLaw` satisfies `IsRestrictedSemifreeDistributiveLaw`. -/
theorem isRestrictedSemifreeDistributiveLaw_setExceptSemifreeDistributiveLaw :
    IsRestrictedSemifreeDistributiveLaw setExceptSemifreeDistributiveLaw :=
  (weakDistributiveLawEquivRestrictedSemifreeDistributiveLaw
    setTypeMonad (exceptTypeMonad Bool) (setExceptWeakDistributiveLaw Bool)).2

/-- `DistributiveLaw (semifree setTypeMonad) (exceptTypeMonad Bool)` is nonempty. -/
theorem nonempty_distributiveLaw_semifree_setTypeMonad_exceptTypeMonad_bool :
    Nonempty (DistributiveLaw (semifree setTypeMonad) (exceptTypeMonad Bool)) :=
  ⟨setExceptSemifreeDistributiveLaw⟩

/-- Plotkin-vs-semifree separation on `Type 0`: `DistributiveLaw setTypeMonad (exceptTypeMonad
Bool)` is empty, whereas `setExceptWeakDistributiveLaw Bool` is a non-strong weak distributive law
that lifts to a strong Beck distributive law of `semifree setTypeMonad` over
`exceptTypeMonad Bool` satisfying `IsRestrictedSemifreeDistributiveLaw`. -/
theorem plotkin_vs_semifree_setExcept_bool :
    IsEmpty (DistributiveLaw setTypeMonad (exceptTypeMonad Bool)) ∧
      ¬ (setExceptWeakDistributiveLaw Bool).IsStrong ∧
      Nonempty {δ : DistributiveLaw (semifree setTypeMonad) (exceptTypeMonad Bool) //
        IsRestrictedSemifreeDistributiveLaw δ} :=
  ⟨isEmpty_distributiveLaw_setTypeMonad_exceptTypeMonad_bool,
    not_isStrong_setExceptWeakDistributiveLaw Bool,
    ⟨⟨setExceptSemifreeDistributiveLaw,
      isRestrictedSemifreeDistributiveLaw_setExceptSemifreeDistributiveLaw⟩⟩⟩

end PlotkinVsSemifreeSeparation

end Papers.arxiv_2106_13489

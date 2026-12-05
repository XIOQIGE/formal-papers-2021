module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Prod
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2102_03181.Modules
public import Papers.arxiv_2102_03181.SemigroupExamples

/-!
# Non-Inner Semilinear Automorphisms of `Mod-R` and Rank-`1` Counterexample

This module complements `Papers.«arxiv-2102.03181».Modules` in two directions for the second
example of Grigori Zhitomirski's *On automorphisms of categories* (`arXiv:2102.03181v1`,
`\begin{examples*}` item 2, `main.tex:541–590`):

1. **Intended-domain non-vacuity and genuine non-inner semi-inner automorphisms on `Mod-R`**:
   for any nontrivial ring `R`, the full subcategory `leftModTheta0 R` of finitely generated
   positive-rank free left `R`-modules contains both the monogenic free module `leftModObj R R`
   and the rank-`2` free module `leftModObj R (R × R)`. Every ring automorphism `σ : R ≃+* R`
   induces a scalar-twist category automorphism `semiInnerAuto σ` of `(leftModTheta0 R)`, which is
   strictly non-inner whenever `R` is commutative and `σ ≠ RingEquiv.refl R` — instantiated
   concretely both on the non-domain ring `ℤ × ℤ` (`RingEquiv.prodComm`) and on the integral
   domain `GaussianInt` (complex conjugation `gaussianIntConj`).
2. **Counterexample without a rank-`≥ 2` free module**:
   over the integral domain `R = ℤ`, the single-object full subcategory `{leftModObj ℤ ℤ}` of
   `Mod-ℤ` satisfies the standing monogenic-base hypotheses `(1Q)` and `(2Q)` while containing no
   free module of rank `≥ 2`. Twisting endomorphism multipliers by the prime transposition `2 ↔ 3`
   on `ℤ` yields an involutive category automorphism `intPrimeSwapAut` that is not inner, whose
   `freeMainFunc` is not additive, and which is not determined by any natural family of additive
   bijections — refuting both parts (a) and (b) of `\begin{examples*}` item 2 when the rank-`≥ 2`
   object `M = R x₁ ⊕ R x₂` used in the proof is absent.

## Main declarations

- `Papers.«arxiv-2102.03181».leftModObj_prod_isFreeBasis`,
  `Papers.«arxiv-2102.03181».leftModObj_prod_isFinGenFree`,
  `Papers.«arxiv-2102.03181».leftModTheta0`,
  `Papers.«arxiv-2102.03181».leftModTheta0_hasRank2`: rank-`2` free module `R × R` and full
  subcategory `Mod-R` witnessing joint hypotheses of `modules_mainFunc_properties` and
  `modules_isDomain_semiInner`.
- `Papers.«arxiv-2102.03181».twistModel`, `Papers.«arxiv-2102.03181».semiInnerAuto`,
  `Papers.«arxiv-2102.03181».not_isInner_semiInnerAuto_of_ne_refl`: scalar-twist category
  automorphism associated to `σ : R ≃+* R` and proof that it is non-inner for `σ ≠ id`.
- `Papers.«arxiv-2102.03181».intProdSwapAuto_not_isInner`,
  `Papers.«arxiv-2102.03181».gaussianIntConjAuto_not_isInner`: concrete non-inner automorphisms of
  `Mod-(ℤ × ℤ)` (with zero divisors) and `Mod-ℤ[i]` (integral domain).
- `Papers.«arxiv-2102.03181».intSwap23`, `Papers.«arxiv-2102.03181».monogenicIntModProp`,
  `Papers.«arxiv-2102.03181».monogenicIntMod_no_rank2`,
  `Papers.«arxiv-2102.03181».intPrimeSwapAut`,
  `Papers.«arxiv-2102.03181».intPrimeSwapAut_not_inner`,
  `Papers.«arxiv-2102.03181».intPrimeSwapAut_mainFunc_not_additive`,
  `Papers.«arxiv-2102.03181».intPrimeSwapAut_no_natural_additive_bij`: counterexample on
  `{leftModObj ℤ ℤ}` without a rank-`≥ 2` free module.

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`, `\begin{examples*}` item 2,
  `main.tex:541–590`): intended-domain witnesses and rank-`1` counterexample showing necessity of
  the rank-`≥ 2` object `M = R x₁ ⊕ R x₂ ∈ Ob C` used on `main.tex:546`.

## Formalization notes

- See `README.md#formalization-notes` for the omitted rank-`≥ 2` free module hypothesis in
  `\begin{examples*}` item 2 (`main.tex:544–590`) witnessed by `intPrimeSwapAut`.
-/

@[expose] public section

universe w u

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_2102_03181

/-! ### Rank-`2` Free Module `R × R` and Scalar-Twist Automorphisms of `Mod-R` -/

section NonVacuityAndTwist

/-- Standard rank-`2` basis `{(1, 0), (0, 1)}` of `leftModObj R (R × R)`. -/
def leftModProdBasis (R : Type w) [Ring R] : Set (leftModObj R (R × R)) :=
  {((1 : R), (0 : R)), ((0 : R), (1 : R))}

/-- `{(1, 0), (0, 1)}` is a free basis of `leftModObj R (R × R)` in `leftModVariety R`. -/
theorem leftModObj_prod_isFreeBasis (R : Type w) [Ring R] :
    IsFreeBasis (leftModVariety R) (leftModObj R (R × R)) (leftModProdBasis R) := by
  intro B f
  let e₁ : leftModObj R (R × R) := ((1 : R), (0 : R))
  let e₂ : leftModObj R (R × R) := ((0 : R), (1 : R))
  have he₁ : e₁ ∈ leftModProdBasis R := Set.mem_insert e₁ {e₂}
  have he₂ : e₂ ∈ leftModProdBasis R := Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂)
  let b₁ : B := f ⟨e₁, he₁⟩
  let b₂ : B := f ⟨e₂, he₂⟩
  have hadd : ∀ p q : leftModObj R (R × R),
      lmAdd R (lmSmul ((p : R × R).1 + (q : R × R).1) b₁)
          (lmSmul ((p : R × R).2 + (q : R × R).2) b₂) =
        lmAdd R (lmAdd R (lmSmul (p : R × R).1 b₁) (lmSmul (p : R × R).2 b₂))
          (lmAdd R (lmSmul (q : R × R).1 b₁) (lmSmul (q : R × R).2 b₂)) := fun p q ↦ by
    rw [lmAdd_smul B (p : R × R).1 (q : R × R).1 b₁,
      lmAdd_smul B (p : R × R).2 (q : R × R).2 b₂,
      lmAdd_assoc B, ← lmAdd_assoc B (lmSmul (q : R × R).1 b₁),
      lmAdd_comm B (lmSmul (q : R × R).1 b₁) (lmSmul (p : R × R).2 b₂),
      lmAdd_assoc B (lmSmul (p : R × R).2 b₂), ← lmAdd_assoc B]
  have hsmul : ∀ (k : R) (p : leftModObj R (R × R)),
      lmAdd R (lmSmul (k * (p : R × R).1) b₁) (lmSmul (k * (p : R × R).2) b₂) =
        lmSmul k (lmAdd R (lmSmul (p : R × R).1 b₁) (lmSmul (p : R × R).2 b₂)) := fun k p ↦ by
    rw [lmMul_smul B k (p : R × R).1 b₁, lmMul_smul B k (p : R × R).2 b₂, ← lmSmul_add B k]
  let φ : leftModObj R (R × R) ⟶ B :=
    homOfLmMap
      (fun p : leftModObj R (R × R) ↦ lmAdd R (lmSmul (p : R × R).1 b₁) (lmSmul (p : R × R).2 b₂))
      (fun p q ↦ hadd p q) (fun k p ↦ hsmul k p)
  refine ⟨φ, fun z ↦ ?_, fun ψ hψ ↦ Quasivariety.ModelCat.hom_ext fun p ↦ ?_⟩
  · rcases z with ⟨z, hz⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz₂
    · change lmAdd R (lmSmul (1 : R) b₁) (lmSmul (0 : R) b₂) = f ⟨e₁, hz⟩
      rw [lmOne_smul, lmZero_smul, lmAdd_zero]
    · cases Set.mem_singleton_iff.mp hz₂
      change lmAdd R (lmSmul (0 : R) b₁) (lmSmul (1 : R) b₂) = f ⟨e₂, hz⟩
      rw [lmZero_smul, lmOne_smul, lmZero_add]
  · let p' : R × R := p
    have hp : p = lmAdd R (M := leftModObj R (R × R))
        (lmSmul (R := R) (M := leftModObj R (R × R)) p'.1 e₁)
        (lmSmul (R := R) (M := leftModObj R (R × R)) p'.2 e₂) := by
      change p' = (p'.1 * 1, p'.1 * 0) + (p'.2 * 0, p'.2 * 1)
      refine Prod.ext ?_ ?_ <;> simp
    have hψ₁ : ψ.hom e₁ = b₁ := hψ ⟨e₁, he₁⟩
    have hψ₂ : ψ.hom e₂ = b₂ := hψ ⟨e₂, he₂⟩
    calc ψ.hom p
        = ψ.hom (lmAdd R (M := leftModObj R (R × R))
            (lmSmul (R := R) (M := leftModObj R (R × R)) p'.1 e₁)
            (lmSmul (R := R) (M := leftModObj R (R × R)) p'.2 e₂)) := congrArg ψ.hom hp
      _ = lmAdd R (lmSmul p'.1 (ψ.hom e₁)) (lmSmul p'.2 (ψ.hom e₂)) := by
          rw [map_lmAdd, map_lmSmul, map_lmSmul]
      _ = lmAdd R (lmSmul p'.1 b₁) (lmSmul p'.2 b₂) := by rw [hψ₁, hψ₂]

/-- `leftModObj R (R × R)` belongs to `Θ⁰(leftModVariety R)`. -/
theorem leftModObj_prod_isFinGenFree (R : Type w) [Ring R] :
    IsFinGenFree (leftModVariety R) (leftModObj R (R × R)) :=
  ⟨leftModProdBasis R,
    (Set.finite_singleton _).insert _,
    ⟨((1 : R), (0 : R)), Set.mem_insert _ _⟩,
    leftModObj_prod_isFreeBasis R⟩

/-- Full subcategory `Mod-R = Θ⁰(leftModVariety R)` of positive-rank finitely generated free left
`R`-modules. -/
def leftModTheta0 (R : Type w) [Ring R] :
    ObjectProperty (Variety.ModelCat.{w, 0, w} (leftModVariety R)) :=
  IsFinGenFree (leftModVariety R)

/-- Every object of `leftModTheta0 R` is a positive-rank finitely generated free left `R`-module. -/
theorem leftModTheta0_isFinGenFree (R : Type w) [Ring R]
    (A : Variety.ModelCat.{w, 0, w} (leftModVariety R)) (hA : leftModTheta0 R A) :
    IsFinGenFree (leftModVariety R) A :=
  hA

/-- Canonical monogenic free module `A₀ = leftModObj R R` in `(leftModTheta0 R).FullSubcategory`. -/
def leftModTheta0Base (R : Type w) [Ring R] : (leftModTheta0 R).FullSubcategory :=
  ⟨leftModObj R R, leftModObj_ring_isFinGenFree R⟩

/-- Canonical generator `x₀ = 1` of `leftModTheta0Base R`. -/
def leftModTheta0BaseGen (R : Type w) [Ring R] : (leftModTheta0Base R).obj :=
  ((1 : R) : leftModObj R R)

/-- `{leftModTheta0BaseGen R}` is a free basis of `(leftModTheta0Base R).obj`. -/
theorem leftModTheta0Base_isFreeBasis (R : Type w) [Ring R] :
    IsFreeBasis (leftModVariety R) (leftModTheta0Base R).obj {leftModTheta0BaseGen R} :=
  leftModObj_ring_isFreeBasis R

/-- Over any nontrivial ring `R`, `(leftModTheta0 R).FullSubcategory` contains the rank-`2` free
module `leftModObj R (R × R)`. -/
theorem leftModTheta0_hasRank2 (R : Type w) [Ring R] [Nontrivial R] :
    ∃ (M : (leftModTheta0 R).FullSubcategory) (X : Set M.obj),
      X.Finite ∧ IsFreeBasis (leftModVariety R) M.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂ := by
  refine ⟨⟨leftModObj R (R × R), leftModObj_prod_isFinGenFree R⟩,
    leftModProdBasis R, (Set.finite_singleton _).insert _,
    leftModObj_prod_isFreeBasis R,
    ((1 : R), (0 : R)), Set.mem_insert _ _,
    ((0 : R), (1 : R)), Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

/-- Twist a `(leftModLang R)`-structure along a ring automorphism `σ : R ≃+* R` by setting
`r •_σ a := (σ.symm r) • a` while keeping `0`, `-`, and `+` unchanged. -/
@[instance_reducible] def twistLeftModStructure {R : Type w} [Ring R] (σ : R ≃+* R)
    {M : Type u} (str : (leftModLang R).Structure M) : (leftModLang R).Structure M where
  funMap {n} f x := match n, f with
    | 0, .zero => @Structure.funMap (leftModLang R) M str 0 .zero x
    | 1, .neg => @Structure.funMap (leftModLang R) M str 1 .neg x
    | 2, .add => @Structure.funMap (leftModLang R) M str 2 .add x
    | 1, .smul r => @Structure.funMap (leftModLang R) M str 1 (.smul (σ.symm r)) x
  RelMap {_} r _ := Empty.elim r

private theorem twistLeftModStructure_symm_twist {R : Type w} [Ring R] (σ : R ≃+* R)
    {M : Type u} (str : (leftModLang R).Structure M) :
    twistLeftModStructure σ.symm (twistLeftModStructure σ str) = str := by
  rcases str with ⟨fM, rM⟩
  dsimp only [twistLeftModStructure]
  congr 1
  · funext n f x
    cases f with
    | zero => rfl
    | neg => rfl
    | add => rfl
    | smul r =>
      change fM (.smul (σ.symm (σ.symm.symm r))) x = fM (.smul r) x
      rw [RingEquiv.symm_symm, σ.symm_apply_apply]
  · funext n r
    exact Empty.elim r

/-- Twisting a left `R`-module structure by `σ : R ≃+* R` preserves satisfaction of
`leftModVariety R`. -/
theorem models_twistLeftModStructure {R : Type w} [Ring R] (σ : R ≃+* R)
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) :
    @Variety.Models (leftModLang R) (leftModVariety R) A.carrier
      (twistLeftModStructure σ A.str) := by
  let grp : AddCommGroup A.carrier := addCommGroupOfModel R A.carrier A.models_variety
  let mod : @Module R A.carrier _ grp.toAddCommMonoid :=
    { smul := fun r a ↦ @lmSmul R A.carrier A.str (σ.symm r) a
      one_smul := fun a ↦ by
        change @lmSmul R A.carrier A.str (σ.symm 1) a = a
        rw [map_one]; exact lmOne_smul A a
      mul_smul := fun r s a ↦ by
        change @lmSmul R A.carrier A.str (σ.symm (r * s)) a =
          @lmSmul R A.carrier A.str (σ.symm r) (@lmSmul R A.carrier A.str (σ.symm s) a)
        rw [map_mul]; exact lmMul_smul A (σ.symm r) (σ.symm s) a
      smul_zero := fun r ↦ lmSmul_zero A (σ.symm r)
      smul_add := fun r a b ↦ lmSmul_add A (σ.symm r) a b
      add_smul := fun r s a ↦ by
        change @lmSmul R A.carrier A.str (σ.symm (r + s)) a =
          @lmAdd R A.carrier A.str (@lmSmul R A.carrier A.str (σ.symm r) a)
            (@lmSmul R A.carrier A.str (σ.symm s) a)
        rw [map_add]; exact lmAdd_smul A (σ.symm r) (σ.symm s) a
      zero_smul := fun a ↦ by
        change @lmSmul R A.carrier A.str (σ.symm 0) a = @lmZero R A.carrier A.str
        rw [map_zero]; exact lmZero_smul A a }
  have hstr : twistLeftModStructure σ A.str =
      @leftModStructureOfModule R A.carrier _ grp mod := by
    cases A with | @mk M str _ =>
    rcases str with ⟨fM, rM⟩
    dsimp only [twistLeftModStructure]
    congr 1
    funext n f x
    cases f with
    | zero => exact congrArg (fM .zero) (funext fun i ↦ i.elim0)
    | neg => exact congrArg (fM .neg) (funext fun i ↦ by fin_cases i; rfl)
    | add => exact congrArg (fM .add) (funext fun i ↦ by fin_cases i <;> rfl)
    | smul r => exact congrArg (fM (.smul (σ.symm r))) (funext fun i ↦ by fin_cases i; rfl)
  rw [hstr]
  exact @models_leftModVariety R A.carrier _ grp mod

/-- Twist a left `R`-module model `A` by `σ : R ≃+* R` (`r •_σ a := lmSmul (σ.symm r) a` on the
same underlying carrier `A.carrier`). -/
def twistModel {R : Type w} [Ring R] (σ : R ≃+* R)
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) :
    Variety.ModelCat.{w, 0, u} (leftModVariety R) :=
  @Quasivariety.ModelCat.mk (leftModLang R) (leftModVariety R).toQuasivariety A.carrier
    (twistLeftModStructure σ A.str)
    ((@Variety.toQuasivariety_models_iff (leftModLang R) (leftModVariety R) A.carrier
      (twistLeftModStructure σ A.str)).mpr (models_twistLeftModStructure σ A))

private theorem modelCat_eq_of_str_eq {L : Language} {Q : L.Quasivariety} {M : Type u}
    {s₁ s₂ : L.Structure M} {h₁ : @Quasivariety.Models L Q M s₁}
    {h₂ : @Quasivariety.Models L Q M s₂} (hs : s₁ = s₂) :
    @Quasivariety.ModelCat.mk L Q M s₁ h₁ = @Quasivariety.ModelCat.mk L Q M s₂ h₂ := by
  subst hs
  rfl

private theorem modelCat_eqToHom_of_str_eq {L : Language} {Q : L.Quasivariety} {M : Type u}
    {s₁ s₂ : L.Structure M} {h₁ : @Quasivariety.Models L Q M s₁}
    {h₂ : @Quasivariety.Models L Q M s₂} (hs : s₁ = s₂) (x : M) :
    (eqToHom (modelCat_eq_of_str_eq (h₁ := h₁) (h₂ := h₂) hs)).hom x = x := by
  subst hs
  rfl

/-- Twisting by `σ` then `σ.symm` returns `A` on the nose. -/
theorem twistModel_symm_twist {R : Type w} [Ring R] (σ : R ≃+* R)
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) :
    twistModel σ.symm (twistModel σ A) = A :=
  modelCat_eq_of_str_eq (twistLeftModStructure_symm_twist σ A.str)

/-- Every morphism `μ : A ⟶ B` in `leftModVariety R` has the same underlying function as a morphism
`twistModel σ A ⟶ twistModel σ B`. -/
def twistHom {R : Type w} [Ring R] (σ : R ≃+* R)
    {A B : Variety.ModelCat.{w, 0, u} (leftModVariety R)} (μ : A ⟶ B) :
    twistModel σ A ⟶ twistModel σ B :=
  homOfLmMap (A := twistModel σ A) (B := twistModel σ B)
    (fun a : A.carrier ↦ μ.hom a)
    (fun a b ↦ map_lmAdd μ.hom a b)
    (fun r a ↦ map_lmSmul μ.hom (σ.symm r) a)

@[simp] theorem twistHom_apply {R : Type w} [Ring R] (σ : R ≃+* R)
    {A B : Variety.ModelCat.{w, 0, u} (leftModVariety R)} (μ : A ⟶ B) (a : A.carrier) :
    (twistHom σ μ).hom a = μ.hom a := rfl

/-- `IsFreeBasis` on `A` is preserved on the same generating subset `X` in `twistModel σ A`. -/
theorem isFreeBasis_twistModel {R : Type w} [Ring R] (σ : R ≃+* R)
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) :
    IsFreeBasis (leftModVariety R) (twistModel σ A) X := by
  intro B f
  obtain ⟨φ₀, hφ₀, huniq₀⟩ := hX (twistModel σ.symm B) f
  have hB : twistModel σ (twistModel σ.symm B) = B :=
    modelCat_eq_of_str_eq (twistLeftModStructure_symm_twist σ.symm B.str)
  let φ : twistModel σ A ⟶ B := twistHom σ φ₀ ≫ eqToHom hB
  refine ⟨φ, fun z ↦ ?_, fun ψ hψ ↦ Quasivariety.ModelCat.hom_ext fun a ↦ ?_⟩
  · have h1 : (eqToHom hB).hom (φ₀.hom z.1) = φ₀.hom z.1 :=
      modelCat_eqToHom_of_str_eq (twistLeftModStructure_symm_twist σ.symm B.str) (φ₀.hom z.1)
    exact h1.trans (hφ₀ z)
  · let ψ₀ : A ⟶ twistModel σ.symm B :=
      homOfLmMap (A := A) (B := twistModel σ.symm B) (fun x : A.carrier ↦ ψ.hom x)
        (fun x y ↦ map_lmAdd ψ.hom x y)
        (fun r x ↦ by
          have hm := map_lmSmul ψ.hom (σ r) x
          change ψ.hom (@lmSmul R A.carrier A.str r x) =
            @lmSmul R B.carrier B.str (σ.symm.symm r) (ψ.hom x)
          rw [RingEquiv.symm_symm]
          have hdom : @lmSmul R (twistModel σ A).carrier (twistModel σ A).str (σ r) x =
              @lmSmul R A.carrier A.str r x := by
            change @lmSmul R A.carrier A.str (σ.symm (σ r)) x = @lmSmul R A.carrier A.str r x
            rw [σ.symm_apply_apply]
          exact hdom ▸ hm)
    have hψ₀_eq : ψ₀ = φ₀ := huniq₀ ψ₀ fun z ↦ hψ z
    have hpt : ψ.hom a = φ₀.hom a := Quasivariety.ModelCat.congr_hom hψ₀_eq a
    have h1 : (eqToHom hB).hom (φ₀.hom a) = φ₀.hom a :=
      modelCat_eqToHom_of_str_eq (twistLeftModStructure_symm_twist σ.symm B.str) (φ₀.hom a)
    exact hpt.trans h1.symm

/-- `IsFinGenFree` is preserved under `twistModel σ`. -/
theorem isFinGenFree_twistModel {R : Type w} [Ring R] (σ : R ≃+* R)
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)}
    (hA : IsFinGenFree (leftModVariety R) A) :
    IsFinGenFree (leftModVariety R) (twistModel σ A) := by
  rcases hA with ⟨X, hfin, hne, hX⟩
  exact ⟨X, hfin, hne, isFreeBasis_twistModel σ hX⟩

private theorem fullSub_eq_of_obj_eq {C : Type*} [Category C] {P : ObjectProperty C}
    {a b : C} {pa : P a} {pb : P b} (h : a = b) :
    (⟨a, pa⟩ : P.FullSubcategory) = ⟨b, pb⟩ := by
  subst h
  rfl

private theorem fullSub_eqToHom_hom {C : Type*} [Category C] {P : ObjectProperty C}
    {a b : C} {pa : P a} {pb : P b} (h : a = b) :
    (eqToHom (fullSub_eq_of_obj_eq (pa := pa) (pb := pb) h)).hom = eqToHom h := by
  subst h
  rfl

/-- Endofunctor of `(leftModTheta0 R).FullSubcategory` twisting left scalar multiplication by
`σ : R ≃+* R`. -/
def semiInnerFunctor {R : Type w} [Ring R] (σ : R ≃+* R) :
    (leftModTheta0 R).FullSubcategory ⥤ (leftModTheta0 R).FullSubcategory where
  obj A := ⟨twistModel σ A.obj, isFinGenFree_twistModel σ A.property⟩
  map μ := ObjectProperty.homMk (twistHom σ μ.hom)
  map_id _ := ObjectProperty.hom_ext (leftModTheta0 R) (Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext (leftModTheta0 R)
    (Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)

/-- Composing `semiInnerFunctor σ` with `semiInnerFunctor σ.symm` yields the identity functor on
`(leftModTheta0 R).FullSubcategory`. -/
theorem semiInnerFunctor_comp_symm {R : Type w} [Ring R] (σ : R ≃+* R) :
    semiInnerFunctor σ ⋙ semiInnerFunctor σ.symm = 𝟭 (leftModTheta0 R).FullSubcategory := by
  have hobj : ∀ X : (leftModTheta0 R).FullSubcategory,
      (semiInnerFunctor σ ⋙ semiInnerFunctor σ.symm).obj X = X := fun X ↦
    fullSub_eq_of_obj_eq (twistModel_symm_twist σ X.obj)
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  apply ObjectProperty.hom_ext (leftModTheta0 R)
  apply Quasivariety.ModelCat.hom_ext
  intro x
  have hX : (eqToHom (hobj X)).hom.hom x = x := by
    have heq := congrArg (fun g : ((semiInnerFunctor σ ⋙ semiInnerFunctor σ.symm).obj X).obj ⟶ X.obj
        ↦ g.hom x) (fullSub_eqToHom_hom
        (pa := isFinGenFree_twistModel σ.symm (isFinGenFree_twistModel σ X.property))
        (pb := X.property) (twistModel_symm_twist σ X.obj))
    exact heq.trans (modelCat_eqToHom_of_str_eq
      (twistLeftModStructure_symm_twist σ X.obj.str) x)
  have hY : ∀ y : Y.obj.carrier, (eqToHom (hobj Y).symm).hom.hom y = y := fun y ↦ by
    have heq := congrArg (fun g : Y.obj ⟶ ((semiInnerFunctor σ ⋙ semiInnerFunctor σ.symm).obj Y).obj
        ↦ g.hom y) (fullSub_eqToHom_hom (pa := Y.property)
        (pb := isFinGenFree_twistModel σ.symm (isFinGenFree_twistModel σ Y.property))
        (twistModel_symm_twist σ Y.obj).symm)
    exact heq.trans (modelCat_eqToHom_of_str_eq
      (twistLeftModStructure_symm_twist σ Y.obj.str).symm y)
  have hrhs : (eqToHom (hobj X) ≫ (𝟭 (leftModTheta0 R).FullSubcategory).map f ≫
      eqToHom (hobj Y).symm).hom.hom x =
      (eqToHom (hobj Y).symm).hom.hom (f.hom.hom ((eqToHom (hobj X)).hom.hom x)) := rfl
  rw [hrhs, hX, hY]
  rfl

/-- Strict category automorphism `Φ_σ` of `Mod-R = (leftModTheta0 R).FullSubcategory` induced by a
ring automorphism `σ : R ≃+* R`. -/
def semiInnerAuto {R : Type w} [Ring R] (σ : R ≃+* R) :
    IsoCat (leftModTheta0 R).FullSubcategory (leftModTheta0 R).FullSubcategory where
  functor := semiInnerFunctor σ
  inverse := semiInnerFunctor σ.symm
  unit_eq := (semiInnerFunctor_comp_symm σ).symm
  counit_eq := by
    have h := semiInnerFunctor_comp_symm σ.symm
    have hss : semiInnerFunctor σ.symm.symm = semiInnerFunctor σ := by
      rw [RingEquiv.symm_symm]
    rwa [hss] at h

/-- Right multiplication `x ↦ x * c` as a left `R`-module endomorphism of `leftModObj R R`. -/
def rightMulModHom {R : Type w} [Ring R] (c : R) : leftModObj R R ⟶ leftModObj R R :=
  homOfLinearMap
    { toFun := fun x : R ↦ x * c
      map_add' := fun a b ↦ add_mul a b c
      map_smul' := fun r a ↦ mul_assoc r a c }

@[simp] theorem rightMulModHom_apply {R : Type w} [Ring R] (c x : R) :
    (rightMulModHom c).hom x = ((x * c : R) : leftModObj R R) := rfl

/-- Over a commutative ring `R`, `semiInnerAuto σ` is NOT an inner automorphism of
`(leftModTheta0 R).FullSubcategory` whenever `σ ≠ RingEquiv.refl R`. -/
theorem not_isInner_semiInnerAuto_of_ne_refl {R : Type w} [CommRing R]
    (σ : R ≃+* R) (hσ : σ ≠ RingEquiv.refl R) :
    ¬ IsInner (semiInnerAuto σ) := by
  rintro ⟨η⟩
  let A₀ := leftModTheta0Base R
  let ηhom : A₀ ⟶ (semiInnerAuto σ).functor.obj A₀ := η.hom.app A₀
  let ηinv : (semiInnerAuto σ).functor.obj A₀ ⟶ A₀ := η.inv.app A₀
  let oneA₀ : A₀.obj := ((1 : R) : leftModObj R R)
  let oneTw : ((semiInnerAuto σ).functor.obj A₀).obj := ((1 : R) : leftModObj R R)
  let u : R := ηhom.hom.hom oneA₀
  let y : R := ηinv.hom.hom oneTw
  have hhom_apply : ∀ c : R, ηhom.hom.hom ((c : R) : leftModObj R R) = σ.symm c * u := fun c ↦ by
    have hc : ((c : R) : A₀.obj) = lmSmul (R := R) (M := A₀.obj) c oneA₀ := (mul_one c).symm
    have hm := map_lmSmul ηhom.hom.hom c oneA₀
    rw [← hc] at hm
    exact hm
  have hinv_hom : (ηinv ≫ ηhom).hom.hom oneTw = oneTw :=
    Quasivariety.ModelCat.congr_hom
      ((leftModTheta0 R).ι.congr_map (η.inv_hom_id_app A₀)) oneTw
  have hyu : σ.symm y * u = 1 := by
    have h1 : (ηinv ≫ ηhom).hom.hom oneTw = ηhom.hom.hom ((y : R) : leftModObj R R) := rfl
    rw [h1, hhom_apply y] at hinv_hom
    exact hinv_hom
  apply hσ
  ext c
  let μc : A₀ ⟶ A₀ := ObjectProperty.homMk (rightMulModHom c)
  have hnat : (μc ≫ ηhom).hom.hom oneA₀ =
      (ηhom ≫ (semiInnerAuto σ).functor.map μc).hom.hom oneA₀ :=
    Quasivariety.ModelCat.congr_hom
      ((leftModTheta0 R).ι.congr_map (η.hom.naturality μc)) oneA₀
  have hL : (μc ≫ ηhom).hom.hom oneA₀ = σ.symm c * u := by
    have h1 : (μc ≫ ηhom).hom.hom oneA₀ = ηhom.hom.hom (((1 : R) * c : R) : leftModObj R R) := rfl
    rw [h1, one_mul]
    exact hhom_apply c
  have hR : (ηhom ≫ (semiInnerAuto σ).functor.map μc).hom.hom oneA₀ = c * u := by
    have h1 : (ηhom ≫ (semiInnerAuto σ).functor.map μc).hom.hom oneA₀ = u * c := rfl
    rw [h1]
    exact mul_comm u c
  rw [hL, hR] at hnat
  have hsymm_eq : σ.symm c = c := by
    calc σ.symm c
        = σ.symm c * (u * σ.symm y) := by rw [mul_comm u (σ.symm y), hyu, mul_one]
      _ = (σ.symm c * u) * σ.symm y := (mul_assoc _ _ _).symm
      _ = (c * u) * σ.symm y := by rw [hnat]
      _ = c * (u * σ.symm y) := mul_assoc _ _ _
      _ = c := by rw [mul_comm u (σ.symm y), hyu, mul_one]
  calc σ c = σ (σ.symm c) := by rw [hsymm_eq]
    _ = c := σ.apply_symm_apply c

/-- `ℤ × ℤ` is a nontrivial commutative ring with zero divisors (`¬ IsDomain (ℤ × ℤ)`). -/
theorem not_isDomain_int_prod : ¬ IsDomain (ℤ × ℤ) := by
  intro hdom
  let _ : IsDomain (ℤ × ℤ) := hdom
  have hmul : ((1 : ℤ), (0 : ℤ)) * ((0 : ℤ), (1 : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

/-- Concrete non-inner category automorphism of `Mod-(ℤ × ℤ)` (witnessing
`modules_mainFunc_properties` on a ring with zero divisors). -/
theorem intProdSwapAuto_not_isInner :
    ¬ IsInner (semiInnerAuto (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ)) := by
  apply not_isInner_semiInnerAuto_of_ne_refl
  intro heq
  have h := RingEquiv.congr_fun heq ((1 : ℤ), (0 : ℤ))
  exact one_ne_zero (congrArg Prod.fst h).symm

/-- Complex conjugation `(a + b i) ↦ (a - b i)` as a ring automorphism of the integral domain
`GaussianInt`. -/
def gaussianIntConj : GaussianInt ≃+* GaussianInt where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add

/-- Concrete non-inner semi-inner category automorphism of `Mod-ℤ[i]` over the integral domain
`GaussianInt` (witnessing `modules_isDomain_semiInner`). -/
theorem gaussianIntConjAuto_not_isInner :
    ¬ IsInner (semiInnerAuto gaussianIntConj) := by
  apply not_isInner_semiInnerAuto_of_ne_refl
  intro heq
  have h := RingEquiv.congr_fun heq (⟨0, 1⟩ : GaussianInt)
  have him : (gaussianIntConj ⟨0, 1⟩).im = (-1 : ℤ) := rfl
  have him' : ((RingEquiv.refl GaussianInt) ⟨0, 1⟩).im = (1 : ℤ) := rfl
  have hcontra : (-1 : ℤ) = 1 := him.symm.trans ((congrArg Zsqrtd.im h).trans him')
  omega

end NonVacuityAndTwist

/-! ### Counterexample on `{leftModObj ℤ ℤ}` Without a Rank-`≥ 2` Free Module -/

section MonogenicIntCounterexample

/-- Multiplicative prime-swap involution on `ℤ` extending `swap23` by sign (`0 ↦ 0`, `±1 ↦ ±1`,
`2 ↔ 3`, `4 ↦ 9`). -/
def intSwap23 (n : ℤ) : ℤ :=
  if 0 ≤ n then (swap23 n.natAbs : ℤ) else -(swap23 n.natAbs : ℤ)

@[simp] theorem intSwap23_zero : intSwap23 0 = 0 := by simp [intSwap23]

@[simp] theorem intSwap23_one : intSwap23 1 = 1 := by simp [intSwap23]

@[simp] theorem intSwap23_two : intSwap23 2 = 3 := by
  simp [intSwap23]

/-- On nonnegative integers `(k : ℤ)`, `intSwap23` agrees with `swap23`. -/
theorem intSwap23_natCast (k : ℕ) : intSwap23 (k : ℤ) = (swap23 k : ℤ) := by
  simp [intSwap23]

/-- `intSwap23` commutes with negation on `ℤ`. -/
theorem intSwap23_neg (n : ℤ) : intSwap23 (-n) = -intSwap23 n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hpos : 0 ≤ n
    · have hlt : 0 < n := lt_of_le_of_ne hpos (Ne.symm hn0)
      have hneg : ¬ 0 ≤ -n := not_le.mpr (neg_lt_zero.mpr hlt)
      simp only [intSwap23, hpos, hneg, ↓reduceIte, Int.natAbs_neg]
    · have hlt : n < 0 := not_le.mp hpos
      have hpos' : 0 ≤ -n := le_of_lt (neg_pos.mpr hlt)
      simp only [intSwap23, hpos, hpos', ↓reduceIte, Int.natAbs_neg, neg_neg]

/-- `intSwap23` is an involution on `ℤ`. -/
@[simp] theorem intSwap23_invol (n : ℤ) : intSwap23 (intSwap23 n) = n := by
  by_cases hpos : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    rw [intSwap23_natCast, intSwap23_natCast, swap23_invol]
  · have hpos' : 0 ≤ -n := le_of_lt (neg_pos.mpr (not_le.mp hpos))
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos'
    have hn : n = -(k : ℤ) := by omega
    rw [hn, intSwap23_neg, intSwap23_neg, intSwap23_natCast, intSwap23_natCast, swap23_invol]

/-- `intSwap23` is multiplicative on `ℤ`. -/
theorem intSwap23_mul (a b : ℤ) : intSwap23 (a * b) = intSwap23 a * intSwap23 b := by
  have hnonneg : ∀ x y : ℕ, intSwap23 ((x : ℤ) * (y : ℤ)) =
      intSwap23 (x : ℤ) * intSwap23 (y : ℤ) := fun x y ↦ by
    rw [← Nat.cast_mul, intSwap23_natCast, intSwap23_natCast, intSwap23_natCast, swap23_mul,
      Nat.cast_mul]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    exact hnonneg x y
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr (not_le.mp hb)))
    have hby : b = -(y : ℤ) := by omega
    rw [hby, mul_neg, intSwap23_neg, intSwap23_neg, hnonneg x y, mul_neg]
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr (not_le.mp ha)))
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    have hax : a = -(x : ℤ) := by omega
    rw [hax, neg_mul, intSwap23_neg, intSwap23_neg, hnonneg x y, neg_mul]
  · obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr (not_le.mp ha)))
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr (not_le.mp hb)))
    have hax : a = -(x : ℤ) := by omega
    have hby : b = -(y : ℤ) := by omega
    rw [hax, hby, neg_mul_neg, intSwap23_neg, intSwap23_neg, neg_mul_neg, hnonneg x y]

/-- Single-object full subcategory `{leftModObj ℤ ℤ}` of `Mod-ℤ` over the integral domain `ℤ`. -/
def monogenicIntModProp : ObjectProperty (Variety.ModelCat.{0, 0, 0} (leftModVariety ℤ)) :=
  fun A ↦ A = leftModObj ℤ ℤ

/-- Every object of `monogenicIntModProp` is a positive-rank finitely generated free `ℤ`-module. -/
theorem monogenicIntModProp_isFinGenFree
    (A : Variety.ModelCat.{0, 0, 0} (leftModVariety ℤ)) (hA : monogenicIntModProp A) :
    IsFinGenFree (leftModVariety ℤ) A := by
  have h : A = leftModObj ℤ ℤ := hA
  rw [h]
  exact leftModObj_ring_isFinGenFree ℤ

/-- The unique object `A₀ = leftModObj ℤ ℤ` of `monogenicIntModProp.FullSubcategory`. -/
def monogenicIntBase : monogenicIntModProp.FullSubcategory :=
  ⟨leftModObj ℤ ℤ, rfl⟩

/-- Canonical generator `x₀ = 1` of `monogenicIntBase`. -/
def monogenicIntBaseGen : monogenicIntBase.obj :=
  ((1 : ℤ) : leftModObj ℤ ℤ)

/-- `{monogenicIntBaseGen}` is a free basis of `monogenicIntBase.obj`. -/
theorem monogenicIntBase_isFreeBasis :
    IsFreeBasis (leftModVariety ℤ) monogenicIntBase.obj {monogenicIntBaseGen} :=
  leftModObj_ring_isFreeBasis ℤ

/-- `monogenicIntModProp.FullSubcategory` contains no free `ℤ`-module of rank `≥ 2`. -/
theorem monogenicIntMod_no_rank2 :
    ¬ ∃ (M : monogenicIntModProp.FullSubcategory) (X : Set M.obj),
      X.Finite ∧ IsFreeBasis (leftModVariety ℤ) M.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂ := by
  rintro ⟨⟨M, hM⟩, X, _, hX, y₁, hy₁, y₂, hy₂, hne⟩
  dsimp only at X hX y₁ hy₁ y₂ hy₂
  have hMeq : M = leftModObj ℤ ℤ := hM
  subst hMeq
  let oneZ : leftModObj ℤ ℤ := ((1 : ℤ) : leftModObj ℤ ℤ)
  let y₁' : ℤ := y₁
  let y₂' : ℤ := y₂
  let c₁ : ℤ := projBasisVal hX y₁ oneZ
  have hval : ∀ z : ℤ, projBasisVal hX y₁ ((z : ℤ) : leftModObj ℤ ℤ) = z * c₁ := fun z ↦ by
    have hz : ((z : ℤ) : leftModObj ℤ ℤ) =
        lmSmul (R := ℤ) (M := leftModObj ℤ ℤ) z oneZ := (mul_one z).symm
    conv_lhs => rw [hz]
    exact projBasisVal_smul hX y₁ z oneZ
  have hy₁_one : y₁' * c₁ = 1 :=
    (hval y₁').symm.trans (projBasisVal_self hX hy₁)
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hy₁_one; omega
  have hy₂_zero_prod : y₂' * c₁ = 0 :=
    (hval y₂').symm.trans (projBasisVal_ne hX hy₂ (Ne.symm hne))
  have hy₂_zero : y₂' = 0 := (mul_eq_zero.mp hy₂_zero_prod).resolve_right hc₁_ne
  have hy₂_self : projBasisVal hX y₂ y₂ = 1 := projBasisVal_self hX hy₂
  have hy₂_lmZero : y₂ = lmZero ℤ (M := leftModObj ℤ ℤ) := hy₂_zero
  rw [hy₂_lmZero, projBasisVal_zero] at hy₂_self
  omega

/-- Extract the underlying integer from `leftModObj ℤ ℤ`. -/
def toIntVal (x : (leftModObj ℤ ℤ).carrier) : ℤ := x

private theorem toIntVal_lmAdd (a b : (leftModObj ℤ ℤ).carrier) :
    toIntVal (lmAdd ℤ a b) = toIntVal a + toIntVal b := rfl

private theorem toIntVal_rightMul (k : ℤ) (x : (leftModObj ℤ ℤ).carrier) :
    toIntVal ((rightMulModHom k).hom x) = toIntVal x * k := rfl

/-- Integer multiplier `μ(1) ∈ ℤ` of a morphism `μ : A ⟶ B` in
`monogenicIntModProp.FullSubcategory`. -/
def intCoeffOfMor {A B : monogenicIntModProp.FullSubcategory} (μ : A ⟶ B) : ℤ :=
  let eqA : A.obj = leftModObj ℤ ℤ := A.property
  let eqB : B.obj = leftModObj ℤ ℤ := B.property
  let oneZ : leftModObj ℤ ℤ := ((1 : ℤ) : leftModObj ℤ ℤ)
  toIntVal ((eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom oneZ)))

/-- Construct a morphism `A ⟶ B` in `monogenicIntModProp.FullSubcategory` with integer multiplier
`k : ℤ` (`z ↦ z * k`). -/
def morOfIntCoeff {A B : monogenicIntModProp.FullSubcategory} (k : ℤ) : A ⟶ B :=
  let eqA : A.obj = leftModObj ℤ ℤ := A.property
  let eqB : B.obj = leftModObj ℤ ℤ := B.property
  ObjectProperty.homMk (eqToHom eqA ≫ rightMulModHom k ≫ eqToHom eqB.symm)

private theorem morOfIntCoeff_base_apply (k : ℤ) (x : monogenicIntBase.obj) :
    toIntVal ((morOfIntCoeff (A := monogenicIntBase) (B := monogenicIntBase) k).hom.hom x) =
      toIntVal x * k := rfl

private theorem intCoeffOfMor_morOfIntCoeff {A B : monogenicIntModProp.FullSubcategory} (k : ℤ) :
    intCoeffOfMor (A := A) (B := B) (morOfIntCoeff k) = k := by
  let eqA : A.obj = leftModObj ℤ ℤ := A.property
  let eqB : B.obj = leftModObj ℤ ℤ := B.property
  let oneZ : (leftModObj ℤ ℤ).carrier := ((1 : ℤ) : ℤ)
  have h1 : (eqToHom eqA.symm ≫ eqToHom eqA).hom oneZ = oneZ := by simp
  have h2 : ∀ w : (leftModObj ℤ ℤ).carrier,
      (eqToHom eqB.symm ≫ eqToHom eqB).hom w = w := fun w ↦ by simp
  have h3 : toIntVal ((eqToHom eqB.symm ≫ eqToHom eqB).hom
      ((rightMulModHom k).hom ((eqToHom eqA.symm ≫ eqToHom eqA).hom oneZ))) = k := by
    rw [h1, h2, toIntVal_rightMul]
    exact one_mul k
  exact h3

private theorem morOfIntCoeff_intCoeffOfMor {A B : monogenicIntModProp.FullSubcategory}
    (μ : A ⟶ B) : morOfIntCoeff (intCoeffOfMor μ) = μ := by
  apply ObjectProperty.hom_ext monogenicIntModProp
  apply Quasivariety.ModelCat.hom_ext
  intro (a : A.obj.carrier)
  let eqA : A.obj = leftModObj ℤ ℤ := A.property
  let eqB : B.obj = leftModObj ℤ ℤ := B.property
  let oneZ : leftModObj ℤ ℤ := ((1 : ℤ) : leftModObj ℤ ℤ)
  let zObj : (leftModObj ℤ ℤ).carrier := (eqToHom eqA).hom a
  let z : ℤ := toIntVal zObj
  have hz : (eqToHom eqA.symm).hom zObj = a := by
    change (eqToHom eqA ≫ eqToHom eqA.symm).hom a = a
    simp
  have hsm : zObj = lmSmul (R := ℤ) (M := leftModObj ℤ ℤ) z oneZ := (mul_one z).symm
  have hlin : (rightMulModHom (intCoeffOfMor μ)).hom zObj =
      (eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom zObj)) := by
    have hmap : (eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom zObj)) =
        lmSmul (R := ℤ) (M := leftModObj ℤ ℤ) z
          ((eqToHom eqB).hom (μ.hom.hom ((eqToHom eqA.symm).hom oneZ))) := by
      conv_lhs => rw [hsm]
      rw [map_lmSmul, map_lmSmul, map_lmSmul]
    exact hmap.symm
  have hgoal : (eqToHom eqB.symm).hom ((rightMulModHom (intCoeffOfMor μ)).hom zObj) =
      μ.hom.hom a := by
    rw [hlin, hz]
    change (eqToHom eqB ≫ eqToHom eqB.symm).hom (μ.hom.hom a) = μ.hom.hom a
    simp
  exact hgoal

private theorem intCoeffOfMor_id (A : monogenicIntModProp.FullSubcategory) :
    intCoeffOfMor (𝟙 A) = 1 := by
  let eqA : A.obj = leftModObj ℤ ℤ := A.property
  let oneZ : (leftModObj ℤ ℤ).carrier := ((1 : ℤ) : ℤ)
  have h : (eqToHom eqA.symm ≫ eqToHom eqA).hom oneZ = oneZ := by simp
  exact congrArg toIntVal h

private theorem intCoeffOfMor_comp {A B C : monogenicIntModProp.FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    intCoeffOfMor (f ≫ g) = intCoeffOfMor f * intCoeffOfMor g := by
  have hf := (morOfIntCoeff_intCoeffOfMor f).symm
  have hg := (morOfIntCoeff_intCoeffOfMor g).symm
  conv_lhs => rw [hf, hg]
  let eqA : A.obj = leftModObj ℤ ℤ := A.property
  let eqB : B.obj = leftModObj ℤ ℤ := B.property
  let eqC : C.obj = leftModObj ℤ ℤ := C.property
  let oneZ : (leftModObj ℤ ℤ).carrier := ((1 : ℤ) : ℤ)
  have hA : (eqToHom eqA.symm ≫ eqToHom eqA).hom oneZ = oneZ := by simp
  have hB : ∀ w : (leftModObj ℤ ℤ).carrier,
      (eqToHom eqB.symm ≫ eqToHom eqB).hom w = w := fun w ↦ by simp
  have hC : ∀ w : (leftModObj ℤ ℤ).carrier,
      (eqToHom eqC.symm ≫ eqToHom eqC).hom w = w := fun w ↦ by simp
  have hgoal : toIntVal ((eqToHom eqC.symm ≫ eqToHom eqC).hom
      ((rightMulModHom (intCoeffOfMor g)).hom
        ((eqToHom eqB.symm ≫ eqToHom eqB).hom
          ((rightMulModHom (intCoeffOfMor f)).hom
            ((eqToHom eqA.symm ≫ eqToHom eqA).hom oneZ))))) =
      intCoeffOfMor f * intCoeffOfMor g := by
    rw [hA, hB, hC, toIntVal_rightMul, toIntVal_rightMul]
    change (1 : ℤ) * intCoeffOfMor f * intCoeffOfMor g = intCoeffOfMor f * intCoeffOfMor g
    rw [one_mul]
  exact hgoal

/-- Prime-swap morphism map on `{leftModObj ℤ ℤ}` replacing multiplier `k` by `intSwap23 k`. -/
def intPrimeSwapMap {A B : monogenicIntModProp.FullSubcategory} (μ : A ⟶ B) : A ⟶ B :=
  morOfIntCoeff (intSwap23 (intCoeffOfMor μ))

/-- `intPrimeSwapMap` preserves identity morphisms. -/
theorem intPrimeSwapMap_id (A : monogenicIntModProp.FullSubcategory) :
    intPrimeSwapMap (𝟙 A) = 𝟙 A := by
  dsimp only [intPrimeSwapMap]
  rw [intCoeffOfMor_id, intSwap23_one, ← intCoeffOfMor_id A, morOfIntCoeff_intCoeffOfMor]

/-- `intPrimeSwapMap` preserves morphism composition. -/
theorem intPrimeSwapMap_comp {A B C : monogenicIntModProp.FullSubcategory}
    (f : A ⟶ B) (g : B ⟶ C) :
    intPrimeSwapMap (f ≫ g) = intPrimeSwapMap f ≫ intPrimeSwapMap g := by
  dsimp only [intPrimeSwapMap]
  have hcoeff : intCoeffOfMor (A := A) (B := C)
      (morOfIntCoeff (A := A) (B := B) (intSwap23 (intCoeffOfMor f)) ≫
        morOfIntCoeff (A := B) (B := C) (intSwap23 (intCoeffOfMor g))) =
      intSwap23 (intCoeffOfMor (f ≫ g)) := by
    rw [intCoeffOfMor_comp, intCoeffOfMor_morOfIntCoeff, intCoeffOfMor_morOfIntCoeff,
      intCoeffOfMor_comp, intSwap23_mul]
  rw [← hcoeff, morOfIntCoeff_intCoeffOfMor]

/-- `intPrimeSwapMap` is an involution on morphisms. -/
theorem intPrimeSwapMap_invol {A B : monogenicIntModProp.FullSubcategory} (μ : A ⟶ B) :
    intPrimeSwapMap (intPrimeSwapMap μ) = μ := by
  dsimp only [intPrimeSwapMap]
  rw [intCoeffOfMor_morOfIntCoeff, intSwap23_invol, morOfIntCoeff_intCoeffOfMor]

/-- Endofunctor on `{leftModObj ℤ ℤ}` swapping primes `2 ↔ 3` in endomorphism multipliers. -/
def intPrimeSwapFunctor :
    monogenicIntModProp.FullSubcategory ⥤ monogenicIntModProp.FullSubcategory where
  obj A := A
  map := intPrimeSwapMap
  map_id := intPrimeSwapMap_id
  map_comp := intPrimeSwapMap_comp

/-- `intPrimeSwapFunctor` is self-inverse on `{leftModObj ℤ ℤ}`. -/
theorem intPrimeSwapFunctor_comp :
    intPrimeSwapFunctor ⋙ intPrimeSwapFunctor = 𝟭 monogenicIntModProp.FullSubcategory := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun A B μ ↦ ?_
  simp only [Functor.comp_map, Functor.id_map]
  exact intPrimeSwapMap_invol μ

/-- Involutive category automorphism of `{leftModObj ℤ ℤ}` over the integral domain `ℤ` swapping
the primes `2` and `3` in endomorphism multipliers. -/
def intPrimeSwapAut :
    IsoCat monogenicIntModProp.FullSubcategory monogenicIntModProp.FullSubcategory where
  functor := intPrimeSwapFunctor
  inverse := intPrimeSwapFunctor
  unit_eq := intPrimeSwapFunctor_comp.symm
  counit_eq := intPrimeSwapFunctor_comp

/-- On `monogenicIntBase`, `freeMainFunc` of `intPrimeSwapAut` equals `intSwap23`. -/
theorem intPrimeSwapAut_freeMainFunc_eq (n : ℤ) :
    toIntVal (freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
      intPrimeSwapAut monogenicIntBase ((n : ℤ) : leftModObj ℤ ℤ)) = intSwap23 n := by
  have hepi : freeMainEpi monogenicIntModProp_isFinGenFree monogenicIntBaseGen intPrimeSwapAut =
      𝟙 monogenicIntBase :=
    freeMainEpi_of_obj_eq monogenicIntModProp_isFinGenFree monogenicIntBaseGen intPrimeSwapAut rfl
  let n' : monogenicIntBase.obj := ((n : ℤ) : leftModObj ℤ ℤ)
  let μ := alphaMor (A := monogenicIntBase)
    (hasRepFunctor_of_monogenic (P := monogenicIntModProp) monogenicIntBase_isFreeBasis) n'
  have hs : freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
      intPrimeSwapAut monogenicIntBase n' =
      (intPrimeSwapAut.functor.map μ).hom.hom monogenicIntBaseGen := by
    have h0 := freeMainFunc_def monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
      intPrimeSwapAut monogenicIntBase n'
    rw [hepi] at h0
    exact h0
  have hμ : intCoeffOfMor μ = n :=
    alphaMor_apply (Q := forgetObjFunctor monogenicIntModProp) (A := monogenicIntBase)
      (hasRepFunctor_of_monogenic monogenicIntBase_isFreeBasis) n'
  rw [hs]
  change intCoeffOfMor (intPrimeSwapMap μ) = intSwap23 n
  dsimp only [intPrimeSwapMap]
  rw [intCoeffOfMor_morOfIntCoeff, hμ]

/-- `intPrimeSwapAut` is NOT an inner automorphism of `{leftModObj ℤ ℤ}`. -/
theorem intPrimeSwapAut_not_inner : ¬ IsInner intPrimeSwapAut := by
  rintro ⟨σ⟩
  let σhom : monogenicIntBase ⟶ monogenicIntBase := σ.hom.app monogenicIntBase
  let σinv : monogenicIntBase ⟶ monogenicIntBase := σ.inv.app monogenicIntBase
  let c : ℤ := intCoeffOfMor σhom
  let d : ℤ := intCoeffOfMor σinv
  have hcd : c * d = 1 := by
    rw [← intCoeffOfMor_comp]
    have hid : σhom ≫ σinv = 𝟙 monogenicIntBase := σ.hom_inv_id_app monogenicIntBase
    rw [hid, intCoeffOfMor_id]
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hcd; omega
  let μ₂ : monogenicIntBase ⟶ monogenicIntBase := morOfIntCoeff 2
  have hnat : μ₂ ≫ σhom = σhom ≫ intPrimeSwapMap μ₂ := σ.hom.naturality μ₂
  have hcoeff := congrArg intCoeffOfMor hnat
  rw [intCoeffOfMor_comp, intCoeffOfMor_comp] at hcoeff
  dsimp only [μ₂, intPrimeSwapMap] at hcoeff
  rw [intCoeffOfMor_morOfIntCoeff, intCoeffOfMor_morOfIntCoeff, intSwap23_two] at hcoeff
  change 2 * c = c * 3 at hcoeff
  omega

/-- For `intPrimeSwapAut`, `freeMainFunc` on `monogenicIntBase` is NOT additive (`s(1 + 1) = 3 ≠
2 = s(1) + s(1)`), showing that the additivity conclusions of `modules_mainFunc_properties` and
`modules_isDomain_semiInner` fail when no free module of rank `≥ 2` belongs to the subcategory. -/
theorem intPrimeSwapAut_mainFunc_not_additive :
    ¬ ∀ a b : monogenicIntBase.obj,
      freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
        intPrimeSwapAut monogenicIntBase (lmAdd ℤ a b) =
        lmAdd ℤ
          (freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
            intPrimeSwapAut monogenicIntBase a)
          (freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
            intPrimeSwapAut monogenicIntBase b) := by
  intro hadd
  let oneB : monogenicIntBase.obj := ((1 : ℤ) : leftModObj ℤ ℤ)
  have h11 : toIntVal (freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
      intPrimeSwapAut monogenicIntBase (lmAdd ℤ oneB oneB)) =
      toIntVal (freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
        intPrimeSwapAut monogenicIntBase oneB) +
      toIntVal (freeMainFunc monogenicIntModProp_isFinGenFree monogenicIntBase_isFreeBasis
        intPrimeSwapAut monogenicIntBase oneB) :=
    (congrArg toIntVal (hadd oneB oneB)).trans (toIntVal_lmAdd _ _)
  have htwo : lmAdd ℤ oneB oneB = (((2 : ℤ)) : leftModObj ℤ ℤ) := rfl
  rw [htwo, intPrimeSwapAut_freeMainFunc_eq 2, intPrimeSwapAut_freeMainFunc_eq 1,
    intSwap23_two, intSwap23_one] at h11
  omega

/-- No natural family of additive bijections determines `intPrimeSwapAut` on `{leftModObj ℤ ℤ}`,
showing that the semi-inner conclusion of `modules_isDomain_semiInner` fails over the integral
domain `ℤ` when no free module of rank `≥ 2` belongs to the subcategory. -/
theorem intPrimeSwapAut_no_natural_additive_bij :
    ¬ ∃ t : ∀ A : monogenicIntModProp.FullSubcategory,
        A.obj.carrier → (intPrimeSwapAut.functor.obj A).obj.carrier,
      (∀ A, Function.Bijective (t A)) ∧
      (∀ ⦃A B : monogenicIntModProp.FullSubcategory⦄ (μ : A ⟶ B) (a : A.obj),
        (intPrimeSwapAut.functor.map μ).hom.hom (t A a) = t B (μ.hom.hom a)) ∧
      (∀ a b : monogenicIntBase.obj,
        t monogenicIntBase (lmAdd ℤ a b) =
          lmAdd ℤ (t monogenicIntBase a) (t monogenicIntBase b)) := by
  rintro ⟨t, hbij, hnat, hadd⟩
  let t₀ : ℤ → ℤ := fun z ↦ toIntVal (t monogenicIntBase ((z : ℤ) : leftModObj ℤ ℤ))
  have ht_add : ∀ a b : ℤ, t₀ (a + b) = t₀ a + t₀ b := fun a b ↦
    (congrArg toIntVal
      (hadd ((a : ℤ) : leftModObj ℤ ℤ) ((b : ℤ) : leftModObj ℤ ℤ))).trans (toIntVal_lmAdd _ _)
  have ht_zero : t₀ 0 = 0 := by
    have h0 : t₀ 0 + t₀ 0 = t₀ 0 + 0 := (ht_add 0 0).symm.trans (add_zero (t₀ 0)).symm
    exact add_left_cancel h0
  have ht_nat : ∀ n : ℕ, t₀ (n : ℤ) = (n : ℤ) * t₀ 1 := fun n ↦ by
    induction n with
    | zero => simp [ht_zero]
    | succ n ih =>
      push_cast
      rw [ht_add, ih, add_one_mul]
  have ht_int : ∀ z : ℤ, t₀ z = z * t₀ 1 := fun z ↦ by
    by_cases hz : 0 ≤ z
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      exact ht_nat n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr (not_le.mp hz)))
      have hzn : z = -(n : ℤ) := by omega
      have hsum : t₀ z + t₀ (n : ℤ) = 0 := by
        rw [← ht_add, hzn, neg_add_cancel, ht_zero]
      rw [ht_nat n] at hsum
      calc t₀ z = -((n : ℤ) * t₀ 1) := eq_neg_of_add_eq_zero_left hsum
        _ = (-(n : ℤ)) * t₀ 1 := (neg_mul _ _).symm
        _ = z * t₀ 1 := by rw [← hzn]
  let oneB : monogenicIntBase.obj := ((1 : ℤ) : leftModObj ℤ ℤ)
  obtain ⟨y, hy⟩ := (hbij monogenicIntBase).2 oneB
  let y' : ℤ := toIntVal y
  have hy_eq : y' * t₀ 1 = 1 :=
    (ht_int y').symm.trans (congrArg toIntVal hy)
  have ht1_ne : t₀ 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hy_eq; omega
  let μ₂ : monogenicIntBase ⟶ monogenicIntBase := morOfIntCoeff 2
  have hnat2 : toIntVal ((intPrimeSwapAut.functor.map μ₂).hom.hom (t monogenicIntBase oneB)) =
      toIntVal (t monogenicIntBase (μ₂.hom.hom oneB)) :=
    congrArg toIntVal (hnat μ₂ oneB)
  have hL : toIntVal ((intPrimeSwapAut.functor.map μ₂).hom.hom (t monogenicIntBase oneB)) =
      t₀ 1 * 3 := by
    have hmap : (intPrimeSwapAut.functor.map μ₂ : monogenicIntBase ⟶ monogenicIntBase) =
        morOfIntCoeff (A := monogenicIntBase) (B := monogenicIntBase) 3 := by
      change morOfIntCoeff (intSwap23 (intCoeffOfMor μ₂)) = morOfIntCoeff 3
      dsimp only [μ₂]
      rw [intCoeffOfMor_morOfIntCoeff, intSwap23_two]
    exact (congrArg (fun g : monogenicIntBase ⟶ monogenicIntBase ↦
      toIntVal (g.hom.hom (t monogenicIntBase oneB))) hmap).trans
      (morOfIntCoeff_base_apply 3 (t monogenicIntBase oneB))
  have hR : toIntVal (t monogenicIntBase (μ₂.hom.hom oneB)) = 2 * t₀ 1 := by
    have hμ2 : μ₂.hom.hom oneB = (((2 : ℤ)) : leftModObj ℤ ℤ) :=
      morOfIntCoeff_base_apply 2 oneB
    rw [hμ2]
    exact ht_int 2
  rw [hL, hR] at hnat2
  omega

end MonogenicIntCounterexample

end Papers.arxiv_2102_03181

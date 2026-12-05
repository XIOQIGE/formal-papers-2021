module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Papers.arxiv_2102_03181.Decomposition

/-!
# Automorphisms of Categories of Finitely Generated Free Semigroups

This module formalizes the first example in Grigori Zhitomirski's *On automorphisms of categories*
(`arXiv:2102.03181v1`, `\begin{examples*}` item 1, `main.tex:530–540`) on full subcategories of
finitely generated free semigroups `SEM` containing a monogenic free semigroup `A₀` and a free
semigroup `F` of rank at least `2`, together with concrete non-vacuity witnesses on `SEM`.

## Main declarations

- `Papers.«arxiv-2102.03181».SemigroupOp`, `Papers.«arxiv-2102.03181».semigroupLang`,
  `Papers.«arxiv-2102.03181».semigroupVariety`: first-order language and equational variety of
  semigroups.
- `Papers.«arxiv-2102.03181».sgMul`, `Papers.«arxiv-2102.03181».semigroupObj`,
  `Papers.«arxiv-2102.03181».semigroupOfModel`, `Papers.«arxiv-2102.03181».freeSemigroupObj`,
  `Papers.«arxiv-2102.03181».freeSemigroup_isFreeBasis`,
  `Papers.«arxiv-2102.03181».freeSemigroup_isFinGenFree`,
  `Papers.«arxiv-2102.03181».freeSemigroupEquivOfBasis`: bridges between `Variety.ModelCat`
  and `Semigroup` / `FreeSemigroup`.
- `Papers.«arxiv-2102.03181».semigroup_freeMainFunc_bijective`,
  `Papers.«arxiv-2102.03181».semigroup_automorphism_inner_or_antiIso`: bijectivity of `s_A^Φ` for
  any full subcategory containing `A₀`, and the semigroup automorphism dichotomy (inner or natural
  anti-isomorphisms) when `P` also contains a free semigroup of rank at least `2`.
- `Papers.«arxiv-2102.03181».semigroupTheta0`,
  `Papers.«arxiv-2102.03181».semigroupTheta0_revAuto`,
  `Papers.«arxiv-2102.03181».not_isInner_semigroupTheta0_revAuto`: non-vacuity witnesses on all
  of `SEM` for both the inner branch (`IsoCat.refl`) and the non-inner anti-isomorphism branch
  (word reversal).

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`, `\begin{examples*}` item 1,
  `main.tex:530–540`): repaired with the rank-`≥ 2` object hypothesis used in the source proof
  (`F(x₁, x₂) ∈ Ob C`).

## Formalization notes

- In `\begin{examples*}` item 1 (`main.tex:532–540`), the opening sentence assumes only that `C` is
  a full subcategory of `SEM` containing a monogenic free semigroup `A₀`, while line 536 of the
  proof invokes a rank-`2` free semigroup `F = F(x₁, x₂) ∈ Ob C`; see
  `Papers.«arxiv-2102.03181».SemigroupExamples` and `README.md#formalization-notes` for the
  counterexample on `{FreeSemigroup PUnit}`.
-/

@[expose] public section

universe u v w

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_2102_03181

/-! ### Language and Variety of Semigroups -/

section LanguageAndVariety

/-- Function symbols for the first-order language of semigroups: a single binary multiplication. -/
inductive SemigroupOp : ℕ → Type
  | mul : SemigroupOp 2
  deriving DecidableEq

/-- The algebraic first-order language of semigroups. -/
def semigroupLang : Language.{0, 0} where
  Functions := SemigroupOp
  Relations := fun _ ↦ Empty

/-- `semigroupLang` has no relation symbols, hence is purely algebraic. -/
instance instIsAlgebraicSemigroupLang : semigroupLang.IsAlgebraic :=
  fun _ ↦ Empty.instIsEmpty

/-- Binary multiplication in a `semigroupLang`-structure. -/
def sgMul {M : Type w} [semigroupLang.Structure M] (a b : M) : M :=
  @Structure.funMap semigroupLang M _ 2 SemigroupOp.mul ![a, b]

/-- Definitional equality for `sgMul`. -/
theorem sgMul_def {M : Type w} [semigroupLang.Structure M] (a b : M) :
    sgMul a b = @Structure.funMap semigroupLang M _ 2 SemigroupOp.mul ![a, b] := rfl

/-- Syntactic binary multiplication in `semigroupLang.Term α`. -/
def sgTermMul {α : Type*} (t₁ t₂ : semigroupLang.Term α) : semigroupLang.Term α :=
  Language.Functions.apply₂ (L := semigroupLang) SemigroupOp.mul t₁ t₂

/-- Realization of `sgTermMul`. -/
@[simp] theorem realize_sgTermMul {M : Type w} [semigroupLang.Structure M] {α : Type*}
    (v : α → M) (t₁ t₂ : semigroupLang.Term α) :
    (sgTermMul t₁ t₂).realize v = sgMul (t₁.realize v) (t₂.realize v) :=
  congrArg (@Structure.funMap semigroupLang M _ 2 SemigroupOp.mul)
    (funext fun i ↦ by fin_cases i <;> rfl)

/-- Any `semigroupLang`-homomorphism preserves `sgMul`. -/
@[simp] theorem map_sgMul {M : Type w} {N : Type u} [semigroupLang.Structure M]
    [semigroupLang.Structure N] (φ : M →[semigroupLang] N) (a b : M) :
    φ (sgMul a b) = sgMul (φ a) (φ b) :=
  (φ.map_fun (SemigroupOp.mul : semigroupLang.Functions 2) ![a, b]).trans
    (congrArg (@Structure.funMap semigroupLang N _ 2 SemigroupOp.mul)
      (funext fun i ↦ by fin_cases i <;> rfl))

/-- Associativity axiom `(x₀ * x₁) * x₂ ≈ x₀ * (x₁ * x₂)` in `semigroupLang`. -/
def semigroupAssocEq : semigroupLang.FinEquation :=
  ⟨3, sgTermMul (sgTermMul (Term.var 0) (Term.var 1)) (Term.var 2),
      sgTermMul (Term.var 0) (sgTermMul (Term.var 1) (Term.var 2))⟩

/-- Equational variety of semigroups over `semigroupLang`. -/
def semigroupVariety : semigroupLang.Variety :=
  ⟨{semigroupAssocEq}⟩

/-- Definitional equality for `semigroupVariety`. -/
theorem semigroupVariety_def : semigroupVariety = ⟨{semigroupAssocEq}⟩ := rfl

/-- Construct a `semigroupLang.Structure` from a `Mul` instance. -/
@[instance_reducible] def semigroupStructureOfMul (S : Type w) [Mul S] :
    semigroupLang.Structure S where
  funMap {n} f x := match n, f with | 2, .mul => x 0 * x 1
  RelMap {_} r _ := Empty.elim r

/-- Under `semigroupStructureOfMul S`, `sgMul` equals `Mul.mul`. -/
@[simp] theorem sgMul_semigroupStructureOfMul (S : Type w) [Mul S] (a b : S) :
    @sgMul S (semigroupStructureOfMul S) a b = a * b := rfl

/-- Every `Semigroup S` satisfies `semigroupVariety.Models S`. -/
theorem models_semigroupVariety (S : Type w) [Semigroup S] :
    @Variety.Models semigroupLang semigroupVariety S (semigroupStructureOfMul S) := by
  let _ := semigroupStructureOfMul S
  intro e he
  change e ∈ ({semigroupAssocEq} : Set semigroupLang.FinEquation) at he
  rw [Set.mem_singleton_iff] at he
  subst he
  change ∀ v : Fin 3 → S, _
  intro v
  dsimp only [semigroupAssocEq]
  simp only [realize_sgTermMul, Term.realize_var, sgMul_semigroupStructureOfMul]
  exact mul_assoc (v 0) (v 1) (v 2)

/-- Bundle a `Semigroup S` into an object of `Variety.ModelCat semigroupVariety`. -/
def semigroupObj (S : Type w) [Semigroup S] : Variety.ModelCat.{0, 0, w} semigroupVariety :=
  @Variety.ModelCat.of semigroupLang semigroupVariety S (semigroupStructureOfMul S)
    (models_semigroupVariety S)

/-- Carrier of `semigroupObj S`. -/
theorem coe_semigroupObj (S : Type w) [Semigroup S] :
    (semigroupObj S : Type w) = S := rfl

/-- `sgMul` on `semigroupObj S` agrees with `S`'s multiplication. -/
@[simp] theorem sgMul_semigroupObj (S : Type w) [Semigroup S] (a b : S) :
    sgMul (M := semigroupObj S) a b = a * b := rfl

/-- Canonical `Mul` instance on any `semigroupLang.Structure M` given by `sgMul`. -/
@[instance_reducible] def mulOfSemigroupLang (M : Type w) [semigroupLang.Structure M] : Mul M where
  mul := sgMul

/-- Extract a `Semigroup` instance on a model of `semigroupVariety`. -/
@[instance_reducible] def semigroupOfModel (M : Type w) [semigroupLang.Structure M]
    (hM : semigroupVariety.Models M) : Semigroup M where
  mul := sgMul
  mul_assoc a b c := by
    have h := hM semigroupAssocEq (Set.mem_singleton semigroupAssocEq) ![a, b, c]
    change sgMul (sgMul a b) c = sgMul a (sgMul b c)
    simpa [semigroupAssocEq] using h

/-- `sgMul` on a model `M` equals `HMul.hMul` induced by `semigroupOfModel`. -/
theorem mul_ofModel_eq_sgMul {M : Type w} [semigroupLang.Structure M]
    (hM : semigroupVariety.Models M) (a b : M) :
    @HMul.hMul M M M (@instHMul M (semigroupOfModel M hM).toMul) a b = sgMul a b := rfl

/-- `sgMul` is associative in every `A : Variety.ModelCat semigroupVariety`. -/
theorem sgMul_assoc (A : Variety.ModelCat.{0, 0, w} semigroupVariety) (a b c : A) :
    sgMul (sgMul a b) c = sgMul a (sgMul b c) :=
  (semigroupOfModel A A.models_variety).mul_assoc a b c

/-- Convert a function preserving `sgMul` directly to a morphism in `Variety.ModelCat`. -/
def homOfSgMul {A B : Variety.ModelCat.{0, 0, w} semigroupVariety} (f : A → B)
    (hf : ∀ a b : A, f (sgMul a b) = sgMul (f a) (f b)) : A ⟶ B :=
  Quasivariety.ModelCat.ofHom
    ⟨f, fun {_} op x ↦ by
      cases op
      have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      have hfx : f ∘ ![x 0, x 1] = ![f (x 0), f (x 1)] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hx]
      change f (sgMul (x 0) (x 1)) = @Structure.funMap semigroupLang B _ 2 SemigroupOp.mul
        (f ∘ ![x 0, x 1])
      rw [hfx]
      exact hf (x 0) (x 1), fun {_} r _ _ ↦ Empty.elim r⟩

@[simp] theorem homOfSgMul_apply {A B : Variety.ModelCat.{0, 0, w} semigroupVariety}
    (f : A → B) (hf : ∀ a b : A, f (sgMul a b) = sgMul (f a) (f b)) (a : A) :
    (homOfSgMul f hf).hom a = f a := rfl

/-- Convert a `MulHom` between `Semigroup` models to a morphism in `Variety.ModelCat`. -/
def homOfMulHom {S T : Type w} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    semigroupObj S ⟶ semigroupObj T :=
  homOfSgMul f fun a b ↦ f.map_mul a b

/-- Evaluation of `homOfMulHom`. -/
@[simp] theorem homOfMulHom_apply {S T : Type w} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (a : S) : (homOfMulHom f).hom a = f a := rfl

/-- Canonical `semigroupObj (FreeSemigroup α)` in `Variety.ModelCat semigroupVariety`. -/
def freeSemigroupObj (α : Type w) : Variety.ModelCat.{0, 0, w} semigroupVariety :=
  semigroupObj (FreeSemigroup α)

/-- `Set.range FreeSemigroup.of` is a free basis of `freeSemigroupObj α`. -/
theorem freeSemigroup_isFreeBasis (α : Type w) :
    IsFreeBasis semigroupVariety (freeSemigroupObj α)
      (Set.range (FreeSemigroup.of : α → freeSemigroupObj α)) := by
  intro B f
  let _ := semigroupOfModel B B.models_variety
  let g : α → B := fun a ↦ f ⟨FreeSemigroup.of a, ⟨a, rfl⟩⟩
  let φ : FreeSemigroup α →ₙ* B := FreeSemigroup.lift g
  refine ⟨homOfSgMul (A := freeSemigroupObj α) φ (fun x y ↦ φ.map_mul x y),
    fun x ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rcases x with ⟨x, a, rfl⟩
    exact FreeSemigroup.lift_of g a
  · apply Quasivariety.ModelCat.hom_ext
    let ψMul : FreeSemigroup α →ₙ* B := ⟨ψ.hom, fun a b ↦ by
      change ψ.hom (sgMul (M := freeSemigroupObj α) a b) = sgMul (ψ.hom a) (ψ.hom b)
      exact map_sgMul ψ.hom a b⟩
    have hmul : ψMul = φ := FreeSemigroup.hom_ext (funext fun a ↦
      (hψ ⟨FreeSemigroup.of a, ⟨a, rfl⟩⟩).trans (FreeSemigroup.lift_of g a).symm)
    intro x
    exact DFunLike.congr_fun hmul x

/-- Every `freeSemigroupObj α` on a finite nonempty type `α` lies in `Θ⁰(semigroupVariety)`. -/
theorem freeSemigroup_isFinGenFree (α : Type w) [Finite α] [Nonempty α] :
    IsFinGenFree semigroupVariety (freeSemigroupObj α) :=
  ⟨Set.range FreeSemigroup.of, Set.finite_range _, Set.range_nonempty _,
    freeSemigroup_isFreeBasis α⟩

/-- Equivalence `FreeSemigroup X ≃ A` induced by a free basis `X` of `A`, preserving `sgMul`. -/
noncomputable def freeSemigroupEquivOfBasis {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) : FreeSemigroup X ≃ A :=
  let _ := semigroupOfModel A A.models_variety
  let fwd : FreeSemigroup X →ₙ* A := FreeSemigroup.lift Subtype.val
  let gen : X → (freeSemigroupObj X).carrier := FreeSemigroup.of
  let bwdHom : A ⟶ freeSemigroupObj X := hX.extend gen
  let bwdMul : A →ₙ* FreeSemigroup X :=
    ⟨fun a ↦ bwdHom.hom a, fun a b ↦ map_sgMul bwdHom.hom a b⟩
  { toFun := fwd
    invFun := bwdMul
    left_inv := fun z ↦ DFunLike.congr_fun
      (FreeSemigroup.hom_ext (f := bwdMul.comp fwd) (g := MulHom.id _)
        (funext fun x ↦ by
          change bwdHom.hom (fwd (FreeSemigroup.of x)) = FreeSemigroup.of x
          rw [FreeSemigroup.lift_of]
          exact hX.extend_apply gen x)) z
    right_inv := fun a ↦ by
      let fwd' : freeSemigroupObj X ⟶ A := homOfSgMul fwd (fun x y ↦ fwd.map_mul x y)
      have hcomp : bwdHom ≫ fwd' = 𝟙 A := hX.hom_ext fun x hx ↦ by
        change fwd (bwdHom.hom x) = x
        rw [hX.extend_mem gen hx]
        exact FreeSemigroup.lift_of Subtype.val ⟨x, hx⟩
      exact Quasivariety.ModelCat.congr_hom hcomp a }

/-- Evaluating `freeSemigroupEquivOfBasis hX` on `FreeSemigroup.of x` yields `x.1`. -/
@[simp] theorem freeSemigroupEquivOfBasis_of {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (x : X) :
    freeSemigroupEquivOfBasis hX (FreeSemigroup.of x) = x.1 := by
  let _ := semigroupOfModel A A.models_variety
  exact FreeSemigroup.lift_of Subtype.val x

/-- `freeSemigroupEquivOfBasis hX` maps `*` to `sgMul`. -/
@[simp] theorem freeSemigroupEquivOfBasis_mul {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (x y : FreeSemigroup X) :
    freeSemigroupEquivOfBasis hX (x * y) =
      sgMul (freeSemigroupEquivOfBasis hX x) (freeSemigroupEquivOfBasis hX y) := by
  let _ := semigroupOfModel A A.models_variety
  exact (FreeSemigroup.lift Subtype.val).map_mul x y

/-- `(freeSemigroupEquivOfBasis hX).symm` maps `sgMul` to `*`. -/
@[simp] theorem freeSemigroupEquivOfBasis_symm_sgMul
    {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (a b : A) :
    (freeSemigroupEquivOfBasis hX).symm (sgMul a b) =
      (freeSemigroupEquivOfBasis hX).symm a * (freeSemigroupEquivOfBasis hX).symm b := by
  let gen : X → (freeSemigroupObj X).carrier := FreeSemigroup.of
  change (hX.extend gen).hom (sgMul a b) =
    sgMul ((hX.extend gen).hom a) ((hX.extend gen).hom b)
  exact map_sgMul (hX.extend gen).hom a b

/-- Evaluating `(freeSemigroupEquivOfBasis hX).symm` on `x : X` returns `FreeSemigroup.of x`. -/
@[simp] theorem freeSemigroupEquivOfBasis_symm_of
    {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (x : X) :
    (freeSemigroupEquivOfBasis hX).symm x.1 = FreeSemigroup.of x := by
  rw [← freeSemigroupEquivOfBasis_of hX x]
  exact (freeSemigroupEquivOfBasis hX).symm_apply_apply (FreeSemigroup.of x)

/-- Positive integer power `a^{n+1}` in a semigroup `S`, avoiding `0` exponents. -/
def spow {S : Type*} [Semigroup S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => spow a n * a

@[simp] theorem spow_zero {S : Type*} [Semigroup S] (a : S) : spow a 0 = a := rfl

@[simp] theorem spow_succ {S : Type*} [Semigroup S] (a : S) (n : ℕ) :
    spow a (n + 1) = spow a n * a := rfl

/-- Positive integer power `a^{n+1}` in any `semigroupLang.Structure M`. -/
def sgPow {M : Type w} [semigroupLang.Structure M] (a : M) : ℕ → M
  | 0 => a
  | n + 1 => sgMul (sgPow a n) a

@[simp] theorem sgPow_zero {M : Type w} [semigroupLang.Structure M] (a : M) : sgPow a 0 = a := rfl

@[simp] theorem sgPow_succ {M : Type w} [semigroupLang.Structure M] (a : M) (n : ℕ) :
    sgPow a (n + 1) = sgMul (sgPow a n) a := rfl

theorem sgPow_map {M : Type w} {N : Type u} [semigroupLang.Structure M]
    [semigroupLang.Structure N] (φ : M →[semigroupLang] N) (a : M) (n : ℕ) :
    φ (sgPow a n) = sgPow (φ a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sgPow_succ, map_sgMul, ih]

theorem freeSemigroupEquivOfBasis_spow {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (z : FreeSemigroup X) (n : ℕ) :
    freeSemigroupEquivOfBasis hX (spow z n) = sgPow (freeSemigroupEquivOfBasis hX z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spow_succ, sgPow_succ, freeSemigroupEquivOfBasis_mul, ih]

theorem freeSemigroupEquivOfBasis_symm_sgPow {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (a : A) (n : ℕ) :
    (freeSemigroupEquivOfBasis hX).symm (sgPow a n) =
      spow ((freeSemigroupEquivOfBasis hX).symm a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sgPow_succ, spow_succ, freeSemigroupEquivOfBasis_symm_sgMul, ih]

theorem spow_add {S : Type*} [Semigroup S] (a : S) (m n : ℕ) :
    spow a (m + n + 1) = spow a m * spow a n := by
  induction n with
  | zero => simp [spow]
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, spow_succ, ih, spow_succ, mul_assoc]

theorem spow_spow {S : Type*} [Semigroup S] (a : S) (m n : ℕ) :
    spow (spow a m) n = spow a ((m + 1) * (n + 1) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spow_succ, ih]
    have h1 : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
    have hmul : (m + 1) * (n + 1 + 1) - 1 = ((m + 1) * (n + 1) - 1) + m + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hmul, spow_add]

theorem length_freeSemigroup_spow (x : PUnit.{1}) (n : ℕ) :
    (spow (FreeSemigroup.of x) n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spow, FreeSemigroup.length_mul, ih]

theorem freeSemigroup_punit_eq_spow (z : FreeSemigroup PUnit.{1}) :
    z = spow (FreeSemigroup.of PUnit.unit) (z.length - 1) := by
  induction z using FreeSemigroup.recOnMul with
  | ih1 x => cases x; rfl
  | ih2 x y _ hy =>
    cases x
    have hlen : 1 ≤ y.length := Nat.succ_le_of_lt (Nat.succ_pos _)
    have hadd : (FreeSemigroup.of PUnit.unit * y).length - 1 = 0 + (y.length - 1) + 1 := by
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of]
      omega
    rw [hadd, spow_add, spow_zero, ← hy]

/-- Any monogenic free semigroup with basis `{x₀}` is isomorphic to `FreeSemigroup PUnit`. -/
noncomputable def freeSemigroupPUnitEquivOfMonogenic
    {A₀ : Variety.ModelCat.{0, 0, w} semigroupVariety} {x₀ : A₀}
    (hA₀ : IsFreeBasis semigroupVariety A₀ {x₀}) : FreeSemigroup PUnit.{1} ≃ A₀ :=
  let e1 := freeSemigroupEquivOfBasis hA₀
  let fwd0 : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup ({x₀} : Set A₀) :=
    FreeSemigroup.lift fun _ ↦ FreeSemigroup.of ⟨x₀, Set.mem_singleton x₀⟩
  let bwd0 : FreeSemigroup ({x₀} : Set A₀) →ₙ* FreeSemigroup PUnit.{1} :=
    FreeSemigroup.lift fun _ ↦ FreeSemigroup.of PUnit.unit
  let e0 : FreeSemigroup PUnit.{1} ≃ FreeSemigroup ({x₀} : Set A₀) :=
    { toFun := fwd0
      invFun := bwd0
      left_inv := fun z ↦ DFunLike.congr_fun
        (FreeSemigroup.hom_ext (f := bwd0.comp fwd0) (g := MulHom.id _)
          (funext fun ⟨⟩ ↦ rfl)) z
      right_inv := fun z ↦ DFunLike.congr_fun
        (FreeSemigroup.hom_ext (f := fwd0.comp bwd0) (g := MulHom.id _)
          (funext fun x ↦ by
            rcases x with ⟨y, hy⟩
            cases Set.mem_singleton_iff.mp hy
            rfl)) z }
  e0.trans e1

@[simp] theorem freeSemigroupPUnitEquivOfMonogenic_of
    {A₀ : Variety.ModelCat.{0, 0, w} semigroupVariety} {x₀ : A₀}
    (hA₀ : IsFreeBasis semigroupVariety A₀ {x₀}) :
    freeSemigroupPUnitEquivOfMonogenic hA₀ (FreeSemigroup.of PUnit.unit) = x₀ := by
  simp [freeSemigroupPUnitEquivOfMonogenic]

@[simp] theorem freeSemigroupPUnitEquivOfMonogenic_mul
    {A₀ : Variety.ModelCat.{0, 0, w} semigroupVariety} {x₀ : A₀}
    (hA₀ : IsFreeBasis semigroupVariety A₀ {x₀}) (x y : FreeSemigroup PUnit.{1}) :
    freeSemigroupPUnitEquivOfMonogenic hA₀ (x * y) =
      sgMul (freeSemigroupPUnitEquivOfMonogenic hA₀ x)
        (freeSemigroupPUnitEquivOfMonogenic hA₀ y) := by
  let f0 : FreeSemigroup PUnit.{1} →ₙ* FreeSemigroup ({x₀} : Set A₀) :=
    FreeSemigroup.lift fun _ ↦ FreeSemigroup.of ⟨x₀, Set.mem_singleton x₀⟩
  change freeSemigroupEquivOfBasis hA₀ (f0 (x * y)) =
    sgMul (freeSemigroupEquivOfBasis hA₀ (f0 x)) (freeSemigroupEquivOfBasis hA₀ (f0 y))
  rw [MulHom.map_mul, freeSemigroupEquivOfBasis_mul]

@[simp] theorem freeSemigroupPUnitEquivOfMonogenic_symm_sgMul
    {A₀ : Variety.ModelCat.{0, 0, w} semigroupVariety} {x₀ : A₀}
    (hA₀ : IsFreeBasis semigroupVariety A₀ {x₀}) (a b : A₀) :
    (freeSemigroupPUnitEquivOfMonogenic hA₀).symm (sgMul a b) =
      (freeSemigroupPUnitEquivOfMonogenic hA₀).symm a *
        (freeSemigroupPUnitEquivOfMonogenic hA₀).symm b := by
  let g0 : FreeSemigroup ({x₀} : Set A₀) →ₙ* FreeSemigroup PUnit.{1} :=
    FreeSemigroup.lift fun _ ↦ FreeSemigroup.of PUnit.unit
  change g0 ((freeSemigroupEquivOfBasis hA₀).symm (sgMul a b)) =
    g0 ((freeSemigroupEquivOfBasis hA₀).symm a) * g0 ((freeSemigroupEquivOfBasis hA₀).symm b)
  rw [freeSemigroupEquivOfBasis_symm_sgMul, MulHom.map_mul]

theorem freeSemigroupPUnitEquivOfMonogenic_spow
    {A₀ : Variety.ModelCat.{0, 0, w} semigroupVariety} {x₀ : A₀}
    (hA₀ : IsFreeBasis semigroupVariety A₀ {x₀}) (z : FreeSemigroup PUnit.{1}) (n : ℕ) :
    freeSemigroupPUnitEquivOfMonogenic hA₀ (spow z n) =
      sgPow (freeSemigroupPUnitEquivOfMonogenic hA₀ z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spow_succ, sgPow_succ, freeSemigroupPUnitEquivOfMonogenic_mul, ih]

theorem freeSemigroupPUnitEquivOfMonogenic_symm_sgPow
    {A₀ : Variety.ModelCat.{0, 0, w} semigroupVariety} {x₀ : A₀}
    (hA₀ : IsFreeBasis semigroupVariety A₀ {x₀}) (a : A₀) (n : ℕ) :
    (freeSemigroupPUnitEquivOfMonogenic hA₀).symm (sgPow a n) =
      spow ((freeSemigroupPUnitEquivOfMonogenic hA₀).symm a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sgPow_succ, spow_succ, freeSemigroupPUnitEquivOfMonogenic_symm_sgMul, ih]

theorem length_end_freeSemigroup_ge {α : Type*} (f : FreeSemigroup α →ₙ* FreeSemigroup α)
    (z : FreeSemigroup α) : z.length ≤ (f z).length := by
  induction z using FreeSemigroup.recOnMul with
  | ih1 x =>
    rw [FreeSemigroup.length_of]
    exact Nat.succ_le_of_lt (Nat.succ_pos _)
  | ih2 x y _ hy =>
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, map_mul, FreeSemigroup.length_mul]
    have hx : 1 ≤ (f (FreeSemigroup.of x)).length := Nat.succ_le_of_lt (Nat.succ_pos _)
    omega

theorem freeSemigroup_length_eq_one_iff {α : Type*} (z : FreeSemigroup α) :
    z.length = 1 ↔ ∃ a : α, z = FreeSemigroup.of a := by
  rcases z with ⟨h, t⟩
  cases t with
  | nil => exact ⟨fun _ ↦ ⟨h, rfl⟩, fun _ ↦ rfl⟩
  | cons x xs =>
    refine ⟨fun heq ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · simp [FreeSemigroup.length] at heq
    · cases ha

/-- Every element of a free semigroup over `A` with basis `X` is either in `X` or a `sgMul`
product of two elements of `A`. -/
theorem eq_mem_basis_or_sgMul_of_isFreeBasis
    {A : Variety.ModelCat.{0, 0, w} semigroupVariety} {X : Set A}
    (hX : IsFreeBasis semigroupVariety A X) (a : A) :
    a ∈ X ∨ ∃ b c : A, a = sgMul b c := by
  let e := freeSemigroupEquivOfBasis hX
  obtain ⟨z, rfl⟩ := e.surjective a
  induction z using FreeSemigroup.recOnMul with
  | ih1 x =>
    rw [freeSemigroupEquivOfBasis_of]
    exact Or.inl x.2
  | ih2 x y _ _ =>
    exact Or.inr ⟨e (FreeSemigroup.of x), e y, freeSemigroupEquivOfBasis_mul hX _ _⟩

end LanguageAndVariety

/-! ### Example 1: Automorphisms of Categories of Free Semigroups -/

section Example1

private noncomputable def listCount {α : Type*} (a : α) (l : List α) : ℕ := by
  classical
  exact l.count a

@[simp] private theorem listCount_nil {α : Type*} (a : α) : listCount a [] = 0 := by
  classical
  rfl

@[simp] private theorem listCount_cons_self {α : Type*} (a : α) (l : List α) :
    listCount a (a :: l) = listCount a l + 1 := by
  classical
  change (a :: l).count a = l.count a + 1
  simp

private theorem listCount_cons_ne {α : Type*} {a b : α} (hab : b ≠ a) (l : List α) :
    listCount a (b :: l) = listCount a l := by
  classical
  change (b :: l).count a = l.count a
  simp [hab]

private theorem listCount_append {α : Type*} (a : α) (l₁ l₂ : List α) :
    listCount a (l₁ ++ l₂) = listCount a l₁ + listCount a l₂ := by
  classical
  exact List.count_append

private theorem listCount_pos_iff {α : Type*} {a : α} {l : List α} :
    0 < listCount a l ↔ a ∈ l := by
  classical
  exact List.count_pos_iff

private theorem list_length_eq_count_add {α : Type*} (a b : α) (hab : a ≠ b)
    (l : List α) (hl : ∀ x ∈ l, x = a ∨ x = b) :
    l.length = listCount a l + listCount b l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem hd hx)
    rcases hl hd List.mem_cons_self with hh | hh <;> rw [hh]
    · rw [List.length_cons, listCount_cons_self, listCount_cons_ne hab, htl]; omega
    · rw [List.length_cons, listCount_cons_ne hab.symm, listCount_cons_self, htl]; omega

private def fsToList {α : Type*} (z : FreeSemigroup α) : List α :=
  z.head :: z.tail

@[simp] private theorem fsToList_of {α : Type*} (a : α) :
    fsToList (FreeSemigroup.of a) = [a] := rfl

@[simp] private theorem fsToList_mul {α : Type*} (x y : FreeSemigroup α) :
    fsToList (x * y) = fsToList x ++ fsToList y := rfl

@[simp] private theorem fsToList_length {α : Type*} (z : FreeSemigroup α) :
    (fsToList z).length = z.length := by
  simp [fsToList, FreeSemigroup.length]

private theorem length_map_of_mem_two {α : Type*} {g₁ g₂ : α} (hg : g₁ ≠ g₂)
    (f : FreeSemigroup α →ₙ* FreeSemigroup α) (z : FreeSemigroup α)
    (hz : ∀ x ∈ fsToList z, x = g₁ ∨ x = g₂) :
    (f z).length =
      listCount g₁ (fsToList z) * (f (FreeSemigroup.of g₁)).length +
        listCount g₂ (fsToList z) * (f (FreeSemigroup.of g₂)).length := by
  induction z using FreeSemigroup.recOnMul with
  | ih1 a =>
    rcases hz a (by simp) with ha | ha <;> rw [ha]
    · change (f (FreeSemigroup.of g₁)).length =
          listCount g₁ [g₁] * (f (FreeSemigroup.of g₁)).length +
            listCount g₂ [g₁] * (f (FreeSemigroup.of g₂)).length
      rw [listCount_cons_self, listCount_nil, listCount_cons_ne hg, listCount_nil]; simp
    · change (f (FreeSemigroup.of g₂)).length =
          listCount g₁ [g₂] * (f (FreeSemigroup.of g₁)).length +
            listCount g₂ [g₂] * (f (FreeSemigroup.of g₂)).length
      rw [listCount_cons_ne hg.symm, listCount_nil, listCount_cons_self, listCount_nil]; simp
  | ih2 x y _ hy =>
    have hx : x = g₁ ∨ x = g₂ := hz x (by simp)
    have hy' := hy fun a ha ↦ hz a (by simp [ha])
    rw [map_mul, FreeSemigroup.length_mul, fsToList_mul, listCount_append, listCount_append, hy']
    rcases hx with hx1 | hx2
    · rw [hx1]
      change (f (FreeSemigroup.of g₁)).length + _ =
          (listCount g₁ [g₁] + listCount g₁ (fsToList y)) * (f (FreeSemigroup.of g₁)).length +
            (listCount g₂ [g₁] + listCount g₂ (fsToList y)) * (f (FreeSemigroup.of g₂)).length
      rw [listCount_cons_self, listCount_nil, listCount_cons_ne hg, listCount_nil,
        Nat.zero_add, Nat.zero_add, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hx2]
      change (f (FreeSemigroup.of g₂)).length + _ =
          (listCount g₁ [g₂] + listCount g₁ (fsToList y)) * (f (FreeSemigroup.of g₁)).length +
            (listCount g₂ [g₂] + listCount g₂ (fsToList y)) * (f (FreeSemigroup.of g₂)).length
      rw [listCount_cons_ne hg.symm, listCount_nil, listCount_cons_self, listCount_nil,
        Nat.zero_add, Nat.zero_add, Nat.add_mul, Nat.one_mul]
      omega

private def endToFreeSemigroup {A : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (e : FreeSemigroup X ≃ A) (heMul : ∀ x y, e (x * y) = sgMul (e x) (e y))
    (heSymm : ∀ a b, e.symm (sgMul a b) = e.symm a * e.symm b)
    (γ : A →[semigroupLang] A) : FreeSemigroup X →ₙ* FreeSemigroup X where
  toFun z := e.symm (γ (e z))
  map_mul' a b := by rw [heMul, map_sgMul, heSymm]

private theorem exists_iso_singleton_basis
    {A B : Variety.ModelCat.{0, 0, w} semigroupVariety}
    {X : Set A} (hX : IsFreeBasis semigroupVariety A X) (x : A) (hXeq : X = {x})
    {Y : Set B} (hY : IsFreeBasis semigroupVariety B Y) (y : B) (hYeq : Y = {y}) :
    Nonempty (A ≅ B) := by
  subst hXeq; subst hYeq
  refine ⟨⟨hX.extend (fun _ ↦ y), hY.extend (fun _ ↦ x), hX.hom_ext fun z hz ↦ ?_,
    hY.hom_ext fun z hz ↦ ?_⟩⟩
  · cases Set.mem_singleton_iff.mp hz
    change (hY.extend (fun _ ↦ x)).hom ((hX.extend (fun _ ↦ y)).hom x) = x
    rw [hX.extend_mem (fun _ ↦ y) (Set.mem_singleton x),
      hY.extend_mem (fun _ ↦ x) (Set.mem_singleton y)]
  · cases Set.mem_singleton_iff.mp hz
    change (hX.extend (fun _ ↦ y)).hom ((hY.extend (fun _ ↦ x)).hom y) = y
    rw [hY.extend_mem (fun _ ↦ x) (Set.mem_singleton y),
      hX.extend_mem (fun _ ↦ y) (Set.mem_singleton x)]

variable {P : ObjectProperty (Variety.ModelCat.{0, 0, w} semigroupVariety)}
variable (hP : ∀ A : Variety.ModelCat.{0, 0, w} semigroupVariety,
  P A → IsFinGenFree semigroupVariety A)
variable {A₀ : P.FullSubcategory}

/-- In any subcategory of `SEM` containing `(A₀, x₀)`, `Φ.inverse.obj A₀ ≅ A₀`, every component of
`freeMainFunc hP hA₀ Φ` is bijective, and `freeMainImageTerm hP hA₀ Φ = x₀` (`k = 1`). -/
theorem semigroup_freeMainFunc_bijective {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis semigroupVariety A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Nonempty (Φ.inverse.obj A₀ ≅ A₀) ∧
      (∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A)) ∧
      freeMainImageTerm hP hA₀ Φ = x₀ := by
  let e₀ := freeSemigroupPUnitEquivOfMonogenic hA₀
  let m : ℕ := (e₀.symm (freeMainImageTerm hP hA₀ Φ)).length - 1
  have ht_eq : freeMainImageTerm hP hA₀ Φ = sgPow x₀ m := by
    have hz := freeSemigroup_punit_eq_spow (e₀.symm (freeMainImageTerm hP hA₀ Φ))
    have hap := congrArg e₀ hz
    rw [e₀.apply_symm_apply, freeSemigroupPUnitEquivOfMonogenic_spow,
      freeSemigroupPUnitEquivOfMonogenic_of] at hap
    exact hap
  let B := Φ.inverse.obj A₀
  let isoB : (Φ.functor.obj B).obj ≅ A₀.obj :=
    P.ι.mapIso (eqToIso (Functor.congr_obj Φ.counit_eq A₀))
  have hB_range : ∀ b : (Φ.functor.obj B).obj,
      b ∈ Set.range (freeMainFunc hP hA₀ Φ B) ↔
        ∃ u : (Φ.functor.obj B).obj, sgPow u m = b := by
    intro b
    rw [range_freeMainFunc_eq_image_term hP hA₀ Φ B]
    refine exists_congr fun u ↦ ?_
    let αu : A₀.obj ⟶ (Φ.functor.obj B).obj :=
      (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) u).hom
    have hsp : αu.hom (sgPow x₀ m) = sgPow u m := by
      rw [sgPow_map]
      have hx0 : αu.hom x₀ = u :=
        alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic hA₀) u
      rw [hx0]
    rw [ht_eq, hsp]
  obtain ⟨Y, _, ⟨y₀, hy₀⟩, hY⟩ := starAlg_isFinGenFree hP hA₀ Φ B
  let z₀ : (Φ.functor.obj B).obj := isoB.inv.hom x₀
  let z_k : (Φ.functor.obj B).obj := isoB.inv.hom (sgPow x₀ m)
  have hz_k_mem : z_k ∈ Set.range (freeMainFunc hP hA₀ Φ B) := by
    rw [hB_range]
    exact ⟨z₀, (sgPow_map isoB.inv.hom x₀ m).symm⟩
  let y_k : starAlg hP hA₀ Φ B := ⟨z_k, hz_k_mem⟩
  have hY_singleton : ∀ y ∈ Y, y = y_k := by
    intro y hy
    let γ : starAlg hP hA₀ Φ B ⟶ starAlg hP hA₀ Φ B := hY.extend (fun _ ↦ y_k)
    let γtilde : Φ.functor.obj B ⟶ Φ.functor.obj B := extendFromStar hP hA₀ Φ γ
    have hγtilde : γtilde.hom.hom y.1 = z_k := by
      have hspec := restrictToStar_extendFromStar hP hA₀ Φ γ
      have hap := restrictToStar_apply hP hA₀ Φ γtilde y
      rw [hspec] at hap; rw [← hap, hY.extend_mem (fun _ ↦ y_k) hy]
    have hy_mem : y.1 ∈ Set.range (freeMainFunc hP hA₀ Φ B) := y.2
    rw [hB_range] at hy_mem
    rcases hy_mem with ⟨u, hu⟩
    let u₀ : FreeSemigroup PUnit := e₀.symm (isoB.hom.hom u)
    let y₀_fs : FreeSemigroup PUnit := e₀.symm (isoB.hom.hom y.1)
    let f_fs : FreeSemigroup PUnit →ₙ* FreeSemigroup PUnit :=
      { toFun := fun w ↦ e₀.symm (isoB.hom.hom (γtilde.hom.hom (isoB.inv.hom (e₀ w))))
        map_mul' := fun a b ↦ by
          rw [freeSemigroupPUnitEquivOfMonogenic_mul, map_sgMul, map_sgMul, map_sgMul,
            freeSemigroupPUnitEquivOfMonogenic_symm_sgMul] }
    have hlen_y : y₀_fs.length = (m + 1) * u₀.length := by
      have hhom : isoB.hom.hom y.1 = sgPow (isoB.hom.hom u) m := by rw [← hu, sgPow_map]
      have hspow : y₀_fs = spow u₀ m := by
        dsimp only [y₀_fs, u₀]; rw [hhom, freeSemigroupPUnitEquivOfMonogenic_symm_sgPow]
      conv_lhs =>
        rw [hspow, freeSemigroup_punit_eq_spow u₀, spow_spow, length_freeSemigroup_spow]
      have hlenu : 1 ≤ u₀.length := Nat.succ_le_of_lt (Nat.succ_pos _)
      have h1 : 1 ≤ u₀.length * (m + 1) := Nat.mul_pos hlenu (Nat.succ_pos _)
      rw [Nat.sub_add_cancel hlenu, Nat.sub_add_cancel h1, Nat.mul_comm]
    have hlen_fy : (f_fs y₀_fs).length = m + 1 := by
      have hinj : isoB.inv.hom (e₀ y₀_fs) = y.1 := by
        dsimp only [y₀_fs]; rw [e₀.apply_symm_apply]
        exact Quasivariety.ModelCat.congr_hom isoB.hom_inv_id y.1
      have hx0_symm : (freeSemigroupPUnitEquivOfMonogenic hA₀).symm x₀ =
          FreeSemigroup.of PUnit.unit := by
        rw [← e₀.symm_apply_apply (FreeSemigroup.of PUnit.unit),
          freeSemigroupPUnitEquivOfMonogenic_of]
      have hfx : f_fs y₀_fs = spow (FreeSemigroup.of PUnit.unit) m := by
        change e₀.symm (isoB.hom.hom (γtilde.hom.hom (isoB.inv.hom (e₀ y₀_fs)))) =
          spow (FreeSemigroup.of PUnit.unit) m
        rw [hinj, hγtilde]
        have hcomp : isoB.hom.hom z_k = sgPow x₀ m :=
          Quasivariety.ModelCat.congr_hom isoB.inv_hom_id (sgPow x₀ m)
        rw [hcomp, freeSemigroupPUnitEquivOfMonogenic_symm_sgPow, hx0_symm]
      rw [hfx, length_freeSemigroup_spow]
    have hge := length_end_freeSemigroup_ge f_fs y₀_fs
    rw [hlen_fy, hlen_y] at hge
    have hu_pos : 1 ≤ u₀.length := Nat.succ_le_of_lt (Nat.succ_pos _)
    have hge' : (m + 1) * u₀.length ≤ (m + 1) * 1 := by simpa [Nat.mul_one] using hge
    have hu1 : u₀.length = 1 := by
      have hle := Nat.le_of_mul_le_mul_left hge' (Nat.succ_pos m); omega
    have hu_eq : u₀ = FreeSemigroup.of PUnit.unit := by
      have h := freeSemigroup_punit_eq_spow u₀; rw [hu1] at h; exact h
    have hy_eq : isoB.hom.hom y.1 = sgPow x₀ m := by
      have h2 : isoB.hom.hom u = x₀ := by
        have h' := congrArg e₀ hu_eq
        dsimp only [u₀] at h'
        rwa [e₀.apply_symm_apply, freeSemigroupPUnitEquivOfMonogenic_of] at h'
      have hhom : isoB.hom.hom y.1 = sgPow (isoB.hom.hom u) m := by rw [← hu, sgPow_map]
      rw [hhom, h2]
    apply Subtype.ext
    change y.1 = isoB.inv.hom (sgPow x₀ m)
    rw [← hy_eq]
    exact (Quasivariety.ModelCat.congr_hom isoB.hom_inv_id y.1).symm
  have hYeq : Y = {y_k} := by
    ext y; refine ⟨fun hy ↦ hY_singleton y hy, fun hy ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hy, ← hY_singleton y₀ hy₀]; exact hy₀
  obtain ⟨isoBstarA0⟩ := exists_iso_singleton_basis hY y_k hYeq hA₀ x₀ rfl
  have hisoB : Nonempty (Φ.inverse.obj A₀ ≅ A₀) :=
    ⟨P.isoMk ((starAlgIso hP hA₀ Φ B) ≪≫ isoBstarA0)⟩
  have hbij : ∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A) :=
    freeMainFunc_bijective_of_iso hP hA₀ Φ hisoB
  have hsurjB : Function.Surjective (freeMainFunc hP hA₀ Φ B) := (hbij B).2
  have hz₀_mem : z₀ ∈ Set.range (freeMainFunc hP hA₀ Φ B) := hsurjB z₀
  rw [hB_range] at hz₀_mem
  rcases hz₀_mem with ⟨u, hu⟩
  let u₀ : FreeSemigroup PUnit := e₀.symm (isoB.hom.hom u)
  have hz₀_spow : FreeSemigroup.of PUnit.unit = spow u₀ m := by
    have h1 : isoB.hom.hom z₀ = sgPow (isoB.hom.hom u) m := by rw [← hu, sgPow_map]
    have h2 : isoB.hom.hom z₀ = x₀ := Quasivariety.ModelCat.congr_hom isoB.inv_hom_id x₀
    rw [h2] at h1
    have h3 := congrArg e₀.symm h1
    rw [freeSemigroupPUnitEquivOfMonogenic_symm_sgPow] at h3
    change e₀.symm x₀ = spow u₀ m at h3
    rw [← freeSemigroupPUnitEquivOfMonogenic_of hA₀, e₀.symm_apply_apply] at h3; exact h3
  have hm0 : m = 0 := by
    have hlen := congrArg FreeSemigroup.length hz₀_spow
    rw [FreeSemigroup.length_of, freeSemigroup_punit_eq_spow u₀, spow_spow,
      length_freeSemigroup_spow] at hlen
    cases hm_eq : m with
    | zero => rfl
    | succ k =>
      rw [hm_eq] at hlen
      have hlenu : 1 ≤ u₀.length := Nat.succ_le_of_lt (Nat.succ_pos _)
      have h1 : 1 ≤ u₀.length * (k + 2) := Nat.mul_pos hlenu (Nat.succ_pos _)
      rw [Nat.sub_add_cancel hlenu, Nat.sub_add_cancel h1] at hlen
      have hmul1 : u₀.length * (k + 2) = 1 := hlen.symm
      have hge2 : 2 ≤ u₀.length * (k + 2) :=
        calc 2 ≤ k + 2 := by omega
          _ = 1 * (k + 2) := (Nat.one_mul _).symm
          _ ≤ u₀.length * (k + 2) := Nat.mul_le_mul_right (k + 2) hlenu
      omega
  rw [ht_eq, hm0, sgPow_zero]
  exact ⟨hisoB, hbij, rfl⟩

/-- When `s_A^Φ` is bijective and `X'` is a free basis of `Φ(A)`, every finite nonempty free basis
`Y` of `A*` maps under `Subtype.val` identically onto `X'`. -/
theorem semigroup_starBasis_image_eq {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis semigroupVariety A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory)
    (A : P.FullSubcategory) (hbijA : Function.Bijective (freeMainFunc hP hA₀ Φ A))
    {X' : Set (Φ.functor.obj A).obj} (hX' : IsFreeBasis semigroupVariety (Φ.functor.obj A).obj X')
    {Y : Set (starAlg hP hA₀ Φ A)} (hY : IsFreeBasis semigroupVariety (starAlg hP hA₀ Φ A) Y) :
    Subtype.val '' Y = X' := by
  classical
  let eF := freeSemigroupEquivOfBasis hX'
  have hsub : Subtype.val '' Y ⊆ X' := by
    rintro _ ⟨y, hy, rfl⟩
    let x₁ : (Φ.functor.obj A).obj := (eF.symm y.1).head.1
    have hx₁ : x₁ ∈ X' := (eF.symm y.1).head.2
    let y₁ : starAlg hP hA₀ Φ A := ⟨x₁, hbijA.2 x₁⟩
    let γ : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ A := hY.extend (fun _ ↦ y₁)
    let γtilde : Φ.functor.obj A ⟶ Φ.functor.obj A := extendFromStar hP hA₀ Φ γ
    have hγtilde : γtilde.hom.hom y.1 = x₁ := by
      have hspec := restrictToStar_extendFromStar hP hA₀ Φ γ
      have hap := restrictToStar_apply hP hA₀ Φ γtilde y
      rw [hspec] at hap; rw [← hap, hY.extend_mem (fun _ ↦ y₁) hy]
    let f_fs : FreeSemigroup X' →ₙ* FreeSemigroup X' :=
      endToFreeSemigroup eF (freeSemigroupEquivOfBasis_mul hX')
        (freeSemigroupEquivOfBasis_symm_sgMul hX') γtilde.hom.hom
    have hge := length_end_freeSemigroup_ge f_fs (eF.symm y.1)
    have hf1 : (f_fs (eF.symm y.1)).length = 1 := by
      have h : f_fs (eF.symm y.1) = FreeSemigroup.of ⟨x₁, hx₁⟩ := by
        change eF.symm (γtilde.hom.hom (eF (eF.symm y.1))) = FreeSemigroup.of ⟨x₁, hx₁⟩
        rw [eF.apply_symm_apply, hγtilde]
        exact freeSemigroupEquivOfBasis_symm_of hX' ⟨x₁, hx₁⟩
      rw [h, FreeSemigroup.length_of]
    have hlen1 : (eF.symm y.1).length = 1 := by
      have hpos : 1 ≤ (eF.symm y.1).length := Nat.succ_le_of_lt (Nat.succ_pos _)
      omega
    obtain ⟨⟨x, hx⟩, hof⟩ := (freeSemigroup_length_eq_one_iff (eF.symm y.1)).mp hlen1
    have hval := congrArg eF hof
    rw [eF.apply_symm_apply, freeSemigroupEquivOfBasis_of] at hval
    rwa [hval]
  refine Set.Subset.antisymm hsub fun x hx ↦ ?_
  by_contra hnot
  let xStar : starAlg hP hA₀ Φ A := ⟨x, hbijA.2 x⟩
  let μ : Φ.functor.obj A ⟶ Φ.functor.obj A :=
    ObjectProperty.homMk (hX'.extend fun z ↦ if z.1 = x then sgMul x x else z.1)
  let ν : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ A := restrictToStar hP hA₀ Φ μ
  have hν_eq : ν = 𝟙 (starAlg hP hA₀ Φ A) := hY.hom_ext fun y hy ↦ by
    apply Subtype.ext
    change ((restrictToStar hP hA₀ Φ μ).hom y).1 = y.1
    rw [restrictToStar_apply]
    have hyX : y.1 ∈ X' := hsub ⟨y, hy, rfl⟩
    have hne : y.1 ≠ x := fun heq ↦ hnot ⟨y, hy, heq⟩
    change (hX'.extend fun z ↦ if z.1 = x then sgMul x x else z.1).hom y.1 = y.1
    rw [hX'.extend_mem _ hyX]
    simp [hne]
  have hfix : μ.hom.hom x = x := by
    have h1 := restrictToStar_apply hP hA₀ Φ μ xStar
    change (ν.hom xStar).1 = μ.hom.hom x at h1
    rw [hν_eq] at h1
    exact h1.symm
  have hmul : sgMul x x = x := by
    have h2 : μ.hom.hom x = sgMul x x := by
      change (hX'.extend fun z ↦ if z.1 = x then sgMul x x else z.1).hom x = sgMul x x
      rw [hX'.extend_mem _ hx]
      simp
    exact h2.symm.trans hfix
  have hlen := congrArg (fun z : (Φ.functor.obj A).obj ↦ (eF.symm z).length) hmul
  have hlhs : (eF.symm (sgMul x x)).length = 2 := by
    have h1 : eF.symm x = FreeSemigroup.of ⟨x, hx⟩ :=
      freeSemigroupEquivOfBasis_symm_of hX' ⟨x, hx⟩
    rw [freeSemigroupEquivOfBasis_symm_sgMul, FreeSemigroup.length_mul, h1, FreeSemigroup.length_of]
  have hrhs : (eF.symm x).length = 1 := by
    rw [freeSemigroupEquivOfBasis_symm_of hX' ⟨x, hx⟩, FreeSemigroup.length_of]
  omega

private theorem eq_spow_of_forall_mem_fsToList {α : Type*} (g : α) (z : FreeSemigroup α)
    (hz : ∀ x ∈ fsToList z, x = g) : ∃ n : ℕ, z = spow (FreeSemigroup.of g) n := by
  induction z using FreeSemigroup.recOnMul with
  | ih1 x =>
    have hxg : x = g := hz x (by simp)
    rw [hxg]; exact ⟨0, rfl⟩
  | ih2 x y _ hy =>
    have hxg : x = g := hz x (by simp)
    obtain ⟨n, hn⟩ := hy fun a ha ↦ hz a (by simp [ha])
    refine ⟨n + 1, ?_⟩
    have hadd := spow_add (FreeSemigroup.of g) 0 n
    rw [spow_zero, Nat.zero_add, ← hn] at hadd
    rw [hxg]; exact hadd.symm

/-- For any full subcategory `C = P.FullSubcategory` of `SEM` containing a monogenic free
semigroup `(A₀, x₀)` and at least one free semigroup `F` of rank `≥ 2`, every automorphism
`Φ : IsoCat C C` either is inner (with `freeMainFunc hP hA₀ Φ` giving natural semigroup
isomorphisms) or makes every `freeMainFunc hP hA₀ Φ A` a natural semigroup anti-isomorphism. -/
theorem semigroup_automorphism_inner_or_antiIso {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis semigroupVariety A₀.obj {x₀})
    (hRank2 : ∃ (F : P.FullSubcategory) (X : Set F.obj),
      X.Finite ∧ IsFreeBasis semigroupVariety F.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂)
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    (IsInner Φ ∧
      ∀ A : P.FullSubcategory,
        Function.Bijective (freeMainFunc hP hA₀ Φ A) ∧
        (∀ a b : A.obj, freeMainFunc hP hA₀ Φ A (sgMul a b) =
          sgMul (freeMainFunc hP hA₀ Φ A a) (freeMainFunc hP hA₀ Φ A b)) ∧
        ∀ ⦃B : P.FullSubcategory⦄ (μ : A ⟶ B) (a : A.obj),
          (Φ.functor.map μ).hom.hom (freeMainFunc hP hA₀ Φ A a) =
            freeMainFunc hP hA₀ Φ B (μ.hom.hom a)) ∨
    (∀ A : P.FullSubcategory,
      Function.Bijective (freeMainFunc hP hA₀ Φ A) ∧
      (∀ a b : A.obj, freeMainFunc hP hA₀ Φ A (sgMul a b) =
        sgMul (freeMainFunc hP hA₀ Φ A b) (freeMainFunc hP hA₀ Φ A a)) ∧
      ∀ ⦃B : P.FullSubcategory⦄ (μ : A ⟶ B) (a : A.obj),
        (Φ.functor.map μ).hom.hom (freeMainFunc hP hA₀ Φ A a) =
          freeMainFunc hP hA₀ Φ B (μ.hom.hom a)) := by
  classical
  obtain ⟨_, hbij, _⟩ := semigroup_freeMainFunc_bijective hP hA₀ Φ
  have hsurj : ∀ (B : P.FullSubcategory) (b : (Φ.functor.obj B).obj),
      b ∈ Set.range (freeMainFunc hP hA₀ Φ B) := fun B b ↦ (hbij B).2 b
  rcases hRank2 with ⟨F, X, _, hX, y₁, hy₁, y₂, hy₂, hy12⟩
  let A := Φ.inverse.obj F
  let isoF : F ≅ Φ.functor.obj A := eqToIso (Functor.congr_obj Φ.counit_eq F).symm
  let isoFObj : F.obj ≅ (Φ.functor.obj A).obj := P.ι.mapIso isoF
  let X' : Set (Φ.functor.obj A).obj := isoFObj.hom.hom '' X
  have hX' : IsFreeBasis semigroupVariety (Φ.functor.obj A).obj X' := hX.of_iso isoFObj
  let e₁ : (Φ.functor.obj A).obj := isoFObj.hom.hom y₁
  let e₂ : (Φ.functor.obj A).obj := isoFObj.hom.hom y₂
  have he₁ : e₁ ∈ X' := ⟨y₁, hy₁, rfl⟩
  have he₂ : e₂ ∈ X' := ⟨y₂, hy₂, rfl⟩
  have he12 : e₁ ≠ e₂ := fun heq ↦ hy12 <| by
    have h1 := Quasivariety.ModelCat.congr_hom isoFObj.hom_inv_id y₁
    have h2 := Quasivariety.ModelCat.congr_hom isoFObj.hom_inv_id y₂
    exact h1.symm.trans ((congrArg isoFObj.inv.hom heq).trans h2)
  obtain ⟨Y, _, _, hY⟩ := starAlg_isFinGenFree hP hA₀ Φ A
  have hYimg : Subtype.val '' Y = X' :=
    semigroup_starBasis_image_eq hP hA₀ Φ A (hbij A) hX' hY
  let eF := freeSemigroupEquivOfBasis hX'
  let w : (Φ.functor.obj A).obj :=
    (sgMul (M := starAlg hP hA₀ Φ A) ⟨e₁, hsurj A e₁⟩ ⟨e₂, hsurj A e₂⟩).1
  let w₀ : FreeSemigroup X' := eF.symm w
  let g₁ : X' := ⟨e₁, he₁⟩
  let g₂ : X' := ⟨e₂, he₂⟩
  have hg12 : g₁ ≠ g₂ := fun h ↦ he12 (congrArg Subtype.val h)
  have hw_only : ∀ x ∈ fsToList w₀, x = g₁ ∨ x = g₂ := by
    let π : Φ.functor.obj A ⟶ Φ.functor.obj A :=
      ObjectProperty.homMk (hX'.extend fun z ↦ if z.1 = e₁ then e₁ else if z.1 = e₂ then e₂ else e₁)
    let πStar : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ A := restrictToStar hP hA₀ Φ π
    have hπ1 : π.hom.hom e₁ = e₁ := by
      change (hX'.extend _).hom e₁ = e₁
      rw [hX'.extend_mem _ he₁]
      simp
    have hπ2 : π.hom.hom e₂ = e₂ := by
      change (hX'.extend _).hom e₂ = e₂
      rw [hX'.extend_mem _ he₂]
      simp [he12.symm]
    have hπ_w : π.hom.hom w = w := by
      have h1 := restrictToStar_apply hP hA₀ Φ π
        (sgMul (M := starAlg hP hA₀ Φ A) ⟨e₁, hsurj A e₁⟩ ⟨e₂, hsurj A e₂⟩)
      have h2 := map_sgMul πStar.hom ⟨e₁, hsurj A e₁⟩ ⟨e₂, hsurj A e₂⟩
      have hps1 : πStar.hom ⟨e₁, hsurj A e₁⟩ = ⟨e₁, hsurj A e₁⟩ :=
        Subtype.ext ((restrictToStar_apply hP hA₀ Φ π ⟨e₁, hsurj A e₁⟩).trans hπ1)
      have hps2 : πStar.hom ⟨e₂, hsurj A e₂⟩ = ⟨e₂, hsurj A e₂⟩ :=
        Subtype.ext ((restrictToStar_apply hP hA₀ Φ π ⟨e₂, hsurj A e₂⟩).trans hπ2)
      rw [h2, hps1, hps2] at h1
      exact h1.symm
    let π_fs := endToFreeSemigroup eF (freeSemigroupEquivOfBasis_mul hX')
      (freeSemigroupEquivOfBasis_symm_sgMul hX') π.hom.hom
    have hπ_fs_w₀ : π_fs w₀ = w₀ := by
      change eF.symm (π.hom.hom (eF (eF.symm w))) = eF.symm w
      rw [eF.apply_symm_apply, hπ_w]
    have hfa_mem : ∀ a : X', π_fs (FreeSemigroup.of a) = FreeSemigroup.of g₁ ∨
        π_fs (FreeSemigroup.of a) = FreeSemigroup.of g₂ := by
      intro a
      change (freeSemigroupEquivOfBasis hX').symm
          (π.hom.hom (freeSemigroupEquivOfBasis hX' (FreeSemigroup.of a))) = _ ∨
        (freeSemigroupEquivOfBasis hX').symm
          (π.hom.hom (freeSemigroupEquivOfBasis hX' (FreeSemigroup.of a))) = _
      have ha_eq : π.hom.hom a.1 = if a.1 = e₁ then e₁ else if a.1 = e₂ then e₂ else e₁ :=
        hX'.extend_mem _ a.2
      rw [freeSemigroupEquivOfBasis_of, ha_eq]
      split_ifs
      · exact Or.inl (freeSemigroupEquivOfBasis_symm_of hX' g₁)
      · exact Or.inr (freeSemigroupEquivOfBasis_symm_of hX' g₂)
      · exact Or.inl (freeSemigroupEquivOfBasis_symm_of hX' g₁)
    have hall : ∀ z : FreeSemigroup X', ∀ x ∈ fsToList (π_fs z), x = g₁ ∨ x = g₂ := by
      intro z
      induction z using FreeSemigroup.recOnMul with
      | ih1 a =>
        intro x hx
        rcases hfa_mem a with h | h <;> rw [h, fsToList_of, List.mem_singleton] at hx <;> simp [hx]
      | ih2 a b _ hb =>
        intro x hx
        rw [map_mul, fsToList_mul, List.mem_append] at hx
        rcases hx with hL | hR
        · rcases hfa_mem a with h | h <;> rw [h, fsToList_of, List.mem_singleton] at hL <;>
            simp [hL]
        · exact hb x hR
    intro x hx; rw [← hπ_fs_w₀] at hx; exact hall w₀ x hx
  have hθ : ∀ ⦃B : P.FullSubcategory⦄ (u v : (Φ.functor.obj B).obj),
      (sgMul (M := starAlg hP hA₀ Φ B) ⟨u, hsurj B u⟩ ⟨v, hsurj B v⟩).1 =
        (hX'.extend fun z ↦ if z.1 = e₁ then u else if z.1 = e₂ then v else u).hom w := by
    intro B u v
    let θ : Φ.functor.obj A ⟶ Φ.functor.obj B :=
      ObjectProperty.homMk (hX'.extend fun z ↦ if z.1 = e₁ then u else if z.1 = e₂ then v else u)
    let θStar : starAlg hP hA₀ Φ A ⟶ starAlg hP hA₀ Φ B := restrictToStar hP hA₀ Φ θ
    have h1 := restrictToStar_apply hP hA₀ Φ θ
      (sgMul (M := starAlg hP hA₀ Φ A) ⟨e₁, hsurj A e₁⟩ ⟨e₂, hsurj A e₂⟩)
    have h2 := map_sgMul θStar.hom ⟨e₁, hsurj A e₁⟩ ⟨e₂, hsurj A e₂⟩
    have hθ1 : θStar.hom ⟨e₁, hsurj A e₁⟩ = ⟨u, hsurj B u⟩ := by
      apply Subtype.ext
      have hres := restrictToStar_apply hP hA₀ Φ θ ⟨e₁, hsurj A e₁⟩
      refine hres.trans ?_; change (hX'.extend _).hom e₁ = u
      rw [hX'.extend_mem _ he₁]; simp
    have hθ2 : θStar.hom ⟨e₂, hsurj A e₂⟩ = ⟨v, hsurj B v⟩ := by
      apply Subtype.ext
      have hres := restrictToStar_apply hP hA₀ Φ θ ⟨e₂, hsurj A e₂⟩
      refine hres.trans ?_; change (hX'.extend _).hom e₂ = v
      rw [hX'.extend_mem _ he₂]; simp [he12.symm]
    rw [h2, hθ1, hθ2] at h1; exact h1
  let d₁ := listCount g₁ (fsToList w₀)
  let d₂ := listCount g₂ (fsToList w₀)
  have hlen_prod : ∀ a b : (Φ.functor.obj A).obj,
      (eF.symm (sgMul (M := starAlg hP hA₀ Φ A)
        ⟨a, hsurj A a⟩ ⟨b, hsurj A b⟩).1).length =
        d₁ * (eF.symm a).length + d₂ * (eF.symm b).length := by
    intro a b
    let θ_hom := hX'.extend (B := (Φ.functor.obj A).obj)
      (fun z ↦ if z.1 = e₁ then a else if z.1 = e₂ then b else a)
    let f_fs := endToFreeSemigroup eF (freeSemigroupEquivOfBasis_mul hX')
      (freeSemigroupEquivOfBasis_symm_sgMul hX') θ_hom.hom
    have h1 : eF.symm (sgMul (M := starAlg hP hA₀ Φ A)
        ⟨a, hsurj A a⟩ ⟨b, hsurj A b⟩).1 = f_fs w₀ := by
      change (freeSemigroupEquivOfBasis hX').symm (sgMul (M := starAlg hP hA₀ Φ A)
          ⟨a, hsurj A a⟩ ⟨b, hsurj A b⟩).1 =
        (freeSemigroupEquivOfBasis hX').symm (θ_hom.hom (freeSemigroupEquivOfBasis hX'
          ((freeSemigroupEquivOfBasis hX').symm w)))
      rw [(freeSemigroupEquivOfBasis hX').apply_symm_apply, hθ a b]
    rw [h1, length_map_of_mem_two hg12 f_fs w₀ hw_only]
    have hf1 : f_fs (FreeSemigroup.of g₁) = eF.symm a := by
      change (freeSemigroupEquivOfBasis hX').symm
          (θ_hom.hom (freeSemigroupEquivOfBasis hX' (FreeSemigroup.of g₁))) =
        (freeSemigroupEquivOfBasis hX').symm a
      rw [freeSemigroupEquivOfBasis_of, hX'.extend_mem _ he₁]; simp
    have hf2 : f_fs (FreeSemigroup.of g₂) = eF.symm b := by
      change (freeSemigroupEquivOfBasis hX').symm
          (θ_hom.hom (freeSemigroupEquivOfBasis hX' (FreeSemigroup.of g₂))) =
        (freeSemigroupEquivOfBasis hX').symm b
      rw [freeSemigroupEquivOfBasis_of, hX'.extend_mem _ he₂]; simp [he12.symm]
    rw [hf1, hf2]
  have hd₁ : 1 ≤ d₁ := by
    by_contra h0; have hd10 : d₁ = 0 := by omega
    have hw_g2 : ∀ x ∈ fsToList w₀, x = g₂ := fun x hx ↦ by
      rcases hw_only x hx with rfl | rfl
      · exfalso; have hc := listCount_pos_iff.mpr hx; omega
      · rfl
    obtain ⟨n, hn⟩ := eq_spow_of_forall_mem_fsToList g₂ w₀ hw_g2
    have hspow_right : ∀ a b : (Φ.functor.obj A).obj,
        (sgMul (M := starAlg hP hA₀ Φ A) ⟨a, hsurj A a⟩ ⟨b, hsurj A b⟩).1 =
          sgPow b n := by
      intro a b; rw [hθ a b]
      let θ_hom := hX'.extend (B := (Φ.functor.obj A).obj)
        (fun z ↦ if z.1 = e₁ then a else if z.1 = e₂ then b else a)
      have hw_sp : w = sgPow e₂ n := by
        have h1 := congrArg eF hn; dsimp only [eF] at h1
        rw [(freeSemigroupEquivOfBasis hX').apply_symm_apply,
          freeSemigroupEquivOfBasis_spow, freeSemigroupEquivOfBasis_of] at h1
        exact h1
      rw [hw_sp, sgPow_map]
      have hθ2 : θ_hom.hom e₂ = b := by rw [hX'.extend_mem _ he₂]; simp [he12.symm]
      rw [hθ2]
    have hsingle : ∀ z : FreeSemigroup Y,
        ∃ x : X', ∀ a ∈ fsToList (eF.symm ((freeSemigroupEquivOfBasis hY z).1)), a = x := by
      intro z
      induction z using FreeSemigroup.recOnMul with
      | ih1 y =>
        have hyX : y.1.1 ∈ X' := hYimg ▸ ⟨y.1, y.2, rfl⟩
        refine ⟨⟨y.1.1, hyX⟩, fun a ha ↦ ?_⟩
        rw [freeSemigroupEquivOfBasis_of, freeSemigroupEquivOfBasis_symm_of hX' ⟨y.1.1, hyX⟩,
          fsToList_of, List.mem_singleton] at ha
        exact ha
      | ih2 y rest _ hrest =>
        rcases hrest with ⟨x, hx⟩; refine ⟨x, fun a ha ↦ ?_⟩
        have hmul : (freeSemigroupEquivOfBasis hY (FreeSemigroup.of y * rest)).1 =
            sgPow (freeSemigroupEquivOfBasis hY rest).1 n := by
          rw [freeSemigroupEquivOfBasis_mul, freeSemigroupEquivOfBasis_of]; exact hspow_right _ _
        rw [hmul, freeSemigroupEquivOfBasis_symm_sgPow] at ha
        have hsp_mem : ∀ k : ℕ, ∀ c ∈
            fsToList (spow (eF.symm (freeSemigroupEquivOfBasis hY rest).1) k), c = x := by
          intro k
          induction k with
          | zero => exact hx
          | succ k ihk =>
            intro c hc; rw [spow_succ, fsToList_mul, List.mem_append] at hc
            exact hc.elim (ihk c) (hx c)
        exact hsp_mem n a ha
    let prod12 : starAlg hP hA₀ Φ A := ⟨sgMul e₁ e₂, hsurj A (sgMul e₁ e₂)⟩
    obtain ⟨z, hz⟩ := (freeSemigroupEquivOfBasis hY).surjective prod12
    obtain ⟨x, hx⟩ := hsingle z
    have hval : (freeSemigroupEquivOfBasis hY z).1 = sgMul e₁ e₂ := congrArg Subtype.val hz
    rw [hval] at hx
    have hfs : eF.symm (sgMul e₁ e₂) = FreeSemigroup.of g₁ * FreeSemigroup.of g₂ := by
      rw [freeSemigroupEquivOfBasis_symm_sgMul, freeSemigroupEquivOfBasis_symm_of hX' g₁,
        freeSemigroupEquivOfBasis_symm_of hX' g₂]
    rw [hfs, fsToList_mul, fsToList_of, fsToList_of] at hx
    exact hg12 ((hx g₁ (by simp)).trans (hx g₂ (by simp)).symm)
  have hd₂ : 1 ≤ d₂ := by
    by_contra h0
    have hd20 : d₂ = 0 := by omega
    have hw_g1 : ∀ x ∈ fsToList w₀, x = g₁ := fun x hx ↦ by
      rcases hw_only x hx with rfl | rfl
      · rfl
      · exfalso; have hc := listCount_pos_iff.mpr hx; omega
    obtain ⟨n, hn⟩ := eq_spow_of_forall_mem_fsToList g₁ w₀ hw_g1
    have hspow_left : ∀ a b : (Φ.functor.obj A).obj,
        (sgMul (M := starAlg hP hA₀ Φ A) ⟨a, hsurj A a⟩ ⟨b, hsurj A b⟩).1 =
          sgPow a n := by
      intro a b
      rw [hθ a b]
      let θ_hom := hX'.extend (B := (Φ.functor.obj A).obj)
        (fun z ↦ if z.1 = e₁ then a else if z.1 = e₂ then b else a)
      have hw_sp : w = sgPow e₁ n := by
        have h1 := congrArg eF hn
        dsimp only [eF] at h1
        rw [(freeSemigroupEquivOfBasis hX').apply_symm_apply,
          freeSemigroupEquivOfBasis_spow, freeSemigroupEquivOfBasis_of] at h1
        exact h1
      rw [hw_sp, sgPow_map]
      have hθ1 : θ_hom.hom e₁ = a := by rw [hX'.extend_mem _ he₁]; simp
      rw [hθ1]
    have hsingle : ∀ z : FreeSemigroup Y,
        ∃ x : X', ∀ a ∈ fsToList (eF.symm ((freeSemigroupEquivOfBasis hY z).1)), a = x := by
      intro z
      induction z using FreeSemigroup.recOnMul with
      | ih1 y =>
        have hyX : y.1.1 ∈ X' := hYimg ▸ ⟨y.1, y.2, rfl⟩
        refine ⟨⟨y.1.1, hyX⟩, fun a ha ↦ ?_⟩
        rw [freeSemigroupEquivOfBasis_of, freeSemigroupEquivOfBasis_symm_of hX' ⟨y.1.1, hyX⟩,
          fsToList_of, List.mem_singleton] at ha
        exact ha
      | ih2 y rest _ _ =>
        have hyX : y.1.1 ∈ X' := hYimg ▸ ⟨y.1, y.2, rfl⟩
        let gx : X' := ⟨y.1.1, hyX⟩
        refine ⟨gx, fun a ha ↦ ?_⟩
        have hmul : (freeSemigroupEquivOfBasis hY (FreeSemigroup.of y * rest)).1 =
            sgPow y.1.1 n := by
          rw [freeSemigroupEquivOfBasis_mul, freeSemigroupEquivOfBasis_of]
          exact hspow_left _ _
        rw [hmul, freeSemigroupEquivOfBasis_symm_sgPow,
          freeSemigroupEquivOfBasis_symm_of hX' gx] at ha
        have hsp_mem : ∀ k : ℕ, ∀ c ∈ fsToList (spow (FreeSemigroup.of gx) k), c = gx := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            intro c hc
            rw [spow_succ, fsToList_mul, List.mem_append] at hc
            exact hc.elim (ihk c) (by simp)
        exact hsp_mem n a ha
    let prod12 : starAlg hP hA₀ Φ A := ⟨sgMul e₁ e₂, hsurj A (sgMul e₁ e₂)⟩
    obtain ⟨z, hz⟩ := (freeSemigroupEquivOfBasis hY).surjective prod12
    obtain ⟨x, hx⟩ := hsingle z
    have hval : (freeSemigroupEquivOfBasis hY z).1 = sgMul e₁ e₂ := congrArg Subtype.val hz
    rw [hval] at hx
    have hfs : eF.symm (sgMul e₁ e₂) = FreeSemigroup.of g₁ * FreeSemigroup.of g₂ := by
      rw [freeSemigroupEquivOfBasis_symm_sgMul, freeSemigroupEquivOfBasis_symm_of hX' g₁,
        freeSemigroupEquivOfBasis_symm_of hX' g₂]
    rw [hfs, fsToList_mul, fsToList_of, fsToList_of] at hx
    exact hg12 ((hx g₁ (by simp)).trans (hx g₂ (by simp)).symm)
  have h12_mul : ∃ a b : starAlg hP hA₀ Φ A, sgMul e₁ e₂ = (sgMul a b).1 := by
    let prod12 : starAlg hP hA₀ Φ A := ⟨sgMul e₁ e₂, hsurj A (sgMul e₁ e₂)⟩
    have hnot : prod12 ∉ Y := by
      intro hmem
      have hx : sgMul e₁ e₂ ∈ X' := hYimg ▸ ⟨prod12, hmem, rfl⟩
      have hlen : (eF.symm (sgMul e₁ e₂)).length = 2 := by
        rw [freeSemigroupEquivOfBasis_symm_sgMul, freeSemigroupEquivOfBasis_symm_of hX' g₁,
          freeSemigroupEquivOfBasis_symm_of hX' g₂, FreeSemigroup.length_mul]
        rfl
      have hlen1 : (eF.symm (sgMul e₁ e₂)).length = 1 := by
        rw [freeSemigroupEquivOfBasis_symm_of hX' ⟨sgMul e₁ e₂, hx⟩, FreeSemigroup.length_of]
      omega
    rcases eq_mem_basis_or_sgMul_of_isFreeBasis hY prod12 with hmem | hmul
    · exact absurd hmem hnot
    · rcases hmul with ⟨a, b, hab⟩
      exact ⟨a, b, congrArg Subtype.val hab⟩
  rcases h12_mul with ⟨a, b, hab⟩
  have hlen_ab := hlen_prod a.1 b.1
  have hab' : sgMul (M := starAlg hP hA₀ Φ A) ⟨a.1, hsurj A a.1⟩ ⟨b.1, hsurj A b.1⟩ =
      sgMul a b := rfl
  rw [hab', ← hab] at hlen_ab
  have hlen12 : (eF.symm (sgMul e₁ e₂)).length = 2 := by
    rw [freeSemigroupEquivOfBasis_symm_sgMul, freeSemigroupEquivOfBasis_symm_of hX' g₁,
      freeSemigroupEquivOfBasis_symm_of hX' g₂, FreeSemigroup.length_mul]
    rfl
  rw [hlen12] at hlen_ab
  have hla : 1 ≤ (eF.symm a.1).length := Nat.succ_le_of_lt (Nat.succ_pos _)
  have hlb : 1 ≤ (eF.symm b.1).length := Nat.succ_le_of_lt (Nat.succ_pos _)
  have hmul1 : d₁ ≤ d₁ * (eF.symm a.1).length := Nat.le_mul_of_pos_right d₁ hla
  have hmul2 : d₂ ≤ d₂ * (eF.symm b.1).length := Nat.le_mul_of_pos_right d₂ hlb
  have hd12 : d₁ = 1 ∧ d₂ = 1 := ⟨by omega, by omega⟩
  have hwlen : w₀.length = 2 := by
    rw [← fsToList_length, list_length_eq_count_add g₁ g₂ hg12 _ hw_only]
    change d₁ + d₂ = 2
    omega
  have hw_cases : w₀ = FreeSemigroup.of g₁ * FreeSemigroup.of g₂ ∨
      w₀ = FreeSemigroup.of g₂ * FreeSemigroup.of g₁ := by
    rcases w₀ with ⟨hd, tl⟩
    cases tl with
    | nil =>
      have : ({ head := hd, tail := [] } : FreeSemigroup X').length = 1 := rfl
      omega
    | cons x₂ tl₂ =>
      cases tl₂ with
      | nil =>
        have hhd := hw_only hd (by simp [fsToList])
        have hx2 := hw_only x₂ (by simp [fsToList])
        rcases hhd with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exfalso
          have hc : d₂ = 0 := by
            change listCount g₂ [g₁, g₁] = 0
            rw [listCount_cons_ne hg12, listCount_cons_ne hg12, listCount_nil]
          omega
        · left; rfl
        · right; rfl
        · exfalso
          have hc : d₁ = 0 := by
            change listCount g₁ [g₂, g₂] = 0
            rw [listCount_cons_ne hg12.symm, listCount_cons_ne hg12.symm, listCount_nil]
          omega
      | cons x₃ tl₃ =>
        have : ({ head := hd, tail := x₂ :: x₃ :: tl₃ } : FreeSemigroup X').length ≥ 3 := by
          simp [FreeSemigroup.length]
        omega
  have hsab_star : ∀ (B : P.FullSubcategory) (a b : B.obj),
      freeMainFunc hP hA₀ Φ B (sgMul a b) =
        (sgMul (M := starAlg hP hA₀ Φ B) ⟨freeMainFunc hP hA₀ Φ B a, hsurj B _⟩
          ⟨freeMainFunc hP hA₀ Φ B b, hsurj B _⟩).1 := by
    intro B a b
    have hstar := congrArg Subtype.val (starStructure_funMap hP hA₀ Φ B SemigroupOp.mul ![a, b])
    have hfin : (fun i : Fin 2 ↦
        (⟨freeMainFunc hP hA₀ Φ B (![a, b] i), ![a, b] i, rfl⟩ : starAlg hP hA₀ Φ B)) =
        ![⟨freeMainFunc hP hA₀ Φ B a, hsurj B _⟩,
          ⟨freeMainFunc hP hA₀ Φ B b, hsurj B _⟩] := by
      ext i; fin_cases i <;> rfl
    have hsg : (sgMul (M := starAlg hP hA₀ Φ B) ⟨freeMainFunc hP hA₀ Φ B a, hsurj B _⟩
        ⟨freeMainFunc hP hA₀ Φ B b, hsurj B _⟩).1 =
        (@Structure.funMap semigroupLang (starAlg hP hA₀ Φ B) (starAlg hP hA₀ Φ B).str 2
          SemigroupOp.mul fun i : Fin 2 ↦
            ⟨freeMainFunc hP hA₀ Φ B (![a, b] i), ![a, b] i, rfl⟩).1 := by
      dsimp only [sgMul]
      rw [hfin]
      rfl
    exact (hsg.trans hstar).symm
  rcases hw_cases with hw_iso | hw_anti
  · left
    have hw_eq : w = sgMul e₁ e₂ := by
      have h1 := congrArg eF hw_iso
      dsimp only [eF] at h1
      rw [(freeSemigroupEquivOfBasis hX').apply_symm_apply, freeSemigroupEquivOfBasis_mul,
        freeSemigroupEquivOfBasis_of, freeSemigroupEquivOfBasis_of] at h1
      exact h1
    have hhom : ∀ B : P.FullSubcategory, ∀ a b : B.obj,
        freeMainFunc hP hA₀ Φ B (sgMul a b) =
          sgMul (freeMainFunc hP hA₀ Φ B a) (freeMainFunc hP hA₀ Φ B b) := by
      intro B a b
      have h1 := hθ (B := B) (freeMainFunc hP hA₀ Φ B a) (freeMainFunc hP hA₀ Φ B b)
      rw [hw_eq] at h1
      let hext := hX'.extend (B := (Φ.functor.obj B).obj)
        (fun z ↦ if z.1 = e₁ then freeMainFunc hP hA₀ Φ B a
          else if z.1 = e₂ then freeMainFunc hP hA₀ Φ B b else freeMainFunc hP hA₀ Φ B a)
      have hmap : hext.hom (sgMul e₁ e₂) =
          sgMul (freeMainFunc hP hA₀ Φ B a) (freeMainFunc hP hA₀ Φ B b) := by
        rw [map_sgMul, hX'.extend_mem _ he₁, hX'.extend_mem _ he₂]
        simp [he12.symm]
      exact (hsab_star B a b).trans (h1.trans hmap)
    have hinner : IsInner Φ := by
      let σ : ∀ B : P.FullSubcategory, B ≅ Φ.functor.obj B := fun B ↦
        P.isoMk (Quasivariety.ModelCat.isoOfEquiv
          { toEquiv := Equiv.ofBijective (freeMainFunc hP hA₀ Φ B) (hbij B)
            map_fun' := fun {_} f x ↦ by
              cases f
              have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
              have hfx : (Equiv.ofBijective (freeMainFunc hP hA₀ Φ B) (hbij B)) ∘ ![x 0, x 1] =
                  ![freeMainFunc hP hA₀ Φ B (x 0), freeMainFunc hP hA₀ Φ B (x 1)] :=
                funext fun i ↦ by fin_cases i <;> rfl
              change freeMainFunc hP hA₀ Φ B (@Structure.funMap semigroupLang B.obj _ 2
                  SemigroupOp.mul x) =
                @Structure.funMap semigroupLang (Φ.functor.obj B).obj _ 2 SemigroupOp.mul
                  (Equiv.ofBijective (freeMainFunc hP hA₀ Φ B) (hbij B) ∘ x)
              rw [hx, hfx]
              exact hhom B (x 0) (x 1)
            map_rel' := fun {_} r _ ↦ Empty.elim r })
      refine ⟨NatIso.ofComponents σ fun {B₁ B₂} μ ↦ ?_⟩
      apply ObjectProperty.hom_ext P
      apply Quasivariety.ModelCat.hom_ext
      intro b
      dsimp [σ]
      exact (freeMainFunc_map hP hA₀ Φ μ b).symm
    exact ⟨hinner, fun B ↦ ⟨hbij B, hhom B, fun _ μ a ↦ freeMainFunc_map hP hA₀ Φ μ a⟩⟩
  · right
    have hw_eq : w = sgMul e₂ e₁ := by
      have h1 := congrArg eF hw_anti
      dsimp only [eF] at h1
      rw [(freeSemigroupEquivOfBasis hX').apply_symm_apply, freeSemigroupEquivOfBasis_mul,
        freeSemigroupEquivOfBasis_of, freeSemigroupEquivOfBasis_of] at h1
      exact h1
    intro B
    refine ⟨hbij B, fun a b ↦ ?_, fun _ μ a ↦ freeMainFunc_map hP hA₀ Φ μ a⟩
    have h1 := hθ (B := B) (freeMainFunc hP hA₀ Φ B a) (freeMainFunc hP hA₀ Φ B b)
    rw [hw_eq] at h1
    let hext := hX'.extend (B := (Φ.functor.obj B).obj)
      (fun z ↦ if z.1 = e₁ then freeMainFunc hP hA₀ Φ B a
        else if z.1 = e₂ then freeMainFunc hP hA₀ Φ B b else freeMainFunc hP hA₀ Φ B a)
    have hmap : hext.hom (sgMul e₂ e₁) =
        sgMul (freeMainFunc hP hA₀ Φ B b) (freeMainFunc hP hA₀ Φ B a) := by
      rw [map_sgMul, hX'.extend_mem _ he₁, hX'.extend_mem _ he₂]
      simp [he12.symm]
    exact (hsab_star B a b).trans (h1.trans hmap)

end Example1

/-! ### Non-Vacuity Witnesses on `SEM` -/

section NonVacuity

/-- Full subcategory `SEM` of all positive-rank finitely generated free semigroups. -/
def semigroupTheta0 : ObjectProperty (Variety.ModelCat.{0, 0, 0} semigroupVariety) :=
  IsFinGenFree semigroupVariety

/-- Canonical monogenic object `A₀ = FreeSemigroup PUnit` in `semigroupTheta0.FullSubcategory`. -/
def semigroupTheta0Base : semigroupTheta0.FullSubcategory :=
  ⟨freeSemigroupObj PUnit, freeSemigroup_isFinGenFree PUnit⟩

/-- Canonical generator `x₀` of `semigroupTheta0Base`. -/
def semigroupTheta0BaseGen : semigroupTheta0Base.obj :=
  FreeSemigroup.of PUnit.unit

/-- `{semigroupTheta0BaseGen}` is a free basis of `semigroupTheta0Base.obj`. -/
theorem semigroupTheta0Base_isFreeBasis :
    IsFreeBasis semigroupVariety semigroupTheta0Base.obj {semigroupTheta0BaseGen} := by
  dsimp only [semigroupTheta0Base, semigroupTheta0BaseGen]
  convert freeSemigroup_isFreeBasis PUnit.{1} using 1
  ext z; exact ⟨fun hz ↦ ⟨PUnit.unit, hz.symm⟩, fun ⟨_, hy⟩ ↦ hy.symm⟩

/-- `semigroupTheta0` contains the rank-`2` free semigroup `FreeSemigroup Bool`. -/
theorem semigroupTheta0_hasRank2 :
    ∃ (F : semigroupTheta0.FullSubcategory) (X : Set F.obj),
      X.Finite ∧ IsFreeBasis semigroupVariety F.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂ :=
  ⟨⟨freeSemigroupObj Bool, freeSemigroup_isFinGenFree Bool⟩,
    Set.range FreeSemigroup.of, Set.finite_range _, freeSemigroup_isFreeBasis Bool,
    FreeSemigroup.of true, ⟨true, rfl⟩, FreeSemigroup.of false, ⟨false, rfl⟩,
    fun h ↦ Bool.noConfusion (congrArg FreeSemigroup.head h)⟩

/-- Word-reversal involution on `FreeSemigroup α` satisfying `rev(u * v) = rev(v) * rev(u)`. -/
def fsRev {α : Type*} (z : FreeSemigroup α) : FreeSemigroup α :=
  FreeSemigroup.recOnMul z FreeSemigroup.of fun x _ _ ih ↦ ih * FreeSemigroup.of x

@[simp] theorem fsRev_of {α : Type*} (a : α) :
    fsRev (FreeSemigroup.of a) = FreeSemigroup.of a := rfl

theorem fsRev_of_mul {α : Type*} (a : α) (y : FreeSemigroup α) :
    fsRev (FreeSemigroup.of a * y) = fsRev y * FreeSemigroup.of a := by
  rcases y with ⟨h, t⟩; rfl

theorem fsRev_mul {α : Type*} (x y : FreeSemigroup α) :
    fsRev (x * y) = fsRev y * fsRev x := by
  induction x using FreeSemigroup.recOnMul with
  | ih1 a => exact fsRev_of_mul a y
  | ih2 a b _ ihb => rw [mul_assoc, fsRev_of_mul, ihb, fsRev_of_mul, mul_assoc]

theorem fsRev_rev {α : Type*} (z : FreeSemigroup α) : fsRev (fsRev z) = z := by
  induction z using FreeSemigroup.recOnMul with
  | ih1 a => rfl
  | ih2 a b _ ihb => rw [fsRev_of_mul, fsRev_mul, fsRev_of, ihb]

/-- Chosen word-reversal anti-automorphism `A.obj → A.obj` for each `A : semigroupTheta0`. -/
noncomputable def theta0Rev (A : semigroupTheta0.FullSubcategory) : A.obj → A.obj :=
  let e := freeSemigroupEquivOfBasis A.property.choose_spec.2.2
  fun a ↦ e (fsRev (e.symm a))

/-- `theta0Rev A` is an involution. -/
theorem theta0Rev_invol (A : semigroupTheta0.FullSubcategory) (a : A.obj) :
    theta0Rev A (theta0Rev A a) = a := by
  let e := freeSemigroupEquivOfBasis A.property.choose_spec.2.2
  change e (fsRev (e.symm (e (fsRev (e.symm a))))) = a
  rw [e.symm_apply_apply, fsRev_rev, e.apply_symm_apply]

/-- `theta0Rev A` reverses multiplication `sgMul`. -/
theorem theta0Rev_sgMul (A : semigroupTheta0.FullSubcategory) (a b : A.obj) :
    theta0Rev A (sgMul a b) = sgMul (theta0Rev A b) (theta0Rev A a) := by
  let e := freeSemigroupEquivOfBasis A.property.choose_spec.2.2
  change e (fsRev (e.symm (sgMul a b))) = sgMul (e (fsRev (e.symm b))) (e (fsRev (e.symm a)))
  rw [freeSemigroupEquivOfBasis_symm_sgMul, fsRev_mul, freeSemigroupEquivOfBasis_mul]

/-- Conjugation by `theta0Rev` as an endofunctor of `SEM`. -/
noncomputable def theta0RevFunctor :
    semigroupTheta0.FullSubcategory ⥤ semigroupTheta0.FullSubcategory where
  obj := id
  map {A B} μ := ObjectProperty.homMk (homOfSgMul
    (fun a ↦ theta0Rev B (μ.hom.hom (theta0Rev A a)))
    fun a b ↦ by rw [theta0Rev_sgMul, map_sgMul, theta0Rev_sgMul])
  map_id A := ObjectProperty.hom_ext semigroupTheta0
    (Quasivariety.ModelCat.hom_ext fun a ↦ theta0Rev_invol A a)
  map_comp {A B C} f g := ObjectProperty.hom_ext semigroupTheta0
    (Quasivariety.ModelCat.hom_ext fun a ↦ by
      change theta0Rev C (g.hom.hom (f.hom.hom (theta0Rev A a))) =
        theta0Rev C (g.hom.hom (theta0Rev B (theta0Rev B (f.hom.hom (theta0Rev A a)))))
      rw [theta0Rev_invol])

theorem theta0RevFunctor_comp :
    theta0RevFunctor ⋙ theta0RevFunctor = 𝟭 semigroupTheta0.FullSubcategory := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun A B f ↦
    ObjectProperty.hom_ext semigroupTheta0 (Quasivariety.ModelCat.hom_ext fun a ↦ ?_)
  let a' : A.obj := a
  change theta0Rev B (theta0Rev B (f.hom.hom (theta0Rev A (theta0Rev A a')))) = f.hom.hom a'
  rw [theta0Rev_invol A a', theta0Rev_invol B (f.hom.hom a')]

/-- Genuine non-inner automorphism `Φ` of the full category `SEM = semigroupTheta0.FullSubcategory`
acting by conjugation with word reversal (`Φ(μ) = rev_B ∘ μ ∘ rev_A`). -/
noncomputable def semigroupTheta0_revAuto :
    IsoCat semigroupTheta0.FullSubcategory semigroupTheta0.FullSubcategory where
  functor := theta0RevFunctor
  inverse := theta0RevFunctor
  unit_eq := theta0RevFunctor_comp.symm
  counit_eq := theta0RevFunctor_comp

/-- `semigroupTheta0_revAuto` is NOT an inner automorphism of `SEM`. -/
theorem not_isInner_semigroupTheta0_revAuto : ¬ IsInner semigroupTheta0_revAuto := by
  rintro ⟨σ⟩
  let F₂ : semigroupTheta0.FullSubcategory :=
    ⟨freeSemigroupObj Bool, freeSemigroup_isFinGenFree Bool⟩
  let σ₀ := (σ.hom.app F₂).hom.hom
  let inv₀ := (σ.inv.app F₂).hom.hom
  let t : FreeSemigroup Bool := FreeSemigroup.of true
  let f : FreeSemigroup Bool := FreeSemigroup.of false
  let homMul : FreeSemigroup Bool →ₙ* FreeSemigroup Bool :=
    { toFun := fun x ↦ σ₀ x, map_mul' := fun x y ↦ map_sgMul σ₀ x y }
  let invMul : FreeSemigroup Bool →ₙ* FreeSemigroup Bool :=
    { toFun := fun x ↦ inv₀ x, map_mul' := fun x y ↦ map_sgMul inv₀ x y }
  have hcomp_pt : ∀ x : FreeSemigroup Bool, invMul (homMul x) = x := fun x ↦
    Quasivariety.ModelCat.congr_hom (semigroupTheta0.ι.congr_map (σ.hom_inv_id_app F₂)) x
  have hlen1 : ∀ b : Bool, (homMul (FreeSemigroup.of b)).length = 1 := fun b ↦ by
    have h1 := congrArg FreeSemigroup.length (hcomp_pt (FreeSemigroup.of b))
    have hle1 := length_end_freeSemigroup_ge invMul (homMul (FreeSemigroup.of b))
    have hle2 : 1 ≤ (homMul (FreeSemigroup.of b)).length := Nat.succ_le_of_lt (Nat.succ_pos _)
    rw [FreeSemigroup.length_of] at h1; omega
  obtain ⟨bt, hbt⟩ := (freeSemigroup_length_eq_one_iff (homMul t)).mp (hlen1 true)
  obtain ⟨bf, hbf⟩ := (freeSemigroup_length_eq_one_iff (homMul f)).mp (hlen1 false)
  have hne : bt ≠ bf := fun heq ↦ by
    have h2 := congrArg invMul (hbt.trans (heq ▸ hbf.symm))
    rw [hcomp_pt t, hcomp_pt f] at h2
    exact Bool.noConfusion (congrArg FreeSemigroup.head h2)
  have hX_eq : ∀ b : Bool, (FreeSemigroup.of b : F₂.obj) ∈ F₂.property.choose := fun b ↦ by
    rcases eq_mem_basis_or_sgMul_of_isFreeBasis F₂.property.choose_spec.2.2
        (FreeSemigroup.of b : F₂.obj) with
        hmem | ⟨(x : FreeSemigroup Bool), (y : FreeSemigroup Bool), hmul⟩
    · exact hmem
    · change FreeSemigroup.of b = x * y at hmul
      have hlen := congrArg FreeSemigroup.length hmul
      rw [FreeSemigroup.length_of, FreeSemigroup.length_mul] at hlen
      have hx : 1 ≤ x.length := Nat.succ_le_of_lt (Nat.succ_pos _)
      have hy : 1 ≤ y.length := Nat.succ_le_of_lt (Nat.succ_pos _)
      omega
  have hrev_of : ∀ b : Bool, theta0Rev F₂ (FreeSemigroup.of b) = FreeSemigroup.of b := fun b ↦ by
    let hX := F₂.property.choose_spec.2.2
    let e := freeSemigroupEquivOfBasis hX
    change e (fsRev (e.symm (FreeSemigroup.of b))) = FreeSemigroup.of b
    rw [freeSemigroupEquivOfBasis_symm_of hX ⟨FreeSemigroup.of b, hX_eq b⟩, fsRev_of,
      freeSemigroupEquivOfBasis_of]
  have hrev_tf : theta0Rev F₂ (t * f) = f * t := by
    let t₀ : F₂.obj := t; let f₀ : F₂.obj := f
    change theta0Rev F₂ (sgMul t₀ f₀) = f * t
    rw [theta0Rev_sgMul, hrev_of true, hrev_of false]; rfl
  have hσ_nat : ∀ μ : F₂ ⟶ F₂,
      σ.hom.app F₂ ≫ semigroupTheta0_revAuto.functor.map μ = μ ≫ σ.hom.app F₂ :=
    fun μ ↦ (σ.hom.naturality μ).symm
  let μ_t : F₂ ⟶ F₂ := ObjectProperty.homMk (homOfMulHom (FreeSemigroup.lift fun b ↦
    if b then t else t * f))
  have hnat_t : (σ.hom.app F₂ ≫ semigroupTheta0_revAuto.functor.map μ_t).hom.hom t =
      (μ_t ≫ σ.hom.app F₂).hom.hom t := by rw [hσ_nat μ_t]
  have hμt_f : μ_t.hom.hom f = t * f := by
    change (FreeSemigroup.lift fun b ↦ if b then t else t * f) (FreeSemigroup.of false) = t * f
    rw [FreeSemigroup.lift_of]; simp
  have hμt_t : μ_t.hom.hom t = t := by
    change (FreeSemigroup.lift fun b ↦ if b then t else t * f) (FreeSemigroup.of true) = t
    rw [FreeSemigroup.lift_of]; simp
  have hbt_eq : bt = true := by
    by_contra hbtf
    have hbf_eq : bt = false := Bool.eq_false_iff.mpr hbtf
    have hL : FreeSemigroup.length
        ((σ.hom.app F₂ ≫ semigroupTheta0_revAuto.functor.map μ_t).hom.hom t) = 2 := by
      change FreeSemigroup.length (theta0Rev F₂ (μ_t.hom.hom (theta0Rev F₂ (homMul t)))) = 2
      have hs : homMul t = f := by rw [hbt, hbf_eq]
      rw [hs, hrev_of false, hμt_f, hrev_tf]
      change (f * t).length = 2
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, FreeSemigroup.length_of]
    have hR : FreeSemigroup.length ((μ_t ≫ σ.hom.app F₂).hom.hom t) = 1 := by
      change FreeSemigroup.length (homMul (μ_t.hom.hom t)) = 1
      rw [hμt_t]; exact hlen1 true
    have hlen := congrArg FreeSemigroup.length hnat_t; omega
  have hbf_eq : bf = false := by
    cases bf with
    | false => rfl
    | true => exact False.elim (hne hbt_eq)
  let μ_const : F₂ ⟶ F₂ := ObjectProperty.homMk (homOfMulHom (FreeSemigroup.lift fun _ ↦ t * f))
  have hnat_c : (σ.hom.app F₂ ≫ semigroupTheta0_revAuto.functor.map μ_const).hom.hom t =
      (μ_const ≫ σ.hom.app F₂).hom.hom t := by rw [hσ_nat μ_const]
  have hμc_t : μ_const.hom.hom t = t * f := by
    change (FreeSemigroup.lift fun _ ↦ t * f) (FreeSemigroup.of true) = t * f
    exact FreeSemigroup.lift_of _ true
  have hL : (σ.hom.app F₂ ≫ semigroupTheta0_revAuto.functor.map μ_const).hom.hom t = f * t := by
    change theta0Rev F₂ (μ_const.hom.hom (theta0Rev F₂ (homMul t))) = f * t
    have hs : homMul t = t := by rw [hbt, hbt_eq]
    rw [hs, hrev_of true, hμc_t, hrev_tf]
  have hR : (μ_const ≫ σ.hom.app F₂).hom.hom t = t * f := by
    change homMul (μ_const.hom.hom t) = t * f
    rw [hμc_t, map_mul, hbt, hbf, hbt_eq, hbf_eq]
  rw [hL, hR] at hnat_c
  exact Bool.noConfusion (congrArg FreeSemigroup.head hnat_c)

end NonVacuity

end Papers.arxiv_2102_03181

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili,
   "Right-cancellable protomodular algebras", arXiv:2103.00278 (v1),
   https://arxiv.org/abs/2103.00278. Original paper copyright (c) 2021 Dali Zangurashvili,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.ModelTheory.UniversalAlgebra.Protomodular
public import Papers.arxiv_2103_00278.Defs

import Mathlib.Tactic.FinCases

/-!
# Syntactic Protomodular Terms and Simplest Variety $\mathbb{V}_n$

Syntactic and model-theoretic foundations for protomodular varieties and the simplest
`n`-protomodular variety $\mathbb{V}_n$ (`arXiv:2103.00278v1`, Section 2):

- **Protomodular terms & Bourn–Janelidze characterization**: `ProtomodularTerms`,
  `ProtomodularTerms.HoldsIn`, `ProtomodularTerms.toProtomodularAlgebra`,
  `homToProtomodularHom`, `ProtomodularTerms.rotFinEquiv`, `ProtomodularTerms.equivBournTerms`,
  `ProtomodularTerms.equivBournTerms_holdsIn_iff`, `Variety.HoldsProtomodularTerms`,
  `Variety.HasProtomodularTerms`, `hasProtomodularTerms_iff_hasBournTerms`,
  `isBournProtomodular_max_iff_hasProtomodularTerms`,
  `isBournProtomodular_iff_hasProtomodularTerms`.
- **Simplest variety $\mathbb{V}_n$**: `VnFunc`, `vnLanguage`, `vnEqAlphaSelf`, `vnEqThetaAlpha`,
  `vnVariety`, `vnProtomodularTerms`, `vnVariety_holdsProtomodularTerms`,
  `vnVariety_isBournProtomodular`, `protomodularAlgebraOfVnModel`,
  `vnStructureOfProtomodularAlgebra`, `models_vnVariety_of_protomodularAlgebra`,
  `vnModelEquivProtomodularAlgebra`, `vnHomEquivProtomodularHom`, `protomodularHomEquivVnHom`.

## Main declarations

- `ProtomodularTerms`, `ProtomodularTerms.HoldsIn`, `ProtomodularTerms.toProtomodularAlgebra`,
  `homToProtomodularHom`, `ProtomodularTerms.equivBournTerms`, `Variety.HoldsProtomodularTerms`,
  `Variety.HasProtomodularTerms`, `isBournProtomodular_max_iff_hasProtomodularTerms`,
  `isBournProtomodular_iff_hasProtomodularTerms` (in `Papers.«arxiv-2103.00278»`).
- `VnFunc`, `vnLanguage`, `vnVariety`, `vnProtomodularTerms`, `vnVariety_holdsProtomodularTerms`,
  `vnVariety_isBournProtomodular`, `protomodularAlgebraOfVnModel`,
  `vnStructureOfProtomodularAlgebra`, `models_vnVariety_of_protomodularAlgebra`,
  `vnModelEquivProtomodularAlgebra`, `vnHomEquivProtomodularHom`, `protomodularHomEquivVnHom`.

## Source correspondence

`arXiv:2103.00278v1`: Section 2 (Theorem 2.1, eqs. (2.1)–(2.2), ll. 114–129, l. 208).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00278

open CategoryTheory FirstOrder FirstOrder.Language

attribute [local simp, local grind =] ProtomodularAlgebra.alpha_self
attribute [local simp] ProtomodularAlgebra.theta_alpha
attribute [local simp, local grind =] LeftSemiloop.div_self LeftSemiloop.div_mul_cancel
attribute [local simp, local grind =] RightSemiloop.ldiv_self RightSemiloop.mul_ldiv_cancel
universe u v w w'

/-! ### 1. Syntactic Protomodular Terms and Equivalence with `BournTerms` -/

section ProtomodularSyntax
variable {L : Language.{u, v}}

/-- Syntactic protomodular terms over `L`: arity, closed `const`, binary `alpha`, and
`(arity + 1)`-ary `theta`. -/
structure ProtomodularTerms (L : Language.{u, v}) : Type u where
  /-- Number `n` of closed constants and binary terms. -/ arity : ℕ
  /-- Closed constant terms `eᵢ : L.Term Empty`. -/ const : Fin arity → L.Term Empty
  /-- Binary terms `αᵢ(x, y) : L.Term (Fin 2)`. -/ alpha : Fin arity → L.Term (Fin 2)
  /-- Reconstruction `(arity + 1)`-ary term `θ(z₀, …, zₙ₋₁, y)`. -/
  theta : L.Term (Fin (arity + 1))

namespace ProtomodularTerms

/-- `pt` holds in `M` iff `(pt.alpha i).realize ![a, a] = (pt.const i).realize Empty.elim` and
`pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![a, b]) b) = a`. -/
def HoldsIn (pt : ProtomodularTerms L) (M : Type w) [L.Structure M] : Prop :=
  (∀ (i : Fin pt.arity) (a : M), (pt.alpha i).realize ![a, a] = (pt.const i).realize Empty.elim) ∧
  (∀ a b : M, pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![a, b]) b) = a)
/-- Definitional unfolding of `ProtomodularTerms.HoldsIn`. -/
theorem holdsIn_def (pt : ProtomodularTerms L) (M : Type w) [L.Structure M] : pt.HoldsIn M =
    ((∀ (i : Fin pt.arity) (a : M), (pt.alpha i).realize ![a, a] =
      (pt.const i).realize Empty.elim) ∧ ∀ a b : M,
        pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![a, b]) b) = a) := (rfl)
/-- Unfolding equivalence for `ProtomodularTerms.HoldsIn`. -/
@[grind =] theorem holdsIn_iff (pt : ProtomodularTerms L) (M : Type w) [L.Structure M] :
    pt.HoldsIn M ↔ (∀ (i : Fin pt.arity) (a : M), (pt.alpha i).realize ![a, a] =
      (pt.const i).realize Empty.elim) ∧ ∀ a b : M,
        pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![a, b]) b) = a := by
  rw [holdsIn_def]
/-- Diagonal constant identity extracted from `pt.HoldsIn M`. -/
theorem HoldsIn.alpha_diag {pt : ProtomodularTerms L} {M : Type w} [L.Structure M]
    (h : pt.HoldsIn M) (i : Fin pt.arity) (a : M) :
    (pt.alpha i).realize ![a, a] = (pt.const i).realize Empty.elim := h.1 i a
/-- Reconstruction identity extracted from `pt.HoldsIn M`. -/
theorem HoldsIn.theta_alpha {pt : ProtomodularTerms L} {M : Type w} [L.Structure M]
    (h : pt.HoldsIn M) (a b : M) :
    pt.theta.realize (Fin.snoc (fun i ↦ (pt.alpha i).realize ![a, b]) b) = a := h.2 a b
/-- Every subsingleton `L`-structure satisfies any `ProtomodularTerms`. -/
theorem HoldsIn.of_subsingleton (pt : ProtomodularTerms L) (M : Type w) [L.Structure M]
    [Subsingleton M] : pt.HoldsIn M :=
  ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Every `L`-structure `M` satisfying `pt` carries a `ProtomodularAlgebra pt.arity M`. -/
@[instance_reducible]
def toProtomodularAlgebra (pt : ProtomodularTerms L) (M : Type w) [L.Structure M]
    (h : pt.HoldsIn M) : ProtomodularAlgebra pt.arity M where
  theta a b := pt.theta.realize (Fin.snoc a b); alpha i a b := (pt.alpha i).realize ![a, b]
  const i := (pt.const i).realize Empty.elim; alpha_self := h.1; theta_alpha := h.2
/-- Evaluation of `theta` in `ProtomodularTerms.toProtomodularAlgebra`. -/
@[simp, grind =] theorem toProtomodularAlgebra_theta (pt : ProtomodularTerms L) (M : Type w)
    [L.Structure M] (h : pt.HoldsIn M) (a : Fin pt.arity → M) (b : M) :
    (pt.toProtomodularAlgebra M h).theta a b = pt.theta.realize (Fin.snoc a b) := (rfl)
/-- Evaluation of `alpha` in `ProtomodularTerms.toProtomodularAlgebra`. -/
@[simp, grind =] theorem toProtomodularAlgebra_alpha (pt : ProtomodularTerms L) (M : Type w)
    [L.Structure M] (h : pt.HoldsIn M) (i : Fin pt.arity) (a b : M) :
    (pt.toProtomodularAlgebra M h).alpha i a b = (pt.alpha i).realize ![a, b] := (rfl)
/-- Evaluation of `const` in `ProtomodularTerms.toProtomodularAlgebra`. -/
@[simp, grind =] theorem toProtomodularAlgebra_const (pt : ProtomodularTerms L) (M : Type w)
    [L.Structure M] (h : pt.HoldsIn M) (i : Fin pt.arity) :
    (pt.toProtomodularAlgebra M h).const i = (pt.const i).realize Empty.elim := (rfl)

end ProtomodularTerms

private theorem fn_comp_snoc {M : Type w} {N : Type w'} (φ : M → N) {n : ℕ} (a : Fin n → M)
    (b : M) : (φ ∘ Fin.snoc a b) = Fin.snoc (φ ∘ a) (φ b) := by
  funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
private theorem fn_comp_pair {M : Type w} {N : Type w'} (φ : M → N) (a b : M) :
    (φ ∘ ![a, b]) = ![φ a, φ b] := by funext j; fin_cases j <;> rfl

/-- Any `L`-homomorphism `φ : M →[L] N` between structures satisfying `pt` induces a
`ProtomodularHom pt.arity M N`. -/
def homToProtomodularHom {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (pt : ProtomodularTerms L) (hM : pt.HoldsIn M) (hN : pt.HoldsIn N) :
    @ProtomodularHom pt.arity M N
      (pt.toProtomodularAlgebra M hM) (pt.toProtomodularAlgebra N hN) :=
  @ProtomodularHom.mk pt.arity M N (pt.toProtomodularAlgebra M hM) (pt.toProtomodularAlgebra N hN) φ
    (fun a b ↦ by
      change φ (pt.theta.realize (Fin.snoc a b)) = pt.theta.realize (Fin.snoc (φ ∘ a) (φ b))
      rw [← HomClass.realize_term φ, fn_comp_snoc])
    (fun i a b ↦ by
      change φ ((pt.alpha i).realize ![a, b]) = (pt.alpha i).realize ![φ a, φ b]
      rw [← HomClass.realize_term φ, fn_comp_pair])
    (fun i ↦ by
      change φ ((pt.const i).realize Empty.elim) = (pt.const i).realize Empty.elim
      rw [← HomClass.realize_term φ]; congr 1; funext e; exact e.elim)
/-- Underlying function of `homToProtomodularHom` coincides with `φ`. -/
@[simp, grind =] theorem homToProtomodularHom_apply {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (φ : M →[L] N) (pt : ProtomodularTerms L)
    (hM : pt.HoldsIn M) (hN : pt.HoldsIn N) (x : M) :
    ⇑(homToProtomodularHom φ pt hM hN) x = φ x := (rfl)

namespace ProtomodularTerms

/-- Cyclic permutation rotating `Fin (n + 1)` by sending `Fin.last n` to `0` and `i.castSucc` to
`i.succ`. -/
def rotFinEquiv (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases 0 Fin.succ; invFun := Fin.cases (Fin.last n) Fin.castSucc
  left_inv j := Fin.lastCases (by simp) (fun i ↦ by simp) j
  right_inv j := Fin.cases (by simp) (fun i ↦ by simp) j
/-- Forward evaluation of `rotFinEquiv n` on `Fin.last n` is `0`. -/
@[simp] theorem rotFinEquiv_last (n : ℕ) : rotFinEquiv n (Fin.last n) = 0 := by simp [rotFinEquiv]
/-- Forward evaluation of `rotFinEquiv n` on `i.castSucc` is `i.succ`. -/
@[simp] theorem rotFinEquiv_castSucc {n : ℕ} (i : Fin n) :
    rotFinEquiv n i.castSucc = i.succ := by simp [rotFinEquiv]

private theorem swap_comp_swap :
    ((Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1) = id := by
  funext i; fin_cases i <;> rfl
private theorem pair_comp_swap {M : Type w} (a b : M) :
    (![a, b] ∘ (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2)) = ![b, a] := by
  funext i; fin_cases i <;> rfl
private theorem cons_comp_rotFinEquiv {n : ℕ} {M : Type w} (b : M) (f : Fin n → M) :
    (Fin.cons b f ∘ rotFinEquiv n) = Fin.snoc f b := by
  funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
private theorem realize_relabel_swap (t : L.Term (Fin 2)) {M : Type w} [L.Structure M]
    (x y : M) : (t.relabel (Equiv.swap 0 1)).realize ![x, y] = t.realize ![y, x] := by
  rw [Term.realize_relabel, pair_comp_swap]
private theorem realize_relabel_rot {n : ℕ} (t : L.Term (Fin (n + 1))) {M : Type w} [L.Structure M]
    (b : M) (f : Fin n → M) :
    (t.relabel (rotFinEquiv n)).realize (Fin.cons b f) = t.realize (Fin.snoc f b) := by
  rw [Term.realize_relabel, cons_comp_rotFinEquiv]

/-- Explicit equivalence between `ProtomodularTerms L` and `L.BournTerms`. -/
@[expose] def equivBournTerms : ProtomodularTerms L ≃ L.BournTerms where
  toFun pt := ⟨pt.arity, pt.const, fun i ↦ (pt.alpha i).relabel (Equiv.swap 0 1),
    pt.theta.relabel (rotFinEquiv pt.arity)⟩
  invFun bt := ⟨bt.arity, bt.const, fun i ↦ (bt.bin i).relabel (Equiv.swap 0 1),
    bt.recon.relabel (rotFinEquiv bt.arity).symm⟩
  left_inv pt := by
    rcases pt with ⟨n, c, α, θ⟩; simp only [mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun _ ↦ by rw [Term.relabel_relabel, swap_comp_swap, Term.relabel_id],
      by rw [Term.relabel_relabel, _root_.Equiv.symm_comp_self, Term.relabel_id]⟩
  right_inv bt := by
    rcases bt with ⟨n, c, b, r⟩; simp only [BournTerms.mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun _ ↦ by rw [Term.relabel_relabel, swap_comp_swap, Term.relabel_id],
      by rw [Term.relabel_relabel, _root_.Equiv.self_comp_symm, Term.relabel_id]⟩
/-- Arity is preserved by `ProtomodularTerms.equivBournTerms`. -/
@[simp] theorem equivBournTerms_arity (pt : ProtomodularTerms L) :
    (equivBournTerms pt).arity = pt.arity := (rfl)
/-- Constant terms are preserved by `ProtomodularTerms.equivBournTerms`. -/
@[simp] theorem equivBournTerms_const (pt : ProtomodularTerms L) :
    (equivBournTerms pt).const = pt.const := (rfl)
/-- `BournTerms.HoldsIn` for `pt.equivBournTerms` is equivalent to `pt.HoldsIn M`. -/
@[simp, grind =] theorem equivBournTerms_holdsIn_iff (pt : ProtomodularTerms L) (M : Type w)
    [L.Structure M] : (equivBournTerms pt).HoldsIn M ↔ pt.HoldsIn M := by
  rcases pt with ⟨n, c, α, θ⟩; rw [BournTerms.holdsIn_iff, holdsIn_iff]
  simp only [equivBournTerms, Equiv.coe_fn_mk, realize_relabel_rot, realize_relabel_swap]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun a b ↦ h2 b a⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun x y ↦ h2 y x⟩⟩

end ProtomodularTerms

/-! ### 2. Bourn–Janelidze Characterization of Protomodular Varieties -/

/-- A variety `V` satisfies `pt` iff `pt.HoldsIn M` for every `V`-model `M : Type u`. -/
def Variety.HoldsProtomodularTerms (V : L.Variety) (pt : ProtomodularTerms L) : Prop :=
  ∀ (M : Type u) [L.Structure M], V.Models M → pt.HoldsIn M
/-- Definitional unfolding of `Variety.HoldsProtomodularTerms`. -/
theorem Variety.holdsProtomodularTerms_def (V : L.Variety) (pt : ProtomodularTerms L) :
    Variety.HoldsProtomodularTerms V pt =
      ∀ (M : Type u) [L.Structure M], V.Models M → pt.HoldsIn M := (rfl)
/-- Unfolding equivalence for `Variety.HoldsProtomodularTerms`. -/
@[grind =] theorem Variety.holdsProtomodularTerms_iff (V : L.Variety) (pt : ProtomodularTerms L) :
    Variety.HoldsProtomodularTerms V pt ↔
      ∀ (M : Type u) [L.Structure M], V.Models M → pt.HoldsIn M := by
  rw [Variety.holdsProtomodularTerms_def]
/-- `Variety.HoldsProtomodularTerms` is equivalent to `SatisfiesBournTerms` via `equivBournTerms`.
-/
theorem Variety.holdsProtomodularTerms_iff_satisfiesBournTerms (V : L.Variety)
    (pt : ProtomodularTerms L) : Variety.HoldsProtomodularTerms V pt ↔
      SatisfiesBournTerms V.toQuasivariety pt.equivBournTerms := by
  rw [Variety.holdsProtomodularTerms_iff, satisfiesBournTerms_iff]
  exact ⟨fun h M _ hM ↦ (pt.equivBournTerms_holdsIn_iff M).mpr
      (h M ((V.toQuasivariety_models_iff M).mp hM)),
    fun h M _ hM ↦ (pt.equivBournTerms_holdsIn_iff M).mp
      (h M ((V.toQuasivariety_models_iff M).mpr hM))⟩
/-- Universe-polymorphic transfer of `Variety.HoldsProtomodularTerms` to any universe `w`. -/
theorem Variety.HoldsProtomodularTerms.holdsIn {V : L.Variety} {pt : ProtomodularTerms L}
    (h : Variety.HoldsProtomodularTerms V pt) (M : Type w) [L.Structure M] (hM : V.Models M) :
    pt.HoldsIn M :=
  (pt.equivBournTerms_holdsIn_iff M).mp <|
    ((Variety.holdsProtomodularTerms_iff_satisfiesBournTerms V pt).mp h).holdsIn M
      ((V.toQuasivariety_models_iff M).mpr hM)

/-- A variety `V` admits syntactic protomodular terms iff
`∃ pt, Variety.HoldsProtomodularTerms V pt`. -/
def Variety.HasProtomodularTerms (V : L.Variety) : Prop :=
  ∃ pt : ProtomodularTerms L, Variety.HoldsProtomodularTerms V pt
/-- Definitional unfolding of `Variety.HasProtomodularTerms`. -/
theorem Variety.hasProtomodularTerms_def (V : L.Variety) : Variety.HasProtomodularTerms V =
    ∃ pt : ProtomodularTerms L, Variety.HoldsProtomodularTerms V pt := (rfl)
/-- Unfolding equivalence for `Variety.HasProtomodularTerms`. -/
@[grind =] theorem Variety.hasProtomodularTerms_iff (V : L.Variety) :
    Variety.HasProtomodularTerms V ↔
      ∃ pt : ProtomodularTerms L, Variety.HoldsProtomodularTerms V pt := by
  rw [Variety.hasProtomodularTerms_def]
/-- `Variety.HasProtomodularTerms` is equivalent to `V.toQuasivariety.HasBournTerms`. -/
theorem hasProtomodularTerms_iff_hasBournTerms (V : L.Variety) :
    Variety.HasProtomodularTerms V ↔ V.toQuasivariety.HasBournTerms := by
  rw [Variety.hasProtomodularTerms_iff, Quasivariety.hasBournTerms_iff]
  refine ⟨fun ⟨pt, hpt⟩ ↦ ⟨pt.equivBournTerms,
      (Variety.holdsProtomodularTerms_iff_satisfiesBournTerms V pt).mp hpt⟩,
    fun ⟨bt, hbt⟩ ↦ ⟨ProtomodularTerms.equivBournTerms.symm bt, ?_⟩⟩
  rw [Variety.holdsProtomodularTerms_iff_satisfiesBournTerms]
  simpa only [ProtomodularTerms.equivBournTerms.apply_symm_apply] using hbt
/-- **Bourn–Janelidze characterization** (universe `max u w`): over an algebraic language `L`,
`Variety.ModelCat.{u, v, max u w} V` is Bourn-protomodular iff `V` admits protomodular terms. -/
theorem isBournProtomodular_max_iff_hasProtomodularTerms [L.IsAlgebraic] (V : L.Variety) :
    IsBournProtomodular (FirstOrder.Language.Variety.ModelCat.{u, v, max u w} V) ↔
      Variety.HasProtomodularTerms V :=
  (FirstOrder.Language.Variety.isBournProtomodular_max_iff_hasBournTerms V).trans
    (hasProtomodularTerms_iff_hasBournTerms V).symm
/-- **Bourn–Janelidze characterization** (universe `u`): over an algebraic language `L`,
`Variety.ModelCat.{u, v, u} V` is Bourn-protomodular iff `V` admits protomodular terms. -/
theorem isBournProtomodular_iff_hasProtomodularTerms [L.IsAlgebraic] (V : L.Variety) :
    IsBournProtomodular (FirstOrder.Language.Variety.ModelCat.{u, v, u} V) ↔
      Variety.HasProtomodularTerms V :=
  (FirstOrder.Language.Variety.isBournProtomodular_iff_hasBournTerms V).trans
    (hasProtomodularTerms_iff_hasBournTerms V).symm

end ProtomodularSyntax

/-! ### 3. The Simplest Protomodular Variety $\mathbb{V}_n$ -/

section SimplestVariety

/-- Function symbols of the simplest `n`-protomodular variety: one `(n + 1)`-ary `theta`, `n`
binary `alpha i`, and `n` nullary `const i`. -/
inductive VnFunc (n : ℕ) : ℕ → Type
  /-- The `(n + 1)`-ary operation symbol `θ`. -/ | theta : VnFunc n (n + 1)
  /-- The `i`-th binary operation symbol `αᵢ`. -/ | alpha (i : Fin n) : VnFunc n 2
  /-- The `i`-th nullary constant symbol `eᵢ`. -/ | const (i : Fin n) : VnFunc n 0

/-- The first-order algebraic language with signature `VnFunc n` and no relation symbols. -/
@[expose] def vnLanguage (n : ℕ) : Language.{0, 0} := ⟨VnFunc n, fun _ ↦ PEmpty⟩
/-- Definitional unfolding of `vnLanguage`. -/
theorem vnLanguage_def (n : ℕ) : vnLanguage n = ⟨VnFunc n, fun _ ↦ PEmpty⟩ := rfl
/-- `vnLanguage n` is an algebraic language. -/
instance instIsAlgebraicVnLanguage (n : ℕ) : (vnLanguage n).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Binary `αᵢ` term constructor in `vnLanguage n`. -/
abbrev vnAlphaTerm {n : ℕ} {X : Type*} (i : Fin n) (a b : (vnLanguage n).Term X) :
    (vnLanguage n).Term X := Term.func (L := vnLanguage n) (VnFunc.alpha i) ![a, b]
/-- Nullary `eᵢ` term constructor in `vnLanguage n`. -/
abbrev vnConstTerm {n : ℕ} {X : Type*} (i : Fin n) : (vnLanguage n).Term X :=
  Term.func (L := vnLanguage n) (VnFunc.const i) Fin.elim0
/-- `(n + 1)`-ary `θ` term constructor in `vnLanguage n`. -/
abbrev vnThetaTerm {n : ℕ} {X : Type*} (xs : Fin n → (vnLanguage n).Term X)
    (y : (vnLanguage n).Term X) : (vnLanguage n).Term X :=
  Term.func (L := vnLanguage n) VnFunc.theta (Fin.snoc xs y)

private theorem realize_vnAlphaTerm {n : ℕ} {M : Type w} [(vnLanguage n).Structure M]
    {X : Type*} (i : Fin n) (a b : (vnLanguage n).Term X) (v : X → M) :
    (vnAlphaTerm i a b).realize v =
      Structure.funMap (L := vnLanguage n) (VnFunc.alpha i) ![a.realize v, b.realize v] := by
  change Structure.funMap (L := vnLanguage n) (VnFunc.alpha i)
      (fun j : Fin 2 ↦ (![a, b] j).realize v) = _
  congr 1; funext j; fin_cases j <;> rfl
private theorem realize_vnConstTerm {n : ℕ} {M : Type w} [(vnLanguage n).Structure M]
    {X : Type*} (i : Fin n) (v : X → M) : (vnConstTerm i).realize v =
      Structure.funMap (L := vnLanguage n) (VnFunc.const i) Fin.elim0 :=
  congrArg (Structure.funMap (L := vnLanguage n) (VnFunc.const i)) (Subsingleton.elim _ _)
private theorem realize_vnThetaTerm {n : ℕ} {M : Type w} [(vnLanguage n).Structure M]
    {X : Type*} (xs : Fin n → (vnLanguage n).Term X) (y : (vnLanguage n).Term X) (v : X → M) :
    (vnThetaTerm xs y).realize v =
      Structure.funMap (L := vnLanguage n) VnFunc.theta
        (Fin.snoc (fun i ↦ (xs i).realize v) (y.realize v)) := by
  change Structure.funMap (L := vnLanguage n) VnFunc.theta (fun j : Fin (n + 1) ↦ Term.realize v
      (Fin.snoc (α := fun _ : Fin (n + 1) ↦ (vnLanguage n).Term X) xs y j)) = _
  congr 1; funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- The `i`-th diagonal identity `αᵢ(x, x) ≈ eᵢ` in `vnLanguage n`. -/
def vnEqAlphaSelf (n : ℕ) (i : Fin n) : (vnLanguage n).FinEquation :=
  ⟨1, vnAlphaTerm i (Term.var 0) (Term.var 0), vnConstTerm i⟩
/-- Definitional unfolding of `vnEqAlphaSelf`. -/
theorem vnEqAlphaSelf_def (n : ℕ) (i : Fin n) :
    vnEqAlphaSelf n i = ⟨1, vnAlphaTerm i (Term.var 0) (Term.var 0), vnConstTerm i⟩ := (rfl)
/-- The reconstruction identity `θ(α₀(x, y), …, αₙ₋₁(x, y), y) ≈ x` in `vnLanguage n`. -/
def vnEqThetaAlpha (n : ℕ) : (vnLanguage n).FinEquation :=
  ⟨2, vnThetaTerm (fun i : Fin n ↦ vnAlphaTerm i (Term.var 0) (Term.var 1)) (Term.var 1),
    Term.var 0⟩
/-- Definitional unfolding of `vnEqThetaAlpha`. -/
theorem vnEqThetaAlpha_def (n : ℕ) : vnEqThetaAlpha n = ⟨2,
    vnThetaTerm (fun i : Fin n ↦ vnAlphaTerm i (Term.var 0) (Term.var 1)) (Term.var 1),
    Term.var 0⟩ := (rfl)
/-- Simplest `n`-protomodular variety, generated by `vnEqThetaAlpha n` and `vnEqAlphaSelf n`. -/
def vnVariety (n : ℕ) : (vnLanguage n).Variety :=
  ⟨insert (vnEqThetaAlpha n) (Set.range (vnEqAlphaSelf n))⟩
/-- Definitional unfolding of `vnVariety`. -/
theorem vnVariety_def (n : ℕ) :
    vnVariety n = ⟨insert (vnEqThetaAlpha n) (Set.range (vnEqAlphaSelf n))⟩ := (rfl)
/-- Canonical syntactic protomodular terms of `vnLanguage n`. -/
def vnProtomodularTerms (n : ℕ) : ProtomodularTerms (vnLanguage n) where
  arity := n; const i := vnConstTerm i; alpha i := vnAlphaTerm i (Term.var 0) (Term.var 1)
  theta := Term.func (L := vnLanguage n) VnFunc.theta Term.var
/-- Definitional unfolding of `vnProtomodularTerms`. -/
theorem vnProtomodularTerms_def (n : ℕ) : vnProtomodularTerms n = ⟨n, fun i ↦ vnConstTerm i,
    fun i ↦ vnAlphaTerm i (Term.var 0) (Term.var 1),
    Term.func (L := vnLanguage n) VnFunc.theta Term.var⟩ := (rfl)
/-- The arity of `vnProtomodularTerms n` is `n`. -/
@[simp] theorem vnProtomodularTerms_arity (n : ℕ) : (vnProtomodularTerms n).arity = n := (rfl)

/-- `vnVariety n` satisfies `vnProtomodularTerms n`. -/
theorem vnVariety_holdsProtomodularTerms (n : ℕ) :
    Variety.HoldsProtomodularTerms (vnVariety n) (vnProtomodularTerms n) := by
  intro M _ hM; rw [FirstOrder.Language.Variety.models_iff, vnVariety_def] at hM
  refine ⟨fun (i : Fin n) a ↦ ?_, fun a b ↦ ?_⟩
  · have h := hM (vnEqAlphaSelf n i) (Set.mem_insert_of_mem _ (Set.mem_range_self i)) ![a]
    dsimp only [vnEqAlphaSelf] at h; rw [realize_vnAlphaTerm, realize_vnConstTerm] at h
    change (vnAlphaTerm (n := n) (X := Fin 2) i (Term.var 0) (Term.var 1)).realize ![a, a] =
      (vnConstTerm (n := n) (X := Empty) i).realize Empty.elim
    rw [realize_vnAlphaTerm, realize_vnConstTerm]; exact h
  · have h := hM (vnEqThetaAlpha n) (Set.mem_insert _ _) ![a, b]
    dsimp only [vnEqThetaAlpha] at h; rwa [realize_vnThetaTerm] at h

/-- `Variety.ModelCat.{0, 0, w} (vnVariety n)` is Bourn-protomodular in every universe `w`. -/
theorem vnVariety_isBournProtomodular (n : ℕ) :
    IsBournProtomodular (FirstOrder.Language.Variety.ModelCat.{0, 0, w} (vnVariety n)) :=
  FirstOrder.Language.Variety.isBournProtomodular_of_satisfiesBournTerms
    ((Variety.holdsProtomodularTerms_iff_satisfiesBournTerms (vnVariety n)
      (vnProtomodularTerms n)).mp (vnVariety_holdsProtomodularTerms n))

/-- Extract `ProtomodularAlgebra n A` from a `vnVariety n`-model structure on `A`. -/
@[instance_reducible]
def protomodularAlgebraOfVnModel (n : ℕ) (A : Type w) [str : (vnLanguage n).Structure A]
    (hmod : (vnVariety n).Models A) : ProtomodularAlgebra n A where
  theta a b := str.funMap VnFunc.theta (Fin.snoc a b)
  alpha i a b := str.funMap (VnFunc.alpha i) ![a, b]
  const i := str.funMap (VnFunc.const i) Fin.elim0
  alpha_self i a := by
    have h1 := ((vnVariety_holdsProtomodularTerms n).holdsIn A hmod).alpha_diag i a
    change (vnAlphaTerm (n := n) (X := Fin 2) i (Term.var 0) (Term.var 1)).realize ![a, a] =
      (vnConstTerm (n := n) (X := Empty) i).realize Empty.elim at h1
    rwa [realize_vnAlphaTerm, realize_vnConstTerm] at h1
  theta_alpha a b := by
    have h2 := ((vnVariety_holdsProtomodularTerms n).holdsIn A hmod).theta_alpha a b
    change Structure.funMap (L := vnLanguage n) VnFunc.theta (Fin.snoc (fun i ↦
        (vnAlphaTerm (n := n) (X := Fin 2) i (Term.var 0) (Term.var 1)).realize ![a, b]) b) =
      a at h2
    simpa only [realize_vnAlphaTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using h2

/-- Evaluation of `theta` in `protomodularAlgebraOfVnModel`. -/
@[simp, grind =] theorem protomodularAlgebraOfVnModel_theta (n : ℕ) (A : Type w)
    [str : (vnLanguage n).Structure A] (hmod : (vnVariety n).Models A) (a : Fin n → A) (b : A) :
    (protomodularAlgebraOfVnModel n A hmod).theta a b = str.funMap VnFunc.theta (Fin.snoc a b) :=
  (rfl)
/-- Evaluation of `alpha` in `protomodularAlgebraOfVnModel`. -/
@[simp, grind =] theorem protomodularAlgebraOfVnModel_alpha (n : ℕ) (A : Type w)
    [str : (vnLanguage n).Structure A] (hmod : (vnVariety n).Models A) (i : Fin n) (a b : A) :
    (protomodularAlgebraOfVnModel n A hmod).alpha i a b = str.funMap (VnFunc.alpha i) ![a, b] :=
  (rfl)
/-- Evaluation of `const` in `protomodularAlgebraOfVnModel`. -/
@[simp, grind =] theorem protomodularAlgebraOfVnModel_const (n : ℕ) (A : Type w)
    [str : (vnLanguage n).Structure A] (hmod : (vnVariety n).Models A) (i : Fin n) :
    (protomodularAlgebraOfVnModel n A hmod).const i = str.funMap (VnFunc.const i) Fin.elim0 :=
  (rfl)

/-- Build a `(vnLanguage n).Structure A` from any `ProtomodularAlgebra n A`. -/
@[instance_reducible]
def vnStructureOfProtomodularAlgebra (n : ℕ) (A : Type w) [P : ProtomodularAlgebra n A] :
    (vnLanguage n).Structure A where
  funMap {_} f := match f with
    | .theta => fun x ↦ P.theta (Fin.init x) (x (Fin.last n))
    | .alpha i => fun x ↦ P.alpha i (x 0) (x 1)
    | .const i => fun _ ↦ P.const i
  RelMap r _ := PEmpty.elim r
/-- Evaluation of `VnFunc.theta` in `vnStructureOfProtomodularAlgebra`. -/
@[simp, grind =] theorem vnStructureOfProtomodularAlgebra_funMap_theta (n : ℕ) (A : Type w)
    [P : ProtomodularAlgebra n A] (x : Fin (n + 1) → A) :
    (vnStructureOfProtomodularAlgebra n A).funMap VnFunc.theta x =
      P.theta (Fin.init x) (x (Fin.last n)) := (rfl)
/-- Evaluation of `VnFunc.alpha` in `vnStructureOfProtomodularAlgebra`. -/
@[simp, grind =] theorem vnStructureOfProtomodularAlgebra_funMap_alpha (n : ℕ) (A : Type w)
    [P : ProtomodularAlgebra n A] (i : Fin n) (x : Fin 2 → A) :
    (vnStructureOfProtomodularAlgebra n A).funMap (VnFunc.alpha i) x = P.alpha i (x 0) (x 1) :=
  (rfl)
/-- Evaluation of `VnFunc.const` in `vnStructureOfProtomodularAlgebra`. -/
@[simp, grind =] theorem vnStructureOfProtomodularAlgebra_funMap_const (n : ℕ) (A : Type w)
    [P : ProtomodularAlgebra n A] (i : Fin n) (x : Fin 0 → A) :
    (vnStructureOfProtomodularAlgebra n A).funMap (VnFunc.const i) x = P.const i := (rfl)

/-- Every `ProtomodularAlgebra n A` satisfies `vnVariety n` under
`vnStructureOfProtomodularAlgebra`. -/
theorem models_vnVariety_of_protomodularAlgebra (n : ℕ) (A : Type w)
    [P : ProtomodularAlgebra n A] :
    @FirstOrder.Language.Variety.Models (vnLanguage n) (vnVariety n) A
      (vnStructureOfProtomodularAlgebra n A) := by
  let _ : (vnLanguage n).Structure A := vnStructureOfProtomodularAlgebra n A
  rw [FirstOrder.Language.Variety.models_iff, vnVariety_def]
  rintro e (rfl | ⟨i, rfl⟩)
  · intro (v : Fin 2 → A)
    change (vnThetaTerm (n := n) (X := Fin 2)
        (fun i : Fin n ↦ vnAlphaTerm i (Term.var 0) (Term.var 1)) (Term.var 1)).realize v = v 0
    rw [realize_vnThetaTerm]; simp only [realize_vnAlphaTerm, Term.realize_var]
    change P.theta
        (Fin.init (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A)
          (fun i ↦ P.alpha i (v 0) (v 1)) (v 1)))
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A)
          (fun i ↦ P.alpha i (v 0) (v 1)) (v 1) (Fin.last n)) = v 0
    rw [Fin.init_snoc, Fin.snoc_last, P.theta_alpha]
  · intro (v : Fin 1 → A)
    change (vnAlphaTerm (n := n) (X := Fin 1) i (Term.var 0) (Term.var 0)).realize v =
      (vnConstTerm (n := n) (X := Fin 1) i).realize v
    rw [realize_vnAlphaTerm, realize_vnConstTerm]; exact P.alpha_self i (v 0)

private theorem vnLanguage_structure_ext {n : ℕ} {A : Type w} ⦃s₁ s₂ : (vnLanguage n).Structure A⦄
    (hfun : ∀ {k} (f : VnFunc n k) (x : Fin k → A), s₁.funMap f x = s₂.funMap f x) : s₁ = s₂ := by
  rcases s₁ with ⟨fm₁, rm₁⟩; rcases s₂ with ⟨fm₂, rm₂⟩
  have hfm : @fm₁ = @fm₂ := funext fun _ ↦ funext fun f ↦ funext fun x ↦ hfun f x
  have hrm : @rm₁ = @rm₂ := funext fun _ ↦ funext fun r ↦ PEmpty.elim r; subst hfm hrm; rfl

/-- Equivalence between `vnVariety n`-models on `A` and `ProtomodularAlgebra n A` instances on `A`.
-/
def vnModelEquivProtomodularAlgebra (n : ℕ) (A : Type w) :
    {str : (vnLanguage n).Structure A //
        @FirstOrder.Language.Variety.Models (vnLanguage n) (vnVariety n) A str} ≃
      ProtomodularAlgebra n A where
  toFun s := @protomodularAlgebraOfVnModel n A s.1 s.2
  invFun P :=
    ⟨@vnStructureOfProtomodularAlgebra n A P, @models_vnVariety_of_protomodularAlgebra n A P⟩
  left_inv s := by
    apply Subtype.ext; refine vnLanguage_structure_ext fun f x ↦ ?_
    cases f with
    | theta => exact congrArg (s.1.funMap VnFunc.theta) (Fin.snoc_init_self x)
    | alpha i => exact congrArg (s.1.funMap (VnFunc.alpha i)) (by funext j; fin_cases j <;> rfl)
    | const i => exact congrArg (s.1.funMap (VnFunc.const i)) (Subsingleton.elim _ _)
  right_inv P := by
    refine ProtomodularAlgebra.ext ?_ rfl rfl; funext a b
    change P.theta (Fin.init (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A) a b))
        (Fin.snoc (α := fun _ : Fin (n + 1) ↦ A) a b (Fin.last n)) = P.theta a b
    rw [Fin.init_snoc, Fin.snoc_last]

/-- Evaluation of `theta` in `vnModelEquivProtomodularAlgebra n A s`. -/
@[simp] theorem vnModelEquivProtomodularAlgebra_theta (n : ℕ) (A : Type w) (s : {str :
    (vnLanguage n).Structure A // @Variety.Models (vnLanguage n) (vnVariety n) A str})
    (a : Fin n → A) (b : A) : (vnModelEquivProtomodularAlgebra n A s).theta a b =
      s.1.funMap VnFunc.theta (Fin.snoc a b) := (rfl)
/-- Evaluation of `alpha` in `vnModelEquivProtomodularAlgebra n A s`. -/
@[simp] theorem vnModelEquivProtomodularAlgebra_alpha (n : ℕ) (A : Type w) (s : {str :
    (vnLanguage n).Structure A // @Variety.Models (vnLanguage n) (vnVariety n) A str})
    (i : Fin n) (a b : A) : (vnModelEquivProtomodularAlgebra n A s).alpha i a b =
      s.1.funMap (VnFunc.alpha i) ![a, b] := (rfl)
/-- Evaluation of `const` in `vnModelEquivProtomodularAlgebra n A s`. -/
@[simp] theorem vnModelEquivProtomodularAlgebra_const (n : ℕ) (A : Type w) (s : {str :
    (vnLanguage n).Structure A // @Variety.Models (vnLanguage n) (vnVariety n) A str})
    (i : Fin n) : (vnModelEquivProtomodularAlgebra n A s).const i =
      s.1.funMap (VnFunc.const i) Fin.elim0 := (rfl)
/-- Evaluation of `theta` in `(vnModelEquivProtomodularAlgebra n A).symm`. -/
@[simp] theorem vnModelEquivProtomodularAlgebra_symm_funMap_theta (n : ℕ) (A : Type w)
    (P : ProtomodularAlgebra n A) (x : Fin (n + 1) → A) :
    ((vnModelEquivProtomodularAlgebra n A).symm P).1.funMap VnFunc.theta x =
      P.theta (Fin.init x) (x (Fin.last n)) := (rfl)
/-- Evaluation of `alpha` in `(vnModelEquivProtomodularAlgebra n A).symm`. -/
@[simp] theorem vnModelEquivProtomodularAlgebra_symm_funMap_alpha (n : ℕ) (A : Type w)
    (P : ProtomodularAlgebra n A) (i : Fin n) (x : Fin 2 → A) :
    ((vnModelEquivProtomodularAlgebra n A).symm P).1.funMap (VnFunc.alpha i) x =
      P.alpha i (x 0) (x 1) := (rfl)
/-- Evaluation of `const` in `(vnModelEquivProtomodularAlgebra n A).symm`. -/
@[simp] theorem vnModelEquivProtomodularAlgebra_symm_funMap_const (n : ℕ) (A : Type w)
    (P : ProtomodularAlgebra n A) (i : Fin n) (x : Fin 0 → A) :
    ((vnModelEquivProtomodularAlgebra n A).symm P).1.funMap (VnFunc.const i) x = P.const i := (rfl)

/-- Equivalence between `(M →[vnLanguage n] N)` and `ProtomodularHom n M N` for `vnVariety n`
models. -/
def vnHomEquivProtomodularHom (n : ℕ) {M : Type w} {N : Type w'}
    [strM : (vnLanguage n).Structure M] [strN : (vnLanguage n).Structure N]
    (hM : (vnVariety n).Models M) (hN : (vnVariety n).Models N) :
    (M →[vnLanguage n] N) ≃ @ProtomodularHom n M N
      (vnModelEquivProtomodularAlgebra n M ⟨strM, hM⟩)
      (vnModelEquivProtomodularAlgebra n N ⟨strN, hN⟩) := by
  let PM := vnModelEquivProtomodularAlgebra n M ⟨strM, hM⟩
  let PN := vnModelEquivProtomodularAlgebra n N ⟨strN, hN⟩
  refine
    { toFun := fun φ ↦ @ProtomodularHom.mk n M N PM PN φ
        (fun a b ↦ by
          change φ (strM.funMap VnFunc.theta (Fin.snoc a b)) =
            strN.funMap VnFunc.theta (Fin.snoc (⇑φ ∘ a) (φ b))
          exact (φ.map_fun (VnFunc.theta : (vnLanguage n).Functions (n + 1)) (Fin.snoc a b)).trans
            (congrArg (strN.funMap VnFunc.theta) (fn_comp_snoc (⇑φ) a b)))
        (fun i a b ↦ by
          change φ (strM.funMap (VnFunc.alpha i) ![a, b]) =
            strN.funMap (VnFunc.alpha i) ![φ a, φ b]
          exact (φ.map_fun (VnFunc.alpha i : (vnLanguage n).Functions 2) ![a, b]).trans
            (congrArg (strN.funMap (VnFunc.alpha i)) (fn_comp_pair (⇑φ) a b)))
        (fun i ↦ by
          change φ (strM.funMap (VnFunc.const i) Fin.elim0) = strN.funMap (VnFunc.const i) Fin.elim0
          exact (φ.map_fun (VnFunc.const i : (vnLanguage n).Functions 0) Fin.elim0).trans
            (congrArg (strN.funMap (VnFunc.const i)) (Subsingleton.elim _ _)))
      invFun := fun f ↦
        { toFun := f
          map_fun' := fun {_} op x ↦ by
            cases op with
            | theta =>
              have h := f.map_theta (Fin.init x) (x (Fin.last n))
              change f (strM.funMap VnFunc.theta (Fin.snoc (Fin.init x) (x (Fin.last n)))) =
                strN.funMap VnFunc.theta (Fin.snoc (⇑f ∘ Fin.init x) (f (x (Fin.last n)))) at h
              rwa [Fin.snoc_init_self, ← fn_comp_snoc (⇑f), Fin.snoc_init_self] at h
            | alpha i =>
              have h := f.map_alpha i (x 0) (x 1)
              change f (strM.funMap (VnFunc.alpha i) ![x 0, x 1]) =
                strN.funMap (VnFunc.alpha i) ![f (x 0), f (x 1)] at h
              rwa [show ![x 0, x 1] = x by funext j; fin_cases j <;> rfl,
                show ![f (x 0), f (x 1)] = ⇑f ∘ x by funext j; fin_cases j <;> rfl] at h
            | const i =>
              have h := f.map_const i
              change f (strM.funMap (VnFunc.const i) Fin.elim0) =
                strN.funMap (VnFunc.const i) Fin.elim0 at h
              rwa [Subsingleton.elim (Fin.elim0 : Fin 0 → M) x,
                Subsingleton.elim (Fin.elim0 : Fin 0 → N) (⇑f ∘ x)] at h
          map_rel' := fun r _ _ ↦ PEmpty.elim r }
      left_inv := fun _ ↦ by ext _; rfl
      right_inv := fun _ ↦ by ext _; rfl }
/-- Evaluation of `vnHomEquivProtomodularHom`. -/
@[simp, grind =] theorem vnHomEquivProtomodularHom_apply (n : ℕ) {M : Type w} {N : Type w'}
    [strM : (vnLanguage n).Structure M] [strN : (vnLanguage n).Structure N]
    (hM : (vnVariety n).Models M) (hN : (vnVariety n).Models N)
    (φ : M →[vnLanguage n] N) (x : M) : ⇑(vnHomEquivProtomodularHom n hM hN φ) x = φ x := (rfl)
/-- Evaluation of `(vnHomEquivProtomodularHom ...).symm`. -/
@[simp, grind =] theorem vnHomEquivProtomodularHom_symm_apply (n : ℕ) {M : Type w} {N : Type w'}
    [strM : (vnLanguage n).Structure M] [strN : (vnLanguage n).Structure N]
    (hM : (vnVariety n).Models M) (hN : (vnVariety n).Models N)
    (f : @ProtomodularHom n M N (vnModelEquivProtomodularAlgebra n M ⟨strM, hM⟩)
      (vnModelEquivProtomodularAlgebra n N ⟨strN, hN⟩)) (x : M) :
    ((vnHomEquivProtomodularHom n hM hN).symm f) x = f x := (rfl)

/-- Equivalence between `ProtomodularHom n M N` and `(M →[vnLanguage n] N)`. -/
def protomodularHomEquivVnHom (n : ℕ) (M : Type w) (N : Type w')
    [PM : ProtomodularAlgebra n M] [PN : ProtomodularAlgebra n N] :
    ProtomodularHom n M N ≃ @Language.Hom (vnLanguage n) M N
      (vnStructureOfProtomodularAlgebra n M) (vnStructureOfProtomodularAlgebra n N) := by
  let _ := vnStructureOfProtomodularAlgebra n M; let _ := vnStructureOfProtomodularAlgebra n N
  refine
    { toFun := fun f ↦
        { toFun := f
          map_fun' := fun {_} op x ↦ by
            cases op with
            | theta => exact f.map_theta (Fin.init x) (x (Fin.last n))
            | alpha i => exact f.map_alpha i (x 0) (x 1)
            | const i => exact f.map_const i
          map_rel' := fun r _ _ ↦ PEmpty.elim r }
      invFun := fun φ ↦ @ProtomodularHom.mk n M N PM PN φ
        (fun a b ↦ by
          have h := φ.map_fun VnFunc.theta (Fin.snoc a b)
          rw [fn_comp_snoc] at h
          change φ (PM.theta (Fin.init (Fin.snoc (α := fun _ : Fin (n + 1) ↦ M) a b))
              (Fin.snoc (α := fun _ : Fin (n + 1) ↦ M) a b (Fin.last n))) =
            PN.theta (Fin.init (Fin.snoc (α := fun _ : Fin (n + 1) ↦ N) (⇑φ ∘ a) (φ b)))
              (Fin.snoc (α := fun _ : Fin (n + 1) ↦ N) (⇑φ ∘ a) (φ b) (Fin.last n)) at h
          rwa [Fin.init_snoc, Fin.snoc_last, Fin.init_snoc, Fin.snoc_last] at h)
        (fun i a b ↦ φ.map_fun (VnFunc.alpha i) ![a, b])
        (fun i ↦ φ.map_fun (VnFunc.const i) Fin.elim0)
      left_inv := fun _ ↦ by ext _; rfl
      right_inv := fun _ ↦ by ext _; rfl }
/-- Evaluation of `protomodularHomEquivVnHom`. -/
@[simp, grind =] theorem protomodularHomEquivVnHom_apply (n : ℕ) (M : Type w) (N : Type w')
    [ProtomodularAlgebra n M] [ProtomodularAlgebra n N] (f : ProtomodularHom n M N) (x : M) :
    @DFunLike.coe (@Language.Hom (vnLanguage n) M N
      (vnStructureOfProtomodularAlgebra n M) (vnStructureOfProtomodularAlgebra n N)) M
      (fun _ ↦ N) (@Language.Hom.instFunLike (vnLanguage n) M N
        (vnStructureOfProtomodularAlgebra n M) (vnStructureOfProtomodularAlgebra n N))
      (protomodularHomEquivVnHom n M N f) x = f x := (rfl)
/-- Evaluation of `(protomodularHomEquivVnHom ...).symm`. -/
@[simp, grind =] theorem protomodularHomEquivVnHom_symm_apply (n : ℕ) (M : Type w) (N : Type w')
    [ProtomodularAlgebra n M] [ProtomodularAlgebra n N]
    (φ : @Language.Hom (vnLanguage n) M N
      (vnStructureOfProtomodularAlgebra n M) (vnStructureOfProtomodularAlgebra n N)) (x : M) :
    ((protomodularHomEquivVnHom n M N).symm φ) x =
      @DFunLike.coe (@Language.Hom (vnLanguage n) M N
        (vnStructureOfProtomodularAlgebra n M) (vnStructureOfProtomodularAlgebra n N)) M
        (fun _ ↦ N) (@Language.Hom.instFunLike (vnLanguage n) M N
          (vnStructureOfProtomodularAlgebra n M) (vnStructureOfProtomodularAlgebra n N))
        φ x := (rfl)

end SimplestVariety

end Papers.arxiv_2103_00278

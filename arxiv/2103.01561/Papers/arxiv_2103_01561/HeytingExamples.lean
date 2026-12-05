module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.IdealTermSets
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.PFilter
public import PaperLib.Order.Heyting.Subdirect

/-!
# Heyting Semilattices, Heyting Algebras, and Johnstone's Terms

Formalization of the Heyting semilattice and Heyting algebra examples in Section 1 (line 92) and
Section 3 (lines 546–547) of Dali Zangurashvili, *Ideals in BIT speciale varieties*
(`arXiv:2103.01561`), under standard Lean axioms:

- **Heyting semilattices**: Monteiro's equational axiomatization `heytingSemilatticeVariety`,
  meet-semilattice + Heyting adjunction characterization, Johnstone's binary BIT speciale terms
  `johnstoneUrsiniTerms` (`0 = ⊤`), pointedness (`heytingSemilatticeVariety_isPointed`), explicit
  semi-abelianity (`heytingSemilatticeVariety_isSemiAbelian`), and equivalence between `⊤`-ideals
  and order filters (`Order.IsPFilter`).
- **Heyting algebras**: extension `heytingAlgebraVariety` along `heytingSemilatticeToAlgebra`,
  full `HeytingAlgebra` model equivalence (`models_heytingAlgebraVariety_iff`), BIT speciale
  terms `heytingAlgebraUrsiniTerms`, non-pointedness and non-semi-abelianity
  (`not_isPointed_heytingAlgebraVariety`, `not_exists_isSemiAbelian_heytingAlgebraVariety`), and
  identification of `⊤`-ideals with `Order.IsPFilter`.

## Main declarations

- `Papers.«arxiv-2103.01561».heytingSemilatticeVariety`,
  `Papers.«arxiv-2103.01561».johnstoneUrsiniTerms`,
  `Papers.«arxiv-2103.01561».heytingSemilatticeVariety_satisfiesUrsiniTerms`,
  `Papers.«arxiv-2103.01561».heytingSemilatticeVariety_isPointed`,
  `Papers.«arxiv-2103.01561».heytingSemilatticeVariety_isSemiAbelian`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_heytingSemilatticeVariety_iff_isPFilter`.
- `Papers.«arxiv-2103.01561».heytingAlgebraVariety`,
  `Papers.«arxiv-2103.01561».models_heytingAlgebraVariety_iff`,
  `Papers.«arxiv-2103.01561».heytingAlgebraVariety_satisfiesUrsiniTerms`,
  `Papers.«arxiv-2103.01561».not_isPointed_heytingAlgebraVariety`,
  `Papers.«arxiv-2103.01561».not_exists_isSemiAbelian_heytingAlgebraVariety`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_heytingAlgebraVariety_iff_isPFilter`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`):
  - Section 1, line 92: semi-abelianity of Heyting semilattices vs. non-pointedness of Heyting
    algebras (`heytingSemilatticeVariety_isSemiAbelian`,
    `not_exists_isSemiAbelian_heytingAlgebraVariety`).
  - Section 3, lines 546–547: Johnstone's BIT speciale terms with `0 = ⊤`, and identification of
    `0`-ideals with filters (`isZeroIdeal_heytingSemilatticeVariety_iff_isPFilter`,
    `isZeroIdeal_heytingAlgebraVariety_iff_isPFilter`).
-/

public section

universe w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits

private theorem structure_ext {L : Language.{0, 0}} [L.IsAlgebraic] {M : Type w}
    {s₁ s₂ : L.Structure M}
    (hf : ∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → M),
      @Structure.funMap L M s₁ k f xs = @Structure.funMap L M s₂ k f xs) : s₁ = s₂ := by
  cases s₁; cases s₂; congr
  · funext k f xs; exact hf f xs
  · funext k r; exact isEmptyElim r

private theorem realize_mapFinEquation {L₁ L₂ : Language.{0, 0}} (φ : L₁ →ᴸ L₂) {V : L₁.Variety}
    {M : Type w} [L₂.Structure M] (hV : @Variety.Models L₁ V M (φ.reduct M))
    {e : L₁.FinEquation} (he : e ∈ V.equations) (v : Fin e.1 → M) :
    (mapFinEquation φ e).2.1.realize v = (mapFinEquation φ e).2.2.realize v := by
  have h0 := (@satisfiesEquation_iff L₁ M (φ.reduct M) (Fin e.1) e.2.1 e.2.2).mp
    ((@Variety.models_iff L₁ V M (φ.reduct M)).mp hV e he) v
  have hr {α : Type} (t : L₁.Term α) (u : α → M) :
      (φ.onTerm t).realize u = @Term.realize L₁ M (φ.reduct M) α u t := by
    induction t with
    | var _ => rfl
    | func f ts ih => simp only [LHom.onTerm, Term.realize_func, ih]; rfl
  exact (hr e.2.1 v).trans (h0.trans (hr e.2.2 v).symm)

/-! ### Heyting Semilattices, Heyting Algebras, and Johnstone's Terms (Lines 546–547) -/

section HeytingVarieties

/-- Function symbols `{⊤, ⊓, ⇨}` for Heyting semilattices. -/
inductive HeytingSemilatticeFunc : ℕ → Type
  /-- Top constant `⊤`. -/ | top : HeytingSemilatticeFunc 0
  /-- Binary meet `⊓`. -/ | inf : HeytingSemilatticeFunc 2
  /-- Binary Heyting implication `⇨`. -/ | himp : HeytingSemilatticeFunc 2

/-- Algebraic language `{⊤, ⊓, ⇨}` of Heyting semilattices. -/
@[expose] def heytingSemilatticeLang : Language.{0, 0} :=
  { Functions := HeytingSemilatticeFunc, Relations := fun _ ↦ Empty }

local instance instIsAlgebraicHeytingSemilatticeLang : heytingSemilatticeLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Top constant term `⊤` in `heytingSemilatticeLang`. -/
@[expose] def heytingSemilatticeTopTerm {α : Type*} : heytingSemilatticeLang.Term α :=
  Term.func HeytingSemilatticeFunc.top Fin.elim0
/-- Meet term `t₁ ⊓ t₂` in `heytingSemilatticeLang`. -/
@[expose] def heytingSemilatticeInfTerm {α : Type*} (t₁ t₂ : heytingSemilatticeLang.Term α) :
    heytingSemilatticeLang.Term α := Term.func HeytingSemilatticeFunc.inf ![t₁, t₂]
/-- Implication term `t₁ ⇨ t₂` in `heytingSemilatticeLang`. -/
@[expose] def heytingSemilatticeHimpTerm {α : Type*} (t₁ t₂ : heytingSemilatticeLang.Term α) :
    heytingSemilatticeLang.Term α := Term.func HeytingSemilatticeFunc.himp ![t₁, t₂]

private def hsTop (S : Type w) [heytingSemilatticeLang.Structure S] : S :=
  Structure.funMap (L := heytingSemilatticeLang) .top Fin.elim0
private def hsInf {S : Type w} [heytingSemilatticeLang.Structure S] (x y : S) : S :=
  Structure.funMap (L := heytingSemilatticeLang) .inf ![x, y]
private def hsHimp {S : Type w} [heytingSemilatticeLang.Structure S] (x y : S) : S :=
  Structure.funMap (L := heytingSemilatticeLang) .himp ![x, y]
private theorem funMap_hsTop {S : Type w} [heytingSemilatticeLang.Structure S] (xs : Fin 0 → S) :
    Structure.funMap (L := heytingSemilatticeLang) .top xs = hsTop S :=
  congrArg _ (Subsingleton.elim xs Fin.elim0)
private theorem funMap_hsInf {S : Type w} [heytingSemilatticeLang.Structure S] (xs : Fin 2 → S) :
    Structure.funMap (L := heytingSemilatticeLang) .inf xs = hsInf (xs 0) (xs 1) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
private theorem funMap_hsHimp {S : Type w} [heytingSemilatticeLang.Structure S] (xs : Fin 2 → S) :
    Structure.funMap (L := heytingSemilatticeLang) .himp xs = hsHimp (xs 0) (xs 1) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
@[simp] private theorem realize_hsTop {S : Type w} [heytingSemilatticeLang.Structure S]
    {α : Type*} (v : α → S) :
    (heytingSemilatticeTopTerm : heytingSemilatticeLang.Term α).realize v = hsTop S :=
  funMap_hsTop _
@[simp] private theorem realize_hsInf {S : Type w} [heytingSemilatticeLang.Structure S]
    {α : Type*} (t₁ t₂ : heytingSemilatticeLang.Term α) (v : α → S) :
    (heytingSemilatticeInfTerm t₁ t₂).realize v = hsInf (t₁.realize v) (t₂.realize v) :=
  funMap_hsInf _
@[simp] private theorem realize_hsHimp {S : Type w} [heytingSemilatticeLang.Structure S]
    {α : Type*} (t₁ t₂ : heytingSemilatticeLang.Term α) (v : α → S) :
    (heytingSemilatticeHimpTerm t₁ t₂).realize v = hsHimp (t₁.realize v) (t₂.realize v) :=
  funMap_hsHimp _
@[simp] private theorem closedEval_hsTop (S : Type w) [heytingSemilatticeLang.Structure S] :
    closedEval heytingSemilatticeTopTerm S = hsTop S := by
  rw [closedEval_def]; exact realize_hsTop Empty.elim

/-- Monteiro's eight equational axioms for Heyting (implicative) meet-semilattices. -/
inductive HeytingSemilatticeAxiom : Type
  /-- `(x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)`. -/ | infAssoc
  /-- `x ⊓ y = y ⊓ x`. -/ | infComm
  /-- `x ⊓ x = x`. -/ | infIdem
  /-- `x ⊓ ⊤ = x`. -/ | infTop
  /-- `x ⇨ x = ⊤`. -/ | himpSelf
  /-- `x ⊓ (x ⇨ y) = x ⊓ y`. -/ | infHimp
  /-- `y ⊓ (x ⇨ y) = y`. -/ | rightInfHimp
  /-- `x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z)`. -/ | himpInf

/-- Convert a `HeytingSemilatticeAxiom` to its `FinEquation` over `heytingSemilatticeLang`. -/
def HeytingSemilatticeAxiom.toFinEquation :
    HeytingSemilatticeAxiom → heytingSemilatticeLang.FinEquation
  | .infAssoc => ⟨3, heytingSemilatticeInfTerm (heytingSemilatticeInfTerm (Term.var 0)
      (Term.var 1)) (Term.var 2), heytingSemilatticeInfTerm (Term.var 0)
      (heytingSemilatticeInfTerm (Term.var 1) (Term.var 2))⟩
  | .infComm => ⟨2, heytingSemilatticeInfTerm (Term.var 0) (Term.var 1),
      heytingSemilatticeInfTerm (Term.var 1) (Term.var 0)⟩
  | .infIdem => ⟨1, heytingSemilatticeInfTerm (Term.var 0) (Term.var 0), Term.var 0⟩
  | .infTop => ⟨1, heytingSemilatticeInfTerm (Term.var 0) heytingSemilatticeTopTerm, Term.var 0⟩
  | .himpSelf =>
      ⟨1, heytingSemilatticeHimpTerm (Term.var 0) (Term.var 0), heytingSemilatticeTopTerm⟩
  | .infHimp => ⟨2, heytingSemilatticeInfTerm (Term.var 0)
      (heytingSemilatticeHimpTerm (Term.var 0) (Term.var 1)),
      heytingSemilatticeInfTerm (Term.var 0) (Term.var 1)⟩
  | .rightInfHimp => ⟨2, heytingSemilatticeInfTerm (Term.var 1)
      (heytingSemilatticeHimpTerm (Term.var 0) (Term.var 1)), Term.var 1⟩
  | .himpInf => ⟨3, heytingSemilatticeHimpTerm (Term.var 0)
      (heytingSemilatticeInfTerm (Term.var 1) (Term.var 2)), heytingSemilatticeInfTerm
      (heytingSemilatticeHimpTerm (Term.var 0) (Term.var 1))
      (heytingSemilatticeHimpTerm (Term.var 0) (Term.var 2))⟩

/-- Equational variety of Heyting semilattices over `heytingSemilatticeLang`. -/
def heytingSemilatticeVariety : heytingSemilatticeLang.Variety :=
  ⟨Set.range HeytingSemilatticeAxiom.toFinEquation⟩
theorem heytingSemilatticeVariety_def :
    heytingSemilatticeVariety = ⟨Set.range HeytingSemilatticeAxiom.toFinEquation⟩ := by rfl

/-- Canonical `heytingSemilatticeLang` structure on any `[GeneralizedHeytingAlgebra A]`. -/
@[expose, instance_reducible]
def heytingSemilatticeStructure (A : Type w) [GeneralizedHeytingAlgebra A] :
    heytingSemilatticeLang.Structure A where
  funMap {k} f xs :=
    match k, f with | _, .top => ⊤ | _, .inf => xs 0 ⊓ xs 1 | _, .himp => xs 0 ⇨ xs 1
  RelMap r := r.elim

/-- Every `[GeneralizedHeytingAlgebra A]` models `heytingSemilatticeVariety`. -/
theorem models_heytingSemilatticeVariety_of_generalizedHeytingAlgebra (A : Type w)
    [GeneralizedHeytingAlgebra A] :
    @Variety.Models heytingSemilatticeLang heytingSemilatticeVariety A
      (heytingSemilatticeStructure A) := by
  let _ : heytingSemilatticeLang.Structure A := heytingSemilatticeStructure A
  rw [Variety.models_iff, heytingSemilatticeVariety_def]; rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [HeytingSemilatticeAxiom.toFinEquation, satisfiesEquation_iff]
  · intro (v : Fin 3 → A); change (v 0 ⊓ v 1) ⊓ v 2 = v 0 ⊓ (v 1 ⊓ v 2); exact inf_assoc _ _ _
  · intro (v : Fin 2 → A); change v 0 ⊓ v 1 = v 1 ⊓ v 0; exact inf_comm _ _
  · intro (v : Fin 1 → A); change v 0 ⊓ v 0 = v 0; exact inf_idem _
  · intro (v : Fin 1 → A); change v 0 ⊓ ⊤ = v 0; exact inf_top_eq _
  · intro (v : Fin 1 → A); change v 0 ⇨ v 0 = ⊤; exact himp_self
  · intro (v : Fin 2 → A); change v 0 ⊓ (v 0 ⇨ v 1) = v 0 ⊓ v 1; exact inf_himp_self _ _
  · intro (v : Fin 2 → A); change v 1 ⊓ (v 0 ⇨ v 1) = v 1; exact inf_eq_left.mpr le_himp
  · intro (v : Fin 3 → A); change v 0 ⇨ (v 1 ⊓ v 2) = (v 0 ⇨ v 1) ⊓ (v 0 ⇨ v 2)
    exact himp_inf_distrib _ _ _

/-- Every `[HeytingAlgebra A]` models `heytingSemilatticeVariety`. -/
theorem models_heytingSemilatticeVariety_of_heytingAlgebra (A : Type w) [HeytingAlgebra A] :
    @Variety.Models heytingSemilatticeLang heytingSemilatticeVariety A
      (heytingSemilatticeStructure A) :=
  models_heytingSemilatticeVariety_of_generalizedHeytingAlgebra A

private theorem hs_ax {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (ax : HeytingSemilatticeAxiom)
    (v : Fin ax.toFinEquation.1 → S) :
    ax.toFinEquation.2.1.realize v = ax.toFinEquation.2.2.realize v :=
  satisfiesEquation_iff.mp ((Variety.models_iff _ _).mp hS _ ⟨ax, rfl⟩) v
private theorem hs_inf_assoc {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x y z : S) :
    hsInf (hsInf x y) z = hsInf x (hsInf y z) := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .infAssoc ![x, y, z]
private theorem hs_inf_comm {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x y : S) : hsInf x y = hsInf y x := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .infComm ![x, y]
private theorem hs_inf_idem {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x : S) : hsInf x x = x := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .infIdem ![x]
private theorem hs_inf_top {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x : S) : hsInf x (hsTop S) = x := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .infTop ![x]
private theorem hs_top_inf {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x : S) : hsInf (hsTop S) x = x :=
  (hs_inf_comm hS _ _).trans (hs_inf_top hS x)
private theorem hs_himp_self {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x : S) : hsHimp x x = hsTop S := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .himpSelf ![x]
private theorem hs_inf_himp {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x y : S) :
    hsInf x (hsHimp x y) = hsInf x y := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .infHimp ![x, y]
private theorem hs_right_inf_himp {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x y : S) : hsInf y (hsHimp x y) = y := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .rightInfHimp ![x, y]
private theorem hs_himp_inf {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x y z : S) :
    hsHimp x (hsInf y z) = hsInf (hsHimp x y) (hsHimp x z) := by
  simpa [HeytingSemilatticeAxiom.toFinEquation] using hs_ax hS .himpInf ![x, y, z]
private theorem hs_himp_self_inf {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x w : S) :
    hsHimp x (hsInf x w) = hsHimp x w := by
  rw [hs_himp_inf hS, hs_himp_self hS, hs_top_inf hS]
private theorem hs_top_himp {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (x : S) : hsHimp (hsTop S) x = x :=
  (hs_top_inf hS (hsHimp (hsTop S) x)).symm.trans
    ((hs_inf_himp hS (hsTop S) x).trans (hs_top_inf hS x))

private theorem hs_adjunction_eq {S : Type w} [heytingSemilatticeLang.Structure S]
    (hS : heytingSemilatticeVariety.Models S) (z x y : S) :
    hsInf z (hsHimp x y) = z ↔ hsInf (hsInf z x) y = hsInf z x := by
  refine ⟨fun hz ↦ ?_, fun hzx ↦ ?_⟩
  · have h1 : hsInf z x = hsInf z (hsInf x y) := by
      rw [← hz, hs_inf_assoc hS, hs_inf_comm hS (hsHimp x y) x, hs_inf_himp hS, hz]
    rw [h1, hs_inf_assoc hS, hs_inf_assoc hS x y y, hs_inf_idem hS]
  · have hx : hsInf x z = hsInf x (hsInf z y) := by
      rw [hs_inf_comm hS x z, ← hzx, hs_inf_comm hS z x, hs_inf_assoc hS]
    have hh : hsHimp x z = hsInf (hsHimp x z) (hsHimp x y) :=
      (hs_himp_self_inf hS x z).symm.trans (by rw [hx, hs_himp_self_inf hS, hs_himp_inf hS])
    calc hsInf z (hsHimp x y)
        = hsInf (hsInf z (hsHimp x z)) (hsHimp x y) := by rw [hs_right_inf_himp hS]
      _ = hsInf z (hsHimp x z) := by rw [hs_inf_assoc hS, ← hh]
      _ = z := hs_right_inf_himp hS x z

/-- Every model `S` of `heytingSemilatticeVariety` carries a `SemilatticeInf S` (`a ≤ b` iff
`a ⊓ b = a`) with `OrderTop S` satisfying the Heyting adjunction `z ≤ x ⇨ y ↔ z ⊓ x ≤ y`. -/
theorem exists_semilatticeInf_adjunction_of_models_heytingSemilatticeVariety {S : Type w}
    [str : heytingSemilatticeLang.Structure S] (hS : heytingSemilatticeVariety.Models S) :
    ∃ (instInf : SemilatticeInf S) (instTop : @OrderTop S instInf.toLE) (instHimp : HImp S),
      (∀ x y : S, @Min.min S instInf.toMin x y =
        @Structure.funMap heytingSemilatticeLang S str 2 .inf ![x, y]) ∧
      (@Top.top S instTop.toTop =
        @Structure.funMap heytingSemilatticeLang S str 0 .top Fin.elim0) ∧
      (∀ x y : S, @HImp.himp S instHimp x y =
        @Structure.funMap heytingSemilatticeLang S str 2 .himp ![x, y]) ∧
      (∀ a b : S, @LE.le S instInf.toLE a b ↔ @Min.min S instInf.toMin a b = a) ∧
      (∀ z x y : S, @LE.le S instInf.toLE z (@HImp.himp S instHimp x y) ↔
        @LE.le S instInf.toLE (@Min.min S instInf.toMin z x) y) := by
  let _ : Min S := ⟨hsInf⟩
  let instInf : SemilatticeInf S := SemilatticeInf.mk' (hs_inf_comm hS) (hs_inf_assoc hS)
    (hs_inf_idem hS)
  let _ : SemilatticeInf S := instInf
  let instTop : OrderTop S := { top := hsTop S, le_top := fun a ↦ inf_eq_left.mp (hs_inf_top hS a) }
  refine ⟨instInf, instTop, ⟨hsHimp⟩, fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ inf_eq_left.symm, fun z x y ↦ ?_⟩
  rw [← inf_eq_left, ← inf_eq_left]; exact hs_adjunction_eq hS z x y

/-- Johnstone's binary BIT speciale (Ursini) terms for Heyting semilattices (line 546):
`0 = ⊤`, `α₀(x, y) = x ⇨ y`, `α₁(x, y) = ((x ⇨ y) ⇨ y) ⇨ x`, `θ(z₀, z₁, y) = (z₀ ⇨ y) ⊓ z₁`. -/
@[expose] def johnstoneUrsiniTerms : heytingSemilatticeLang.UrsiniTerms where
  arity := 2
  zero := heytingSemilatticeTopTerm
  alpha i := match i with
    | ⟨0, _⟩ => heytingSemilatticeHimpTerm (Term.var 0) (Term.var 1)
    | ⟨1, _⟩ => heytingSemilatticeHimpTerm (heytingSemilatticeHimpTerm
        (heytingSemilatticeHimpTerm (Term.var 0) (Term.var 1)) (Term.var 1)) (Term.var 0)
  theta := heytingSemilatticeInfTerm
    (heytingSemilatticeHimpTerm (Term.var 0) (Term.var 2)) (Term.var 1)
@[simp, grind =] theorem johnstoneUrsiniTerms_arity : johnstoneUrsiniTerms.arity = 2 := rfl
@[simp, grind =] theorem johnstoneUrsiniTerms_zero :
    johnstoneUrsiniTerms.zero = heytingSemilatticeTopTerm := rfl

private theorem evalAlpha_johnstone_zero {S : Type w} [heytingSemilatticeLang.Structure S]
    (x y : S) : johnstoneUrsiniTerms.evalAlpha ⟨0, Nat.zero_lt_two⟩ x y = hsHimp x y := by
  rw [UrsiniTerms.evalAlpha_def]; exact funMap_hsHimp _
private theorem evalAlpha_johnstone_one {S : Type w} [heytingSemilatticeLang.Structure S]
    (x y : S) :
    johnstoneUrsiniTerms.evalAlpha ⟨1, Nat.one_lt_two⟩ x y =
      hsHimp (hsHimp (hsHimp x y) y) x := by
  rw [UrsiniTerms.evalAlpha_def]; simp [johnstoneUrsiniTerms]
private theorem evalTheta_johnstone {S : Type w} [heytingSemilatticeLang.Structure S]
    (h : Fin johnstoneUrsiniTerms.arity → S) (y : S) :
    johnstoneUrsiniTerms.evalTheta h y =
      hsInf (hsHimp (h ⟨0, Nat.zero_lt_two⟩) y) (h ⟨1, Nat.one_lt_two⟩) := by
  rw [UrsiniTerms.evalTheta_def]; simp [johnstoneUrsiniTerms]; rfl

/-- **Johnstone's Theorem**: `heytingSemilatticeVariety` is BIT speciale with `0 = ⊤` via
`johnstoneUrsiniTerms`. -/
theorem heytingSemilatticeVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms heytingSemilatticeVariety johnstoneUrsiniTerms := by
  rw [satisfiesUrsiniTerms_iff]; intro S _ hS; rw [UrsiniTerms.holdsIn_iff]
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · rw [UrsiniTerms.evalZero_def, johnstoneUrsiniTerms_zero, closedEval_hsTop]
    match i with
    | ⟨0, _⟩ => rw [evalAlpha_johnstone_zero]; exact hs_himp_self hS x
    | ⟨1, _⟩ => rw [evalAlpha_johnstone_one, hs_himp_self hS, hs_top_himp hS, hs_himp_self hS]
  · rw [evalTheta_johnstone, evalAlpha_johnstone_zero, evalAlpha_johnstone_one, hs_inf_himp hS,
      hs_inf_comm hS]
    refine (hs_adjunction_eq hS x (hsHimp x y) y).mpr ?_
    rw [hs_inf_himp hS, hs_inf_assoc hS, hs_inf_idem hS]

/-- `heytingSemilatticeVariety` is pointed at `⊤` (`⊤ ⊓ ⊤ = ⊤`, `⊤ ⇨ ⊤ = ⊤`). -/
theorem heytingSemilatticeVariety_isPointed :
    heytingSemilatticeVariety.IsPointed johnstoneUrsiniTerms.zero := by
  rw [Variety.isPointed_iff]; intro d S _ hS
  rw [closedEval_def, johnstoneUrsiniTerms_zero, closedEval_hsTop]
  induction d with
  | var e => exact e.elim
  | func f ts ih =>
    cases f with
    | top => exact funMap_hsTop _
    | inf =>
      change Structure.funMap (L := heytingSemilatticeLang) .inf _ = hsTop S
      rw [funMap_hsInf, ih 0, ih 1, hs_inf_idem hS]
    | himp =>
      change Structure.funMap (L := heytingSemilatticeLang) .himp _ = hsTop S
      rw [funMap_hsHimp, ih 0, ih 1, hs_himp_self hS]

/-- `heytingSemilatticeVariety` is semi-abelian (Section 1, line 92). -/
theorem heytingSemilatticeVariety_isSemiAbelian :
    @IsSemiAbelian (Variety.ModelCat.{0, 0, w} heytingSemilatticeVariety) _
      heytingSemilatticeVariety_isPointed.hasZeroMorphisms :=
  heytingSemilatticeVariety_isPointed.isSemiAbelian.{0, 0, w}
    heytingSemilatticeVariety_satisfiesUrsiniTerms

/-- Existential witness that `Variety.ModelCat.{0, 0, w} heytingSemilatticeVariety` is
semi-abelian. -/
theorem exists_isSemiAbelian_heytingSemilatticeVariety :
    ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} heytingSemilatticeVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} heytingSemilatticeVariety) _ hz :=
  ⟨heytingSemilatticeVariety_isPointed.hasZeroMorphisms, heytingSemilatticeVariety_isSemiAbelian⟩

private def pfilterCongruenceHeytingSemilattice {S : Type w} [GeneralizedHeytingAlgebra S]
    (F : Order.PFilter S) :
    @Language.Congruence heytingSemilatticeLang S (heytingSemilatticeStructure S) := by
  let _ : heytingSemilatticeLang.Structure S := heytingSemilatticeStructure S
  have htrans {a b c : S} (hab : a ⇨ b ∈ F) (hbc : b ⇨ c ∈ F) : a ⇨ c ∈ F :=
    F.mem_of_le (le_himp_iff.mpr himp_inf_himp_inf_le) (F.inf_mem hbc hab)
  have hinf {a₁ a₂ b₁ b₂ : S} (ha : a₁ ⇨ a₂ ∈ F) (hb : b₁ ⇨ b₂ ∈ F) :
      (a₁ ⊓ b₁) ⇨ (a₂ ⊓ b₂) ∈ F := by
    rw [himp_inf_distrib]
    exact F.inf_mem
      (F.mem_of_le (le_himp_iff.mpr ((inf_le_inf_left _ inf_le_left).trans himp_inf_le)) ha)
      (F.mem_of_le (le_himp_iff.mpr ((inf_le_inf_left _ inf_le_right).trans himp_inf_le)) hb)
  have hhimp {a₁ a₂ b₁ b₂ : S} (ha : a₂ ⇨ a₁ ∈ F) (hb : b₁ ⇨ b₂ ∈ F) :
      (a₁ ⇨ b₁) ⇨ (a₂ ⇨ b₂) ∈ F := by
    refine F.mem_of_le (le_himp_iff.mpr (le_himp_iff.mpr ?_)) (F.inf_mem hb ha)
    calc (((b₁ ⇨ b₂) ⊓ (a₂ ⇨ a₁)) ⊓ (a₁ ⇨ b₁)) ⊓ a₂
        = (b₁ ⇨ b₂) ⊓ ((a₁ ⇨ b₁) ⊓ ((a₂ ⇨ a₁) ⊓ a₂)) := by ac_rfl
      _ ≤ (b₁ ⇨ b₂) ⊓ ((a₁ ⇨ b₁) ⊓ a₁) := inf_le_inf_left _ (inf_le_inf_left _ himp_inf_le)
      _ ≤ (b₁ ⇨ b₂) ⊓ b₁ := inf_le_inf_left _ himp_inf_le
      _ ≤ b₂ := himp_inf_le
  exact
    { r := fun a b ↦ a ⇨ b ∈ F ∧ b ⇨ a ∈ F
      iseqv := { refl := fun _ ↦ by simp [F.top_mem], symm := fun h ↦ h.symm,
                 trans := fun h₁ h₂ ↦ ⟨htrans h₁.1 h₂.1, htrans h₂.2 h₁.2⟩ }
      fun_equiv' := fun {k} f {a b} hab ↦ by
        cases f with
        | top => change (⊤ : S) ⇨ ⊤ ∈ F ∧ (⊤ : S) ⇨ ⊤ ∈ F; simp [F.top_mem]
        | inf => exact ⟨hinf (hab 0).1 (hab 1).1, hinf (hab 0).2 (hab 1).2⟩
        | himp => exact ⟨hhimp (hab 0).2 (hab 1).1, hhimp (hab 0).1 (hab 1).2⟩ }

/-- In `heytingSemilatticeVariety`, the `⊤`-ideals of `[GeneralizedHeytingAlgebra S]` are
precisely the order filters (`Order.IsPFilter F`). -/
theorem isZeroIdeal_heytingSemilatticeVariety_iff_isPFilter (S : Type w)
    [GeneralizedHeytingAlgebra S] (F : Set S) :
    @Variety.IsZeroIdeal heytingSemilatticeLang S (heytingSemilatticeStructure S)
      heytingSemilatticeVariety johnstoneUrsiniTerms.zero F ↔ Order.IsPFilter F := by
  let _ : heytingSemilatticeLang.Structure S := heytingSemilatticeStructure S
  have hMod : heytingSemilatticeVariety.Models S :=
    models_heytingSemilatticeVariety_of_generalizedHeytingAlgebra S
  refine ⟨fun hF ↦ ?_, fun hPF ↦ ?_⟩
  · have hInfClosed := (closedSet_funIdealSplitTerm_iff HeytingSemilatticeFunc.inf F).mp
      (hF.closed (isIdealTerm_funIdealSplitTerm heytingSemilatticeVariety_isPointed .inf))
    let θ := johnstoneUrsiniTerms.idealCongruence heytingSemilatticeVariety_satisfiesUrsiniTerms
      hMod hF
    have hker : θ.kerClass johnstoneUrsiniTerms.zero = F :=
      johnstoneUrsiniTerms.kerClass_idealCongruence heytingSemilatticeVariety_satisfiesUrsiniTerms
        hMod hF
    have hctop : closedEval johnstoneUrsiniTerms.zero S = ⊤ := by
      rw [johnstoneUrsiniTerms_zero, closedEval_hsTop]; rfl
    refine Order.IsPFilter.of_def hF.nonempty (fun a ha b hb ↦ ?_) (fun {a b} hab ha ↦ ?_)
    · exact ⟨a ⊓ b, hInfClosed ![a, b] fun j ↦ by fin_cases j <;> assumption,
        inf_le_left, inf_le_right⟩
    · have haθ : θ a ⊤ := by rw [← hctop, ← Congruence.mem_kerClass_iff, hker]; exact ha
      have hcong := θ.fun_equiv (x := ![a, b]) (y := ![⊤, b]) HeytingSemilatticeFunc.inf
        fun j ↦ by fin_cases j; exacts [haθ, θ.refl b]
      have h1 : Structure.funMap (L := heytingSemilatticeLang) .inf ![a, b] = a ⊓ b := rfl
      have h2 : Structure.funMap (L := heytingSemilatticeLang) .inf ![⊤, b] = ⊤ ⊓ b := rfl
      rw [h1, h2, inf_eq_left.mpr hab, top_inf_eq] at hcong
      rw [← hker, Congruence.mem_kerClass_iff, hctop]; exact θ.trans (θ.symm hcong) haθ
  · rw [heytingSemilatticeVariety_satisfiesUrsiniTerms.isZeroIdeal_iff_exists_congruence hMod F]
    let P : Order.PFilter S := hPF.toPFilter
    refine ⟨pfilterCongruenceHeytingSemilattice P, ?_⟩
    ext a; rw [Congruence.mem_kerClass_iff, johnstoneUrsiniTerms_zero, closedEval_hsTop]
    change a ⇨ ⊤ ∈ F ∧ ⊤ ⇨ a ∈ F ↔ a ∈ F
    have htopF : (⊤ : S) ∈ F := P.top_mem; simp [htopF]

/-- Function symbols `{⊤, ⊥, ⊓, ⊔, ⇨}` for Heyting algebras. -/
inductive HeytingAlgebraFunc : ℕ → Type
  /-- Top constant `⊤`. -/ | top : HeytingAlgebraFunc 0
  /-- Bottom constant `⊥`. -/ | bot : HeytingAlgebraFunc 0
  /-- Binary meet `⊓`. -/ | inf : HeytingAlgebraFunc 2
  /-- Binary join `⊔`. -/ | sup : HeytingAlgebraFunc 2
  /-- Binary Heyting implication `⇨`. -/ | himp : HeytingAlgebraFunc 2

/-- Algebraic language `{⊤, ⊥, ⊓, ⊔, ⇨}` of Heyting algebras. -/
@[expose] def heytingAlgebraLang : Language.{0, 0} :=
  { Functions := HeytingAlgebraFunc, Relations := fun _ ↦ Empty }
local instance instIsAlgebraicHeytingAlgebraLang : heytingAlgebraLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Language inclusion `heytingSemilatticeLang →ᴸ heytingAlgebraLang`. -/
@[expose] def heytingSemilatticeToAlgebra : heytingSemilatticeLang →ᴸ heytingAlgebraLang where
  onFunction {k} f := match k, f with | _, .top => .top | _, .inf => .inf | _, .himp => .himp
  onRelation {_} r := r.elim

private def haBotTerm {α : Type*} : heytingAlgebraLang.Term α :=
  Term.func HeytingAlgebraFunc.bot Fin.elim0
private def haInfTerm {α : Type*} (t₁ t₂ : heytingAlgebraLang.Term α) :
    heytingAlgebraLang.Term α := Term.func HeytingAlgebraFunc.inf ![t₁, t₂]
private def haSupTerm {α : Type*} (t₁ t₂ : heytingAlgebraLang.Term α) :
    heytingAlgebraLang.Term α := Term.func HeytingAlgebraFunc.sup ![t₁, t₂]

/-- Join-semilattice, absorption, and bottom axioms extending Heyting semilattices to Heyting
algebras. -/
inductive HeytingAlgebraExtraAxiom : Type
  /-- `(x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)`. -/ | supAssoc
  /-- `x ⊔ y = y ⊔ x`. -/ | supComm
  /-- `x ⊔ (x ⊓ y) = x`. -/ | supInfSelf
  /-- `x ⊓ (x ⊔ y) = x`. -/ | infSupSelf
  /-- `⊥ ⊔ x = x`. -/ | botSup

/-- Convert a `HeytingAlgebraExtraAxiom` to its `FinEquation` over `heytingAlgebraLang`. -/
def HeytingAlgebraExtraAxiom.toFinEquation :
    HeytingAlgebraExtraAxiom → heytingAlgebraLang.FinEquation
  | .supAssoc => ⟨3, haSupTerm (haSupTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      haSupTerm (Term.var 0) (haSupTerm (Term.var 1) (Term.var 2))⟩
  | .supComm => ⟨2, haSupTerm (Term.var 0) (Term.var 1), haSupTerm (Term.var 1) (Term.var 0)⟩
  | .supInfSelf => ⟨2, haSupTerm (Term.var 0) (haInfTerm (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .infSupSelf => ⟨2, haInfTerm (Term.var 0) (haSupTerm (Term.var 0) (Term.var 1)), Term.var 0⟩
  | .botSup => ⟨1, haSupTerm haBotTerm (Term.var 0), Term.var 0⟩

/-- Equational variety of Heyting algebras over `heytingAlgebraLang`. -/
def heytingAlgebraVariety : heytingAlgebraLang.Variety :=
  ⟨(mapFinEquation heytingSemilatticeToAlgebra '' heytingSemilatticeVariety.equations) ∪
    Set.range HeytingAlgebraExtraAxiom.toFinEquation⟩
theorem heytingAlgebraVariety_def :
    heytingAlgebraVariety =
      ⟨(mapFinEquation heytingSemilatticeToAlgebra '' heytingSemilatticeVariety.equations) ∪
        Set.range HeytingAlgebraExtraAxiom.toFinEquation⟩ := by rfl

/-- `heytingAlgebraVariety` is a variety extension of `heytingSemilatticeVariety` along
`heytingSemilatticeToAlgebra`. -/
theorem heytingSemilatticeToAlgebra_isVarietyExtension :
    IsVarietyExtension heytingSemilatticeToAlgebra heytingSemilatticeVariety
      heytingAlgebraVariety := by
  rw [isVarietyExtension_iff]; exact fun e he ↦ Or.inl ⟨e, he, rfl⟩

/-- Canonical `heytingAlgebraLang` structure on any `[HeytingAlgebra A]`. -/
@[expose, instance_reducible]
def heytingAlgebraStructure (A : Type w) [HeytingAlgebra A] : heytingAlgebraLang.Structure A where
  funMap {k} f xs := match k, f with
    | _, .top => ⊤ | _, .bot => ⊥
    | _, .inf => xs 0 ⊓ xs 1 | _, .sup => xs 0 ⊔ xs 1 | _, .himp => xs 0 ⇨ xs 1
  RelMap r := r.elim

private theorem reduct_heytingAlgebraStructure (A : Type w) [HeytingAlgebra A] :
    @LHom.reduct _ _ heytingSemilatticeToAlgebra A (heytingAlgebraStructure A) =
      heytingSemilatticeStructure A :=
  structure_ext fun f _ ↦ by cases f <;> rfl

/-- Every `[HeytingAlgebra A]` models `heytingAlgebraVariety`. -/
theorem models_heytingAlgebraVariety_of_heytingAlgebra (A : Type w) [HeytingAlgebra A] :
    @Variety.Models heytingAlgebraLang heytingAlgebraVariety A (heytingAlgebraStructure A) := by
  let _ : heytingAlgebraLang.Structure A := heytingAlgebraStructure A
  rw [Variety.models_iff, heytingAlgebraVariety_def]
  rintro e (⟨e₀, he₀, rfl⟩ | ⟨ax, rfl⟩)
  · rw [satisfiesEquation_iff]; intro v
    refine realize_mapFinEquation heytingSemilatticeToAlgebra (V := heytingSemilatticeVariety) ?_
      he₀ v
    rw [reduct_heytingAlgebraStructure]; exact models_heytingSemilatticeVariety_of_heytingAlgebra A
  · cases ax <;> rw [HeytingAlgebraExtraAxiom.toFinEquation, satisfiesEquation_iff]
    · intro (v : Fin 3 → A); change (v 0 ⊔ v 1) ⊔ v 2 = v 0 ⊔ (v 1 ⊔ v 2); exact sup_assoc _ _ _
    · intro (v : Fin 2 → A); change v 0 ⊔ v 1 = v 1 ⊔ v 0; exact sup_comm _ _
    · intro (v : Fin 2 → A); change v 0 ⊔ (v 0 ⊓ v 1) = v 0; exact sup_inf_self
    · intro (v : Fin 2 → A); change v 0 ⊓ (v 0 ⊔ v 1) = v 0; exact inf_sup_self
    · intro (v : Fin 1 → A); change ⊥ ⊔ v 0 = v 0; exact bot_sup_eq _

private def haTop (A : Type w) [heytingAlgebraLang.Structure A] : A :=
  Structure.funMap (L := heytingAlgebraLang) .top Fin.elim0
private def haBot (A : Type w) [heytingAlgebraLang.Structure A] : A :=
  Structure.funMap (L := heytingAlgebraLang) .bot Fin.elim0
private def haInf {A : Type w} [heytingAlgebraLang.Structure A] (x y : A) : A :=
  Structure.funMap (L := heytingAlgebraLang) .inf ![x, y]
private def haSup {A : Type w} [heytingAlgebraLang.Structure A] (x y : A) : A :=
  Structure.funMap (L := heytingAlgebraLang) .sup ![x, y]
private def haHimp {A : Type w} [heytingAlgebraLang.Structure A] (x y : A) : A :=
  Structure.funMap (L := heytingAlgebraLang) .himp ![x, y]
@[simp] private theorem realize_haBotTerm {A : Type w} [heytingAlgebraLang.Structure A]
    {α : Type*} (v : α → A) : (haBotTerm : heytingAlgebraLang.Term α).realize v = haBot A :=
  congrArg _ (Subsingleton.elim _ Fin.elim0)
@[simp] private theorem realize_haInfTerm {A : Type w} [heytingAlgebraLang.Structure A]
    {α : Type*} (t₁ t₂ : heytingAlgebraLang.Term α) (v : α → A) :
    (haInfTerm t₁ t₂).realize v = haInf (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
@[simp] private theorem realize_haSupTerm {A : Type w} [heytingAlgebraLang.Structure A]
    {α : Type*} (t₁ t₂ : heytingAlgebraLang.Term α) (v : α → A) :
    (haSupTerm t₁ t₂).realize v = haSup (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

/-- Full model characterization for `heytingAlgebraVariety`: a `heytingAlgebraLang.Structure A`
models `heytingAlgebraVariety` if and only if it arises from a `HeytingAlgebra A` instance. -/
theorem models_heytingAlgebraVariety_iff (A : Type w) [str : heytingAlgebraLang.Structure A] :
    heytingAlgebraVariety.Models A ↔
      ∃ inst : HeytingAlgebra A, @heytingAlgebraStructure A inst = str := by
  refine ⟨fun hA ↦ ?_,
    fun ⟨inst, hstr⟩ ↦ hstr ▸ @models_heytingAlgebraVariety_of_heytingAlgebra A inst⟩
  let rStr : heytingSemilatticeLang.Structure A := heytingSemilatticeToAlgebra.reduct A
  have hRed : @Variety.Models heytingSemilatticeLang heytingSemilatticeVariety A rStr :=
    heytingSemilatticeToAlgebra_isVarietyExtension.models_reduct hA
  have hExtra (ax : HeytingAlgebraExtraAxiom) := satisfiesEquation_iff.mp
    ((Variety.models_iff _ _).mp hA ax.toFinEquation (Or.inr ⟨ax, rfl⟩))
  have hsup_assoc (x y z : A) : haSup (haSup x y) z = haSup x (haSup y z) := by
    simpa [HeytingAlgebraExtraAxiom.toFinEquation] using hExtra .supAssoc ![x, y, z]
  have hsup_comm (x y : A) : haSup x y = haSup y x := by
    simpa [HeytingAlgebraExtraAxiom.toFinEquation] using hExtra .supComm ![x, y]
  have hsup_inf (x y : A) : haSup x (haInf x y) = x := by
    simpa [HeytingAlgebraExtraAxiom.toFinEquation] using hExtra .supInfSelf ![x, y]
  have hinf_sup (x y : A) : haInf x (haSup x y) = x := by
    simpa [HeytingAlgebraExtraAxiom.toFinEquation] using hExtra .infSupSelf ![x, y]
  have hbot_sup (x : A) : haSup (haBot A) x = x := by
    simpa [HeytingAlgebraExtraAxiom.toFinEquation] using hExtra .botSup ![x]
  let _ : Max A := ⟨haSup⟩; let _ : Min A := ⟨haInf⟩
  let lat : Lattice A := Lattice.mk' hsup_comm hsup_assoc
    (@hs_inf_comm A rStr hRed) (@hs_inf_assoc A rStr hRed) hsup_inf hinf_sup
  let _ : Lattice A := lat
  let inst : HeytingAlgebra A :=
    { lat with
      top := haTop A, le_top := fun a ↦ inf_eq_left.mp (@hs_inf_top A rStr hRed a)
      bot := haBot A, bot_le := fun a ↦ sup_eq_right.mp (hbot_sup a)
      himp := haHimp, compl := fun a ↦ haHimp a (haBot A), himp_bot := fun _ ↦ rfl
      le_himp_iff := fun z x y ↦ by
        rw [← inf_eq_left, ← inf_eq_left]; exact @hs_adjunction_eq A rStr hRed z x y }
  refine ⟨inst, structure_ext fun f xs ↦ ?_⟩
  cases f with
  | top => exact (congrArg (str.funMap .top) (Subsingleton.elim xs Fin.elim0)).symm
  | bot => exact (congrArg (str.funMap .bot) (Subsingleton.elim xs Fin.elim0)).symm
  | inf => exact (congrArg (str.funMap .inf) (funext fun i ↦ by fin_cases i <;> rfl)).symm
  | sup => exact (congrArg (str.funMap .sup) (funext fun i ↦ by fin_cases i <;> rfl)).symm
  | himp => exact (congrArg (str.funMap .himp) (funext fun i ↦ by fin_cases i <;> rfl)).symm

/-- Johnstone's binary BIT speciale terms mapped to `heytingAlgebraLang` (`0 = ⊤`, `arity = 2`). -/
@[expose] def heytingAlgebraUrsiniTerms : heytingAlgebraLang.UrsiniTerms :=
  mapUrsiniTerms heytingSemilatticeToAlgebra johnstoneUrsiniTerms
@[simp, grind =] theorem heytingAlgebraUrsiniTerms_arity :
    heytingAlgebraUrsiniTerms.arity = 2 := rfl

/-- `heytingAlgebraVariety` is BIT speciale via `heytingAlgebraUrsiniTerms`. -/
theorem heytingAlgebraVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms heytingAlgebraVariety heytingAlgebraUrsiniTerms :=
  heytingSemilatticeToAlgebra_isVarietyExtension.satisfiesUrsiniTerms
    heytingSemilatticeVariety_satisfiesUrsiniTerms

private theorem not_isPointed_heytingAlgebraVariety_any (c : heytingAlgebraLang.Term Empty) :
    ¬ heytingAlgebraVariety.IsPointed c := fun hc ↦ by
  let _ : heytingAlgebraLang.Structure Bool := heytingAlgebraStructure Bool
  have hBool := models_heytingAlgebraVariety_of_heytingAlgebra Bool
  have hc' := (Variety.isPointed_iff _ c).mp hc
  have htb := (hc' heytingAlgebraUrsiniTerms.zero Bool hBool).trans
    (hc' haBotTerm Bool hBool).symm
  rw [closedEval_def, closedEval_def] at htb
  exact Bool.false_ne_true htb.symm

/-- `heytingAlgebraVariety` is NOT pointed (`⊥ ≠ ⊤` in `Bool`), hence not semi-abelian. -/
theorem not_isPointed_heytingAlgebraVariety :
    ¬ heytingAlgebraVariety.IsPointed heytingAlgebraUrsiniTerms.zero :=
  not_isPointed_heytingAlgebraVariety_any _

/-- `heytingAlgebraVariety` has no zero object in its category of models. -/
theorem not_hasZeroObject_heytingAlgebraVariety :
    ¬ Nonempty (HasZeroObject (Variety.ModelCat.{0, 0, w} heytingAlgebraVariety)) :=
  (Variety.hasZeroObject_max_iff_exists_isPointed.{0, 0, w} heytingAlgebraVariety).not.mpr
    fun ⟨c, hc⟩ ↦ not_isPointed_heytingAlgebraVariety_any c hc

/-- `heytingAlgebraVariety` is NOT semi-abelian. -/
theorem not_exists_isSemiAbelian_heytingAlgebraVariety :
    ¬ ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} heytingAlgebraVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} heytingAlgebraVariety) _ hz :=
  fun ⟨hz, hSA⟩ ↦
    not_hasZeroObject_heytingAlgebraVariety.{w} ⟨@IsSemiAbelian.hasZeroObject _ _ hz hSA⟩

private def pfilterCongruenceHeytingAlgebra {A : Type w} [HeytingAlgebra A]
    (F : Order.PFilter A) :
    @Language.Congruence heytingAlgebraLang A (heytingAlgebraStructure A) := by
  let _ : heytingAlgebraLang.Structure A := heytingAlgebraStructure A
  exact
    { toSetoid := F.heytingSetoid
      fun_equiv' := fun {k} f {a b} hab ↦ by
        cases f with
        | top => exact F.heytingSetoid.refl ⊤
        | bot => exact F.heytingSetoid.refl ⊥
        | inf =>
          have h0 := Order.PFilter.heytingSetoid_iff.mp (hab 0)
          have h1 := Order.PFilter.heytingSetoid_iff.mp (hab 1)
          exact Order.PFilter.heytingSetoid_iff.mpr
            ⟨F.inf_himp_inf_mem h0.1 h1.1, F.inf_himp_inf_mem h0.2 h1.2⟩
        | sup =>
          have h0 := Order.PFilter.heytingSetoid_iff.mp (hab 0)
          have h1 := Order.PFilter.heytingSetoid_iff.mp (hab 1)
          exact Order.PFilter.heytingSetoid_iff.mpr
            ⟨F.sup_himp_sup_mem h0.1 h1.1, F.sup_himp_sup_mem h0.2 h1.2⟩
        | himp =>
          have h0 := Order.PFilter.heytingSetoid_iff.mp (hab 0)
          have h1 := Order.PFilter.heytingSetoid_iff.mp (hab 1)
          exact Order.PFilter.heytingSetoid_iff.mpr
            ⟨F.himp_himp_himp_mem h0.2 h1.1, F.himp_himp_himp_mem h0.1 h1.2⟩ }

/-- **Filter Characterization for Heyting Algebras** (line 547, "so that `0`-ideals are filters in
this case"): in `heytingAlgebraVariety`, the `⊤`-ideals of `[HeytingAlgebra A]` are precisely the
order filters (`Order.IsPFilter F`). -/
theorem isZeroIdeal_heytingAlgebraVariety_iff_isPFilter (A : Type w) [HeytingAlgebra A]
    (F : Set A) :
    @Variety.IsZeroIdeal heytingAlgebraLang A (heytingAlgebraStructure A)
      heytingAlgebraVariety heytingAlgebraUrsiniTerms.zero F ↔ Order.IsPFilter F := by
  let _ : heytingAlgebraLang.Structure A := heytingAlgebraStructure A
  have hMod : heytingAlgebraVariety.Models A := models_heytingAlgebraVariety_of_heytingAlgebra A
  refine ⟨fun hF ↦ ?_, fun hPF ↦ ?_⟩
  · have hRed := isZeroIdeal_reduct_of_extension heytingSemilatticeToAlgebra_isVarietyExtension hF
    rw [reduct_heytingAlgebraStructure] at hRed
    exact (isZeroIdeal_heytingSemilatticeVariety_iff_isPFilter A F).mp hRed
  · rw [heytingAlgebraVariety_satisfiesUrsiniTerms.isZeroIdeal_iff_exists_congruence hMod F]
    let P : Order.PFilter A := hPF.toPFilter; refine ⟨pfilterCongruenceHeytingAlgebra P, ?_⟩
    ext a; rw [Congruence.mem_kerClass_iff]
    change P.heytingSetoid a (closedEval heytingAlgebraUrsiniTerms.zero A) ↔ a ∈ F
    have hc : closedEval heytingAlgebraUrsiniTerms.zero A = (⊤ : A) := by rw [closedEval_def]; rfl
    rw [hc, Order.PFilter.heytingSetoid_iff]; change a ⇨ ⊤ ∈ F ∧ ⊤ ⇨ a ∈ F ↔ a ∈ F
    have htopF : (⊤ : A) ∈ F := P.top_mem; simp [htopF]

end HeytingVarieties

end Papers.arxiv_2103_01561

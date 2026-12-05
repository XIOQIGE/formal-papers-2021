module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.HeytingExamples
public import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.SymmDiff

/-!
# Boolean Algebras: Two Distinct BIT Speciale Term Collections

Formalization of the Boolean algebra example in Section 1 (line 92) and Section 3 (lines 547–548)
of Dali Zangurashvili, *Ideals in BIT speciale varieties* (`arXiv:2103.01561`), under standard Lean
axioms:

- **Equational variety `booleanAlgebraVariety`**: full `BooleanAlgebra` model equivalence
  (`models_booleanAlgebraVariety_iff`) extending `heytingAlgebraVariety` along `heytingToBoolean`.
- **Two distinct BIT speciale term collections**:
  1. Inherited arity-`2` Johnstone Heyting terms `booleanHeytingUrsiniTerms` (`0 = ⊤`, `0`-ideals =
     `Order.IsPFilter`).
  2. Arity-`1` symmetric-difference group terms `booleanGroupUrsiniTerms` (`0 = ⊥`, `0`-ideals =
     `Order.IsIdeal`).
- **Non-pointedness and non-semi-abelianity**: `not_isPointed_booleanAlgebraVariety_heyting`,
  `not_isPointed_booleanAlgebraVariety_group`, and `not_exists_isSemiAbelian_booleanAlgebraVariety`.

## Main declarations

- `Papers.«arxiv-2103.01561».booleanAlgebraVariety`,
  `Papers.«arxiv-2103.01561».models_booleanAlgebraVariety_iff`,
  `Papers.«arxiv-2103.01561».booleanHeytingUrsiniTerms`,
  `Papers.«arxiv-2103.01561».booleanGroupUrsiniTerms`,
  `Papers.«arxiv-2103.01561».booleanAlgebraVariety_satisfiesHeytingUrsiniTerms`,
  `Papers.«arxiv-2103.01561».booleanAlgebraVariety_satisfiesGroupUrsiniTerms`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_booleanAlgebra_heyting_iff_isPFilter`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_booleanAlgebra_group_iff_isIdeal`,
  `Papers.«arxiv-2103.01561».not_exists_isSemiAbelian_booleanAlgebraVariety`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`):
  - Section 1, line 92 (BIT speciale but non-semi-abelian varieties):
    `not_isPointed_booleanAlgebraVariety_heyting`, `not_isPointed_booleanAlgebraVariety_group`,
    `not_exists_isSemiAbelian_booleanAlgebraVariety`.
  - Section 3, lines 547–548 (two distinct BIT speciale term collections for Boolean algebras):
    `booleanHeytingUrsiniTerms`, `booleanGroupUrsiniTerms`,
    `booleanHeytingUrsiniTerms_arity_ne_booleanGroupUrsiniTerms_arity`,
    `closedEval_booleanHeytingUrsiniTerms_zero_ne_group_bool`,
    `isZeroIdeal_booleanAlgebra_heyting_iff_isPFilter`,
    `isZeroIdeal_booleanAlgebra_group_iff_isIdeal`.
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

/-! ### Boolean Algebras: Two Distinct BIT Speciale Term Collections (Lines 547–548) -/

section BooleanAlgebraExamples

open scoped symmDiff

/-- Function symbols `{⊤, ⊥, ᶜ, ⊓, ⊔, ⇨}` for Boolean algebras. -/
inductive BooleanAlgebraFunc : ℕ → Type
  /-- Top constant `⊤`. -/ | top : BooleanAlgebraFunc 0
  /-- Bottom constant `⊥`. -/ | bot : BooleanAlgebraFunc 0
  /-- Unary complement `ᶜ`. -/ | compl : BooleanAlgebraFunc 1
  /-- Binary meet `⊓`. -/ | inf : BooleanAlgebraFunc 2
  /-- Binary join `⊔`. -/ | sup : BooleanAlgebraFunc 2
  /-- Binary Heyting implication `⇨`. -/ | himp : BooleanAlgebraFunc 2

/-- Algebraic language `{⊤, ⊥, ᶜ, ⊓, ⊔, ⇨}` of Boolean algebras. -/
@[expose] def booleanAlgebraLang : Language.{0, 0} :=
  { Functions := BooleanAlgebraFunc, Relations := fun _ ↦ Empty }
local instance instIsAlgebraicBooleanAlgebraLang : booleanAlgebraLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Language inclusion `heytingAlgebraLang →ᴸ booleanAlgebraLang`. -/
@[expose] def heytingToBoolean : heytingAlgebraLang →ᴸ booleanAlgebraLang where
  onFunction {k} f := match k, f with
    | _, .top => .top | _, .bot => .bot | _, .inf => .inf | _, .sup => .sup | _, .himp => .himp
  onRelation {_} r := r.elim

/-- Bottom constant term `⊥` in `booleanAlgebraLang`. -/
@[expose] def booleanAlgebraBotTerm {α : Type*} : booleanAlgebraLang.Term α :=
  Term.func BooleanAlgebraFunc.bot Fin.elim0
/-- Complement term `tᶜ` in `booleanAlgebraLang`. -/
@[expose] def booleanAlgebraComplTerm {α : Type*} (t : booleanAlgebraLang.Term α) :
    booleanAlgebraLang.Term α := Term.func BooleanAlgebraFunc.compl ![t]
/-- Meet term `t₁ ⊓ t₂` in `booleanAlgebraLang`. -/
@[expose] def booleanAlgebraInfTerm {α : Type*} (t₁ t₂ : booleanAlgebraLang.Term α) :
    booleanAlgebraLang.Term α := Term.func BooleanAlgebraFunc.inf ![t₁, t₂]
/-- Join term `t₁ ⊔ t₂` in `booleanAlgebraLang`. -/
@[expose] def booleanAlgebraSupTerm {α : Type*} (t₁ t₂ : booleanAlgebraLang.Term α) :
    booleanAlgebraLang.Term α := Term.func BooleanAlgebraFunc.sup ![t₁, t₂]
/-- Symmetric difference term `(x₀ ⊓ x₁ᶜ) ⊔ (x₁ ⊓ x₀ᶜ)` in `booleanAlgebraLang`. -/
@[expose] def booleanAlgebraSymmDiffTerm : booleanAlgebraLang.Term (Fin 2) :=
  booleanAlgebraSupTerm (booleanAlgebraInfTerm (Term.var 0) (booleanAlgebraComplTerm (Term.var 1)))
    (booleanAlgebraInfTerm (Term.var 1) (booleanAlgebraComplTerm (Term.var 0)))
/-- Defining equation `xᶜ = x ⇨ ⊥` in `booleanAlgebraLang`. -/
def booleanComplEqHimpBot : booleanAlgebraLang.FinEquation :=
  ⟨1, booleanAlgebraComplTerm (Term.var 0),
    Term.func BooleanAlgebraFunc.himp ![Term.var 0, booleanAlgebraBotTerm]⟩
/-- Law of excluded middle `x ⊔ xᶜ = ⊤` in `booleanAlgebraLang`. -/
def booleanSupComplEqTop : booleanAlgebraLang.FinEquation :=
  ⟨1, booleanAlgebraSupTerm (Term.var 0) (booleanAlgebraComplTerm (Term.var 0)),
    Term.func BooleanAlgebraFunc.top Fin.elim0⟩

/-- Equational variety of Boolean algebras over `booleanAlgebraLang`. -/
def booleanAlgebraVariety : booleanAlgebraLang.Variety :=
  ⟨(mapFinEquation heytingToBoolean '' heytingAlgebraVariety.equations) ∪
    {booleanComplEqHimpBot, booleanSupComplEqTop}⟩
theorem booleanAlgebraVariety_def :
    booleanAlgebraVariety =
      ⟨(mapFinEquation heytingToBoolean '' heytingAlgebraVariety.equations) ∪
        {booleanComplEqHimpBot, booleanSupComplEqTop}⟩ := by rfl

/-- `booleanAlgebraVariety` is a variety extension of `heytingAlgebraVariety` along
`heytingToBoolean`. -/
theorem heytingToBoolean_isVarietyExtension :
    IsVarietyExtension heytingToBoolean heytingAlgebraVariety booleanAlgebraVariety := by
  rw [isVarietyExtension_iff]; exact fun e he ↦ Or.inl ⟨e, he, rfl⟩

/-- Canonical `booleanAlgebraLang` structure on any `[BooleanAlgebra B]`. -/
@[instance_reducible]
def booleanAlgebraStructure (B : Type w) [BooleanAlgebra B] : booleanAlgebraLang.Structure B where
  funMap {k} f xs := match k, f with
    | _, .top => ⊤ | _, .bot => ⊥ | _, .compl => (xs 0)ᶜ
    | _, .inf => xs 0 ⊓ xs 1 | _, .sup => xs 0 ⊔ xs 1 | _, .himp => xs 0 ⇨ xs 1
  RelMap r := r.elim

private theorem reduct_booleanAlgebraStructure (B : Type w) [BooleanAlgebra B] :
    @LHom.reduct _ _ heytingToBoolean B (booleanAlgebraStructure B) =
      heytingAlgebraStructure B := by
  let _ : heytingAlgebraLang.IsAlgebraic := fun _ ↦ inferInstanceAs (IsEmpty Empty)
  exact structure_ext fun f _ ↦ by cases f <;> rfl

/-- Every `[BooleanAlgebra B]` models `booleanAlgebraVariety`. -/
theorem models_booleanAlgebraVariety_of_booleanAlgebra (B : Type w) [BooleanAlgebra B] :
    @Variety.Models booleanAlgebraLang booleanAlgebraVariety B (booleanAlgebraStructure B) := by
  let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
  rw [Variety.models_iff, booleanAlgebraVariety_def]
  rintro e (⟨e₀, he₀, rfl⟩ | rfl | rfl)
  · rw [satisfiesEquation_iff]; intro v
    refine realize_mapFinEquation heytingToBoolean (V := heytingAlgebraVariety) ?_ he₀ v
    rw [reduct_booleanAlgebraStructure]; exact models_heytingAlgebraVariety_of_heytingAlgebra B
  · rw [booleanComplEqHimpBot, satisfiesEquation_iff]; intro (v : Fin 1 → B)
    change (v 0)ᶜ = v 0 ⇨ ⊥; exact (himp_bot (v 0)).symm
  · rw [booleanSupComplEqTop, satisfiesEquation_iff]; intro (v : Fin 1 → B)
    change v 0 ⊔ (v 0)ᶜ = ⊤; exact sup_compl_eq_top

private def baTop (B : Type w) [booleanAlgebraLang.Structure B] : B :=
  Structure.funMap (L := booleanAlgebraLang) .top Fin.elim0
private def baBot (B : Type w) [booleanAlgebraLang.Structure B] : B :=
  Structure.funMap (L := booleanAlgebraLang) .bot Fin.elim0
private def baCompl {B : Type w} [booleanAlgebraLang.Structure B] (x : B) : B :=
  Structure.funMap (L := booleanAlgebraLang) .compl ![x]
private def baSup {B : Type w} [booleanAlgebraLang.Structure B] (x y : B) : B :=
  Structure.funMap (L := booleanAlgebraLang) .sup ![x, y]
private def baHimp {B : Type w} [booleanAlgebraLang.Structure B] (x y : B) : B :=
  Structure.funMap (L := booleanAlgebraLang) .himp ![x, y]

@[simp] private theorem realize_baBotTerm {B : Type w} [booleanAlgebraLang.Structure B]
    {α : Type*} (v : α → B) :
    (booleanAlgebraBotTerm : booleanAlgebraLang.Term α).realize v = baBot B :=
  congrArg _ (Subsingleton.elim _ Fin.elim0)
@[simp] private theorem realize_baComplTerm {B : Type w} [booleanAlgebraLang.Structure B]
    {α : Type*} (t : booleanAlgebraLang.Term α) (v : α → B) :
    (booleanAlgebraComplTerm t).realize v = baCompl (t.realize v) :=
  congrArg _ (funext fun i ↦ by fin_cases i; rfl)
@[simp] private theorem realize_baSupTerm {B : Type w} [booleanAlgebraLang.Structure B]
    {α : Type*} (t₁ t₂ : booleanAlgebraLang.Term α) (v : α → B) :
    (booleanAlgebraSupTerm t₁ t₂).realize v = baSup (t₁.realize v) (t₂.realize v) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

/-- Full model characterization for `booleanAlgebraVariety`: a `booleanAlgebraLang.Structure B`
models `booleanAlgebraVariety` if and only if it arises from a `BooleanAlgebra B` instance. -/
theorem models_booleanAlgebraVariety_iff (B : Type w) [str : booleanAlgebraLang.Structure B] :
    booleanAlgebraVariety.Models B ↔
      ∃ inst : BooleanAlgebra B, @booleanAlgebraStructure B inst = str := by
  refine ⟨fun hB ↦ ?_,
    fun ⟨inst, hstr⟩ ↦ hstr ▸ @models_booleanAlgebraVariety_of_booleanAlgebra B inst⟩
  let rStr : heytingAlgebraLang.Structure B := heytingToBoolean.reduct B
  have hRed : @Variety.Models heytingAlgebraLang heytingAlgebraVariety B rStr :=
    heytingToBoolean_isVarietyExtension.models_reduct hB
  obtain ⟨instH, hHstr⟩ := (@models_heytingAlgebraVariety_iff B rStr).mp hRed
  let _ : HeytingAlgebra B := instH
  have hfH {k : ℕ} (f : HeytingAlgebraFunc k) (xs : Fin k → B) :
      @Structure.funMap booleanAlgebraLang B str k (heytingToBoolean.onFunction f) xs =
        @Structure.funMap heytingAlgebraLang B (@heytingAlgebraStructure B instH) k f xs := by
    change @Structure.funMap heytingAlgebraLang B rStr k f xs = _; rw [hHstr]
  have hcEq (x : B) : baCompl x = xᶜ := by
    have h0 := satisfiesEquation_iff.mp
      ((Variety.models_iff _ _).mp hB booleanComplEqHimpBot (Or.inr (Or.inl rfl))) ![x]
    have h1 : baCompl x = baHimp x (baBot B) := by
      refine (by simpa [booleanComplEqHimpBot] using h0 : baCompl x = _).trans ?_
      exact congrArg _ (funext fun i ↦ by
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact realize_baBotTerm _)
    exact h1.trans ((hfH .himp ![x, baBot B]).trans
      (by change x ⇨ baBot B = xᶜ; rw [show baBot B = ⊥ from hfH .bot Fin.elim0, himp_bot]))
  have hsupCompl (x : B) : x ⊔ xᶜ = ⊤ := by
    have h0 := satisfiesEquation_iff.mp
      ((Variety.models_iff _ _).mp hB booleanSupComplEqTop (Or.inr (Or.inr rfl))) ![x]
    have h1 : baSup x (baCompl x) = baTop B := by
      refine (by simpa [booleanSupComplEqTop] using h0 : baSup x (baCompl x) = _).trans ?_
      exact congrArg (Structure.funMap (L := booleanAlgebraLang) .top) (Subsingleton.elim _ _)
    have h2 : x ⊔ baCompl x = ⊤ :=
      (hfH .sup ![x, baCompl x]).symm.trans (h1.trans (hfH .top Fin.elim0))
    rwa [hcEq x] at h2
  have hhimpEq (x y : B) : x ⇨ y = y ⊔ xᶜ := le_antisymm
    (calc x ⇨ y = (x ⇨ y) ⊓ (x ⊔ xᶜ) := by rw [hsupCompl, inf_top_eq]
      _ = ((x ⇨ y) ⊓ x) ⊔ ((x ⇨ y) ⊓ xᶜ) := inf_sup_left _ _ _
      _ ≤ y ⊔ xᶜ := sup_le_sup himp_inf_le inf_le_right)
    (by
      rw [le_himp_iff, inf_sup_right]
      exact sup_le inf_le_left (by rw [← himp_bot]; exact himp_inf_le.trans bot_le))
  let instB : BooleanAlgebra B :=
    { GeneralizedHeytingAlgebra.toDistribLattice with
      top := ⊤, bot := ⊥, le_top := fun _ ↦ le_top, bot_le := fun _ ↦ bot_le
      compl := baCompl, himp := (· ⇨ ·)
      inf_compl_le_bot := fun x ↦ by rw [hcEq, ← himp_bot]; exact inf_himp_le
      top_le_sup_compl := fun x ↦ by rw [hcEq, hsupCompl]
      himp_eq := fun x y ↦ by rw [hcEq]; exact hhimpEq x y }
  refine ⟨instB, structure_ext fun f xs ↦ ?_⟩
  cases f with
  | top => exact (hfH .top xs).symm
  | bot => exact (hfH .bot xs).symm
  | compl => exact congrArg (str.funMap .compl) (funext fun i ↦ by fin_cases i; rfl)
  | inf => exact (hfH .inf xs).symm
  | sup => exact (hfH .sup xs).symm
  | himp => exact (hfH .himp xs).symm

/-- **First BIT speciale term collection for Boolean algebras** (lines 547–548): Johnstone's
arity-`2` Heyting terms with `0 = ⊤`, pushed forward along `heytingToBoolean`. -/
@[expose] def booleanHeytingUrsiniTerms : booleanAlgebraLang.UrsiniTerms :=
  mapUrsiniTerms heytingToBoolean heytingAlgebraUrsiniTerms
@[simp, grind =] theorem booleanHeytingUrsiniTerms_arity :
    booleanHeytingUrsiniTerms.arity = 2 := rfl

/-- `booleanAlgebraVariety` satisfies Johnstone's Heyting BIT speciale terms (`0 = ⊤`). -/
theorem booleanAlgebraVariety_satisfiesHeytingUrsiniTerms :
    SatisfiesUrsiniTerms booleanAlgebraVariety booleanHeytingUrsiniTerms :=
  heytingToBoolean_isVarietyExtension.satisfiesUrsiniTerms
    heytingAlgebraVariety_satisfiesUrsiniTerms

/-- **Second BIT speciale term collection for Boolean algebras** (line 548): arity-`1` group terms
from the symmetric-difference Boolean group structure (`0 = ⊥`, `α = (· ∆ ·)`, `θ = (· ∆ ·)`). -/
@[expose] def booleanGroupUrsiniTerms : booleanAlgebraLang.UrsiniTerms :=
  UrsiniTerms.ofGroupTerms booleanAlgebraBotTerm (Term.var 0) booleanAlgebraSymmDiffTerm
@[simp, grind =] theorem booleanGroupUrsiniTerms_arity : booleanGroupUrsiniTerms.arity = 1 := rfl
@[simp, grind =] theorem booleanGroupUrsiniTerms_zero :
    booleanGroupUrsiniTerms.zero = booleanAlgebraBotTerm := rfl

private theorem realize_booleanAlgebraSymmDiffTerm {B : Type w} [BooleanAlgebra B] (x y : B) :
    @Term.realize booleanAlgebraLang B (booleanAlgebraStructure B) (Fin 2) ![x, y]
      booleanAlgebraSymmDiffTerm = x ∆ y := by
  change (x ⊓ yᶜ) ⊔ (y ⊓ xᶜ) = x ∆ y; rw [symmDiff_def, sdiff_eq, sdiff_eq]

/-- `booleanAlgebraVariety` satisfies the symmetric-difference group BIT speciale terms
(`0 = ⊥`). -/
theorem booleanAlgebraVariety_satisfiesGroupUrsiniTerms :
    SatisfiesUrsiniTerms booleanAlgebraVariety booleanGroupUrsiniTerms := by
  refine Variety.satisfiesUrsiniTerms_of_groupTerms _ _ _ ?_ ?_
  · intro B _ hB x
    obtain ⟨inst, hstr⟩ := (models_booleanAlgebraVariety_iff B).mp hB; subst hstr
    let _ : BooleanAlgebra B := inst
    let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
    have h1 : (@Term.realize booleanAlgebraLang B (booleanAlgebraStructure B) (Fin 1) ![x]
        (Term.var 0)) = x := rfl
    rw [h1, realize_booleanAlgebraSymmDiffTerm, symmDiff_self, closedEval_def]; rfl
  · intro B _ hB x y
    obtain ⟨inst, hstr⟩ := (models_booleanAlgebraVariety_iff B).mp hB; subst hstr
    let _ : BooleanAlgebra B := inst
    let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
    have h1 : (@Term.realize booleanAlgebraLang B (booleanAlgebraStructure B) (Fin 1) ![y]
        (Term.var 0)) = y := rfl
    rw [h1, realize_booleanAlgebraSymmDiffTerm, realize_booleanAlgebraSymmDiffTerm]
    exact symmDiff_symmDiff_cancel_right y x

/-- The two BIT speciale term collections on `booleanAlgebraVariety` have distinct arities
(`2 ≠ 1`). -/
theorem booleanHeytingUrsiniTerms_arity_ne_booleanGroupUrsiniTerms_arity :
    booleanHeytingUrsiniTerms.arity ≠ booleanGroupUrsiniTerms.arity := by decide

/-- On `Bool`, the distinguished constants of `booleanHeytingUrsiniTerms` (`true`) and
`booleanGroupUrsiniTerms` (`false`) are distinct. -/
theorem closedEval_booleanHeytingUrsiniTerms_zero_ne_group_bool :
    @closedEval booleanAlgebraLang booleanHeytingUrsiniTerms.zero Bool
      (booleanAlgebraStructure Bool) ≠
    @closedEval booleanAlgebraLang booleanGroupUrsiniTerms.zero Bool
      (booleanAlgebraStructure Bool) := by
  rw [closedEval_def, closedEval_def]; decide

private theorem not_isPointed_booleanAlgebraVariety_any (c : booleanAlgebraLang.Term Empty) :
    ¬ booleanAlgebraVariety.IsPointed c := fun hc ↦ by
  let _ : booleanAlgebraLang.Structure Bool := booleanAlgebraStructure Bool
  have hBool := models_booleanAlgebraVariety_of_booleanAlgebra Bool
  have hc' := (Variety.isPointed_iff _ c).mp hc
  have htb := (hc' booleanHeytingUrsiniTerms.zero Bool hBool).trans
    (hc' booleanGroupUrsiniTerms.zero Bool hBool).symm
  exact closedEval_booleanHeytingUrsiniTerms_zero_ne_group_bool htb

/-- `booleanAlgebraVariety` is NOT pointed at `⊤`. -/
theorem not_isPointed_booleanAlgebraVariety_heyting :
    ¬ booleanAlgebraVariety.IsPointed booleanHeytingUrsiniTerms.zero :=
  not_isPointed_booleanAlgebraVariety_any _

/-- `booleanAlgebraVariety` is NOT pointed at `⊥`. -/
theorem not_isPointed_booleanAlgebraVariety_group :
    ¬ booleanAlgebraVariety.IsPointed booleanGroupUrsiniTerms.zero :=
  not_isPointed_booleanAlgebraVariety_any _

/-- `booleanAlgebraVariety` has no zero object in its category of models. -/
theorem not_hasZeroObject_booleanAlgebraVariety :
    ¬ Nonempty (HasZeroObject (Variety.ModelCat.{0, 0, w} booleanAlgebraVariety)) :=
  (Variety.hasZeroObject_max_iff_exists_isPointed.{0, 0, w} booleanAlgebraVariety).not.mpr
    fun ⟨c, hc⟩ ↦ not_isPointed_booleanAlgebraVariety_any c hc

/-- `booleanAlgebraVariety` is NOT semi-abelian. -/
theorem not_exists_isSemiAbelian_booleanAlgebraVariety :
    ¬ ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} booleanAlgebraVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} booleanAlgebraVariety) _ hz :=
  fun ⟨hz, hSA⟩ ↦
    not_hasZeroObject_booleanAlgebraVariety.{w} ⟨@IsSemiAbelian.hasZeroObject _ _ hz hSA⟩

private def pfilterCongruenceBooleanAlgebra {B : Type w} [BooleanAlgebra B]
    (F : Order.PFilter B) :
    @Language.Congruence booleanAlgebraLang B (booleanAlgebraStructure B) := by
  let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
  exact
    { toSetoid := F.heytingSetoid
      fun_equiv' := fun {k} f {a b} hab ↦ by
        cases f with
        | top => exact F.heytingSetoid.refl ⊤
        | bot => exact F.heytingSetoid.refl ⊥
        | compl =>
          have h0 := Order.PFilter.heytingSetoid_iff.mp (hab 0)
          rw [Order.PFilter.heytingSetoid_iff]
          change (a 0)ᶜ ⇨ (b 0)ᶜ ∈ F ∧ (b 0)ᶜ ⇨ (a 0)ᶜ ∈ F
          rw [← himp_bot (a 0), ← himp_bot (b 0)]
          have htop : (⊥ : B) ⇨ ⊥ ∈ F := by rw [himp_self]; exact F.top_mem
          exact ⟨F.himp_himp_himp_mem h0.2 htop, F.himp_himp_himp_mem h0.1 htop⟩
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

/-- Under `booleanHeytingUrsiniTerms` (`0 = ⊤`), `0`-ideals of `[BooleanAlgebra B]` in
`booleanAlgebraVariety` are precisely the order filters (`Order.IsPFilter F`). -/
theorem isZeroIdeal_booleanAlgebra_heyting_iff_isPFilter (B : Type w) [BooleanAlgebra B]
    (F : Set B) :
    @Variety.IsZeroIdeal booleanAlgebraLang B (booleanAlgebraStructure B)
      booleanAlgebraVariety booleanHeytingUrsiniTerms.zero F ↔ Order.IsPFilter F := by
  let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
  have hMod : booleanAlgebraVariety.Models B := models_booleanAlgebraVariety_of_booleanAlgebra B
  refine ⟨fun hF ↦ ?_, fun hPF ↦ ?_⟩
  · have hRed := isZeroIdeal_reduct_of_extension heytingToBoolean_isVarietyExtension hF
    rw [reduct_booleanAlgebraStructure] at hRed
    exact (isZeroIdeal_heytingAlgebraVariety_iff_isPFilter B F).mp hRed
  · rw [booleanAlgebraVariety_satisfiesHeytingUrsiniTerms.isZeroIdeal_iff_exists_congruence hMod F]
    let P : Order.PFilter B := hPF.toPFilter; refine ⟨pfilterCongruenceBooleanAlgebra P, ?_⟩
    ext a; rw [Congruence.mem_kerClass_iff]
    change P.heytingSetoid a (closedEval booleanHeytingUrsiniTerms.zero B) ↔ a ∈ F
    have hc : closedEval booleanHeytingUrsiniTerms.zero B = (⊤ : B) := by rw [closedEval_def]; rfl
    rw [hc, Order.PFilter.heytingSetoid_iff]; change a ⇨ ⊤ ∈ F ∧ ⊤ ⇨ a ∈ F ↔ a ∈ F
    have htopF : (⊤ : B) ∈ F := P.top_mem; simp [htopF]

private theorem symmDiff_compl_compl {B : Type w} [BooleanAlgebra B] (a b : B) :
    aᶜ ∆ bᶜ = a ∆ b := by simp [symmDiff_def, sdiff_eq, inf_comm, sup_comm]

private theorem symmDiff_sup_le {B : Type w} [BooleanAlgebra B] (a₁ a₂ b₁ b₂ : B) :
    (a₁ ⊔ a₂) ∆ (b₁ ⊔ b₂) ≤ (a₁ ∆ b₁) ⊔ (a₂ ∆ b₂) := by
  refine symmDiff_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · exact (le_symmDiff_sup_right a₁ b₁).trans
      ((sup_comm _ _).le.trans (sup_le_sup le_sup_left le_sup_left))
  · exact (le_symmDiff_sup_right a₂ b₂).trans
      ((sup_comm _ _).le.trans (sup_le_sup le_sup_right le_sup_right))
  · refine (le_symmDiff_sup_right b₁ a₁).trans ?_
    rw [symmDiff_comm, sup_comm]; exact sup_le_sup le_sup_left le_sup_left
  · refine (le_symmDiff_sup_right b₂ a₂).trans ?_
    rw [symmDiff_comm, sup_comm]; exact sup_le_sup le_sup_right le_sup_right

private theorem symmDiff_inf_le {B : Type w} [BooleanAlgebra B] (a₁ a₂ b₁ b₂ : B) :
    (a₁ ⊓ a₂) ∆ (b₁ ⊓ b₂) ≤ (a₁ ∆ b₁) ⊔ (a₂ ∆ b₂) := by
  calc (a₁ ⊓ a₂) ∆ (b₁ ⊓ b₂)
      = (a₁ᶜ ⊔ a₂ᶜ) ∆ (b₁ᶜ ⊔ b₂ᶜ) := by rw [← compl_inf, ← compl_inf, symmDiff_compl_compl]
    _ ≤ (a₁ᶜ ∆ b₁ᶜ) ⊔ (a₂ᶜ ∆ b₂ᶜ) := symmDiff_sup_le _ _ _ _
    _ = (a₁ ∆ b₁) ⊔ (a₂ ∆ b₂) := by rw [symmDiff_compl_compl, symmDiff_compl_compl]

private def idealCongruenceBooleanAlgebra {B : Type w} [BooleanAlgebra B]
    {I : Set B} (hI : Order.IsIdeal I) :
    @Language.Congruence booleanAlgebraLang B (booleanAlgebraStructure B) := by
  let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
  have hbot : (⊥ : B) ∈ I := let ⟨_, hx₀⟩ := hI.Nonempty; hI.IsLowerSet bot_le hx₀
  have hsup {u v : B} (hu : u ∈ I) (hv : v ∈ I) : u ⊔ v ∈ I :=
    let ⟨z, hz, huz, hvz⟩ := hI.Directed u hu v hv; hI.IsLowerSet (sup_le huz hvz) hz
  exact
    { r := fun a b ↦ a ∆ b ∈ I
      iseqv := { refl := fun _ ↦ by rwa [symmDiff_self], symm := fun h ↦ by rwa [symmDiff_comm],
                 trans := fun {a b c} hab hbc ↦ hI.IsLowerSet (symmDiff_triangle a b c)
                   (hsup hab hbc) }
      fun_equiv' := fun {k} f {a b} hab ↦ by
        cases f with
        | top => change (⊤ : B) ∆ ⊤ ∈ I; rwa [symmDiff_self]
        | bot => change (⊥ : B) ∆ ⊥ ∈ I; rwa [symmDiff_self]
        | compl => change (a 0)ᶜ ∆ (b 0)ᶜ ∈ I; rw [symmDiff_compl_compl]; exact hab 0
        | inf => exact hI.IsLowerSet (symmDiff_inf_le _ _ _ _) (hsup (hab 0) (hab 1))
        | sup => exact hI.IsLowerSet (symmDiff_sup_le _ _ _ _) (hsup (hab 0) (hab 1))
        | himp =>
          change (a 0 ⇨ a 1) ∆ (b 0 ⇨ b 1) ∈ I
          rw [BooleanAlgebra.himp_eq, BooleanAlgebra.himp_eq]
          refine hI.IsLowerSet ((symmDiff_sup_le _ _ _ _).trans ?_) (hsup (hab 1) (hab 0))
          rw [symmDiff_compl_compl] }

/-- Under `booleanGroupUrsiniTerms` (`0 = ⊥`), `0`-ideals of `[BooleanAlgebra B]` in
`booleanAlgebraVariety` are precisely the order ideals (`Order.IsIdeal I`). -/
theorem isZeroIdeal_booleanAlgebra_group_iff_isIdeal (B : Type w) [BooleanAlgebra B]
    (I : Set B) :
    @Variety.IsZeroIdeal booleanAlgebraLang B (booleanAlgebraStructure B)
      booleanAlgebraVariety booleanGroupUrsiniTerms.zero I ↔ Order.IsIdeal I := by
  let _ : booleanAlgebraLang.Structure B := booleanAlgebraStructure B
  have hMod : booleanAlgebraVariety.Models B := models_booleanAlgebraVariety_of_booleanAlgebra B
  refine ⟨fun hI ↦ ?_, fun hOrd ↦ ?_⟩
  · let θ := booleanGroupUrsiniTerms.idealCongruence
      booleanAlgebraVariety_satisfiesGroupUrsiniTerms hMod hI
    have hker : θ.kerClass booleanGroupUrsiniTerms.zero = I :=
      booleanGroupUrsiniTerms.kerClass_idealCongruence
        booleanAlgebraVariety_satisfiesGroupUrsiniTerms hMod hI
    have hcbot : closedEval booleanGroupUrsiniTerms.zero B = (⊥ : B) := by
      rw [closedEval_def]; rfl
    have hθI {x : B} : θ x ⊥ ↔ x ∈ I := by rw [← hcbot, ← Congruence.mem_kerClass_iff, hker]
    refine ⟨fun a b hba ha ↦ ?_, hI.nonempty, fun a ha b hb ↦ ?_⟩
    · have hcong := θ.fun_equiv (x := ![a, b]) (y := ![⊥, b]) BooleanAlgebraFunc.inf
        fun j ↦ by fin_cases j; exacts [hθI.mpr ha, θ.refl b]
      have h1 : Structure.funMap (L := booleanAlgebraLang) .inf ![a, b] = a ⊓ b := rfl
      have h2 : Structure.funMap (L := booleanAlgebraLang) .inf ![⊥, b] = ⊥ ⊓ b := rfl
      rw [h1, h2, inf_eq_right.mpr hba, bot_inf_eq] at hcong; exact hθI.mp hcong
    · have hcong := θ.fun_equiv (x := ![a, b]) (y := ![⊥, ⊥]) BooleanAlgebraFunc.sup
        fun j ↦ by fin_cases j; exacts [hθI.mpr ha, hθI.mpr hb]
      have h1 : Structure.funMap (L := booleanAlgebraLang) .sup ![a, b] = a ⊔ b := rfl
      have h2 : Structure.funMap (L := booleanAlgebraLang) .sup ![(⊥ : B), ⊥] = (⊥ : B) ⊔ ⊥ := rfl
      rw [h1, h2, bot_sup_eq] at hcong; exact ⟨a ⊔ b, hθI.mp hcong, le_sup_left, le_sup_right⟩
  · rw [booleanAlgebraVariety_satisfiesGroupUrsiniTerms.isZeroIdeal_iff_exists_congruence hMod I]
    refine ⟨idealCongruenceBooleanAlgebra hOrd, ?_⟩
    ext a; rw [Congruence.mem_kerClass_iff]
    change a ∆ (closedEval booleanGroupUrsiniTerms.zero B) ∈ I ↔ a ∈ I
    have hc : closedEval booleanGroupUrsiniTerms.zero B = (⊥ : B) := by rw [closedEval_def]; rfl
    rw [hc, symmDiff_bot]

end BooleanAlgebraExamples

end Papers.arxiv_2103_01561

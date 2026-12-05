module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Soncodi, "Automorphisms of the
   Lattice of Classical Modal Logics", arXiv:2103.12709v1, https://arxiv.org/abs/2103.12709,
   DOI: https://doi.org/10.1007/s11225-015-9638-8. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.ScottMontague
public import PaperLib.Logic.Modal.ClassicalLogic
public import Mathlib.Data.Fintype.Perm

/-!
# Level-1 Uniform Replacements and Dual Scott–Montague Transformations

Level-$1$ uniform replacements $\rho(e) = \eta(e, \Diamond e, \Diamond\neg e) \in \mathcal{R}(1)$
for classical modal logic $\mathbf{E}$, their recursive action $\varphi * \rho$ on unimodal
formulas, their dual action on Scott–Montague neighborhood frames, preservation of minimal
classical modal logic $\mathbf{E}$ and substitution compatibility, and the $256$-element monoid
structure on $\mathcal{R}(1)$ with right-action equiprovability laws, formalized under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.UniformReplacement`,
  `Papers.arxiv_2103_12709.UniformReplacement.singleCube`,
  `Papers.arxiv_2103_12709.UniformReplacement.applySingle`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_applySingle`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_applySingle_var_iff`.
- `Papers.arxiv_2103_12709.UniformReplacement.applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.applyFormula_imp`,
  `Papers.arxiv_2103_12709.UniformReplacement.applyFormula_biff`,
  `Papers.arxiv_2103_12709.UniformReplacement.modalDepth_applyFormula_le`,
  `Papers.arxiv_2103_12709.UniformReplacement.mem_varList_applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.applyFormula_eq_self_of_modalDepth_eq_zero`.
- `Papers.arxiv_2103_12709.UniformReplacement.transformNbhd`,
  `Papers.arxiv_2103_12709.UniformReplacement.smTruthSet_applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.smSatisfies_applyFormula_iff`,
  `Papers.arxiv_2103_12709.UniformReplacement.smValid_applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.mem_bot_applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_and_applyFormula`,
  `Papers.arxiv_2103_12709.UniformReplacement.applyFormula_bindVar`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_applyFormula_bindVar`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_applyFormula_one`,
  `Papers.arxiv_2103_12709.UniformReplacement.equiv_bot_applyFormula_mul`.

## Source correspondence

- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4
  (`\section{Automorphisms of \mathbf{E}\cml v,d\cmr}`, lines 1065–1134):
  level-$1$ uniform replacements $\rho(e) = \eta(e, \Diamond e, \Diamond\neg e)$
  (`UniformReplacement`, `UniformReplacement.applySingle`), recursive rules `(UR-1)`–`(UR-10)` and
  context preservation (`UniformReplacement.applyFormula`,
  `UniformReplacement.applyFormula_bot`, `UniformReplacement.applyFormula_top`,
  `UniformReplacement.applyFormula_var`, `UniformReplacement.applyFormula_or`,
  `UniformReplacement.applyFormula_neg`, `UniformReplacement.applyFormula_dia`,
  `UniformReplacement.applyFormula_and`, `UniformReplacement.applyFormula_imp`,
  `UniformReplacement.applyFormula_biff`, `UniformReplacement.applyFormula_neg_biff`,
  `UniformReplacement.applyFormula_box`, `UniformReplacement.modalDepth_applyFormula_le`,
  `UniformReplacement.mem_varList_applyFormula`,
  `UniformReplacement.applyFormula_eq_self_of_modalDepth_eq_zero`,
  `UniformReplacement.applyFormula_dia_of_modalDepth_eq_zero`,
  `UniformReplacement.applyFormula_box_of_modalDepth_eq_zero`).
- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4,
  Lemma 7 (lines 1137–1154): `UniformReplacement.mem_bot_applyFormula`,
  `UniformReplacement.equiv_bot_applyFormula`, `UniformReplacement.equiv_bot_and_applyFormula` via
  `UniformReplacement.transformNbhd` and `UniformReplacement.smSatisfies_applyFormula_iff`.
- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4,
  Equation `(\ref{eq:UR-sigma})` and Lemma 8 (lines 1176–1212):
  `UniformReplacement.applyFormula_bindVar_of_modalDepth_eq_zero`,
  `UniformReplacement.applyFormula_bindVar`, `UniformReplacement.equiv_bot_applyFormula_bindVar`.
- `ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`), Section 4,
  monoid $\mathcal{R}(1)$, Lemma 9, and Lemma 10 (lines 1214–1285):
  `UniformReplacement.instMonoid`, `UniformReplacement.equiv_bot_applyFormula_applySingle_var`,
  `UniformReplacement.equiv_bot_applyFormula_one`,
  `UniformReplacement.equiv_bot_applyFormula_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

section SingleStepUniformReplacement
universe u u₁ u₂ w

/-- A level-$1$ *uniform replacement* $\rho(e) = \eta(e, \Diamond e, \Diamond\neg e) \in
\mathcal{R}(1)$, represented by its three-variable Boolean truth-table function
$\eta : \mathrm{Bool} \to \mathrm{Bool} \to \mathrm{Bool} \to \mathrm{Bool}$. -/
@[ext]
structure UniformReplacement : Type where
  /-- Boolean truth-table function $\eta(a, b, c)$ in terms of the truth values $a$ of $e$,
  $b$ of $\Diamond e$, and $c$ of $\Diamond\neg e$. -/
  eta : Bool → Bool → Bool → Bool

namespace UniformReplacement

/-- Default uniform replacement $\varrho_0(e) = \Diamond e$, with $\eta(a, b, c) = b$. -/
instance instInhabited : Inhabited UniformReplacement := ⟨⟨fun _ b _ ↦ b⟩⟩

/-- Decidable equality on `UniformReplacement` by testing the $8$ Boolean triples. -/
instance instDecidableEq : DecidableEq UniformReplacement := fun ρ₁ ρ₂ ↦
  decidable_of_iff (∀ a b c : Bool, ρ₁.eta a b c = ρ₂.eta a b c)
    ⟨fun h ↦ UniformReplacement.ext (funext fun a ↦ funext fun b ↦ funext fun c ↦ h a b c),
      fun h a b c ↦ congrFun (congrFun (congrFun (congrArg eta h) a) b) c⟩

/-- Finite enumeration of the $256$ level-$1$ uniform replacements via $\mathrm{Bool}^3 \to
\mathrm{Bool}$. -/
instance instFintype : Fintype UniformReplacement :=
  Fintype.ofEquiv (Bool → Bool → Bool → Bool)
    ⟨fun f ↦ ⟨f⟩, UniformReplacement.eta, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `UniformReplacement` is nontrivial since constant-`true` and constant-`false` truth tables
differ. -/
instance instNontrivial : Nontrivial UniformReplacement :=
  ⟨⟨⟨fun _ _ _ ↦ true⟩, ⟨fun _ _ _ ↦ false⟩, fun h ↦
    Bool.false_ne_true (congrFun (congrFun (congrFun (congrArg eta h.symm) true) true) true)⟩⟩

/-- Ordered list of all $8$ Boolean triples $(a, b, c) \in \mathrm{Bool}^3$. -/
def boolTriples : List (Bool × Bool × Bool) :=
  [(true, true, true), (true, true, false), (true, false, true), (true, false, false),
   (false, true, true), (false, true, false), (false, false, true), (false, false, false)]

lemma boolTriples_def :
    boolTriples =
      [(true, true, true), (true, true, false), (true, false, true), (true, false, false),
       (false, true, true), (false, true, false), (false, false, true), (false, false, false)] := by
  rfl

@[simp] theorem mem_boolTriples (t : Bool × Bool × Bool) : t ∈ boolTriples := by
  rcases t with ⟨_ | _, _ | _, _ | _⟩ <;> simp [boolTriples_def]

/-- Elementary modal conjunction $(\text{¡}_a \psi) \land ((\text{¡}_b \Diamond\psi) \land
(\text{¡}_c \Diamond\neg\psi))$ for a Boolean state triple $(a, b, c)$. -/
def singleCube {K : Type u} (a b c : Bool) (ψ : ModalFormula K) : ModalFormula K :=
  (if a then ψ else ψ.neg).and
    ((if b then ψ.dia else ψ.dia.neg).and (if c then ψ.neg.dia else ψ.neg.dia.neg))

lemma singleCube_def {K : Type u} (a b c : Bool) (ψ : ModalFormula K) :
    singleCube a b c ψ =
      (if a then ψ else ψ.neg).and
        ((if b then ψ.dia else ψ.dia.neg).and (if c then ψ.neg.dia else ψ.neg.dia.neg)) := by rfl

/-- Explicit disjunctive canonical realization $\rho(\psi)$ of a uniform replacement `ρ` at a
modal formula `ψ`, taking the disjunction of `singleCube a b c ψ` over the triples `(a, b, c)`
with `ρ.eta a b c = true`. -/
def applySingle {K : Type u} (ρ : UniformReplacement) (ψ : ModalFormula K) : ModalFormula K :=
  ModalFormula.disjList
    ((boolTriples.filter fun t ↦ ρ.eta t.1 t.2.1 t.2.2).map fun t ↦
      singleCube t.1 t.2.1 t.2.2 ψ)

lemma applySingle_def {K : Type u} (ρ : UniformReplacement) (ψ : ModalFormula K) :
    ρ.applySingle ψ =
      ModalFormula.disjList
        ((boolTriples.filter fun t ↦ ρ.eta t.1 t.2.1 t.2.2).map fun t ↦
          singleCube t.1 t.2.1 t.2.2 ψ) := by rfl

private lemma smSatisfies_signed_iff {K : Type u} {W : Type w} (b : Bool) (φ : ModalFormula K)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (if b then φ else φ.neg).SmSatisfies N V w ↔
      b = @decide (φ.SmSatisfies N V w) (Classical.dec _) := by
  cases b <;> simp

private lemma smSatisfies_singleCube {K : Type u} {W : Type w} (a b c : Bool)
    (ψ : ModalFormula K) (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (singleCube a b c ψ).SmSatisfies N V w ↔
      a = @decide (ψ.SmSatisfies N V w) (Classical.dec _) ∧
        b = @decide (ψ.dia.SmSatisfies N V w) (Classical.dec _) ∧
        c = @decide (ψ.neg.dia.SmSatisfies N V w) (Classical.dec _) := by
  simp only [singleCube_def, ModalFormula.smSatisfies_and, smSatisfies_signed_iff]

/-- Scott–Montague neighborhood satisfaction of `ρ.applySingle ψ` evaluates the Boolean truth table
`ρ.eta` on the neighborhood truth values of $\psi$, $\Diamond\psi$, and $\Diamond\neg\psi$. -/
@[simp, grind =] theorem smSatisfies_applySingle {K : Type u} {W : Type w}
    (ρ : UniformReplacement) (ψ : ModalFormula K) (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (ρ.applySingle ψ).SmSatisfies N V w ↔
      ρ.eta (@decide (ψ.SmSatisfies N V w) (Classical.dec _))
        (@decide (ψ.dia.SmSatisfies N V w) (Classical.dec _))
        (@decide (ψ.neg.dia.SmSatisfies N V w) (Classical.dec _)) = true := by
  let a₀ := @decide (ψ.SmSatisfies N V w) (Classical.dec _)
  let b₀ := @decide (ψ.dia.SmSatisfies N V w) (Classical.dec _)
  let c₀ := @decide (ψ.neg.dia.SmSatisfies N V w) (Classical.dec _)
  simp only [applySingle_def, ModalFormula.smSatisfies_disjList, List.mem_map, List.mem_filter,
    mem_boolTriples, true_and]
  refine ⟨?_, fun h ↦ ⟨singleCube a₀ b₀ c₀ ψ, ⟨(a₀, b₀, c₀), h, rfl⟩,
    (smSatisfies_singleCube a₀ b₀ c₀ ψ N V w).mpr ⟨rfl, rfl, rfl⟩⟩⟩
  rintro ⟨_, ⟨⟨a, b, c⟩, hη, rfl⟩, hsat⟩
  obtain ⟨rfl, rfl, rfl⟩ := (smSatisfies_singleCube a b c ψ N V w).mp hsat
  exact hη

private lemma modalDepth_disjList_le {K : Type u} {l : List (ModalFormula K)} {d : ℕ}
    (h : ∀ φ ∈ l, φ.modalDepth ≤ d) : (ModalFormula.disjList l).modalDepth ≤ d := by
  induction l with
  | nil => exact Nat.zero_le d
  | cons φ tl ih =>
    exact max_le (h φ List.mem_cons_self) (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

private lemma modalDepth_singleCube_le {K : Type u} (a b c : Bool) (ψ : ModalFormula K) :
    (singleCube a b c ψ).modalDepth ≤ ψ.modalDepth + 1 := by
  cases a <;> cases b <;> cases c <;> simp [singleCube_def]

/-- Single-step application `ρ.applySingle ψ` increases the modal depth of `ψ` by at most $1$. -/
theorem modalDepth_applySingle_le {K : Type u} (ρ : UniformReplacement) (ψ : ModalFormula K) :
    (ρ.applySingle ψ).modalDepth ≤ ψ.modalDepth + 1 := by
  rw [applySingle_def]
  refine modalDepth_disjList_le fun φ hφ ↦ ?_
  obtain ⟨⟨a, b, c⟩, _, rfl⟩ := List.mem_map.mp hφ
  exact modalDepth_singleCube_le a b c ψ

private lemma mem_varList_singleCube {K : Type u} {k : K} (a b c : Bool) (ψ : ModalFormula K) :
    k ∈ (singleCube a b c ψ).varList ↔ k ∈ ψ.varList := by
  cases a <;> cases b <;> cases c <;> simp [singleCube_def]

/-- Every propositional variable occurring in `ρ.applySingle ψ` already occurs in `ψ`. -/
theorem mem_varList_applySingle {K : Type u} {ρ : UniformReplacement} {ψ : ModalFormula K}
    {k : K} (hk : k ∈ (ρ.applySingle ψ).varList) : k ∈ ψ.varList := by
  rw [applySingle_def, ModalFormula.mem_varList_disjList] at hk
  obtain ⟨_, hmem, hk'⟩ := hk
  obtain ⟨⟨a, b, c⟩, _, rfl⟩ := List.mem_map.mp hmem
  exact (mem_varList_singleCube a b c ψ).mp hk'

private lemma bindVar_singleCube {K₁ : Type u₁} {K₂ : Type u₂} (a b c : Bool)
    (ψ : ModalFormula K₁) (σ : K₁ → ModalFormula K₂) :
    (singleCube a b c ψ).bindVar σ = singleCube a b c (ψ.bindVar σ) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Simultaneous variable substitution commutes syntactically with `UniformReplacement.applySingle`.
-/
@[simp, grind =] theorem bindVar_applySingle {K₁ : Type u₁} {K₂ : Type u₂}
    (ρ : UniformReplacement) (ψ : ModalFormula K₁) (σ : K₁ → ModalFormula K₂) :
    (ρ.applySingle ψ).bindVar σ = ρ.applySingle (ψ.bindVar σ) := by
  simp only [applySingle_def, ModalFormula.bindVar_disjList, List.map_map]
  congr 1
  exact List.map_congr_left fun ⟨a, b, c⟩ _ ↦ bindVar_singleCube a b c ψ σ

/-- Variable renaming commutes syntactically with `UniformReplacement.applySingle`. -/
@[simp, grind =] theorem mapVar_applySingle {K₁ : Type u₁} {K₂ : Type u₂}
    (ρ : UniformReplacement) (ψ : ModalFormula K₁) (f : K₁ → K₂) :
    (ρ.applySingle ψ).mapVar f = ρ.applySingle (ψ.mapVar f) := by
  rw [← ModalFormula.bindVar_eq_mapVar, bindVar_applySingle, ModalFormula.bindVar_eq_mapVar]

/-- Injectivity of `UniformReplacement.applySingle` up to equiprovability in minimal classical
modal logic $\mathbf{E}$ over any propositional variable `k : K`. -/
theorem equiv_bot_applySingle_var_iff {K : Type u} (ρ₁ ρ₂ : UniformReplacement) (k : K) :
    (⊥ : ClassicalModalLogic K).Equiv (ρ₁.applySingle (.var k)) (ρ₂.applySingle (.var k)) ↔
      ρ₁ = ρ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ClassicalModalLogic.Equiv.refl ⊥ _⟩
  ext a b c
  let X : Set Bool := if a then {true} else {false}
  let V : K → Set Bool := fun _ ↦ X
  let N : Bool → Set (Set Bool) :=
    fun _ ↦ (if b then ∅ else {Xᶜ}) ∪ (if c then ∅ else {X})
  have hXne : X ≠ Xᶜ := fun hEq ↦ by
    cases a
    · have hmem : false ∈ ({false} : Set Bool) := Set.mem_singleton false
      rw [show ({false} : Set Bool) = X from rfl, hEq] at hmem
      exact hmem (Set.mem_singleton false)
    · have hmem : true ∈ ({true} : Set Bool) := Set.mem_singleton true
      rw [show ({true} : Set Bool) = X from rfl, hEq] at hmem
      exact hmem (Set.mem_singleton true)
  have ha : @decide ((ModalFormula.var k).SmSatisfies N V true) (Classical.dec _) = a := by
    cases a <;> simp [ModalFormula.smSatisfies_var, V, X]
  have hb : @decide ((ModalFormula.var k).dia.SmSatisfies N V true) (Classical.dec _) = b := by
    cases b <;> cases c <;> simp [ModalFormula.smSatisfies_dia, N, V, hXne.symm]
  have hc :
      @decide ((ModalFormula.var k).neg.dia.SmSatisfies N V true) (Classical.dec _) = c := by
    cases b <;> cases c <;> simp [ModalFormula.smSatisfies_dia, N, V, hXne]
  have hder := ClassicalModalLogic.mem_bot_iff_derivable.mp (ClassicalModalLogic.equiv_iff.mp h)
  have hval := ModalFormula.smSatisfies_biff.mp
    (ModalFormula.smValidOnFrame_iff.mp (hder.smValidOnFrame N) V true)
  rw [smSatisfies_applySingle, smSatisfies_applySingle, ha, hb, hc] at hval
  exact Bool.eq_iff_iff.mpr hval

/-- Over `ℕ`, two uniform replacements are $\mathbf{E}$-equiprovable on `ModalFormula.var 0` if and
only if they are equal. -/
theorem equiv_bot_applySingle_var_zero_iff (ρ₁ ρ₂ : UniformReplacement) :
    (⊥ : ClassicalModalLogic ℕ).Equiv (ρ₁.applySingle (.var 0)) (ρ₂.applySingle (.var 0)) ↔
      ρ₁ = ρ₂ :=
  equiv_bot_applySingle_var_iff ρ₁ ρ₂ 0

private lemma equiv_singleCube {K : Type u} {L : ClassicalModalLogic K} (a b c : Bool)
    {ψ₁ ψ₂ : ModalFormula K} (h : L.Equiv ψ₁ ψ₂) :
    L.Equiv (singleCube a b c ψ₁) (singleCube a b c ψ₂) := by
  have ha : L.Equiv (if a then ψ₁ else ψ₁.neg) (if a then ψ₂ else ψ₂.neg) := by
    cases a; exacts [h.neg, h]
  have hb : L.Equiv (if b then ψ₁.dia else ψ₁.dia.neg) (if b then ψ₂.dia else ψ₂.dia.neg) := by
    cases b; exacts [h.dia.neg, h.dia]
  have hc : L.Equiv (if c then ψ₁.neg.dia else ψ₁.neg.dia.neg)
      (if c then ψ₂.neg.dia else ψ₂.neg.dia.neg) := by
    cases c; exacts [h.neg.dia.neg, h.neg.dia]
  exact ha.and (hb.and hc)

/-- Congruence of `UniformReplacement.applySingle` with respect to provable equivalence in any
classical modal logic `L : ClassicalModalLogic K`. -/
theorem equiv_applySingle {K : Type u} {L : ClassicalModalLogic K} (ρ : UniformReplacement)
    {ψ₁ ψ₂ : ModalFormula K} (h : L.Equiv ψ₁ ψ₂) :
    L.Equiv (ρ.applySingle ψ₁) (ρ.applySingle ψ₂) := by
  rw [applySingle_def, applySingle_def]
  refine ClassicalModalLogic.Equiv.disjList ?_
  induction (boolTriples.filter fun t ↦ ρ.eta t.1 t.2.1 t.2.2) with
  | nil => exact List.Forall₂.nil
  | cons t tl ih => exact List.Forall₂.cons (equiv_singleCube t.1 t.2.1 t.2.2 h) ih

end UniformReplacement
end SingleStepUniformReplacement

section RecursiveUniformReplacement
universe u u₁ u₂ w

namespace UniformReplacement

/-- Recursive application $\varphi * \rho$ of a level-$1$ uniform replacement `ρ` to a modal
formula `φ`. -/
def applyFormula {K : Type u} (ρ : UniformReplacement) : ModalFormula K → ModalFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => .and (ρ.applyFormula φ) (ρ.applyFormula ψ)
  | .or φ ψ => .or (ρ.applyFormula φ) (ρ.applyFormula ψ)
  | .neg φ => .neg (ρ.applyFormula φ)
  | .dia φ => ρ.applySingle (ρ.applyFormula φ)
  | .box φ => .neg (ρ.applySingle (.neg (ρ.applyFormula φ)))

lemma applyFormula_def {K : Type u} (ρ : UniformReplacement) (φ : ModalFormula K) :
    ρ.applyFormula φ = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => .and (ρ.applyFormula ψ) (ρ.applyFormula χ)
      | .or ψ χ => .or (ρ.applyFormula ψ) (ρ.applyFormula χ)
      | .neg ψ => .neg (ρ.applyFormula ψ)
      | .dia ψ => ρ.applySingle (ρ.applyFormula ψ)
      | .box ψ => .neg (ρ.applySingle (.neg (ρ.applyFormula ψ))) := by
  cases φ <;> rfl

/-- Uniform replacement preserves falsum $\bot * \rho = \bot$. -/
@[simp, grind =] theorem applyFormula_bot {K : Type u} (ρ : UniformReplacement) :
    ρ.applyFormula (.bot : ModalFormula K) = .bot := by rfl

/-- Uniform replacement preserves verum $\top * \rho = \top$. -/
@[simp, grind =] theorem applyFormula_top {K : Type u} (ρ : UniformReplacement) :
    ρ.applyFormula (.top : ModalFormula K) = .top := by rfl

/-- Uniform replacement fixes propositional variables $p_k * \rho = p_k$. -/
@[simp, grind =] theorem applyFormula_var {K : Type u} (ρ : UniformReplacement) (k : K) :
    ρ.applyFormula (.var k : ModalFormula K) = .var k := by rfl

/-- Uniform replacement distributes over disjunction $(\varphi \lor \psi) * \rho = (\varphi * \rho)
\lor (\psi * \rho)$. -/
@[simp, grind =] theorem applyFormula_or {K : Type u} (ρ : UniformReplacement)
    (φ ψ : ModalFormula K) :
    ρ.applyFormula (φ.or ψ) = (ρ.applyFormula φ).or (ρ.applyFormula ψ) := by rfl

/-- Uniform replacement commutes with negation $(\neg\varphi) * \rho = \neg(\varphi * \rho)$. -/
@[simp, grind =] theorem applyFormula_neg {K : Type u} (ρ : UniformReplacement)
    (φ : ModalFormula K) :
    ρ.applyFormula φ.neg = (ρ.applyFormula φ).neg := by rfl

/-- Uniform replacement sends $\Diamond\varphi$ to $\rho(\varphi * \rho)$. -/
@[simp, grind =] theorem applyFormula_dia {K : Type u} (ρ : UniformReplacement)
    (φ : ModalFormula K) :
    ρ.applyFormula φ.dia = ρ.applySingle (ρ.applyFormula φ) := by rfl

/-- Uniform replacement distributes over conjunction $(\varphi \land \psi) * \rho = (\varphi * \rho)
\land (\psi * \rho)$. -/
@[simp, grind =] theorem applyFormula_and {K : Type u} (ρ : UniformReplacement)
    (φ ψ : ModalFormula K) :
    ρ.applyFormula (φ.and ψ) = (ρ.applyFormula φ).and (ρ.applyFormula ψ) := by rfl

/-- Uniform replacement distributes over material implication $(\varphi \to \psi) * \rho =
(\varphi * \rho) \to (\psi * \rho)$. -/
@[simp, grind =] theorem applyFormula_imp {K : Type u} (ρ : UniformReplacement)
    (φ ψ : ModalFormula K) :
    ρ.applyFormula (φ.imp ψ) = (ρ.applyFormula φ).imp (ρ.applyFormula ψ) := by rfl

/-- Uniform replacement distributes over bi-implication $(\varphi \leftrightarrow \psi) * \rho =
(\varphi * \rho) \leftrightarrow (\psi * \rho)$. -/
@[simp, grind =] theorem applyFormula_biff {K : Type u} (ρ : UniformReplacement)
    (φ ψ : ModalFormula K) :
    ρ.applyFormula (φ.biff ψ) = (ρ.applyFormula φ).biff (ρ.applyFormula ψ) := by rfl

/-- Uniform replacement distributes over negated bi-implication $\neg(\varphi \leftrightarrow \psi)
* \rho = \neg((\varphi * \rho) \leftrightarrow (\psi * \rho))$. -/
theorem applyFormula_neg_biff {K : Type u} (ρ : UniformReplacement) (φ ψ : ModalFormula K) :
    ρ.applyFormula (φ.biff ψ).neg = ((ρ.applyFormula φ).biff (ρ.applyFormula ψ)).neg := by rfl

/-- Uniform replacement sends $\Box\varphi$ to $\neg\rho(\neg(\varphi * \rho))$. -/
@[simp, grind =] theorem applyFormula_box {K : Type u} (ρ : UniformReplacement)
    (φ : ModalFormula K) :
    ρ.applyFormula φ.box = .neg (ρ.applySingle (.neg (ρ.applyFormula φ))) := by rfl

/-- Uniform replacement commutes with `ModalFormula.conjList`. -/
@[simp, grind =] theorem applyFormula_conjList {K : Type u} (ρ : UniformReplacement)
    (l : List (ModalFormula K)) :
    ρ.applyFormula (ModalFormula.conjList l) = ModalFormula.conjList (l.map ρ.applyFormula) := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Uniform replacement commutes with `ModalFormula.disjList`. -/
@[simp, grind =] theorem applyFormula_disjList {K : Type u} (ρ : UniformReplacement)
    (l : List (ModalFormula K)) :
    ρ.applyFormula (ModalFormula.disjList l) = ModalFormula.disjList (l.map ρ.applyFormula) := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Uniform replacement commutes syntactically with variable renaming `ModalFormula.mapVar`. -/
@[simp, grind =] theorem applyFormula_mapVar {K₁ : Type u₁} {K₂ : Type u₂}
    (ρ : UniformReplacement) (φ : ModalFormula K₁) (f : K₁ → K₂) :
    ρ.applyFormula (φ.mapVar f) = (ρ.applyFormula φ).mapVar f := by
  induction φ <;> simp_all

/-- Recursive uniform replacement does not increase modal depth: $\mathrm{md}(\varphi * \rho) \le
\mathrm{md}(\varphi)$. -/
theorem modalDepth_applyFormula_le {K : Type u} (ρ : UniformReplacement) (φ : ModalFormula K) :
    (ρ.applyFormula φ).modalDepth ≤ φ.modalDepth := by
  induction φ with
  | var _ | top | bot => exact le_rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact max_le_max ih₁ ih₂
  | neg _ ih => exact ih
  | dia ψ ih =>
    exact (ρ.modalDepth_applySingle_le (ρ.applyFormula ψ)).trans (Nat.add_le_add_right ih 1)
  | box ψ ih =>
    exact (ρ.modalDepth_applySingle_le (ρ.applyFormula ψ).neg).trans (Nat.add_le_add_right ih 1)

/-- Every propositional variable occurring in `ρ.applyFormula φ` already occurs in `φ`. -/
theorem mem_varList_applyFormula {K : Type u} {ρ : UniformReplacement} {φ : ModalFormula K}
    {k : K} (hk : k ∈ (ρ.applyFormula φ).varList) : k ∈ φ.varList := by
  induction φ with
  | var _ | top | bot => exact hk
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact (List.mem_append.mp hk).elim (fun h ↦ List.mem_append_left _ (ih₁ h))
      (fun h ↦ List.mem_append_right _ (ih₂ h))
  | neg _ ih => exact ih hk
  | dia ψ ih => exact ih (ρ.mem_varList_applySingle (ψ := ρ.applyFormula ψ) hk)
  | box ψ ih => exact ih (ρ.mem_varList_applySingle (ψ := (ρ.applyFormula ψ).neg) hk)

/-- Every modal-depth-$0$ formula is fixed syntactically by every uniform replacement. -/
theorem applyFormula_eq_self_of_modalDepth_eq_zero {K : Type u} (ρ : UniformReplacement)
    {φ : ModalFormula K} (hφ : φ.modalDepth = 0) : ρ.applyFormula φ = φ := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ =>
    rw [ModalFormula.modalDepth_def, Nat.max_eq_zero_iff] at hφ
    exact congrArg₂ ModalFormula.and (ih₁ hφ.1) (ih₂ hφ.2)
  | or _ _ ih₁ ih₂ =>
    rw [ModalFormula.modalDepth_def, Nat.max_eq_zero_iff] at hφ
    exact congrArg₂ ModalFormula.or (ih₁ hφ.1) (ih₂ hφ.2)
  | neg _ ih => exact congrArg ModalFormula.neg (ih hφ)
  | dia _ _ | box _ _ => simp at hφ

/-- On a modal-depth-$0$ subformula $e$, $(\Diamond e) * \rho = \rho(e)$. -/
theorem applyFormula_dia_of_modalDepth_eq_zero {K : Type u} (ρ : UniformReplacement)
    {e : ModalFormula K} (he : e.modalDepth = 0) :
    ρ.applyFormula e.dia = ρ.applySingle e := by
  rw [applyFormula_dia, ρ.applyFormula_eq_self_of_modalDepth_eq_zero he]

/-- On a modal-depth-$0$ subformula $e$, $(\Box e) * \rho = \neg\rho(\neg e)$. -/
theorem applyFormula_box_of_modalDepth_eq_zero {K : Type u} (ρ : UniformReplacement)
    {e : ModalFormula K} (he : e.modalDepth = 0) :
    ρ.applyFormula e.box = .neg (ρ.applySingle e.neg) := by
  rw [applyFormula_box, ρ.applyFormula_eq_self_of_modalDepth_eq_zero he]

end UniformReplacement
end RecursiveUniformReplacement

section DualNeighborhoodActionAndMonoid
universe u u₁ u₂ w

namespace UniformReplacement

/-- Dual Scott–Montague neighborhood frame transformation $(\rho \cdot N)(w)$ induced by a uniform
replacement `ρ`. -/
def transformNbhd (ρ : UniformReplacement) {W : Type w} (N : W → Set (Set W)) (w : W) :
    Set (Set W) :=
  {Z : Set W |
    ρ.eta (@decide (w ∈ Zᶜ) (Classical.dec _))
      (@decide (Z ∉ N w) (Classical.dec _))
      (@decide (Zᶜ ∉ N w) (Classical.dec _)) = false}

lemma transformNbhd_def (ρ : UniformReplacement) {W : Type w} (N : W → Set (Set W)) (w : W) :
    ρ.transformNbhd N w =
      {Z : Set W |
        ρ.eta (@decide (w ∈ Zᶜ) (Classical.dec _))
          (@decide (Z ∉ N w) (Classical.dec _))
          (@decide (Zᶜ ∉ N w) (Classical.dec _)) = false} := by rfl

@[simp, grind =] theorem mem_transformNbhd_iff {W : Type w} {ρ : UniformReplacement}
    {N : W → Set (Set W)} {w : W} {Z : Set W} :
    Z ∈ ρ.transformNbhd N w ↔
      ρ.eta (@decide (w ∈ Zᶜ) (Classical.dec _))
        (@decide (Z ∉ N w) (Classical.dec _))
        (@decide (Zᶜ ∉ N w) (Classical.dec _)) = false := by rfl

private lemma decide_smSatisfies_neg {K : Type u} {W : Type w} (φ : ModalFormula K)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    @decide (φ.neg.SmSatisfies N V w) (Classical.dec _) =
      !(@decide (φ.SmSatisfies N V w) (Classical.dec _)) :=
  Bool.eq_iff_iff.mpr (by simp)

private lemma decide_smSatisfies_neg_neg_dia {K : Type u} {W : Type w} (φ : ModalFormula K)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    @decide (φ.neg.neg.dia.SmSatisfies N V w) (Classical.dec _) =
      @decide (φ.dia.SmSatisfies N V w) (Classical.dec _) :=
  @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr (by simp)

/-- Dual semantic adjunction for Scott–Montague truth sets:
$\llbracket \varphi * \rho \rrbracket_{N, V} = \llbracket \varphi \rrbracket_{\rho \cdot N, V}$. -/
@[simp, grind =] theorem smTruthSet_applyFormula {K : Type u} {W : Type w}
    (ρ : UniformReplacement) (φ : ModalFormula K) (N : W → Set (Set W)) (V : K → Set W) :
    (ρ.applyFormula φ).smTruthSet N V = φ.smTruthSet (ρ.transformNbhd N) V := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | dia ψ ih =>
    ext w
    change (ρ.applySingle (ρ.applyFormula ψ)).SmSatisfies N V w ↔
      (ψ.smTruthSet (ρ.transformNbhd N) V)ᶜ ∉ ρ.transformNbhd N w
    rw [ρ.smSatisfies_applySingle, mem_transformNbhd_iff, Bool.not_eq_false]
    have h₁ : @decide ((ρ.applyFormula ψ).SmSatisfies N V w) (Classical.dec _) =
        @decide (w ∈ (ψ.smTruthSet (ρ.transformNbhd N) V)ᶜᶜ) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
        (by simp [ModalFormula.smSatisfies_iff, ih])
    have h₂ : @decide ((ρ.applyFormula ψ).dia.SmSatisfies N V w) (Classical.dec _) =
        @decide ((ψ.smTruthSet (ρ.transformNbhd N) V)ᶜ ∉ N w) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
        (by simp [ModalFormula.smSatisfies_dia, ih])
    have h₃ : @decide ((ρ.applyFormula ψ).neg.dia.SmSatisfies N V w) (Classical.dec _) =
        @decide ((ψ.smTruthSet (ρ.transformNbhd N) V)ᶜᶜ ∉ N w) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
        (by simp [ModalFormula.smSatisfies_dia, ih])
    rw [h₁, h₂, h₃]
  | box ψ ih =>
    ext w
    change ¬ (ρ.applySingle (ρ.applyFormula ψ).neg).SmSatisfies N V w ↔
      ψ.smTruthSet (ρ.transformNbhd N) V ∈ ρ.transformNbhd N w
    rw [ρ.smSatisfies_applySingle, mem_transformNbhd_iff, Bool.not_eq_true]
    have h₁ : @decide ((ρ.applyFormula ψ).neg.SmSatisfies N V w) (Classical.dec _) =
        @decide (w ∈ (ψ.smTruthSet (ρ.transformNbhd N) V)ᶜ) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
        (by simp [ModalFormula.smSatisfies_iff, ih])
    have h₂ : @decide ((ρ.applyFormula ψ).neg.dia.SmSatisfies N V w) (Classical.dec _) =
        @decide (ψ.smTruthSet (ρ.transformNbhd N) V ∉ N w) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
        (by simp [ModalFormula.smSatisfies_dia, ih])
    have h₃ : @decide ((ρ.applyFormula ψ).neg.neg.dia.SmSatisfies N V w) (Classical.dec _) =
        @decide ((ψ.smTruthSet (ρ.transformNbhd N) V)ᶜ ∉ N w) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
        (by simp [ModalFormula.smSatisfies_dia, ih])
    rw [h₁, h₂, h₃]

/-- Dual semantic adjunction for Scott–Montague satisfaction: $(N, V), w \models_{\mathrm{SM}}
\varphi * \rho \iff (\rho \cdot N, V), w \models_{\mathrm{SM}} \varphi$. -/
@[simp, grind =] theorem smSatisfies_applyFormula_iff {K : Type u} {W : Type w}
    {ρ : UniformReplacement} {φ : ModalFormula K} {N : W → Set (Set W)} {V : K → Set W}
    {w : W} :
    (ρ.applyFormula φ).SmSatisfies N V w ↔ φ.SmSatisfies (ρ.transformNbhd N) V w := by
  simp only [ModalFormula.smSatisfies_iff, smTruthSet_applyFormula]

/-- Scott–Montague model validity of $\varphi * \rho$ on $(N, V)$ coincides with model validity of
$\varphi$ on $(\rho \cdot N, V)$. -/
@[grind =] theorem smValidInModel_applyFormula_iff {K : Type u} {W : Type w}
    {ρ : UniformReplacement} {φ : ModalFormula K} {N : W → Set (Set W)} {V : K → Set W} :
    (ρ.applyFormula φ).SmValidInModel N V ↔ φ.SmValidInModel (ρ.transformNbhd N) V := by
  simp only [ModalFormula.smValidInModel_iff, smSatisfies_applyFormula_iff]

/-- Scott–Montague frame validity of $\varphi * \rho$ on $N$ coincides with frame validity of
$\varphi$ on $\rho \cdot N$. -/
@[grind =] theorem smValidOnFrame_applyFormula_iff {K : Type u} {W : Type w}
    {ρ : UniformReplacement} {φ : ModalFormula K} {N : W → Set (Set W)} :
    (ρ.applyFormula φ).SmValidOnFrame N ↔ φ.SmValidOnFrame (ρ.transformNbhd N) := by
  simp only [ModalFormula.smValidOnFrame_iff, smSatisfies_applyFormula_iff]

/-- Global Scott–Montague neighborhood validity is preserved under every uniform replacement. -/
theorem smValid_applyFormula {K : Type u} (ρ : UniformReplacement) {φ : ModalFormula K}
    (hφ : φ.SmValid) : (ρ.applyFormula φ).SmValid :=
  fun W N ↦ smValidOnFrame_applyFormula_iff.mpr (hφ W (ρ.transformNbhd N))

/-- Minimal classical modal logic $\mathbf{E}$ (`⊥`) is closed under every uniform replacement:
$\varphi \in \mathbf{E}$ implies $\varphi * \rho \in \mathbf{E}$. -/
theorem mem_bot_applyFormula {K : Type u} (ρ : UniformReplacement) {φ : ModalFormula K}
    (hφ : φ ∈ (⊥ : ClassicalModalLogic K)) :
    ρ.applyFormula φ ∈ (⊥ : ClassicalModalLogic K) :=
  ClassicalModalLogic.mem_bot_iff_smValid.mpr
    (ρ.smValid_applyFormula (ClassicalModalLogic.mem_bot_iff_smValid.mp hφ))

/-- Equiprovability in $\mathbf{E}$ is preserved under every uniform replacement:
$\varphi \equiv_{\mathbf{E}} \psi$ implies $\varphi * \rho \equiv_{\mathbf{E}} \psi * \rho$. -/
theorem equiv_bot_applyFormula {K : Type u} (ρ : UniformReplacement) {φ ψ : ModalFormula K}
    (h : (⊥ : ClassicalModalLogic K).Equiv φ ψ) :
    (⊥ : ClassicalModalLogic K).Equiv (ρ.applyFormula φ) (ρ.applyFormula ψ) := by
  rw [ClassicalModalLogic.equiv_iff, ← applyFormula_biff]
  exact ρ.mem_bot_applyFormula (ClassicalModalLogic.equiv_iff.mp h)

/-- Mutual inconsistency (disjointness) in $\mathbf{E}$ is preserved under every uniform
replacement: $\varphi \land \psi \equiv_{\mathbf{E}} \bot$ implies $(\varphi * \rho) \land
(\psi * \rho) \equiv_{\mathbf{E}} \bot$. -/
theorem equiv_bot_and_applyFormula {K : Type u} (ρ : UniformReplacement) {φ ψ : ModalFormula K}
    (h : (⊥ : ClassicalModalLogic K).Equiv (φ.and ψ) .bot) :
    (⊥ : ClassicalModalLogic K).Equiv ((ρ.applyFormula φ).and (ρ.applyFormula ψ)) .bot :=
  ρ.equiv_bot_applyFormula h

/-- Syntactic compatibility between simultaneous variable substitution `ModalFormula.bindVar` and
uniform replacement `UniformReplacement.applyFormula`: $(\varphi[\sigma]) * \rho =
(\varphi * \rho)[\sigma * \rho]$. -/
@[simp, grind =] theorem applyFormula_bindVar {K₁ : Type u₁} {K₂ : Type u₂}
    (ρ : UniformReplacement) (φ : ModalFormula K₁) (σ : K₁ → ModalFormula K₂) :
    ρ.applyFormula (φ.bindVar σ) = (ρ.applyFormula φ).bindVar (fun k ↦ ρ.applyFormula (σ k)) := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ ModalFormula.and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact congrArg₂ ModalFormula.or ih₁ ih₂
  | neg _ ih => exact congrArg ModalFormula.neg ih
  | dia ψ ih => simp [ih]
  | box ψ ih => simp [ih]

/-- On a modal-depth-$0$ prefix $\varepsilon$, $(\varepsilon[\sigma]) * \rho = \varepsilon[\sigma *
\rho]$. -/
theorem applyFormula_bindVar_of_modalDepth_eq_zero {K₁ : Type u₁} {K₂ : Type u₂}
    (ρ : UniformReplacement) {ε : ModalFormula K₁} (hε : ε.modalDepth = 0)
    (σ : K₁ → ModalFormula K₂) :
    ρ.applyFormula (ε.bindVar σ) = ε.bindVar (fun k ↦ ρ.applyFormula (σ k)) := by
  rw [applyFormula_bindVar, ρ.applyFormula_eq_self_of_modalDepth_eq_zero hε]

/-- Equiprovability form of substitution-replacement compatibility in $\mathbf{E}$:
$(\varphi[\sigma]) * \rho \equiv_{\mathbf{E}} (\varphi * \rho)[\sigma * \rho]$. -/
theorem equiv_bot_applyFormula_bindVar {K₁ : Type u₁} {K₂ : Type u₂}
    (ρ : UniformReplacement) (φ : ModalFormula K₁) (σ : K₁ → ModalFormula K₂) :
    (⊥ : ClassicalModalLogic K₂).Equiv (ρ.applyFormula (φ.bindVar σ))
      ((ρ.applyFormula φ).bindVar (fun k ↦ ρ.applyFormula (σ k))) :=
  ρ.applyFormula_bindVar φ σ ▸ ClassicalModalLogic.Equiv.refl ⊥ _

/-- Identity uniform replacement $\varrho_0(e) = \Diamond e$, given by $\eta(a, b, c) = b$. -/
instance instOne : One UniformReplacement := ⟨⟨fun _ b _ ↦ b⟩⟩

lemma one_def : (1 : UniformReplacement) = ⟨fun _ b _ ↦ b⟩ := by rfl

@[simp, grind =] theorem eta_one (a b c : Bool) : (1 : UniformReplacement).eta a b c = b := by rfl

/-- Composition $\rho \cdot \rho'$ of level-$1$ uniform replacements, corresponding to
$(\rho(e)) * \rho' = \eta(e, \rho'(e), \rho'(\neg e))$. -/
instance instMul : Mul UniformReplacement :=
  ⟨fun ρ ρ' ↦ ⟨fun a b c ↦ ρ.eta a (ρ'.eta a b c) (ρ'.eta (!a) c b)⟩⟩

lemma mul_def (ρ ρ' : UniformReplacement) :
    ρ * ρ' = ⟨fun a b c ↦ ρ.eta a (ρ'.eta a b c) (ρ'.eta (!a) c b)⟩ := by rfl

@[simp, grind =] theorem eta_mul (ρ ρ' : UniformReplacement) (a b c : Bool) :
    (ρ * ρ').eta a b c = ρ.eta a (ρ'.eta a b c) (ρ'.eta (!a) c b) := by rfl

/-- Monoid structure on the $256$-element type `UniformReplacement` ($\mathcal{R}(1)$). -/
instance instMonoid : Monoid UniformReplacement where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := by ext a b c; cases a <;> rfl

/-- The unit uniform replacement `1` acts as the identity on every neighborhood frame. -/
@[simp, grind =] theorem transformNbhd_one {W : Type w} (N : W → Set (Set W)) :
    (1 : UniformReplacement).transformNbhd N = N := by
  ext w Z
  simp [transformNbhd_def]

/-- Composition of uniform replacements acts contravariantly (hence left-compatibly) on
neighborhood frames: `(ρ * ρ').transformNbhd N = ρ.transformNbhd (ρ'.transformNbhd N)`. -/
@[simp, grind =] theorem transformNbhd_mul (ρ ρ' : UniformReplacement) {W : Type w}
    (N : W → Set (Set W)) :
    (ρ * ρ').transformNbhd N = ρ.transformNbhd (ρ'.transformNbhd N) := by
  ext w Z
  rw [mem_transformNbhd_iff, mem_transformNbhd_iff, eta_mul]
  have hb : @decide (Z ∉ ρ'.transformNbhd N w) (Classical.dec _) =
      ρ'.eta (@decide (w ∈ Zᶜ) (Classical.dec _))
        (@decide (Z ∉ N w) (Classical.dec _))
        (@decide (Zᶜ ∉ N w) (Classical.dec _)) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_iff _ (Classical.dec _), mem_transformNbhd_iff, Bool.not_eq_false]
  have hc : @decide (Zᶜ ∉ ρ'.transformNbhd N w) (Classical.dec _) =
      ρ'.eta (!(@decide (w ∈ Zᶜ) (Classical.dec _)))
        (@decide (Zᶜ ∉ N w) (Classical.dec _))
        (@decide (Z ∉ N w) (Classical.dec _)) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_iff _ (Classical.dec _), mem_transformNbhd_iff, Bool.not_eq_false]
    have h₁ : @decide (w ∈ Zᶜᶜ) (Classical.dec _) = !(@decide (w ∈ Zᶜ) (Classical.dec _)) := by
      refine Bool.eq_iff_iff.mpr ?_
      rw [@decide_eq_true_iff _ (Classical.dec _), Bool.not_eq_true',
        @decide_eq_false_iff_not _ (Classical.dec _), Set.mem_compl_iff]
    have h₂ : @decide (Zᶜᶜ ∉ N w) (Classical.dec _) = @decide (Z ∉ N w) (Classical.dec _) :=
      @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr (by simp)
    rw [h₁, h₂]
  rw [hb, hc]

/-- Single-step realization of the identity uniform replacement `1` is $\mathbf{E}$-equiprovable to
$\Diamond\psi$. -/
theorem equiv_bot_applySingle_one {K : Type u} (ψ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv ((1 : UniformReplacement).applySingle ψ) ψ.dia := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  rw [ModalFormula.smSatisfies_biff, smSatisfies_applySingle, eta_one]
  exact @decide_eq_true_iff (ψ.dia.SmSatisfies N V w) (Classical.dec _)

/-- Applying `ρ'` to the single-step formula `ρ.applySingle ψ` is $\mathbf{E}$-equiprovable to
`(ρ * ρ').applySingle (ρ'.applyFormula ψ)`. -/
theorem equiv_bot_applyFormula_applySingle {K : Type u} (ρ ρ' : UniformReplacement)
    (ψ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv (ρ'.applyFormula (ρ.applySingle ψ))
      ((ρ * ρ').applySingle (ρ'.applyFormula ψ)) := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  rw [ModalFormula.smSatisfies_biff, smSatisfies_applyFormula_iff,
    smSatisfies_applySingle, smSatisfies_applySingle, eta_mul]
  have ha : @decide (ψ.SmSatisfies (ρ'.transformNbhd N) V w) (Classical.dec _) =
      @decide ((ρ'.applyFormula ψ).SmSatisfies N V w) (Classical.dec _) :=
    @decide_eq_decide _ _ (Classical.dec _) (Classical.dec _) |>.mpr
      smSatisfies_applyFormula_iff.symm
  have hb : @decide (ψ.dia.SmSatisfies (ρ'.transformNbhd N) V w) (Classical.dec _) =
      ρ'.eta (@decide ((ρ'.applyFormula ψ).SmSatisfies N V w) (Classical.dec _))
        (@decide ((ρ'.applyFormula ψ).dia.SmSatisfies N V w) (Classical.dec _))
        (@decide ((ρ'.applyFormula ψ).neg.dia.SmSatisfies N V w) (Classical.dec _)) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_iff _ (Classical.dec _), ← smSatisfies_applyFormula_iff,
      applyFormula_dia, smSatisfies_applySingle]
  have hc : @decide (ψ.neg.dia.SmSatisfies (ρ'.transformNbhd N) V w) (Classical.dec _) =
      ρ'.eta (!(@decide ((ρ'.applyFormula ψ).SmSatisfies N V w) (Classical.dec _)))
        (@decide ((ρ'.applyFormula ψ).neg.dia.SmSatisfies N V w) (Classical.dec _))
        (@decide ((ρ'.applyFormula ψ).dia.SmSatisfies N V w) (Classical.dec _)) := by
    refine Bool.eq_iff_iff.mpr ?_
    rw [@decide_eq_true_iff _ (Classical.dec _), ← smSatisfies_applyFormula_iff,
      applyFormula_dia, applyFormula_neg, smSatisfies_applySingle,
      decide_smSatisfies_neg, decide_smSatisfies_neg_neg_dia]
  rw [ha, hb, hc]

/-- For any modal-depth-$0$ formula $e$, $(\rho(e)) * \rho' \equiv_{\mathbf{E}} (\rho \cdot
\rho')(e)$. -/
theorem equiv_bot_applyFormula_applySingle_of_modalDepth_eq_zero {K : Type u} {e : ModalFormula K}
    (he : e.modalDepth = 0) (ρ ρ' : UniformReplacement) :
    (⊥ : ClassicalModalLogic K).Equiv (ρ'.applyFormula (ρ.applySingle e))
      ((ρ * ρ').applySingle e) := by
  simpa only [ρ'.applyFormula_eq_self_of_modalDepth_eq_zero he] using
    equiv_bot_applyFormula_applySingle ρ ρ' e

/-- Defining composition identity $(\rho(p_k)) * \rho' \equiv_{\mathbf{E}} (\rho \cdot \rho')(p_k)$
on any propositional variable $p_k$. -/
theorem equiv_bot_applyFormula_applySingle_var {K : Type u} (ρ ρ' : UniformReplacement) (k : K) :
    (⊥ : ClassicalModalLogic K).Equiv (ρ'.applyFormula (ρ.applySingle (.var k)))
      ((ρ * ρ').applySingle (.var k)) :=
  equiv_bot_applyFormula_applySingle_of_modalDepth_eq_zero rfl ρ ρ'

/-- Identity law for the right action of `UniformReplacement` up to $\mathbf{E}$-equiprovability:
$\varphi * 1 \equiv_{\mathbf{E}} \varphi$. -/
theorem equiv_bot_applyFormula_one {K : Type u} (φ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv ((1 : UniformReplacement).applyFormula φ) φ := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  rw [ModalFormula.smSatisfies_biff, smSatisfies_applyFormula_iff, transformNbhd_one]

/-- Associativity (right-action compatibility) of `UniformReplacement.applyFormula` up to
$\mathbf{E}$-equiprovability: $(\varphi * \rho) * \rho' \equiv_{\mathbf{E}} \varphi * (\rho \cdot
\rho')$. -/
theorem equiv_bot_applyFormula_mul {K : Type u} (ρ ρ' : UniformReplacement) (φ : ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv (ρ'.applyFormula (ρ.applyFormula φ))
      ((ρ * ρ').applyFormula φ) := by
  refine ClassicalModalLogic.equiv_iff.mpr
    (ClassicalModalLogic.mem_bot_iff_smValid.mpr (ModalFormula.smValid_iff.mpr fun W N V w ↦ ?_))
  rw [ModalFormula.smSatisfies_biff, smSatisfies_applyFormula_iff, smSatisfies_applyFormula_iff,
    smSatisfies_applyFormula_iff, transformNbhd_mul]

end UniformReplacement
end DualNeighborhoodActionAndMonoid

end Papers.arxiv_2103_12709

end

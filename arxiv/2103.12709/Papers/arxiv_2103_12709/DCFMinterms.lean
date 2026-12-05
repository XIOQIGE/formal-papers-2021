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

/-!
# Disjunctive Canonical Form Minterms, Minmatrices, and Ancestry Trees

Bounded-variable, bounded-modal-degree formula contexts $\mathcal{F}(v, d)$, recursive Disjunctive
Canonical Form (DCF) minterms and minmatrices, semantic minterm evaluation in Scott–Montague
neighborhood models, and the ancestry/promotion tree structure across modal degrees for minimal
classical modal logic $\mathbf{E}$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.InContext`, `Papers.arxiv_2103_12709.exists_inContext`,
  `Papers.arxiv_2103_12709.equiv_bot_iff_smSatisfies`, `Papers.arxiv_2103_12709.equiv_of_bot`:
  bounded context predicate $\mathcal{F}(v, d)$, closure under connectives and substitutions, and
  semantic characterization of $\mathbf{E}$-equiprovability.
- `Papers.arxiv_2103_12709.DCFMinterm`, `Papers.arxiv_2103_12709.DCFMinterm.vars`,
  `Papers.arxiv_2103_12709.DCFMinterm.modals`, `Papers.arxiv_2103_12709.DCFMinterm.toFormula`,
  `Papers.arxiv_2103_12709.dcfMinmatrixFormula`, `Papers.arxiv_2103_12709.evalMinterm`,
  `Papers.arxiv_2103_12709.smSatisfies_dcfMinterm_toFormula`,
  `Papers.arxiv_2103_12709.smSatisfies_dcfMinmatrixFormula`: recursive DCF minterm carriers,
  cardinality formulas, syntactic realizations, and Scott–Montague neighborhood evaluation.
- `Papers.arxiv_2103_12709.DCFMinterm.parent`, `Papers.arxiv_2103_12709.dcfPromote`,
  `Papers.arxiv_2103_12709.DCFMinterm.specialChild`,
  `Papers.arxiv_2103_12709.DCFMinterm.children`,
  `Papers.arxiv_2103_12709.DCFMinterm.ancestor`,
  `Papers.arxiv_2103_12709.DCFMinterm.specialDescendant`,
  `Papers.arxiv_2103_12709.dcfPromoteIter`: ancestry projections, special immediate/iterated
  descendants, and injective minmatrix promotion across modal degrees.

## Source correspondence

Formalizes Section 2 (*Notations* and *Disjunctive canonical form*, pp. 3–5) of Adrian Soncodi,
*Automorphisms of the Lattice of Classical Modal Logics*, *Studia Logica* 104 (2015),
`ModLogicE-arx-3.tex` (`arXiv:2103.12709v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Bounded-Variable, Bounded-Degree Modal Context Predicate $\mathcal{F}(v, d)$ -/

section InContext
universe u

/-- A modal formula $\varphi$ over $\mathbb{N}$ belongs to the bounded context $\mathcal{F}(v, d)$
if every propositional variable index occurring in $\varphi$ is strictly less than $v$ and the
modal depth of $\varphi$ is at most $d$. -/
def InContext (v d : ℕ) (φ : ModalFormula ℕ) : Prop :=
  (∀ k ∈ φ.varList, k < v) ∧ φ.modalDepth ≤ d

lemma inContext_def (v d : ℕ) (φ : ModalFormula ℕ) :
    InContext v d φ = ((∀ k ∈ φ.varList, k < v) ∧ φ.modalDepth ≤ d) := by rfl
@[grind =] theorem inContext_iff {v d : ℕ} {φ : ModalFormula ℕ} :
    InContext v d φ ↔ (∀ k ∈ φ.varList, k < v) ∧ φ.modalDepth ≤ d := Iff.rfl

@[simp] theorem inContext_top (v d : ℕ) : InContext v d .top := by rw [inContext_iff]; simp
@[simp] theorem inContext_bot (v d : ℕ) : InContext v d .bot := by rw [inContext_iff]; simp
@[simp, grind =] theorem inContext_var {v d k : ℕ} : InContext v d (.var k) ↔ k < v := by
  rw [inContext_iff]; simp
@[simp, grind =] theorem inContext_neg {v d : ℕ} {φ : ModalFormula ℕ} :
    InContext v d φ.neg ↔ InContext v d φ := by
  rw [inContext_def, inContext_def, ModalFormula.varList_neg, ModalFormula.modalDepth_def]

@[simp, grind =] theorem inContext_and {v d : ℕ} {φ ψ : ModalFormula ℕ} :
    InContext v d (φ.and ψ) ↔ InContext v d φ ∧ InContext v d ψ := by
  rw [inContext_def, inContext_def, inContext_def, ModalFormula.varList_and,
    ModalFormula.modalDepth_def, Nat.max_le]
  exact ⟨fun ⟨hv, hd₁, hd₂⟩ ↦ ⟨⟨fun k hk ↦ hv k (List.mem_append_left _ hk), hd₁⟩,
      ⟨fun k hk ↦ hv k (List.mem_append_right _ hk), hd₂⟩⟩,
    fun ⟨⟨hv₁, hd₁⟩, ⟨hv₂, hd₂⟩⟩ ↦
      ⟨fun k hk ↦ (List.mem_append.mp hk).elim (hv₁ k) (hv₂ k), hd₁, hd₂⟩⟩

@[simp, grind =] theorem inContext_or {v d : ℕ} {φ ψ : ModalFormula ℕ} :
    InContext v d (φ.or ψ) ↔ InContext v d φ ∧ InContext v d ψ := by
  rw [inContext_def, inContext_def, inContext_def, ModalFormula.varList_or,
    ModalFormula.modalDepth_def, Nat.max_le]
  exact ⟨fun ⟨hv, hd₁, hd₂⟩ ↦ ⟨⟨fun k hk ↦ hv k (List.mem_append_left _ hk), hd₁⟩,
      ⟨fun k hk ↦ hv k (List.mem_append_right _ hk), hd₂⟩⟩,
    fun ⟨⟨hv₁, hd₁⟩, ⟨hv₂, hd₂⟩⟩ ↦
      ⟨fun k hk ↦ (List.mem_append.mp hk).elim (hv₁ k) (hv₂ k), hd₁, hd₂⟩⟩

@[simp, grind =] theorem inContext_imp {v d : ℕ} {φ ψ : ModalFormula ℕ} :
    InContext v d (φ.imp ψ) ↔ InContext v d φ ∧ InContext v d ψ := by
  rw [ModalFormula.imp_def, inContext_or, inContext_neg]
@[simp, grind =] theorem inContext_biff {v d : ℕ} {φ ψ : ModalFormula ℕ} :
    InContext v d (φ.biff ψ) ↔ InContext v d φ ∧ InContext v d ψ := by
  rw [ModalFormula.biff_def, inContext_and, inContext_imp, inContext_imp]; tauto
@[simp, grind =] theorem inContext_dia_succ {v d : ℕ} {φ : ModalFormula ℕ} :
    InContext v (d + 1) φ.dia ↔ InContext v d φ := by
  rw [inContext_def, inContext_def, ModalFormula.varList_dia, ModalFormula.modalDepth_def,
    Nat.add_le_add_iff_right]
@[simp] theorem not_inContext_dia_zero {v : ℕ} {φ : ModalFormula ℕ} : ¬ InContext v 0 φ.dia := by
  rw [inContext_iff]; simp
@[simp, grind =] theorem inContext_box_succ {v d : ℕ} {φ : ModalFormula ℕ} :
    InContext v (d + 1) φ.box ↔ InContext v d φ := by
  rw [inContext_def, inContext_def, ModalFormula.varList_box, ModalFormula.modalDepth_def,
    Nat.add_le_add_iff_right]
@[simp] theorem not_inContext_box_zero {v : ℕ} {φ : ModalFormula ℕ} : ¬ InContext v 0 φ.box := by
  rw [inContext_iff]; simp

@[simp, grind =] theorem inContext_conjList {v d : ℕ} {l : List (ModalFormula ℕ)} :
    InContext v d (.conjList l) ↔ ∀ φ ∈ l, InContext v d φ := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [ModalFormula.conjList_cons, inContext_and, ih]; simp

@[simp, grind =] theorem inContext_disjList {v d : ℕ} {l : List (ModalFormula ℕ)} :
    InContext v d (.disjList l) ↔ ∀ φ ∈ l, InContext v d φ := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [ModalFormula.disjList_cons, inContext_or, ih]; simp

namespace InContext

/-- Propositional variable $p_k$ belongs to $\mathcal{F}(v, d)$ whenever $k < v$. -/
theorem var {v k : ℕ} (d : ℕ) (hk : k < v) : InContext v d (.var k) := inContext_var.mpr hk
/-- Negation preserves membership in $\mathcal{F}(v, d)$. -/
theorem neg {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    InContext v d φ.neg := inContext_neg.mpr hφ
/-- Conjunction preserves membership in $\mathcal{F}(v, d)$. -/
theorem and {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) : InContext v d (φ.and ψ) := inContext_and.mpr ⟨hφ, hψ⟩
/-- Disjunction preserves membership in $\mathcal{F}(v, d)$. -/
theorem or {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) : InContext v d (φ.or ψ) := inContext_or.mpr ⟨hφ, hψ⟩
/-- Material implication preserves membership in $\mathcal{F}(v, d)$. -/
theorem imp {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) : InContext v d (φ.imp ψ) := inContext_imp.mpr ⟨hφ, hψ⟩
/-- Material bi-implication preserves membership in $\mathcal{F}(v, d)$. -/
theorem biff {v d : ℕ} {φ ψ : ModalFormula ℕ} (hφ : InContext v d φ)
    (hψ : InContext v d ψ) : InContext v d (φ.biff ψ) := inContext_biff.mpr ⟨hφ, hψ⟩
/-- Possibility $\Diamond$ maps $\mathcal{F}(v, d)$ into $\mathcal{F}(v, d + 1)$. -/
theorem dia {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    InContext v (d + 1) φ.dia := inContext_dia_succ.mpr hφ
/-- Necessity $\Box$ maps $\mathcal{F}(v, d)$ into $\mathcal{F}(v, d + 1)$. -/
theorem box {v d : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v d φ) :
    InContext v (d + 1) φ.box := inContext_box_succ.mpr hφ

/-- Monotonicity of $\mathcal{F}(v, d)$ in both variable bound $v$ and modal degree bound $d$. -/
theorem mono {v₁ v₂ d₁ d₂ : ℕ} {φ : ModalFormula ℕ} (hφ : InContext v₁ d₁ φ)
    (hv : v₁ ≤ v₂) (hd : d₁ ≤ d₂) : InContext v₂ d₂ φ :=
  ⟨fun k hk ↦ Nat.lt_of_lt_of_le (hφ.1 k hk) hv, hφ.2.trans hd⟩

/-- Simultaneous substitution of formulas from $\mathcal{F}(v', d')$ into a formula from
$\mathcal{F}(v, d)$ produces a formula in $\mathcal{F}(v', d + d')$. -/
theorem bindVar {v v' d d' : ℕ} {φ : ModalFormula ℕ} {σ : ℕ → ModalFormula ℕ}
    (hφ : InContext v d φ) (hσ : ∀ k < v, InContext v' d' (σ k)) :
    InContext v' (d + d') (φ.bindVar σ) := by
  refine ⟨fun k₂ hk₂ ↦ ?_,
    (ModalFormula.modalDepth_bindVar_le fun k hk ↦ (hσ k (hφ.1 k hk)).2).trans
      (Nat.add_le_add_right hφ.2 d')⟩
  obtain ⟨k₁, hk₁, hk₂'⟩ := ModalFormula.mem_varList_bindVar.mp hk₂
  exact (hσ k₁ (hφ.1 k₁ hk₁)).1 k₂ hk₂'

end InContext

/-- Every modal formula over $\mathbb{N}$ belongs to $\mathcal{F}(v, d)$ for some $(v, d)$. -/
theorem exists_inContext (φ : ModalFormula ℕ) : ∃ v d, InContext v d φ := by
  have hle : ∀ (l : List ℕ) (k : ℕ), k ∈ l → k ≤ l.foldr max 0 := by
    intro l k hk; induction l with
    | nil => cases hk
    | cons _ tl ih =>
      rcases List.mem_cons.mp hk with rfl | htl
      · exact Nat.le_max_left _ _
      · exact (ih htl).trans (Nat.le_max_right _ _)
  exact ⟨φ.varList.foldr max 0 + 1, φ.modalDepth,
    fun k hk ↦ Nat.lt_succ_of_le (hle φ.varList k hk), le_rfl⟩

/-- Two modal formulas over `K : Type u` are $\mathbf{E}$-equiprovable
(`(⊥ : ClassicalModalLogic K).Equiv φ ψ`) if and only if they have identical Scott–Montague
neighborhood satisfaction in every neighborhood model over `Type u`. -/
theorem equiv_bot_iff_smSatisfies {K : Type u} {φ ψ : ModalFormula K} :
    (⊥ : ClassicalModalLogic K).Equiv φ ψ ↔
      ∀ (W : Type u) (N : W → Set (Set W)) (V : K → Set W) (w : W),
        (φ.SmSatisfies N V w ↔ ψ.SmSatisfies N V w) := by
  rw [ClassicalModalLogic.equiv_iff, ClassicalModalLogic.mem_bot_iff_smValid,
    ModalFormula.smValid_iff]
  simp only [ModalFormula.smSatisfies_biff]

/-- Any $\mathbf{E}$-equiprovability lifts to every classical modal logic
$L \in \mathrm{CExt}\mathbf{E}$. -/
theorem equiv_of_bot {K : Type u} {φ ψ : ModalFormula K}
    (h : (⊥ : ClassicalModalLogic K).Equiv φ ψ) (L : ClassicalModalLogic K) : L.Equiv φ ψ :=
  (@bot_le (ClassicalModalLogic K) _ _ L) h

end InContext

/-! ### Recursive DCF Minterms, Minmatrices, and Neighborhood Evaluation -/

section DCFMinterms

/-- Type of Disjunctive Canonical Form (DCF) minterms in modal context $(v, d)$: Boolean truth
assignments on `Fin v` at level $0$, and pairs of variable assignments on `Fin v` together with
modal factor state assignments on `Finset (DCFMinterm v d)` at level $d + 1$. -/
@[expose]
def DCFMinterm (v : ℕ) : ℕ → Type
  | 0 => Fin v → Bool
  | d + 1 => (Fin v → Bool) × (Finset (DCFMinterm v d) → Bool)

lemma dcfMinterm_zero_def (v : ℕ) : DCFMinterm v 0 = (Fin v → Bool) := rfl
lemma dcfMinterm_succ_def (v d : ℕ) :
    DCFMinterm v (d + 1) = ((Fin v → Bool) × (Finset (DCFMinterm v d) → Bool)) := rfl

namespace DCFMinterm

/-- Bundled finite enumeration and decidable equality instances constructed recursively across
modal degrees on `DCFMinterm v d`. -/
def fintypeDecEq (v : ℕ) :
    (d : ℕ) → Fintype (DCFMinterm v d) × DecidableEq (DCFMinterm v d)
  | 0 => (inferInstanceAs (Fintype (Fin v → Bool)),
      inferInstanceAs (DecidableEq (Fin v → Bool)))
  | d + 1 =>
    (@instFintypeProd (Fin v → Bool) (Finset (DCFMinterm v d) → Bool)
      inferInstance
      (@Pi.instFintype (Finset (DCFMinterm v d)) (fun _ ↦ Bool)
        (@Finset.decidableEq (DCFMinterm v d) (fintypeDecEq v d).2)
        (@Finset.fintype (DCFMinterm v d) (fintypeDecEq v d).1)
        (fun _ ↦ inferInstance)),
     @instDecidableEqProd (Fin v → Bool) (Finset (DCFMinterm v d) → Bool)
      inferInstance
      (@Fintype.decidablePiFintype (Finset (DCFMinterm v d)) (fun _ ↦ Bool)
        (fun _ ↦ inferInstance)
        (@Finset.fintype (DCFMinterm v d) (fintypeDecEq v d).1)))

/-- Finite enumeration instance on `DCFMinterm v d`. -/
instance instFintype (v d : ℕ) : Fintype (DCFMinterm v d) := (fintypeDecEq v d).1
/-- Decidable equality instance on `DCFMinterm v d`. -/
instance instDecidableEq (v d : ℕ) : DecidableEq (DCFMinterm v d) := (fintypeDecEq v d).2
/-- Default DCF minterm assigning `false` to every propositional variable and modal factor. -/
instance instInhabited (v : ℕ) : (d : ℕ) → Inhabited (DCFMinterm v d)
  | 0 => ⟨fun _ ↦ false⟩
  | _ + 1 => ⟨(fun _ ↦ false, fun _ ↦ false)⟩

/-- Construct a level-$0$ DCF minterm from a variable assignment `Fin v → Bool`. -/
def ofZero {v : ℕ} (f : Fin v → Bool) : DCFMinterm v 0 := f
lemma ofZero_def {v : ℕ} (f : Fin v → Bool) : ofZero f = f := by rfl
/-- Construct a level-$(d + 1)$ DCF minterm from variable and modal state assignments. -/
def mkSucc {v d : ℕ} (f : Fin v → Bool) (m : Finset (DCFMinterm v d) → Bool) :
    DCFMinterm v (d + 1) := (f, m)
lemma mkSucc_def {v d : ℕ} (f : Fin v → Bool) (m : Finset (DCFMinterm v d) → Bool) :
    mkSucc f m = (f, m) := by rfl
@[simp, grind =] theorem fst_mkSucc {v d : ℕ} (f : Fin v → Bool)
    (m : Finset (DCFMinterm v d) → Bool) : (mkSucc f m).1 = f := by rfl
@[simp, grind =] theorem snd_mkSucc {v d : ℕ} (f : Fin v → Bool)
    (m : Finset (DCFMinterm v d) → Bool) : (mkSucc f m).2 = m := by rfl

/-- Propositional variable assignment (`Fin v → Bool`, level-$0$ prefix) of a DCF minterm. -/
def vars {v d : ℕ} (μ : DCFMinterm v d) : Fin v → Bool :=
  match d, μ with | 0, μ => μ | _ + 1, μ => μ.1
lemma vars_def {v d : ℕ} (μ : DCFMinterm v d) :
    μ.vars = match d, μ with | 0, μ => μ | _ + 1, μ => μ.1 := by rfl
@[simp, grind =] theorem vars_zero {v : ℕ} (μ : DCFMinterm v 0) : μ.vars = μ := by rfl
@[simp, grind =] theorem vars_succ {v d : ℕ} (μ : DCFMinterm v (d + 1)) : μ.vars = μ.1 := by rfl
/-- Variable assignment of `DCFMinterm.ofZero f` equals `f`. -/
@[grind =] theorem vars_ofZero {v : ℕ} (f : Fin v → Bool) : (ofZero f).vars = f := by rfl
/-- Variable assignment of `DCFMinterm.mkSucc f m` equals `f`. -/
@[grind =] theorem vars_mkSucc {v d : ℕ} (f : Fin v → Bool)
    (m : Finset (DCFMinterm v d) → Bool) : (mkSucc f m).vars = f := by rfl

/-- Modal factor state assignment `Finset (DCFMinterm v d) → Bool` of a level-$(d + 1)$ DCF
minterm. -/
def modals {v d : ℕ} (μ : DCFMinterm v (d + 1)) : Finset (DCFMinterm v d) → Bool := μ.2
lemma modals_def {v d : ℕ} (μ : DCFMinterm v (d + 1)) : μ.modals = μ.2 := by rfl
@[simp, grind =] theorem modals_mk {v d : ℕ} (f : Fin v → Bool)
    (m : Finset (DCFMinterm v d) → Bool) : modals (f, m) = m := by rfl
@[simp, grind =] theorem modals_mkSucc {v d : ℕ} (f : Fin v → Bool)
    (m : Finset (DCFMinterm v d) → Bool) : (mkSucc f m).modals = m := by rfl

/-- Reassembling a level-$(d + 1)$ DCF minterm from its variable and modal projections yields
itself. -/
theorem mkSucc_vars_modals {v d : ℕ} (μ : DCFMinterm v (d + 1)) :
    mkSucc μ.vars μ.modals = μ := by rfl
/-- Extensionality for level-$0$ DCF minterms. -/
theorem ext_zero {v : ℕ} {μ₁ μ₂ : DCFMinterm v 0} (h : ∀ k, μ₁.vars k = μ₂.vars k) : μ₁ = μ₂ :=
  funext h
/-- Extensionality for level-$(d + 1)$ DCF minterms via variable and modal state projections. -/
theorem ext_succ {v d : ℕ} {μ₁ μ₂ : DCFMinterm v (d + 1)} (hv : μ₁.vars = μ₂.vars)
    (hm : μ₁.modals = μ₂.modals) : μ₁ = μ₂ := Prod.ext hv hm

end DCFMinterm

/-- At modal degree $0$, there are $2^v$ DCF minterms over $v$ propositional variables. -/
@[simp] theorem card_dcfMinterm_zero (v : ℕ) : Fintype.card (DCFMinterm v 0) = 2 ^ v := by
  refine (@Fintype.card_congr (DCFMinterm v 0) (Fin v → Bool) _ _ (Equiv.refl _)).trans ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Recursive cardinality formula for DCF minterms at modal degree $d + 1$. -/
theorem card_dcfMinterm_succ (v d : ℕ) :
    Fintype.card (DCFMinterm v (d + 1)) = 2 ^ v * 2 ^ (2 ^ Fintype.card (DCFMinterm v d)) := by
  refine (@Fintype.card_congr (DCFMinterm v (d + 1))
    ((Fin v → Bool) × (Finset (DCFMinterm v d) → Bool)) _ _ (Equiv.refl _)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_finset]

/-- Context $(0, 1)$ has exactly $4$ DCF minterms. -/
theorem card_dcfMinterm_zero_one : Fintype.card (DCFMinterm 0 1) = 4 := by
  rw [card_dcfMinterm_succ, card_dcfMinterm_zero]; rfl
/-- Context $(1, 1)$ has exactly $32$ DCF minterms. -/
theorem card_dcfMinterm_one_one : Fintype.card (DCFMinterm 1 1) = 32 := by
  rw [card_dcfMinterm_succ, card_dcfMinterm_zero]; rfl

/-- Syntactic realization of a DCF minterm $\mu \in \mathrm{DCFMinterm}(v, d)$ as a conjunction of
non-modal variable literals and (when $d > 0$) modal factor literals in `ModalFormula ℕ`. -/
noncomputable def DCFMinterm.toFormula {v d : ℕ} (μ : DCFMinterm v d) : ModalFormula ℕ :=
  match d, μ with
  | 0, μ =>
    ModalFormula.conjList ((Finset.univ : Finset (Fin v)).toList.map fun k ↦
      if μ k then ModalFormula.var k.val else (ModalFormula.var k.val).neg)
  | d' + 1, μ =>
    let varPart := ModalFormula.conjList ((Finset.univ : Finset (Fin v)).toList.map fun k ↦
      if μ.1 k then ModalFormula.var k.val else (ModalFormula.var k.val).neg)
    let modPart := ModalFormula.conjList
      ((Finset.univ : Finset (Finset (DCFMinterm v d'))).toList.map fun Ψ ↦
        let ψ := ModalFormula.disjList (Ψ.toList.map (@DCFMinterm.toFormula v d'))
        if μ.2 Ψ then ψ.dia else ψ.dia.neg)
    varPart.and modPart

/-- Syntactic realization of a DCF minmatrix $\Phi \subseteq \mathrm{DCFMinterm}(v, d)$ as the
finite disjunction of the formulas of its member minterms. -/
noncomputable def dcfMinmatrixFormula {v d : ℕ} (Φ : Finset (DCFMinterm v d)) : ModalFormula ℕ :=
  ModalFormula.disjList (Φ.toList.map DCFMinterm.toFormula)

lemma dcfMinmatrixFormula_def {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    dcfMinmatrixFormula Φ = ModalFormula.disjList (Φ.toList.map DCFMinterm.toFormula) := by rfl
lemma DCFMinterm.toFormula_zero {v : ℕ} (μ : DCFMinterm v 0) :
    μ.toFormula = ModalFormula.conjList ((Finset.univ : Finset (Fin v)).toList.map fun k ↦
      if μ.vars k then ModalFormula.var k.val else (ModalFormula.var k.val).neg) := by rfl
lemma DCFMinterm.toFormula_succ {v d : ℕ} (μ : DCFMinterm v (d + 1)) :
    μ.toFormula =
      (ModalFormula.conjList ((Finset.univ : Finset (Fin v)).toList.map fun k ↦
        if μ.vars k then ModalFormula.var k.val else (ModalFormula.var k.val).neg)).and
      (ModalFormula.conjList
        ((Finset.univ : Finset (Finset (DCFMinterm v d))).toList.map fun Ψ ↦
          if μ.modals Ψ then (dcfMinmatrixFormula Ψ).dia
          else (dcfMinmatrixFormula Ψ).dia.neg)) := by rfl
@[simp] theorem dcfMinmatrixFormula_empty (v d : ℕ) :
    dcfMinmatrixFormula (∅ : Finset (DCFMinterm v d)) = .bot := by
  simp [dcfMinmatrixFormula_def, ModalFormula.disjList_nil]

private lemma varLiteral_inContext {v d : ℕ} (k : Fin v) (b : Bool) :
    InContext v d (if b then ModalFormula.var k.val else (ModalFormula.var k.val).neg) := by
  cases b <;> simp [k.isLt]

/-- Every DCF minterm formula of context $(v, d)$ belongs to $\mathcal{F}(v, d)$. -/
theorem DCFMinterm.toFormula_inContext {v d : ℕ} (μ : DCFMinterm v d) :
    InContext v d μ.toFormula := by
  induction d with
  | zero =>
    rw [DCFMinterm.toFormula_zero, inContext_conjList]
    rintro φ hφ; obtain ⟨k, -, rfl⟩ := List.mem_map.mp hφ
    exact varLiteral_inContext k (μ.vars k)
  | succ d ih =>
    rw [DCFMinterm.toFormula_succ, inContext_and, inContext_conjList, inContext_conjList]
    refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hφ; exact varLiteral_inContext k (μ.vars k)
    · obtain ⟨Ψ, -, rfl⟩ := List.mem_map.mp hφ
      have hΨ : InContext v d (dcfMinmatrixFormula Ψ) := by
        rw [dcfMinmatrixFormula_def, inContext_disjList]
        rintro θ hθ; obtain ⟨ν, -, rfl⟩ := List.mem_map.mp hθ; exact ih ν
      cases μ.modals Ψ
      · exact hΨ.dia.neg
      · exact hΨ.dia

/-- Every DCF minmatrix formula of context $(v, d)$ belongs to $\mathcal{F}(v, d)$. -/
theorem dcfMinmatrixFormula_inContext {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    InContext v d (dcfMinmatrixFormula Φ) := by
  rw [dcfMinmatrixFormula_def, inContext_disjList]
  rintro φ hφ; obtain ⟨μ, -, rfl⟩ := List.mem_map.mp hφ; exact μ.toFormula_inContext

/-- Semantic evaluation mapping a world $w$ in any neighborhood model $(W, N, V)$ to the unique
level-$d$ DCF minterm over $v$ variables satisfied at $w$. -/
noncomputable def evalMinterm {v : ℕ} (d : ℕ) {W : Type*} (N : W → Set (Set W))
    (V : ℕ → Set W) (w : W) : DCFMinterm v d :=
  match d with
  | 0 => fun k ↦ @decide (w ∈ V k.val) (Classical.propDecidable _)
  | d' + 1 =>
    (fun k ↦ @decide (w ∈ V k.val) (Classical.propDecidable _),
      fun Ψ ↦ @decide ({u : W | evalMinterm d' N V u ∈ Ψ}ᶜ ∉ N w) (Classical.propDecidable _))

lemma evalMinterm_zero_def {v : ℕ} {W : Type*} (N : W → Set (Set W)) (V : ℕ → Set W) (w : W) :
    evalMinterm (v := v) 0 N V w =
      fun k ↦ @decide (w ∈ V k.val) (Classical.propDecidable _) := by rfl
lemma evalMinterm_succ_def {v d : ℕ} {W : Type*} (N : W → Set (Set W)) (V : ℕ → Set W) (w : W) :
    evalMinterm (v := v) (d + 1) N V w =
      (fun k ↦ @decide (w ∈ V k.val) (Classical.propDecidable _),
        fun Ψ ↦ @decide ({u : W | evalMinterm d N V u ∈ Ψ}ᶜ ∉ N w)
          (Classical.propDecidable _)) := by rfl

@[simp] theorem vars_evalMinterm_eq_true_iff {v d : ℕ} {W : Type*} {N : W → Set (Set W)}
    {V : ℕ → Set W} {w : W} {k : Fin v} :
    (evalMinterm (v := v) d N V w).vars k = true ↔ w ∈ V k.val := by
  cases d
  · rw [DCFMinterm.vars_zero, evalMinterm_zero_def]; simp
  · rw [DCFMinterm.vars_succ, evalMinterm_succ_def]; simp

@[simp] theorem modals_evalMinterm_eq_true_iff {v d : ℕ} {W : Type*} {N : W → Set (Set W)}
    {V : ℕ → Set W} {w : W} {Ψ : Finset (DCFMinterm v d)} :
    (evalMinterm (v := v) (d + 1) N V w).modals Ψ = true ↔
      {u : W | evalMinterm d N V u ∈ Ψ}ᶜ ∉ N w := by simp [evalMinterm_succ_def]

private lemma smSatisfies_lit_iff {W : Type*} {N : W → Set (Set W)} {V : ℕ → Set W} {w : W}
    {φ : ModalFormula ℕ} {b : Bool} :
    (if b then φ else φ.neg).SmSatisfies N V w ↔ (φ.SmSatisfies N V w ↔ b = true) := by
  cases b <;> simp

/-- A DCF minterm formula `μ.toFormula` is satisfied at world $w$ in a Scott–Montague neighborhood
model $(N, V)$ if and only if `evalMinterm d N V w = μ`. -/
@[simp, grind =] theorem smSatisfies_dcfMinterm_toFormula {v d : ℕ} {W : Type*}
    {N : W → Set (Set W)} {V : ℕ → Set W} {w : W} {μ : DCFMinterm v d} :
    μ.toFormula.SmSatisfies N V w ↔ evalMinterm d N V w = μ := by
  induction d generalizing w with
  | zero =>
    rw [DCFMinterm.toFormula_zero, ModalFormula.smSatisfies_conjList]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, smSatisfies_lit_iff, ModalFormula.smSatisfies_var]
    refine ⟨fun h ↦ DCFMinterm.ext_zero fun k ↦ ?_, fun h k ↦ ?_⟩
    · rw [Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff]; exact h k
    · rw [← h, vars_evalMinterm_eq_true_iff]
  | succ d ih =>
    have hMin : ∀ (Ψ : Finset (DCFMinterm v d)) (u : W),
        (dcfMinmatrixFormula Ψ).SmSatisfies N V u ↔ evalMinterm d N V u ∈ Ψ := by
      intro Ψ u; rw [dcfMinmatrixFormula_def, ModalFormula.smSatisfies_disjList]
      simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and, ih]
      exact ⟨fun ⟨ν, hν, heq⟩ ↦ heq ▸ hν, fun h ↦ ⟨_, h, rfl⟩⟩
    have hSet : ∀ Ψ : Finset (DCFMinterm v d),
        (dcfMinmatrixFormula Ψ).smTruthSet N V = {u : W | evalMinterm d N V u ∈ Ψ} :=
      fun Ψ ↦ Set.ext fun u ↦ ModalFormula.smSatisfies_iff.symm.trans (hMin Ψ u)
    rw [DCFMinterm.toFormula_succ, ModalFormula.smSatisfies_and,
      ModalFormula.smSatisfies_conjList, ModalFormula.smSatisfies_conjList]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, smSatisfies_lit_iff, ModalFormula.smSatisfies_var,
      ModalFormula.smSatisfies_dia, hSet]
    refine ⟨fun ⟨hv, hm⟩ ↦ DCFMinterm.ext_succ (funext fun k ↦ ?_) (funext fun Ψ ↦ ?_),
      fun h ↦ ⟨fun k ↦ ?_, fun Ψ ↦ ?_⟩⟩
    · rw [Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff]; exact hv k
    · rw [Bool.eq_iff_iff, modals_evalMinterm_eq_true_iff]; exact hm Ψ
    · rw [← h, vars_evalMinterm_eq_true_iff]
    · rw [← h, modals_evalMinterm_eq_true_iff]

/-- A DCF minmatrix formula `dcfMinmatrixFormula Φ` is satisfied at world $w$ in $(N, V)$ if and
only if `evalMinterm d N V w ∈ Φ`. -/
@[simp, grind =] theorem smSatisfies_dcfMinmatrixFormula {v d : ℕ} {W : Type*}
    {N : W → Set (Set W)} {V : ℕ → Set W} {w : W} {Φ : Finset (DCFMinterm v d)} :
    (dcfMinmatrixFormula Φ).SmSatisfies N V w ↔ evalMinterm d N V w ∈ Φ := by
  rw [dcfMinmatrixFormula_def, ModalFormula.smSatisfies_disjList]
  simp only [List.mem_map, Finset.mem_toList, exists_exists_and_eq_and,
    smSatisfies_dcfMinterm_toFormula]
  exact ⟨fun ⟨μ, hμ, heq⟩ ↦ heq ▸ hμ, fun h ↦ ⟨_, h, rfl⟩⟩

theorem equiv_dcfMinmatrixFormula_univ (v d : ℕ) :
    (⊥ : ClassicalModalLogic ℕ).Equiv .top
      (dcfMinmatrixFormula (Finset.univ : Finset (DCFMinterm v d))) := by
  rw [equiv_bot_iff_smSatisfies]; simp
theorem equiv_dcfMinmatrixFormula_union {v d : ℕ} (Φ Ψ : Finset (DCFMinterm v d)) :
    (⊥ : ClassicalModalLogic ℕ).Equiv
      ((dcfMinmatrixFormula Φ).or (dcfMinmatrixFormula Ψ)) (dcfMinmatrixFormula (Φ ∪ Ψ)) := by
  rw [equiv_bot_iff_smSatisfies]; simp
theorem equiv_dcfMinmatrixFormula_inter {v d : ℕ} (Φ Ψ : Finset (DCFMinterm v d)) :
    (⊥ : ClassicalModalLogic ℕ).Equiv
      ((dcfMinmatrixFormula Φ).and (dcfMinmatrixFormula Ψ)) (dcfMinmatrixFormula (Φ ∩ Ψ)) := by
  rw [equiv_bot_iff_smSatisfies]; simp
theorem equiv_dcfMinmatrixFormula_compl {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (⊥ : ClassicalModalLogic ℕ).Equiv (dcfMinmatrixFormula Φ).neg (dcfMinmatrixFormula Φᶜ) := by
  rw [equiv_bot_iff_smSatisfies]; simp

end DCFMinterms

/-! ### Ancestry Trees and Minmatrix Promotion Across Modal Degrees -/

section AncestryAndPromotion

/-- Immediate ancestor (level-$d$ prefix) of a level-$(d + 1)$ DCF minterm, restricting modal
factor states to promoted level-$d$ DCF minmatrices when $d > 0$. -/
def DCFMinterm.parent {v d : ℕ} : DCFMinterm v (d + 1) → DCFMinterm v d :=
  match d with
  | 0 => Prod.fst
  | d' + 1 => fun ν ↦ (ν.1, fun Φ ↦ ν.2 (Finset.univ.filter fun τ ↦ @parent v d' τ ∈ Φ))

/-- Promotion of a level-$d$ DCF minmatrix $\Phi$ to level $d + 1$ as the set of all immediate
descendants of minterms in $\Phi$. -/
def dcfPromote {v d : ℕ} (Φ : Finset (DCFMinterm v d)) : Finset (DCFMinterm v (d + 1)) :=
  Finset.univ.filter fun ν ↦ ν.parent ∈ Φ

lemma dcfPromote_def {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    dcfPromote Φ = Finset.univ.filter fun ν ↦ ν.parent ∈ Φ := by rfl
@[simp, grind =] theorem mem_dcfPromote {v d : ℕ} {Φ : Finset (DCFMinterm v d)}
    {ν : DCFMinterm v (d + 1)} : ν ∈ dcfPromote Φ ↔ ν.parent ∈ Φ := by simp [dcfPromote_def]
@[simp, grind =] theorem DCFMinterm.parent_zero {v : ℕ} (ν : DCFMinterm v 1) :
    ν.parent = ν.vars := by rfl
@[simp, grind =] theorem DCFMinterm.parent_succ {v d : ℕ} (ν : DCFMinterm v (d + 2)) :
    ν.parent = mkSucc ν.vars (fun Φ ↦ ν.modals (dcfPromote Φ)) := by rfl
@[simp, grind =] theorem DCFMinterm.vars_parent {v d : ℕ} (ν : DCFMinterm v (d + 1)) :
    ν.parent.vars = ν.vars := by cases d <;> rfl
@[grind =] theorem DCFMinterm.modals_parent {v d : ℕ} (ν : DCFMinterm v (d + 2))
    (Φ : Finset (DCFMinterm v d)) : ν.parent.modals Φ = ν.modals (dcfPromote Φ) := by rfl

/-- Special immediate descendant of a level-$d$ DCF minterm $\mu$, extending $\mu$ by assigning
`false` to all newly introduced modal factors outside `Set.range dcfPromote`. -/
def DCFMinterm.specialChild {v d : ℕ} (μ : DCFMinterm v d) : DCFMinterm v (d + 1) :=
  match d, μ with
  | 0, μ => (μ, fun _ ↦ false)
  | _ + 1, μ =>
    (μ.1, fun Ψ ↦
      if dcfPromote (Ψ.image DCFMinterm.parent) = Ψ then μ.2 (Ψ.image DCFMinterm.parent) else false)

lemma DCFMinterm.specialChild_zero_def {v : ℕ} (μ : DCFMinterm v 0) :
    μ.specialChild = (μ, fun _ ↦ false) := by rfl
lemma DCFMinterm.specialChild_succ_def {v d : ℕ} (μ : DCFMinterm v (d + 1)) :
    μ.specialChild = (μ.1, fun Ψ ↦
      if dcfPromote (Ψ.image DCFMinterm.parent) = Ψ then
        μ.2 (Ψ.image DCFMinterm.parent)
      else false) := by rfl
/-- Special immediate descendants preserve the propositional variable assignment. -/
@[grind =] theorem DCFMinterm.vars_specialChild {v d : ℕ} (μ : DCFMinterm v d) :
    μ.specialChild.vars = μ.vars := by cases d <;> rfl
@[simp] theorem DCFMinterm.modals_specialChild_zero {v : ℕ} (μ : DCFMinterm v 0)
    (Ψ : Finset (DCFMinterm v 0)) : μ.specialChild.modals Ψ = false := by rfl

/-- Every DCF minterm is the immediate ancestor of its special immediate descendant. -/
@[simp, grind =] theorem DCFMinterm.parent_specialChild {v d : ℕ} (μ : DCFMinterm v d) :
    μ.specialChild.parent = μ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have himg : ∀ Φ : Finset (DCFMinterm v d), (dcfPromote Φ).image DCFMinterm.parent = Φ := by
      intro Φ; ext τ; simp only [Finset.mem_image, mem_dcfPromote]
      exact ⟨fun ⟨ν, hν, hEq⟩ ↦ hEq ▸ hν, fun hτ ↦ ⟨τ.specialChild, by rwa [ih], ih τ⟩⟩
    refine DCFMinterm.ext_succ rfl (funext fun Φ ↦ ?_)
    change (if dcfPromote ((dcfPromote Φ).image DCFMinterm.parent) = dcfPromote Φ then
      μ.modals ((dcfPromote Φ).image DCFMinterm.parent) else false) = μ.modals Φ
    simp [himg Φ]

/-- Immediate ancestry `DCFMinterm.parent` is surjective at every level. -/
theorem DCFMinterm.parent_surjective {v d : ℕ} : Function.Surjective (@DCFMinterm.parent v d) :=
  fun μ ↦ ⟨μ.specialChild, μ.parent_specialChild⟩

@[simp] theorem image_parent_dcfPromote {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (dcfPromote Φ).image DCFMinterm.parent = Φ := by
  ext μ; simp only [Finset.mem_image, mem_dcfPromote]
  exact ⟨fun ⟨ν, hν, hEq⟩ ↦ hEq ▸ hν,
    fun hμ ↦ ⟨μ.specialChild, by rwa [DCFMinterm.parent_specialChild], μ.parent_specialChild⟩⟩

/-- Minmatrix promotion `dcfPromote` is injective at every level. -/
theorem dcfPromote_injective {v d : ℕ} : Function.Injective (@dcfPromote v d) := by
  intro Φ Ψ h; rw [← image_parent_dcfPromote Φ, ← image_parent_dcfPromote Ψ, h]
@[simp, grind =] theorem dcfPromote_inj {v d : ℕ} {Φ Ψ : Finset (DCFMinterm v d)} :
    dcfPromote Φ = dcfPromote Ψ ↔ Φ = Ψ := dcfPromote_injective.eq_iff
@[simp] theorem DCFMinterm.modals_specialChild_dcfPromote {v d : ℕ} (μ : DCFMinterm v (d + 1))
    (Φ : Finset (DCFMinterm v d)) : μ.specialChild.modals (dcfPromote Φ) = μ.modals Φ :=
  congr_fun (congr_arg DCFMinterm.modals μ.parent_specialChild) Φ

theorem DCFMinterm.modals_specialChild_of_notMem_range {v d : ℕ} (μ : DCFMinterm v (d + 1))
    {Ψ : Finset (DCFMinterm v (d + 1))} (hΨ : Ψ ∉ Set.range (@dcfPromote v d)) :
    μ.specialChild.modals Ψ = false := by
  have hne : dcfPromote (Ψ.image DCFMinterm.parent) ≠ Ψ := fun hEq ↦ hΨ ⟨_, hEq⟩
  change (if dcfPromote (Ψ.image DCFMinterm.parent) = Ψ then
    μ.modals (Ψ.image DCFMinterm.parent) else false) = false
  simp [hne]

theorem DCFMinterm.modals_specialChild_eq_true_iff {v d : ℕ} (μ : DCFMinterm v (d + 1))
    (Ψ : Finset (DCFMinterm v (d + 1))) :
    μ.specialChild.modals Ψ = true ↔
      ∃ Φ : Finset (DCFMinterm v d), μ.modals Φ = true ∧ Ψ = dcfPromote Φ := by
  by_cases h : ∃ Φ : Finset (DCFMinterm v d), dcfPromote Φ = Ψ
  · obtain ⟨Φ, rfl⟩ := h; rw [modals_specialChild_dcfPromote]
    exact ⟨fun hm ↦ ⟨Φ, hm, rfl⟩, fun ⟨Θ, hΘ, hEq⟩ ↦ dcfPromote_injective hEq ▸ hΘ⟩
  · rw [modals_specialChild_of_notMem_range μ h]
    exact ⟨fun hft ↦ Bool.noConfusion hft, fun ⟨Φ, _, hEq⟩ ↦ False.elim (h ⟨Φ, hEq.symm⟩)⟩

/-- Immediate-descendant fiber of a level-$d$ DCF minterm $\mu$. -/
def DCFMinterm.children {v d : ℕ} (μ : DCFMinterm v d) : Finset (DCFMinterm v (d + 1)) :=
  dcfPromote {μ}
lemma DCFMinterm.children_def {v d : ℕ} (μ : DCFMinterm v d) :
    μ.children = dcfPromote {μ} := by rfl
@[simp, grind =] theorem DCFMinterm.mem_children {v d : ℕ} {μ : DCFMinterm v d}
    {ν : DCFMinterm v (d + 1)} : ν ∈ μ.children ↔ ν.parent = μ := by simp [children_def]
/-- Distinct level-$d$ DCF minterms have disjoint sets of immediate descendants. -/
theorem DCFMinterm.disjoint_children_of_ne {v d : ℕ} {μ₁ μ₂ : DCFMinterm v d} (hne : μ₁ ≠ μ₂) :
    Disjoint μ₁.children μ₂.children :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne ((mem_children.mp h₁).symm.trans (mem_children.mp h₂))

@[simp] theorem dcfPromote_empty (v d : ℕ) : dcfPromote (∅ : Finset (DCFMinterm v d)) = ∅ := by
  ext; simp
@[simp] theorem dcfPromote_univ (v d : ℕ) :
    dcfPromote (Finset.univ : Finset (DCFMinterm v d)) = Finset.univ := by ext; simp
@[simp] theorem dcfPromote_union {v d : ℕ} (Φ Ψ : Finset (DCFMinterm v d)) :
    dcfPromote (Φ ∪ Ψ) = dcfPromote Φ ∪ dcfPromote Ψ := by ext; simp
@[simp] theorem dcfPromote_inter {v d : ℕ} (Φ Ψ : Finset (DCFMinterm v d)) :
    dcfPromote (Φ ∩ Ψ) = dcfPromote Φ ∩ dcfPromote Ψ := by ext; simp
@[simp] theorem dcfPromote_compl {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    dcfPromote Φᶜ = (dcfPromote Φ)ᶜ := by ext; simp
@[simp, grind =] theorem dcfPromote_subset_iff {v d : ℕ} {Φ Ψ : Finset (DCFMinterm v d)} :
    dcfPromote Φ ⊆ dcfPromote Ψ ↔ Φ ⊆ Ψ := by
  refine ⟨fun h μ hμ ↦ ?_, fun h ν hν ↦ mem_dcfPromote.mpr (h (mem_dcfPromote.mp hν))⟩
  exact μ.parent_specialChild ▸ mem_dcfPromote.mp (h (mem_dcfPromote.mpr
    (μ.parent_specialChild.symm ▸ hμ)))

@[simp] theorem parent_evalMinterm {v d : ℕ} {W : Type*} (N : W → Set (Set W)) (V : ℕ → Set W)
    (w : W) : (evalMinterm (v := v) (d + 1) N V w).parent = evalMinterm d N V w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    refine DCFMinterm.ext_succ rfl (funext fun Φ ↦ ?_)
    rw [DCFMinterm.modals_parent, Bool.eq_iff_iff, modals_evalMinterm_eq_true_iff,
      modals_evalMinterm_eq_true_iff]
    have hset : {u : W | evalMinterm (d + 1) N V u ∈ dcfPromote Φ} =
        {u : W | evalMinterm d N V u ∈ Φ} := by
      ext u; simp only [Set.mem_ofPred_eq, mem_dcfPromote, ih u]
    rw [hset]

/-- Every level-$d$ DCF minmatrix formula is $\mathbf{E}$-equiprovable to its promoted
level-$(d + 1)$ DCF minmatrix formula. -/
theorem equiv_dcfPromote {v d : ℕ} (Φ : Finset (DCFMinterm v d)) :
    (⊥ : ClassicalModalLogic ℕ).Equiv (dcfMinmatrixFormula Φ)
      (dcfMinmatrixFormula (dcfPromote Φ)) := by rw [equiv_bot_iff_smSatisfies]; simp

/-- Iterated ancestor projection (level-$j$ prefix) from level $i$ down to level $j \le i$. -/
def DCFMinterm.ancestor {v j i : ℕ} (h : j ≤ i) (ν : DCFMinterm v i) : DCFMinterm v j :=
  if hji : j = i then hji ▸ ν
  else match i, ν with
    | 0, _ => absurd (Nat.eq_zero_of_le_zero h) hji
    | _ + 1, ν => ν.parent.ancestor (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hji))

/-- Iterated special descendant lifting a level-$j$ DCF minterm $\mu$ to level $i \ge j$ by
setting all modal factors introduced above level $j$ to `false`. -/
def DCFMinterm.specialDescendant {v j i : ℕ} (h : j ≤ i) (μ : DCFMinterm v j) : DCFMinterm v i :=
  if hji : j = i then hji ▸ μ
  else match i with
    | 0 => absurd (Nat.eq_zero_of_le_zero h) hji
    | _ + 1 => (μ.specialDescendant (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hji))).specialChild

/-- Iterated promotion of a level-$j$ DCF minmatrix $\Phi$ to level $i \ge j$. -/
def dcfPromoteIter {v j i : ℕ} (h : j ≤ i) (Φ : Finset (DCFMinterm v j)) :
    Finset (DCFMinterm v i) :=
  Finset.univ.filter fun ν ↦ ν.ancestor h ∈ Φ

lemma dcfPromoteIter_def {v j i : ℕ} (h : j ≤ i) (Φ : Finset (DCFMinterm v j)) :
    dcfPromoteIter h Φ = Finset.univ.filter fun ν ↦ ν.ancestor h ∈ Φ := by rfl
@[simp, grind =] theorem mem_dcfPromoteIter {v j i : ℕ} {h : j ≤ i} {Φ : Finset (DCFMinterm v j)}
    {ν : DCFMinterm v i} : ν ∈ dcfPromoteIter h Φ ↔ ν.ancestor h ∈ Φ := by simp [dcfPromoteIter_def]

@[simp] theorem DCFMinterm.ancestor_rfl {v i : ℕ} {h : i ≤ i} (μ : DCFMinterm v i) :
    μ.ancestor h = μ := by unfold DCFMinterm.ancestor; simp
@[simp] theorem DCFMinterm.ancestor_succ {v j i : ℕ} (h : j ≤ i) (h' : j ≤ i + 1)
    (ν : DCFMinterm v (i + 1)) : ν.ancestor h' = ν.parent.ancestor h := by
  have hne : j ≠ i + 1 := by omega
  conv_lhs => unfold DCFMinterm.ancestor
  simp [hne]
theorem DCFMinterm.ancestor_one_step {v i : ℕ} (ν : DCFMinterm v (i + 1)) :
    ν.ancestor (Nat.le_succ i) = ν.parent := by rw [ancestor_succ le_rfl, ancestor_rfl]

/-- Functoriality of `DCFMinterm.ancestor` across $k \le j \le i$. -/
theorem DCFMinterm.ancestor_trans {v k j i : ℕ} (hkj : k ≤ j) (hji : j ≤ i)
    (ν : DCFMinterm v i) : ν.ancestor (hkj.trans hji) = (ν.ancestor hji).ancestor hkj := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero hji; simp
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hji with rfl | hlt
    · simp
    · have hji' : j ≤ i := Nat.le_of_lt_succ hlt
      rw [ancestor_succ (hkj.trans hji'), ancestor_succ hji', ih hji']

@[simp] theorem DCFMinterm.vars_ancestor {v j i : ℕ} (h : j ≤ i) (ν : DCFMinterm v i) :
    (ν.ancestor h).vars = ν.vars := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero h; rw [ancestor_rfl]
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [ancestor_rfl]
    · rw [ancestor_succ (Nat.le_of_lt_succ hlt), ih, vars_parent]

@[simp] theorem DCFMinterm.specialDescendant_rfl {v i : ℕ} {h : i ≤ i} (μ : DCFMinterm v i) :
    μ.specialDescendant h = μ := by unfold DCFMinterm.specialDescendant; simp
@[simp] theorem DCFMinterm.specialDescendant_succ {v j i : ℕ} (h : j ≤ i) (h' : j ≤ i + 1)
    (μ : DCFMinterm v j) : μ.specialDescendant h' = (μ.specialDescendant h).specialChild := by
  have hne : j ≠ i + 1 := by omega
  conv_lhs => unfold DCFMinterm.specialDescendant
  simp [hne]

/-- Functoriality of `DCFMinterm.specialDescendant` across $k \le j \le i$. -/
theorem DCFMinterm.specialDescendant_trans {v k j i : ℕ} (hkj : k ≤ j) (hji : j ≤ i)
    (μ : DCFMinterm v k) :
    μ.specialDescendant (hkj.trans hji) = (μ.specialDescendant hkj).specialDescendant hji := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero hji; simp
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hji with rfl | hlt
    · simp
    · have hji' : j ≤ i := Nat.le_of_lt_succ hlt
      rw [specialDescendant_succ (hkj.trans hji'), specialDescendant_succ hji', ih hji']

/-- `DCFMinterm.specialDescendant` is a canonical right-inverse section of `DCFMinterm.ancestor`. -/
@[simp, grind =] theorem DCFMinterm.ancestor_specialDescendant {v j i : ℕ} (h : j ≤ i)
    (μ : DCFMinterm v j) : (μ.specialDescendant h).ancestor h = μ := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero h; simp
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have h' : j ≤ i := Nat.le_of_lt_succ hlt
      rw [specialDescendant_succ h', ancestor_succ h', parent_specialChild, ih h']

@[simp] theorem DCFMinterm.vars_specialDescendant {v j i : ℕ} (h : j ≤ i) (μ : DCFMinterm v j) :
    (μ.specialDescendant h).vars = μ.vars := by
  have hv := congr_arg DCFMinterm.vars (μ.ancestor_specialDescendant h)
  rwa [vars_ancestor] at hv

/-- Iterated ancestry `DCFMinterm.ancestor h` is surjective for every $j \le i$. -/
theorem DCFMinterm.ancestor_surjective {v j i : ℕ} (h : j ≤ i) :
    Function.Surjective (@DCFMinterm.ancestor v j i h) :=
  fun μ ↦ ⟨μ.specialDescendant h, μ.ancestor_specialDescendant h⟩

@[simp] theorem dcfPromoteIter_rfl {v i : ℕ} {h : i ≤ i} (Φ : Finset (DCFMinterm v i)) :
    dcfPromoteIter h Φ = Φ := by ext; simp
@[simp] theorem dcfPromoteIter_succ {v j i : ℕ} (h : j ≤ i) (h' : j ≤ i + 1)
    (Φ : Finset (DCFMinterm v j)) : dcfPromoteIter h' Φ = dcfPromote (dcfPromoteIter h Φ) := by
  ext; simp [DCFMinterm.ancestor_succ h h']
theorem dcfPromoteIter_one_step {v i : ℕ} (Φ : Finset (DCFMinterm v i)) :
    dcfPromoteIter (Nat.le_succ i) Φ = dcfPromote Φ := by
  rw [dcfPromoteIter_succ le_rfl, dcfPromoteIter_rfl]

/-- Functoriality of iterated promotion `dcfPromoteIter` across $k \le j \le i$. -/
theorem dcfPromoteIter_trans {v k j i : ℕ} (hkj : k ≤ j) (hji : j ≤ i)
    (Φ : Finset (DCFMinterm v k)) :
    dcfPromoteIter (hkj.trans hji) Φ = dcfPromoteIter hji (dcfPromoteIter hkj Φ) := by
  ext; simp [DCFMinterm.ancestor_trans hkj hji]

/-- Iterated promotion `dcfPromoteIter h` is injective for every $j \le i$. -/
theorem dcfPromoteIter_injective {v j i : ℕ} (h : j ≤ i) :
    Function.Injective (@dcfPromoteIter v j i h) := by
  intro Φ Ψ hEq; ext μ; simpa using Finset.ext_iff.mp hEq (μ.specialDescendant h)
@[simp, grind =] theorem dcfPromoteIter_inj {v j i : ℕ} {h : j ≤ i}
    {Φ Ψ : Finset (DCFMinterm v j)} :
    dcfPromoteIter h Φ = dcfPromoteIter h Ψ ↔ Φ = Ψ := (dcfPromoteIter_injective h).eq_iff

@[simp] theorem DCFMinterm.modals_ancestor_succ {v j i : ℕ} (h : j ≤ i) (h' : j + 1 ≤ i + 1)
    (ν : DCFMinterm v (i + 1)) (Θ : Finset (DCFMinterm v j)) :
    (ν.ancestor h').modals Θ = ν.modals (dcfPromoteIter h Θ) := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero h; simp
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hji : j ≤ i := Nat.le_of_lt_succ hlt
      have hji' : j + 1 ≤ i + 1 := Nat.add_le_add_right hji 1
      rw [ancestor_succ hji' h', ih hji hji', modals_parent, ← dcfPromoteIter_succ hji h]

@[simp] theorem ancestor_evalMinterm {v j i : ℕ} (h : j ≤ i) {W : Type*} (N : W → Set (Set W))
    (V : ℕ → Set W) (w : W) :
    (evalMinterm (v := v) i N V w).ancestor h = evalMinterm j N V w := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero h; simp
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have h' : j ≤ i := Nat.le_of_lt_succ hlt
      rw [DCFMinterm.ancestor_succ h', parent_evalMinterm, ih h']

/-- Every level-$j$ DCF minmatrix formula is $\mathbf{E}$-equiprovable to its iterated promotion at
any level $i \ge j$. -/
theorem equiv_dcfPromoteIter {v j i : ℕ} (h : j ≤ i) (Φ : Finset (DCFMinterm v j)) :
    (⊥ : ClassicalModalLogic ℕ).Equiv (dcfMinmatrixFormula Φ)
      (dcfMinmatrixFormula (dcfPromoteIter h Φ)) := by rw [equiv_bot_iff_smSatisfies]; simp

end AncestryAndPromotion

end Papers.arxiv_2103_12709

end
